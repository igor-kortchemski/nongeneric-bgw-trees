/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import NongenericBGWTrees.Defs
public import NongenericBGWTrees.Bridge
public import BGW.LocallyFinite.NongenericHeightAuxConcentration
public import BGW.LocallyFinite.NongenericHeightAuxSize

/-! Helper lemmas for the proof of Theorem 4. -/

@[expose] public section

open MeasureTheory Filter Topology BGW ProbabilityTheory
open scoped BoundedContinuousFunction

namespace NongenericBGWTrees.Proofs.Theorem4

open NongenericBGWTrees

variable {μ : Measure ℕ} [IsProbabilityMeasure μ] {θ : ℝ}

theorem main (hμ : HTheta μ θ) {lam : ℕ → ℝ} (hlam : Tendsto lam atTop atTop) :
    Tendsto (fun n => condProb μ n fun t =>
      |(height t : ℝ) - Real.log n / Real.log (1 / offspringMean μ)| ≤ lam n) atTop (𝓝 1) := by
  obtain ⟨L, hL⟩ := Bridge.exists_isNongenericLaw hμ
  let p : unitInterval := ⟨1 - offspringMean μ, by
    constructor <;> linarith [hμ.mean_pos, hμ.mean_lt_one]⟩
  have hp : ∫ k, (k : ℝ) ∂μ = 1 - (p : ℝ) := by
    simp [p, offspringMean]
  have hnorm (n : ℕ) : Real.log n / -Real.log (1 - (p : ℝ)) =
      Real.log n / Real.log (1 / offspringMean μ) := by
    simp [p, one_div, Real.log_inv]
  let P (n : ℕ) :=
    (BGW.LocallyFinite.bienaymeLaw μ)[|BGW.LocallyFinite.sizeEvent n]
  let bad : ℕ → ℝ := fun n => condProb μ n fun t =>
    lam n < |(height t : ℝ) - Real.log n / Real.log (1 / offspringMean μ)|
  have hbad_nonneg (n : ℕ) : 0 ≤ bad n := by
    change 0 ≤ condProb μ n _
    rw [Bridge.condProb_eq]
    exact measureReal_nonneg
  have hbad : Tendsto bad atTop (𝓝 0) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨R, _hR, hsmall⟩ :=
      BGW.LocallyFinite.NongenericHeight.eventually_centered_height_small
        hL hp rfl p.2.2 (half_pos hε)
    obtain ⟨N, hN⟩ := eventually_atTop.mp hsmall
    obtain ⟨M, hM⟩ := eventually_atTop.mp (hlam.eventually (eventually_ge_atTop R))
    refine ⟨max N M, fun n hcut => ?_⟩
    have hn := hN n (le_trans (le_max_left N M) hcut)
    have hRn := hM n (le_trans (le_max_right N M) hcut)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hbad_nonneg n)]
    apply lt_of_le_of_lt _ (half_lt_self hε)
    calc
      bad n = (P n).real
          (BGW.StableTrees.LeafConditioning.finiteTreeEvent fun t =>
            lam n < |(height t : ℝ) - Real.log n / Real.log (1 / offspringMean μ)|) :=
        Bridge.condProb_eq μ n _
      _ ≤ (P n).real
          (BGW.StableTrees.LeafConditioning.finiteTreeEvent fun t =>
            R < |(t.treeHeight : ℝ) - Real.log n / -Real.log (1 - (p : ℝ))|) := by
        refine measureReal_mono ?_ (measure_ne_top
          ((BGW.LocallyFinite.bienaymeLaw μ)[|BGW.LocallyFinite.sizeEvent n]) _)
        rintro T ⟨t, rfl, ht⟩
        refine ⟨t, rfl, ?_⟩
        exact hRn.trans_lt (by simpa only [hnorm, Bridge.height_eq] using ht)
      _ ≤ ε / 2 := hn
  have hpos : ∀ᶠ n : ℕ in atTop,
      BGW.LocallyFinite.bienaymeLaw μ (BGW.LocallyFinite.sizeEvent n) ≠ 0 := by
    filter_upwards [BGW.LocallyFinite.NongenericHeight.size_mass_polynomial_lower hL hp,
      eventually_gt_atTop 0] with n hn hn0
    have hrpos : 0 < (BGW.LocallyFinite.bienaymeLaw μ).real
        (BGW.LocallyFinite.sizeEvent n) :=
      (Real.rpow_pos_of_pos (by exact_mod_cast hn0) (-θ - 3)).trans_le hn
    intro hz
    simp [measureReal_def, hz] at hrpos
  have hlim : Tendsto (fun n => 1 - bad n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.sub hbad)
  apply hlim.congr'
  filter_upwards [hpos] with n hn
  let _ : IsProbabilityMeasure
      ((BGW.LocallyFinite.bienaymeLaw μ)[|BGW.LocallyFinite.sizeEvent n]) :=
    BGW.LocallyFinite.isProbabilityMeasure_cond_sizeEvent μ hn
  rw [Bridge.condProb_eq]
  dsimp only [bad]
  rw [Bridge.condProb_eq]
  rw [← probReal_compl_eq_one_sub
    (BGW.StableTrees.LeafConditioning.measurableSet_finiteTreeEvent _)]
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [ProbabilityTheory.ae_cond_mem
    (BGW.LocallyFinite.measurableSet_sizeEvent n)] with T hT
  obtain ⟨t, rfl⟩ := (BGW.LocallyFinite.exists_toLocallyFinite_iff T).mpr hT.1
  simp only [Set.mem_compl_iff,
    BGW.StableTrees.LeafConditioning.toLocallyFinite_mem_finiteTreeEvent_iff, not_lt]

end NongenericBGWTrees.Proofs.Theorem4
