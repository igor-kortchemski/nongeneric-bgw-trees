/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import NongenericBGWTrees.Defs
public import NongenericBGWTrees.Bridge
public import BGW.LocallyFinite.NongenericHeightAuxFringe

/-! Helper lemmas for the proof of Proposition 2.11. -/

@[expose] public section

open MeasureTheory Filter Topology BGW
open scoped BoundedContinuousFunction

namespace NongenericBGWTrees.Proofs.Proposition2_11

local instance : MeasurableSpace PlaneTree := ⊤
local instance : MeasurableSingletonClass PlaneTree := ⟨fun _ => trivial⟩

open NongenericBGWTrees

variable {μ : Measure ℕ} [IsProbabilityMeasure μ] {θ : ℝ}

private theorem condExpect_eq_integral_of_bounded_on_size (n : ℕ) (F : PlaneTree → ℝ)
    (hF : ∃ C, ∀ t, t.size = n → ‖F t‖ ≤ C) :
    condExpect μ n F = ∫ t, F t ∂BGW.LocallyFinite.sizeConditionedPlaneTreeLaw μ n := by
  let G : PlaneTree → ℝ := fun t => if t.size = n then F t else 0
  obtain ⟨C, hC⟩ := hF
  have hG : ∃ C, ∀ t, ‖G t‖ ≤ C := by
    refine ⟨max C 0, fun t => ?_⟩
    by_cases ht : t.size = n
    · simpa only [G, ht, ↓reduceIte] using (hC t ht).trans (le_max_left C 0)
    · simp [G, ht]
  have hcond : condExpect μ n F = condExpect μ n G := by
    unfold condExpect
    apply tsum_congr
    intro t
    simp only [G, t.2, ↓reduceIte]
  rw [hcond, Bridge.condExpect_eq_integral_of_bounded μ n G hG]
  apply integral_congr_ae
  have hsupp : ∀ᵐ t ∂BGW.LocallyFinite.sizeConditionedPlaneTreeLaw μ n, t.size = n := by
    rw [BGW.LocallyFinite.sizeConditionedPlaneTreeLaw, Measure.ae_sum_iff]
    intro t
    apply Measure.ae_smul_measure
    simpa only [ae_dirac_eq, eventually_pure] using t.2
  filter_upwards [hsupp] with t ht
  simp only [G, ht, ↓reduceIte]

/-- **Proposition 2.11**, via the height-moment asymptotic in `random-trees-lean`. -/
theorem main (hμ : HTheta μ θ) {p : ℝ} (hp : 1 ≤ p) :
    Tendsto (fun n => condExpect μ n (fun t => (height t : ℝ) ^ p) /
      (Real.log n ^ p / Real.log (1 / offspringMean μ) ^ p)) atTop (𝓝 1) := by
  obtain ⟨L, hL⟩ := Bridge.exists_isNongenericLaw hμ
  let q : unitInterval := ⟨1 - offspringMean μ, by
    constructor <;> linarith [hμ.mean_pos, hμ.mean_lt_one]⟩
  have hq : ∫ k, (k : ℝ) ∂μ = 1 - (q : ℝ) := by
    simp [q, offspringMean]
  have hlim := BGW.LocallyFinite.nongeneric_height_moment_asymp q hL hq hp
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [condExpect_eq_integral_of_bounded_on_size]
  · simp only [Bridge.height_eq, BGW.LocallyFinite.nongenericHeightLogNorm, q,
      sub_sub_cancel]
    have hlogn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
    have hlogμ : 0 ≤ Real.log (1 / offspringMean μ) := by
      rw [one_div, Real.log_inv]
      exact neg_nonneg.mpr (Real.log_nonpos hμ.mean_pos.le hμ.mean_lt_one.le)
    rw [Real.div_rpow hlogn hlogμ]
  · refine ⟨(n : ℝ) ^ p, fun t ht => ?_⟩
    have hh : height t ≤ n := by
      rw [Bridge.height_eq]
      exact (BGW.LocallyFinite.NongenericHeight.height_lt_size t).le.trans_eq ht
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hh) (zero_le_one.trans hp)

end NongenericBGWTrees.Proofs.Proposition2_11
