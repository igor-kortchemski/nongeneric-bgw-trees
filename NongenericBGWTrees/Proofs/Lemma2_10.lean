/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import NongenericBGWTrees.SectionDefs
public import NongenericBGWTrees.Bridge
public import BGW.LocallyFinite.NongenericAttachedForest
public import BGW.LocallyFinite.NongenericAttachedForestAuxProgeny

/-! Helper lemmas for the proof of Lemma 2.10. -/

@[expose] public section

open MeasureTheory Filter Topology BGW ProbabilityTheory
open scoped BoundedContinuousFunction

namespace NongenericBGWTrees.Proofs.Lemma2_10

open BGW.LocallyFinite
open BGW.StableTrees.Attraction

private lemma progenyLaw_map_natCast {μ : Measure ℕ} [IsProbabilityMeasure μ]
    {θ : ℝ} {L : ℝ → ℝ} (h : IsNongenericLaw μ θ L) :
    (progenyLaw μ).map (fun n : ℕ => (n : ℤ)) = totalProgenyLaw μ := by
  apply Measure.ext_of_singleton
  intro z
  by_cases hz : 0 ≤ z
  · lift z to ℕ using hz with n
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
    have hpre : (fun n : ℕ => (n : ℤ)) ⁻¹' {(n : ℤ)} = {n} := by ext; simp
    rw [hpre]
    rw [progenyLaw, Measure.sum_smul_dirac_singleton]
    rw [Bridge.sizeProb_eq, ofReal_measureReal]
    rw [totalProgenyLaw, Measure.map_apply measurable_ncard_present (measurableSet_singleton _)]
    apply measure_congr
    filter_upwards [NongenericAttachedForest.ae_finite h] with T hT
    simp [sizeEvent, hT]
  · have hz' : z < 0 := lt_of_not_ge hz
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
    have hempty : (fun n : ℕ => (n : ℤ)) ⁻¹' {z} = ∅ := by
      ext n
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      exact_mod_cast (show (n : ℤ) ≠ z by omega)
    rw [hempty, measure_empty]
    rw [totalProgenyLaw, Measure.map_apply measurable_ncard_present (measurableSet_singleton _)]
    have hempty' : (fun T : LocallyFinite.Tree => ({u | Present T u}.ncard : ℤ)) ⁻¹' {z} = ∅ := by
      ext T
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      omega
    rw [hempty', measure_empty]


private lemma integral_intWalk_totalProgeny_normalized {μ : Measure ℕ} [IsProbabilityMeasure μ]
    {θ : ℝ} {L : ℝ → ℝ} (h : IsNongenericLaw μ θ L) (n : ℕ) (B' : ℕ → ℝ)
    (m : ℝ) (f : ℝ →ᵇ ℝ) :
    (∫ x, f x ∂((BGW.Probability.RandomWalk.intWalk (totalProgenyLaw μ) n).map
      (fun z : ℤ => ((z : ℝ) - n * m) / B' n))) =
      ∫ z, f (((∑ i, (z i : ℝ)) - n * m) / B' n)
        ∂(Measure.pi fun _ : Fin n => progenyLaw μ) := by
  have hprob : IsProbabilityMeasure ((progenyLaw μ).map (fun n : ℕ => (n : ℤ))) := by
    rw [progenyLaw_map_natCast h]
    infer_instance
  let _ : IsProbabilityMeasure (progenyLaw μ) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).1 hprob
  rw [← BGW.Probability.RandomWalk.map_sum_pi_eq_intWalk]
  have hp : (Measure.pi fun _ : Fin n => progenyLaw μ).map
      (fun z (i : Fin n) => (z i : ℤ)) = Measure.pi fun _ : Fin n => totalProgenyLaw μ := by
    simpa only [progenyLaw_map_natCast h] using
      (Measure.pi_map_pi (μ := fun _ : Fin n => progenyLaw μ)
        (f := fun _ : Fin n => fun k : ℕ => (k : ℤ))
        (fun _ => (measurable_of_countable _).aemeasurable))
  rw [← hp]
  rw [Measure.map_map (by fun_prop) (measurable_of_countable _)]
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  rw [integral_map (measurable_of_countable _).aemeasurable
    f.continuous.measurable.aestronglyMeasurable]
  congr 1
  funext z
  simp only [Function.comp_apply, Int.cast_sum, Int.cast_natCast]

private lemma isStableAttracted_of_isProgenyNorming {μ : Measure ℕ} [IsProbabilityMeasure μ]
    {θ : ℝ} {L : ℝ → ℝ} (h : IsNongenericLaw μ θ L) {B' : ℕ → ℝ}
    (hB' : IsProgenyNorming μ θ B') :
    IsStableAttracted (totalProgenyLaw μ) (min θ 2) (1 / (1 - offspringMean μ)) B' := by
  obtain ⟨hpos, X, hX, hLap, hconv⟩ := hB'
  refine ⟨⟨lt_min h.one_lt (by norm_num), min_le_right _ _⟩,
    eventually_atTop.1 hpos, X, hX, hLap, fun f => ?_⟩
  have hc := hconv f
  simp only [mul_one_div] at hc ⊢
  apply hc.congr'
  filter_upwards [] with n
  simpa only [mul_one_div] using
    (integral_intWalk_totalProgeny_normalized h n B' (1 / (1 - offspringMean μ)) f).symm


theorem main {μ : Measure ℕ} [IsProbabilityMeasure μ] {θ : ℝ} (hμ : HTheta μ θ)
    {B B' : ℕ → ℝ} (hB : IsNorming μ θ B) (hB' : IsProgenyNorming μ θ B') :
    Tendsto (fun n => B' n / B n) atTop
      (𝓝 (1 / (1 - offspringMean μ) ^ (1 + 1 / min θ 2))) := by
  obtain ⟨L, hL⟩ := Bridge.exists_isNongenericLaw hμ
  have hγ : 0 < 1 - offspringMean μ := sub_pos.mpr hμ.mean_lt_one
  have hBs : IsStableAttracted (BGW.Probability.WordStatistics.incrementLaw μ) (min θ 2)
      (-(1 - offspringMean μ)) B := (Bridge.isNorming_iff_isStableAttracted μ hμ B).1 hB
  have hCs : IsStableAttracted (totalProgenyLaw μ) (min θ 2)
      (1 / (1 - offspringMean μ)) (subcriticalTotalProgenyNorming (1 - offspringMean μ) B) :=
    subcriticalTotalProgeny_isStableAttracted hL hBs
  have hB's : IsStableAttracted (totalProgenyLaw μ) (min θ 2)
      (1 / (1 - offspringMean μ)) B' := isStableAttracted_of_isProgenyNorming hL hB'
  have hfloor : Tendsto (fun n : ℕ =>
      ((⌊(1 - offspringMean μ) * (n : ℝ)⌋₊ : ℕ) : ℝ) / n) atTop
      (𝓝 (1 - offspringMean μ)) :=
    (tendsto_nat_floor_mul_div_atTop (R := ℝ) hγ.le).comp tendsto_natCast_atTop_atTop
  have hratio := subcriticalTotalProgeny_norming_ratio hL hBs
  have hmoving := TransformConvergence.tendsto_div_of_tendsto_div (totalProgenyLaw μ)
    hB's hCs hγ hfloor
  have hfloorTop : Tendsto (fun n : ℕ => ⌊(1 - offspringMean μ) * (n : ℝ)⌋₊)
      atTop atTop := tendsto_nat_floor_atTop.comp
    (Tendsto.const_mul_atTop hγ tendsto_natCast_atTop_atTop)
  obtain ⟨N, hN⟩ := hCs.pos
  have htarget : (1 / (1 - offspringMean μ)) *
      (1 - offspringMean μ) ^ (-(1 / min θ 2)) =
      1 / (1 - offspringMean μ) ^ (1 + 1 / min θ 2) := by
    rw [Real.rpow_neg hγ.le, Real.rpow_add hγ, Real.rpow_one]
    field_simp [hγ.ne', (Real.rpow_pos_of_pos hγ (1 / min θ 2)).ne']
  rw [← htarget]
  apply (hratio.mul hmoving).congr'
  filter_upwards [hfloorTop.eventually (eventually_ge_atTop N), hB'.1] with n hn hB'n
  have hCn : 0 < subcriticalTotalProgenyNorming (1 - offspringMean μ) B
      ⌊(1 - offspringMean μ) * (n : ℝ)⌋₊ := hN _ hn
  field_simp [hCn.ne', hB'n.ne']

end NongenericBGWTrees.Proofs.Lemma2_10
