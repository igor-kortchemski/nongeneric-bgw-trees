/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import NongenericBGWTrees.Bridge
public import BGW.Spine.CondensationDepthAuxProbability

/-! Helper lemmas for the proof of Theorem 2.9. -/

@[expose] public section

open MeasureTheory Filter Topology BGW ProbabilityTheory
open scoped BoundedContinuousFunction

namespace NongenericBGWTrees.Proofs.Theorem2_9

open BGW.LocallyFinite

local instance : MeasurableSpace PlaneTree := ⊤
local instance : MeasurableSingletonClass PlaneTree := ⟨fun _ => trivial⟩
local instance : OpensMeasurableSpace ℕ∞ :=
  ⟨MeasurableSpace.generateFrom_le fun s _ => s.to_countable.measurableSet⟩
local instance : OpensMeasurableSpace Extended.Tree := by infer_instance

private lemma eventually_sizeEvent_ne_zero {μ : Measure ℕ} [IsProbabilityMeasure μ]
    {θ : ℝ} {L : ℝ → ℝ} (h : IsNongenericLaw μ θ L) :
    ∀ᶠ n : ℕ in atTop, bienaymeLaw μ (sizeEvent n) ≠ 0 := by
  have hnat : ∀ᶠ k : ℕ in atTop, 0 < L (k : ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually h.eventually_pos
  have hprev : ∀ᶠ n : ℕ in atTop, 0 < L ((n - 1 : ℕ) : ℝ) :=
    (tendsto_sub_atTop_nat 1).eventually hnat
  filter_upwards [hprev, eventually_gt_atTop 1] with n hnL hn
  have hn1 : 1 ≤ n - 1 := by omega
  have hnpos : (0 : ℝ) < (n - 1 : ℕ) := by exact_mod_cast hn1
  have hden : 0 < ((n - 1 : ℕ) : ℝ) ^ (1 + θ) := Real.rpow_pos_of_pos hnpos _
  have hreal : 0 < μ.real {n - 1} := by rw [h.atom (n - 1) hn1]; positivity
  have hμn : μ {n - 1} ≠ 0 := by
    intro hz
    simp [Measure.real, hz] at hreal
  rw [bienaymeLaw_sizeEvent_ne_zero_iff]
  let t : PlaneTree := .node (List.replicate (n - 1) .leaf)
  refine ⟨t, ?_, ?_⟩
  · simp only [t, PlaneTree.size_node, List.map_replicate, List.sum_replicate,
      PlaneTree.leaf, List.map_nil, List.sum_nil, add_zero, nsmul_eq_mul, mul_one]
    exact Nat.add_sub_cancel' (by omega)
  · simp only [t, PlaneTree.weight_node, List.length_replicate, List.map_replicate,
      List.prod_replicate, PlaneTree.weight_leaf]
    have hzero : μ {0} ≠ 0 := by
      intro hzero
      have hint := Bridge.integrable_natCast (Bridge.hTheta_of_isNongenericLaw h)
      have hle : (1 : ℝ) ≤ ∫ k, (k : ℝ) ∂μ := by
        calc
          (1 : ℝ) = ∫ _k : ℕ, (1 : ℝ) ∂μ := by simp
          _ ≤ ∫ k, (k : ℝ) ∂μ := by
            apply integral_mono_ae (integrable_const 1) hint
            have hae : ∀ᵐ k : ℕ ∂μ, k ≠ 0 := by simp [ae_iff, hzero]
            filter_upwards [hae] with k hk
            have hk' : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
            exact_mod_cast hk'
      exact (not_le_of_gt h.mean_lt_one) hle
    exact mul_ne_zero hμn (pow_ne_zero _ hzero)

private lemma exists_cappedCylinder_mem_nhds_subset {U : Set Extended.Tree}
    (hU : IsOpen U) {T : Extended.Tree} (hT : T ∈ U) :
    ∃ s : Set Extended.Tree,
      (∃ A a K, s = Extended.cappedCylinder A a K) ∧ s ∈ 𝓝 T ∧ s ⊆ U := by
  classical
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hU
  obtain ⟨I, v, hv, hvU⟩ := isOpen_pi_iff.mp hV T.val hT
  have hcap (u : Address) : ∃ K : ℕ, ∀ x : ℕ∞,
      min x ((K : ℕ∞) + 1) = min (T.val u) ((K : ℕ∞) + 1) →
        (u ∈ I → x ∈ v u) := by
    by_cases huI : u ∈ I; swap
    · exact ⟨0, fun _ _ hu => (huI hu).elim⟩
    by_cases hu : T.val u = ⊤
    · have hvnhds : v u ∈ 𝓝 (⊤ : ℕ∞) := by
        apply (hv u huI).1.mem_nhds
        simpa only [hu] using (hv u huI).2
      obtain ⟨k, hk, hkv⟩ := nhds_top_basis.mem_iff.mp hvnhds
      lift k to ℕ using hk.ne
      refine ⟨k, fun x hx _ => hkv ?_⟩
      rw [hu, min_eq_right le_top] at hx
      have hle : (k : ℕ∞) + 1 ≤ x :=
        calc
          (k : ℕ∞) + 1 = min x ((k : ℕ∞) + 1) := hx.symm
          _ ≤ x := min_le_left _ _
      exact (show (k : ℕ∞) < (k : ℕ∞) + 1 by
        exact_mod_cast Nat.lt_succ_self k).trans_le hle
    · let K := (T.val u).toNat
      refine ⟨K, fun x hx _ => ?_⟩
      have hKT : (K : ℕ∞) = T.val u := ENat.natCast_toNat hu
      have hKK : (K : ℕ∞) ≤ (K : ℕ∞) + 1 := by
        exact_mod_cast Nat.le_succ K
      rw [← hKT, min_eq_left hKK] at hx
      have hxK : (K : ℕ∞) ≤ x := by rw [← hx]; exact min_le_left _ _
      have hKlt : (K : ℕ∞) < (K : ℕ∞) + 1 := by
        exact_mod_cast Nat.lt_succ_self K
      have hxval : x = (K : ℕ∞) := by
        rcases min_choice x ((K : ℕ∞) + 1) with hmin | hmin
        · exact hmin.symm.trans hx
        · have heq : (K : ℕ∞) + 1 = (K : ℕ∞) := hmin.symm.trans hx
          rw [heq] at hKlt
          exact (lt_irrefl _ hKlt).elim
      have hxT : x = T.val u := hxval.trans hKT
      rw [hxT]
      exact (hv u huI).2
  choose K hK using hcap
  let s := Extended.cappedCylinder I (fun u => T.val u) K
  refine ⟨s, ⟨I, fun u => T.val u, K, rfl⟩, ?_, ?_⟩
  · apply (Extended.isClopen_cappedCylinder I (fun u => T.val u) K).isOpen.mem_nhds
    simp only [Extended.mem_cappedCylinder, implies_true]
  · intro S hS
    apply hvU
    intro u hu
    exact hK u _ (Extended.mem_cappedCylinder.mp hS u hu) hu

private lemma sizeConditionedPlaneTreeLaw_map_ofPlaneTree (μ : Measure ℕ)
    [IsProbabilityMeasure μ] (n : ℕ) :
    (sizeConditionedPlaneTreeLaw μ n).map Extended.ofPlaneTree =
      Spine.sizeConditionedExtendedLaw μ n := by
  rw [sizeConditionedPlaneTreeLaw_eq_map,
    Measure.map_map (measurable_of_countable _) Looptrees.measurable_finiteTreeOrLeaf]
  unfold Spine.sizeConditionedExtendedLaw
  apply Measure.map_congr
  filter_upwards [ae_cond_mem (μ := bienaymeLaw μ) (measurableSet_sizeEvent n)] with T hT
  obtain ⟨t, rfl⟩ := (exists_toLocallyFinite_iff T).mpr hT.1
  simp only [Function.comp_apply, Looptrees.finiteTreeOrLeaf_toLocallyFinite, Extended.ofPlaneTree]

private lemma weak_sizeConditionedExtendedLaw {μ : Measure ℕ} [IsProbabilityMeasure μ]
    {θ : ℝ} {L : ℝ → ℝ} (hθ : IsNongenericLaw μ θ L)
    (hm0 : LocallyFinite.offspringMean μ ≠ 0) (hmfin : LocallyFinite.offspringMean μ ≠ ⊤)
    (hm1 : (LocallyFinite.offspringMean μ).toReal < 1) :
    ∀ f : Extended.Tree →ᵇ ℝ, Tendsto
      (fun n : ℕ => ∫ T, f T ∂Spine.sizeConditionedExtendedLaw μ n) atTop
      (𝓝 (∫ T, f T ∂Spine.condensationLawOfMean μ hm0 hmfin hm1)) := by
  let _ : SecondCountableTopology Extended.Tree :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  let _ (n : ℕ) : IsFiniteMeasure (Spine.sizeConditionedExtendedLaw μ n) := by
    unfold Spine.sizeConditionedExtendedLaw
    infer_instance
  let P (n : ℕ) : Measure Extended.Tree :=
    if bienaymeLaw μ (sizeEvent n) = 0 then Measure.dirac Extended.leaf
    else Spine.sizeConditionedExtendedLaw μ n
  let _ (n : ℕ) : IsProbabilityMeasure (P n) := by
    by_cases hn : bienaymeLaw μ (sizeEvent n) = 0
    · simp only [P, hn, ↓reduceIte]
      infer_instance
    · simp only [P, hn, ↓reduceIte]
      let _ : IsProbabilityMeasure ((bienaymeLaw μ)[|sizeEvent n]) :=
        isProbabilityMeasure_cond_sizeEvent μ hn
      unfold Spine.sizeConditionedExtendedLaw
      infer_instance
  let Q : Measure Extended.Tree := Spine.condensationLawOfMean μ hm0 hmfin hm1
  let _ : IsProbabilityMeasure Q :=
    Spine.condensationLaw_probability μ hm0 hmfin _ ENNReal.toReal_nonneg hm1
  let P' (n : ℕ) : ProbabilityMeasure Extended.Tree := (P n).toProbabilityMeasure
  let Q' : ProbabilityMeasure Extended.Tree := Q.toProbabilityMeasure
  have hP (n : ℕ) (hn : bienaymeLaw μ (sizeEvent n) ≠ 0) :
      P n = Spine.sizeConditionedExtendedLaw μ n := by simp [P, hn]
  have hweak : Tendsto P' atTop (𝓝 Q') := by
    refine IsPiSystem.tendsto_probabilityMeasure_of_tendsto_of_mem
      Spine.CondensationDepthAuxProbability.isPiSystem_cappedCylinder ?_ ?_ ?_
    · rintro _ ⟨A, a, K, rfl⟩
      exact Spine.CondensationDepthAuxProbability.measurableSet_cappedCylinder A a K
    · intro U hU T hT
      exact exists_cappedCylinder_mem_nhds_subset hU hT
    · rintro _ ⟨A, a, K, rfl⟩
      apply NNReal.tendsto_coe.1
      change Tendsto (fun n => (P n).real (Extended.cappedCylinder A a K)) atTop
        (𝓝 (Q.real (Extended.cappedCylinder A a K)))
      have hcyl := Spine.sizeConditioned_cappedCylinder_tendsto μ hθ hm0 hmfin hm1 A a K
      have hcylReal : Tendsto
          (fun n => (Spine.sizeConditionedExtendedLaw μ n).real
            (Extended.cappedCylinder A a K)) atTop
          (𝓝 (Q.real (Extended.cappedCylinder A a K))) := by
        exact (ENNReal.tendsto_toReal_iff
          (fun n => measure_ne_top (Spine.sizeConditionedExtendedLaw μ n) _)
          (measure_ne_top Q _)).mpr hcyl
      apply hcylReal.congr'
      filter_upwards [eventually_sizeEvent_ne_zero hθ] with n hn
      rw [hP n hn]
  intro f
  have hf := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hweak) f
  apply hf.congr'
  filter_upwards [eventually_sizeEvent_ne_zero hθ] with n hn
  simp only [P', Measure.coe_toProbabilityMeasure, hP n hn]

theorem main {μ : Measure ℕ} [IsProbabilityMeasure μ] {θ : ℝ} (hμ : HTheta μ θ)
    (hm0 : LocallyFinite.offspringMean μ ≠ 0) (hmfin : LocallyFinite.offspringMean μ ≠ ⊤)
    (hm1 : (LocallyFinite.offspringMean μ).toReal < 1)
    (f : LocallyFinite.Extended.Tree →ᵇ ℝ) :
    Tendsto (fun n : ℕ => condExpect μ n fun t =>
        f (LocallyFinite.Extended.ofTree t.toLocallyFinite)) atTop
      (𝓝 (∫ T, f T ∂Spine.condensationLawOfMean μ hm0 hmfin hm1)) := by
  obtain ⟨L, hθ⟩ := Bridge.exists_isNongenericLaw hμ
  apply (weak_sizeConditionedExtendedLaw hθ hm0 hmfin hm1 f).congr'
  filter_upwards [] with n
  rw [Bridge.condExpect_eq_integral_of_bounded μ n
    (fun t => f (Extended.ofTree t.toLocallyFinite)) ⟨‖f‖, fun _ => f.norm_coe_le_norm _⟩]
  rw [← sizeConditionedPlaneTreeLaw_map_ofPlaneTree μ n]
  exact (integral_map_of_stronglyMeasurable (μ := sizeConditionedPlaneTreeLaw μ n)
    (measurable_of_countable (Extended.ofPlaneTree : PlaneTree → Extended.Tree))
    f.continuous.stronglyMeasurable)

end NongenericBGWTrees.Proofs.Theorem2_9
