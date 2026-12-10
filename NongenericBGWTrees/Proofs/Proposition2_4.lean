/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import NongenericBGWTrees.SectionDefs
public import NongenericBGWTrees.Bridge
public import BGW.LocallyFinite.NongenericAttachedIndependenceAuxCyclic
public import BGW.LocallyFinite.NongenericAttachedIndependenceAuxTransfer
public import BGW.LocallyFinite.NongenericAttachedForestAuxProgeny
public import BGW.Spine.CondensationDepthAuxProbability
public import Mathlib.Probability.StrongLaw
public import Mathlib.MeasureTheory.Integral.Indicator

/-! Helper lemmas for the proof of Proposition 2.4. -/

@[expose] public section

open MeasureTheory Filter Topology BGW ProbabilityTheory
open scoped BoundedContinuousFunction BigOperators ENNReal
open NongenericBGWTrees

namespace NongenericBGWTrees.Proofs.Proposition2_4

open BGW.Probability.WordStatistics
open BGW.LocallyFinite
open BGW.LocallyFinite.NongenericAttachedIndependence

noncomputable section

private theorem degrees_nonempty (t : PlaneTree) : t.degrees ≠ [] := by
  intro h
  have hlen := congrArg List.length h
  have hpos := t.size_pos
  simp only [PlaneTree.length_degrees, List.length_nil] at hlen
  omega

private theorem maxDegree_eq_listMaxDegree (t : PlaneTree) :
    maxDegree t = listMaxDegree t.degrees := by
  change t.degrees.foldr max 0 = t.degrees.toFinset.sup id
  induction t.degrees with
  | nil => simp
  | cons d ds ih => simp [ih]

private theorem firstMaxIndex_lt (t : PlaneTree) : firstMaxIndex t < t.size := by
  rw [← PlaneTree.length_degrees, firstMaxIndex, maxDegree_eq_listMaxDegree]
  exact List.idxOf_lt_length_of_mem (listMaxDegree_mem (degrees_nonempty t))

private theorem degree_firstMaxIndex (t : PlaneTree) :
    t.degrees[firstMaxIndex t]'(by simpa using firstMaxIndex_lt t) = maxDegree t := by
  exact List.getElem_idxOf (by simpa [firstMaxIndex] using firstMaxIndex_lt t)

private theorem lukasiewicz_eq_sum_take (t : PlaneTree) (i : ℕ) :
    lukasiewicz t i = (t.increments.take i).sum := by
  unfold lukasiewicz PlaneTree.increments
  generalize t.degrees = ds
  induction ds generalizing i with
  | nil => simp
  | cons d ds ih =>
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
      change (d : ℤ) - 1 +
        (((ds.take i).map (fun k : ℤ => k - 1)).sum) =
        (d : ℤ) - 1 + (((ds.map fun d : ℕ => (d : ℤ) - 1).take i).sum)
      rw [ih i]

private theorem lukasiewicz_zero (t : PlaneTree) : lukasiewicz t 0 = 0 := by
  simp [lukasiewicz]

private theorem lukasiewicz_size (t : PlaneTree) : lukasiewicz t t.size = -1 := by
  rw [lukasiewicz_eq_sum_take, List.take_of_length_le]
  · exact PlaneTree.sum_increments t
  · simp

private theorem lukasiewicz_add_offset (t : PlaneTree) (u i : ℕ) :
    lukasiewicz t (u + i) = lukasiewicz t u + ((t.increments.drop u).take i).sum := by
  rw [lukasiewicz_eq_sum_take, lukasiewicz_eq_sum_take, List.take_add, List.sum_append]

private theorem lukasiewicz_succ (t : PlaneTree) {i : ℕ} (hi : i < t.size) :
    lukasiewicz t (i + 1) = lukasiewicz t i + ((t.degrees[i]'(by simpa) : ℤ) - 1) := by
  rw [lukasiewicz_eq_sum_take, lukasiewicz_eq_sum_take,
    List.take_succ_eq_append_getElem (l := t.increments) (by simpa), List.sum_append]
  simp [PlaneTree.increments]

private theorem tildeW_zero (t : PlaneTree) : tildeW t 0 = 0 := by
  simp [tildeW]

private theorem tildeW_succ (t : PlaneTree) (i : ℕ) :
    tildeW t (i + 1) = tildeW t i + tildeX t (i + 1) := by
  simp [tildeW, Finset.sum_Icc_succ_top]

private theorem tildeW_eq_take_drop (t : PlaneTree) {i : ℕ}
    (hi : firstMaxIndex t + i < t.size) :
    tildeW t i = ((t.increments.drop (firstMaxIndex t + 1)).take i).sum := by
  induction i with
  | zero => simp [tildeW_zero]
  | succ i ih =>
    have hidx : firstMaxIndex t + (i + 1) < t.size := by omega
    have hstep : tildeX t (i + 1) =
        ((t.degrees[firstMaxIndex t + (i + 1)]'(by simpa using hidx) : ℤ) - 1) := by
      rw [tildeX, Nat.mod_eq_of_lt hidx, List.getD_eq_getElem]
    have hdrop : ((t.increments.drop (firstMaxIndex t + 1)).take (i + 1)).sum =
        ((t.increments.drop (firstMaxIndex t + 1)).take i).sum +
          ((t.degrees[firstMaxIndex t + (i + 1)]'(by simpa using hidx) : ℤ) - 1) := by
      rw [List.take_succ_eq_append_getElem]
      · simp only [List.sum_append, List.sum_singleton, PlaneTree.increments,
          List.getElem_drop, List.getElem_map,
          show firstMaxIndex t + 1 + i = firstMaxIndex t + (i + 1) by omega]
      · simp only [List.length_drop, PlaneTree.length_increments]
        omega
    rw [tildeW_succ, ih (by omega), hstep, hdrop]

private theorem tildeW_eq_original_sub (t : PlaneTree) {i : ℕ}
    (hi : firstMaxIndex t + i < t.size) :
    tildeW t i = lukasiewicz t (firstMaxIndex t + i + 1) -
      lukasiewicz t (firstMaxIndex t + 1) := by
  rw [tildeW_eq_take_drop t hi,
    show firstMaxIndex t + i + 1 = firstMaxIndex t + 1 + i by omega,
    lukasiewicz_add_offset]
  ring

private theorem tildeW_boundary_add (t : PlaneTree) {j : ℕ} (hj : j ≤ firstMaxIndex t) :
    tildeW t (t.size - 1 - firstMaxIndex t + j) -
      tildeW t (t.size - 1 - firstMaxIndex t) = lukasiewicz t j := by
  induction j with
  | zero => simp [lukasiewicz_zero]
  | succ j ih =>
    have hU := firstMaxIndex_lt t
    have hprev : j ≤ firstMaxIndex t := by omega
    have hj : j < t.size := by omega
    have hindex :
        (firstMaxIndex t + (t.size - 1 - firstMaxIndex t + (j + 1))) % t.size = j := by
      rw [show firstMaxIndex t + (t.size - 1 - firstMaxIndex t + (j + 1)) =
        t.size + j by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hj]
    have hstep : tildeX t (t.size - 1 - firstMaxIndex t + (j + 1)) =
        lukasiewicz t (j + 1) - lukasiewicz t j := by
      rw [tildeX, hindex, List.getD_eq_getElem _ _ (by simpa using hj), lukasiewicz_succ t hj]
      ring
    rw [show t.size - 1 - firstMaxIndex t + (j + 1) =
      (t.size - 1 - firstMaxIndex t + j) + 1 by omega, tildeW_succ]
    have ih' := ih hprev
    have hstep' : tildeX t (t.size - 1 - firstMaxIndex t + j + 1) =
        lukasiewicz t (j + 1) - lukasiewicz t j := by
      simpa only [Nat.add_assoc] using hstep
    rw [hstep']
    omega

private def residualWord (t : PlaneTree) : List ℤ :=
  (alignedCounts t.degrees).map fun d : ℕ => (d : ℤ) - 1

private theorem residualWord_eq (t : PlaneTree) :
    residualWord t = (t.increments.rotate (firstMaxIndex t)).tail := by
  rw [residualWord, alignedCounts, ← Bridge.firstMaxIndex_eq, PlaneTree.increments,
    List.map_tail, List.map_rotate]

private theorem residualWord_length (t : PlaneTree) :
    (residualWord t).length = t.size - 1 := by
  rw [residualWord_eq, List.length_tail, List.length_rotate, PlaneTree.length_increments]

private theorem tildeX_eq_residualWord_getElem (t : PlaneTree) {i : ℕ}
    (hi : i < t.size - 1) :
    tildeX t (i + 1) = (residualWord t)[i]'(by simpa [residualWord_length] using hi) := by
  have hU := firstMaxIndex_lt t
  have hsize : 0 < t.size := t.size_pos
  rw [tildeX, List.getD_eq_getElem _ _ (by simpa using Nat.mod_lt _ hsize)]
  have hi' : i < (residualWord t).length := by simpa [residualWord_length] using hi
  conv_rhs => rw [← List.getD_eq_getElem (residualWord t) (0 : ℤ) hi']
  rw [residualWord_eq]
  rw [List.getD_eq_getElem?_getD, List.getElem?_tail,
    List.getElem?_rotate (l := t.increments) (n := firstMaxIndex t) (m := i + 1)
      (by simpa using show i + 1 < t.size by omega)]
  simp only [PlaneTree.increments, List.getElem?_map]
  rw [show i + 1 + firstMaxIndex t = firstMaxIndex t + (i + 1) by omega]
  rw [List.getElem?_eq_getElem (by simpa using Nat.mod_lt _ hsize)]
  simp

private theorem tildeW_eq_residualWord_take (t : PlaneTree) {i : ℕ} (hi : i ≤ t.size - 1) :
    tildeW t i = ((residualWord t).take i).sum := by
  induction i with
  | zero => simp [tildeW_zero]
  | succ i ih =>
    have hi' : i < t.size - 1 := by omega
    rw [tildeW_succ, ih (by omega), List.take_succ_eq_append_getElem
      (l := residualWord t) (by simpa [residualWord_length] using hi'), List.sum_append,
      tildeX_eq_residualWord_getElem t hi']
    simp

private theorem max_prefix_le_of_residual {γ δ : ℝ} (hγ : 0 < γ) (t : PlaneTree)
    (hres : ∀ k ≤ t.size - 1, |(tildeW t k : ℝ) + γ * k| ≤ δ * t.size)
    (hU : (firstMaxIndex t : ℝ) ≤ δ * t.size) (i : ℕ) (hi : i ≤ firstMaxIndex t) :
    |(lukasiewicz t i : ℝ)| ≤ (2 + γ) * δ * t.size := by
  have hUi := tildeW_boundary_add t hi
  have hNi : t.size - 1 - firstMaxIndex t + i ≤ t.size - 1 := by
    have := firstMaxIndex_lt t
    omega
  have hN : t.size - 1 - firstMaxIndex t ≤ t.size - 1 := by omega
  have h1 := hres _ hNi
  have h2 := hres _ hN
  have hWi : (lukasiewicz t i : ℝ) =
      (tildeW t (t.size - 1 - firstMaxIndex t + i) : ℝ) -
        (tildeW t (t.size - 1 - firstMaxIndex t) : ℝ) := by exact_mod_cast hUi.symm
  let A := (tildeW t (t.size - 1 - firstMaxIndex t + i) : ℝ) +
    γ * ((t.size - 1 - firstMaxIndex t + i : ℕ) : ℝ)
  let B := (tildeW t (t.size - 1 - firstMaxIndex t) : ℝ) +
    γ * ((t.size - 1 - firstMaxIndex t : ℕ) : ℝ)
  have h1' : |A| ≤ δ * t.size := by simpa only [A] using h1
  have h2' : |B| ≤ δ * t.size := by simpa only [B] using h2
  have heq : (lukasiewicz t i : ℝ) = A - B - γ * i := by
    dsimp [A, B]
    rw [hWi]
    push_cast
    ring
  rw [heq]
  calc
    |A - B - γ * i| ≤ |A - B| + |-(γ * i)| := abs_add_le _ _
    _ ≤ (|A| + |B|) + |-(γ * i)| :=
      add_le_add (abs_sub _ _) le_rfl
    _ = |A| + |B| + γ * i := by
      rw [abs_neg, abs_of_nonneg (mul_nonneg hγ.le (Nat.cast_nonneg _))]
    _ ≤ δ * t.size + δ * t.size + γ * (δ * t.size) := by
      exact add_le_add (add_le_add h1' h2')
        (mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr hi).trans hU) hγ.le)
    _ = (2 + γ) * δ * t.size := by ring

open BGW.Probability.RealWalk

private theorem sum_fin_prefixVec (ω : ℕ → ℝ) {m k : ℕ} (hk : k ≤ m) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin m => (i : ℕ) < k), prefixVec m ω i) =
      partialSum ω k := by
  classical
  change (∑ i ∈ Finset.univ.filter (fun i : Fin m => (i : ℕ) < k), ω (i : ℕ)) = _
  rw [Finset.sum_filter,
    Fin.sum_univ_eq_sum_range (fun i => if i < k then ω i else 0) m]
  rw [partialSum]
  symm
  calc
    (∑ i ∈ Finset.range k, ω i) =
        ∑ i ∈ Finset.range k, if i < k then ω i else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [Finset.mem_range.mp hi]
    _ = _ := by
      apply Finset.sum_subset (Finset.range_mono hk)
      intro i _ hik
      simp only [Finset.mem_range, not_lt] at hik
      simp [hik]

private theorem ae_eventually_bounded_centered_prefixes (ρ : Measure ℝ)
    [IsProbabilityMeasure ρ] (hint : Integrable (fun x : ℝ => x) ρ) (η : ℝ) (hη : 0 < η) :
    ∀ᵐ ω : ℕ → ℝ ∂(iidLaw ⟨ρ, inferInstance⟩ : Measure (ℕ → ℝ)),
      ∀ᶠ n : ℕ in atTop, ∀ k ≤ n, |partialSum ω k - k * ∫ x, x ∂ρ| < η * n := by
  let ν : ProbabilityMeasure ℝ := ⟨ρ, inferInstance⟩
  let P : Measure (ℕ → ℝ) := iidLaw ν
  have hcoord (i : ℕ) :
      IdentDistrib (fun ω : ℕ → ℝ => ω i) (fun ω : ℕ → ℝ => ω 0) P P :=
    ⟨(measurable_pi_apply i).aemeasurable, (measurable_pi_apply 0).aemeasurable,
      (map_coord ν i).trans (map_coord ν 0).symm⟩
  have hmap : P.map (fun ω : ℕ → ℝ => ω 0) = ρ := map_coord ν 0
  have hint0 : Integrable (fun ω : ℕ → ℝ => ω 0) P := by
    have h : Integrable (fun x : ℝ => x) (P.map (fun ω : ℕ → ℝ => ω 0)) := by
      rw [hmap]
      exact hint
    exact (integrable_map_measure measurable_id.aestronglyMeasurable
      (measurable_pi_apply 0).aemeasurable).1 h
  have hmean0 : ∫ ω : ℕ → ℝ, ω 0 ∂P = ∫ x, x ∂ρ := by
    calc
      (∫ ω : ℕ → ℝ, ω 0 ∂P) =
          ∫ x : ℝ, x ∂(P.map (fun ω : ℕ → ℝ => ω 0)) :=
        (integral_map_of_stronglyMeasurable (μ := P) (φ := fun ω : ℕ → ℝ => ω 0)
          (f := fun x : ℝ => x) (measurable_pi_apply 0)
          measurable_id.stronglyMeasurable).symm
      _ = ∫ x, x ∂ρ := by rw [hmap]
  have hlim := strong_law_ae_real (fun i (ω : ℕ → ℝ) => ω i) hint0
    (fun _ _ hne => (iIndepFun_coord ν).indepFun hne) hcoord
  filter_upwards [hlim] with ω hω
  have havg : Tendsto (fun n : ℕ => partialSum ω n / (n : ℝ) - ∫ x, x ∂ρ)
      atTop (𝓝 0) := by
    simpa only [partialSum, hmean0, sub_self] using hω.sub_const (∫ x, x ∂ρ)
  have habs : Tendsto (fun n : ℕ => |partialSum ω n / (n : ℝ) - ∫ x, x ∂ρ|)
      atTop (𝓝 0) := by simpa only [abs_zero] using havg.abs
  obtain ⟨K, hK⟩ := eventually_atTop.1 ((tendsto_order.1 habs).2 (η / 2) (half_pos hη))
  let K' := max K 1
  have htail : ∀ᶠ n : ℕ in atTop, ∀ k, K' ≤ k →
      |partialSum ω k - k * ∫ x, x ∂ρ| < η / 2 * k := by
    filter_upwards [] with n k hk
    have hkK : K ≤ k := (le_max_left K 1).trans hk
    have hK'0 : 0 < K' := Nat.zero_lt_of_lt (Nat.zero_lt_one.trans_le (le_max_right K 1))
    have hk0 : 0 < k := hK'0.trans_le hk
    have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
    have h := hK k hkK
    have heq : partialSum ω k / (k : ℝ) - ∫ x, x ∂ρ =
        (partialSum ω k - k * ∫ x, x ∂ρ) / k := by
      field_simp
    rw [heq, abs_div, abs_of_pos hkR, div_lt_iff₀ hkR] at h
    exact h
  have hhead : ∀ᶠ n : ℕ in atTop, ∀ k ∈ Finset.range K',
      |partialSum ω k - k * ∫ x, x ∂ρ| < η * n := by
    rw [Finset.eventually_all]
    intro k _
    exact (tendsto_natCast_atTop_atTop.const_mul_atTop hη).eventually_gt_atTop
      |partialSum ω k - k * ∫ x, x ∂ρ|
  filter_upwards [htail, hhead, eventually_gt_atTop 0] with n hnt hnh hn
  intro k hkn
  by_cases hk : K' ≤ k
  · have hklt := hnt k hk
    have hknR : (k : ℝ) ≤ n := by exact_mod_cast hkn
    have hnposR : (0 : ℝ) < n := by exact_mod_cast hn
    calc
      |partialSum ω k - k * ∫ x, x ∂ρ| < η / 2 * k := hklt
      _ ≤ η / 2 * n := mul_le_mul_of_nonneg_left hknR (half_pos hη).le
      _ < η * n := by nlinarith
  · exact hnh k (Finset.mem_range.mpr (lt_of_not_ge hk))

private def infiniteBad (m η : ℝ) (n : ℕ) : Set (ℕ → ℝ) :=
  {ω | ∃ k : ℕ, k ≤ n - 1 ∧ η * n < |partialSum ω k - k * m|}

private theorem measurableSet_infiniteBad (m η : ℝ) (n : ℕ) :
    MeasurableSet (infiniteBad m η n) := by
  rw [show infiniteBad m η n =
    ⋃ k : ℕ, {ω | k ≤ n - 1 ∧ η * n < |partialSum ω k - k * m|} by
    ext ω; simp [infiniteBad]]
  apply MeasurableSet.iUnion
  intro k
  by_cases hk : k ≤ n - 1
  · simpa only [hk, true_and] using measurableSet_lt measurable_const
      (by simpa only [Real.norm_eq_abs] using ((measurable_partialSum k).sub_const (k * m)).norm)
  · simp [hk]

private theorem tendsto_infiniteBad (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (hint : Integrable (fun x : ℝ => x) ρ) (η : ℝ) (hη : 0 < η) :
    Tendsto (fun n : ℕ =>
      (iidLaw ⟨ρ, inferInstance⟩ : Measure (ℕ → ℝ)).real
        (infiniteBad (∫ x, x ∂ρ) η n)) atTop (𝓝 0) := by
  let P : Measure (ℕ → ℝ) := iidLaw ⟨ρ, inferInstance⟩
  have hae : ∀ᵐ ω : ℕ → ℝ ∂P, ∀ᶠ n : ℕ in atTop, ω ∉ infiniteBad (∫ x, x ∂ρ) η n := by
    filter_upwards [ae_eventually_bounded_centered_prefixes ρ hint η hη] with ω hω
    filter_upwards [hω] with n hn
    rintro ⟨k, hk, hb⟩
    exact (not_lt_of_ge (hn k (hk.trans (Nat.sub_le n 1))).le) hb
  have ht := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := P) atTop
    (A := ∅) MeasurableSet.empty (measurableSet_infiniteBad (∫ x, x ∂ρ) η) (by simpa using hae)
  simpa only [measureReal_def, measure_empty, ENNReal.toReal_zero, Function.comp_def] using
    (ENNReal.tendsto_toReal (measure_ne_top P ∅)).comp ht

private theorem tendsto_pi_maxPrefix (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (hint : Integrable (fun x : ℝ => x) ρ) (η : ℝ) (hη : 0 < η) :
    Tendsto (fun n : ℕ => (Measure.pi fun _ : Fin (n - 1) => ρ).real
      {y | ∃ k : ℕ, k ≤ n - 1 ∧ η * n <
        |(∑ i ∈ Finset.univ.filter (fun i : Fin (n - 1) => (i : ℕ) < k), y i) -
          k * ∫ x, x ∂ρ|}) atTop (𝓝 0) := by
  let ν : ProbabilityMeasure ℝ := ⟨ρ, inferInstance⟩
  let P : Measure (ℕ → ℝ) := iidLaw ν
  apply (tendsto_infiniteBad ρ hint η hη).congr'
  filter_upwards [] with n
  let F : Set (Fin (n - 1) → ℝ) := {y | ∃ k : ℕ, k ≤ n - 1 ∧ η * n <
    |(∑ i ∈ Finset.univ.filter (fun i : Fin (n - 1) => (i : ℕ) < k), y i) -
      k * ∫ x, x ∂ρ|}
  have hpre : prefixVec (n - 1) ⁻¹' F = infiniteBad (∫ x, x ∂ρ) η n := by
    ext ω
    constructor <;> rintro ⟨k, hk, hb⟩ <;> refine ⟨k, hk, ?_⟩
    · rwa [sum_fin_prefixVec ω hk] at hb
    · rwa [sum_fin_prefixVec ω hk]
  have hF : MeasurableSet F := by
    rw [show F = ⋃ k : ℕ, {y : Fin (n - 1) → ℝ | k ≤ n - 1 ∧ η * n <
      |(∑ i ∈ Finset.univ.filter (fun i : Fin (n - 1) => (i : ℕ) < k), y i) -
        k * ∫ x, x ∂ρ|} by ext y; simp [F]]
    apply MeasurableSet.iUnion
    intro k
    by_cases hk : k ≤ n - 1
    · simpa only [hk, true_and] using measurableSet_lt measurable_const (by fun_prop)
    · simp [hk]
  change P.real (infiniteBad (∫ x, x ∂ρ) η n) =
    (Measure.pi fun _ : Fin (n - 1) => (ν : Measure ℝ)).real F
  rw [← iidLaw_map_prefix ν (n - 1),
    map_measureReal_apply (measurable_prefixVec (n - 1)) hF, hpre]

private def residualBad (γ δ : ℝ) (n : ℕ) (ds : List ℕ) : Prop :=
  ∃ k : ℕ, k ≤ n - 1 ∧ δ * n <
    |((((ds.take k).map fun d : ℕ => (d : ℤ) - 1).sum : ℤ) : ℝ) + γ * k|

private def vectorBad (γ δ : ℝ) (n : ℕ) (z : Fin (n - 1) → ℤ) : Prop :=
  ∃ k : ℕ, k ≤ n - 1 ∧ δ * n <
    |(∑ i ∈ Finset.univ.filter (fun i : Fin (n - 1) => (i : ℕ) < k), (z i : ℝ)) +
      γ * k|

private def realVectorBad (m δ : ℝ) (n : ℕ) (z : Fin (n - 1) → ℝ) : Prop :=
  ∃ k : ℕ, k ≤ n - 1 ∧ δ * n <
    |(∑ i ∈ Finset.univ.filter (fun i : Fin (n - 1) => (i : ℕ) < k), z i) - k * m|

private theorem measurableSet_realVectorBad (m δ : ℝ) (n : ℕ) :
    MeasurableSet {z : Fin (n - 1) → ℝ | realVectorBad m δ n z} := by
  rw [show {z : Fin (n - 1) → ℝ | realVectorBad m δ n z} =
    ⋃ k : ℕ, {z : Fin (n - 1) → ℝ | k ≤ n - 1 ∧ δ * n <
      |(∑ i ∈ Finset.univ.filter (fun i : Fin (n - 1) => (i : ℕ) < k), z i) - k * m|} by
    ext z; simp [realVectorBad]]
  apply MeasurableSet.iUnion
  intro k
  by_cases hk : k ≤ n - 1
  · simpa only [hk, true_and] using measurableSet_lt measurable_const (by fun_prop)
  · simp [hk]

private theorem residualBad_delete_iff (γ δ : ℝ) {n : ℕ} (ω : Fin n → ℕ) :
    residualBad γ δ n (deleteMaxCounts (List.ofFn ω)) ↔
      vectorBad γ δ n (deletedIncrements n ω) := by
  unfold residualBad vectorBad
  apply exists_congr
  intro k
  apply and_congr_right
  intro hk
  have hword := ofFn_deletedIncrements ω
  have htake : ((deleteMaxCounts (List.ofFn ω)).take k).map (fun d : ℕ => (d : ℤ) - 1) =
      (List.ofFn (deletedIncrements n ω)).take k := by
    rw [List.map_take, hword]
    rfl
  rw [htake, List.sum_take_ofFn]
  simp only [Finset.sum_filter]
  simp only [Int.cast_sum, Int.cast_ite, Int.cast_zero]

private theorem residualBad_aligned_iff {γ δ : ℝ} {n : ℕ} (t : PlaneTree) (ht : t.size = n) :
    residualBad γ δ n (alignedCounts t.degrees) ↔
      ∃ k : ℕ, k ≤ n - 1 ∧ δ * n < |(tildeW t k : ℝ) + γ * k| := by
  unfold residualBad
  apply exists_congr
  intro k
  apply and_congr_right
  intro hk
  have htake : ((alignedCounts t.degrees).take k).map (fun d : ℕ => (d : ℤ) - 1) =
      (residualWord t).take k := by rw [List.map_take]; rfl
  rw [htake, ← tildeW_eq_residualWord_take t (by omega)]

private theorem unique_rotated_bad (γ δ : ℝ) (n : ℕ) (ds : List ℕ) (i : ℕ) :
    (uniqueDegree (ds.rotate i) ∧ residualBad γ δ n (alignedCounts (ds.rotate i))) ↔
      (uniqueDegree ds ∧ residualBad γ δ n (alignedCounts ds)) := by
  have hu : uniqueDegree (ds.rotate i) ↔ uniqueDegree ds :=
    uniqueDegree_perm (List.rotate_perm ds i)
  by_cases h : uniqueDegree ds
  · have hr : uniqueDegree (ds.rotate i) := hu.mpr h
    simp only [h, hr, true_and]
    rw [alignedCounts_rotate h i]
  · have hr : ¬uniqueDegree (ds.rotate i) := fun hd => h (hu.mp hd)
    simp [h, hr]

private theorem measureReal_le_add_tvDist {Ω : Type*} [MeasurableSpace Ω]
    (P Q : Measure Ω) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (A : Set Ω) (hA : MeasurableSet A) :
    P.real A ≤ Q.real A + tvDist P Q := by
  let V := P.toSignedMeasure - Q.toSignedMeasure
  have hv : ENNReal.ofReal |P.real A - Q.real A| ≤ etvDist P Q := by
    rw [etvDist_eq_etvDist_toSignedMeasure, VectorMeasure.etvDist]
    change _ ≤ V.variation Set.univ
    rw [← Measure.toSignedMeasure_sub_apply hA, ← Real.enorm_eq_ofReal_abs]
    exact (V.enorm_measure_le_variation A).trans (measure_mono (Set.subset_univ A))
  have hv' := ENNReal.toReal_mono (etvDist_ne_top P Q) hv
  rw [ENNReal.toReal_ofReal (abs_nonneg _), ← tvDist] at hv'
  linarith [le_abs_self (P.real A - Q.real A)]

private theorem abs_measureReal_sub_le_tvDist {Ω : Type*} [MeasurableSpace Ω]
    (P Q : Measure Ω) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (A : Set Ω) (hA : MeasurableSet A) :
    |P.real A - Q.real A| ≤ tvDist P Q := by
  have h1 := measureReal_le_add_tvDist P Q A hA
  have h2 := measureReal_le_add_tvDist Q P A hA
  rw [tvDist_comm] at h2
  rw [abs_le]
  constructor <;> linarith

private theorem residual_bad_difference_bound (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (γ δ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    |((bienaymeLaw μ)[|sizeEvent n]).real
        (finiteDegreeEvent fun ds => residualBad γ δ n (alignedCounts ds)) -
      (Measure.pi fun _ : Fin (n - 1) => incrementLaw μ).real
        {z | vectorBad γ δ n z}| ≤
    (1 - ((bienaymeLaw μ)[|sizeEvent n]).real (finiteDegreeEvent uniqueDegree)) +
      tvDist ((bridgeCountsLaw μ n).map (deletedIncrements n))
        (Measure.pi fun _ : Fin (n - 1) => incrementLaw μ) := by
  cases n with
  | zero => omega
  | succ m =>
    let T := (bienaymeLaw μ)[|sizeEvent (m + 1)]
    let B := bridgeCountsLaw μ (m + 1)
    let R := B.map (deletedIncrements (m + 1))
    let I := Measure.pi fun _ : Fin m => incrementLaw μ
    let D : Set Tree := finiteDegreeEvent fun ds => residualBad γ δ (m + 1) (alignedCounts ds)
    let U : Set Tree := finiteDegreeEvent uniqueDegree
    let E : Set (Fin (m + 1) → ℕ) :=
      {ω | residualBad γ δ (m + 1) (deleteMaxCounts (List.ofFn ω))}
    let V : Set (Fin (m + 1) → ℕ) := {ω | uniqueDegree (List.ofFn ω)}
    let F : Set (Fin m → ℤ) := {z | vectorBad γ δ (m + 1) z}
    let _ : IsZeroOrProbabilityMeasure T := by dsimp [T]; infer_instance
    let _ : IsZeroOrProbabilityMeasure B := by
      dsimp [B]
      unfold bridgeCountsLaw
      infer_instance
    let _ : IsProbabilityMeasure (incrementLaw μ) := by unfold incrementLaw; infer_instance
    let _ : IsFiniteMeasure R := by
      dsimp [R]
      infer_instance
    let _ : IsFiniteMeasure I := by dsimp [I]; infer_instance
    have hUV : T.real U = B.real V := by
      apply congrArg ENNReal.toReal
      exact (bridge_degree_permutation_event μ uniqueDegree
        (fun ds es hp => uniqueDegree_perm hp)).symm
    have hsetT : D ∩ U = finiteDegreeEvent
        (fun ds => uniqueDegree ds ∧ residualBad γ δ (m + 1) (alignedCounts ds)) := by
      ext T
      simp only [D, U, finiteDegreeEvent, BGW.StableTrees.LeafConditioning.finiteTreeEvent,
        Set.mem_inter_iff]
      constructor
      · rintro ⟨⟨t, rfl, hr⟩, ⟨u, hu, huq⟩⟩
        have htu : u = t := PlaneTree.toLocallyFinite_injective hu
        subst u
        exact ⟨t, rfl, huq, hr⟩
      · rintro ⟨t, rfl, hu, hr⟩
        exact ⟨⟨t, rfl, hr⟩, ⟨t, rfl, hu⟩⟩
    have hrot : B {ω | uniqueDegree (List.ofFn ω) ∧
        residualBad γ δ (m + 1) (alignedCounts (List.ofFn ω))} = T (D ∩ U) := by
      rw [hsetT]
      exact bridge_degree_rotation_event (n := m + 1) μ
        (fun ds => uniqueDegree ds ∧ residualBad γ δ (m + 1) (alignedCounts ds))
        (unique_rotated_bad γ δ (m + 1))
    have hsetB : E ∩ V = {ω | uniqueDegree (List.ofFn ω) ∧
        residualBad γ δ (m + 1) (deleteMaxCounts (List.ofFn ω))} := by
      ext ω
      simp only [E, V, Set.mem_inter_iff, Set.mem_ofPred_eq, and_comm]
    have halign : B {ω | uniqueDegree (List.ofFn ω) ∧
        residualBad γ δ (m + 1) (alignedCounts (List.ofFn ω))} = B (E ∩ V) := by
      rw [hsetB]
      exact bridge_alignedCounts_event (m := m) μ (residualBad γ δ (m + 1))
    have hinter : T.real (D ∩ U) = B.real (E ∩ V) := by
      apply congrArg ENNReal.toReal
      rw [← hrot, halign]
    have hfirst : |T.real D - B.real E| ≤ 1 - T.real U := by
      exact abs_measureReal_sub_le T B
        (BGW.StableTrees.LeafConditioning.measurableSet_finiteTreeEvent _) (Set.to_countable _).measurableSet hinter hUV
    have hmap : R.real F = B.real E := by
      rw [show R.real F = B.real ((deletedIncrements (m + 1)) ⁻¹' F) from
        map_measureReal_apply (measurable_of_countable _) (Set.to_countable _).measurableSet]
      congr 1
      ext ω
      dsimp [F, E]
      exact (residualBad_delete_iff γ δ ω).symm
    have htv : |R.real F - I.real F| ≤ tvDist R I :=
      abs_measureReal_sub_le_tvDist R I F (Set.to_countable _).measurableSet
    calc
      |T.real D - I.real F| ≤ |T.real D - B.real E| + |B.real E - I.real F| := abs_sub_le _ _ _
      _ ≤ (1 - T.real U) + tvDist R I := by
        apply add_le_add hfirst
        rw [← hmap]
        exact htv

private theorem tendsto_iid_vectorBad {μ : Measure ℕ} {θ : ℝ} {L : ℝ → ℝ}
    [IsProbabilityMeasure μ] (h : IsNongenericLaw μ θ L) {γ : ℝ}
    (hγ : ∫ k, (k : ℝ) ∂μ = 1 - γ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ => (Measure.pi fun _ : Fin (n - 1) => incrementLaw μ).real
      {z | vectorBad γ δ n z}) atTop (𝓝 0) := by
  let ρ : Measure ℝ := (incrementLaw μ).map (fun z : ℤ => (z : ℝ))
  let _ : IsProbabilityMeasure (incrementLaw μ) := by unfold incrementLaw; infer_instance
  let _ : IsProbabilityMeasure ρ := by dsimp [ρ]; infer_instance
  obtain ⟨hint, hmean⟩ := BGW.LocallyFinite.NongenericAttachedForest.increment_integrable_mean h hγ
  have hintReal : Integrable (fun x : ℝ => x) ρ := by
    exact (integrable_map_measure measurable_id.aestronglyMeasurable
      (measurable_of_countable _).aemeasurable).2 hint
  have hmeanReal : ∫ x, x ∂ρ = -γ := by
    calc
      (∫ x, x ∂ρ) = ∫ z, (z : ℝ) ∂incrementLaw μ := by
        exact integral_map_of_stronglyMeasurable (μ := incrementLaw μ)
          (φ := fun z : ℤ => (z : ℝ)) (f := fun x : ℝ => x)
          (measurable_of_countable _) measurable_id.stronglyMeasurable
      _ = -γ := hmean
  have hreal := tendsto_pi_maxPrefix ρ hintReal δ hδ
  apply hreal.congr'
  filter_upwards [] with n
  let C : (Fin (n - 1) → ℤ) → (Fin (n - 1) → ℝ) := fun z i => (z i : ℝ)
  have hpi : (Measure.pi fun _ : Fin (n - 1) => incrementLaw μ).map C =
      Measure.pi fun _ : Fin (n - 1) => ρ := by
    exact Measure.pi_map_pi (fun _ => (measurable_of_countable _).aemeasurable)
  rw [← hpi]
  change (Measure.map C (Measure.pi fun _ : Fin (n - 1) => incrementLaw μ)).real
    {z | realVectorBad (∫ x, x ∂ρ) δ n z} = _
  rw [map_measureReal_apply (f := C)
    (Measurable.of_eval fun i => (measurable_of_countable _).comp (measurable_pi_apply i))
    (measurableSet_realVectorBad _ _ _)]
  congr 1
  ext z
  change realVectorBad (∫ x, x ∂ρ) δ n (C z) ↔ vectorBad γ δ n z
  rw [hmeanReal]
  unfold vectorBad realVectorBad
  apply exists_congr
  intro k
  apply and_congr_right
  intro hk
  have hsum : (∑ i ∈ Finset.univ.filter (fun i : Fin (n - 1) => (i : ℕ) < k),
      (z i : ℝ)) = (((∑ i ∈ Finset.univ.filter
        (fun i : Fin (n - 1) => (i : ℕ) < k), z i) : ℤ) : ℝ) := by simp
  rw [hsum]
  push_cast
  ring_nf

private theorem tendsto_residualBad {μ : Measure ℕ} {θ : ℝ} {L : ℝ → ℝ}
    [IsProbabilityMeasure μ] (h : IsNongenericLaw μ θ L) {γ : ℝ}
    (hγ : ∫ k, (k : ℝ) ∂μ = 1 - γ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ => ((bienaymeLaw μ)[|sizeEvent n]).real
      (finiteDegreeEvent fun ds => residualBad γ δ n (alignedCounts ds))) atTop (𝓝 0) := by
  let T (n : ℕ) := ((bienaymeLaw μ)[|sizeEvent n]).real
      (finiteDegreeEvent fun ds => residualBad γ δ n (alignedCounts ds))
  let I (n : ℕ) := (Measure.pi fun _ : Fin (n - 1) => incrementLaw μ).real
      {z | vectorBad γ δ n z}
  have hUset : finiteDegreeEvent uniqueDegree =
      BGW.StableTrees.LeafConditioning.finiteTreeEvent
        (fun t : PlaneTree => t.maximalVertices.card = 1) := by
    change BGW.StableTrees.LeafConditioning.finiteTreeEvent
      (fun t : PlaneTree => uniqueDegree t.degrees) = _
    congr 1
    funext t
    exact propext (uniqueDegree_tree t)
  have hu : Tendsto (fun n : ℕ => 1 - ((bienaymeLaw μ)[|sizeEvent n]).real
      (finiteDegreeEvent uniqueDegree)) atTop (𝓝 0) := by
    simpa only [hUset, sub_self] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub (nongeneric_uniqueMaxDegree h)
  have herr : Tendsto (fun n : ℕ =>
      (1 - ((bienaymeLaw μ)[|sizeEvent n]).real (finiteDegreeEvent uniqueDegree)) +
        tvDist ((bridgeCountsLaw μ n).map (deletedIncrements n))
          (Measure.pi fun _ : Fin (n - 1) => incrementLaw μ)) atTop (𝓝 0) := by
    simpa only [zero_add] using hu.add h.tendsto_tvDist_deletedIncrements
  have hdiff : Tendsto (fun n => T n - I n) atTop (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ herr
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hb := residual_bad_difference_bound μ γ δ (Nat.succ_le_of_lt hn)
    simpa only [Real.dist_eq, sub_zero] using hb
  have hi := tendsto_iid_vectorBad h hγ hδ
  have hout := hdiff.add hi
  simpa only [T, I, sub_add_cancel, zero_add] using hout

private theorem condProb_nonneg (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (n : ℕ) (Q : PlaneTree → Prop) : 0 ≤ condProb μ n Q := by
  rw [Bridge.condProb_eq]
  exact measureReal_nonneg

private theorem condProb_mono_on_size (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {n : ℕ} {Q R : PlaneTree → Prop} (h : ∀ t : PlaneTree, t.size = n → Q t → R t) :
    condProb μ n Q ≤ condProb μ n R := by
  rw [Bridge.condProb_eq, Bridge.condProb_eq]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [ProbabilityTheory.ae_cond_mem (measurableSet_sizeEvent n)] with T hT hQ
  obtain ⟨t, ht, rfl⟩ := (sizeEvent_eq_image n ▸ hT)
  have hQ' : Q t := (BGW.StableTrees.LeafConditioning.toLocallyFinite_mem_finiteTreeEvent_iff
    Q t).mp hQ
  exact (BGW.StableTrees.LeafConditioning.toLocallyFinite_mem_finiteTreeEvent_iff R t).mpr
    (h t ht hQ')

private theorem condProb_ae_eq_on_size (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {n : ℕ} {Q R : PlaneTree → Prop} (h : ∀ t : PlaneTree, t.size = n → (Q t ↔ R t)) :
    condProb μ n Q = condProb μ n R := by
  exact le_antisymm (condProb_mono_on_size μ fun t ht hqr => (h t ht).mp hqr)
    (condProb_mono_on_size μ fun t ht hqr => (h t ht).mpr hqr)

private theorem tendsto_condProb_residualBad {μ : Measure ℕ} {θ : ℝ} {L : ℝ → ℝ}
    [IsProbabilityMeasure μ] (h : IsNongenericLaw μ θ L) {γ : ℝ}
    (hγ : ∫ k, (k : ℝ) ∂μ = 1 - γ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ => condProb μ n fun t =>
      ∃ k : ℕ, k ≤ n - 1 ∧ δ * n < |(tildeW t k : ℝ) + γ * k|) atTop (𝓝 0) := by
  apply (tendsto_residualBad h hγ hδ).congr'
  filter_upwards [] with n
  rw [Bridge.condProb_eq]
  apply measureReal_congr
  filter_upwards [ProbabilityTheory.ae_cond_mem (measurableSet_sizeEvent n)] with T hT
  obtain ⟨t, ht, rfl⟩ := (sizeEvent_eq_image n ▸ hT)
  rw [toLocallyFinite_mem_finiteDegreeEvent_iff,
    BGW.StableTrees.LeafConditioning.toLocallyFinite_mem_finiteTreeEvent_iff]
  exact propext (residualBad_aligned_iff t ht)

private theorem tendsto_firstMaxIndex_div {μ : Measure ℕ} {θ : ℝ} {L : ℝ → ℝ}
    [IsProbabilityMeasure μ] (hL : IsNongenericLaw μ θ L) {δ : ℝ}
    (hδ : 0 < δ) :
    Tendsto (fun n : ℕ => condProb μ n fun t => δ * n < firstMaxIndex t) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨J, hJ0, hJ⟩ := BGW.Spine.CondensationDepthAuxProbability.eventually_first_index_tail_lt
    hL 0 hε
  have hlarge : ∀ᶠ n : ℕ in atTop, (J : ℝ) < δ * n :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop hδ).eventually_gt_atTop J
  filter_upwards [hJ, hlarge] with n hn hJn
  have hle : condProb μ n (fun t => δ * n < firstMaxIndex t) ≤
      condProb μ n (fun t => J < firstMaxIndex t) := by
    apply condProb_mono_on_size
    intro t ht hlt
    exact_mod_cast (show (J : ℝ) < firstMaxIndex t from hJn.trans hlt)
  have heq : condProb μ n (fun t => J < firstMaxIndex t) =
      ((bienaymeLaw μ)[|sizeEvent n]).real
        (BGW.StableTrees.LeafConditioning.finiteTreeEvent
          fun t => J < BGW.LocallyFinite.firstMaxIndex t.degrees) := by
    rw [Bridge.condProb_eq]
    apply measureReal_congr
    filter_upwards with T
    apply propext
    constructor
    · rintro ⟨t, rfl, ht⟩
      refine ⟨t, rfl, ?_⟩
      change J < BGW.LocallyFinite.firstMaxIndex t.degrees
      simpa only [← Bridge.firstMaxIndex_eq] using ht
    · rintro ⟨t, rfl, ht⟩
      refine ⟨t, rfl, ?_⟩
      change J < firstMaxIndex t
      simpa only [Bridge.firstMaxIndex_eq] using ht
  rw [heq] at hle
  simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (condProb_nonneg μ n _)] using
    hle.trans_lt hn

private theorem flatMap_intCast (l : List ℤ) :
    List.flatMap (fun a : ℤ => pure (a : ℝ)) l = List.map (fun a : ℤ => (a : ℝ)) l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons, List.map_cons, ih]
    change [(a : ℝ)] ++ List.map (fun a : ℤ => (a : ℝ)) l = _
    rfl

private theorem abs_foldr_max_le (l : List ℝ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ a ∈ l, |a| ≤ C) : |l.foldr max 0| ≤ C := by
  have hnonneg : ∀ l : List ℝ, 0 ≤ l.foldr max 0 := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih => exact le_max_of_le_right ih
  induction l with
  | nil => simpa using hC
  | cons a l ih =>
    have ha := h a (by simp)
    have hl := ih (fun b hb => h b (by simp [hb]))
    have hmax : max a (l.foldr max 0) ≤ C :=
      max_le ((le_abs_self a).trans ha) ((le_abs_self (l.foldr max 0)).trans hl)
    have hn : 0 ≤ max a (l.foldr max 0) := hnonneg (a :: l)
    simpa only [List.foldr_cons, abs_of_nonneg hn] using hmax

private theorem first_part {μ : Measure ℕ} {θ : ℝ} {L : ℝ → ℝ}
    [IsProbabilityMeasure μ] (h : IsNongenericLaw μ θ L) {γ : ℝ}
    (hγ : ∫ k, (k : ℝ) ∂μ = 1 - γ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => condProb μ n fun t =>
      ε < |(((List.range (firstMaxIndex t + 1)).map (lukasiewicz t)).foldr max 0 : ℝ) / n|)
      atTop (𝓝 0) := by
  have hγpos : 0 < γ := BGW.LocallyFinite.NongenericAttachedForest.gamma_pos h hγ
  let δ := ε / (2 * (2 + γ))
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hR := tendsto_condProb_residualBad h hγ hδ
  have hU := tendsto_firstMaxIndex_div h hδ
  apply squeeze_zero' (Eventually.of_forall fun n => condProb_nonneg μ n _) ?_ <|
    (by simpa only [zero_add] using hR.add hU)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hbound : condProb μ n (fun t =>
      ε < |(((List.range (firstMaxIndex t + 1)).map (lukasiewicz t)).foldr max 0 : ℝ) / n|) ≤
    condProb μ n (fun t =>
      (∃ k : ℕ, k ≤ n - 1 ∧ δ * n < |(tildeW t k : ℝ) + γ * k|) ∨
        δ * n < firstMaxIndex t) := by
    apply condProb_mono_on_size
    intro t ht hbad
    by_contra hg
    push Not at hg
    have hres : ∀ k ≤ t.size - 1, |(tildeW t k : ℝ) + γ * k| ≤ δ * t.size := by
      intro k hk
      rw [ht] at hk ⊢
      exact hg.1 k hk
    have hUt : (firstMaxIndex t : ℝ) ≤ δ * t.size := by rw [ht]; exact hg.2
    have hp := abs_foldr_max_le
      (((List.range (firstMaxIndex t + 1)).map (fun i => (lukasiewicz t i : ℝ))))
      (show 0 ≤ (2 + γ) * δ * t.size by positivity)
      (fun a ha => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
        have hiU : i ≤ firstMaxIndex t := by
          have hi' := List.mem_range.mp hi
          omega
        exact max_prefix_le_of_residual hγpos t hres hUt i hiU)
    rw [abs_div, abs_of_pos hnR] at hbad
    rw [List.bind_eq_flatMap, flatMap_intCast, List.map_map] at hbad
    simp only [Function.comp_def] at hbad
    have heq : (2 + γ) * δ * (n : ℝ) = ε * n / 2 := by
      dsimp [δ]
      field_simp
    rw [ht, heq] at hp
    have hlt : |(((List.range (firstMaxIndex t + 1)).map
        (fun i => (lukasiewicz t i : ℝ))).foldr max 0)| / (n : ℝ) ≤ ε / 2 :=
      (div_le_iff₀ hnR).2 (by
      calc
        _ ≤ ε * (n : ℝ) / 2 := hp
        _ = ε / 2 * n := by ring)
    linarith
  calc
    _ ≤ _ := hbound
    _ ≤ condProb μ n (fun t =>
        ∃ k : ℕ, k ≤ n - 1 ∧ δ * n < |(tildeW t k : ℝ) + γ * k|) +
      condProb μ n (fun t => δ * n < firstMaxIndex t) := by
      rw [Bridge.condProb_eq, Bridge.condProb_eq, Bridge.condProb_eq]
      have hset : (BGW.StableTrees.LeafConditioning.finiteTreeEvent fun t =>
          (∃ k : ℕ, k ≤ n - 1 ∧ δ * n < |(tildeW t k : ℝ) + γ * k|) ∨
            δ * n < firstMaxIndex t) =
        (BGW.StableTrees.LeafConditioning.finiteTreeEvent fun t =>
          ∃ k : ℕ, k ≤ n - 1 ∧ δ * n < |(tildeW t k : ℝ) + γ * k|) ∪
        (BGW.StableTrees.LeafConditioning.finiteTreeEvent fun t => δ * n < firstMaxIndex t) := by
        ext T
        simp only [BGW.StableTrees.LeafConditioning.finiteTreeEvent, Set.mem_union]
        constructor
        · rintro ⟨t, rfl, h | h⟩
          · exact Or.inl ⟨t, rfl, h⟩
          · exact Or.inr ⟨t, rfl, h⟩
        · rintro (⟨t, rfl, h⟩ | ⟨t, rfl, h⟩)
          · exact ⟨t, rfl, Or.inl h⟩
          · exact ⟨t, rfl, Or.inr h⟩
      rw [hset]
      exact measureReal_union_le _ _

private theorem lukasiewicz_clamped (t : PlaneTree) {k : ℕ}
    (hk : k ≤ t.size) (hkU : firstMaxIndex t + 1 ≤ k) :
    lukasiewicz t k = lukasiewicz t (firstMaxIndex t) + maxDegree t - 1 +
      tildeW t (k - firstMaxIndex t - 1) := by
  have hU := firstMaxIndex_lt t
  have hj : firstMaxIndex t + (k - firstMaxIndex t - 1) < t.size := by omega
  rw [tildeW_eq_original_sub t hj]
  have hk' : firstMaxIndex t + (k - firstMaxIndex t - 1) + 1 = k := by omega
  rw [hk', lukasiewicz_succ t hU, degree_firstMaxIndex]
  ring

private def pathIndex (n : ℕ) (t : PlaneTree) (s : Set.Icc (0 : ℝ) 1) : ℕ :=
  max ⌊(n : ℝ) * s⌋₊ (firstMaxIndex t + 1)

private theorem pathIndex_mem (n : ℕ) (t : PlaneTree) (ht : t.size = n)
    (s : Set.Icc (0 : ℝ) 1) :
    pathIndex n t s ≤ n ∧ firstMaxIndex t + 1 ≤ pathIndex n t s := by
  have hiR : (⌊(n : ℝ) * (s : ℝ)⌋₊ : ℝ) ≤ n := by
    calc
      (⌊(n : ℝ) * (s : ℝ)⌋₊ : ℝ) ≤ (n : ℝ) * s :=
        Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) s.2.1)
      _ ≤ (n : ℝ) * 1 := mul_le_mul_of_nonneg_left s.2.2 (Nat.cast_nonneg _)
      _ = n := mul_one _
  have hi : ⌊(n : ℝ) * (s : ℝ)⌋₊ ≤ n := by exact_mod_cast hiR
  have hU : firstMaxIndex t + 1 ≤ n := by
    have hlt := firstMaxIndex_lt t
    omega
  exact ⟨max_le hi hU, le_max_right _ _⟩

private theorem lukasiewicz_pathIndex (n : ℕ) (t : PlaneTree) (ht : t.size = n)
    (s : Set.Icc (0 : ℝ) 1) :
    lukasiewicz t (pathIndex n t s) = lukasiewicz t (firstMaxIndex t) + maxDegree t - 1 +
      tildeW t (pathIndex n t s - firstMaxIndex t - 1) := by
  obtain ⟨hk, hkU⟩ := pathIndex_mem n t ht s
  exact lukasiewicz_clamped t (by simpa [ht] using hk) hkU

private theorem pathIndex_residual_le (n : ℕ) (t : PlaneTree) (ht : t.size = n)
    (s : Set.Icc (0 : ℝ) 1) : pathIndex n t s - firstMaxIndex t - 1 ≤ n - 1 := by
  obtain ⟨hk, hkU⟩ := pathIndex_mem n t ht s
  omega

private theorem linear_grid_error {γ : ℝ} (hγ : 0 < γ) {n : ℕ} (hn : 0 < n)
    (t : PlaneTree) (ht : t.size = n) (s : Set.Icc (0 : ℝ) 1) :
    |γ * ((n - (pathIndex n t s - firstMaxIndex t - 1) : ℕ) : ℝ) / n -
      γ * (1 - s)| ≤ γ * (firstMaxIndex t + 2) / n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hfloor0 : (⌊(n : ℝ) * (s : ℝ)⌋₊ : ℝ) ≤ (n : ℝ) * s :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) s.2.1)
  have hfloor1 : (n : ℝ) * s < ⌊(n : ℝ) * (s : ℝ)⌋₊ + 1 := by
    exact_mod_cast Nat.lt_floor_add_one ((n : ℝ) * (s : ℝ))
  have hfloor_div0 : (⌊(n : ℝ) * (s : ℝ)⌋₊ : ℝ) / n ≤ (s : ℝ) :=
    (div_le_iff₀ hnR).2 (by simpa only [mul_comm] using hfloor0)
  have hfloor_div1 : (s : ℝ) < (⌊(n : ℝ) * (s : ℝ)⌋₊ + 1) / n := by
    apply (lt_div_iff₀ hnR).2
    simpa only [mul_comm, Nat.cast_add, Nat.cast_one] using hfloor1
  by_cases h : firstMaxIndex t + 1 ≤ ⌊(n : ℝ) * (s : ℝ)⌋₊
  · have hidx : pathIndex n t s = ⌊(n : ℝ) * (s : ℝ)⌋₊ := max_eq_left h
    have hj : pathIndex n t s - firstMaxIndex t - 1 =
        ⌊(n : ℝ) * (s : ℝ)⌋₊ - firstMaxIndex t - 1 := by rw [hidx]
    have hq : (n - (pathIndex n t s - firstMaxIndex t - 1) : ℕ) =
        n - ⌊(n : ℝ) * (s : ℝ)⌋₊ + firstMaxIndex t + 1 := by
      obtain ⟨hk, hkU⟩ := pathIndex_mem n t ht s
      omega
    rw [hq]
    have hi : ⌊(n : ℝ) * (s : ℝ)⌋₊ ≤ n := by
      have hx : (⌊(n : ℝ) * (s : ℝ)⌋₊ : ℝ) ≤ n := hfloor0.trans (by nlinarith [s.2.2])
      exact_mod_cast hx
    have hreal : ((n - ⌊(n : ℝ) * (s : ℝ)⌋₊ + firstMaxIndex t + 1 : ℕ) : ℝ) =
        (n : ℝ) - ⌊(n : ℝ) * (s : ℝ)⌋₊ + firstMaxIndex t + 1 := by
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_one, Nat.cast_sub hi]
    rw [hreal]
    rw [abs_le]
    constructor <;> field_simp [hnR.ne'] <;>
      nlinarith [hfloor0, hfloor1, s.2.1, s.2.2, (show (0 : ℝ) ≤ firstMaxIndex t by positivity)]
  · have hlt : ⌊(n : ℝ) * (s : ℝ)⌋₊ < firstMaxIndex t + 1 := Nat.lt_of_not_ge h
    have hidx : pathIndex n t s = firstMaxIndex t + 1 := max_eq_right hlt.le
    have hj : pathIndex n t s - firstMaxIndex t - 1 = 0 := by rw [hidx]; omega
    rw [hj, Nat.sub_zero]
    have hs : (s : ℝ) < (firstMaxIndex t + 2) / n := by
      calc
        (s : ℝ) < (⌊(n : ℝ) * (s : ℝ)⌋₊ + 1) / n := hfloor_div1
        _ ≤ (firstMaxIndex t + 2) / n := by
          apply div_le_div_of_nonneg_right _ hnR.le
          exact_mod_cast (show ⌊(n : ℝ) * (s : ℝ)⌋₊ + 1 ≤ firstMaxIndex t + 2 by omega)
    rw [show γ * (n : ℝ) / n = γ by field_simp [hnR.ne']]
    have hs' := (lt_div_iff₀ hnR).mp hs
    rw [abs_le]
    constructor <;> field_simp [hnR.ne'] <;> nlinarith [s.2.1, mul_pos hγ hnR]

private theorem modified_pointwise_error {γ δ : ℝ} (hγ : 0 < γ) {n : ℕ} (hn : 0 < n)
    (t : PlaneTree) (ht : t.size = n)
    (hres : ∀ k ≤ n - 1, |(tildeW t k : ℝ) + γ * k| ≤ δ * n)
    (hUt : (firstMaxIndex t : ℝ) ≤ δ * n)
    (hdeg : |(maxDegree t : ℝ) / (γ * n) - 1| ≤ δ)
    (s : Set.Icc (0 : ℝ) 1) :
    dist (stepPath n (fun i => (lukasiewicz t (max i (firstMaxIndex t + 1)) : ℝ) / n) s)
      (linearPath γ s) ≤ (3 + 3 * γ) * δ + (1 + 2 * γ) / n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hγn : (0 : ℝ) < γ * n := mul_pos hγ hnR
  have hres' : ∀ k ≤ t.size - 1, |(tildeW t k : ℝ) + γ * k| ≤ δ * t.size := by
    intro k hk
    rw [ht] at hk ⊢
    exact hres k hk
  have hUt' : (firstMaxIndex t : ℝ) ≤ δ * t.size := by rw [ht]; exact hUt
  have hWU := max_prefix_le_of_residual hγ t hres' hUt' (firstMaxIndex t) le_rfl
  rw [ht] at hWU
  have hdeg' : |(maxDegree t : ℝ) - γ * n| ≤ δ * (γ * n) := by
    have heq : (maxDegree t : ℝ) / (γ * n) - 1 =
        ((maxDegree t : ℝ) - γ * n) / (γ * n) := by field_simp [hγn.ne']
    rw [heq, abs_div, abs_of_pos hγn] at hdeg
    exact (div_le_iff₀ hγn).mp hdeg
  let j := pathIndex n t s - firstMaxIndex t - 1
  have hj : j ≤ n := (pathIndex_residual_le n t ht s).trans (Nat.sub_le n 1)
  have hresj : |(tildeW t j : ℝ) + γ * j| ≤ δ * n := hres j (pathIndex_residual_le n t ht s)
  have hpath : lukasiewicz t (pathIndex n t s) =
      lukasiewicz t (firstMaxIndex t) + maxDegree t - 1 + tildeW t j := by
    exact lukasiewicz_pathIndex n t ht s
  let L := γ * ((n - j : ℕ) : ℝ) / n
  let A := (lukasiewicz t (firstMaxIndex t) : ℝ) + ((maxDegree t : ℝ) - γ * n) - 1 +
    ((tildeW t j : ℝ) + γ * j)
  have herror : (lukasiewicz t (pathIndex n t s) : ℝ) / n - L = A / n := by
    have hcast : ((n - j : ℕ) : ℝ) = (n : ℝ) - j := Nat.cast_sub hj
    dsimp [L, A]
    have hpathR : (lukasiewicz t (pathIndex n t s) : ℝ) =
        (lukasiewicz t (firstMaxIndex t) : ℝ) + (maxDegree t : ℝ) - 1 +
          (tildeW t j : ℝ) := by exact_mod_cast hpath
    rw [hpathR, hcast]
    field_simp [hnR.ne']
    ring
  have hAtri : |A| ≤ (3 + 2 * γ) * δ * n + 1 := by
    have htri : |A| ≤ |(lukasiewicz t (firstMaxIndex t) : ℝ)| +
        |(maxDegree t : ℝ) - γ * n| + 1 + |(tildeW t j : ℝ) + γ * j| := by
      dsimp [A]
      calc
        _ ≤ |(lukasiewicz t (firstMaxIndex t) : ℝ) + ((maxDegree t : ℝ) - γ * n) - 1| +
            |(tildeW t j : ℝ) + γ * j| := abs_add_le _ _
        _ ≤ (|(lukasiewicz t (firstMaxIndex t) : ℝ) + ((maxDegree t : ℝ) - γ * n)| + 1) +
            |(tildeW t j : ℝ) + γ * j| := by
          gcongr
          simpa using abs_sub ((lukasiewicz t (firstMaxIndex t) : ℝ) +
            ((maxDegree t : ℝ) - γ * n)) 1
        _ ≤ _ := by
          gcongr
          exact abs_add_le _ _
    calc
      |A| ≤ _ := htri
      _ ≤ (2 + γ) * δ * n + δ * (γ * n) + 1 + δ * n := by
        gcongr
      _ = (3 + 2 * γ) * δ * n + 1 := by ring
  have hfirst : |(lukasiewicz t (pathIndex n t s) : ℝ) / n - L| ≤
      (3 + 2 * γ) * δ + 1 / n := by
    rw [herror, abs_div, abs_of_pos hnR]
    apply (div_le_iff₀ hnR).2
    calc
      |A| ≤ (3 + 2 * γ) * δ * n + 1 := hAtri
      _ = ((3 + 2 * γ) * δ + 1 / n) * n := by field_simp [hnR.ne']
  have hgrid := linear_grid_error hγ hn t ht s
  have hUtdiv : (firstMaxIndex t : ℝ) / n ≤ δ := (div_le_iff₀ hnR).2 hUt
  have htime : γ * (firstMaxIndex t + 2) / n ≤ γ * δ + 2 * γ / n := by
    calc
      γ * (firstMaxIndex t + 2) / n = γ * ((firstMaxIndex t : ℝ) / n + 2 / n) := by ring
      _ ≤ γ * (δ + 2 / n) := by gcongr
      _ = γ * δ + 2 * γ / n := by ring
  change |(lukasiewicz t (pathIndex n t s) : ℝ) / n - γ * (1 - s)| ≤ _
  calc
    _ ≤ |(lukasiewicz t (pathIndex n t s) : ℝ) / n - L| + |L - γ * (1 - s)| :=
      abs_sub_le _ _ _
    _ ≤ ((3 + 2 * γ) * δ + 1 / n) + (γ * (firstMaxIndex t + 2) / n) :=
      add_le_add hfirst hgrid
    _ ≤ ((3 + 2 * γ) * δ + 1 / n) + (γ * δ + 2 * γ / n) := by gcongr
    _ = (3 + 3 * γ) * δ + (1 + 2 * γ) / n := by ring

private theorem modified_dist_error {γ δ : ℝ} (hγ : 0 < γ) {n : ℕ} (hn : 0 < n)
    (t : PlaneTree) (ht : t.size = n)
    (hres : ∀ k ≤ n - 1, |(tildeW t k : ℝ) + γ * k| ≤ δ * n)
    (hUt : (firstMaxIndex t : ℝ) ≤ δ * n)
    (hdeg : |(maxDegree t : ℝ) / (γ * n) - 1| ≤ δ)
    (hsmall : 1 ≤ δ * n) :
    dist (stepPath n (fun i => (lukasiewicz t (max i (firstMaxIndex t + 1)) : ℝ) / n))
      (linearPath γ) ≤ (4 + 5 * γ) * δ := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  apply (BGW.Skorokhod.dist_le_iSup_dist _ _).trans
  apply (ciSup_le fun s => modified_pointwise_error hγ hn t ht hres hUt hdeg s).trans
  have hdiv : (1 + 2 * γ) / (n : ℝ) ≤ (1 + 2 * γ) * δ :=
    (div_le_iff₀ hnR).2 (by
      have hh := mul_le_mul_of_nonneg_left hsmall (show 0 ≤ 1 + 2 * γ by positivity)
      nlinarith)
  linarith

private theorem condProb_or (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (n : ℕ) (Q R : PlaneTree → Prop) :
    condProb μ n (fun t => Q t ∨ R t) ≤ condProb μ n Q + condProb μ n R := by
  rw [Bridge.condProb_eq, Bridge.condProb_eq, Bridge.condProb_eq]
  have hset : (BGW.StableTrees.LeafConditioning.finiteTreeEvent fun t => Q t ∨ R t) =
      BGW.StableTrees.LeafConditioning.finiteTreeEvent Q ∪
        BGW.StableTrees.LeafConditioning.finiteTreeEvent R := by
    ext T
    simp only [BGW.StableTrees.LeafConditioning.finiteTreeEvent, Set.mem_union]
    constructor
    · rintro ⟨t, rfl, h | h⟩
      · exact Or.inl ⟨t, rfl, h⟩
      · exact Or.inr ⟨t, rfl, h⟩
    · rintro (⟨t, rfl, h⟩ | ⟨t, rfl, h⟩)
      · exact ⟨t, rfl, Or.inl h⟩
      · exact ⟨t, rfl, Or.inr h⟩
  rw [hset]
  exact measureReal_union_le _ _

private theorem tendsto_maxDegree_bad {μ : Measure ℕ} {θ : ℝ} {L : ℝ → ℝ}
    [IsProbabilityMeasure μ] (h : IsNongenericLaw μ θ L) {γ : ℝ}
    (hγ : ∫ k, (k : ℝ) ∂μ = 1 - γ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ => condProb μ n fun t =>
      δ < |(maxDegree t : ℝ) / (γ * n) - 1|) atTop (𝓝 0) := by
  apply (nongeneric_maxDegree_div_tendsto h hγ hδ).congr'
  filter_upwards [] with n
  rw [Bridge.condProb_eq]
  apply measureReal_congr
  filter_upwards with T
  apply propext
  constructor
  · rintro ⟨t, rfl, ht⟩
    refine ⟨t, rfl, ?_⟩
    change δ < |(maxDegree t : ℝ) / (γ * n) - 1|
    simpa only [Bridge.maxDegree_eq] using ht
  · rintro ⟨t, rfl, ht⟩
    refine ⟨t, rfl, ?_⟩
    change δ < |(t.maxDegree : ℝ) / (γ * n) - 1|
    simpa only [← Bridge.maxDegree_eq] using ht

private theorem tendsto_modified_dist {μ : Measure ℕ} {θ : ℝ} {L : ℝ → ℝ}
    [IsProbabilityMeasure μ] (h : IsNongenericLaw μ θ L) {γ : ℝ}
    (hγ : ∫ k, (k : ℝ) ∂μ = 1 - γ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => condProb μ n fun t =>
      ε < dist (stepPath n fun i =>
        (lukasiewicz t (max i (firstMaxIndex t + 1)) : ℝ) / n) (linearPath γ)) atTop (𝓝 0) := by
  have hγpos : 0 < γ := BGW.LocallyFinite.NongenericAttachedForest.gamma_pos h hγ
  let δ := ε / (2 * (4 + 5 * γ))
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hR := tendsto_condProb_residualBad h hγ hδ
  have hU := tendsto_firstMaxIndex_div h hδ
  have hD := tendsto_maxDegree_bad h hγ hδ
  apply squeeze_zero' (Eventually.of_forall fun n => condProb_nonneg μ n _) ?_ <|
    (by simpa only [zero_add] using hR.add (hU.add hD))
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop.const_mul_atTop hδ).eventually_ge_atTop 1] with n hn hsmall
  have hbound : condProb μ n (fun t =>
      ε < dist (stepPath n fun i =>
        (lukasiewicz t (max i (firstMaxIndex t + 1)) : ℝ) / n) (linearPath γ)) ≤
    condProb μ n (fun t =>
      (∃ k : ℕ, k ≤ n - 1 ∧ δ * n < |(tildeW t k : ℝ) + γ * k|) ∨
        (δ * n < firstMaxIndex t) ∨ δ < |(maxDegree t : ℝ) / (γ * n) - 1|) := by
    apply condProb_mono_on_size
    intro t ht hbad
    by_contra hg
    push Not at hg
    have hres : ∀ k ≤ n - 1, |(tildeW t k : ℝ) + γ * k| ≤ δ * n := by
      intro k hk
      exact hg.1 k hk
    have hUt : (firstMaxIndex t : ℝ) ≤ δ * n := hg.2.1
    have hdeg : |(maxDegree t : ℝ) / (γ * n) - 1| ≤ δ := hg.2.2
    have hd := modified_dist_error hγpos hn t ht hres hUt hdeg hsmall
    have heq : (4 + 5 * γ) * δ = ε / 2 := by
      dsimp [δ]
      field_simp
    rw [heq] at hd
    linarith
  calc
    _ ≤ _ := hbound
    _ ≤ condProb μ n (fun t =>
        ∃ k : ℕ, k ≤ n - 1 ∧ δ * n < |(tildeW t k : ℝ) + γ * k|) +
      condProb μ n (fun t =>
        (δ * n < firstMaxIndex t) ∨ δ < |(maxDegree t : ℝ) / (γ * n) - 1|) :=
      condProb_or μ n _ _
    _ ≤ condProb μ n (fun t =>
        ∃ k : ℕ, k ≤ n - 1 ∧ δ * n < |(tildeW t k : ℝ) + γ * k|) +
      (condProb μ n (fun t => δ * n < firstMaxIndex t) +
        condProb μ n (fun t => δ < |(maxDegree t : ℝ) / (γ * n) - 1|)) := by
      exact add_le_add (le_refl _) (condProb_or μ n
        (fun t => δ * n < firstMaxIndex t)
        (fun t => δ < |(maxDegree t : ℝ) / (γ * n) - 1|))


private theorem zero_atom_ne_zero {μ : Measure ℕ} {θ : ℝ} {L : ℝ → ℝ}
    [IsProbabilityMeasure μ] (h : IsNongenericLaw μ θ L) : μ {0} ≠ 0 := by
  intro h0
  have hint : Integrable (fun k : ℕ => (k : ℝ)) μ := by
    by_contra hn
    have hp := h.mean_pos
    rw [integral_undef hn] at hp
    exact (lt_irrefl 0 hp).elim
  have hle : (1 : ℝ) ≤ ∫ k, (k : ℝ) ∂μ := by
    calc
      (1 : ℝ) = ∫ _k : ℕ, (1 : ℝ) ∂μ := by simp
      _ ≤ ∫ k, (k : ℝ) ∂μ := by
        apply integral_mono_ae (integrable_const 1) hint
        have hae : ∀ᵐ k : ℕ ∂μ, k ≠ 0 := by simp [ae_iff, h0]
        filter_upwards [hae] with k hk
        have hk' : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
        exact_mod_cast hk'
  exact (not_le_of_gt h.mean_lt_one) hle

private theorem eventually_sizeEvent_ne_zero {μ : Measure ℕ} {θ : ℝ} {L : ℝ → ℝ}
    [IsProbabilityMeasure μ] (h : IsNongenericLaw μ θ L) :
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
    exact mul_ne_zero hμn (pow_ne_zero _ (zero_atom_ne_zero h))

private theorem sizeLaw_zeroOrProbability (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (n : ℕ) : IsZeroOrProbabilityMeasure (sizeConditionedPlaneTreeLaw μ n) := by
  by_cases hn : bienaymeLaw μ (sizeEvent n) = 0
  · have hz : sizeConditionedPlaneTreeLaw μ n = 0 := by
      rw [sizeConditionedPlaneTreeLaw_eq_map,
        cond_sizeEvent_eq_zero μ hn, Measure.map_zero]
    rw [hz]
    infer_instance
  · let _ : IsProbabilityMeasure (bienaymeLaw μ)[|sizeEvent n] :=
      isProbabilityMeasure_cond_sizeEvent μ hn
    rw [sizeConditionedPlaneTreeLaw_eq_map]
    infer_instance


local instance : MeasurableSpace PlaneTree := ⊤
local instance : MeasurableSingletonClass PlaneTree := ⟨fun _ => trivial⟩

private theorem condProb_eq_sizeLaw (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (n : ℕ) (Q : PlaneTree → Prop) :
    condProb μ n Q = (sizeConditionedPlaneTreeLaw μ n).real {t | Q t} := by
  rw [Bridge.condProb_eq, sizeConditionedPlaneTreeLaw_eq_map,
    map_measureReal_apply BGW.Looptrees.measurable_finiteTreeOrLeaf
      MeasurableSpace.measurableSet_top]
  apply measureReal_congr
  filter_upwards [ProbabilityTheory.ae_cond_mem (measurableSet_sizeEvent n)] with T hT
  obtain ⟨t, ht, rfl⟩ := (sizeEvent_eq_image n ▸ hT)
  apply propext
  constructor
  · intro h
    have hQ := (BGW.StableTrees.LeafConditioning.toLocallyFinite_mem_finiteTreeEvent_iff
      Q t).mp h
    simpa only [Set.mem_preimage, Set.mem_ofPred_eq,
      BGW.Looptrees.finiteTreeOrLeaf_toLocallyFinite] using hQ
  · intro h
    apply (BGW.StableTrees.LeafConditioning.toLocallyFinite_mem_finiteTreeEvent_iff Q t).mpr
    simpa only [Set.mem_preimage, Set.mem_ofPred_eq,
      BGW.Looptrees.finiteTreeOrLeaf_toLocallyFinite] using h

private theorem tendsto_integral_of_bad {Ω E : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (P : ℕ → Measure Ω) (hP : ∀ n, IsZeroOrProbabilityMeasure (P n))
    (X : ℕ → Ω → E) (hX : ∀ n, Measurable (X n)) (a : E)
    (huniv : ∀ᶠ n in atTop, (P n).real Set.univ = 1)
    (hprob : ∀ δ : ℝ, 0 < δ → Tendsto (fun n => (P n).real
      {x | δ < dist (X n x) a}) atTop (𝓝 0))
    (f : E →ᵇ ℝ) :
    Tendsto (fun n => ∫ x, f (X n x) ∂P n) atTop (𝓝 (f a)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ, hδ, hf⟩ := Metric.continuousAt_iff.mp (f.continuous.continuousAt (x := a))
    (ε / 3) (by positivity)
  let C := 2 * ‖f‖ + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hsmall := (hprob (δ / 2) (half_pos hδ)).eventually
    (eventually_lt_nhds (show 0 < ε / (3 * C) by positivity))
  filter_upwards [huniv, hsmall] with n hun hn
  let _ := hP n
  let B : Set Ω := {x | δ / 2 < dist (X n x) a}
  have hB : MeasurableSet B := measurableSet_lt measurable_const ((hX n).dist measurable_const)
  have hFn : Integrable (fun x => f (X n x)) (P n) :=
    Integrable.of_bound (f.continuous.measurable.comp (hX n)).aestronglyMeasurable ‖f‖
      (ae_of_all _ fun x => f.norm_coe_le_norm _)
  have hnorm (x : Ω) : ‖f (X n x) - f a‖ ≤ 2 * ‖f‖ := by
    calc
      ‖f (X n x) - f a‖ ≤ ‖f (X n x)‖ + ‖f a‖ := norm_sub_le _ _
      _ ≤ ‖f‖ + ‖f‖ := add_le_add (f.norm_coe_le_norm _) (f.norm_coe_le_norm _)
      _ = 2 * ‖f‖ := by ring
  have hnormInt : Integrable (fun x => ‖f (X n x) - f a‖) (P n) :=
    Integrable.of_bound (((f.continuous.measurable.comp (hX n)).sub_const (f a)).norm).aestronglyMeasurable
      (2 * ‖f‖) (ae_of_all _ fun x => by
        simpa only [Real.norm_eq_abs, abs_abs] using hnorm x)
  have hBint : Integrable (fun x => ε / 3 +
      (2 * ‖f‖) * B.indicator (fun _ => (1 : ℝ)) x) (P n) := by
    exact (integrable_const _).add (((integrable_const 1).indicator hB).const_mul _)
  have hpoint (x : Ω) : ‖f (X n x) - f a‖ ≤ ε / 3 +
      (2 * ‖f‖) * B.indicator (fun _ => (1 : ℝ)) x := by
    by_cases hx : x ∈ B
    · have hx' : δ / 2 < dist (X n x) a := hx
      simp only [B, Set.indicator_of_mem hx, mul_one]
      linarith [hnorm x, hε]
    · have hx' : dist (X n x) a ≤ δ / 2 := le_of_not_gt hx
      have hfx := hf (lt_of_le_of_lt hx' (half_lt_self hδ))
      simp only [B, Set.indicator_of_notMem hx, mul_zero, add_zero]
      rw [Real.norm_eq_abs, ← Real.dist_eq]
      exact hfx.le
  have hint : (∫ x, ‖f (X n x) - f a‖ ∂P n) ≤
      ε / 3 + (2 * ‖f‖) * (P n).real B := by
    calc
      _ ≤ ∫ x, (ε / 3 + (2 * ‖f‖) * B.indicator (fun _ => (1 : ℝ)) x) ∂P n :=
        integral_mono_ae hnormInt hBint (ae_of_all _ hpoint)
      _ = _ := by
        rw [integral_add (integrable_const _) (((integrable_const 1).indicator hB).const_mul _),
          integral_const_mul, integral_indicator hB, integral_const, integral_const, hun]
        simp
  have hbad : (2 * ‖f‖) * (P n).real B < ε / 3 := by
    have hCB : C * (P n).real B < ε / 3 := by
      calc
        C * (P n).real B < C * (ε / (3 * C)) := mul_lt_mul_of_pos_left hn hC
        _ = ε / 3 := by field_simp
    calc
      (2 * ‖f‖) * (P n).real B ≤ C * (P n).real B := by
        apply mul_le_mul_of_nonneg_right _ measureReal_nonneg
        dsimp [C]
        linarith [norm_nonneg f]
      _ < ε / 3 := hCB
  have hconst : (∫ _ : Ω, f a ∂P n) = f a := by simp [hun]
  rw [← hconst, Real.dist_eq, ← integral_sub hFn (integrable_const (f a))]
  calc
    |∫ x, (f (X n x) - f a) ∂P n| ≤ ∫ x, ‖f (X n x) - f a‖ ∂P n := by
      simpa only [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (μ := P n) (f := fun x => f (X n x) - f a))
    _ ≤ ε / 3 + (2 * ‖f‖) * (P n).real B := hint
    _ < ε := by linarith

private theorem second_part {μ : Measure ℕ} {θ : ℝ} {L : ℝ → ℝ}
    [IsProbabilityMeasure μ] (h : IsNongenericLaw μ θ L) {γ : ℝ}
    (hγ : ∫ k, (k : ℝ) ∂μ = 1 - γ)
    (f : Skorokhod.D 1 ℝ →ᵇ ℝ) :
    Tendsto (fun n : ℕ => condExpect μ n fun t =>
      f (stepPath n fun i => (lukasiewicz t (max i (firstMaxIndex t + 1)) : ℝ) / n)) atTop
      (𝓝 (f (linearPath γ))) := by
  let P : ℕ → Measure PlaneTree := fun n => sizeConditionedPlaneTreeLaw μ n
  let X : ℕ → PlaneTree → Skorokhod.D 1 ℝ := fun n t =>
    stepPath n fun i => (lukasiewicz t (max i (firstMaxIndex t + 1)) : ℝ) / n
  have huniv : ∀ᶠ n in atTop, (P n).real Set.univ = 1 := by
    filter_upwards [eventually_sizeEvent_ne_zero h] with n hn
    let _ : IsProbabilityMeasure (bienaymeLaw μ)[|sizeEvent n] :=
      isProbabilityMeasure_cond_sizeEvent μ hn
    have hPi : IsProbabilityMeasure (P n) := by
      dsimp [P]
      rw [sizeConditionedPlaneTreeLaw_eq_map]
      infer_instance
    exact probReal_univ
  have hprob : ∀ δ : ℝ, 0 < δ → Tendsto (fun n => (P n).real
      {t | δ < dist (X n t) (linearPath γ)}) atTop (𝓝 0) := by
    intro δ hδ
    apply (tendsto_modified_dist h hγ hδ).congr'
    filter_upwards [] with n
    exact condProb_eq_sizeLaw μ n _
  have hout := tendsto_integral_of_bad P (fun n => sizeLaw_zeroOrProbability μ n) X
    (fun n => measurable_of_countable _) (linearPath γ) huniv hprob f
  apply hout.congr'
  filter_upwards [] with n
  rw [Bridge.condExpect_eq_integral_of_bounded μ n
    (fun t => f (X n t)) ⟨‖f‖, fun _ => f.norm_coe_le_norm _⟩]

theorem main {μ : Measure ℕ} [IsProbabilityMeasure μ] {θ : ℝ} (hμ : HTheta μ θ) :
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => condProb μ n fun t =>
        ε < |(((List.range (firstMaxIndex t + 1)).map (lukasiewicz t)).foldr max 0 : ℝ) / n|)
        atTop (𝓝 0)) ∧
    ∀ f : Skorokhod.D 1 ℝ →ᵇ ℝ, Tendsto (fun n : ℕ => condExpect μ n fun t =>
        f (stepPath n fun i => (lukasiewicz t (max i (firstMaxIndex t + 1)) : ℝ) / n)) atTop
      (𝓝 (f (linearPath (1 - offspringMean μ)))) := by
  obtain ⟨L, hL⟩ := Bridge.exists_isNongenericLaw hμ
  let γ := 1 - offspringMean μ
  have hγ : ∫ k, (k : ℝ) ∂μ = 1 - γ := by
    simp [γ, offspringMean]
  exact ⟨fun _ hε => first_part hL hγ hε, fun f => second_part hL hγ f⟩

end
end NongenericBGWTrees.Proofs.Proposition2_4
