/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import NongenericBGWTrees.SectionDefs
public import NongenericBGWTrees.Bridge

/-! Proof of Proposition 1.4 via finite-dimensional Łukasiewicz excursion laws. -/

@[expose] public section

open MeasureTheory Filter Topology BGW ProbabilityTheory
open scoped BoundedContinuousFunction
open scoped ENNReal BigOperators

namespace NongenericBGWTrees.Proofs.Proposition1_4

private def firstCounts (n : ℕ) (k : ℕ → ℕ) : Fin n → ℕ := fun i => k i

private lemma measurable_firstCounts (n : ℕ) : Measurable (firstCounts n) := by
  exact Measurable.of_eval fun i => measurable_pi_apply i.val

private lemma map_firstCounts (ρ : Measure ℕ) [IsProbabilityMeasure ρ] (n : ℕ) :
    (offspringSeqLaw ρ).map (firstCounts n) = Measure.pi (fun _ : Fin n => ρ) := by
  let S := Finset.range n
  let e : Fin n ≃ S :=
    { toFun := fun j => ⟨j, Finset.mem_range.mpr j.isLt⟩
      invFun := fun j => ⟨j, Finset.mem_range.mp j.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let E := MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℕ) e.symm
  change (Measure.infinitePi (fun _ : ℕ => ρ)).map (E ∘ S.restrict) = _
  rw [← Measure.map_map E.measurable (Finset.measurable_restrict S),
    Measure.infinitePi_map_restrict]
  exact Measure.pi_map_piCongrLeft e.symm (fun _ => ρ)

private lemma walk_succ (k : ℕ → ℕ) (n : ℕ) :
    walk k (n + 1) = walk k n + ((k n : ℤ) - 1) := by
  simp only [walk, Finset.sum_range_succ]

private lemma walk_eq_sum_take_stepWord (k : ℕ → ℕ) {n i : ℕ} (hi : i ≤ n) :
    walk k i = ((stepWord (firstCounts n k)).take i).sum := by
  induction i with
  | zero => simp [walk]
  | succ i ih =>
    have hin : i < n := by omega
    rw [walk_succ, ih (by omega),
      List.sum_take_succ _ _ (by simp [stepWord]; omega)]
    simp [stepWord, firstCounts]

private lemma lukasiewicz_eq_sum_take_increments (t : PlaneTree) (i : ℕ) :
    lukasiewicz t i = (t.increments.take i).sum := by
  unfold lukasiewicz PlaneTree.increments
  generalize t.degrees = ds
  induction ds generalizing i with
  | nil => simp
  | cons d ds ih =>
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.take_succ_cons, List.map_cons, List.bind_eq_flatMap, List.flatMap_cons,
        show ∀ a : ℤ, (pure a : List ℤ) = [a] from fun _ => rfl, List.nil_append,
        List.cons_append, List.sum_cons]
      congr 1
      simpa only [List.map_eq_flatMap, List.bind_eq_flatMap, List.flatMap_append,
        List.sum_append, List.flatMap_singleton,
        show ∀ a : ℤ, (pure a : List ℤ) = [a] from fun _ => rfl] using ih i

private lemma isFirstHit_iff (k : ℕ → ℕ) (n : ℕ) :
    IsFirstHit k n ↔ firstCounts n k ∈ countExcursions n := by
  change IsFirstHit k n ↔ IsTreeExcursion (stepWord (firstCounts n k))
  rw [IsFirstHit]
  unfold IsTreeExcursion
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
      simp only [firstCounts]
      omega
    · calc
        (stepWord (firstCounts n k)).sum =
            ((stepWord (firstCounts n k)).take n).sum := by
          rw [List.take_of_length_le (by simp [stepWord])]
        _ = walk k n := (walk_eq_sum_take_stepWord k (le_refl n)).symm
        _ = -1 := h.1
    · intro i hi
      have hi_n : i < n := by simpa [stepWord] using hi
      rw [← walk_eq_sum_take_stepWord k hi_n.le]
      have hnonneg : ∀ m < n, 0 ≤ walk k m := by
        intro m
        induction m with
        | zero => simp [walk]
        | succ m ih =>
          intro hm
          have hprev : 0 ≤ walk k m := ih (by omega)
          have hge : -1 ≤ walk k (m + 1) := by
            rw [walk_succ]
            have hk : (0 : ℤ) ≤ k m := by omega
            omega
          have hne := h.2 (m + 1) hm
          omega
      exact hnonneg i hi_n
  · rintro ⟨-, hsum, hnonneg⟩
    constructor
    · calc
        walk k n = ((stepWord (firstCounts n k)).take n).sum :=
          walk_eq_sum_take_stepWord k (le_refl n)
        _ = (stepWord (firstCounts n k)).sum := by
          rw [List.take_of_length_le (by simp [stepWord])]
        _ = -1 := hsum
    · intro m hm hhit
      have hp := hnonneg m (by simpa [stepWord] using hm)
      rw [← walk_eq_sum_take_stepWord k hm.le, hhit] at hp
      omega

private lemma lukasiewicz_succ (t : PlaneTree) {i : ℕ} (hi : i < t.size) :
    lukasiewicz t (i + 1) = lukasiewicz t i + t.increments[i]'(by simpa using hi) := by
  rw [lukasiewicz_eq_sum_take_increments, lukasiewicz_eq_sum_take_increments,
    List.sum_take_succ _ _ (by simpa using hi)]

private lemma stepWord_firstCounts_eq_increments_iff (k : ℕ → ℕ) (t : PlaneTree) :
    stepWord (firstCounts t.size k) = t.increments ↔
      ∀ i ≤ t.size, walk k i = lukasiewicz t i := by
  constructor
  · intro h i hi
    rw [walk_eq_sum_take_stepWord k hi, lukasiewicz_eq_sum_take_increments, h]
  · intro h
    apply List.ext_getElem
    · simp [stepWord]
    · intro i hi₁ hi₂
      have hi : i < t.size := by simpa [stepWord] using hi₁
      simp only [stepWord, List.getElem_ofFn, firstCounts]
      have h0 := h i hi.le
      have h1 := h (i + 1) hi
      rw [walk_succ, lukasiewicz_succ t hi] at h1
      omega

private lemma treePathEvent_eq_singleton (t : PlaneTree) :
    {k | IsFirstHit k t.size ∧ ∀ i ≤ t.size, walk k i = lukasiewicz t i} =
      firstCounts t.size ⁻¹' {countsOfWord t.size t.increments} := by
  ext k
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
  rw [← stepWord_firstCounts_eq_increments_iff]
  constructor
  · rintro ⟨hfirst, hword⟩
    rw [← hword, countsOfWord_stepWord]
  · intro h
    have hword : stepWord (firstCounts t.size k) = t.increments := by
      rw [h, stepWord_countsOfWord_increments t rfl]
    exact ⟨(isFirstHit_iff k t.size).mpr (by
      change IsTreeExcursion (stepWord (firstCounts t.size k))
      rw [hword]
      exact PlaneTree.isTreeExcursion_increments t), hword⟩

private lemma measure_firstHit (ρ : Measure ℕ) [IsProbabilityMeasure ρ] (n : ℕ) :
    offspringSeqLaw ρ {k | IsFirstHit k n} = LocallyFinite.bienaymeLaw ρ (LocallyFinite.sizeEvent n) := by
  have hevent : {k | IsFirstHit k n} = firstCounts n ⁻¹' countExcursions n := by
    ext k
    exact isFirstHit_iff k n
  rw [hevent, ← Measure.map_apply (measurable_firstCounts n) (Set.to_countable _).measurableSet,
    map_firstCounts, pi_countExcursions]

private lemma measure_treePathEvent (ρ : Measure ℕ) [IsProbabilityMeasure ρ] (t : PlaneTree) :
    (offspringSeqLaw ρ).real
      {k | IsFirstHit k t.size ∧ ∀ i ≤ t.size, walk k i = lukasiewicz t i} = gwWeight ρ t := by
  rw [treePathEvent_eq_singleton, measureReal_def,
    ← Measure.map_apply (measurable_firstCounts t.size) (measurableSet_singleton _),
    map_firstCounts]
  calc
    (Measure.pi (fun _ : Fin t.size => ρ) {countsOfWord t.size t.increments}).toReal =
        (∏ i, ρ {countsOfWord t.size t.increments i}).toReal := by
      rw [Measure.pi_singleton]
    _ = (walkWeight (fun d => ρ {d}) (stepWord (countsOfWord t.size t.increments))).toReal := by
      rw [walkWeight_stepWord]
    _ = (walkWeight (fun d => ρ {d}) t.increments).toReal := by
      rw [stepWord_countsOfWord_increments t rfl]
    _ = (PlaneTree.weight (fun d => ρ {d}) t).toReal := by
      rw [PlaneTree.walkWeight_increments]
    _ = gwWeight ρ t := (NongenericBGWTrees.Bridge.gwWeight_eq_toReal_weight ρ t).symm


private lemma lintegral_offspring_le_one (ρ : Measure ℕ) [IsProbabilityMeasure ρ]
    (hint : Integrable (fun k : ℕ => (k : ℝ)) ρ) (hmean : offspringMean ρ ≤ 1) :
    ∫⁻ k : ℕ, (k : ℝ≥0∞) ∂ρ ≤ 1 := by
  calc
    ∫⁻ k : ℕ, (k : ℝ≥0∞) ∂ρ = ENNReal.ofReal (offspringMean ρ) := by
      symm
      simpa only [offspringMean, ENNReal.ofReal_natCast] using
        (ofReal_integral_eq_lintegral_ofReal hint
          (ae_of_all ρ fun k => Nat.cast_nonneg k))
    _ ≤ 1 := ENNReal.ofReal_le_one.mpr hmean

private lemma atom_one_ne_one_of_real_lt_one (ρ : Measure ℕ) [IsProbabilityMeasure ρ]
    (hρ1 : ρ.real {1} < 1) : ρ {1} ≠ 1 := by
  intro h
  have hr : ρ.real {1} = 1 := by simp [measureReal_def, h]
  linarith

private lemma firstHit_time_unique {k : ℕ → ℕ} {m n : ℕ}
    (hm : IsFirstHit k m) (hn : IsFirstHit k n) : m = n := by
  by_contra h
  rcases lt_or_gt_of_ne h with hmn | hnm
  · exact hn.2 m hmn hm.1
  · exact hm.2 n hnm hn.1

private lemma pairwise_firstHit :
    Pairwise (fun m n : ℕ => Disjoint {k | IsFirstHit k m} {k | IsFirstHit k n}) := by
  intro m n hne
  rw [Set.disjoint_left]
  intro k hm hn
  exact hne (firstHit_time_unique hm hn)

private lemma pairwise_sizeEvent :
    Pairwise (fun m n : ℕ => Disjoint (LocallyFinite.sizeEvent m) (LocallyFinite.sizeEvent n)) := by
  intro m n hne
  rw [Set.disjoint_left]
  intro T hm hn
  exact hne (hm.2.symm.trans hn.2)

private lemma iUnion_sizeEvent :
    (⋃ n, LocallyFinite.sizeEvent n) = {T | LocallyFinite.FiniteVertices T} := by
  ext T
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨n, hn⟩
    exact hn.1
  · intro hT
    obtain ⟨t, rfl⟩ := (LocallyFinite.exists_toLocallyFinite_iff T).mpr hT
    exact ⟨t.size, (LocallyFinite.toLocallyFinite_mem_sizeEvent_iff t t.size).mpr rfl⟩

private lemma measure_exists_firstHit (ρ : Measure ℕ) [IsProbabilityMeasure ρ]
    (hint : Integrable (fun k : ℕ => (k : ℝ)) ρ) (hmean : offspringMean ρ ≤ 1)
    (hρ1 : ρ.real {1} < 1) :
    offspringSeqLaw ρ {k | ∃ n, IsFirstHit k n} = 1 := by
  have hevent : {k | ∃ n, IsFirstHit k n} = ⋃ n, {k | IsFirstHit k n} := by
    ext k
    simp
  have hmeas (n : ℕ) : MeasurableSet {k | IsFirstHit k n} := by
    rw [show {k | IsFirstHit k n} = firstCounts n ⁻¹' countExcursions n from by
      ext k
      exact isFirstHit_iff k n]
    exact (measurable_firstCounts n) (Set.to_countable _).measurableSet
  rw [hevent, measure_iUnion pairwise_firstHit hmeas]
  calc
    (∑' n, offspringSeqLaw ρ {k | IsFirstHit k n}) =
        ∑' n, LocallyFinite.bienaymeLaw ρ (LocallyFinite.sizeEvent n) := by
      exact tsum_congr fun n => measure_firstHit ρ n
    _ = LocallyFinite.bienaymeLaw ρ (⋃ n, LocallyFinite.sizeEvent n) :=
      (measure_iUnion pairwise_sizeEvent (fun n => LocallyFinite.measurableSet_sizeEvent n)).symm
    _ = LocallyFinite.bienaymeLaw ρ {T | LocallyFinite.FiniteVertices T} := by
      rw [iUnion_sizeEvent]
    _ = 1 := (LocallyFinite.bienaymeLaw_finiteVertices_eq_one_iff ρ).mpr
      ⟨lintegral_offspring_le_one ρ hint hmean, atom_one_ne_one_of_real_lt_one ρ hρ1⟩

private lemma measureReal_firstHit (ρ : Measure ℕ) [IsProbabilityMeasure ρ] (n : ℕ) :
    (offspringSeqLaw ρ).real {k | IsFirstHit k n} = sizeProb ρ n := by
  rw [measureReal_def, measure_firstHit]
  exact (NongenericBGWTrees.Bridge.sizeProb_eq ρ n).symm

theorem main (ρ : Measure ℕ) [IsProbabilityMeasure ρ]
    (hint : Integrable (fun k : ℕ => (k : ℝ)) ρ) (hmean : offspringMean ρ ≤ 1)
    (hρ1 : ρ.real {1} < 1) :
    offspringSeqLaw ρ {k | ∃ n, IsFirstHit k n} = 1 ∧
    (∀ t : PlaneTree, (offspringSeqLaw ρ).real
        {k | IsFirstHit k t.size ∧ ∀ i ≤ t.size, walk k i = lukasiewicz t i} = gwWeight ρ t) ∧
    ∀ n : ℕ, (offspringSeqLaw ρ).real {k | IsFirstHit k n} = sizeProb ρ n := by
  exact ⟨measure_exists_firstHit ρ hint hmean hρ1, measure_treePathEvent ρ,
    measureReal_firstHit ρ⟩


end NongenericBGWTrees.Proofs.Proposition1_4
