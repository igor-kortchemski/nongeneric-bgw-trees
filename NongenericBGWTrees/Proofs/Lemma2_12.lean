/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import NongenericBGWTrees.SectionDefs
public import NongenericBGWTrees.Bridge
public import BGW.LocallyFinite.NongenericHeightAuxFDDApproximation

/-! Helper lemmas for the proof of Lemma 2.12. -/

@[expose] public section

open MeasureTheory Filter Topology BGW ProbabilityTheory
open scoped BoundedContinuousFunction ENNReal BigOperators

namespace NongenericBGWTrees.Proofs.Lemma2_12

open BGW.LocallyFinite.NongenericHeight
open BGW.Probability.RandomWalk

/-- Integer increments sampled from the offspring sequence. -/
private def stepSeq (k : ℕ → ℕ) (i : ℕ) : ℤ := (k i : ℤ) - 1

private def revIndex (n i : ℕ) : ℕ := if i < n then n - 1 - i else i

/-- Reverse the first `n` increments and leave all other increments fixed. -/
private def revSteps (n : ℕ) (ω : ℕ → ℤ) (i : ℕ) : ℤ := ω (revIndex n i)

/-- Discard the first `a` increments. -/
private def shiftSteps (a : ℕ) (ω : ℕ → ℤ) (i : ℕ) : ℤ := ω (a + i)

/-- The backward record count for an integer increment sequence. -/
private noncomputable def pathH (ω : ℕ → ℤ) (n : ℕ) : ℕ :=
  ((Finset.range n).filter fun i => ∀ j ∈ Finset.Icc i n, walkPath ω i ≤ walkPath ω j).card

private lemma walk_eq_walkPath (k : ℕ → ℕ) (n : ℕ) :
    walk k n = walkPath (stepSeq k) n := rfl

private lemma walkH_eq_pathH (k : ℕ → ℕ) (n : ℕ) : walkH k n = pathH (stepSeq k) n := rfl

private lemma walkPath_shiftSteps (ω : ℕ → ℤ) (a n : ℕ) :
    walkPath ω (a + n) = walkPath ω a + walkPath (shiftSteps a ω) n := by
  simp only [walkPath, Finset.sum_range_add, shiftSteps]

private lemma walkPath_revSteps (ω : ℕ → ℤ) {n r : ℕ} (hr : r ≤ n) :
    walkPath (revSteps n ω) r = walkPath ω n - walkPath ω (n - r) := by
  have hsum : walkPath (revSteps n ω) r = walkPath (shiftSteps (n - r) ω) r := by
    unfold walkPath
    rw [← Finset.sum_range_reflect (fun i => shiftSteps (n - r) ω i)]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    simp only [revSteps, revIndex, shiftSteps, show i < n by omega, ↓reduceIte]
    congr 1
    omega
  rw [hsum]
  have h := walkPath_shiftSteps ω (n - r) r
  rw [Nat.sub_add_cancel hr] at h
  omega

private noncomputable def pathM (ω : ℕ → ℤ) (n : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 n).filter fun i => ∀ j ∈ Finset.range (i + 1), walkPath ω j ≤ walkPath ω i).card

private lemma walkM_eq_pathM (k : ℕ → ℕ) (n : ℕ) : walkM k n = pathM (stepSeq k) n := by
  classical
  rfl

private lemma pathM_eq_recordCount (ω : ℕ → ℤ) (n : ℕ) :
    pathM ω n = recordCount ω n := by
  classical
  let A := @Finset.filter ℕ (fun i =>
    ∀ j ∈ Finset.range (i + 1), walkPath ω j ≤ walkPath ω i)
    (fun _ => Classical.propDecidable _) (Finset.Icc 1 n)
  let B := @Finset.filter ℕ (fun i => weakRecord ω (i + 1))
    (fun _ => Classical.propDecidable _) (Finset.range n)
  change A.card = B.card
  apply Finset.card_bij (fun i _ => i - 1)
  · intro i hi
    change i ∈ A at hi
    rcases (@Finset.mem_filter ℕ _ (fun _ => Classical.propDecidable _) _ _).mp hi with ⟨hiI, hrec⟩
    have hi0 : 1 ≤ i := (Finset.mem_Icc.mp hiI).1
    have hin : i ≤ n := (Finset.mem_Icc.mp hiI).2
    change i - 1 ∈ B
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
    intro j hj
    have h := hrec j (Finset.mem_range.mpr (by omega))
    rw [show i - 1 + 1 = i by omega]
    exact h
  · intro a ha b hb hab
    change a ∈ A at ha
    change b ∈ A at hb
    have ha0 := (Finset.mem_Icc.mp ((@Finset.mem_filter ℕ _ (fun _ => Classical.propDecidable _) _ _).mp ha).1).1
    have hb0 := (Finset.mem_Icc.mp ((@Finset.mem_filter ℕ _ (fun _ => Classical.propDecidable _) _ _).mp hb).1).1
    omega
  · intro i hi
    change i ∈ B at hi
    have hi' := Finset.mem_filter.mp hi
    have hin : i < n := Finset.mem_range.mp hi'.1
    refine ⟨i + 1, ?_, by omega⟩
    refine (@Finset.mem_filter ℕ _ (fun _ => Classical.propDecidable _) _ _).mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    intro j hj
    have hlt : j < i + 2 := Finset.mem_range.mp hj
    have h := hi'.2 j (by omega)
    exact h

private lemma walkM_eq_recordCount (k : ℕ → ℕ) (n : ℕ) :
    walkM k n = recordCount (stepSeq k) n :=
  (walkM_eq_pathM k n).trans (pathM_eq_recordCount (stepSeq k) n)

private lemma pathH_revSteps (ω : ℕ → ℤ) {n r : ℕ} (hr : r ≤ n) :
    pathH (revSteps n ω) r = recordCount (shiftSteps (n - r) ω) r := by
  classical
  let A := (Finset.range r).filter fun i =>
    ∀ j ∈ Finset.Icc i r, walkPath (revSteps n ω) i ≤ walkPath (revSteps n ω) j
  let B := (Finset.range r).filter fun i => weakRecord (shiftSteps (n - r) ω) (i + 1)
  have hpath (i : ℕ) (hi : i ≤ r) : walkPath (revSteps n ω) i =
      walkPath (shiftSteps (n - r) ω) r + walkPath ω (n - r) - walkPath ω (n - i) := by
    rw [walkPath_revSteps ω (hi.trans hr)]
    have h := walkPath_shiftSteps ω (n - r) r
    rw [Nat.sub_add_cancel hr] at h
    omega
  have hmem (i : ℕ) (hi : i < r) : i ∈ A ↔ r - i - 1 ∈ B := by
    constructor
    · intro hA
      have h := (Finset.mem_filter.mp hA).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      intro b hb
      have hri : r - i - 1 + 1 = r - i := by omega
      rw [hri] at hb ⊢
      have hh := h (r - b) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      rw [hpath i hi.le, hpath (r - b) (by omega)] at hh
      have hshift (j : ℕ) (hj : j ≤ r) : walkPath (shiftSteps (n - r) ω) j =
          walkPath ω (n - (r - j)) - walkPath ω (n - r) := by
        have he := walkPath_shiftSteps ω (n - r) j
        rw [show n - r + j = n - (r - j) by omega] at he
        omega
      rw [hshift (r - i) (by omega), hshift b (by omega),
        show n - (r - (r - i)) = n - i by omega]
      omega
    · intro hB
      have h := (Finset.mem_filter.mp hB).2
      have hri : r - i - 1 + 1 = r - i := by omega
      rw [hri] at h
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, ?_⟩
      intro j hj
      rw [Finset.mem_Icc] at hj
      have hh := h (r - j) (by omega)
      have hshift (a : ℕ) (ha : a ≤ r) : walkPath (shiftSteps (n - r) ω) a =
          walkPath ω (n - (r - a)) - walkPath ω (n - r) := by
        have he := walkPath_shiftSteps ω (n - r) a
        rw [show n - r + a = n - (r - a) by omega] at he
        omega
      rw [hshift (r - i) (by omega), hshift (r - j) (by omega),
        show n - (r - (r - i)) = n - i by omega,
        show n - (r - (r - j)) = n - j by omega] at hh
      rw [hpath i hi.le, hpath j hj.2]
      omega
  change A.card = B.card
  apply Finset.card_bij (fun i _ => r - i - 1)
  · intro i hi
    exact (hmem i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)).mp hi
  · intro a ha b hb he
    have ha' := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
    have hb' := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
    omega
  · intro i hi
    have hi' := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have hlt : r - i - 1 < r := by omega
    have he : r - (r - i - 1) - 1 = i := by omega
    exact ⟨r - i - 1, (hmem _ hlt).mpr (he.symm ▸ hi), he⟩


/-- The terminal shift from a finite horizon for an integer increment sequence. -/
private noncomputable def pathJ (ω : ℕ → ℤ) (n : ℕ) : ℕ := by
  classical
  exact n - (((List.range (n + 1)).find? fun i =>
    decide (∀ j ∈ Finset.range (n + 1), walkPath ω i ≤ walkPath ω j)).getD 0)

private lemma walkJ_eq_pathJ (k : ℕ → ℕ) (n : ℕ) : walkJ k n = pathJ (stepSeq k) n := by
  classical
  rfl

private lemma find_range_getD_eq_sInf (n : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    (((List.range n).find? fun i => decide (p i)).getD 0) =
      sInf {i | i < n ∧ p i} := by
  classical
  cases hf : (List.range n).find? (fun i => decide (p i)) with
  | none =>
      rw [Option.getD_none]
      have he : {i | i < n ∧ p i} = ∅ := by
        ext i
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hi
        have hn := List.find?_eq_none.mp hf i (List.mem_range.mpr hi.1)
        exact hn (by simpa using hi.2)
      rw [he, Nat.sInf_empty]
  | some b =>
      rw [Option.getD_some]
      obtain ⟨hpb, i, hi, hib, hmin⟩ := List.find?_eq_some_iff_getElem.mp hf
      have hin : i < n := by simpa using hi
      have hbi : i = b := by simpa using hib
      subst b
      simp only [List.getElem_range]
      have hpi : p i := by simpa using hpb
      have hmin' (j : ℕ) (hj : j < i) : ¬p j := by
        have h := hmin j hj
        simpa using h
      apply le_antisymm
      · by_contra h
        have hlt : sInf {i | i < n ∧ p i} < i := Nat.lt_of_not_ge h
        have hm := Nat.sInf_mem (s := {i | i < n ∧ p i}) ⟨i, hin, hpi⟩
        exact hmin' _ hlt hm.2
      · exact Nat.sInf_le (s := {i | i < n ∧ p i}) ⟨hin, hpi⟩

/-- The length-`n` increment word. -/
private def stepWord (n : ℕ) (ω : ℕ → ℤ) : List ℤ :=
  List.ofFn fun i : Fin n => ω i

private lemma wordSum_stepWord (ω : ℕ → ℤ) {n i : ℕ} (hi : i ≤ n) :
    wordSum (stepWord n ω) i = walkPath ω i := by
  have htake : (stepWord n ω).take i = List.ofFn (fun j : Fin i => ω j) := by
    apply List.ext_getElem (by simp [stepWord, Nat.min_eq_left hi])
    intro j h₁ h₂
    simp only [List.getElem_take, stepWord, List.getElem_ofFn]
  rw [wordSum, htake, List.sum_ofFn, walkPath, Fin.sum_univ_eq_sum_range]

private lemma pathJ_eq_terminalShift (ω : ℕ → ℤ) (n : ℕ) :
    pathJ ω n = terminalShift (stepWord n ω) := by
  classical
  unfold pathJ terminalShift
  simp only [stepWord, List.length_ofFn]
  change n - ((((List.range (n + 1)).find? fun i =>
    decide (∀ j ∈ Finset.range (n + 1), walkPath ω i ≤ walkPath ω j)).getD 0)) =
    n - sInf {j | j ≤ n ∧ ∀ k ≤ n, wordSum (stepWord n ω) j ≤ wordSum (stepWord n ω) k}
  rw [find_range_getD_eq_sInf (n + 1) (fun i =>
    ∀ j ∈ Finset.range (n + 1), walkPath ω i ≤ walkPath ω j)]
  apply congrArg (fun m : ℕ => n - m)
  apply congrArg (fun S : Set ℕ => sInf S)
  ext i
  simp only [Set.mem_ofPred_eq, Nat.lt_succ_iff]
  constructor
  · intro hi
    refine ⟨hi.1, fun j hj => ?_⟩
    have h := hi.2 j (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hj))
    rwa [wordSum_stepWord ω hi.1, wordSum_stepWord ω hj]
  · intro hi
    refine ⟨hi.1, fun j hj => ?_⟩
    have h := hi.2 j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    rwa [← wordSum_stepWord ω hi.1, ← wordSum_stepWord ω (Nat.le_of_lt_succ
      (Finset.mem_range.mp hj))]

private lemma stepWord_revSteps (n : ℕ) (ω : ℕ → ℤ) :
    stepWord n (revSteps n ω) = (stepWord n ω).reverse := by
  apply List.ext_getElem (by simp [stepWord])
  intro i hi₁ hi₂
  have hi : i < n := by simpa [stepWord] using hi₂
  simp only [stepWord, List.getElem_ofFn, List.getElem_reverse, List.length_ofFn,
    revSteps, revIndex, hi, ↓reduceIte]

private lemma pathJ_revSteps (ω : ℕ → ℤ) (n : ℕ) :
    pathJ (revSteps n ω) n = lastWeakLadder n ω := by
  rw [pathJ_eq_terminalShift, terminalShift_eq_lastWeakLadder]
  rw [show (stepWord n (revSteps n ω)).length = n by simp [stepWord]]
  have hrev : (stepWord n (revSteps n ω)).reverse = stepWord n ω := by
    rw [stepWord_revSteps, List.reverse_reverse]
  rw [hrev]
  apply lastWeakLadder_congr_prefix
  intro i hi
  simp [wordWalk, stepWord, hi]

/-- The last global weak maximum, with the frozen `sSup` convention. -/
private noncomputable def globalT (ω : ℕ → ℤ) : ℕ :=
  sSup {i | ∀ j, walkPath ω j ≤ walkPath ω i}

private lemma walkT_eq_globalT (k : ℕ → ℕ) : walkT k = globalT (stepSeq k) := rfl

private lemma globalT_eq_lastWeakLadder_of_not_late (ω : ℕ → ℤ) {K : ℕ}
    (hK : ω ∉ lateWalk (K + 1)) : globalT ω = lastWeakLadder K ω := by
  let t := lastWeakLadder K ω
  obtain ⟨htK, ht, hweak, hafter⟩ := lastWeakLadder_mem K ω
  have ht0 : 0 ≤ walkPath ω t := by
    simpa [walkPath] using hweak 0 (Nat.zero_le _)
  have htglobal : ∀ j, walkPath ω j ≤ walkPath ω t := by
    intro j
    by_cases hj : j ≤ K
    · by_cases hjt : j ≤ t
      · exact hweak j hjt
      · exact (hafter j hj (by omega)).le
    · have hneg : walkPath ω j < 0 := lt_of_not_ge fun hn => hK ⟨j, by omega, hn⟩
      exact hneg.le.trans ht0
  have hbound : BddAbove {i | ∀ j, walkPath ω j ≤ walkPath ω i} := by
    refine ⟨K, fun i hi => ?_⟩
    by_contra hle
    have hneg : walkPath ω i < 0 := lt_of_not_ge fun hn => hK ⟨i, by omega, hn⟩
    exact (not_le_of_gt hneg) (ht0.trans (hi t))
  have hmem : sSup {i | ∀ j, walkPath ω j ≤ walkPath ω i} ∈
      {i | ∀ j, walkPath ω j ≤ walkPath ω i} :=
    Nat.sSup_mem ⟨t, htglobal⟩ hbound
  change sSup {i | ∀ j, walkPath ω j ≤ walkPath ω i} = t
  apply le_antisymm
  · by_contra hle
    have hlt : t < sSup {i | ∀ j, walkPath ω j ≤ walkPath ω i} := Nat.lt_of_not_ge hle
    have hleK : sSup {i | ∀ j, walkPath ω j ≤ walkPath ω i} ≤ K := by
      by_contra h
      have hneg : walkPath ω (sSup {i | ∀ j, walkPath ω j ≤ walkPath ω i}) < 0 :=
        lt_of_not_ge fun hn => hK ⟨_, by omega, hn⟩
      exact (not_le_of_gt hneg) (ht0.trans (hmem t))
    exact (not_le_of_gt (hafter _ hleK hlt)) (hmem t)
  · exact le_csSup hbound htglobal

private lemma recordCount_lastWeakLadder (ω : ℕ → ℤ) (K : ℕ) :
    recordCount ω (lastWeakLadder K ω) = recordCount ω K := by
  classical
  have ht := (lastWeakLadder_mem K ω).1
  have hafter := (lastWeakLadder_mem K ω).2.2.2
  unfold recordCount
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hit, hr⟩
    exact ⟨hit.trans_le ht, hr⟩
  · rintro ⟨hiK, hr⟩
    have hit : i < lastWeakLadder K ω := by
      by_contra hn
      have htime : lastWeakLadder K ω < i + 1 := by omega
      have hleK : i + 1 ≤ K := by omega
      have hstrict := hafter (i + 1) hleK htime
      exact (not_le_of_gt hstrict) (hr _ (by omega))
    exact ⟨hit, hr⟩

private lemma pathM_globalT_eq_fullRecordCount_of_not_late (ω : ℕ → ℤ) {K : ℕ}
    (hK : ω ∉ lateWalk (K + 1)) : pathM ω (globalT ω) = fullRecordCount ω := by
  rw [globalT_eq_lastWeakLadder_of_not_late ω hK, pathM_eq_recordCount,
    recordCount_lastWeakLadder, ← fullRecordCount_eq_of_not_late ω K hK]

private lemma recordCount_eq_fullRecordCount_of_not_late (ω : ℕ → ℤ) {K n : ℕ}
    (hKn : K ≤ n) (hK : ω ∉ lateWalk (K + 1)) : recordCount ω n = fullRecordCount ω := by
  rw [fullRecordCount_eq_of_not_late ω K hK]
  exact recordCount_truncate ω hKn hK

private lemma globalT_truncate_of_not_late (ω : ℕ → ℤ) {K n : ℕ}
    (hKn : K ≤ n) (hK : ω ∉ lateWalk (K + 1)) : lastWeakLadder n ω = globalT ω := by
  rw [globalT_eq_lastWeakLadder_of_not_late ω hK]
  exact lastWeakLadder_truncate ω hKn hK


private lemma map_stepSeq (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    (offspringSeqLaw μ).map stepSeq =
      Measure.infinitePi (fun _ : ℕ => BGW.Probability.WordStatistics.incrementLaw μ) := by
  unfold offspringSeqLaw stepSeq BGW.Probability.WordStatistics.incrementLaw
  exact Measure.infinitePi_map_pi (fun _ : ℕ => μ)
    (fun _ : ℕ => (measurable_of_countable (fun k : ℕ => (k : ℤ) - 1)))

private lemma map_revSteps (ν : Measure ℤ) [IsProbabilityMeasure ν] (n : ℕ) :
    (Measure.infinitePi fun _ : ℕ => ν).map (revSteps n) =
      Measure.infinitePi (fun _ : ℕ => ν) := by
  exact Measure.map_infinitePi_infinitePi_of_inj (by
    intro i j hij
    by_cases hi : i < n <;> by_cases hj : j < n <;>
      simp [revIndex, hi, hj] at hij ⊢ <;> omega)

private lemma map_shiftSteps (ν : Measure ℤ) [IsProbabilityMeasure ν] (a : ℕ) :
    (Measure.infinitePi fun _ : ℕ => ν).map (shiftSteps a) =
      Measure.infinitePi (fun _ : ℕ => ν) := by
  exact Measure.map_infinitePi_infinitePi_of_inj (add_right_injective a)

private def restrictFin (N : ℕ) (ω : ℕ → ℤ) : Fin N → ℤ := fun i => ω i

private def extendFin {N : ℕ} (x : Fin N → ℤ) (i : ℕ) : ℤ :=
  if hi : i < N then x ⟨i, hi⟩ else 0

private lemma walkPath_extend_restrict (ω : ℕ → ℤ) {N i : ℕ} (hi : i ≤ N) :
    walkPath (extendFin (restrictFin N ω)) i = walkPath ω i := by
  unfold walkPath
  apply Finset.sum_congr rfl
  intro j hj
  have hjN : j < N := (Finset.mem_range.mp hj).trans_le hi
  simp [extendFin, restrictFin, hjN]

private lemma pathH_extend_restrict (ω : ℕ → ℤ) (n : ℕ) :
    pathH (extendFin (restrictFin n ω)) n = pathH ω n := by
  classical
  unfold pathH
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  apply and_congr_right
  intro hi
  constructor
  · intro h j hj
    rw [← walkPath_extend_restrict ω hi.le,
      ← walkPath_extend_restrict ω (Finset.mem_Icc.mp hj).2]
    exact h j hj
  · intro h j hj
    rw [walkPath_extend_restrict ω hi.le,
      walkPath_extend_restrict ω (Finset.mem_Icc.mp hj).2]
    exact h j hj

private lemma pathJ_extend_restrict (ω : ℕ → ℤ) (n : ℕ) :
    pathJ (extendFin (restrictFin (n + 1) ω)) n = pathJ ω n := by
  rw [pathJ_eq_terminalShift, pathJ_eq_terminalShift]
  congr 1
  unfold stepWord
  congr 1
  funext i
  simp [restrictFin, extendFin]


private lemma measurable_pathH (n : ℕ) : Measurable (fun ω => pathH ω n) := by
  have hf : Measurable (fun x : Fin n → ℤ => pathH (extendFin x) n) := measurable_of_countable _
  have hr : Measurable (restrictFin n) := Measurable.of_eval fun i => by
    simpa only [restrictFin] using measurable_pi_apply (i : ℕ)
  have he : (fun ω => pathH ω n) =
      (fun x : Fin n → ℤ => pathH (extendFin x) n) ∘ restrictFin n := by
    funext ω
    exact (pathH_extend_restrict ω n).symm
  rw [he]
  exact hf.comp hr

private lemma measurable_pathJ (n : ℕ) : Measurable (fun ω => pathJ ω n) := by
  have hf : Measurable (fun x : Fin (n + 1) → ℤ => pathJ (extendFin x) n) :=
    measurable_of_countable _
  have hr : Measurable (restrictFin (n + 1)) := Measurable.of_eval fun i => by
    simpa only [restrictFin] using measurable_pi_apply (i : ℕ)
  have he : (fun ω => pathJ ω n) =
      (fun x : Fin (n + 1) → ℤ => pathJ (extendFin x) n) ∘ restrictFin (n + 1) := by
    funext ω
    exact (pathJ_extend_restrict ω n).symm
  rw [he]
  exact hf.comp hr

private lemma recordCount_extend_restrict (ω : ℕ → ℤ) (n : ℕ) :
    recordCount (extendFin (restrictFin n ω)) n = recordCount ω n := by
  apply recordCount_congr_prefix
  intro i hi
  simp [extendFin, restrictFin, hi]

private lemma measurable_recordCount' (n : ℕ) : Measurable (fun ω => recordCount ω n) := by
  have hf : Measurable (fun x : Fin n → ℤ => recordCount (extendFin x) n) :=
    measurable_of_countable _
  have hr : Measurable (restrictFin n) := Measurable.of_eval fun i => by
    simpa only [restrictFin] using measurable_pi_apply (i : ℕ)
  have he : (fun ω => recordCount ω n) =
      (fun x : Fin n → ℤ => recordCount (extendFin x) n) ∘ restrictFin n := by
    funext ω
    exact (recordCount_extend_restrict ω n).symm
  rw [he]
  exact hf.comp hr

private lemma integral_reversed_records (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (f : (ℕ × ℕ × ℕ) →ᵇ ℝ) {n r : ℕ} (hr : r ≤ n) :
    (∫ k, f (walkH k r, walkH k n, walkJ k n) ∂offspringSeqLaw μ) =
      ∫ ω, f (recordCount (shiftSteps (n - r) ω) r, recordCount ω n,
        lastWeakLadder n ω) ∂Measure.infinitePi
          (fun _ : ℕ => BGW.Probability.WordStatistics.incrementLaw μ) := by
  let P := Measure.infinitePi (fun _ : ℕ => BGW.Probability.WordStatistics.incrementLaw μ)
  let _ : IsProbabilityMeasure (BGW.Probability.WordStatistics.incrementLaw μ) := by
    unfold BGW.Probability.WordStatistics.incrementLaw
    infer_instance
  have hm : Measurable stepSeq := by
    apply Measurable.of_eval
    intro i
    change Measurable (fun k : ℕ → ℕ => (k i : ℤ) - 1)
    fun_prop
  have hG : Measurable (fun ω => f (pathH ω r, pathH ω n, pathJ ω n)) :=
    f.continuous.measurable.comp ((measurable_pathH r).prodMk
      ((measurable_pathH n).prodMk (measurable_pathJ n)))
  have hrev : Measurable (revSteps n) := by
    apply Measurable.of_eval
    intro i
    exact measurable_pi_apply (revIndex n i)
  change (∫ k, f (pathH (stepSeq k) r, pathH (stepSeq k) n, pathJ (stepSeq k) n)
    ∂offspringSeqLaw μ) = _
  calc
    (∫ k, f (pathH (stepSeq k) r, pathH (stepSeq k) n, pathJ (stepSeq k) n)
        ∂offspringSeqLaw μ) =
        ∫ ω, f (pathH ω r, pathH ω n, pathJ ω n)
          ∂(offspringSeqLaw μ).map stepSeq :=
      (integral_map hm.aemeasurable hG.aestronglyMeasurable).symm
    _ = ∫ ω, f (pathH ω r, pathH ω n, pathJ ω n) ∂P := by rw [map_stepSeq]
    _ = ∫ ω, f (pathH ω r, pathH ω n, pathJ ω n) ∂P.map (revSteps n) := by
      rw [map_revSteps]
    _ = ∫ ω, f (pathH (revSteps n ω) r, pathH (revSteps n ω) n,
        pathJ (revSteps n ω) n) ∂P :=
      integral_map hrev.aemeasurable hG.aestronglyMeasurable
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with ω
      simp only [pathH_revSteps ω hr, pathH_revSteps ω le_rfl, pathJ_revSteps, Nat.sub_self]
      have h0 : shiftSteps 0 ω = ω := by funext i; simp [shiftSteps]
      rw [h0]


private lemma integral_sub_le_of_eq_off {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {F G : Ω → ℝ} {C : ℝ}
    (hFm : AEStronglyMeasurable F P) (hGm : AEStronglyMeasurable G P)
    (hFb : ∀ ω, |F ω| ≤ C) (hGb : ∀ ω, |G ω| ≤ C)
    {E : Set Ω} (hE : MeasurableSet E) (hFG : ∀ ω, ω ∉ E → F ω = G ω) :
    |∫ ω, F ω ∂P - ∫ ω, G ω ∂P| ≤ 2 * C * P.real E := by
  have hiF : Integrable F P := Integrable.of_bound hFm C (ae_of_all P fun ω => by
    simpa only [Real.norm_eq_abs] using hFb ω)
  have hiG : Integrable G P := Integrable.of_bound hGm C (ae_of_all P fun ω => by
    simpa only [Real.norm_eq_abs] using hGb ω)
  have hiD : Integrable (fun ω => F ω - G ω) P := hiF.sub hiG
  have hiI : Integrable (E.indicator fun _ : Ω => 2 * C) P :=
    (integrable_const (2 * C)).indicator hE
  rw [← integral_sub hiF hiG]
  calc
    |∫ ω, (F ω - G ω) ∂P| ≤ ∫ ω, |F ω - G ω| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ ω, E.indicator (fun _ => 2 * C) ω ∂P := by
      apply integral_mono_ae hiD.abs hiI
      filter_upwards [] with ω
      by_cases hω : ω ∈ E
      · simp only [Set.indicator_of_mem hω]
        calc
          |F ω - G ω| ≤ |F ω| + |G ω| := abs_sub _ _
          _ ≤ C + C := add_le_add (hFb ω) (hGb ω)
          _ = 2 * C := by ring
      · simp [Set.indicator_of_notMem hω, hFG ω hω]
    _ = 2 * C * P.real E := by
      rw [integral_indicator_const _ hE, smul_eq_mul]
      ring

private lemma ae_exists_not_late (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (hi : Integrable (fun z : ℤ => (z : ℝ)) ν) (hm : mean ν < 0) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => ν), ∃ K, ω ∉ lateWalk K := by
  let P := Measure.infinitePi fun _ : ℕ => ν
  have hzero : P (⋂ K : ℕ, lateWalk K) = 0 := by
    have hl := tendsto_measure_iInter_atTop (μ := P) (s := lateWalk)
      (fun K => (measurableSet_lateWalk K).nullMeasurableSet)
      (fun _ _ hle _ ⟨j, hj, hw⟩ => ⟨j, hle.trans hj, hw⟩) ⟨0, measure_ne_top _ _⟩
    have heq := tendsto_nhds_unique ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hl)
      (lateWalk_tendsto ν hi hm)
    by_contra hne
    exact (ENNReal.toReal_pos hne (measure_ne_top _ _)).ne' heq
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hzero] with ω hω
  simpa only [Set.mem_iInter, not_forall] using hω

private lemma ae_recordCount_tendsto (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (hi : Integrable (fun z : ℤ => (z : ℝ)) ν) (hm : mean ν < 0) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => ν),
      Tendsto (recordCount ω) atTop (𝓝 (fullRecordCount ω)) := by
  filter_upwards [ae_exists_not_late ν hi hm] with ω hω
  obtain ⟨K, hK⟩ := hω
  have hnot : ω ∉ lateWalk (K + 1) := by
    rintro ⟨j, hj, hw⟩
    exact hK ⟨j, by omega, hw⟩
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop K] with n hn
  rw [recordCount_truncate ω hn hnot, fullRecordCount_eq_of_not_late ω K hnot]

private lemma ae_lastWeakLadder_tendsto (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (hi : Integrable (fun z : ℤ => (z : ℝ)) ν) (hm : mean ν < 0) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => ν),
      Tendsto (fun n => lastWeakLadder n ω) atTop (𝓝 (globalT ω)) := by
  filter_upwards [ae_exists_not_late ν hi hm] with ω hω
  obtain ⟨K, hK⟩ := hω
  have hnot : ω ∉ lateWalk (K + 1) := by
    rintro ⟨j, hj, hw⟩
    exact hK ⟨j, by omega, hw⟩
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop K] with n hn
  exact (globalT_truncate_of_not_late ω hn hnot).symm

private lemma recordCount_integral_tendsto (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (hi : Integrable (fun z : ℤ => (z : ℝ)) ν) (hm : mean ν < 0)
    (g : ℕ → ℝ) (C : ℝ) (hgm : Measurable g) (hgb : ∀ e, |g e| ≤ C) :
    Tendsto (fun r => ∫ ω, g (recordCount ω r) ∂Measure.infinitePi (fun _ : ℕ => ν))
      atTop (𝓝 (∫ ω, g (fullRecordCount ω) ∂Measure.infinitePi (fun _ : ℕ => ν))) := by
  let P := Measure.infinitePi fun _ : ℕ => ν
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => C)
  · exact Eventually.of_forall fun r => (hgm.comp (measurable_recordCount' r)).aestronglyMeasurable
  · exact Eventually.of_forall fun r => ae_of_all P fun ω => by
      simpa only [Real.norm_eq_abs] using hgb (recordCount ω r)
  · exact integrable_const C
  · filter_upwards [ae_recordCount_tendsto ν hi hm] with ω hω
    exact ((continuous_of_discreteTopology (f := g)).tendsto (fullRecordCount ω)).comp hω


private lemma indepFun_terminal_shift (ν : Measure ℤ) [IsProbabilityMeasure ν]
    {a K r : ℕ} (hKa : K ≤ a) :
    IndepFun (fun ω => (recordCount ω K, lastWeakLadder K ω))
      (fun ω => recordCount (shiftSteps a ω) r)
      (Measure.infinitePi fun _ : ℕ => ν) := by
  let P := Measure.infinitePi fun _ : ℕ => ν
  let left (ω : ℕ → ℤ) (i : Set.Iio a) : ℤ := ω i
  let right (ω : ℕ → ℤ) (i : Set.Ici a) : ℤ := ω i
  let leftPath (a : ℕ) (x : Set.Iio a → ℤ) (i : ℕ) : ℤ :=
    if hi : i < a then x ⟨i, hi⟩ else 0
  let rightPath (a : ℕ) (x : Set.Ici a → ℤ) (i : ℕ) : ℤ := x ⟨a + i, by simp⟩
  have hcoords : iIndepFun (fun i (ω : ℕ → ℤ) => ω i) P :=
    iIndepFun_infinitePi (P := fun _ : ℕ => ν) (X := fun _ z => z) (by fun_prop)
  have hdisj : Disjoint (Set.Iio a) (Set.Ici a) := Set.Iio_disjoint_Ici le_rfl
  have hind : IndepFun left right P :=
    hcoords.indepFun_set _ _ hdisj (fun i => measurable_pi_apply i)
  have hmleft (a : ℕ) : Measurable (leftPath a) := by
    apply Measurable.of_eval
    intro i
    by_cases hi : i < a
    · simpa [leftPath, hi] using measurable_pi_apply (⟨i, hi⟩ : Set.Iio a)
    · simp [leftPath, hi]
  have hmright (a : ℕ) : Measurable (rightPath a) := by
    apply Measurable.of_eval
    intro i
    exact measurable_pi_apply (⟨a + i, by simp⟩ : Set.Ici a)
  have hmT : Measurable (fun x : Set.Iio a → ℤ =>
      (recordCount (leftPath a x) K, lastWeakLadder K (leftPath a x))) :=
    ((measurable_recordCount' K).comp (hmleft a)).prodMk
      ((measurable_lastWeakLadder K).comp (hmleft a))
  have hmA : Measurable (fun x : Set.Ici a → ℤ => recordCount (rightPath a x) r) :=
    (measurable_recordCount' r).comp (hmright a)
  have hi := hind.comp hmT hmA
  apply hi.congr
  · filter_upwards [] with ω
    have hpre : ∀ i < K, leftPath a (left ω) i = ω i := by
      intro i hi
      simp [leftPath, left, show i < a by omega]
    simp only [Function.comp_apply]
    rw [recordCount_congr_prefix hpre, lastWeakLadder_congr_prefix hpre]
  · filter_upwards [] with ω
    rfl

private lemma integral_shift_record (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (g : ℕ → ℝ) (a r : ℕ) :
    (∫ ω, g (recordCount (shiftSteps a ω) r) ∂Measure.infinitePi (fun _ : ℕ => ν)) =
      ∫ ω, g (recordCount ω r) ∂Measure.infinitePi (fun _ : ℕ => ν) := by
  let P := Measure.infinitePi fun _ : ℕ => ν
  have hs : Measurable (shiftSteps a) :=
    Measurable.of_eval fun i => measurable_pi_apply (a + i)
  have hi := integral_map (μ := P) hs.aemeasurable
    ((measurable_of_countable g).comp (measurable_recordCount' r)).aestronglyMeasurable
  rw [map_shiftSteps] at hi
  exact hi.symm


private lemma integral_terminal_shift (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (f : (ℕ × ℕ × ℕ) →ᵇ ℝ) {a K r : ℕ} (hKa : K ≤ a) :
    (∫ ω, f (recordCount (shiftSteps a ω) r, recordCount ω K, lastWeakLadder K ω)
      ∂Measure.infinitePi (fun _ : ℕ => ν)) =
    ∫ ω, (∫ η, f (recordCount (shiftSteps a ω) r, recordCount η K,
      lastWeakLadder K η) ∂Measure.infinitePi (fun _ : ℕ => ν))
      ∂Measure.infinitePi (fun _ : ℕ => ν) := by
  let P := Measure.infinitePi fun _ : ℕ => ν
  let A : (ℕ → ℤ) → ℕ := fun ω => recordCount (shiftSteps a ω) r
  let T : (ℕ → ℤ) → ℕ × ℕ := fun ω => (recordCount ω K, lastWeakLadder K ω)
  let hshift : Measurable (shiftSteps a) :=
    Measurable.of_eval fun i => measurable_pi_apply (a + i)
  have hA : Measurable A := (measurable_recordCount' r).comp hshift
  have hT : Measurable T := (measurable_recordCount' K).prodMk (measurable_lastWeakLadder K)
  have hind : IndepFun A T P := (indepFun_terminal_shift ν hKa).symm
  have hF : Measurable (fun z : ℕ × (ℕ × ℕ) => f (z.1, z.2.1, z.2.2)) := by
    fun_prop
  have hiF : Integrable (fun z : ℕ × (ℕ × ℕ) => f (z.1, z.2.1, z.2.2))
      ((P.map A).prod (P.map T)) := by
    apply Integrable.of_bound hF.aestronglyMeasurable ‖f‖
    filter_upwards [] with z
    exact f.norm_coe_le_norm _
  calc
    (∫ ω, f (A ω, T ω) ∂P) = ∫ z, f (z.1, z.2.1, z.2.2) ∂P.map (fun ω => (A ω, T ω)) :=
      (integral_map (hA.prodMk hT).aemeasurable hF.aestronglyMeasurable).symm
    _ = ∫ z, f (z.1, z.2.1, z.2.2) ∂(P.map A).prod (P.map T) := by
      rw [hind.map_prod_eq_prod_map_map hA.aemeasurable hT.aemeasurable]
    _ = ∫ e, ∫ t, f (e, t.1, t.2) ∂P.map T ∂P.map A := integral_prod _ hiF
    _ = ∫ e, ∫ η, f (e, recordCount η K, lastWeakLadder K η) ∂P ∂P.map A := by
      apply integral_congr_ae
      filter_upwards [] with e
      have hFE : Measurable (fun t : ℕ × ℕ => f (e, t.1, t.2)) := by fun_prop
      rw [integral_map hT.aemeasurable hFE.aestronglyMeasurable]
    _ = ∫ ω, ∫ η, f (A ω, recordCount η K, lastWeakLadder K η) ∂P ∂P := by
      rw [integral_map hA.aemeasurable (measurable_of_countable _).aestronglyMeasurable]


private lemma fixed_terminal_integral_tendsto (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (hi : Integrable (fun z : ℤ => (z : ℝ)) ν) (hm : mean ν < 0)
    (p : unitInterval) (hp : p ≠ 0) (hplim : Tendsto (weakLadderTail ν) atTop (𝓝 (p : ℝ)))
    (f : (ℕ × ℕ × ℕ) →ᵇ ℝ) (r : ℕ → ℕ) (hr : Tendsto r atTop atTop)
    {a : ℕ → ℕ} (ha : ∀ K : ℕ, ∀ᶠ n in atTop, K ≤ a n)
    (K : ℕ) :
    Tendsto (fun n => ∫ ω, f (recordCount (shiftSteps (a n) ω) (r n),
      recordCount ω K, lastWeakLadder K ω) ∂Measure.infinitePi (fun _ : ℕ => ν)) atTop
      (𝓝 (∫ e, (∫ ω, f (e, recordCount ω K, lastWeakLadder K ω)
        ∂Measure.infinitePi (fun _ : ℕ => ν)) ∂geometricMeasure p)) := by
  let P := Measure.infinitePi fun _ : ℕ => ν
  let g : ℕ → ℝ := fun e => ∫ ω, f (e, recordCount ω K, lastWeakLadder K ω) ∂P
  have hgm : Measurable g := measurable_of_countable g
  have hgb : ∀ e, |g e| ≤ ‖f‖ := by
    intro e
    rw [← Real.norm_eq_abs]
    calc
      ‖∫ ω, f (e, recordCount ω K, lastWeakLadder K ω) ∂P‖ ≤ ‖f‖ * P.real Set.univ :=
        norm_integral_le_of_norm_le_const (by
          filter_upwards [] with ω
          exact f.norm_coe_le_norm _)
      _ = ‖f‖ := by rw [probReal_univ, mul_one]
  have hgeo := fullRecordCount_law ν hi hm p hp hplim
  have hlim := (recordCount_integral_tendsto ν hi hm g ‖f‖ hgm hgb).comp hr
  rw [← hgeo, integral_map measurable_fullRecordCount.aemeasurable hgm.aestronglyMeasurable]
  apply Tendsto.congr' ?_ hlim
  filter_upwards [ha K] with n hKa
  rw [integral_terminal_shift ν f hKa]
  exact (integral_shift_record ν g (a n) (r n)).symm

/-- A measurable representative of the last global weak ladder time. -/
private noncomputable def globalLadder (ω : ℕ → ℤ) : ℕ :=
  liminf (fun n => lastWeakLadder n ω) atTop

private lemma measurable_globalLadder : Measurable globalLadder :=
  Measurable.liminf fun n => measurable_lastWeakLadder n

private lemma ae_globalT_eq_globalLadder (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (hi : Integrable (fun z : ℤ => (z : ℝ)) ν) (hm : mean ν < 0) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ => ν), globalT ω = globalLadder ω := by
  filter_upwards [ae_exists_not_late ν hi hm] with ω hω
  obtain ⟨K, hK⟩ := hω
  have hnot : ω ∉ lateWalk (K + 1) := by
    rintro ⟨j, hj, hw⟩
    exact hK ⟨j, by omega, hw⟩
  have he : (fun n => lastWeakLadder n ω) =ᶠ[atTop] fun _ => globalT ω := by
    filter_upwards [eventually_ge_atTop K] with n hn
    exact globalT_truncate_of_not_late ω hn hnot
  rw [globalLadder, liminf_congr he, liminf_const]

private lemma terminal_integral_tendsto_prod (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (hi : Integrable (fun z : ℤ => (z : ℝ)) ν) (hm : mean ν < 0)
    (p : unitInterval) (f : (ℕ × ℕ × ℕ) →ᵇ ℝ) :
    Tendsto (fun K => ∫ e, (∫ ω, f (e, recordCount ω K, lastWeakLadder K ω)
      ∂Measure.infinitePi (fun _ : ℕ => ν)) ∂geometricMeasure p) atTop
      (𝓝 (∫ z, f (z.1, fullRecordCount z.2, globalLadder z.2)
        ∂(geometricMeasure p).prod (Measure.infinitePi fun _ : ℕ => ν))) := by
  let P := Measure.infinitePi fun _ : ℕ => ν
  let R := (geometricMeasure p).prod P
  have hF (K : ℕ) : Measurable (fun z : ℕ × (ℕ → ℤ) =>
      f (z.1, recordCount z.2 K, lastWeakLadder K z.2)) :=
    f.continuous.measurable.comp (measurable_fst.prodMk
      (((measurable_recordCount' K).comp measurable_snd).prodMk
        ((measurable_lastWeakLadder K).comp measurable_snd)))
  have hlim : ∀ᵐ z ∂R, Tendsto (fun K => f (z.1, recordCount z.2 K,
      lastWeakLadder K z.2)) atTop (𝓝 (f (z.1, fullRecordCount z.2, globalLadder z.2))) := by
    have hMP : MeasurePreserving Prod.snd R P := measurePreserving_snd
    have hr := hMP.quasiMeasurePreserving.ae (ae_recordCount_tendsto ν hi hm)
    have ht := hMP.quasiMeasurePreserving.ae (ae_lastWeakLadder_tendsto ν hi hm)
    have hg := hMP.quasiMeasurePreserving.ae (ae_globalT_eq_globalLadder ν hi hm)
    filter_upwards [hr, ht, hg] with z hr ht hg
    rw [← hg]
    have he : Tendsto (fun _ : ℕ => z.1) atTop (𝓝 z.1) := tendsto_const_nhds
    have hpair : Tendsto (fun K => (z.1, recordCount z.2 K, lastWeakLadder K z.2)) atTop
        (𝓝 (z.1, fullRecordCount z.2, globalT z.2)) := by
      simp only [nhds_prod_eq]
      exact he.prodMk (hr.prodMk ht)
    exact f.continuous.tendsto _ |>.comp hpair
  have hconv := tendsto_integral_filter_of_dominated_convergence (μ := R) (fun _ => ‖f‖)
    (Eventually.of_forall fun K => (hF K).aestronglyMeasurable)
    (Eventually.of_forall fun K => ae_of_all R fun z => f.norm_coe_le_norm _)
    (integrable_const ‖f‖) hlim
  apply Tendsto.congr' ?_ hconv
  filter_upwards [] with K
  rw [integral_prod _ (Integrable.of_bound (hF K).aestronglyMeasurable ‖f‖
    (ae_of_all R fun z => f.norm_coe_le_norm _))]


private lemma integral_prod_geometric_eq_tsum (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (p : unitInterval) (hp : p ≠ 0) (G : ℕ → (ℕ → ℤ) → ℝ) (C : ℝ) (_hC : 0 ≤ C)
    (hGprod : Measurable (fun z : ℕ × (ℕ → ℤ) => G z.1 z.2))
    (hGm : ∀ e, Measurable (G e)) (hGb : ∀ e ω, |G e ω| ≤ C) :
    (∫ z, G z.1 z.2 ∂(geometricMeasure p).prod (Measure.infinitePi fun _ : ℕ => ν)) =
      ∫ ω, ∑' e : ℕ, (1 - (p : ℝ)) ^ e * (p : ℝ) * G e ω
        ∂Measure.infinitePi (fun _ : ℕ => ν) := by
  let P := Measure.infinitePi fun _ : ℕ => ν
  let R := (geometricMeasure p).prod P
  let w : ℕ → ℝ := fun e => (1 - (p : ℝ)) ^ e * (p : ℝ)
  have hw (e : ℕ) : 0 ≤ w e := mul_nonneg (pow_nonneg (by grind) e) p.2.1
  have hgeom : Summable w := (hasSum_one_geometricMeasure hp).summable
  have hInt : Integrable (fun z : ℕ × (ℕ → ℤ) => G z.1 z.2) R := by
    apply Integrable.of_bound hGprod.aestronglyMeasurable C
    filter_upwards [] with z
    simpa only [Real.norm_eq_abs] using hGb z.1 z.2
  have hFe_int (e : ℕ) : Integrable (fun ω => w e * G e ω) P := by
    apply Integrable.of_bound ((measurable_const.mul (hGm e)).aestronglyMeasurable) (w e * C)
    filter_upwards [] with ω
    change |w e * G e ω| ≤ w e * C
    rw [abs_mul, abs_of_nonneg (hw e)]
    exact mul_le_mul_of_nonneg_left (hGb e ω) (hw e)
  have hFe_sum : Summable (fun e => ∫ ω, ‖w e * G e ω‖ ∂P) := by
    apply (hgeom.mul_right C).of_nonneg_of_le
    · intro e
      exact integral_nonneg_of_ae (ae_of_all P fun ω => norm_nonneg _)
    · intro e
      calc
        (∫ ω, ‖w e * G e ω‖ ∂P) ≤ ∫ _ω : (ℕ → ℤ), w e * C ∂P := by
          apply integral_mono_ae (hFe_int e).norm (integrable_const (w e * C))
          filter_upwards [] with ω
          change |w e * G e ω| ≤ w e * C
          rw [abs_mul, abs_of_nonneg (hw e)]
          exact mul_le_mul_of_nonneg_left (hGb e ω) (hw e)
        _ = w e * C := by rw [integral_const, probReal_univ, one_smul]
  calc
    (∫ z, G z.1 z.2 ∂R) = ∫ e, ∫ ω, G e ω ∂P ∂geometricMeasure p := integral_prod _ hInt
    _ = ∑' e : ℕ, w e * ∫ ω, G e ω ∂P := by
      rw [integral_geometricMeasure hp]
      simp only [smul_eq_mul, w]
    _ = ∑' e : ℕ, ∫ ω, w e * G e ω ∂P := by
      apply tsum_congr
      intro e
      rw [integral_const_mul]
    _ = ∫ ω, ∑' e : ℕ, w e * G e ω ∂P :=
      integral_tsum_of_summable_integral_norm hFe_int hFe_sum

private lemma tendsto_of_two_stage (a c q : ℕ → ℝ) (b : ℕ → ℕ → ℝ) (L C : ℝ)
    (herr : ∀ K, ∀ᶠ n in atTop, |a n - b K n| ≤ 2 * C * q K)
    (hb : ∀ K, Tendsto (b K) atTop (𝓝 (c K))) (hc : Tendsto c atTop (𝓝 L))
    (hq : Tendsto q atTop (𝓝 0)) : Tendsto a atTop (𝓝 L) := by
  have hd : Tendsto (fun K => 2 * C * q K) atTop (𝓝 0) := by
    have hc0 : Tendsto (fun _ : ℕ => 2 * C) atTop (𝓝 (2 * C)) := tendsto_const_nhds
    simpa using hc0.mul hq
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hdε : ∀ᶠ K in atTop, 2 * C * q K < ε / 3 := hd.eventually_lt_const (by positivity)
  have hcε : ∀ᶠ K in atTop, dist (c K) L < ε / 3 :=
    hc.eventually (Metric.ball_mem_nhds _ (by positivity))
  obtain ⟨K, hKq, hKc⟩ := (hdε.and hcε).exists
  have hbε : ∀ᶠ n in atTop, dist (b K n) (c K) < ε / 3 :=
    (hb K).eventually (Metric.ball_mem_nhds _ (by positivity))
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((herr K).and hbε)
  refine ⟨N, fun n hn => ?_⟩
  have hab := (hN n hn).1
  have hbc := (hN n hn).2
  calc
    dist (a n) L ≤ dist (a n) (b K n) + dist (b K n) L := dist_triangle _ _ _
    _ ≤ |a n - b K n| + (dist (b K n) (c K) + dist (c K) L) := by
      rw [Real.dist_eq]
      exact add_le_add_right (dist_triangle _ _ _) _
    _ ≤ 2 * C * q K + (dist (b K n) (c K) + dist (c K) L) := by
      exact add_le_add_left hab _
    _ < ε / 3 + (ε / 3 + ε / 3) := by gcongr
    _ = ε := by ring


private lemma terminal_integral_tendsto (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (hi : Integrable (fun z : ℤ => (z : ℝ)) ν) (hm : mean ν < 0)
    (p : unitInterval) (hp : p ≠ 0) (f : (ℕ × ℕ × ℕ) →ᵇ ℝ) :
    Tendsto (fun K => ∫ e, (∫ ω, f (e, recordCount ω K, lastWeakLadder K ω)
      ∂Measure.infinitePi (fun _ : ℕ => ν)) ∂geometricMeasure p) atTop
      (𝓝 (∫ ω, ∑' e : ℕ, (1 - (p : ℝ)) ^ e * (p : ℝ) *
        f (e, fullRecordCount ω, globalT ω) ∂Measure.infinitePi (fun _ : ℕ => ν))) := by
  let P := Measure.infinitePi fun _ : ℕ => ν
  let G : ℕ → (ℕ → ℤ) → ℝ := fun e ω => f (e, fullRecordCount ω, globalLadder ω)
  have hGprod : Measurable (fun z : ℕ × (ℕ → ℤ) => G z.1 z.2) :=
    f.continuous.measurable.comp (measurable_fst.prodMk
      ((measurable_fullRecordCount.comp measurable_snd).prodMk
        (measurable_globalLadder.comp measurable_snd)))
  have hGm : ∀ e, Measurable (G e) := by
    intro e
    exact f.continuous.measurable.comp (measurable_const.prodMk
      (measurable_fullRecordCount.prodMk measurable_globalLadder))
  have hGb : ∀ e ω, |G e ω| ≤ ‖f‖ := by
    intro e ω
    simpa only [Real.norm_eq_abs, G] using f.norm_coe_le_norm (e, fullRecordCount ω, globalLadder ω)
  have hlim := terminal_integral_tendsto_prod ν hi hm p f
  rw [integral_prod_geometric_eq_tsum ν p hp G ‖f‖ (norm_nonneg f)
    hGprod hGm hGb] at hlim
  have heq : (∫ ω, ∑' e : ℕ, (1 - (p : ℝ)) ^ e * (p : ℝ) * G e ω ∂P) =
      ∫ ω, ∑' e : ℕ, (1 - (p : ℝ)) ^ e * (p : ℝ) *
        f (e, fullRecordCount ω, globalT ω) ∂P := by
    apply integral_congr_ae
    filter_upwards [ae_globalT_eq_globalLadder ν hi hm] with ω hω
    apply tsum_congr
    intro e
    dsimp only [G]
    rw [← hω]
  rw [heq] at hlim
  exact hlim

private lemma joint_terminal_error (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (f : (ℕ × ℕ × ℕ) →ᵇ ℝ) {a r n K : ℕ} (hKn : K ≤ n) :
    |(∫ ω, f (recordCount (shiftSteps a ω) r, recordCount ω n, lastWeakLadder n ω)
      ∂Measure.infinitePi (fun _ : ℕ => ν)) -
      ∫ ω, f (recordCount (shiftSteps a ω) r, recordCount ω K, lastWeakLadder K ω)
      ∂Measure.infinitePi (fun _ : ℕ => ν)| ≤
      2 * ‖f‖ * (Measure.infinitePi fun _ : ℕ => ν).real (lateWalk (K + 1)) := by
  let P := Measure.infinitePi fun _ : ℕ => ν
  have hs : Measurable (shiftSteps a) :=
    Measurable.of_eval fun i => measurable_pi_apply (a + i)
  have hA : Measurable (fun ω => recordCount (shiftSteps a ω) r) :=
    (measurable_recordCount' r).comp hs
  have hF : Measurable (fun ω => f (recordCount (shiftSteps a ω) r,
      recordCount ω n, lastWeakLadder n ω)) :=
    f.continuous.measurable.comp (hA.prodMk
      ((measurable_recordCount' n).prodMk (measurable_lastWeakLadder n)))
  have hG : Measurable (fun ω => f (recordCount (shiftSteps a ω) r,
      recordCount ω K, lastWeakLadder K ω)) :=
    f.continuous.measurable.comp (hA.prodMk
      ((measurable_recordCount' K).prodMk (measurable_lastWeakLadder K)))
  apply integral_sub_le_of_eq_off P hF.aestronglyMeasurable hG.aestronglyMeasurable
    (fun ω => by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm _)
    (fun ω => by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm _)
    (measurableSet_lateWalk (K + 1))
  intro ω hω
  rw [recordCount_truncate ω hKn hω, lastWeakLadder_truncate ω hKn hω]

private lemma joint_record_limit (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (hi : Integrable (fun z : ℤ => (z : ℝ)) ν) (hm : mean ν < 0)
    (p : unitInterval) (hp : p ≠ 0) (hplim : Tendsto (weakLadderTail ν) atTop (𝓝 (p : ℝ)))
    (f : (ℕ × ℕ × ℕ) →ᵇ ℝ) (r a : ℕ → ℕ) (hr : Tendsto r atTop atTop)
    (ha : ∀ K : ℕ, ∀ᶠ n in atTop, K ≤ a n) :
    Tendsto (fun n => ∫ ω, f (recordCount (shiftSteps (a n) ω) (r n),
      recordCount ω n, lastWeakLadder n ω) ∂Measure.infinitePi (fun _ : ℕ => ν)) atTop
      (𝓝 (∫ ω, ∑' e : ℕ, (1 - (p : ℝ)) ^ e * (p : ℝ) *
        f (e, fullRecordCount ω, globalT ω) ∂Measure.infinitePi (fun _ : ℕ => ν))) := by
  let P := Measure.infinitePi fun _ : ℕ => ν
  let c : ℕ → ℝ := fun K => ∫ e, (∫ ω, f (e, recordCount ω K, lastWeakLadder K ω) ∂P)
    ∂geometricMeasure p
  let q : ℕ → ℝ := fun K => P.real (lateWalk (K + 1))
  let b : ℕ → ℕ → ℝ := fun K n => ∫ ω, f (recordCount (shiftSteps (a n) ω) (r n),
    recordCount ω K, lastWeakLadder K ω) ∂P
  apply tendsto_of_two_stage _ c q b _ ‖f‖
  · intro K
    filter_upwards [eventually_ge_atTop K] with n hn
    exact joint_terminal_error ν f hn
  · intro K
    exact fixed_terminal_integral_tendsto ν hi hm p hp hplim f r hr ha K
  · exact terminal_integral_tendsto ν hi hm p hp f
  · exact (lateWalk_tendsto ν hi hm).comp (tendsto_add_atTop_nat 1)


theorem main {μ : Measure ℕ} [IsProbabilityMeasure μ] {θ : ℝ} (hμ : HTheta μ θ)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (f : (ℕ × ℕ × ℕ) →ᵇ ℝ) :
    Tendsto (fun n : ℕ => ∫ k, f (walkH k ⌊n * s⌋₊, walkH k n, walkJ k n) ∂offspringSeqLaw μ)
      atTop (𝓝 (∫ k, ∑' e : ℕ, (1 - offspringMean μ) * offspringMean μ ^ e *
          f (e, walkM k (walkT k), walkT k) ∂offspringSeqLaw μ)) := by
  obtain ⟨L, hL⟩ := Bridge.exists_isNongenericLaw hμ
  let ν := BGW.Probability.WordStatistics.incrementLaw μ
  let _ : IsProbabilityMeasure ν := by
    unfold ν BGW.Probability.WordStatistics.incrementLaw
    infer_instance
  let p : unitInterval := ⟨1 - offspringMean μ, sub_nonneg.mpr hμ.mean_lt_one.le, by
    exact sub_le_self _ hμ.mean_pos.le⟩
  have hp0 : 0 < (p : ℝ) := sub_pos.mpr hμ.mean_lt_one
  have hp : p ≠ 0 := by
    intro h
    have hz : (p : ℝ) = 0 := congrArg Subtype.val h
    exact hp0.ne' hz
  obtain ⟨hint, hmean⟩ := step_integrable_mean hL
  have hneg : mean ν < 0 := by
    change mean (BGW.Probability.WordStatistics.incrementLaw μ) < 0
    rw [hmean]
    exact sub_neg.mpr hμ.mean_lt_one
  have hplim : Tendsto (weakLadderTail ν) atTop (𝓝 (p : ℝ)) := by
    apply weakLadderTail_atTop hL
    dsimp [p, offspringMean]
    ring
  let r : ℕ → ℕ := fun n => ⌊(n : ℝ) * s⌋₊
  let a : ℕ → ℕ := fun n => n - r n
  have hr : Tendsto r atTop atTop := by
    apply tendsto_nat_floor_atTop.comp
    simpa only [mul_comm] using tendsto_natCast_atTop_atTop.const_mul_atTop hs0
  have hrn (n : ℕ) : r n ≤ n := by
    have hf : ((r n : ℕ) : ℝ) ≤ (n : ℝ) * s := Nat.floor_le (by positivity)
    have hle : ((r n : ℕ) : ℝ) ≤ (n : ℝ) := by
      have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith
    exact_mod_cast hle
  have ha : ∀ K : ℕ, ∀ᶠ n in atTop, K ≤ a n := by
    intro K
    have ht : Tendsto (fun n : ℕ => (1 - s) * (n : ℝ)) atTop atTop := by
      simpa only [mul_comm] using
        tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr hs1)
    filter_upwards [ht.eventually_ge_atTop (K : ℝ)] with n hn
    have hf : ((r n : ℕ) : ℝ) ≤ (n : ℝ) * s := Nat.floor_le (by positivity)
    have hle : (K : ℝ) ≤ (n : ℝ) - (r n : ℝ) := by linarith
    have hsub : ((n - r n : ℕ) : ℝ) = (n : ℝ) - (r n : ℝ) := by
      rw [Nat.cast_sub (hrn n)]
    change K ≤ n - r n
    exact_mod_cast (hsub ▸ hle)
  have hm : Measurable stepSeq := by
    apply Measurable.of_eval
    intro i
    change Measurable (fun k : ℕ → ℕ => (k i : ℤ) - 1)
    fun_prop
  have hTM : AEMeasurable globalT (Measure.infinitePi fun _ : ℕ => ν) :=
    measurable_globalLadder.aemeasurable.congr ((ae_globalT_eq_globalLadder ν hint hneg).mono fun _ h => h.symm)
  have hGmeas : AEStronglyMeasurable
      (fun ω => ∑' e : ℕ, (1 - (p : ℝ)) ^ e * (p : ℝ) *
        f (e, fullRecordCount ω, globalT ω)) (Measure.infinitePi fun _ : ℕ => ν) := by
    apply AEStronglyMeasurable.tsum
    intro e
    have hFmeas : AEMeasurable (fun ω => f (e, fullRecordCount ω, globalT ω))
        (Measure.infinitePi fun _ : ℕ => ν) :=
      f.continuous.measurable.comp_aemeasurable (measurable_const.aemeasurable.prodMk
        (measurable_fullRecordCount.aemeasurable.prodMk hTM))
    exact hFmeas.const_mul _ |>.aestronglyMeasurable
  have htarget :
      (∫ ω, ∑' e : ℕ, (1 - (p : ℝ)) ^ e * (p : ℝ) *
        f (e, fullRecordCount ω, globalT ω) ∂Measure.infinitePi (fun _ : ℕ => ν)) =
      ∫ k, ∑' e : ℕ, (1 - offspringMean μ) * offspringMean μ ^ e *
        f (e, walkM k (walkT k), walkT k) ∂offspringSeqLaw μ := by
    have hGmap : AEStronglyMeasurable
        (fun ω => ∑' e : ℕ, (1 - (p : ℝ)) ^ e * (p : ℝ) *
          f (e, fullRecordCount ω, globalT ω)) ((offspringSeqLaw μ).map stepSeq) := by
      rw [map_stepSeq]
      exact hGmeas
    have hi := integral_map (μ := offspringSeqLaw μ) hm.aemeasurable hGmap
    rw [map_stepSeq] at hi
    calc
      (∫ ω, ∑' e : ℕ, (1 - (p : ℝ)) ^ e * (p : ℝ) *
          f (e, fullRecordCount ω, globalT ω) ∂Measure.infinitePi (fun _ : ℕ => ν)) =
          ∫ k, ∑' e : ℕ, (1 - (p : ℝ)) ^ e * (p : ℝ) *
            f (e, fullRecordCount (stepSeq k), globalT (stepSeq k)) ∂offspringSeqLaw μ := hi
      _ = _ := by
        let hMP : MeasurePreserving stepSeq (offspringSeqLaw μ)
            (Measure.infinitePi fun _ : ℕ => ν) := ⟨hm, map_stepSeq μ⟩
        apply integral_congr_ae
        filter_upwards [hMP.quasiMeasurePreserving.ae (ae_exists_not_late ν hint hneg)] with k hk
        obtain ⟨K, hK⟩ := hk
        have hnot : stepSeq k ∉ lateWalk (K + 1) := by
          rintro ⟨j, hj, hw⟩
          exact hK ⟨j, by omega, hw⟩
        apply tsum_congr
        intro e
        rw [walkM_eq_pathM, walkT_eq_globalT,
          pathM_globalT_eq_fullRecordCount_of_not_late (stepSeq k) hnot]
        dsimp [p]
        ring
  have hlim := joint_record_limit ν hint hneg p hp hplim f r a hr ha
  rw [htarget] at hlim
  apply Tendsto.congr' ?_ hlim
  filter_upwards [] with n
  exact (integral_reversed_records μ f (hrn n)).symm

end NongenericBGWTrees.Proofs.Lemma2_12
