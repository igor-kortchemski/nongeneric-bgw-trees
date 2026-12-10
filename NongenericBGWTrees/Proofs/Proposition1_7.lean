/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import NongenericBGWTrees.SectionDefs
public import NongenericBGWTrees.Bridge
public import BGW.LocallyFinite.ExcursionLaw

/-! Helper lemmas for the proof of Proposition 1.7. -/

@[expose] public section

open MeasureTheory Filter Topology BGW ProbabilityTheory
open scoped BoundedContinuousFunction

namespace NongenericBGWTrees.Proofs.Proposition1_7

private def wordVec (n : ℕ) (x : List ℤ) : Fin n → ℤ := fun i => x.getD i 0

private def walkPrefix {n : ℕ} (x : Fin n → ℤ) (j : ℕ) : ℤ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < j), x i

private lemma walkPrefix_eq_sum_take {n : ℕ} (x : List ℤ) (hlen : x.length = n) (j : ℕ) :
    walkPrefix (wordVec n x) j = (x.take j).sum := by
  classical
  have hsum : walkPrefix (wordVec n x) j =
      ∑ a ∈ Finset.range (min j n), x.getD a 0 := by
    unfold walkPrefix
    rw [Finset.sum_filter]
    change (∑ a : Fin n, if (a : ℕ) < j then x.getD a 0 else 0) = _
    rw [Fin.sum_univ_eq_sum_range
      (fun a => if a < j then x.getD a 0 else 0) n]
    rw [← Finset.sum_filter]
    congr 1
    ext a
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_range]
    omega
  have htake : ∀ j : ℕ, (∑ a ∈ Finset.range (min j n), x.getD a 0) =
      (x.take j).sum := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      by_cases hj : j < n
      · have ih' : (∑ a ∈ Finset.range j, x.getD a 0) = (x.take j).sum := by
          simpa [Nat.min_eq_left hj.le] using ih
        rw [Nat.min_eq_left (show j + 1 ≤ n by omega), Finset.sum_range_succ, ih',
          List.sum_take_succ x j (by omega), List.getD_eq_getElem _ _ (by omega)]
      · have ih' : (∑ a ∈ Finset.range n, x.getD a 0) = (x.take j).sum := by
          simpa [Nat.min_eq_right (show n ≤ j by omega)] using ih
        rw [Nat.min_eq_right (show n ≤ j + 1 by omega), ih',
          List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
  rw [hsum, htake]

private lemma bridge_pos {n : ℕ} {x : List ℤ} (hx : x ∈ bridgeWords n) : 0 < n := by
  obtain ⟨hlen, -, hsum⟩ := hx
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : x = [] := List.length_eq_zero_iff.mp hlen
    simp [this] at hsum
  · exact hn

private lemma vervaatIndex_spec {n : ℕ} {x : List ℤ} (hx : x ∈ bridgeWords n) :
    let f := wordVec n x
    let v := vervaatIndex f
    1 ≤ v ∧ v ≤ n ∧
      (∀ i ∈ Finset.Icc 1 n, walkPrefix f v ≤ walkPrefix f i) ∧
      ∀ i ∈ Finset.Icc 1 n, i < v → walkPrefix f v + 1 ≤ walkPrefix f i := by
  classical
  dsimp only
  let f := wordVec n x
  let P : ℕ → Prop := fun j => j ∈ Finset.Icc 1 n ∧
    ∀ i ∈ Finset.Icc 1 n, walkPrefix f j ≤ walkPrefix f i
  have hn : 0 < n := bridge_pos hx
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image (Finset.Icc 1 n) (walkPrefix f)
    ⟨n, Finset.mem_Icc.mpr ⟨hn, le_rfl⟩⟩
  have hex : ∃ j, P j := ⟨j, hj, hmin⟩
  let v := Nat.find hex
  have hv : P v := Nat.find_spec hex
  have hv1 : 1 ≤ v := (Finset.mem_Icc.mp hv.1).1
  have hvn : v ≤ n := (Finset.mem_Icc.mp hv.1).2
  have hfind : ((List.range n).map (· + 1)).find?
      (fun j => decide (∀ i ∈ Finset.Icc 1 n, walkPrefix f j ≤ walkPrefix f i)) = some v := by
    rw [List.find?_eq_some_iff_getElem]
    refine ⟨by simp only [decide_eq_true_eq]; exact hv.2, v - 1, by simp; omega, ?_, ?_⟩
    · simp only [List.getElem_map, List.getElem_range]
      omega
    · intro r hr
      have hnot : ¬ P (r + 1) := Nat.find_min hex (by omega)
      have hnotall : ¬ ∀ i ∈ Finset.Icc 1 n,
          walkPrefix f (r + 1) ≤ walkPrefix f i := by
        intro hall
        apply hnot
        refine ⟨?_, hall⟩
        simp only [Finset.mem_Icc]
        omega
      simp only [List.getElem_map, List.getElem_range, hnotall, decide_false,
        Bool.not_false]
  have hindex : vervaatIndex f = v := by
    unfold vervaatIndex
    change (((List.range n).map (· + 1)).find?
      (fun j => decide (∀ i ∈ Finset.Icc 1 n, walkPrefix f j ≤ walkPrefix f i))).getD 0 = v
    rw [hfind]
    rfl
  rw [hindex]
  change 1 ≤ v ∧ v ≤ n ∧
    (∀ i ∈ Finset.Icc 1 n, walkPrefix f v ≤ walkPrefix f i) ∧
    ∀ i ∈ Finset.Icc 1 n, i < v → walkPrefix f v + 1 ≤ walkPrefix f i
  refine ⟨hv1, hvn, hv.2, ?_⟩
  intro i hi hiv
  have hnot : ¬ P i := Nat.find_min hex hiv
  have hnotmin : ¬ ∀ l ∈ Finset.Icc 1 n, walkPrefix f i ≤ walkPrefix f l :=
    fun h => hnot ⟨hi, h⟩
  have hnotle : ¬ walkPrefix f i ≤ walkPrefix f v := fun hle =>
    hnotmin fun l hl => hle.trans (hv.2 l hl)
  omega

private lemma isTreeExcursion_rotate_vervaatIndex {n : ℕ} {x : List ℤ}
    (hx : x ∈ bridgeWords n) :
    IsTreeExcursion (x.rotate (vervaatIndex (wordVec n x))) := by
  classical
  have hx' := hx
  obtain ⟨hlen, hge, hsum⟩ := hx
  obtain ⟨hv1, hvn, hmin, hfirst⟩ := vervaatIndex_spec hx'
  have hn : 0 < n := bridge_pos hx'
  have hnmem : n ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hn, le_rfl⟩
  have hp (j : ℕ) : walkPrefix (wordVec n x) j = (x.take j).sum :=
    walkPrefix_eq_sum_take x hlen j
  have hvn' : vervaatIndex (wordVec n x) ≤ x.length := by omega
  refine ⟨fun a ha => hge a (List.mem_rotate.mp ha), ?_, ?_⟩
  · rw [(List.rotate_perm x _).sum_eq]
    exact hsum
  · intro k hk
    have hklen : k < n := by simpa [hlen] using hk
    rw [sum_take_rotate x hvn' (by omega), hlen, hsum]
    split_ifs with hkv
    · rw [← hp, ← hp]
      by_cases hvk : vervaatIndex (wordVec n x) + k = n
      · have hm := hmin n hnmem
        have hpre : walkPrefix (wordVec n x) n =
            walkPrefix (wordVec n x) (vervaatIndex (wordVec n x) + k) :=
          congrArg (walkPrefix (wordVec n x)) hvk.symm
        omega
      · have hm := hmin (vervaatIndex (wordVec n x) + k)
          (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        omega
    · rw [← hp, ← hp]
      have hr1 : 1 ≤ k - (n - vervaatIndex (wordVec n x)) := by omega
      have hrv : k - (n - vervaatIndex (wordVec n x)) <
          vervaatIndex (wordVec n x) := by omega
      have hrmem : k - (n - vervaatIndex (wordVec n x)) ∈ Finset.Icc 1 n :=
        Finset.mem_Icc.mpr ⟨hr1, by omega⟩
      have hm := hfirst _ hrmem hrv
      omega

private lemma ofFn_vervaat_wordVec {n : ℕ} {x : List ℤ} (hlen : x.length = n) :
    List.ofFn (vervaat (wordVec n x)) = x.rotate (vervaatIndex (wordVec n x)) := by
  classical
  subst n
  apply List.ext_getElem (by simp)
  intro k hk₁ hk₂
  simp only [List.length_ofFn, List.length_rotate] at hk₁ hk₂
  simp only [List.getElem_ofFn, vervaat, wordVec]
  rw [List.getD_eq_getElem _ _ (Nat.mod_lt _ (by omega))]
  rw [List.getElem_rotate, Nat.add_comm]


private lemma ofFn_wordVec {n : ℕ} {x : List ℤ} (hlen : x.length = n) :
    List.ofFn (wordVec n x) = x := by
  apply List.ext_getElem (by simp [hlen])
  intro k hk₁ hk₂
  simp only [List.length_ofFn] at hk₁
  simp only [List.getElem_ofFn, wordVec]
  rw [List.getD_eq_getElem _ _ (by omega)]

private lemma vervaat_rotated_increments {n : ℕ} (t : PlaneTree) (ht : t.size = n)
    (i : Fin n) :
    vervaat (wordVec n (t.increments.rotate i)) = wordVec n t.increments := by
  classical
  have hlen : t.increments.length = n := by rw [PlaneTree.length_increments, ht]
  let x := t.increments.rotate (i : ℕ)
  have hx : x ∈ bridgeWords n := (PlaneTree.shiftMap n (⟨t, ht⟩, i)).2
  have hxlen : x.length = n := hx.1
  let v := vervaatIndex (wordVec n x)
  let c := (n - (i : ℕ)) % n
  have hn : 0 < n := Fin.pos i
  have hcomp : x.rotate c = t.increments := by
    dsimp [x, c]
    rw [List.rotate_rotate]
    rcases Nat.eq_zero_or_pos (i : ℕ) with hi0 | hi0
    · simp [hi0]
    · rw [Nat.mod_eq_of_lt (by omega), show (i : ℕ) + (n - (i : ℕ)) = n by omega,
        ← hlen, List.rotate_length]
  have hc : c < n := Nat.mod_lt _ hn
  have hvex : IsTreeExcursion (x.rotate v) := isTreeExcursion_rotate_vervaatIndex hx
  have hv : v ≤ n := (vervaatIndex_spec hx).2.1
  have hvmod : v % n < n := Nat.mod_lt _ hn
  have hvid : v % n = c := (exists_unique_rotate_isTreeExcursion hx).unique
    ⟨hvmod, by rw [← hxlen, List.rotate_mod]; exact hvex⟩
    ⟨hc, by rw [hcomp]; exact PlaneTree.isTreeExcursion_increments t⟩
  apply List.ofFn_injective
  rw [ofFn_vervaat_wordVec hxlen, ofFn_wordVec hlen]
  change x.rotate v = t.increments
  rw [← List.rotate_mod x v, hxlen, hvid, hcomp]

private def steps {n : ℕ} (ω : Fin n → ℕ) : Fin n → ℤ := fun i => (ω i : ℤ) - 1

private lemma steps_eq_wordVec_stepWord {n : ℕ} (ω : Fin n → ℕ) :
    steps ω = wordVec n (stepWord ω) := by
  funext i
  change (ω i : ℤ) - 1 = (List.ofFn fun i => (ω i : ℤ) - 1).getD i 0
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp only [List.getElem_ofFn]

private lemma steps_countsOfWord {n : ℕ} {x : List ℤ} (hlen : x.length = n)
    (hge : ∀ a ∈ x, -1 ≤ a) :
    steps (countsOfWord n x) = wordVec n x := by
  rw [steps_eq_wordVec_stepWord, stepWord_countsOfWord hlen hge]

private lemma vervaat_steps_countsOfWord_rotated_increments {n : ℕ}
    (t : PlaneTree) (ht : t.size = n) (i : Fin n) :
    vervaat (steps (countsOfWord n (t.increments.rotate i))) =
      steps (countsOfWord n t.increments) := by
  have hlen : t.increments.length = n := by rw [PlaneTree.length_increments, ht]
  have hge : ∀ a ∈ t.increments.rotate i, -1 ≤ a := fun a ha =>
    PlaneTree.neg_one_le_increment t (List.mem_rotate.mp ha)
  rw [steps_countsOfWord (by simp [hlen]) hge,
    steps_countsOfWord hlen (fun _ ha => PlaneTree.neg_one_le_increment t ha)]
  exact vervaat_rotated_increments t ht i



private def firstCounts (n : ℕ) (k : ℕ → ℕ) : Fin n → ℕ := fun i => k i

private lemma measurable_firstCounts (n : ℕ) : Measurable (firstCounts n) := by
  unfold firstCounts
  fun_prop

private def rangeFinEquiv (n : ℕ) : {i // i ∈ Finset.range n} ≃ Fin n where
  toFun i := ⟨i, Finset.mem_range.mp i.2⟩
  invFun i := ⟨i, Finset.mem_range.mpr i.2⟩
  left_inv i := by ext; rfl
  right_inv i := by ext; rfl

private lemma map_firstCounts (ρ : Measure ℕ) [IsProbabilityMeasure ρ] (n : ℕ) :
    (offspringSeqLaw ρ).map (firstCounts n) = Measure.pi (fun _ : Fin n => ρ) := by
  let e := rangeFinEquiv n
  have hcomp : firstCounts n =
      (MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℕ) e) ∘ (Finset.range n).restrict := by
    funext k i
    rfl
  rw [hcomp, offspringSeqLaw,
    ← Measure.map_map (by fun_prop) (by fun_prop), Measure.infinitePi_map_restrict]
  exact Measure.pi_map_piCongrLeft e (fun _ : Fin n => ρ)

private lemma map_cond_preimage {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) {f : α → β} (hf : Measurable f) (A : Set β) (hA : MeasurableSet A) :
    (μ[|f ⁻¹' A]).map f = (μ.map f)[|A] := by
  ext s hs
  rw [Measure.map_apply hf hs, cond_apply (hf hA), cond_apply hA,
    Measure.map_apply hf (hA.inter hs), Measure.map_apply hf hA, Set.preimage_inter]

private lemma mem_countBridges_iff_sum_steps {n : ℕ} (ω : Fin n → ℕ) :
    ω ∈ countBridges n ↔ ∑ i, steps ω i = -1 := by
  simp only [countBridges, Set.mem_ofPred_eq, steps, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [← Nat.cast_sum]
  omega

private lemma walk_eq_sum_steps (k : ℕ → ℕ) (n : ℕ) :
    walk k n = ∑ i, steps (firstCounts n k) i := by
  unfold walk
  rw [Finset.sum_range]
  rfl

private lemma preimage_countBridges (n : ℕ) :
    firstCounts n ⁻¹' countBridges n = {k | walk k n = -1} := by
  ext k
  rw [Set.mem_preimage, mem_countBridges_iff_sum_steps, ← walk_eq_sum_steps]
  rfl


private lemma sum_stepWord {n : ℕ} (ω : Fin n → ℕ) :
    (stepWord ω).sum = ∑ i, steps ω i := by
  unfold stepWord steps
  rw [List.sum_ofFn]

private lemma mem_countExcursions_iff {n : ℕ} (ω : Fin n → ℕ) :
    ω ∈ countExcursions n ↔
      (∑ i, steps ω i = -1) ∧ ∀ m < n, ((stepWord ω).take m).sum ≠ -1 := by
  have hge : ∀ a ∈ stepWord ω, -1 ≤ a := by
    intro a ha
    change a ∈ List.ofFn (fun i => (ω i : ℤ) - 1) at ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    omega
  rw [countExcursions]
  constructor
  · intro h
    refine ⟨?_, fun m hm => ?_⟩
    · rw [← sum_stepWord]
      exact h.2.1
    · have hnonneg := h.2.2 m (by simpa [stepWord] using hm)
      omega
  · rintro ⟨hsum, hfirst⟩
    refine ⟨hge, ?_, ?_⟩
    · rw [sum_stepWord]
      exact hsum
    · intro m hm
      by_contra hnonneg
      have hm' : m < n := by simpa [stepWord] using hm
      have hle : ((stepWord ω).take m).sum ≤ -1 := by omega
      obtain ⟨l, hlm, hlsum, -⟩ := exists_first_sum_take_eq hge (v := -1) (by omega) hle
      exact hfirst l (by omega) hlsum

private lemma walk_eq_sum_take_stepWord (k : ℕ → ℕ) (n : ℕ) :
    ∀ m ≤ n, walk k m = ((stepWord (firstCounts n k)).take m).sum := by
  intro m hm
  induction m with
  | zero => simp [walk]
  | succ m ih =>
      have hmn : m ≤ n := by omega
      have hmlt : m < n := by omega
      rw [walk, Finset.sum_range_succ]
      change walk k m + ((k m : ℤ) - 1) = _
      rw [ih hmn, List.sum_take_succ _ _ (by simp [stepWord]; omega)]
      simp [firstCounts, stepWord]

private lemma firstCounts_mem_countExcursions_iff (k : ℕ → ℕ) (n : ℕ) :
    firstCounts n k ∈ countExcursions n ↔ IsFirstHit k n := by
  rw [mem_countExcursions_iff]
  constructor
  · rintro ⟨hsum, hfirst⟩
    refine ⟨?_, fun m hm => ?_⟩
    · rw [walk_eq_sum_steps]
      exact hsum
    · rw [walk_eq_sum_take_stepWord k n m (by omega)]
      exact hfirst m hm
  · rintro ⟨hsum, hfirst⟩
    refine ⟨?_, fun m hm => ?_⟩
    · rw [← walk_eq_sum_steps]
      exact hsum
    · rw [← walk_eq_sum_take_stepWord k n m (by omega)]
      exact hfirst m hm

private lemma preimage_countExcursions (n : ℕ) :
    firstCounts n ⁻¹' countExcursions n = {k | IsFirstHit k n} := by
  ext k
  rw [Set.mem_preimage, firstCounts_mem_countExcursions_iff]
  rfl

private lemma cond_bridge_map_firstCounts (ρ : Measure ℕ) [IsProbabilityMeasure ρ] (n : ℕ) :
    ((offspringSeqLaw ρ)[|{k | walk k n = -1}]).map (firstCounts n) =
      (Measure.pi fun _ : Fin n => ρ)[|countBridges n] := by
  rw [← preimage_countBridges,
    map_cond_preimage _ (measurable_firstCounts n) _ (Set.to_countable _).measurableSet, map_firstCounts]

private lemma cond_excursion_map_firstCounts (ρ : Measure ℕ) [IsProbabilityMeasure ρ] (n : ℕ) :
    ((offspringSeqLaw ρ)[|{k | IsFirstHit k n}]).map (firstCounts n) =
      (Measure.pi fun _ : Fin n => ρ)[|countExcursions n] := by
  rw [← preimage_countExcursions,
    map_cond_preimage _ (measurable_firstCounts n) _ (Set.to_countable _).measurableSet, map_firstCounts]

private lemma map_vervaat_cond_bridge (ρ : Measure ℕ) [IsProbabilityMeasure ρ]
    {n : ℕ} (hn : 1 ≤ n) :
    ((Measure.pi fun _ : Fin n => ρ)[|countBridges n]).map (fun ω => vervaat (steps ω)) =
      ((Measure.pi fun _ : Fin n => ρ)[|countExcursions n]).map steps := by
  classical
  ext A hA
  rw [Measure.map_apply (measurable_of_countable _) hA,
    cond_pi_countBridges_apply_eq_tsum, ENNReal.tsum_prod',
    Measure.map_apply (measurable_of_countable _) hA,
    cond_pi_countExcursions_apply_eq_tsum]
  refine tsum_congr fun t => ?_
  have hind (i : Fin n) :
      Set.indicator ((fun ω => vervaat (steps ω)) ⁻¹' A) (1 : (Fin n → ℕ) → ENNReal)
          (countsOfWord n (t.1.increments.rotate i)) =
        Set.indicator (steps ⁻¹' A) 1 (countsOfWord n t.1.increments) := by
    change (if vervaat (steps (countsOfWord n (t.1.increments.rotate i))) ∈ A then
        (1 : ENNReal) else 0) =
      if steps (countsOfWord n t.1.increments) ∈ A then 1 else 0
    rw [vervaat_steps_countsOfWord_rotated_increments t.1 t.2 i]
  refine (tsum_congr fun i : Fin n => congrArg
    (fun c : ENNReal => (n : ENNReal)⁻¹ *
      (LocallyFinite.bienaymeLaw ρ)[|LocallyFinite.sizeEvent n] {t.1.toLocallyFinite} * c)
    (hind i)).trans ?_
  rw [tsum_fintype]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn' : (n : ENNReal) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  calc
    (n : ENNReal) * ((n : ENNReal)⁻¹ *
        (LocallyFinite.bienaymeLaw ρ)[|LocallyFinite.sizeEvent n] {t.1.toLocallyFinite} *
          Set.indicator (steps ⁻¹' A) 1 (countsOfWord n t.1.increments)) =
      ((n : ENNReal) * (n : ENNReal)⁻¹) *
        ((LocallyFinite.bienaymeLaw ρ)[|LocallyFinite.sizeEvent n] {t.1.toLocallyFinite} *
          Set.indicator (steps ⁻¹' A) 1 (countsOfWord n t.1.increments)) := by ring
    _ = _ := by rw [ENNReal.mul_inv_cancel hn' (ENNReal.natCast_ne_top n), one_mul]


theorem main (ρ : Measure ℕ) [IsProbabilityMeasure ρ] {n : ℕ} (hn : 1 ≤ n)
    (hpos : 0 < offspringSeqLaw ρ {k | walk k n = -1}) :
    ((offspringSeqLaw ρ)[|{k | walk k n = -1}]).map (fun k => vervaat (jumps n k)) =
      ((offspringSeqLaw ρ)[|{k | IsFirstHit k n}]).map (jumps n) := by
  have _hpos := hpos
  have hleft : (fun k => vervaat (jumps n k)) =
      (fun ω => vervaat (steps ω)) ∘ firstCounts n := rfl
  have hright : jumps n = steps ∘ firstCounts n := rfl
  rw [hleft, hright,
    ← Measure.map_map (measurable_of_countable _) (measurable_firstCounts n),
    ← Measure.map_map (measurable_of_countable _) (measurable_firstCounts n),
    cond_bridge_map_firstCounts, cond_excursion_map_firstCounts]
  exact map_vervaat_cond_bridge ρ hn

end NongenericBGWTrees.Proofs.Proposition1_7
