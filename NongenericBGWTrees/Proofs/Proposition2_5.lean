/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import NongenericBGWTrees.SectionDefs

/-! Helper lemmas for the proof of Proposition 2.5. -/

@[expose] public section

namespace NongenericBGWTrees.Proofs.Proposition2_5

open BGW

private theorem degrees_suffix_zero (t : PlaneTree) : [0] <:+ t.degrees := by
  induction t with
  | node ts ih =>
    by_cases hts : ts = []
    · subst ts
      simp
    have hlast : ts.getLast hts ∈ ts := List.getLast_mem hts
    have hs : (ts.getLast hts).degrees <:+ (ts.map PlaneTree.degrees).flatten := by
      conv_rhs =>
        rw [← List.dropLast_append_getLast hts, List.map_append, List.flatten_append]
      have h := List.suffix_append (ts.dropLast.map PlaneTree.degrees).flatten
        ((ts.getLast hts).degrees)
      simpa only [List.map_singleton, List.flatten_singleton] using h
    rw [PlaneTree.degrees_node]
    exact (ih _ hlast).trans (hs.trans (List.suffix_cons _ _))

private theorem degrees_nonempty (t : PlaneTree) : t.degrees ≠ [] := by
  intro h
  have hlen := congrArg List.length h
  have hpos := t.size_pos
  simp only [PlaneTree.length_degrees, List.length_nil] at hlen
  omega

private theorem maxDegree_eq_listMaxDegree (t : PlaneTree) :
    maxDegree t = BGW.Probability.WordStatistics.listMaxDegree t.degrees := by
  change t.degrees.foldr max 0 = t.degrees.toFinset.sup id
  induction t.degrees with
  | nil => simp
  | cons d ds ih => simp [ih]

private theorem firstMaxIndex_lt (t : PlaneTree) : firstMaxIndex t < t.size := by
  rw [← PlaneTree.length_degrees, firstMaxIndex, maxDegree_eq_listMaxDegree]
  exact List.idxOf_lt_length_of_mem
    (BGW.Probability.WordStatistics.listMaxDegree_mem (degrees_nonempty t))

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

private theorem lukasiewicz_succ (t : PlaneTree) {i : ℕ} (hi : i < t.size) :
    lukasiewicz t (i + 1) = lukasiewicz t i + ((t.degrees[i]'(by simpa) : ℤ) - 1) := by
  rw [lukasiewicz_eq_sum_take, lukasiewicz_eq_sum_take,
    List.take_succ_eq_append_getElem (l := t.increments) (by simpa using hi),
    List.sum_append]
  simp [PlaneTree.increments]

private theorem lukasiewicz_size (t : PlaneTree) : lukasiewicz t t.size = -1 := by
  rw [lukasiewicz_eq_sum_take, List.take_of_length_le]
  · exact PlaneTree.sum_increments t
  · simp

private theorem lukasiewicz_nonneg (t : PlaneTree) {i : ℕ} (hi : i < t.size) :
    0 ≤ lukasiewicz t i := by
  rw [lukasiewicz_eq_sum_take]
  exact PlaneTree.sum_take_increments_nonneg t (by simpa using hi)

private theorem lukasiewicz_pred_size (t : PlaneTree) : lukasiewicz t (t.size - 1) = 0 := by
  have hlast : t.degrees.getLast (degrees_nonempty t) = 0 := by
    have h := (degrees_suffix_zero t).getLast (by simp)
    simpa using h.symm
  have hsplit := congrArg (fun l : List ℕ => (l.map fun d : ℕ => (d : ℤ) - 1).sum)
    (List.dropLast_append_getLast (degrees_nonempty t))
  rw [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
    hlast, List.map_dropLast] at hsplit
  have htotal : lukasiewicz t t.size = lukasiewicz t (t.size - 1) - 1 := by
    rw [lukasiewicz_eq_sum_take, lukasiewicz_eq_sum_take,
      ← PlaneTree.length_increments t, ← List.dropLast_eq_take,
      List.take_of_length_le (Nat.le_refl _)]
    simp only [PlaneTree.increments]
    omega
  rw [lukasiewicz_size] at htotal
  omega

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
    have hidx : firstMaxIndex t + (i + 1) < t.size := by
      omega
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

private theorem lukasiewicz_add_offset (t : PlaneTree) (u i : ℕ) :
    lukasiewicz t (u + i) = lukasiewicz t u + ((t.increments.drop u).take i).sum := by
  rw [lukasiewicz_eq_sum_take, lukasiewicz_eq_sum_take, List.take_add, List.sum_append]

private theorem tildeW_eq_original_sub (t : PlaneTree) {i : ℕ}
    (hi : firstMaxIndex t + i < t.size) :
    tildeW t i = lukasiewicz t (firstMaxIndex t + i + 1) -
      lukasiewicz t (firstMaxIndex t + 1) := by
  rw [tildeW_eq_take_drop t hi,
    show firstMaxIndex t + i + 1 = firstMaxIndex t + 1 + i by omega,
    lukasiewicz_add_offset]
  ring


private theorem tildeW_boundary (t : PlaneTree) :
    tildeW t (t.size - 1 - firstMaxIndex t) =
      -1 - lukasiewicz t (firstMaxIndex t + 1) := by
  have hU := firstMaxIndex_lt t
  rw [tildeW_eq_original_sub t (by omega),
    show firstMaxIndex t + (t.size - 1 - firstMaxIndex t) + 1 = t.size by omega,
    lukasiewicz_size]

private theorem tildeW_lt_of_lt_boundary (t : PlaneTree) {i : ℕ}
    (hi : i < t.size - 1 - firstMaxIndex t) :
    tildeW t (t.size - 1 - firstMaxIndex t) < tildeW t i := by
  have hU := firstMaxIndex_lt t
  rw [tildeW_boundary, tildeW_eq_original_sub t (by omega)]
  have hnonneg := lukasiewicz_nonneg t (i := firstMaxIndex t + i + 1) (by omega)
  omega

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

private theorem tildeW_boundary_le (t : PlaneTree) {i : ℕ} (hi : i < t.size) :
    tildeW t (t.size - 1 - firstMaxIndex t) ≤ tildeW t i := by
  have hU := firstMaxIndex_lt t
  by_cases h : i < t.size - 1 - firstMaxIndex t
  · exact (tildeW_lt_of_lt_boundary t h).le
  · have hqi : t.size - 1 - firstMaxIndex t ≤ i := by omega
    have hdiff := tildeW_boundary_add t (j := i - (t.size - 1 - firstMaxIndex t)) (by omega)
    rw [show t.size - 1 - firstMaxIndex t + (i - (t.size - 1 - firstMaxIndex t)) = i by omega]
      at hdiff
    have hnonneg := lukasiewicz_nonneg t
      (i := i - (t.size - 1 - firstMaxIndex t)) (by omega)
    omega

private theorem foldr_min_le_of_mem {l : List ℤ} {a : ℤ} (ha : a ∈ l) :
    l.foldr min 0 ≤ a := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp ha with rfl | ha
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih ha)

private theorem foldr_min_eq_zero_or_mem (l : List ℤ) :
    l.foldr min 0 = 0 ∨ ∃ a ∈ l, l.foldr min 0 = a := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases h : a ≤ l.foldr min 0
    · rw [List.foldr_cons, min_eq_left h]
      exact Or.inr ⟨a, by simp, rfl⟩
    · rw [List.foldr_cons, min_eq_right (le_of_not_ge h)]
      rcases ih with hzero | ⟨b, hb, heq⟩
      · exact Or.inl hzero
      · exact Or.inr ⟨b, by simp [hb], heq⟩

private theorem tildeW_boundary_isMinimum (t : PlaneTree) :
    ((List.range t.size).map (tildeW t)).foldr min 0 =
      tildeW t (t.size - 1 - firstMaxIndex t) := by
  have hU := firstMaxIndex_lt t
  apply le_antisymm
  · apply foldr_min_le_of_mem
    apply List.mem_map.mpr
    exact ⟨t.size - 1 - firstMaxIndex t, List.mem_range.mpr (by omega), rfl⟩
  · rcases foldr_min_eq_zero_or_mem ((List.range t.size).map (tildeW t)) with hzero |
      ⟨a, ha, hfold⟩
    · rw [hzero]
      simpa [tildeW_zero] using tildeW_boundary_le t (i := 0) (by omega)
    · rw [hfold]
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
      exact tildeW_boundary_le t (List.mem_range.mp hi)

private theorem tildeI_eq_boundary (t : PlaneTree) :
    tildeI t = t.size - 1 - firstMaxIndex t := by
  have hU := firstMaxIndex_lt t
  let m := ((List.range t.size).map (tildeW t)).foldr min 0
  have hm : m = tildeW t (t.size - 1 - firstMaxIndex t) := tildeW_boundary_isMinimum t
  have hfind : (List.range t.size).find?
      (fun i => decide (tildeW t i = m)) = some (t.size - 1 - firstMaxIndex t) := by
    apply List.find?_eq_some_iff_getElem.mpr
    constructor
    · simp [hm]
    · refine ⟨t.size - 1 - firstMaxIndex t, by simp; omega, by simp, ?_⟩
      intro j hj
      have hne : tildeW t j ≠ m := by
        rw [hm]
        exact ne_of_gt (tildeW_lt_of_lt_boundary t hj)
      simp [hne]
  change ((List.range t.size).find?
    (fun i => decide (tildeW t i = m))).getD 0 = _
  rw [hfind]
  rfl

private theorem firstMaxIndex_eq_sub_tildeI (t : PlaneTree) :
    firstMaxIndex t = t.size - 1 - tildeI t := by
  have hU := firstMaxIndex_lt t
  rw [tildeI_eq_boundary]
  omega

private theorem maxDegree_eq_bgw (t : PlaneTree) :
    maxDegree t = PlaneTree.maxDegree t := maxDegree_eq_listMaxDegree t

private theorem uStar_eq_maxDegreeVertex (t : PlaneTree) :
    uStar t = PlaneTree.maxDegreeVertex t := by
  have hv : t.vertices[firstMaxIndex t]? = some (PlaneTree.maxDegreeVertex t) := by
    rw [firstMaxIndex, maxDegree_eq_listMaxDegree]
    exact PlaneTree.maxDegreeVertex_eq_getElem?_idxOf t
  rw [uStar, List.getD_eq_getElem?_getD, hv]
  rfl

private theorem vertices_firstMaxIndex (t : PlaneTree) :
    t.vertices[firstMaxIndex t]? = some (uStar t) := by
  rw [uStar_eq_maxDegreeVertex, firstMaxIndex, maxDegree_eq_listMaxDegree]
  exact PlaneTree.maxDegreeVertex_eq_getElem?_idxOf t

private theorem fringe_uStar (t : PlaneTree) :
    t.fringe? (uStar t) = some (PlaneTree.maxDegreeFringe t) := by
  rw [uStar_eq_maxDegreeVertex]
  exact PlaneTree.fringe_maxDegreeVertex t

private theorem subtreeAt_eq_of_fringe {t s : PlaneTree} {u : List ℕ}
    (h : t.fringe? u = some s) : subtreeAt t u = s := by
  induction u generalizing t with
  | nil => simpa [subtreeAt] using h
  | cons i u ih =>
    simp only [PlaneTree.fringe?_cons] at h
    cases hc : t.children[i]? with
    | none => simp [hc] at h
    | some r =>
      simp only [subtreeAt, hc]
      apply ih
      simpa [hc] using h

private theorem attachedForest_eq_take (t : PlaneTree) {k : ℕ}
    (hk : 1 ≤ k) (hkmax : k ≤ maxDegree t) :
    attachedForest t 1 k = (PlaneTree.attachedForest t).take k := by
  apply List.ext_getElem
  · simp only [attachedForest, List.length_map, List.length_range, List.length_take,
      PlaneTree.length_attachedForest, ← maxDegree_eq_bgw]
    omega
  · intro i hi hi'
    have hik : i < k := by simpa [attachedForest] using hi
    have hiforest : i < (PlaneTree.attachedForest t).length := by
      rw [PlaneTree.length_attachedForest, ← maxDegree_eq_bgw]
      omega
    simp only [attachedForest, List.getElem_map, List.getElem_range, List.getElem_take]
    have hvalid : 1 ≤ i + 1 ∧ i + 1 ≤ maxDegree t := by omega
    simp only [attachedTree, hvalid, and_self, ↓reduceIte]
    apply subtreeAt_eq_of_fringe
    rw [uStar_eq_maxDegreeVertex, PlaneTree.fringe_maxDegreeVertex_child]
    simp [PlaneTree.attachedChild, List.getElem?_eq_getElem hiforest]

private theorem forestSize_eq_size (f : List PlaneTree) :
    forestSize f = PlaneForest.size f := rfl

private theorem forestLukasiewicz_eq_sum_take (f : List PlaneTree) (i : ℕ) :
    forestLukasiewicz f i = ((PlaneForest.increments f).take i).sum := by
  have hcode : PlaneForest.increments f =
      (f.flatMap PlaneTree.degrees).map (fun d : ℕ => (d : ℤ) - 1) := by
    unfold PlaneForest.increments PlaneTree.increments
    induction f with
    | nil => simp
    | cons t f ih =>
      simp only [List.map_cons, List.flatten_cons, List.flatMap_cons, List.map_append, ih]
  unfold forestLukasiewicz
  rw [hcode]
  generalize f.flatMap PlaneTree.degrees = ds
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

private theorem children_increments_prefix (t : PlaneTree) :
    PlaneForest.increments (PlaneTree.attachedForest t) <+:
      t.increments.drop (firstMaxIndex t + 1) := by
  have hfr := PlaneTree.increments_fringe_prefix (vertices_firstMaxIndex t) (fringe_uStar t)
  have hcode : (PlaneTree.maxDegreeFringe t).increments =
      (((PlaneTree.maxDegreeFringe t).children.length : ℤ) - 1) ::
        PlaneForest.increments (PlaneTree.maxDegreeFringe t).children := by
    rw [← PlaneTree.node_children (PlaneTree.maxDegreeFringe t),
      PlaneTree.increments_node]
    simp only [PlaneTree.children_node]
    rfl
  rw [hcode] at hfr
  have hdrop := hfr.drop 1
  simpa only [List.drop_succ_cons, List.drop_drop, List.drop_zero,
    PlaneTree.attachedForest] using hdrop

private theorem attachedForest_increments_prefix (t : PlaneTree) {k : ℕ}
    (hk : 1 ≤ k) (hkmax : k ≤ maxDegree t) :
    PlaneForest.increments (attachedForest t 1 k) <+:
      t.increments.drop (firstMaxIndex t + 1) := by
  rw [attachedForest_eq_take t hk hkmax]
  apply List.IsPrefix.trans _ (children_increments_prefix t)
  exact ((List.take_prefix k (PlaneTree.attachedForest t)).map
    PlaneTree.increments).flatten

private theorem firstMaxIndex_add_forestSize_lt (t : PlaneTree) {k : ℕ}
    (hk : 1 ≤ k) (hkmax : k ≤ maxDegree t) :
    firstMaxIndex t + forestSize (attachedForest t 1 k) < t.size := by
  obtain ⟨rest, hrest⟩ := attachedForest_increments_prefix t hk hkmax
  have hlen : (PlaneForest.increments (attachedForest t 1 k)).length + rest.length =
      t.size - (firstMaxIndex t + 1) := by
    calc
      _ = ((PlaneForest.increments (attachedForest t 1 k)) ++ rest).length := by simp
      _ = (t.increments.drop (firstMaxIndex t + 1)).length := congrArg List.length hrest
      _ = t.size - (firstMaxIndex t + 1) := by simp
  have hF : forestSize (attachedForest t 1 k) =
      (PlaneForest.increments (attachedForest t 1 k)).length := by
    rw [forestSize_eq_size, PlaneForest.length_increments]
  have hU := firstMaxIndex_lt t
  omega

private theorem attachedForest_increments_eq_take (t : PlaneTree) {k : ℕ}
    (hk : 1 ≤ k) (hkmax : k ≤ maxDegree t) :
    (t.increments.drop (firstMaxIndex t + 1)).take (forestSize (attachedForest t 1 k)) =
      PlaneForest.increments (attachedForest t 1 k) := by
  obtain ⟨rest, hrest⟩ := attachedForest_increments_prefix t hk hkmax
  rw [forestSize_eq_size, ← PlaneForest.length_increments, ← hrest,
    List.take_append_length]

private theorem tildeW_eq_attachedForest (t : PlaneTree) {k i : ℕ}
    (hk : 1 ≤ k) (hkmax : k ≤ maxDegree t) (hi : i ≤ forestSize (attachedForest t 1 k)) :
    tildeW t i = forestLukasiewicz (attachedForest t 1 k) i := by
  have hbound := firstMaxIndex_add_forestSize_lt t hk hkmax
  rw [tildeW_eq_take_drop t (by omega), forestLukasiewicz_eq_sum_take]
  have htake : (t.increments.drop (firstMaxIndex t + 1)).take i =
      ((t.increments.drop (firstMaxIndex t + 1)).take
        (forestSize (attachedForest t 1 k))).take i := by
    rw [List.take_take, Nat.min_eq_left hi]
  rw [htake, attachedForest_increments_eq_take t hk hkmax]

private theorem neg_length_lt_sum_take_increments (f : List PlaneTree) {i : ℕ}
    (hi : i < (PlaneForest.increments f).length) :
    -(f.length : ℤ) < ((PlaneForest.increments f).take i).sum := by
  induction f generalizing i with
  | nil => simp [PlaneForest.increments] at hi
  | cons s f ih =>
    simp only [PlaneForest.increments, List.map_cons, List.flatten_cons] at hi ⊢
    by_cases his : i < s.increments.length
    · rw [List.take_append_of_le_length his.le]
      have hnonneg := PlaneTree.sum_take_increments_nonneg s his
      simp only [List.length_cons, Int.natCast_add, Int.natCast_one]
      omega
    · have hle : s.increments.length ≤ i := by omega
      rw [List.take_append, List.take_of_length_le hle, List.sum_append,
        PlaneTree.sum_increments]
      have htail : i - s.increments.length < (PlaneForest.increments f).length := by
        change i - s.increments.length < (f.map PlaneTree.increments).flatten.length
        simp only [List.length_append] at hi
        omega
      have hfnonneg := ih htail
      change -((f.length : ℤ)) <
        (((f.map PlaneTree.increments).flatten.take (i - s.increments.length)).sum) at hfnonneg
      simp only [List.length_cons, Int.natCast_add, Int.natCast_one]
      omega

private theorem neg_eq_forestLukasiewicz_at_size (f : List PlaneTree) :
    forestLukasiewicz f (forestSize f) = -(f.length : ℤ) := by
  rw [forestLukasiewicz_eq_sum_take, forestSize_eq_size,
    ← PlaneForest.length_increments, List.take_of_length_le (Nat.le_refl _)]
  exact PlaneForest.sum_increments f

private theorem neg_lt_forestLukasiewicz_of_lt_size (f : List PlaneTree) {i : ℕ}
    (hi : i < forestSize f) : -(f.length : ℤ) < forestLukasiewicz f i := by
  rw [forestLukasiewicz_eq_sum_take]
  apply neg_length_lt_sum_take_increments
  rw [PlaneForest.length_increments, ← forestSize_eq_size]
  exact hi

private theorem attachedForest_length (t : PlaneTree) {k : ℕ}
    (hk : 1 ≤ k) (hkmax : k ≤ maxDegree t) : (attachedForest t 1 k).length = k := by
  rw [attachedForest_eq_take t hk hkmax]
  simp only [List.length_take, PlaneTree.length_attachedForest, ← maxDegree_eq_bgw]
  omega

private theorem tildeZeta_eq_forestSize_and_path (t : PlaneTree) {k : ℕ}
    (hk : 1 ≤ k) (hkmax : k ≤ maxDegree t) :
    tildeZeta t k = forestSize (attachedForest t 1 k) ∧
      ∀ i ≤ tildeZeta t k, tildeW t i = forestLukasiewicz (attachedForest t 1 k) i := by
  have hbound := firstMaxIndex_add_forestSize_lt t hk hkmax
  have hend : tildeW t (forestSize (attachedForest t 1 k)) = -(k : ℤ) := by
    rw [tildeW_eq_attachedForest t hk hkmax (Nat.le_refl _),
      neg_eq_forestLukasiewicz_at_size, attachedForest_length t hk hkmax]
  have hbefore : ∀ i < forestSize (attachedForest t 1 k), tildeW t i ≠ -(k : ℤ) := by
    intro i hi
    rw [tildeW_eq_attachedForest t hk hkmax hi.le]
    have hgt := neg_lt_forestLukasiewicz_of_lt_size (attachedForest t 1 k) hi
    rw [attachedForest_length t hk hkmax] at hgt
    omega
  have hfind : (List.range t.size).find?
      (fun i => decide (tildeW t i = -(k : ℤ))) =
        some (forestSize (attachedForest t 1 k)) := by
    apply List.find?_eq_some_iff_getElem.mpr
    constructor
    · simp [hend]
    · refine ⟨forestSize (attachedForest t 1 k), by simp; omega, by simp, ?_⟩
      intro j hj
      simp [hbefore j hj]
  have hzeta : tildeZeta t k = forestSize (attachedForest t 1 k) := by
    change ((List.range t.size).find? (fun i => decide (tildeW t i = -(k : ℤ)))).getD 0 = _
    rw [hfind]
    rfl
  refine ⟨hzeta, ?_⟩
  intro i hi
  rw [hzeta] at hi
  exact tildeW_eq_attachedForest t hk hkmax hi

theorem main (t : PlaneTree) :
    firstMaxIndex t = t.size - 1 - tildeI t ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ maxDegree t →
      tildeZeta t k = forestSize (attachedForest t 1 k) ∧
      ∀ i ≤ tildeZeta t k, tildeW t i = forestLukasiewicz (attachedForest t 1 k) i) ∧
    ∀ j ≤ firstMaxIndex t, lukasiewicz t j = tildeW t (tildeI t + j) - tildeW t (tildeI t) := by
  refine ⟨firstMaxIndex_eq_sub_tildeI t, ?_, ?_⟩
  · intro k hk hkmax
    exact tildeZeta_eq_forestSize_and_path t hk hkmax
  · intro j hj
    rw [tildeI_eq_boundary]
    exact (tildeW_boundary_add t hj).symm

end NongenericBGWTrees.Proofs.Proposition2_5
