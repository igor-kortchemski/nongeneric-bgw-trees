/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import NongenericBGWTrees.Defs
public import BGW.LocallyFinite.NongenericHeight
public import BGW.LocallyFinite.NongenericAttachedForestAuxPath
public import BGW.LocallyFinite.NongenericInvarianceAuxModel

/-!
# Bridge to `random-trees-lean`

Rewriting lemmas between the paper-facing definitions and the library interface.
-/

@[expose] public section

open MeasureTheory Filter Topology BGW ProbabilityTheory
open scoped BoundedContinuousFunction ENNReal BigOperators

namespace NongenericBGWTrees.Bridge

local instance : MeasurableSpace PlaneTree := ⊤
local instance : MeasurableSingletonClass PlaneTree := ⟨fun _ => trivial⟩

theorem exists_isNongenericLaw {μ : Measure ℕ} {θ : ℝ} (h : HTheta μ θ) :
    ∃ L, BGW.LocallyFinite.IsNongenericLaw μ θ L := by
  obtain ⟨L, hL, hatom⟩ := h.tail
  exact ⟨L, h.one_lt, hL.1, hL.2.2.2, hL.2.1, hL.2.2.1, hatom,
    h.mean_pos, h.mean_lt_one⟩

theorem hTheta_of_isNongenericLaw {μ : Measure ℕ} {θ : ℝ} {L : ℝ → ℝ}
    (h : BGW.LocallyFinite.IsNongenericLaw μ θ L) : HTheta μ θ := by
  exact ⟨h.one_lt, h.mean_pos, h.mean_lt_one,
    ⟨L, ⟨h.measurable, h.nonneg, h.eventually_pos, h.slowlyVarying⟩, h.atom⟩⟩

theorem integrable_natCast {μ : Measure ℕ} {θ : ℝ} (h : HTheta μ θ) :
    Integrable (fun k : ℕ => (k : ℝ)) μ := by
  by_contra hn
  have hp := h.mean_pos
  rw [offspringMean, integral_undef hn] at hp
  exact (lt_irrefl 0 hp)

theorem offspringMean_eq_ofReal {μ : Measure ℕ} {θ : ℝ} (h : HTheta μ θ) :
    BGW.LocallyFinite.offspringMean μ = ENNReal.ofReal (offspringMean μ) := by
  simpa only [BGW.LocallyFinite.offspringMean, offspringMean, ENNReal.ofReal_natCast] using
    (ofReal_integral_eq_lintegral_ofReal (integrable_natCast h)
      (ae_of_all μ fun k => Nat.cast_nonneg k)).symm

theorem offspringMean_toReal {μ : Measure ℕ} {θ : ℝ} (h : HTheta μ θ) :
    (BGW.LocallyFinite.offspringMean μ).toReal = offspringMean μ := by
  rw [offspringMean_eq_ofReal h, ENNReal.toReal_ofReal h.mean_pos.le]

theorem offspringMean_ne_zero {μ : Measure ℕ} {θ : ℝ} (h : HTheta μ θ) :
    BGW.LocallyFinite.offspringMean μ ≠ 0 := by
  intro hm
  have hr := offspringMean_toReal h
  rw [hm, ENNReal.toReal_zero] at hr
  exact h.mean_pos.ne hr

theorem offspringMean_ne_top {μ : Measure ℕ} {θ : ℝ} (h : HTheta μ θ) :
    BGW.LocallyFinite.offspringMean μ ≠ ⊤ := by
  rw [offspringMean_eq_ofReal h]
  exact ENNReal.ofReal_ne_top

theorem offspringMean_toReal_lt_one {μ : Measure ℕ} {θ : ℝ} (h : HTheta μ θ) :
    (BGW.LocallyFinite.offspringMean μ).toReal < 1 := by
  rw [offspringMean_toReal h]
  exact h.mean_lt_one

theorem maxDegree_eq (t : PlaneTree) : maxDegree t = t.maxDegree := by
  rw [t.maxDegree_eq_degrees_sup]
  exact List.foldr_sup_eq_sup_toFinset t.degrees

theorem firstMaxIndex_eq (t : PlaneTree) :
    firstMaxIndex t = BGW.LocallyFinite.firstMaxIndex t.degrees := by
  rw [firstMaxIndex, BGW.LocallyFinite.firstMaxIndex, BGW.Probability.WordStatistics.listMaxDegree,
    ← List.foldr_sup_eq_sup_toFinset]
  rfl

theorem uStar_eq (t : PlaneTree) : uStar t = t.maxDegreeVertex := by
  have h := t.maxDegreeVertex_eq_getElem?_firstMaxIndex
  rw [← firstMaxIndex_eq] at h
  simp only [uStar, List.getD_eq_getElem?_getD, h, Option.getD_some]

private lemma foldr_max_eq_listMaxDegree (ds : List ℕ) :
    ds.foldr max 0 = BGW.Probability.WordStatistics.listMaxDegree ds := by
  exact List.foldr_sup_eq_sup_toFinset ds

private lemma erase_eq_eraseIdx_idxOf (a : ℕ) (ds : List ℕ) :
    ds.erase a = ds.eraseIdx (ds.idxOf a) := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.erase_cons, List.idxOf_cons]
    split_ifs with h
    · simp
    · rw [List.eraseIdx_cons_succ, ih]

theorem secondMaxDegree_eq (t : PlaneTree) : secondMaxDegree t = t.secondMaxDegree := by
  rw [secondMaxDegree, BGW.PlaneTree.secondMaxDegree,
    BGW.Probability.WordStatistics.listSecondMaxDegree, ← foldr_max_eq_listMaxDegree,
    ← foldr_max_eq_listMaxDegree]
  simp only [firstMaxIndex, maxDegree]
  exact congrArg (fun ds => ds.foldr max 0) (erase_eq_eraseIdx_idxOf _ t.degrees).symm

private lemma foldr_map_max_eq_toFinset_sup {α : Type*} [DecidableEq α]
    (xs : List α) (f : α → ℕ) : (xs.map f).foldr max 0 = xs.toFinset.sup f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem heightAt_eq (t : PlaneTree) (i : ℕ) : heightAt t i = t.heightSeq i := rfl

theorem height_eq (t : PlaneTree) : height t = t.treeHeight := by
  rw [t.treeHeight_eq_vertices_sup]
  exact foldr_map_max_eq_toFinset_sup t.vertices List.length

theorem gwWeight_eq_toReal_weight (μ : Measure ℕ) [IsProbabilityMeasure μ] (t : PlaneTree) :
    gwWeight μ t = (PlaneTree.weight (fun d => μ {d}) t).toReal := by
  simp only [gwWeight, PlaneTree.weight, measureReal_def]
  induction t.degrees with
  | nil => rfl
  | cons d ds ih => simp [ih]

private lemma weight_ne_top (μ : Measure ℕ) [IsProbabilityMeasure μ] (t : PlaneTree) :
    PlaneTree.weight (fun d => μ {d}) t ≠ ⊤ := by
  simp only [PlaneTree.weight]
  induction t.degrees with
  | nil => simp
  | cons d ds ih => exact ENNReal.mul_ne_top (measure_ne_top _ _) ih


theorem sizeProb_eq (μ : Measure ℕ) [IsProbabilityMeasure μ] (n : ℕ) :
    sizeProb μ n = (BGW.LocallyFinite.bienaymeLaw μ).real (BGW.LocallyFinite.sizeEvent n) := by
  rw [measureReal_def, BGW.LocallyFinite.bienaymeLaw_sizeEvent]
  rw [ENNReal.tsum_toReal_eq]
  · calc
      sizeProb μ n = ∑' t : PlaneTree,
          {t : PlaneTree | t.size = n}.indicator (gwWeight μ) t := tsum_subtype _ _
      _ = ∑' t : PlaneTree,
          (if t.size = n then PlaneTree.weight (fun d => μ {d}) t else 0).toReal := by
        apply tsum_congr
        intro t
        by_cases ht : t.size = n
        · simp [ht, gwWeight_eq_toReal_weight]
        · simp [ht]
  · intro t
    split_ifs
    · exact weight_ne_top μ t
    · exact ENNReal.zero_ne_top

private lemma atom_one_ne_one {μ : Measure ℕ} {θ : ℝ} [IsProbabilityMeasure μ]
    (h : HTheta μ θ) : μ {1} ≠ 1 := by
  intro hμ1
  have hae : ∀ᵐ k : ℕ ∂μ, k = 1 := by
    rw [ae_iff, show {a : ℕ | ¬a = 1} = {1}ᶜ from by ext k; simp]
    exact (prob_compl_eq_zero_iff (measurableSet_singleton (1 : ℕ))).2 hμ1
  have hm1 : ∫ k, (k : ℝ) ∂μ = 1 := by
    calc
      _ = ∫ _ : ℕ, (1 : ℝ) ∂μ := integral_congr_ae (hae.mono fun k hk => by simp [hk])
      _ = 1 := by simp
  exact h.mean_lt_one.ne hm1

private lemma ae_finiteVertices {μ : Measure ℕ} {θ : ℝ} (h : HTheta μ θ)
    [IsProbabilityMeasure μ] :
    ∀ᵐ T ∂BGW.LocallyFinite.bienaymeLaw μ, BGW.LocallyFinite.FiniteVertices T := by
  apply BGW.LocallyFinite.ae_finiteVertices_bienaymeLaw μ
  · change BGW.LocallyFinite.offspringMean μ ≤ 1
    rw [offspringMean_eq_ofReal h]
    exact (ENNReal.ofReal_le_one).2 h.mean_lt_one.le
  · exact atom_one_ne_one h

theorem sizeGeProb_eq (μ : Measure ℕ) [IsProbabilityMeasure μ] {θ : ℝ}
    (h : HTheta μ θ) (n : ℕ) :
    sizeGeProb μ n = (BGW.LocallyFinite.bienaymeLaw μ).real
      (BGW.StableTrees.Attraction.sizeGeEvent n) := by
  have hr : (BGW.LocallyFinite.bienaymeLaw μ).restrict
      {T | BGW.LocallyFinite.FiniteVertices T} = BGW.LocallyFinite.bienaymeLaw μ :=
    Measure.restrict_eq_self_of_ae_mem (ae_finiteVertices h)
  rw [← hr, BGW.LocallyFinite.bienaymeLaw_restrict_finiteVertices, measureReal_def,
    Measure.sum_apply _ (BGW.StableTrees.DiscreteForest.measurableSet_sizeGeEvent n),
    ENNReal.tsum_toReal_eq]
  · calc
      sizeGeProb μ n = ∑' t : PlaneTree,
          {t : PlaneTree | n ≤ t.size}.indicator (gwWeight μ) t := by
        unfold sizeGeProb
        exact tsum_subtype _ _
      _ = _ := by
        apply tsum_congr
        intro t
        by_cases ht : n ≤ t.size
        · have hm : t.toLocallyFinite ∈ BGW.StableTrees.Attraction.sizeGeEvent n :=
            (BGW.StableTrees.DiscreteForest.toLocallyFinite_mem_sizeGe t n).2 ht
          simp [ht, hm, Measure.smul_apply,
            Measure.dirac_apply' _ (BGW.StableTrees.DiscreteForest.measurableSet_sizeGeEvent n),
            gwWeight_eq_toReal_weight]
        · have hm : t.toLocallyFinite ∉ BGW.StableTrees.Attraction.sizeGeEvent n :=
            fun hm => ht ((BGW.StableTrees.DiscreteForest.toLocallyFinite_mem_sizeGe t n).1 hm)
          simp [ht, hm, Measure.smul_apply,
            Measure.dirac_apply' _ (BGW.StableTrees.DiscreteForest.measurableSet_sizeGeEvent n)]
  · intro t
    by_cases ht : n ≤ t.size
    · have hm : t.toLocallyFinite ∈ BGW.StableTrees.Attraction.sizeGeEvent n :=
        (BGW.StableTrees.DiscreteForest.toLocallyFinite_mem_sizeGe t n).2 ht
      simp [Measure.smul_apply,
        Measure.dirac_apply' _ (BGW.StableTrees.DiscreteForest.measurableSet_sizeGeEvent n),
        hm, weight_ne_top]
    · have hm : t.toLocallyFinite ∉ BGW.StableTrees.Attraction.sizeGeEvent n :=
        fun hm => ht ((BGW.StableTrees.DiscreteForest.toLocallyFinite_mem_sizeGe t n).1 hm)
      simp [Measure.smul_apply,
        Measure.dirac_apply' _ (BGW.StableTrees.DiscreteForest.measurableSet_sizeGeEvent n), hm]

theorem condAtom_real (μ : Measure ℕ) [IsProbabilityMeasure μ] (n : ℕ) (t : PlaneTree) :
    ((BGW.LocallyFinite.bienaymeLaw μ)[|BGW.LocallyFinite.sizeEvent n]).real
        {t.toLocallyFinite} =
      if t.size = n then gwWeight μ t / sizeProb μ n else 0 := by
  rw [measureReal_def, BGW.LocallyFinite.cond_sizeEvent_singleton]
  split_ifs with ht
  · rw [ENNReal.toReal_div, gwWeight_eq_toReal_weight, sizeProb_eq]
    rfl
  · rfl

private lemma condLaw_coefficient (μ : Measure ℕ) [IsProbabilityMeasure μ] (n : ℕ)
    (t : {t : PlaneTree // t.size = n}) :
    ENNReal.ofReal (gwWeight μ t / sizeProb μ n) =
      ((BGW.LocallyFinite.bienaymeLaw μ)[|BGW.LocallyFinite.sizeEvent n])
        {t.1.toLocallyFinite} := by
  have h := congrArg ENNReal.ofReal (condAtom_real μ n t.1)
  simp only [t.2, ↓reduceIte] at h
  rw [← h]
  exact ENNReal.ofReal_toReal (measure_ne_top _ _)

theorem condProb_eq (μ : Measure ℕ) [IsProbabilityMeasure μ] (n : ℕ) (Q : PlaneTree → Prop) :
    condProb μ n Q = ((BGW.LocallyFinite.bienaymeLaw μ)[|BGW.LocallyFinite.sizeEvent n]).real
      (BGW.StableTrees.LeafConditioning.finiteTreeEvent Q) := by
  classical
  have himage : BGW.StableTrees.LeafConditioning.finiteTreeEvent Q =
      PlaneTree.toLocallyFinite '' {t | Q t} := by
    ext T
    simp only [BGW.StableTrees.LeafConditioning.finiteTreeEvent, Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨t, rfl, hQ⟩
      exact ⟨t, hQ, rfl⟩
    · rintro ⟨t, hQ, rfl⟩
      exact ⟨t, rfl, hQ⟩
  rw [himage, measureReal_def, BGW.LocallyFinite.cond_sizeEvent_image_eq_tsum,
    ENNReal.tsum_toReal_eq]
  · calc
      condProb μ n Q = ∑' t : PlaneTree,
          {t : PlaneTree | t.size = n ∧ Q t}.indicator
            (fun t => gwWeight μ t / sizeProb μ n) t := by
          unfold condProb
          exact tsum_subtype {t : PlaneTree | t.size = n ∧ Q t}
            (fun t => gwWeight μ t / sizeProb μ n)
      _ = ∑' t : ↥{t : PlaneTree | t.size = n},
          ((((BGW.LocallyFinite.bienaymeLaw μ)[|BGW.LocallyFinite.sizeEvent n])
              {t.1.toLocallyFinite}) *
            ({t : PlaneTree | Q t}.indicator 1 t.1)).toReal := by
        conv_rhs => rw [tsum_subtype {t : PlaneTree | t.size = n}
          (fun t => ((((BGW.LocallyFinite.bienaymeLaw μ)[|BGW.LocallyFinite.sizeEvent n])
            {t.toLocallyFinite}) * ({t : PlaneTree | Q t}.indicator 1 t)).toReal)]
        apply tsum_congr
        intro t
        by_cases hn : t.size = n
        · by_cases hQ : Q t
          · simp [hn, hQ]
            symm
            simpa only [measureReal_def, hn, ↓reduceIte] using condAtom_real μ n t
          · simp [hn, hQ]
        · simp [hn]
      _ = _ := rfl
  · intro t
    apply ENNReal.mul_ne_top (measure_ne_top _ _)
    by_cases hQ : Q t.1 <;> simp [Set.indicator, hQ]

theorem condLaw_eq (μ : Measure ℕ) [IsProbabilityMeasure μ] {E : Type*} [MeasurableSpace E]
    (n : ℕ) (X : PlaneTree → E) :
    condLaw μ n X = (BGW.LocallyFinite.sizeConditionedPlaneTreeLaw μ n).map X := by
  rw [condLaw, BGW.LocallyFinite.sizeConditionedPlaneTreeLaw,
    Measure.map_sum (measurable_of_countable X).aemeasurable]
  congr 1
  funext t
  rw [Measure.map_smul _ (measurable_of_countable X).aemeasurable,
    Measure.map_dirac' (measurable_of_countable X), condLaw_coefficient]

private lemma sizeConditionedPlaneTreeLaw_finite (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (n : ℕ) : IsFiniteMeasure (BGW.LocallyFinite.sizeConditionedPlaneTreeLaw μ n) := by
  by_cases hn : BGW.LocallyFinite.bienaymeLaw μ (BGW.LocallyFinite.sizeEvent n) = 0
  · have hz : BGW.LocallyFinite.sizeConditionedPlaneTreeLaw μ n = 0 := by
      rw [BGW.LocallyFinite.sizeConditionedPlaneTreeLaw_eq_map,
        BGW.LocallyFinite.cond_sizeEvent_eq_zero μ hn, Measure.map_zero]
    rw [hz]
    infer_instance
  · let _ : IsProbabilityMeasure
        ((BGW.LocallyFinite.bienaymeLaw μ)[|BGW.LocallyFinite.sizeEvent n]) :=
      BGW.LocallyFinite.isProbabilityMeasure_cond_sizeEvent μ hn
    rw [BGW.LocallyFinite.sizeConditionedPlaneTreeLaw_eq_map]
    infer_instance

theorem condExpect_eq_integral_of_bounded (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (n : ℕ) (F : PlaneTree → ℝ) (hF : ∃ C, ∀ t, ‖F t‖ ≤ C) :
    condExpect μ n F = ∫ t, F t ∂BGW.LocallyFinite.sizeConditionedPlaneTreeLaw μ n := by
  let _ : IsFiniteMeasure (BGW.LocallyFinite.sizeConditionedPlaneTreeLaw μ n) :=
    sizeConditionedPlaneTreeLaw_finite μ n
  obtain ⟨C, hC⟩ := hF
  have hint : Integrable F (BGW.LocallyFinite.sizeConditionedPlaneTreeLaw μ n) :=
    Integrable.of_bound (measurable_of_countable F).aestronglyMeasurable C (ae_of_all _ hC)
  rw [BGW.LocallyFinite.sizeConditionedPlaneTreeLaw, integral_sum_measure hint]
  unfold condExpect
  apply tsum_congr
  intro t
  rw [integral_smul_measure, integral_dirac]
  change gwWeight μ t / sizeProb μ n * F t =
    (((BGW.LocallyFinite.bienaymeLaw μ)[|BGW.LocallyFinite.sizeEvent n]).real
      {t.1.toLocallyFinite}) * F t
  rw [condAtom_real]
  simp only [t.2, ↓reduceIte]

theorem uStar_length_eq (t : PlaneTree) : (uStar t).length = t.maxDegreeDepth := by
  rw [uStar_eq]
  rfl

private lemma subtreeAt_eq_of_fringe {t s : PlaneTree} {u : List ℕ}
    (h : t.fringe? u = some s) : subtreeAt t u = s := by
  induction u generalizing t with
  | nil => simpa [subtreeAt] using Option.some.inj h
  | cons i u ih =>
    rw [PlaneTree.fringe?_cons] at h
    cases hi : t.children[i]? with
    | none => simp [hi] at h
    | some r =>
      simp only [hi, Option.bind_some] at h
      simp only [subtreeAt, hi]
      exact ih h

theorem childSubtreeSize_eq (t : PlaneTree) {j : ℕ} (hj : j < maxDegree t) :
    childSubtreeSize t (j + 1) = BGW.LocallyFinite.attachedSize t j := by
  have hne : t.attachedChild (j + 1) ≠ none := by
    rw [ne_eq, PlaneTree.attachedChild_eq_none_iff t (by omega), ← maxDegree_eq]
    omega
  obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.1 hne
  have hf : t.fringe? (uStar t ++ [(j + 1) - 1]) = some s := by
    rw [uStar_eq, PlaneTree.fringe_maxDegreeVertex_child, hs]
  rw [childSubtreeSize, subtreeAt_eq_of_fringe hf]
  change s.size = (((t.attachedForest)[j]?).map PlaneTree.size).getD 0
  have ha : t.attachedForest[j]? = some s := by
    simpa only [PlaneTree.attachedChild, Nat.add_sub_cancel] using hs
  rw [ha]
  rfl

private lemma foldr_max_eq_Icc_sup_getD (xs : List ℕ) :
    xs.foldr max 0 = (Finset.Icc 1 xs.length).sup (fun j => (xs[j - 1]?).getD 0) := by
  rw [foldr_max_eq_listMaxDegree, BGW.Probability.WordStatistics.listMaxDegree]
  apply le_antisymm
  · apply Finset.sup_le
    intro x hx
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp (List.mem_toFinset.mp hx)
    have hiLen : i < xs.length := (List.getElem?_eq_some_iff.mp hi).1
    have hget : xs[(i + 1) - 1]? = some x := by simpa using hi
    calc
      x = (xs[(i + 1) - 1]?).getD 0 := by rw [hget]; rfl
      _ ≤ _ := Finset.le_sup (f := fun j => (xs[j - 1]?).getD 0) (by simp; omega)
  · apply Finset.sup_le
    intro j hj
    simp only [Finset.mem_Icc] at hj
    have hlen : j - 1 < xs.length := by omega
    rw [List.getElem?_eq_getElem hlen]
    simp only [Option.getD_some]
    simpa only [id_eq] using
      (Finset.le_sup (f := id) (List.mem_toFinset.mpr (List.getElem_mem hlen)))

theorem maxChildSubtreeSize_eq (t : PlaneTree) :
    maxChildSubtreeSize t = BGW.LocallyFinite.attachedSizeMax t := by
  let xs := t.attachedForest.map PlaneTree.size
  have hxlen : xs.length = maxDegree t := by
    dsimp [xs]
    rw [List.length_map, t.length_attachedForest, maxDegree_eq]
  change (Finset.Icc 1 (maxDegree t)).sup (childSubtreeSize t) =
    (t.maxDegreeFringe.children.map PlaneTree.size).foldr max 0
  change (Finset.Icc 1 (maxDegree t)).sup (childSubtreeSize t) = xs.foldr max 0
  rw [← hxlen]
  calc
    (Finset.Icc 1 xs.length).sup (childSubtreeSize t) =
        (Finset.Icc 1 xs.length).sup (fun j => (xs[j - 1]?).getD 0) := by
      apply Finset.sup_congr rfl
      intro j hj
      simp only [Finset.mem_Icc] at hj
      obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      rw [childSubtreeSize_eq t (by omega)]
      simp [xs, BGW.LocallyFinite.attachedSize]
    _ = xs.foldr max 0 := (foldr_max_eq_Icc_sup_getD xs).symm

private lemma sum_Icc_one_eq_sum_range_succ (f : ℕ → ℕ) (j : ℕ) :
    ∑ i ∈ Finset.Icc 1 j, f i = ∑ i ∈ Finset.range j, f (i + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

private lemma attachedSizeSum_eq_sum_range (t : PlaneTree) (j : ℕ) :
    BGW.LocallyFinite.attachedSizeSum t j =
      ∑ i ∈ Finset.range j, BGW.LocallyFinite.attachedSize t i := by
  symm
  simp only [BGW.LocallyFinite.attachedSize, BGW.LocallyFinite.attachedSizeSum]
  generalize t.attachedForest = ts
  induction j generalizing ts with
  | zero => simp [PlaneForest.size]
  | succ j ih =>
    cases ts with
    | nil => simp [PlaneForest.size]
    | cons r ts =>
      rw [Finset.sum_range_succ']
      simp only [List.getElem?_cons_zero, Option.map_some, Option.getD_some,
        List.take_succ_cons, PlaneForest.size, List.map_cons, List.sum_cons]
      simpa only [List.getElem?_cons_succ, PlaneForest.size] using
        (congrArg (fun x : ℕ => x + r.size) (ih (ts := ts))).trans (add_comm _ _)

theorem childSubtreeSum_eq (t : PlaneTree) {j : ℕ} (hj : j ≤ maxDegree t) :
    childSubtreeSum t j = BGW.LocallyFinite.attachedSizeSum t j := by
  rw [childSubtreeSum, sum_Icc_one_eq_sum_range_succ, attachedSizeSum_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Finset.mem_range] at hi
  rw [childSubtreeSize_eq t (by omega)]

theorem attachedPathFun_eq (γ b : ℝ) (t : PlaneTree) (s : Set.Icc (0 : ℝ) 1) :
    attachedPathFun γ b t s = BGW.LocallyFinite.attachedSizeProcess γ b t s := by
  have hs0 : (0 : ℝ) ≤ s := s.2.1
  have hs1 : (s : ℝ) ≤ 1 := s.2.2
  have hprod : (maxDegree t : ℝ) * (s : ℝ) ≤ maxDegree t := by
    nlinarith [show (0 : ℝ) ≤ maxDegree t from Nat.cast_nonneg _]
  have hfloor : ⌊(maxDegree t : ℝ) * (s : ℝ)⌋₊ ≤ maxDegree t := by
    calc
      _ ≤ ⌊(maxDegree t : ℝ)⌋₊ := Nat.floor_le_floor hprod
      _ = maxDegree t := Nat.floor_natCast _
  rw [BGW.LocallyFinite.attachedSizeProcess_apply]
  unfold attachedPathFun
  rw [childSubtreeSum_eq t hfloor, maxDegree_eq]

private lemma pi_incrementLaw (μ : Measure ℕ) [IsProbabilityMeasure μ] (n : ℕ) :
    (Measure.pi fun _ : Fin n => BGW.Probability.WordStatistics.incrementLaw μ) =
      (Measure.pi fun _ : Fin n => μ).map (fun k i => (k i : ℤ) - 1) := by
  let _ : IsProbabilityMeasure (BGW.Probability.WordStatistics.incrementLaw μ) := by
    unfold BGW.Probability.WordStatistics.incrementLaw
    infer_instance
  exact (Measure.pi_map_pi (μ := fun _ : Fin n => μ)
    (fun _ => (measurable_of_countable (fun k : ℕ => (k : ℤ) - 1)).aemeasurable)).symm

private lemma intWalk_incrementLaw_eq_map (μ : Measure ℕ) [IsProbabilityMeasure μ] (n : ℕ) :
    BGW.Probability.RandomWalk.intWalk (BGW.Probability.WordStatistics.incrementLaw μ) n =
      (Measure.pi fun _ : Fin n => μ).map (fun k => ∑ i, ((k i : ℤ) - 1)) := by
  let _ : IsProbabilityMeasure (BGW.Probability.WordStatistics.incrementLaw μ) := by
    unfold BGW.Probability.WordStatistics.incrementLaw
    infer_instance
  rw [← BGW.Probability.RandomWalk.map_sum_pi_eq_intWalk, pi_incrementLaw,
    Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  rfl

private lemma intWalk_incrementLaw_normalized_eq_map (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (n : ℕ) (B : ℕ → ℝ) :
    (BGW.Probability.RandomWalk.intWalk (BGW.Probability.WordStatistics.incrementLaw μ) n).map
        (fun z : ℤ => ((z : ℝ) - n * (-(1 - offspringMean μ))) / B n) =
      (Measure.pi fun _ : Fin n => μ).map
        (fun k => (((∑ i, (k i : ℝ)) - n * offspringMean μ) / B n)) := by
  rw [intWalk_incrementLaw_eq_map,
    Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  congr 1
  funext k
  simp only [Function.comp_apply, Int.cast_sum, Int.cast_sub, Int.cast_natCast, Int.cast_mul, Int.cast_one,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private lemma integral_intWalk_incrementLaw_normalized (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (n : ℕ) (B : ℕ → ℝ) (f : ℝ →ᵇ ℝ) :
    (∫ x, f x ∂((BGW.Probability.RandomWalk.intWalk
        (BGW.Probability.WordStatistics.incrementLaw μ) n).map
      (fun z : ℤ => ((z : ℝ) - n * (-(1 - offspringMean μ))) / B n))) =
      ∫ k, f (((∑ i, (k i : ℝ)) - n * offspringMean μ) / B n)
        ∂(Measure.pi fun _ : Fin n => μ) := by
  rw [intWalk_incrementLaw_normalized_eq_map]
  exact integral_map (measurable_of_countable _).aemeasurable
    f.continuous.measurable.aestronglyMeasurable

theorem isNorming_iff_isStableAttracted (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {θ : ℝ} (h : HTheta μ θ) (B : ℕ → ℝ) :
    IsNorming μ θ B ↔ BGW.StableTrees.Attraction.IsStableAttracted
      (BGW.Probability.WordStatistics.incrementLaw μ) (min θ 2)
        (-(1 - offspringMean μ)) B := by
  constructor
  · rintro ⟨hpos, X, hX, hLap, hconv⟩
    refine ⟨⟨lt_min h.one_lt (by norm_num), min_le_right _ _⟩,
      eventually_atTop.1 hpos, X, hX, hLap, fun f => ?_⟩
    simpa only [integral_intWalk_incrementLaw_normalized] using hconv f
  · rintro ⟨hα, hpos, X, hX, hLap, hconv⟩
    refine ⟨eventually_atTop.2 hpos, X, hX, hLap, fun f => ?_⟩
    simpa only [integral_intWalk_incrementLaw_normalized] using hconv f

/-- The frozen Skorokhod path is the library's attached-size process. -/
theorem attachedPath_eq (γ b : ℝ) (t : PlaneTree) :
    attachedPath γ b t = BGW.LocallyFinite.attachedSizeProcess γ b t := by
  apply DFunLike.ext
  intro s
  exact attachedPathFun_eq γ b t s

end NongenericBGWTrees.Bridge
