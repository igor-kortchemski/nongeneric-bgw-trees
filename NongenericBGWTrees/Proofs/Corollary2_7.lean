/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import NongenericBGWTrees.SectionDefs
public import NongenericBGWTrees.Bridge
public import BGW.LocallyFinite.NongenericHeightAuxTall

/-! Helper lemmas for the proof of Corollary 2.7. -/

@[expose] public section

open MeasureTheory Filter Topology BGW ProbabilityTheory
open scoped BoundedContinuousFunction ENNReal BigOperators symmDiff Classical

namespace NongenericBGWTrees.Proofs.Corollary2_7

open BGW.LocallyFinite

local instance : MeasurableSpace PlaneTree := ⊤
local instance : MeasurableSingletonClass PlaneTree := ⟨fun _ => trivial⟩
local instance : MeasurableSpace (Option PlaneTree) := ⊤
local instance : MeasurableSingletonClass (Option PlaneTree) := ⟨fun _ => trivial⟩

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

private lemma presentPrefix_injective {k : ℕ} :
    Function.Injective (@presentAttachedTreePrefix k) := by
  intro x y h
  funext j
  exact Option.some.inj (congrFun h j)

private lemma present_prefix_of_le (t : PlaneTree) (k : ℕ) (hk : k ≤ maxDegree t) :
    presentAttachedTreePrefix (attachedTreeVec k t) = attachedTreePrefix t k := by
  funext j
  have hj : 1 ≤ j.val + 1 := by omega
  have hjk0 : j.val + 1 ≤ maxDegree t := by omega
  have hjk : j.val + 1 ≤ t.maxDegree := by rwa [← Bridge.maxDegree_eq]
  rw [presentAttachedTreePrefix, attachedTreePrefix]
  unfold attachedTreeVec attachedTree
  simp only [hj, hjk0, and_self, ↓reduceIte]
  rw [Bridge.uStar_eq]
  cases h : t.attachedChild (j.val + 1) with
  | none =>
    exfalso
    have hn := (PlaneTree.attachedChild_eq_none_iff t hj).mp h
    omega
  | some r =>
    congr 1
    apply subtreeAt_eq_of_fringe
    rw [PlaneTree.fringe_maxDegreeVertex_child, h]

private lemma condProb_attachedTreePrefix (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (n k : ℕ) (A : Set (Fin k → Option PlaneTree)) :
    condProb μ n (fun t => attachedTreePrefix t k ∈ A) =
      (attachedTreePrefixLaw μ n k).real A := by
  rw [Bridge.condProb_eq]
  change (((bienaymeLaw μ)[|sizeEvent n])
    (BGW.StableTrees.LeafConditioning.finiteTreeEvent
      (fun t => attachedTreePrefix t k ∈ A))).toReal =
    ((attachedTreePrefixLaw μ n k) A).toReal
  rw [attachedTreePrefixLaw_apply]
  have hset : BGW.StableTrees.LeafConditioning.finiteTreeEvent
      (fun t => attachedTreePrefix t k ∈ A) =
      PlaneTree.toLocallyFinite '' {t | attachedTreePrefix t k ∈ A} := by
    ext T
    simp only [BGW.StableTrees.LeafConditioning.finiteTreeEvent, Set.mem_ofPred_eq,
      Set.mem_image]
    constructor <;> rintro ⟨t, h, hA⟩ <;> exact ⟨t, hA, h⟩
  rw [hset]

private lemma iid_real_present_image (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (k : ℕ) (A : Set (Fin k → PlaneTree)) :
    (iidAttachedTreeLaw μ k).real (presentAttachedTreePrefix '' A) =
      ∑' s : A, ∏ i, gwWeight μ (s.1 i) := by
  let B := presentAttachedTreePrefix '' A
  rw [Measure.real, ← Measure.tsum_indicator_apply_singleton
    (iidAttachedTreeLaw μ k) B MeasurableSet.of_discrete,
    ENNReal.tsum_toReal_eq
      (f := B.indicator (fun z => iidAttachedTreeLaw μ k {z})) (fun y => by
        by_cases hy : y ∈ B <;> simp [Set.indicator, hy])]
  have hind : (fun y => (B.indicator (fun z => iidAttachedTreeLaw μ k {z}) y).toReal) =
      B.indicator (fun z => (iidAttachedTreeLaw μ k {z}).toReal) := by
    funext y
    by_cases hy : y ∈ B <;> simp [Set.indicator, hy]
  rw [hind, ← tsum_subtype B (fun z => (iidAttachedTreeLaw μ k {z}).toReal),
    tsum_image (fun z => (iidAttachedTreeLaw μ k {z}).toReal)
      presentPrefix_injective.injOn]
  apply tsum_congr
  intro s
  rw [iidAttachedTreeLaw_present_singleton, ENNReal.toReal_prod]
  apply Finset.prod_congr rfl
  intro i _
  exact (Bridge.gwWeight_eq_toReal_weight μ (s.1 i)).symm

private lemma abs_measureReal_sub_le_tvDist {E : Type*} [MeasurableSpace E]
    (P Q : Measure E) [IsFiniteMeasure P] [IsFiniteMeasure Q] (A : Set E)
    (hA : MeasurableSet A) : |P.real A - Q.real A| ≤ tvDist P Q := by
  have h₁ := NongenericHeight.measureReal_le_add_tv P Q A hA
  have h₂ := NongenericHeight.measureReal_le_add_tv Q P A hA
  rw [tvDist_comm] at h₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma abs_condProb_leaf_sub_prefix (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (n k : ℕ) (A : Set (Fin k → PlaneTree)) :
    |condProb μ n (fun t => attachedTreeVec k t ∈ A) -
      condProb μ n (fun t => attachedTreePrefix t k ∈ presentAttachedTreePrefix '' A)| ≤
    condProb μ n (fun t => maxDegree t < k) := by
  let P := (bienaymeLaw μ)[|sizeEvent n]
  let E := BGW.StableTrees.LeafConditioning.finiteTreeEvent
    (fun t => attachedTreeVec k t ∈ A)
  let F := BGW.StableTrees.LeafConditioning.finiteTreeEvent
    (fun t => attachedTreePrefix t k ∈ presentAttachedTreePrefix '' A)
  let G := BGW.StableTrees.LeafConditioning.finiteTreeEvent (fun t => maxDegree t < k)
  let _ : IsFiniteMeasure P := by
    dsimp [P]
    infer_instance
  rw [Bridge.condProb_eq, Bridge.condProb_eq, Bridge.condProb_eq]
  change |P.real E - P.real F| ≤ P.real G
  calc
    _ ≤ P.real (E ∆ F) := abs_measureReal_sub_le_measureReal_symmDiff
      (BGW.StableTrees.LeafConditioning.measurableSet_finiteTreeEvent _).nullMeasurableSet
      (BGW.StableTrees.LeafConditioning.measurableSet_finiteTreeEvent _).nullMeasurableSet
    _ ≤ P.real G := by
      apply measureReal_mono (h₂ := measure_ne_top P G)
      intro T hT
      have hrange : T ∈ Set.range PlaneTree.toLocallyFinite := by
        rcases hT with h | h
        · obtain ⟨t, rfl, ht⟩ := h.1
          exact ⟨t, rfl⟩
        · obtain ⟨t, rfl, ht⟩ := h.1
          exact ⟨t, rfl⟩
      obtain ⟨t, rfl⟩ := hrange
      simp only [E, F, Set.mem_symmDiff,
        BGW.StableTrees.LeafConditioning.toLocallyFinite_mem_finiteTreeEvent_iff] at hT
      simp only [G,
        BGW.StableTrees.LeafConditioning.toLocallyFinite_mem_finiteTreeEvent_iff]
      change maxDegree t < k
      by_contra hn
      have hk : k ≤ maxDegree t := by omega
      have heq := present_prefix_of_le t k hk
      have hiff : attachedTreeVec k t ∈ A ↔
          attachedTreePrefix t k ∈ presentAttachedTreePrefix '' A := by
        rw [← heq]
        constructor
        · intro h
          exact ⟨attachedTreeVec k t, h, rfl⟩
        · rintro ⟨s, hs, he⟩
          have hs' : s = attachedTreeVec k t := presentPrefix_injective he
          simpa only [← hs'] using hs
      rcases hT with h | h
      · exact h.2 (hiff.mp h.1)
      · exact h.2 (hiff.mpr h.1)
    _ = _ := rfl

private lemma bad_attachedPrefix_tendsto {μ : Measure ℕ} [IsProbabilityMeasure μ]
    {θ γ : ℝ} {L : ℝ → ℝ} (h : IsNongenericLaw μ θ L)
    (hγ : ∫ k, (k : ℝ) ∂μ = 1 - γ) {η : ℝ} (hη₀ : 0 < η) (hη₁ : η < 1) :
    Tendsto (fun n : ℕ => condProb μ n
      (fun t => maxDegree t < attachedForestCutoff γ η n)) atTop (𝓝 0) := by
  have hγpos : 0 < γ := by
    have hm := h.mean_lt_one
    rw [hγ] at hm
    linarith
  have hlim := nongeneric_maxDegree_div_tendsto h hγ (show 0 < 1 - η by linarith)
  refine squeeze_zero (f := fun n : ℕ => condProb μ n
    (fun t => maxDegree t < attachedForestCutoff γ η n)) (fun n => ?_) (fun n => ?_) hlim
  · rw [Bridge.condProb_eq]
    exact measureReal_nonneg
  rw [Bridge.condProb_eq]
  let P := (bienaymeLaw μ)[|sizeEvent n]
  let E := BGW.StableTrees.LeafConditioning.finiteTreeEvent
    (fun t => maxDegree t < attachedForestCutoff γ η n)
  let F := BGW.StableTrees.LeafConditioning.finiteTreeEvent (fun t : PlaneTree =>
    1 - η < |(t.maxDegree : ℝ) / (γ * (n : ℝ)) - 1|)
  let _ : IsFiniteMeasure P := by
    dsimp [P]
    infer_instance
  change P.real E ≤ P.real F
  apply measureReal_mono (h₂ := measure_ne_top P F)
  intro T hT
  obtain ⟨t, rfl, ht⟩ := hT
  simp only [F, BGW.StableTrees.LeafConditioning.toLocallyFinite_mem_finiteTreeEvent_iff]
  have ht' : t.maxDegree < attachedForestCutoff γ η n := by
    rwa [← Bridge.maxDegree_eq]
  by_cases hn : n = 0
  · simp [hn, attachedForestCutoff] at ht'
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (Nat.pos_of_ne_zero hn)
  have hk : ((attachedForestCutoff γ η n : ℕ) : ℝ) ≤ γ * η * (n : ℝ) :=
    Nat.floor_le (by positivity)
  have hratio : (t.maxDegree : ℝ) / (γ * (n : ℝ)) < η := by
    apply (div_lt_iff₀ (mul_pos hγpos hnpos)).2
    calc
      (t.maxDegree : ℝ) < (attachedForestCutoff γ η n : ℕ) := by exact_mod_cast ht'
      _ ≤ γ * η * (n : ℝ) := hk
      _ = η * (γ * (n : ℝ)) := by ring
  have hneg : (t.maxDegree : ℝ) / (γ * (n : ℝ)) - 1 < 0 := by linarith
  rw [abs_of_neg hneg]
  linarith

private lemma uniform_event_bound (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (n k : ℕ) (A : Set (Fin k → PlaneTree)) :
    |condProb μ n (fun t => attachedTreeVec k t ∈ A) -
        ∑' s : A, ∏ i, gwWeight μ (s.1 i)| ≤
      tvDist (attachedTreePrefixLaw μ n k) (iidAttachedTreeLaw μ k) +
        condProb μ n (fun t => maxDegree t < k) := by
  rw [← iid_real_present_image]
  have h₁ := abs_condProb_leaf_sub_prefix μ n k A
  have h₂ : |condProb μ n
        (fun t => attachedTreePrefix t k ∈ presentAttachedTreePrefix '' A) -
      (iidAttachedTreeLaw μ k).real (presentAttachedTreePrefix '' A)| ≤
      tvDist (attachedTreePrefixLaw μ n k) (iidAttachedTreeLaw μ k) := by
    rw [condProb_attachedTreePrefix]
    exact abs_measureReal_sub_le_tvDist (attachedTreePrefixLaw μ n k)
      (iidAttachedTreeLaw μ k) (presentAttachedTreePrefix '' A) MeasurableSet.of_discrete
  calc
    _ ≤ |condProb μ n (fun t => attachedTreeVec k t ∈ A) -
          condProb μ n (fun t => attachedTreePrefix t k ∈ presentAttachedTreePrefix '' A)| +
        |condProb μ n (fun t => attachedTreePrefix t k ∈ presentAttachedTreePrefix '' A) -
          (iidAttachedTreeLaw μ k).real (presentAttachedTreePrefix '' A)| := by
      exact abs_sub_le _ _ _
    _ ≤ _ := by simpa only [add_comm] using add_le_add h₁ h₂

theorem main {μ : Measure ℕ} [IsProbabilityMeasure μ] {θ : ℝ} (hμ : HTheta μ θ)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
      ∀ A : Set (Fin ⌊(1 - offspringMean μ) * η * n⌋₊ → PlaneTree),
        |condProb μ n (fun t => attachedTreeVec _ t ∈ A) -
          ∑' s : A, ∏ i, gwWeight μ (s.1 i)| ≤ δ := by
  obtain ⟨L, hL⟩ := Bridge.exists_isNongenericLaw hμ
  let γ := 1 - offspringMean μ
  have hγ : ∫ k, (k : ℝ) ∂μ = 1 - γ := by
    simp only [γ, sub_sub_cancel, offspringMean]
  have htv := nongeneric_attachedTreePrefix_tvDist hL hγ hη0 hη1
  have hbad := bad_attachedPrefix_tendsto hL hγ hη0 hη1
  have hsum : Tendsto (fun n : ℕ =>
      tvDist (attachedTreePrefixLaw μ n (attachedForestCutoff γ η n))
        (iidAttachedTreeLaw μ (attachedForestCutoff γ η n)) +
      condProb μ n (fun t => maxDegree t < attachedForestCutoff γ η n)) atTop (𝓝 0) := by
    simpa only [add_zero] using htv.add hbad
  have hevent : ∀ᶠ n : ℕ in atTop,
      tvDist (attachedTreePrefixLaw μ n (attachedForestCutoff γ η n))
        (iidAttachedTreeLaw μ (attachedForestCutoff γ η n)) +
      condProb μ n (fun t => maxDegree t < attachedForestCutoff γ η n) < δ :=
    (tendsto_order.1 hsum).2 δ hδ
  filter_upwards [hevent] with n hn A
  change |condProb μ n (fun t => attachedTreeVec (attachedForestCutoff γ η n) t ∈ A) -
    ∑' s : A, ∏ i, gwWeight μ (s.1 i)| ≤ δ
  exact (uniform_event_bound μ n (attachedForestCutoff γ η n) A).trans hn.le
end NongenericBGWTrees.Proofs.Corollary2_7
