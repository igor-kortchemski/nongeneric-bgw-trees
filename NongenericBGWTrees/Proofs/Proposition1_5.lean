/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import NongenericBGWTrees.SectionDefs
public import NongenericBGWTrees.Bridge
public import BGW.Probability.RandomWalk.WienerHopf
public import BGW.LocallyFinite.NongenericHeightAuxFDDEntry
public import BGW.LocallyFinite.NongenericAttachedForestAuxProgeny

/-! Helper lemmas for the proof of Proposition 1.5. -/

@[expose] public section

open MeasureTheory Filter Topology BGW ProbabilityTheory
open scoped BoundedContinuousFunction

namespace NongenericBGWTrees.Proofs.Proposition1_5

open BGW.Probability.RandomWalk
open BGW.Probability.WordStatistics

private noncomputable def coordinateIncrements (k : ℕ → ℕ) (i : ℕ) : ℤ := (k i : ℤ) - 1

private def negativeEvent (n : ℕ) : Set (ℕ → ℕ) :=
  {k | ∀ j < n, walk k (j + 1) ≤ -1}

private def nonnegativeEvent (n : ℕ) : Set (ℕ → ℕ) :=
  {k | ∀ m < n, 0 ≤ walk k m}

private lemma measurable_coordinateIncrements : Measurable coordinateIncrements := by
  unfold coordinateIncrements
  fun_prop

private lemma map_offspringSeqLaw (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    (offspringSeqLaw μ).map coordinateIncrements =
      Measure.infinitePi fun _ : ℕ => incrementLaw μ := by
  change Measure.map (fun (k : ℕ → ℕ) (i : ℕ) => (k i : ℤ) - 1)
      (Measure.infinitePi fun _ : ℕ => μ) =
    Measure.infinitePi fun _ : ℕ => μ.map (fun k : ℕ => (k : ℤ) - 1)
  exact Measure.infinitePi_map_pi (fun _ : ℕ => μ)
    (fun _ : ℕ => (measurable_of_countable (fun k : ℕ => (k : ℤ) - 1)))

private lemma walk_eq_walkPath (k : ℕ → ℕ) (n : ℕ) :
    walk k n = walkPath (coordinateIncrements k) n := rfl

private lemma measurable_walk (n : ℕ) : Measurable (fun k : ℕ → ℕ => walk k n) := by
  unfold walk
  fun_prop

private lemma measurableSet_negativeEvent (n : ℕ) : MeasurableSet (negativeEvent n) := by
  rw [show negativeEvent n = ⋂ j ∈ Finset.range n, {k | walk k (j + 1) ≤ -1} by
    ext k
    simp [negativeEvent]]
  exact (Finset.range n).measurableSet_biInter fun j _ =>
    measurableSet_le (measurable_walk (j + 1)) measurable_const

private lemma negativeEvent_real (μ : Measure ℕ) [IsProbabilityMeasure μ] (n : ℕ) :
    (offspringSeqLaw μ).real (negativeEvent n) = weakLadderTail (incrementLaw μ) n := by
  let _ : IsProbabilityMeasure (incrementLaw μ) := by
    unfold incrementLaw
    infer_instance
  rw [weakLadderTail, ← map_offspringSeqLaw μ,
    map_measureReal_apply measurable_coordinateIncrements (measurableSet_weakLadderTail n)]
  congr 1
  ext k
  change (∀ j < n, walk k (j + 1) ≤ -1) ↔
    ∀ j < n, walkPath (coordinateIncrements k) (j + 1) < 0
  simp only [← walk_eq_walkPath]
  apply forall_congr'
  intro j
  apply imp_congr_right
  intro _
  omega

private lemma nonnegativeEvent_real (μ : Measure ℕ) [IsProbabilityMeasure μ] (n : ℕ) :
    (offspringSeqLaw μ).real (nonnegativeEvent n) = survivalTail (incrementLaw μ) n := by
  let _ : IsProbabilityMeasure (incrementLaw μ) := by
    unfold incrementLaw
    infer_instance
  rw [survivalTail, ← map_offspringSeqLaw μ,
    map_measureReal_apply measurable_coordinateIncrements (measurableSet_survivalTail n)]
  congr 1

private lemma iInter_negativeEvent :
    (⋂ n, negativeEvent n) = {k | ∀ i, 1 ≤ i → walk k i ≤ -1} := by
  ext k
  simp only [Set.mem_iInter, negativeEvent, Set.mem_ofPred_eq]
  constructor
  · intro h i hi
    have h' := h i (i - 1) (by omega)
    simpa only [Nat.sub_add_cancel hi] using h'
  · intro h n j hj
    exact h (j + 1) (Nat.succ_le_succ (Nat.zero_le j))

private lemma negative_event_probability {μ : Measure ℕ} [IsProbabilityMeasure μ]
    {θ : ℝ} (hμ : HTheta μ θ) :
    (offspringSeqLaw μ).real {k | ∀ i, 1 ≤ i → walk k i ≤ -1} =
      1 - offspringMean μ := by
  let _ : IsProbabilityMeasure (offspringSeqLaw μ) := by
    unfold offspringSeqLaw
    infer_instance
  obtain ⟨L, hL⟩ := Bridge.exists_isNongenericLaw hμ
  have hmean : ∫ k, (k : ℝ) ∂μ = 1 - (1 - offspringMean μ) := by
    unfold offspringMean
    ring
  have hlib := BGW.LocallyFinite.NongenericHeight.weakLadderTail_atTop hL hmean
  have hcont := tendsto_measure_iInter_atTop (μ := offspringSeqLaw μ) (s := negativeEvent)
    (fun n => (measurableSet_negativeEvent n).nullMeasurableSet)
    (fun _ _ hmn _ h j hj => h j (hj.trans_le hmn)) ⟨0, measure_ne_top _ _⟩
  have hreal : Tendsto (fun n => (offspringSeqLaw μ).real (negativeEvent n)) atTop
      (𝓝 ((offspringSeqLaw μ).real (⋂ n, negativeEvent n))) := by
    simpa only [Measure.real, Function.comp_def] using
      (ENNReal.tendsto_toReal (measure_ne_top (offspringSeqLaw μ) (⋂ n, negativeEvent n))).comp hcont
  have hreal' : Tendsto (fun n => (offspringSeqLaw μ).real (negativeEvent n)) atTop
      (𝓝 (1 - offspringMean μ)) := by
    simpa only [negativeEvent_real] using hlib
  rw [← iInter_negativeEvent]
  exact tendsto_nhds_unique hreal hreal'

private lemma nonnegative_event_probability {μ : Measure ℕ} [IsProbabilityMeasure μ]
    {θ : ℝ} (hμ : HTheta μ θ) (i : ℕ) :
    (offspringSeqLaw μ).real {k | ∀ m ≤ i, 0 ≤ walk k m} = sizeGeProb μ (i + 1) := by
  calc
    (offspringSeqLaw μ).real {k | ∀ m ≤ i, 0 ≤ walk k m} =
        (offspringSeqLaw μ).real (nonnegativeEvent (i + 1)) := by
      congr 1
      ext k
      simp [nonnegativeEvent]
    _ = survivalTail (incrementLaw μ) (i + 1) := nonnegativeEvent_real μ (i + 1)
    _ = (BGW.LocallyFinite.bienaymeLaw μ).real
        (BGW.StableTrees.Attraction.sizeGeEvent (i + 1)) :=
      BGW.LocallyFinite.NongenericAttachedForest.survivalTail_eq_sizeGe i
    _ = sizeGeProb μ (i + 1) := (Bridge.sizeGeProb_eq μ hμ (i + 1)).symm

theorem main {μ : Measure ℕ} [IsProbabilityMeasure μ] {θ : ℝ} (hμ : HTheta μ θ) :
    (offspringSeqLaw μ).real {k | ∀ i, 1 ≤ i → walk k i ≤ -1} = 1 - offspringMean μ ∧
    ∀ i : ℕ, (offspringSeqLaw μ).real {k | ∀ m ≤ i, 0 ≤ walk k m} = sizeGeProb μ (i + 1) := by
  exact ⟨negative_event_probability hμ, nonnegative_event_probability hμ⟩

end NongenericBGWTrees.Proofs.Proposition1_5
