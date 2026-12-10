/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import NongenericBGWTrees.SectionDefs
public import NongenericBGWTrees.Bridge
public import BGW.LocallyFinite.NongenericInvariance
public import BGW.ContinuumTrees.BridgeConvergence.TriangularFCLTAux

/-! Helper lemmas for the proof of Proposition 2.2. -/

@[expose] public section

open MeasureTheory Filter Topology BGW ProbabilityTheory
open scoped BoundedContinuousFunction
open NongenericBGWTrees

namespace NongenericBGWTrees.Proofs.Proposition2_2

open BGW.Probability.OneLargeJump (finStepPath finStepPath_apply measurable_finStepPath
  oneJumpBridgeLaw oneJumpBridgeLaw_toMeasure measurable_oneJumpPath)
open BGW.Probability.BridgeConvergence (driftPath measurable_driftPath driftPath_apply)

noncomputable section

private def firstCoordinates (n : ℕ) (k : ℕ → ℕ) : Fin n → ℕ := fun i => k i

private theorem measurable_firstCoordinates (n : ℕ) : Measurable (firstCoordinates n) := by
  exact Measurable.of_eval fun i => measurable_pi_apply (i : ℕ)

private theorem map_firstCoordinates (μ : Measure ℕ) [IsProbabilityMeasure μ] (n : ℕ) :
    (offspringSeqLaw μ).map (firstCoordinates n) = Measure.pi (fun _ : Fin n => μ) := by
  change (Measure.infinitePi (fun _ : ℕ => μ)).map
    (fun (k : ℕ → ℕ) (i : Fin n) => k (i : ℕ)) = _
  rw [Measure.map_infinitePi_infinitePi_of_inj (f := fun i : Fin n => (i : ℕ))
    Fin.val_injective, Measure.infinitePi_eq_pi]

private theorem map_cond_preimage {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) (g : Ω → Ω') {s : Set Ω'} (hg : Measurable g) (hs : MeasurableSet s) :
    (μ[|g ⁻¹' s]).map g = (μ.map g)[|s] := by
  ext A hA
  rw [Measure.map_apply hg hA, cond_apply (hg hs), cond_apply hs,
    Measure.map_apply hg hs, Measure.map_apply hg (hs.inter hA)]
  simp only [Set.preimage_inter]

private theorem firstCoordinates_event (n : ℕ) :
    firstCoordinates n ⁻¹' countBridges n = {k | walk k n = -1} := by
  ext k
  change ((∑ i : Fin n, k i) + 1 = n) ↔ walk k n = -1
  rw [Fin.sum_univ_eq_sum_range (fun i => k i) n]
  have hcast : (∑ i ∈ Finset.range n, k i) + 1 = n ↔
      (∑ i ∈ Finset.range n, (k i : ℤ)) + 1 = (n : ℤ) := by
    norm_cast
  rw [hcast, walk, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  constructor <;> intro h <;> linarith

private theorem cond_map_firstCoordinates (μ : Measure ℕ) [IsProbabilityMeasure μ] (n : ℕ) :
    ((offspringSeqLaw μ)[|{k | walk k n = -1}]).map (firstCoordinates n) =
      LocallyFinite.bridgeCountsLaw μ n := by
  unfold LocallyFinite.bridgeCountsLaw
  rw [← firstCoordinates_event n,
    map_cond_preimage _ _ (measurable_firstCoordinates n) (Set.to_countable _).measurableSet,
    map_firstCoordinates]

private theorem stepPath_eq_finStepPath (n : ℕ) (k : ℕ → ℕ) :
    stepPath n (fun i => (walk k i : ℝ) / n) =
      finStepPath n n (fun i => (firstCoordinates n k i : ℝ) - 1) := by
  apply Skorokhod.ext
  intro t
  rw [finStepPath_apply]
  let m := ⌊(n : ℝ) * (t : ℝ)⌋₊
  change (walk k m : ℝ) / (n : ℝ) = _
  have hmR : (m : ℝ) ≤ n := by
    calc
      (m : ℝ) ≤ (n : ℝ) * (t : ℝ) :=
        Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) t.2.1)
      _ ≤ (n : ℝ) * 1 := mul_le_mul_of_nonneg_left t.2.2 (by positivity)
      _ = n := mul_one _
  have hm : m ≤ n := by exact_mod_cast hmR
  apply congrArg (fun x : ℝ => x / (n : ℝ))
  simp only [walk, Int.cast_sum, Int.cast_sub, Int.cast_natCast, Int.cast_one, firstCoordinates]
  rw [Finset.sum_filter,
    Fin.sum_univ_eq_sum_range (fun i : ℕ => if i < m then (k i : ℝ) - 1 else 0) n]
  calc
    (∑ i ∈ Finset.range m, ((k i : ℝ) - 1)) =
        ∑ i ∈ Finset.range m, if i < m then (k i : ℝ) - 1 else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [Finset.mem_range.mp hi]
    _ = _ := by
      apply Finset.sum_subset (Finset.range_mono hm)
      intro i hi hni
      simp only [Finset.mem_range, not_lt] at hni
      simp [hni]

private theorem cond_map_firstCoordinates_integral (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (n : ℕ) (f : Skorokhod.D 1 ℝ →ᵇ ℝ) :
    (∫ k, f (stepPath n fun i => (walk k i : ℝ) / n)
        ∂((offspringSeqLaw μ)[|{k | walk k n = -1}])) =
      ∫ ω, f ω ∂((LocallyFinite.bridgeCountsLaw μ n).map
        (fun c => finStepPath n n (fun i => (c i : ℝ) - 1))) := by
  have hpath : Measurable (fun c : Fin n → ℕ =>
      finStepPath n n (fun i => (c i : ℝ) - 1)) :=
    (measurable_finStepPath n n).comp (by fun_prop)
  calc
    _ = ∫ k, f (finStepPath n n (fun i => (firstCoordinates n k i : ℝ) - 1))
        ∂((offspringSeqLaw μ)[|{k | walk k n = -1}]) := by
      apply integral_congr_ae
      filter_upwards with k
      rw [← stepPath_eq_finStepPath]
    _ = ∫ c, f (finStepPath n n (fun i => (c i : ℝ) - 1))
        ∂(((offspringSeqLaw μ)[|{k | walk k n = -1}]).map (firstCoordinates n)) := by
      symm
      exact integral_map (measurable_firstCoordinates n).aemeasurable
        (f.continuous.measurable.comp hpath).aestronglyMeasurable
    _ = ∫ c, f (finStepPath n n (fun i => (c i : ℝ) - 1))
        ∂(LocallyFinite.bridgeCountsLaw μ n) := by rw [cond_map_firstCoordinates]
    _ = _ := by
      exact (integral_map hpath.aemeasurable f.continuous.aestronglyMeasurable).symm

private theorem driftPath_oneJumpPath (γ r : ℝ) :
    driftPath γ (BGW.Probability.OneLargeJump.oneJumpPath γ r) = oneJumpPath γ r := by
  apply Skorokhod.ext
  intro t
  rw [driftPath_apply, BGW.Probability.OneLargeJump.oneJumpPath_apply]
  change (if r ≤ (t : ℝ) then γ else 0) - γ * (t : ℝ) =
    -γ * (t : ℝ) + if r ≤ (t : ℝ) then γ else 0
  ring

private theorem oneJumpBridge_integral (γ : ℝ) (f : Skorokhod.D 1 ℝ →ᵇ ℝ) :
    (∫ ω, f ω ∂((oneJumpBridgeLaw γ : Measure (Skorokhod.D 1 ℝ)).map (driftPath γ))) =
      ∫ r in (0 : ℝ)..1, f (oneJumpPath γ r) := by
  have hj : Measurable (fun r : unitInterval =>
      BGW.Probability.OneLargeJump.oneJumpPath γ (r : ℝ)) :=
    (measurable_oneJumpPath γ).comp measurable_subtype_coe
  rw [oneJumpBridgeLaw_toMeasure, Measure.map_map (measurable_driftPath γ) hj,
    integral_map ((measurable_driftPath γ).comp hj).aemeasurable
      f.continuous.aestronglyMeasurable]
  simp only [Function.comp_apply, driftPath_oneJumpPath]
  let g : ℝ → ℝ := fun r => f (oneJumpPath γ r)
  change (∫ r : unitInterval, g (r : ℝ)) = ∫ r in (0 : ℝ)..1, g r
  calc
    (∫ r : unitInterval, g (r : ℝ)) = ∫ r in Set.Icc (0 : ℝ) 1, g r :=
      unitInterval.measurePreserving_coe.integral_comp unitInterval.measurableEmbedding_coe g
    _ = ∫ r in Set.Ioc (0 : ℝ) 1, g r := integral_Icc_eq_integral_Ioc
    _ = ∫ r in (0 : ℝ)..1, g r := (intervalIntegral.integral_of_le zero_le_one).symm

theorem main {μ : Measure ℕ} [IsProbabilityMeasure μ] {θ : ℝ} (hμ : HTheta μ θ)
    (f : Skorokhod.D 1 ℝ →ᵇ ℝ) :
    Tendsto (fun n : ℕ => ∫ k, f (stepPath n fun i => (walk k i : ℝ) / n)
        ∂((offspringSeqLaw μ)[|{k | walk k n = -1}])) atTop
      (𝓝 (∫ r in (0 : ℝ)..1, f (oneJumpPath (1 - offspringMean μ) r))) := by
  obtain ⟨L, hL⟩ := Bridge.exists_isNongenericLaw hμ
  let γ := 1 - offspringMean μ
  have hγ : ∫ k, (k : ℝ) ∂μ = 1 - γ := by
    simp [γ, offspringMean]
  simpa only [cond_map_firstCoordinates_integral, oneJumpBridge_integral, γ] using
    hL.tendsto_bridgePath hγ f

end
end NongenericBGWTrees.Proofs.Proposition2_2
