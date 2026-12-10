/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import NongenericBGWTrees.Defs
public import NongenericBGWTrees.Bridge
public import BGW.LocallyFinite.NongenericAttachedForest

/-! Helper lemmas for the proof of Theorem 3. -/

@[expose] public section

open MeasureTheory Filter Topology BGW
open scoped BoundedContinuousFunction

namespace NongenericBGWTrees.Proofs.Theorem3

local instance : MeasurableSpace PlaneTree := ⊤
local instance : MeasurableSingletonClass PlaneTree := ⟨fun _ => trivial⟩

variable {μ : Measure ℕ} [IsProbabilityMeasure μ] {θ : ℝ}

private theorem condExpect_attachedPath (γ : ℝ) (B : ℕ → ℝ) (n : ℕ)
    (f : Skorokhod.D 1 ℝ →ᵇ ℝ) :
    condExpect μ n (fun t => f (attachedPath γ (B n) t)) =
      ∫ x, f x ∂BGW.LocallyFinite.attachedSizeProcessLaw μ γ B n := by
  have hmap : (BGW.LocallyFinite.sizeConditionedPlaneTreeLaw μ n).map
      (fun t => BGW.LocallyFinite.attachedSizeProcess γ (B n) t) =
        BGW.LocallyFinite.attachedSizeProcessLaw μ γ B n := by
    rw [BGW.LocallyFinite.sizeConditionedPlaneTreeLaw,
      BGW.LocallyFinite.attachedSizeProcessLaw,
      Measure.map_sum (measurable_of_countable _).aemeasurable]
    congr 1
    funext t
    rw [Measure.map_smul _ (measurable_of_countable _).aemeasurable,
      Measure.map_dirac' (measurable_of_countable _)]
  rw [Bridge.condExpect_eq_integral_of_bounded]
  · rw [← hmap, integral_map (measurable_of_countable _).aemeasurable
      f.continuous.aestronglyMeasurable]
    simp only [Bridge.attachedPath_eq]
  · exact ⟨‖f‖, fun _ => f.norm_coe_le_norm _⟩

private theorem isStableProcessLaw_stableProcessLaw (hθ : 1 < θ) :
    IsStableProcessLaw (min θ 2)
      (BGW.StableTrees.stableProcessLaw (min θ 2) 1 : Measure (Skorokhod.D 1 ℝ)) := by
  have hα : 1 < min θ 2 ∧ min θ 2 ≤ 2 := by
    constructor
    · exact lt_min hθ (by norm_num)
    · exact min_le_right _ _
  have hP := BGW.StableTrees.isStableLevyLaw_stableProcessLaw hα zero_lt_one
  refine ⟨inferInstance, hP.start zero_le_one, fun k s hs hs0 => ?_⟩
  refine ⟨fun i => (BGW.StableTrees.stableLawAt (min θ 2)
    ((s i.succ : ℝ) - s i.castSucc) : Measure ℝ), fun i => inferInstance, ?_, ?_⟩
  · intro i lam hlam
    exact BGW.StableTrees.integral_exp_neg_mul_stableLawAt hα
      (sub_pos.mpr (hs Fin.castSucc_lt_succ)) hlam.le
  · exact hP.increments k s hs hs0

/-- **Theorem 3**, via the attached-size process limit in `random-trees-lean`. -/
theorem main (hμ : HTheta μ θ) {B : ℕ → ℝ} (hB : IsNorming μ θ B) :
    ∃ P : Measure (Skorokhod.D 1 ℝ), IsStableProcessLaw (min θ 2) P ∧
      ∀ f : Skorokhod.D 1 ℝ →ᵇ ℝ, Tendsto
        (fun n => condExpect μ n fun t => f (attachedPath (1 - offspringMean μ) (B n) t)) atTop
        (𝓝 (∫ y, f (Skorokhod.D.postcomp
          ⟨fun x => x / (1 - offspringMean μ), by fun_prop⟩ y) ∂P)) := by
  obtain ⟨L, hL⟩ := Bridge.exists_isNongenericLaw hμ
  have hmean : ∫ k, (k : ℝ) ∂μ = 1 - (1 - offspringMean μ) := by
    rw [sub_sub_cancel]
    rfl
  have hB' := (Bridge.isNorming_iff_isStableAttracted μ hμ B).mp hB
  refine ⟨(BGW.StableTrees.stableProcessLaw (min θ 2) 1 : Measure (Skorokhod.D 1 ℝ)),
    isStableProcessLaw_stableProcessLaw hμ.one_lt, fun f => ?_⟩
  have hlim := BGW.LocallyFinite.nongeneric_attachedSizeProcess_tendsto hL hmean hB' f
  rw [BGW.LocallyFinite.attachedSizeLimitLaw,
    integral_map (BGW.Skorokhod.D.measurable_postcomp _).aemeasurable
      f.continuous.aestronglyMeasurable] at hlim
  apply hlim.congr'
  filter_upwards [] with n
  exact (condExpect_attachedPath (1 - offspringMean μ) B n f).symm

end NongenericBGWTrees.Proofs.Theorem3
