/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import NongenericBGWTrees.Bridge
public import BGW.LocallyFinite.NongenericAttachedForest

/-! Helper lemmas for the proof of Corollary 1. -/

@[expose] public section

open MeasureTheory Filter Topology BGW
open scoped BoundedContinuousFunction

namespace NongenericBGWTrees.Proofs.Corollary1

variable {μ : Measure ℕ} [IsProbabilityMeasure μ] {θ : ℝ}

/-- **Corollary 1**, via the attached-forest limit theorems in `random-trees-lean`. -/
theorem main (hμ : HTheta μ θ) {B : ℕ → ℝ} (hB : IsNorming μ θ B) :
    (2 ≤ θ → ∀ ε : ℝ, 0 < ε → Tendsto (fun n => condProb μ n fun t =>
        ε < (maxChildSubtreeSize t : ℝ) / B n) atTop (𝓝 0)) ∧
    (θ < 2 → ∀ u : ℝ, 0 < u → Tendsto (fun n => condProb μ n fun t =>
        (maxChildSubtreeSize t : ℝ) / B n ≤ u) atTop
        (𝓝 (Real.exp (u ^ (-θ) / ((1 - offspringMean μ) ^ θ * Real.Gamma (1 - θ)))))) := by
  obtain ⟨L, hL⟩ := Bridge.exists_isNongenericLaw hμ
  have hmean : ∫ k, (k : ℝ) ∂μ = 1 - (1 - offspringMean μ) := by
    rw [sub_sub_cancel]
    rfl
  have hB' := (Bridge.isNorming_iff_isStableAttracted μ hμ B).mp hB
  constructor
  · intro hθ ε hε
    simpa only [Bridge.condProb_eq, Bridge.maxChildSubtreeSize_eq] using
      BGW.LocallyFinite.nongeneric_attachedSizeMax_tendsto_zero hL hmean hθ hB' hε
  · intro hθ u hu
    have halg :
        (1 / ((1 - offspringMean μ) ^ θ * Real.Gamma (1 - θ))) * u ^ (-θ) =
          u ^ (-θ) / ((1 - offspringMean μ) ^ θ * Real.Gamma (1 - θ)) := by
      ring
    rw [← halg]
    simpa only [Bridge.condProb_eq, Bridge.maxChildSubtreeSize_eq] using
      BGW.LocallyFinite.nongeneric_attachedSizeMax_frechet hL hmean hθ hB' hu

end NongenericBGWTrees.Proofs.Corollary1
