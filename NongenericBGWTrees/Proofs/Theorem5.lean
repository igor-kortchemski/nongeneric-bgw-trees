/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import NongenericBGWTrees.Defs
public import NongenericBGWTrees.Bridge

/-! Helper lemmas for the proof of Theorem 5. -/

@[expose] public section

open MeasureTheory Filter Topology BGW
open scoped BoundedContinuousFunction

namespace NongenericBGWTrees.Proofs.Theorem5

open NongenericBGWTrees

variable {μ : Measure ℕ} [IsProbabilityMeasure μ] {θ : ℝ}

theorem main (hμ : HTheta μ θ) :
    letI := ghMeasurableSpace
    ¬ IsTightMeasureSet (Set.range fun n => condLaw μ n (scaledTreeGH (logScale n))) := by
  let _ := ghMeasurableSpace
  obtain ⟨L, hL⟩ := Bridge.exists_isNongenericLaw hμ
  let p : unitInterval := ⟨1 - offspringMean μ, by
    constructor <;> linarith [hμ.mean_pos, hμ.mean_lt_one]⟩
  have hp : ∫ k, (k : ℝ) ∂μ = 1 - (p : ℝ) := by
    simp [p, offspringMean]
  have hnot := BGW.LocallyFinite.nongeneric_logScaled_gh_notTight
    (μ := μ) (θ := θ) (L := L) p hL hp
  simp only [BGW.LocallyFinite.nongenericLogScaledGHLaw,
    ← Bridge.condLaw_eq μ, BGW.LocallyFinite.nongenericLogScaledGH] at hnot
  change ¬ IsTightMeasureSet (Set.range fun n : ℕ =>
    condLaw μ n (scaledTreeGH (logScale n))) at hnot
  exact hnot

end NongenericBGWTrees.Proofs.Theorem5
