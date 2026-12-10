/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import NongenericBGWTrees.Bridge
public import BGW.Spine.CondensationDepth

/-! Helper lemmas for the proof of Theorem 2. -/

@[expose] public section

open MeasureTheory Filter Topology BGW
open scoped BoundedContinuousFunction

namespace NongenericBGWTrees.Proofs.Theorem2

variable {μ : Measure ℕ} [IsProbabilityMeasure μ] {θ : ℝ}

/-- **Theorem 2.** (i) For `i ≥ 0`, `P(U(τ_n) = i) → γ · P_μ(ζ(τ) ≥ i + 1)`.
(ii) `|u⋆(τ_n)|` converges in distribution to a geometric variable of parameter `1 − 𝔪`:
`P(|u⋆(τ_n)| = i) → (1 − 𝔪) 𝔪^i` for `i ≥ 0`. -/
theorem main (hμ : HTheta μ θ) :
    (∀ i : ℕ, Tendsto (fun n => condProb μ n fun t => firstMaxIndex t = i) atTop
      (𝓝 ((1 - offspringMean μ) * sizeGeProb μ (i + 1)))) ∧
    ∀ i : ℕ, Tendsto (fun n => condProb μ n fun t => (uStar t).length = i) atTop
      (𝓝 ((1 - offspringMean μ) * offspringMean μ ^ i)) := by
  obtain ⟨L, hL⟩ := Bridge.exists_isNongenericLaw hμ
  have hm : ∫ k, (k : ℝ) ∂μ = 1 - (1 - offspringMean μ) := by
    rw [offspringMean]
    ring
  constructor
  · intro i
    simpa only [Bridge.condProb_eq, Bridge.firstMaxIndex_eq,
      Bridge.sizeGeProb_eq μ hμ] using
      BGW.LocallyFinite.nongeneric_firstMaxIndex_limit hL hm i
  · intro i
    simpa only [Bridge.condProb_eq, Bridge.uStar_length_eq,
      Bridge.offspringMean_toReal hμ] using
      BGW.Spine.nongeneric_maxDegreeDepth_limit μ hL i

end NongenericBGWTrees.Proofs.Theorem2
