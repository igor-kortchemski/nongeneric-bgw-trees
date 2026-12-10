/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import NongenericBGWTrees.Defs
public import NongenericBGWTrees.Proofs.Theorem1
public import NongenericBGWTrees.Proofs.Theorem2
public import NongenericBGWTrees.Proofs.Theorem3
public import NongenericBGWTrees.Proofs.Corollary1
public import NongenericBGWTrees.Proofs.Theorem4
public import NongenericBGWTrees.Proofs.Theorem5
public import NongenericBGWTrees.Proofs.Theorem6
public import NongenericBGWTrees.Proofs.Proposition2_11

/-!
# The main results

Theorems 1–6 and Corollary 1 of *Limit theorems for conditioned non-generic Galton–Watson trees*
(arXiv:1205.3145v4), and Proposition 2.11. Throughout, `μ` satisfies `(H_θ)`, `𝔪` is its mean and
`γ = 1 − 𝔪`; `τ_n` is a `GW_μ` tree conditioned on having `n` vertices.
-/

@[expose] public section

open MeasureTheory Filter Topology BGW
open scoped BoundedContinuousFunction

namespace NongenericBGWTrees

variable {μ : Measure ℕ} [IsProbabilityMeasure μ] {θ : ℝ}

/-- **Theorem 1.** There is a slowly varying `L` such that, with `B_n = L(n) n^{1/(2∧θ)}`
(a norming sequence in the sense of `IsNorming`):
(i) `Δ(τ_n) / (γ n) → 1` in probability;
(ii) if `θ ≥ 2`, `D_n / B_n → 0` in probability, where `D_n` is the maximal out-degree of the
vertices of `τ_n` other than `u⋆(τ_n)`; if `θ ∈ (1,2)`,
`P(D_n / B_n ≤ u) → exp(u^{−θ} / Γ(1−θ))` for `u > 0`, and `P(D_n / B_n ≤ 0) → 0` (the paper's case
`u = 0`, read as `exp(−∞) = 0`);
(iii) `(Δ(τ_n) − γ n) / B_n → −Y_1` in distribution, where `E[exp(−λ Y_1)] = exp(λ^{2∧θ})`. -/
theorem theorem1 (hμ : HTheta μ θ) :
    ∃ L : ℝ → ℝ, IsSlowlyVarying L ∧
      IsNorming μ θ (fun n => L n * (n : ℝ) ^ (1 / min θ 2)) ∧
      -- (i)
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n => condProb μ n fun t =>
          ε < |(maxDegree t : ℝ) / ((1 - offspringMean μ) * n) - 1|) atTop (𝓝 0)) ∧
      -- (ii), θ ≥ 2
      (2 ≤ θ → ∀ ε : ℝ, 0 < ε → Tendsto (fun n => condProb μ n fun t =>
          ε < (secondMaxDegree t : ℝ) / (L n * (n : ℝ) ^ (1 / min θ 2))) atTop (𝓝 0)) ∧
      -- (ii), θ < 2
      (θ < 2 → (∀ u : ℝ, 0 < u → Tendsto (fun n => condProb μ n fun t =>
          (secondMaxDegree t : ℝ) / (L n * (n : ℝ) ^ (1 / min θ 2)) ≤ u) atTop
          (𝓝 (Real.exp (u ^ (-θ) / Real.Gamma (1 - θ))))) ∧
        Tendsto (fun n => condProb μ n fun t =>
          (secondMaxDegree t : ℝ) / (L n * (n : ℝ) ^ (1 / min θ 2)) ≤ 0) atTop (𝓝 0)) ∧
      -- (iii)
      ∃ X : Measure ℝ, IsProbabilityMeasure X ∧
        (∀ lam : ℝ, 0 < lam → ∫ y, Real.exp (-lam * y) ∂X = Real.exp (lam ^ min θ 2)) ∧
        ∀ f : ℝ →ᵇ ℝ, Tendsto (fun n => condExpect μ n fun t =>
          f (((maxDegree t : ℝ) - (1 - offspringMean μ) * n) / (L n * (n : ℝ) ^ (1 / min θ 2))))
          atTop (𝓝 (∫ y, f (-y) ∂X)) := by
  exact Proofs.Theorem1.main hμ

/-- **Theorem 2.** (i) For `i ≥ 0`, `P(U(τ_n) = i) → γ · P_μ(ζ(τ) ≥ i + 1)`.
(ii) `|u⋆(τ_n)|` converges in distribution to a geometric variable of parameter `1 − 𝔪`:
`P(|u⋆(τ_n)| = i) → (1 − 𝔪) 𝔪^i` for `i ≥ 0`. -/
theorem theorem2 (hμ : HTheta μ θ) :
    (∀ i : ℕ, Tendsto (fun n => condProb μ n fun t => firstMaxIndex t = i) atTop
      (𝓝 ((1 - offspringMean μ) * sizeGeProb μ (i + 1)))) ∧
    ∀ i : ℕ, Tendsto (fun n => condProb μ n fun t => (uStar t).length = i) atTop
      (𝓝 ((1 - offspringMean μ) * offspringMean μ ^ i)) := by
  exact Proofs.Theorem2.main hμ

/-- **Theorem 3.** For every norming sequence `B` (in particular that of Theorem 1),
`((Z_{⌊Δ(τ_n) t⌋}(τ_n) − Δ(τ_n) t / γ) / B_n)_{0 ≤ t ≤ 1}` converges in distribution in
`D([0,1], ℝ)` to `(Y_t / γ)_{0 ≤ t ≤ 1}`, where `Y` is the spectrally positive Lévy process with
`E[exp(−λ Y_t)] = exp(t λ^{2∧θ})`. Stated for every norming sequence; this includes the paper's
`B_n`. -/
theorem theorem3 (hμ : HTheta μ θ) {B : ℕ → ℝ} (hB : IsNorming μ θ B) :
    ∃ P : Measure (Skorokhod.D 1 ℝ), IsStableProcessLaw (min θ 2) P ∧
      ∀ f : Skorokhod.D 1 ℝ →ᵇ ℝ, Tendsto
        (fun n => condExpect μ n fun t => f (attachedPath (1 - offspringMean μ) (B n) t)) atTop
        (𝓝 (∫ y, f (Skorokhod.D.postcomp
          ⟨fun x => x / (1 - offspringMean μ), by fun_prop⟩ y) ∂P)) := by
  exact Proofs.Theorem3.main hμ hB

/-- **Corollary 1.** For every norming sequence `B`: if `θ ≥ 2`,
`max_{1 ≤ i ≤ Δ(τ_n)} ξ_i(τ_n) / B_n → 0` in probability; if `θ < 2`, for every `u > 0`,
`P(max_i ξ_i(τ_n) / B_n ≤ u) → exp(u^{−θ} / (γ^θ Γ(1−θ)))`. Stated for every norming sequence; this
includes the paper's `B_n`. -/
theorem corollary1 (hμ : HTheta μ θ) {B : ℕ → ℝ} (hB : IsNorming μ θ B) :
    (2 ≤ θ → ∀ ε : ℝ, 0 < ε → Tendsto (fun n => condProb μ n fun t =>
        ε < (maxChildSubtreeSize t : ℝ) / B n) atTop (𝓝 0)) ∧
    (θ < 2 → ∀ u : ℝ, 0 < u → Tendsto (fun n => condProb μ n fun t =>
        (maxChildSubtreeSize t : ℝ) / B n ≤ u) atTop
        (𝓝 (Real.exp (u ^ (-θ) / ((1 - offspringMean μ) ^ θ * Real.Gamma (1 - θ)))))) := by
  exact Proofs.Corollary1.main hμ hB

/-- **Theorem 4.** For every sequence `(λ_n)` of positive reals tending to infinity,
`P(|H(τ_n) − ln(n) / ln(1/𝔪)| ≤ λ_n) → 1`. -/
theorem theorem4 (hμ : HTheta μ θ) {lam : ℕ → ℝ} (hlam : Tendsto lam atTop atTop) :
    Tendsto (fun n => condProb μ n fun t =>
      |(height t : ℝ) - Real.log n / Real.log (1 / offspringMean μ)| ≤ lam n) atTop (𝓝 1) := by
  exact Proofs.Theorem4.main hμ hlam

/-- **Theorem 5.** The sequence `(ln(n)^{-1} · τ_n)_{n ≥ 1}` is not tight for the
Gromov–Hausdorff topology (the scale `ln(n)^{-1}` is replaced by `1` for `n ≤ 1`; tightness is for
the Borel σ-algebra of the Gromov–Hausdorff topology; the family is indexed by all `n`, and the zero
laws at sizes with `P_μ(ζ = n) = 0` do not affect non-tightness). -/
theorem theorem5 (hμ : HTheta μ θ) :
    letI := ghMeasurableSpace
    ¬ IsTightMeasureSet (Set.range fun n => condLaw μ n (scaledTreeGH (logScale n))) := by
  exact Proofs.Theorem5.main hμ

/-- **Theorem 6.** For `k ≥ 1` and `0 < t_1 < ⋯ < t_k < 1`,
`(H_{⌊n t_1⌋}(τ_n), …, H_{⌊n t_k⌋}(τ_n))` converges in distribution to
`(1 + e_0 + e_1, …, 1 + e_0 + e_k)`, where `e_0, e_1, …` are i.i.d. geometric with
`P(e_0 = i) = (1 − 𝔪) 𝔪^i`. -/
theorem theorem6 (hμ : HTheta μ θ) {k : ℕ} (hk : 1 ≤ k) {s : Fin k → ℝ}
    (hs0 : ∀ j, 0 < s j) (hs1 : ∀ j, s j < 1) (hs : StrictMono s)
    (f : (Fin k → ℕ) →ᵇ ℝ) :
    Tendsto (fun n => condExpect μ n fun t => f fun j => heightAt t ⌊(n : ℝ) * s j⌋₊) atTop
      (𝓝 (∑' e : Fin (k + 1) → ℕ,
        (∏ i, (1 - offspringMean μ) * offspringMean μ ^ e i) *
          f fun j => 1 + e 0 + e j.succ)) := by
  exact Proofs.Theorem6.main hμ hk hs0 hs1 hs f

/-- **Proposition 2.11.** For every `p ≥ 1`, `E[H(τ_n)^p] ∼ ln(n)^p / ln(1/𝔪)^p`. -/
theorem proposition2_11 (hμ : HTheta μ θ) {p : ℝ} (hp : 1 ≤ p) :
    Tendsto (fun n => condExpect μ n (fun t => (height t : ℝ) ^ p) /
      (Real.log n ^ p / Real.log (1 / offspringMean μ) ^ p)) atTop (𝓝 1) := by
  exact Proofs.Proposition2_11.main hμ hp

end NongenericBGWTrees
