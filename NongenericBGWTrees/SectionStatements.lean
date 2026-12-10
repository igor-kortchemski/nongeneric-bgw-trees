/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import NongenericBGWTrees.SectionDefs
public import NongenericBGWTrees.Proofs.Proposition1_4
public import NongenericBGWTrees.Proofs.Proposition1_5
public import NongenericBGWTrees.Proofs.Proposition1_7
public import NongenericBGWTrees.Proofs.Theorem2_1
public import NongenericBGWTrees.Proofs.Proposition2_2
public import NongenericBGWTrees.Proofs.Proposition2_4
public import NongenericBGWTrees.Proofs.Proposition2_5
public import NongenericBGWTrees.Proofs.Proposition2_6
public import NongenericBGWTrees.Proofs.Corollary2_7
public import NongenericBGWTrees.Proofs.Theorem2_9
public import NongenericBGWTrees.Proofs.Lemma2_10
public import NongenericBGWTrees.Proofs.Lemma2_12

/-!
# The section results

Propositions 1.4, 1.5, 1.7, Theorem 2.1 (corrected), Propositions 2.2, 2.4, 2.5, 2.6,
Corollary 2.7 (with an explicit convention), Theorem 2.9, Lemmas 2.10 and 2.12. The remarks are
not formalized. Theorem 2.1 and Corollary 2.7 differ from the printed text as explained in their
docstrings.
-/

@[expose] public section

open MeasureTheory Filter Topology BGW ProbabilityTheory
open scoped BoundedContinuousFunction

namespace NongenericBGWTrees

/-- **Proposition 1.4.** Let `ρ` be a critical or subcritical probability distribution on `ℤ₊`
with `ρ(1) < 1`, and `W` the random walk with jumps `k_i − 1`, `k_i` i.i.d. with law `ρ`. Then
`ζ = inf {n ≥ 0 : W_n = −1}` is almost surely finite, and `(W_0, …, W_ζ)` has the law of the
Łukasiewicz path of a `GW_ρ` tree: for every finite tree `t`, the probability that `ζ = |t|` and
`W_i = W_i(t)` for `0 ≤ i ≤ |t|` is `P_ρ(τ = t)`. In particular `P(ζ = n) = P_ρ(|τ| = n)`. -/
theorem proposition1_4 (ρ : Measure ℕ) [IsProbabilityMeasure ρ]
    (hint : Integrable (fun k : ℕ => (k : ℝ)) ρ) (hmean : offspringMean ρ ≤ 1)
    (hρ1 : ρ.real {1} < 1) :
    offspringSeqLaw ρ {k | ∃ n, IsFirstHit k n} = 1 ∧
    (∀ t : PlaneTree, (offspringSeqLaw ρ).real
        {k | IsFirstHit k t.size ∧ ∀ i ≤ t.size, walk k i = lukasiewicz t i} = gwWeight ρ t) ∧
    ∀ n : ℕ, (offspringSeqLaw ρ).real {k | IsFirstHit k n} = sizeProb ρ n := by
  exact Proofs.Proposition1_4.main ρ hint hmean hρ1

/-- **Proposition 1.5.** Under `(H_θ)`, for the walk of Proposition 1.4 with `ρ = μ`:
(i) `P(∀ i ≥ 1, W_i ≤ −1) = γ`; (ii) for every `i ≥ 0`, `P(∀ m ≤ i, W_m ≥ 0) = P_μ(ζ(τ) ≥ i + 1)`. -/
theorem proposition1_5 {μ : Measure ℕ} [IsProbabilityMeasure μ] {θ : ℝ} (hμ : HTheta μ θ) :
    (offspringSeqLaw μ).real {k | ∀ i, 1 ≤ i → walk k i ≤ -1} = 1 - offspringMean μ ∧
    ∀ i : ℕ, (offspringSeqLaw μ).real {k | ∀ m ≤ i, 0 ≤ walk k m} = sizeGeProb μ (i + 1) := by
  exact Proofs.Proposition1_5.main hμ

/-- **Proposition 1.7.** For the walk of Proposition 1.4 and `n ≥ 1` with `P(W_n = −1) > 0`, the
law of the Vervaat transform `V(X_1, …, X_n)` under `P(· | W_n = −1)` is the law of
`(X_1, …, X_n)` under `P(· | ζ = n)`. -/
theorem proposition1_7 (ρ : Measure ℕ) [IsProbabilityMeasure ρ] {n : ℕ} (hn : 1 ≤ n)
    (hpos : 0 < offspringSeqLaw ρ {k | walk k n = -1}) :
    ((offspringSeqLaw ρ)[|{k | walk k n = -1}]).map (fun k => vervaat (jumps n k)) =
      ((offspringSeqLaw ρ)[|{k | IsFirstHit k n}]).map (jumps n) := by
  exact Proofs.Proposition1_7.main ρ hn hpos

/-- The operator `T` of Section 2.1, followed by forgetting the last coordinate: the first
maximal component of `(x_1, …, x_n)` is exchanged with the last one, which is then dropped.
The result is indexed from `0`. -/
noncomputable def swapFirstMaxDrop (n : ℕ) (x : Fin n → ℝ) : Fin (n - 1) → ℝ :=
  let j : Option (Fin n) := (List.finRange n).find? fun i => decide (∀ l, x l ≤ x i)
  fun i => if (j.map (·.val)) = some i.val then x ⟨n - 1, by have := i.isLt; omega⟩
    else x ⟨i, by have := i.isLt; omega⟩

/-- **Theorem 2.1 (Armendáriz–Loulakis), corrected.** Let `X̄_i = k_i − 𝔪` (the centred jumps)
and `μ_{n,x}` the law of `(X̄_1, …, X̄_n)` under `P(· | W̄_n ∈ (x, x+1])`. For every `ε > 0`,
`sup_{x ≥ ε n} sup_A |μ_{n,x} ∘ T^{-1}[A × ℝ] − ν̄^{⊗(n−1)}[A]| → 0`, where `ν̄` is the law of
`X̄_1`. The printed statement has `μ^{⊗(n−1)}` in place of `ν̄^{⊗(n−1)}`, which makes the
supremum equal to `1` (the two laws live on disjoint lattices since `0 < 𝔪 < 1`). -/
theorem theorem2_1 {μ : Measure ℕ} [IsProbabilityMeasure μ] {θ : ℝ} (hμ : HTheta μ θ)
    {ε : ℝ} (hε : 0 < ε) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, ε * n ≤ x → ∀ A : Set (Fin (n - 1) → ℝ), MeasurableSet A →
      |(((Measure.pi fun _ : Fin n => μ.map fun k : ℕ => (k : ℝ) - offspringMean μ)[|
            {y : Fin n → ℝ | ∑ i, y i ∈ Set.Ioc x (x + 1)}]).map (swapFirstMaxDrop n)).real A -
        (Measure.pi fun _ : Fin (n - 1) => μ.map fun k : ℕ => (k : ℝ) - offspringMean μ).real A|
        ≤ δ := by
  exact Proofs.Theorem2_1.main hμ hε hδ

/-- **Proposition 2.2.** Under `(H_θ)`, conditionally on `W_n = −1`,
`(W_{⌊nt⌋}/n)_{0 ≤ t ≤ 1}` converges in distribution in `D([0,1], ℝ)` to
`(−γ t + γ 1_{R ≤ t})_{0 ≤ t ≤ 1}`, with `R` uniform on `[0,1]`. -/
theorem proposition2_2 {μ : Measure ℕ} [IsProbabilityMeasure μ] {θ : ℝ} (hμ : HTheta μ θ)
    (f : Skorokhod.D 1 ℝ →ᵇ ℝ) :
    Tendsto (fun n : ℕ => ∫ k, f (stepPath n fun i => (walk k i : ℝ) / n)
        ∂((offspringSeqLaw μ)[|{k | walk k n = -1}])) atTop
      (𝓝 (∫ r in (0 : ℝ)..1, f (oneJumpPath (1 - offspringMean μ) r))) := by
  exact Proofs.Proposition2_2.main hμ f

/-- **Proposition 2.4.** Under `(H_θ)`: (i) `sup_{0 ≤ i ≤ U(τ_n)} W_i(τ_n)/n → 0` in
probability; (ii) `(W_{⌊nt⌋ ∨ (U(τ_n)+1)}(τ_n)/n)_{0 ≤ t ≤ 1}` converges in distribution in
`D([0,1], ℝ)` to `(γ (1 − t))_{0 ≤ t ≤ 1}`. -/
theorem proposition2_4 {μ : Measure ℕ} [IsProbabilityMeasure μ] {θ : ℝ} (hμ : HTheta μ θ) :
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => condProb μ n fun t =>
        ε < |(((List.range (firstMaxIndex t + 1)).map (lukasiewicz t)).foldr max 0 : ℝ) / n|)
        atTop (𝓝 0)) ∧
    ∀ f : Skorokhod.D 1 ℝ →ᵇ ℝ, Tendsto (fun n : ℕ => condExpect μ n fun t =>
        f (stepPath n fun i => (lukasiewicz t (max i (firstMaxIndex t + 1)) : ℝ) / n)) atTop
      (𝓝 (f (linearPath (1 - offspringMean μ)))) := by
  exact Proofs.Proposition2_4.main hμ

/-- **Proposition 2.5.** For every finite tree `τ` with `n` vertices:
(i) `U(τ) = n − 1 − I(τ)`;
(ii) for `1 ≤ k ≤ Δ(τ)`, `(W̃_0, …, W̃_{ζ̃_k(τ)})` is the Łukasiewicz path of the forest
`𝓕_{1,k}(τ)` (same length, same values);
(iii) `(W_0(τ), …, W_{U(τ)}(τ)) = (W̃_{I(τ)+j}(τ) − W̃_{I(τ)}(τ))_{0 ≤ j ≤ n − 1 − I(τ)}`. -/
theorem proposition2_5 (t : PlaneTree) :
    firstMaxIndex t = t.size - 1 - tildeI t ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ maxDegree t →
      tildeZeta t k = forestSize (attachedForest t 1 k) ∧
      ∀ i ≤ tildeZeta t k, tildeW t i = forestLukasiewicz (attachedForest t 1 k) i) ∧
    ∀ j ≤ firstMaxIndex t, lukasiewicz t j = tildeW t (tildeI t + j) - tildeW t (tildeI t) := by
  exact Proofs.Proposition2_5.main t

/-- **Proposition 2.6.** Under `(H_θ)`,
`sup_A |P((X̃_1(τ_n), …, X̃_{n−1}(τ_n)) ∈ A) − P((X_1, …, X_{n−1}) ∈ A)| → 0`, where the `X_i`
are i.i.d. with the law of `k − 1`, `k ∼ μ`. -/
theorem proposition2_6 {μ : Measure ℕ} [IsProbabilityMeasure μ] {θ : ℝ} (hμ : HTheta μ θ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ A : Set (Fin (n - 1) → ℤ),
      |condProb μ n (fun t => tildeXVec n t ∈ A) -
        (Measure.pi fun _ : Fin (n - 1) => jumpLaw μ).real A| ≤ δ := by
  exact Proofs.Proposition2_6.main hμ hδ

/-- **Corollary 2.7.** Under `(H_θ)`, for `η ∈ (0,1)`,
`sup_A |P((𝒯_1(τ_n), …, 𝒯_{⌊γηn⌋}(τ_n)) ∈ A) − P_μ^{⊗⌊γηn⌋}(A)| → 0`. The vector is defined on
every tree by setting `𝒯_i(τ)` to the one-vertex tree for `i > Δ(τ)` (the printed statement leaves
it undefined there; by Theorem 1 (i) this event has vanishing probability). -/
theorem corollary2_7 {μ : Measure ℕ} [IsProbabilityMeasure μ] {θ : ℝ} (hμ : HTheta μ θ)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
      ∀ A : Set (Fin ⌊(1 - offspringMean μ) * η * n⌋₊ → PlaneTree),
        |condProb μ n (fun t => attachedTreeVec _ t ∈ A) -
          ∑' s : A, ∏ i, gwWeight μ (s.1 i)| ≤ δ := by
  exact Proofs.Corollary2_7.main hμ hη0 hη1 hδ

/-- **Theorem 2.9 (Jonsson–Stefánsson, Janson).** Under `(H_θ)`, `τ_n` converges locally in
distribution to `T̂`: in the space of plane trees with degrees in `ℕ ∪ {∞}`, with the topology of
coordinatewise convergence of the degrees `k_u` (in the one-point compactification of `ℕ`), the
law of `τ_n` converges weakly to the law of `T̂` (`BGW.Spine.condensationLawOfMean`: a spine of
`S` vertices, `P(S = i) = (1 − 𝔪) 𝔪^{i−1}`, infinitely many `GW_μ` branches at its top, and at the
other spine vertices `ζ* − 1` `GW_μ` branches, `ζ*` size-biased, split left/right uniformly). -/
theorem theorem2_9 {μ : Measure ℕ} [IsProbabilityMeasure μ] {θ : ℝ} (hμ : HTheta μ θ)
    (hm0 : LocallyFinite.offspringMean μ ≠ 0) (hmfin : LocallyFinite.offspringMean μ ≠ ⊤)
    (hm1 : (LocallyFinite.offspringMean μ).toReal < 1)
    (f : LocallyFinite.Extended.Tree →ᵇ ℝ) :
    Tendsto (fun n : ℕ => condExpect μ n fun t =>
        f (LocallyFinite.Extended.ofTree t.toLocallyFinite)) atTop
      (𝓝 (∫ T, f T ∂Spine.condensationLawOfMean μ hm0 hmfin hm1)) := by
  exact Proofs.Theorem2_9.main hμ hm0 hmfin hm1 f

/-- **Lemma 2.10.** Under `(H_θ)`, if `B` is a norming sequence (Theorem 1) and `B'` a norming
sequence for the total progeny, then `B'_n / B_n → 1/γ^{1 + 1/(2∧θ)}`. -/
theorem lemma2_10 {μ : Measure ℕ} [IsProbabilityMeasure μ] {θ : ℝ} (hμ : HTheta μ θ)
    {B B' : ℕ → ℝ} (hB : IsNorming μ θ B) (hB' : IsProgenyNorming μ θ B') :
    Tendsto (fun n => B' n / B n) atTop
      (𝓝 (1 / (1 - offspringMean μ) ^ (1 + 1 / min θ 2))) := by
  exact Proofs.Lemma2_10.main hμ hB hB'

/-- **Lemma 2.12.** Under `(H_θ)`, for every `0 < s < 1`, `(H_{⌊ns⌋}, H_n, J_n)` converges in
distribution to `(e_1, M_T, T)`, where `e_1` is geometric with `P(e_1 = i) = γ 𝔪^i`, independent
of the walk. -/
theorem lemma2_12 {μ : Measure ℕ} [IsProbabilityMeasure μ] {θ : ℝ} (hμ : HTheta μ θ)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (f : (ℕ × ℕ × ℕ) →ᵇ ℝ) :
    Tendsto (fun n : ℕ => ∫ k, f (walkH k ⌊n * s⌋₊, walkH k n, walkJ k n) ∂offspringSeqLaw μ)
      atTop (𝓝 (∫ k, ∑' e : ℕ, (1 - offspringMean μ) * offspringMean μ ^ e *
          f (e, walkM k (walkT k), walkT k) ∂offspringSeqLaw μ)) := by
  exact Proofs.Lemma2_12.main hμ hs0 hs1 f

end NongenericBGWTrees
