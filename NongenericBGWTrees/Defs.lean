/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import BGW
public import NongenericBGWTrees.Proofs.AttachedPath

/-!
# Definitions for the main results

Paper-facing definitions for *Limit theorems for conditioned non-generic Galton–Watson trees*
(arXiv:1205.3145v4). Plane trees are random-trees-lean's `BGW.PlaneTree`, with their list of
out-degrees `degrees` and their list of vertices `vertices`, both in lexicographic order
(Definition 1.3). The Galton–Watson law is given by its atoms, `P(τ = t) = ∏_{u ∈ t} μ(k_u(t))`
(Definition 1.2), and the law of `τ_n` (`τ` conditioned on having `n` vertices) by
normalization over the finitely many plane trees with `n` vertices.
-/

@[expose] public section

open MeasureTheory Filter Topology BGW
open scoped BoundedContinuousFunction

namespace NongenericBGWTrees

/-- The mean `𝔪 = ∑ j μ_j` of an offspring distribution on `ℤ₊` (a Bochner integral, `0` if `k` is
not `μ`-integrable; `HTheta` excludes that case by `mean_pos`). -/
noncomputable def offspringMean (μ : Measure ℕ) : ℝ := ∫ k, (k : ℝ) ∂μ

/-- `ℓ` is a slowly varying function in the sense of the paper: a measurable function
`ℝ₊ → ℝ₊` (here `ℝ → ℝ`, nonnegative on `[0, ∞)`) with `ℓ(x) > 0` for `x` large enough and
`ℓ(t x) / ℓ(x) → 1` as `x → ∞`, for every `t > 0`. -/
def IsSlowlyVarying (ℓ : ℝ → ℝ) : Prop :=
  Measurable ℓ ∧ (∀ x, 0 ≤ x → 0 ≤ ℓ x) ∧ (∀ᶠ x in atTop, 0 < ℓ x) ∧
    ∀ t : ℝ, 0 < t → Tendsto (fun x => ℓ (t * x) / ℓ x) atTop (𝓝 1)

/-- Assumption `(H_θ)` on a probability distribution `μ` on `ℤ₊` (the probability assumption is
the separate instance argument of every statement): `θ > 1`, `μ` is subcritical
(`0 < 𝔪 < 1`), and `μ_n = 𝓛(n) / n^{1+θ}` for every `n ≥ 1`, with `𝓛` slowly varying. -/
structure HTheta (μ : Measure ℕ) (θ : ℝ) : Prop where
  one_lt : 1 < θ
  mean_pos : 0 < offspringMean μ
  mean_lt_one : offspringMean μ < 1
  tail : ∃ 𝓛 : ℝ → ℝ, IsSlowlyVarying 𝓛 ∧ ∀ n : ℕ, 1 ≤ n → μ.real {n} = 𝓛 n / (n : ℝ) ^ (1 + θ)

/-- The probability `P_μ(τ = t) = ∏_{u ∈ t} μ(k_u(t))` of a finite plane tree under the
Galton–Watson law with offspring distribution `μ`. -/
noncomputable def gwWeight (μ : Measure ℕ) (t : PlaneTree) : ℝ :=
  (t.degrees.map fun k => μ.real {k}).prod

/-- `P_μ(ζ(τ) = n)`: the probability that a `GW_μ` tree has `n` vertices. -/
noncomputable def sizeProb (μ : Measure ℕ) (n : ℕ) : ℝ :=
  ∑' t : {t : PlaneTree // t.size = n}, gwWeight μ t

/-- `P_μ(ζ(τ) ≥ n)`: the sum of `gwWeight` over the finite plane trees with at least `n` vertices
(a subcritical `GW_μ` tree is almost surely finite). -/
noncomputable def sizeGeProb (μ : Measure ℕ) (n : ℕ) : ℝ :=
  ∑' t : {t : PlaneTree // n ≤ t.size}, gwWeight μ t

/-- `P(Q(τ_n))`, where `τ_n` is a `GW_μ` tree conditioned on having `n` vertices.
Convention: if `P_μ(ζ(τ) = n) = 0` (so `τ_n` is undefined), this is `0` (respectively the zero measure); only large `n` matter in the limit statements. -/
noncomputable def condProb (μ : Measure ℕ) (n : ℕ) (Q : PlaneTree → Prop) : ℝ :=
  ∑' t : {t : PlaneTree // t.size = n ∧ Q t}, gwWeight μ t / sizeProb μ n

/-- `E[F(τ_n)]`, where `τ_n` is a `GW_μ` tree conditioned on having `n` vertices.
Convention: if `P_μ(ζ(τ) = n) = 0` (so `τ_n` is undefined), this is `0` (respectively the zero measure); only large `n` matter in the limit statements. -/
noncomputable def condExpect (μ : Measure ℕ) (n : ℕ) (F : PlaneTree → ℝ) : ℝ :=
  ∑' t : {t : PlaneTree // t.size = n}, gwWeight μ t / sizeProb μ n * F t

/-- The law of `X(τ_n)` for a map `X` from plane trees to a measurable space.
Convention: if `P_μ(ζ(τ) = n) = 0` (so `τ_n` is undefined), this is `0` (respectively the zero measure); only large `n` matter in the limit statements. -/
noncomputable def condLaw {E : Type*} [MeasurableSpace E] (μ : Measure ℕ) (n : ℕ)
    (X : PlaneTree → E) : Measure E :=
  Measure.sum fun t : {t : PlaneTree // t.size = n} =>
    ENNReal.ofReal (gwWeight μ t / sizeProb μ n) • Measure.dirac (X t)

/-- `Δ(τ)`: the maximal out-degree of a vertex of `τ`. -/
def maxDegree (t : PlaneTree) : ℕ := t.degrees.foldr max 0

/-- `U(τ)`: the index, in the lexicographical order starting from `0`, of the first vertex of `τ`
with maximal out-degree. -/
def firstMaxIndex (t : PlaneTree) : ℕ := t.degrees.idxOf (maxDegree t)

/-- `u⋆(τ)`: the smallest vertex of `τ` (lexicographical order) with maximal out-degree, as a
Ulam–Harris label. -/
def uStar (t : PlaneTree) : List ℕ := t.vertices.getD (firstMaxIndex t) []

/-- `D(τ)`: the maximal out-degree of the vertices of `τ` other than `u⋆(τ)`. -/
def secondMaxDegree (t : PlaneTree) : ℕ := (t.degrees.eraseIdx (firstMaxIndex t)).foldr max 0

/-- The fringe subtree of `τ` rooted at the vertex with label `u` (0-based child indices). If `u`
is not a vertex, the subtree at the longest prefix of `u` that is a vertex. -/
def subtreeAt : PlaneTree → List ℕ → PlaneTree
  | t, [] => t
  | t, i :: u => match t.children[i]? with
    | some s => subtreeAt s u
    | none => t

/-- `ξ_j(τ)`: the number of descendants of the `j`-th child of `u⋆(τ)`, for `1 ≤ j ≤ Δ(τ)`
(the child itself included; a junk value outside `1 ≤ j ≤ Δ(τ)`, never used by the statements). -/
def childSubtreeSize (t : PlaneTree) (j : ℕ) : ℕ := (subtreeAt t (uStar t ++ [j - 1])).size

/-- `Z_j(τ) = ξ_1(τ) + ⋯ + ξ_j(τ)`. -/
def childSubtreeSum (t : PlaneTree) (j : ℕ) : ℕ := ∑ i ∈ Finset.Icc 1 j, childSubtreeSize t i

/-- `max_{1 ≤ i ≤ Δ(τ)} ξ_i(τ)`. -/
def maxChildSubtreeSize (t : PlaneTree) : ℕ :=
  (Finset.Icc 1 (maxDegree t)).sup (childSubtreeSize t)

/-- `H_i(τ)`: the generation of the `i`-th vertex of `τ` in the lexicographical order
(starting from `0`); `0` if `i ≥ |τ|`. -/
def heightAt (t : PlaneTree) (i : ℕ) : ℕ := ((t.vertices[i]?).map List.length).getD 0

/-- `H(τ)`: the height of `τ`, its maximal generation. -/
def height (t : PlaneTree) : ℕ := (t.vertices.map List.length).foldr max 0

/-- `B` is a norming sequence for `μ`, i.e. a normalization for which `(W_n + γn)/B_n → Y_1`: the
paper's `B_n = L(n) n^{1/(2∧θ)}` (fixed in the proof of Theorem 1) is one, and any two are
asymptotically equivalent. Precisely, `B_n > 0` for large `n`, and
`(W_n + γ n) / B_n = (k_1 + ⋯ + k_n − 𝔪 n) / B_n` converges in distribution to `Y_1`, where
`k_1, k_2, …` are i.i.d. with law `μ`, `W` is the random walk of Proposition 1.4, and `Y_1` has the
law with `E[exp(−λ Y_1)] = exp(λ^{2∧θ})` for `λ > 0`. -/
def IsNorming (μ : Measure ℕ) (θ : ℝ) (B : ℕ → ℝ) : Prop :=
  (∀ᶠ n in atTop, 0 < B n) ∧
    ∃ X : Measure ℝ, IsProbabilityMeasure X ∧
      (∀ lam : ℝ, 0 < lam → ∫ y, Real.exp (-lam * y) ∂X = Real.exp (lam ^ min θ 2)) ∧
      ∀ f : ℝ →ᵇ ℝ, Tendsto
        (fun n : ℕ => ∫ k, f (((∑ i, (k i : ℝ)) - n * offspringMean μ) / B n)
          ∂(Measure.pi fun _ : Fin n => μ))
        atTop (𝓝 (∫ y, f y ∂X))

/-- The Borel σ-algebra on the Skorokhod space `D([0,1], ℝ)` with the `J_1` topology. -/
noncomputable abbrev skorokhodMeasurableSpace : MeasurableSpace (Skorokhod.D 1 ℝ) :=
  inferInstance

/-- `P` is the law on `D([0,1], ℝ)` of the spectrally positive Lévy process `(Y_t)_{0 ≤ t ≤ 1}`
with `E[exp(−λ Y_t)] = exp(t λ^α)`: `Y_0 = 0` almost surely, and for `0 = t_0 < t_1 < ⋯ < t_k ≤ 1`
the increments `Y_{t_{i+1}} − Y_{t_i}` are independent with these Laplace transforms. -/
def IsStableProcessLaw (α : ℝ) (P : Measure (Skorokhod.D 1 ℝ)) : Prop :=
  IsProbabilityMeasure P ∧ (∀ᵐ f ∂P, f ⟨0, by norm_num⟩ = 0) ∧
    ∀ (k : ℕ) (s : Fin (k + 1) → Set.Icc (0 : ℝ) 1), StrictMono s → (s 0 : ℝ) = 0 →
      ∃ Q : Fin k → Measure ℝ, (∀ i, IsProbabilityMeasure (Q i)) ∧
        (∀ i, ∀ lam : ℝ, 0 < lam → ∫ y, Real.exp (-lam * y) ∂(Q i) =
          Real.exp (((s i.succ : ℝ) - s i.castSucc) * lam ^ α)) ∧
        P.map (fun f i => f (s i.succ) - f (s i.castSucc)) = Measure.pi Q

/-- The path `s ↦ (Z_{⌊Δ(τ) s⌋}(τ) − Δ(τ) s / γ) / b` on `[0,1]`, as a function. -/
noncomputable def attachedPathFun (γ b : ℝ) (t : PlaneTree) (s : Set.Icc (0 : ℝ) 1) : ℝ :=
  ((childSubtreeSum t ⌊(maxDegree t : ℝ) * s⌋₊ : ℝ) - maxDegree t * s / γ) / b

/-- The path of Theorem 3 is càdlàg (it is a step function plus a linear function). -/
theorem isCadlag_attachedPathFun (γ b : ℝ) (t : PlaneTree) :
    IsCadlag (attachedPathFun γ b t) := by
  unfold attachedPathFun
  simpa only [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
    (Proofs.AttachedPath.isCadlag_step_sub_linear (maxDegree t)
      (fun n => (childSubtreeSum t n : ℝ)) (maxDegree t / γ) b)

/-- The path of Theorem 3, as an element of `D([0,1], ℝ)`. -/
noncomputable def attachedPath (γ b : ℝ) (t : PlaneTree) : Skorokhod.D 1 ℝ :=
  ⟨attachedPathFun γ b t, isCadlag_attachedPathFun γ b t⟩

/-- The Borel σ-algebra of the Gromov–Hausdorff space. -/
noncomputable def ghMeasurableSpace : MeasurableSpace GromovHausdorff.GHSpace := borel _

/-- The isometry class of `c · τ`: the vertices of `τ` with the graph distance multiplied by
`c > 0`. -/
noncomputable def scaledTreeGH (c : Set.Ioi (0 : ℝ)) (t : PlaneTree) : GromovHausdorff.GHSpace :=
  GromovHausdorff.toGHSpace (MetricMeasure.ScaledMetric c t.Vertex)

/-- The factor `ln(n)^{-1}` (taken to be `1` when `ln n ≤ 0`, that is for `n ≤ 1`). -/
noncomputable def logScale (n : ℕ) : Set.Ioi (0 : ℝ) :=
  ⟨if 0 < Real.log n then (Real.log n)⁻¹ else 1, by split_ifs with h <;> simp [h]⟩

end NongenericBGWTrees
