/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import NongenericBGWTrees.Defs
public import BGW.Spine.CondensationTree

/-!
# Definitions for the section results

Random walks, Łukasiewicz paths, the Vervaat transform, the modified Łukasiewicz path of
Section 2.2 and the subtrees grafted on the vertex of maximal degree, as used by the numbered
results of Sections 1 and 2 of the paper. The random walk `W` of Proposition 1.4 is realized on
the sequence space `ℕ → ℕ` of i.i.d. offspring numbers `k_1, k_2, …` with law `ρ`, by
`W_n = (k_1 − 1) + ⋯ + (k_n − 1)` (0-based coordinates `k 0, k 1, …`).
-/

@[expose] public section

open MeasureTheory Filter Topology BGW
open scoped BoundedContinuousFunction Classical

namespace NongenericBGWTrees

/-! ### Random walks -/

/-- The law of an i.i.d. sequence of offspring numbers with law `ρ`. -/
noncomputable def offspringSeqLaw (ρ : Measure ℕ) [IsProbabilityMeasure ρ] : Measure (ℕ → ℕ) :=
  Measure.infinitePi fun _ : ℕ => ρ

/-- The random walk `W_n = X_1 + ⋯ + X_n` with jumps `X_i = k_i − 1`, so that the jump law is
`ν(j) = ρ(j + 1)` for `j ≥ −1` (Proposition 1.4). -/
def walk (k : ℕ → ℕ) (n : ℕ) : ℤ := ∑ i ∈ Finset.range n, ((k i : ℤ) - 1)

/-- `ζ = n`: the walk hits `−1` for the first time at time `n`. -/
def IsFirstHit (k : ℕ → ℕ) (n : ℕ) : Prop :=
  walk k n = -1 ∧ ∀ m < n, walk k m ≠ -1

/-- The jumps `(X_1, …, X_n)` of the walk, as a vector indexed from `0`. -/
def jumps (n : ℕ) (k : ℕ → ℕ) : Fin n → ℤ := fun i => (k i : ℤ) - 1

/-- The law of `X_1 = k_1 − 1`. -/
noncomputable def jumpLaw (ρ : Measure ℕ) : Measure ℤ := ρ.map fun k : ℕ => (k : ℤ) - 1

/-! ### Łukasiewicz paths -/

/-- The Łukasiewicz path of a finite tree (Definition 1.3): `W_0(τ) = 0` and
`W_{i+1}(τ) = W_i(τ) + k_{u(i)}(τ) − 1` for `0 ≤ i < |τ|`. -/
def lukasiewicz (t : PlaneTree) (i : ℕ) : ℤ :=
  ((t.degrees.take i).map fun k => (k : ℤ) - 1).sum

/-- The Łukasiewicz path of a forest `(τ_1, …, τ_j)`: the paths of the trees concatenated, the
`p`-th one shifted down by `p − 1`. -/
def forestLukasiewicz (f : List PlaneTree) (i : ℕ) : ℤ :=
  (((f.flatMap PlaneTree.degrees).take i).map fun k => (k : ℤ) - 1).sum

/-- The number of vertices of a forest. -/
def forestSize (f : List PlaneTree) : ℕ := (f.map PlaneTree.size).sum

/-! ### The Vervaat transform -/

/-- `i_*(x)`: the first `j ≥ 1` with `x_1 + ⋯ + x_j = min_{1 ≤ i ≤ n} (x_1 + ⋯ + x_i)`
(Definition 1.6); `0` when `n = 0`. -/
noncomputable def vervaatIndex {n : ℕ} (x : Fin n → ℤ) : ℕ :=
  let w : ℕ → ℤ := fun j => ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < j), x i
  ((List.range n).map (· + 1)).find? (fun j => decide (∀ i ∈ Finset.Icc 1 n, w j ≤ w i))
    |>.getD 0

/-- The Vervaat transform (Definition 1.6): the cyclic shift `x^{(i_*(x))}`, where
`x^{(i)}_k = x_{i + k mod n}` (indices `1, …, n`); here with `0`-based indices. -/
noncomputable def vervaat {n : ℕ} (x : Fin n → ℤ) : Fin n → ℤ :=
  fun k => x ⟨((vervaatIndex x + k) % n), Nat.mod_lt _ (Nat.pos_of_ne_zero (by
    rintro rfl; exact k.elim0))⟩

/-! ### The modified Łukasiewicz path (Section 2.2) -/

/-- `X̃_i(τ)` for `1 ≤ i ≤ |τ| − 1`: the increments of `W(τ)` shifted cyclically to start just
after the jump at `U(τ)`, which is not included. -/
def tildeX (t : PlaneTree) (i : ℕ) : ℤ :=
  ((t.degrees.getD ((firstMaxIndex t + i) % t.size) 0 : ℕ) : ℤ) - 1

/-- `W̃_i(τ) = X̃_1(τ) + ⋯ + X̃_i(τ)`. -/
def tildeW (t : PlaneTree) (i : ℕ) : ℤ := ∑ j ∈ Finset.Icc 1 i, tildeX t j

/-- The vector `(X̃_1(τ), …, X̃_{n−1}(τ))`, indexed from `0`, for a tree with `n` vertices. -/
def tildeXVec (n : ℕ) (t : PlaneTree) : Fin (n - 1) → ℤ := fun i => tildeX t (i + 1)

/-- `I(τ)`: the first `i ∈ {0, …, |τ| − 1}` at which `W̃(τ)` reaches its minimum over that range. -/
def tildeI (t : PlaneTree) : ℕ :=
  let m := ((List.range t.size).map (tildeW t)).foldr min 0
  ((List.range t.size).find? fun i => decide (tildeW t i = m)).getD 0

/-- `ζ̃_k(τ) = inf {i ≥ 0 : W̃_i(τ) = −k}` (searched in `{0, …, |τ| − 1}`). -/
def tildeZeta (t : PlaneTree) (k : ℕ) : ℕ :=
  ((List.range t.size).find? fun i => decide (tildeW t i = -(k : ℤ))).getD 0

/-- `𝒯_i(τ)`: the tree of descendants of the `i`-th child of `u⋆(τ)` (`1 ≤ i ≤ Δ(τ)`); the
one-vertex tree for `i` outside this range (the convention needed by Corollary 2.7). -/
def attachedTree (t : PlaneTree) (i : ℕ) : PlaneTree :=
  if 1 ≤ i ∧ i ≤ maxDegree t then subtreeAt t (uStar t ++ [i - 1]) else PlaneTree.leaf

/-- The forest `𝓕_{i,j}(τ) = (𝒯_i(τ), …, 𝒯_j(τ))`. -/
def attachedForest (t : PlaneTree) (i j : ℕ) : List PlaneTree :=
  ((List.range (j + 1 - i)).map (· + i)).map (attachedTree t)

/-- The vector `(𝒯_1(τ), …, 𝒯_k(τ))`, indexed from `0`. -/
def attachedTreeVec (k : ℕ) (t : PlaneTree) : Fin k → PlaneTree := fun i => attachedTree t (i + 1)

/-! ### Paths in `D([0,1], ℝ)` -/

/-- The step function `t ↦ g(⌊n t⌋)` on `[0,1]` is càdlàg. -/
theorem isCadlag_stepPathFun (n : ℕ) (g : ℕ → ℝ) :
    IsCadlag (fun t : Set.Icc (0 : ℝ) 1 => g ⌊(n : ℝ) * t⌋₊) :=
  Proofs.AttachedPath.isCadlag_step n g

/-- The path `t ↦ g(⌊n t⌋)` in `D([0,1], ℝ)`. -/
noncomputable def stepPath (n : ℕ) (g : ℕ → ℝ) : Skorokhod.D 1 ℝ :=
  ⟨fun t => g ⌊(n : ℝ) * t⌋₊, isCadlag_stepPathFun n g⟩

/-- The path `t ↦ −γ t + γ 1_{r ≤ t}` is càdlàg. -/
theorem isCadlag_oneJumpPathFun (γ r : ℝ) :
    IsCadlag (fun t : Set.Icc (0 : ℝ) 1 => -γ * t + if r ≤ t then γ else 0) :=
  Proofs.AttachedPath.isCadlag_oneJump γ r

/-- The path `t ↦ −γ t + γ 1_{r ≤ t}` in `D([0,1], ℝ)` (Proposition 2.2). -/
noncomputable def oneJumpPath (γ r : ℝ) : Skorokhod.D 1 ℝ :=
  ⟨fun t => -γ * t + if r ≤ t then γ else 0, isCadlag_oneJumpPathFun γ r⟩

/-- The path `t ↦ γ (1 − t)` is càdlàg. -/
theorem isCadlag_linearPathFun (γ : ℝ) :
    IsCadlag (fun t : Set.Icc (0 : ℝ) 1 => γ * (1 - t)) :=
  Proofs.AttachedPath.isCadlag_linear γ

/-- The path `t ↦ γ (1 − t)` in `D([0,1], ℝ)` (Proposition 2.4). -/
noncomputable def linearPath (γ : ℝ) : Skorokhod.D 1 ℝ :=
  ⟨fun t => γ * (1 - t), isCadlag_linearPathFun γ⟩

/-! ### Total progeny and the walk statistics of Lemma 2.12 -/

/-- The law of the total progeny `|τ|` of a `GW_μ` tree, on `ℕ`. -/
noncomputable def progenyLaw (μ : Measure ℕ) : Measure ℕ :=
  Measure.sum fun n : ℕ => ENNReal.ofReal (sizeProb μ n) • Measure.dirac n

/-- `B'` is a norming sequence for the total progeny (Section 2.4): `B'_n > 0` for large `n`, and
`(𝒵_n − n/γ) / B'_n → Y_1` in distribution, where `𝒵_n` is a sum of `n` i.i.d. copies of the total
progeny of a `GW_μ` tree and `E[exp(−λ Y_1)] = exp(λ^{2∧θ})`. -/
def IsProgenyNorming (μ : Measure ℕ) (θ : ℝ) (B' : ℕ → ℝ) : Prop :=
  (∀ᶠ n in atTop, 0 < B' n) ∧
    ∃ X : Measure ℝ, IsProbabilityMeasure X ∧
      (∀ lam : ℝ, 0 < lam → ∫ y, Real.exp (-lam * y) ∂X = Real.exp (lam ^ min θ 2)) ∧
      ∀ f : ℝ →ᵇ ℝ, Tendsto
        (fun n : ℕ => ∫ z, f (((∑ i, (z i : ℝ)) - n / (1 - offspringMean μ)) / B' n)
          ∂(Measure.pi fun _ : Fin n => progenyLaw μ))
        atTop (𝓝 (∫ y, f y ∂X))

/-- `H_n = #{0 ≤ k ≤ n − 1 : W_k = inf_{k ≤ j ≤ n} W_j}` (before Lemma 2.12). -/
noncomputable def walkH (k : ℕ → ℕ) (n : ℕ) : ℕ :=
  ((Finset.range n).filter fun i => ∀ j ∈ Finset.Icc i n, walk k i ≤ walk k j).card

/-- `J_n = n − min {0 ≤ i ≤ n : W_i = min_{0 ≤ j ≤ n} W_j}`. -/
noncomputable def walkJ (k : ℕ → ℕ) (n : ℕ) : ℕ :=
  n - (((List.range (n + 1)).find? fun i =>
    decide (∀ j ∈ Finset.range (n + 1), walk k i ≤ walk k j)).getD 0)

/-- `M_m = #{1 ≤ i ≤ m : W_i = max_{0 ≤ j ≤ i} W_j}`. -/
noncomputable def walkM (k : ℕ → ℕ) (m : ℕ) : ℕ :=
  ((Finset.Icc 1 m).filter fun i => ∀ j ∈ Finset.range (i + 1), walk k j ≤ walk k i).card

/-- `T = sup {i ≥ 0 : W_i = sup_{j ≥ 0} W_j}` (almost surely finite; `0` when the supremum is
not attained). -/
noncomputable def walkT (k : ℕ → ℕ) : ℕ :=
  sSup {i | ∀ j, walk k j ≤ walk k i}

end NongenericBGWTrees
