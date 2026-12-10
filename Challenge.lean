/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib

/-!
# Limit theorems for conditioned non-generic Galton–Watson trees: the main results

Lean 4 formalization of *Limit theorems for conditioned non-generic Galton–Watson trees* by
Igor Kortchemski. This file states Theorems 1–6, Corollary 1 and Proposition 2.11 with Mathlib
imports only. It restates, under the names and with the bodies used in the full formalization,
every definition these statements reach:

* the Skorokhod space `D([0,1], ℝ)` with the J1 metric and its Borel σ-algebra, and the
  postcomposition of a càdlàg path by a continuous map;
* finite plane trees (Ulam–Harris addresses, out-degrees and vertices in lexicographical order,
  Definition 1.3), their vertex sets with the graph distance, and rescaled metric spaces;
* the Galton–Watson weights (Definition 1.2), the law of `τ_n`, assumption `(H_θ)`, and the
  quantities of Theorems 1–6: `Δ(τ)`, `U(τ)`, `u⋆(τ)`, `D(τ)`, `ξ_j(τ)`, `Z_j(τ)`, heights.

Holes, supplied by the Solution; Comparator checks statements only. Each `sorry` below is one of
four kinds:

* the eight statements (`-- statement`), proved with exactly the stated type;
* construction holes (`-- construction hole`): every theorem named `X._proof_N` and the named lemma
  `NongenericBGWTrees.isCadlag_attachedPathFun`. These are well-definedness facts used inside
  definitions (the `X._proof_N` are extracted from the elaborated definition `X`, and
  `theorem3._proof_1` from the statement of Theorem 3); they are not part of the claims;
* one definition hole, the J1 metric space structure `BGW.Skorokhod.instMetricSpace`: a
  construction whose value is not compared;
* the compared theorem `dist_eq_j1Dist`, which constrains that definition hole (a metric space
  structure is determined by its distance).

One local notation (`twoReal[…]`), a few explicit `@`-terms and one explicit universe level spell
instance paths and levels of the full formalization; they change no value. The option
`bootstrap.genMatcherCode false`, set on `fringe?` only, keeps auxiliary matcher names aligned with
the full formalization; it changes no value either. The `edist_dist` hole of the vertex metric
mentions Mathlib's private lemma `dist_nonneg'` (from the default `edist` of a pseudometric space),
named with `open private` (its private-in-public warning is switched off on that statement only).
-/

@[expose] public section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.auxLemma false
set_option warn.classDefReducibility false
open MeasureTheory Filter Topology
open scoped ENNReal NNReal

universe u

-- This spelling preserves the full formalization's instance path, without changing the value.
macro "twoReal[" h:term "]" : term =>
  `(@OfNat.ofNat ℝ (nat_lit 2) (@instOfNatAtLeastTwo ℝ (nat_lit 2) Real.instNatCast $h))

namespace BGW.Skorokhod
end BGW.Skorokhod
namespace BGW.MetricMeasure
end BGW.MetricMeasure
open BGW BGW.Skorokhod BGW.MetricMeasure

/-! ## Skorokhod space -/

namespace BGW.Skorokhod
/-- The Skorokhod space `D([0,T], E)` of càdlàg paths on `[0,T]`. On the subtype `Set.Icc 0 T`,
`IsCadlag` is Billingsley's condition: right-continuity at every `t < T` and a left limit at every
`t > 0`. -/
structure D (T : ℝ) (E : Type*) [TopologicalSpace E] where
  /-- The underlying path. -/
  toFun : Set.Icc (0 : ℝ) T → E
  /-- The path is càdlàg. -/
  isCadlag' : IsCadlag toFun

theorem instFunLikeDElemRealIccOfNat._proof_1.{u_1} : ∀ {T : ℝ} {E : Type u_1}
    [inst : TopologicalSpace E] (f g : D T E), f.toFun = g.toFun → f = g := by
  sorry -- construction hole

variable {T : ℝ} {E : Type*}

/-- Evaluation of a càdlàg path as its underlying function. -/
instance instFunLikeDElemRealIccOfNat [TopologicalSpace E] :
    FunLike (D T E) (Set.Icc (0 : ℝ) T) E where
  coe := D.toFun
  coe_injective f g h := BGW.Skorokhod.instFunLikeDElemRealIccOfNat._proof_1 f g h
end BGW.Skorokhod

/-- Increasing order isomorphisms of the interval `[0,T]`. -/
abbrev BGW.Skorokhod.TimeChange (T : ℝ) := Set.Icc (0 : ℝ) T ≃o Set.Icc (0 : ℝ) T

/-- Billingsley's Skorokhod J1 distance (the metric `d`, equivalent to but not the complete
variant `d°`): `d(f,g) = inf_σ max (sup_t |σ t - t|) (sup_t dist (f t) (g (σ t)))`. -/
noncomputable def BGW.Skorokhod.j1Dist.{u_1} {T : ℝ} {E : Type u_1} [arg_inst_0 : PseudoMetricSpace E]
    (f : D T E) (g : D T E) : ℝ :=
  ⨅ (σ : TimeChange T),
    max
      (⨆ (t : (↑(Set.Icc (0 : ℝ) T) : Type)),
        |(↑((σ : (↑(Set.Icc (0 : ℝ) T) : Type) → (↑(Set.Icc (0 : ℝ) T) : Type)) t) : ℝ) - (↑t : ℝ)|)
      (⨆ (t : (↑(Set.Icc (0 : ℝ) T) : Type)),
        dist ((f : (↑(Set.Icc (0 : ℝ) T) : Type) → E) t)
          ((g : (↑(Set.Icc (0 : ℝ) T) : Type) → E)
            ((σ : (↑(Set.Icc (0 : ℝ) T) : Type) → (↑(Set.Icc (0 : ℝ) T) : Type)) t)))

/-- Definition hole: a metric space structure on `D T E` whose distance is `j1Dist`; its value is
not compared, and `dist_eq_j1Dist` pins it down. -/
noncomputable def BGW.Skorokhod.instMetricSpace.{u_1} :
    {T : ℝ} → {E : Type u_1} → [inst : MetricSpace E] → MetricSpace (D T E) :=
  fun {T} {E} [inst : MetricSpace E] =>
    { dist := j1Dist, dist_self := by sorry, dist_comm := by sorry, dist_triangle := by sorry,
      eq_of_dist_eq_zero := by sorry }
attribute [instance, instance_reducible] BGW.Skorokhod.instMetricSpace

/-- The J1 metric has distance exactly `j1Dist`. -/
theorem BGW.Skorokhod.dist_eq_j1Dist {T : ℝ} {E : Type*} [MetricSpace E] (f g : D T E) :
    dist f g = j1Dist f g := by
  sorry -- constraint on the definition hole

/-- The measurable structure on the Skorokhod space is the Borel structure of J1. -/
noncomputable def BGW.Skorokhod.instMeasurableSpace.{u_1} {T : ℝ} {E : Type u_1}
    [arg_inst_0 : MetricSpace E] : MeasurableSpace (D T E) :=
  borel (D T E)
attribute [instance, instance_reducible] BGW.Skorokhod.instMeasurableSpace

-- The explicit universe levels of the first coercion only spell the full formalization's
-- (unnormalized) `max`; they change no value.
theorem BGW.Skorokhod.D.postcomp._proof_1.{u_1, u_2} : ∀ {T : ℝ} {E : Type u_2} {F : Type u_1}
    [inst : TopologicalSpace E] [inst_1 : TopologicalSpace F] (g : C(E, F)) (f : D T E),
    IsCadlag (@DFunLike.coe.{max (u_2+1) (u_1+1), u_2+1, u_1+1} C(E, F) E (fun _ => F) _ g ∘ ⇑f) := by
  sorry -- construction hole

/-- Postcompose a càdlàg path by a continuous map. -/
def BGW.Skorokhod.D.postcomp.{u_1, u_2} {T : ℝ} {E : Type u_1} {F : Type u_2}
    [TopologicalSpace E] [TopologicalSpace F] (g : C(E, F)) : D T E → D T F :=
  fun f => ⟨fun t => g (f t), BGW.Skorokhod.D.postcomp._proof_1 g f⟩

/-! ## Plane trees and their graph distance -/

/-- Finite rooted ordered trees, with no vertex labels. -/
def BGW.PlaneTree : Type := WType (fun n : ℕ => Fin n)
namespace BGW.PlaneTree
/-- A tree is determined by the ordered list of subtrees attached to its root. -/
def equivChildren : PlaneTree ≃ List PlaneTree :=
  (WType.equivSigma (fun n : ℕ => Fin n)).trans List.equivSigmaTuple.symm
/-- The ordered subtrees attached to the root. -/
def children (t : PlaneTree) : List PlaneTree := equivChildren t
/-- Bottom-up recursion: `fold g` applies `g` to the values already computed at the children of
the root. -/
def fold {β : Type*} (g : List β → β) : PlaneTree → β :=
  WType.elim β fun ⟨_, f⟩ => g (List.ofFn f)
/-- The number of vertices, including the root. -/
def size : PlaneTree → ℕ := fold fun ns =>
  1 + @List.sum ℕ instAddNat
    (@AddZero.toZero ℕ (@AddZeroClass.toAddZero ℕ (@AddMonoid.toAddZeroClass ℕ Nat.instAddMonoid))) ns
-- `bootstrap.genMatcherCode false` only keeps `NongenericBGWTrees.subtreeAt` below from reusing
-- this auxiliary matcher, so that each gets its own, as in the full formalization; no value changes.
set_option bootstrap.genMatcherCode false in
/-- Lookup of the fringe subtree at an address (`none` if the address is not a vertex). -/
def fringe? : PlaneTree → List ℕ → Option PlaneTree
  | t, [] => some t
  | t, i :: u => t.children[i]?.bind (fun s => s.fringe? u)
/-- The addresses of the vertices. -/
def IsVertex (t : PlaneTree) (u : List ℕ) : Prop := ∃ s, t.fringe? u = some s
/-- Outdegrees in root-first depth-first (lexicographical) order. -/
def degrees : PlaneTree → List ℕ := fold fun ds => ds.length :: ds.flatten
/-- All vertex addresses, listed in root-first depth-first (lexicographical) order. -/
def vertices : PlaneTree → List (List ℕ) :=
  fold fun vs => [] :: (vs.mapIdx (fun i v => v.map (fun u => i :: u))).flatten
/-- The longest common address prefix, with the root represented by the empty list. -/
def lca : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | _, [] => []
  | a :: u, b :: v => if a = b then a :: lca u v else []
/-- The graph distance between two addresses: the sum of their depths minus twice the depth of
their last common ancestor. -/
def graphDist (u v : List ℕ) : ℕ :=
  u.length + v.length - 2 * (lca u v).length
/-- The vertices of `t`. -/
def Vertex (t : PlaneTree) := {u : List ℕ // t.IsVertex u}
theorem vertexMetricSpace._proof_1 : ∀ (t : PlaneTree) (u : t.Vertex),
    ((graphDist u.val u.val : ℕ) : ℝ) = 0 := by
  sorry -- construction hole
theorem vertexMetricSpace._proof_2 : ∀ (t : PlaneTree) (u v : t.Vertex),
    ((graphDist u.val v.val : ℕ) : ℝ) = ((graphDist v.val u.val : ℕ) : ℝ) := by
  sorry -- construction hole
theorem vertexMetricSpace._proof_3 : ∀ (t : PlaneTree) (u v w : t.Vertex),
    ((graphDist u.val w.val : ℕ) : ℝ) ≤
      ((graphDist u.val v.val : ℕ) : ℝ) + ((graphDist v.val w.val : ℕ) : ℝ) := by
  sorry -- construction hole
set_option backward.privateInPublic.warn false in
open private dist_nonneg' from Mathlib.Topology.MetricSpace.Pseudo.Defs in
theorem vertexMetricSpace._proof_4 : ∀ (t : PlaneTree) (x y : t.Vertex),
    ((NNReal.mk ((fun (u v : t.Vertex) => ((graphDist u.val v.val : ℕ) : ℝ)) x y)
        (dist_nonneg' (x := x) (y := y) (fun (u v : t.Vertex) => ((graphDist u.val v.val : ℕ) : ℝ))
          (fun u => vertexMetricSpace._proof_1 t u) (fun u v => vertexMetricSpace._proof_2 t u v)
          (fun u v w => vertexMetricSpace._proof_3 t u v w)) : ℝ≥0) : ℝ≥0∞) =
      ENNReal.ofReal ((graphDist x.val y.val : ℕ) : ℝ) := by
  sorry -- construction hole
theorem vertexMetricSpace._proof_5 : ∀ (t : PlaneTree),
    @uniformity t.Vertex (UniformSpace.ofDist (fun (u v : t.Vertex) => ((graphDist u.val v.val : ℕ) : ℝ))
      (fun u => vertexMetricSpace._proof_1 t u) (fun u v => vertexMetricSpace._proof_2 t u v)
      (fun u v w => vertexMetricSpace._proof_3 t u v w)) =
      ⨅ (ε : ℝ), ⨅ (_ : ε > 0),
        𝓟 {p : t.Vertex × t.Vertex | ((graphDist p.1.val p.2.val : ℕ) : ℝ) < ε} := by
  sorry -- construction hole
theorem vertexMetricSpace._proof_6 : ∀ (t : PlaneTree),
    (@Bornology.cobounded t.Vertex (Bornology.ofDist
      (fun (u v : t.Vertex) => ((graphDist u.val v.val : ℕ) : ℝ))
      (fun u v => vertexMetricSpace._proof_2 t u v) (fun u v w => vertexMetricSpace._proof_3 t u v w))).sets =
      {s : Set t.Vertex | ∃ (C : ℝ), ∀ x ∈ sᶜ, ∀ y ∈ sᶜ, ((graphDist x.val y.val : ℕ) : ℝ) ≤ C} := by
  sorry -- construction hole
theorem vertexMetricSpace._proof_7 : ∀ (t : PlaneTree) {x y : t.Vertex},
    ((graphDist x.val y.val : ℕ) : ℝ) = 0 → x = y := by
  sorry -- construction hole
theorem vertexMetricSpace._proof_8 : ∀ (t : PlaneTree) (x y : t.Vertex),
    0 ≤ ((graphDist x.val y.val : ℕ) : ℝ) := by
  sorry -- construction hole
/-- The metric on vertices is the real cast of their graph distance, with every field written out
(the default `edist`, uniformity and bornology of a pseudometric space). -/
noncomputable instance vertexMetricSpace (t : PlaneTree) : MetricSpace (Vertex t) where
  dist u v := (graphDist u.val v.val : ℝ)
  dist_self u := BGW.PlaneTree.vertexMetricSpace._proof_1 t u
  dist_comm u v := BGW.PlaneTree.vertexMetricSpace._proof_2 t u v
  dist_triangle u v w := BGW.PlaneTree.vertexMetricSpace._proof_3 t u v w
  edist x y := ((NNReal.mk ((fun (u v : Vertex t) => ((graphDist u.val v.val : ℕ) : ℝ)) x y)
    (BGW.PlaneTree.vertexMetricSpace._proof_8 t x y) : ℝ≥0) : ℝ≥0∞)
  edist_dist := BGW.PlaneTree.vertexMetricSpace._proof_4 t
  toUniformSpace := UniformSpace.ofDist (fun (u v : Vertex t) => ((graphDist u.val v.val : ℕ) : ℝ))
    (fun u => BGW.PlaneTree.vertexMetricSpace._proof_1 t u)
    (fun u v => BGW.PlaneTree.vertexMetricSpace._proof_2 t u v)
    (fun u v w => BGW.PlaneTree.vertexMetricSpace._proof_3 t u v w)
  uniformity_dist := BGW.PlaneTree.vertexMetricSpace._proof_5 t
  toBornology := Bornology.ofDist (fun (u v : Vertex t) => ((graphDist u.val v.val : ℕ) : ℝ))
    (fun u v => BGW.PlaneTree.vertexMetricSpace._proof_2 t u v)
    (fun u v w => BGW.PlaneTree.vertexMetricSpace._proof_3 t u v w)
  cobounded_sets := BGW.PlaneTree.vertexMetricSpace._proof_6 t
  eq_of_dist_eq_zero h := BGW.PlaneTree.vertexMetricSpace._proof_7 t h
end BGW.PlaneTree

/-! ## Rescaled metric spaces -/

namespace BGW.MetricMeasure
/-- A carrier whose distances are multiplied by one fixed positive real number. -/
def ScaledMetric (_c : Set.Ioi (0 : ℝ)) (X : Type u) : Type u := X
namespace ScaledMetric
variable (c : Set.Ioi (0 : ℝ)) {X : Type u}
/-- Recover the original point from the scaled carrier. -/
def ofScaled (x : ScaledMetric c X) : X := x
instance [TopologicalSpace X] : TopologicalSpace (ScaledMetric c X) :=
  inferInstanceAs (TopologicalSpace X)
end ScaledMetric
end BGW.MetricMeasure
theorem BGW.MetricMeasure.ScaledMetric.instMetricSpace._proof_1.{u_1} (c : Set.Ioi (0 : ℝ))
    {X : Type u_1} [MetricSpace X] (x : ScaledMetric c X) :
    (c : ℝ) * dist (ScaledMetric.ofScaled c x) (ScaledMetric.ofScaled c x) = 0 := by
  sorry -- construction hole
theorem BGW.MetricMeasure.ScaledMetric.instMetricSpace._proof_2.{u_1} (c : Set.Ioi (0 : ℝ))
    {X : Type u_1} [MetricSpace X] (x y : ScaledMetric c X) :
    (c : ℝ) * dist (ScaledMetric.ofScaled c x) (ScaledMetric.ofScaled c y) =
      (c : ℝ) * dist (ScaledMetric.ofScaled c y) (ScaledMetric.ofScaled c x) := by
  sorry -- construction hole
theorem BGW.MetricMeasure.ScaledMetric.instMetricSpace._proof_3.{u_1} (c : Set.Ioi (0 : ℝ))
    {X : Type u_1} [MetricSpace X] (x y z : ScaledMetric c X) :
    (c : ℝ) * dist (ScaledMetric.ofScaled c x) (ScaledMetric.ofScaled c z) ≤
      (c : ℝ) * dist (ScaledMetric.ofScaled c x) (ScaledMetric.ofScaled c y) +
        (c : ℝ) * dist (ScaledMetric.ofScaled c y) (ScaledMetric.ofScaled c z) := by
  sorry -- construction hole
theorem BGW.MetricMeasure.ScaledMetric.instMetricSpace._proof_4.{u_1} (c : Set.Ioi (0 : ℝ))
    {X : Type u_1} [MetricSpace X] (s : Set (ScaledMetric c X)) :
    IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ (y : ScaledMetric c X),
      (c : ℝ) * dist (ScaledMetric.ofScaled c x) (ScaledMetric.ofScaled c y) < ε → y ∈ s := by
  sorry -- construction hole
theorem BGW.MetricMeasure.ScaledMetric.instMetricSpace._proof_5.{u_1} (c : Set.Ioi (0 : ℝ))
    {X : Type u_1} [MetricSpace X] (x y : ScaledMetric c X) :
    (c : ℝ) * dist (ScaledMetric.ofScaled c x) (ScaledMetric.ofScaled c y) = 0 → x = y := by
  sorry -- construction hole
namespace BGW.MetricMeasure.ScaledMetric
variable (c : Set.Ioi (0 : ℝ)) {X : Type u}
/-- Distances multiplied by `c`, with the topology of `X`. -/
instance instMetricSpace [MetricSpace X] : MetricSpace (ScaledMetric c X) :=
  MetricSpace.ofDistTopology (fun x y => (c : ℝ) * dist (ofScaled c x) (ofScaled c y))
    (instMetricSpace._proof_1 c) (instMetricSpace._proof_2 c) (instMetricSpace._proof_3 c)
    (instMetricSpace._proof_4 c) (instMetricSpace._proof_5 c)
end BGW.MetricMeasure.ScaledMetric

/-! ## Definitions for the main results -/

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
Galton–Watson law with offspring distribution `μ` (Definition 1.2). -/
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

theorem condLaw._proof_1 : @IsScalarTower ℝ≥0∞ ℝ≥0∞ ℝ≥0∞
    (@Algebra.toSMul ℝ≥0∞ ℝ≥0∞ ENNReal.instCommSemiring
      (@CommSemiring.toSemiring ℝ≥0∞ ENNReal.instCommSemiring) (@Algebra.id ℝ≥0∞ ENNReal.instCommSemiring))
    (@instSMulOfMul ℝ≥0∞ (@Distrib.toMul ℝ≥0∞
      (@instDistribOfSemiring ℝ≥0∞ (@CommSemiring.toSemiring ℝ≥0∞ ENNReal.instCommSemiring))))
    (@Algebra.toSMul ℝ≥0∞ ℝ≥0∞ ENNReal.instCommSemiring
      (@CommSemiring.toSemiring ℝ≥0∞ ENNReal.instCommSemiring) (@Algebra.id ℝ≥0∞ ENNReal.instCommSemiring)) := by
  sorry -- construction hole

/-- The law of `X(τ_n)` for a map `X` from plane trees to a measurable space.
Convention: if `P_μ(ζ(τ) = n) = 0` (so `τ_n` is undefined), this is `0` (respectively the zero measure); only large `n` matter in the limit statements. -/
noncomputable def condLaw {E : Type*} [MeasurableSpace E] (μ : Measure ℕ) (n : ℕ)
    (X : PlaneTree → E) : Measure E :=
  Measure.sum fun t : {t : PlaneTree // t.size = n} =>
    -- `•` on measures, spelled with the full formalization's instance path
    @HSMul.hSMul ℝ≥0∞ (Measure E) (Measure E) (@instHSMul ℝ≥0∞ (Measure E)
      (@Measure.instSMul E ℝ≥0∞ _ (@instSMulOfMul ℝ≥0∞ (@Distrib.toMul ℝ≥0∞
        (@instDistribOfSemiring ℝ≥0∞ (@CommSemiring.toSemiring ℝ≥0∞ ENNReal.instCommSemiring))))
        condLaw._proof_1))
      (ENNReal.ofReal (gwWeight μ t / sizeProb μ n)) (Measure.dirac (X t))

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

theorem IsNorming._proof_1 : ((1 : ℕ) + (1 : ℕ)).AtLeastTwo := by
  sorry -- construction hole

/-- `B` is a norming sequence for `μ`, i.e. a normalization for which `(W_n + γn)/B_n → Y_1`: the
paper's `B_n = L(n) n^{1/(2∧θ)}` (fixed in the proof of Theorem 1) is one, and any two are
asymptotically equivalent. Precisely, `B_n > 0` for large `n`, and
`(W_n + γ n) / B_n = (k_1 + ⋯ + k_n − 𝔪 n) / B_n` converges in distribution to `Y_1`, where
`k_1, k_2, …` are i.i.d. with law `μ`, `W` is the random walk of Proposition 1.4, and `Y_1` has the
law with `E[exp(−λ Y_1)] = exp(λ^{2∧θ})` for `λ > 0`. -/
def IsNorming (μ : Measure ℕ) (θ : ℝ) (B : ℕ → ℝ) : Prop :=
  (∀ᶠ n in atTop, 0 < B n) ∧
    ∃ X : Measure ℝ, IsProbabilityMeasure X ∧
      (∀ lam : ℝ, 0 < lam → ∫ y, Real.exp (-lam * y) ∂X =
        Real.exp (lam ^ min θ twoReal[NongenericBGWTrees.IsNorming._proof_1])) ∧
      ∀ f : ℝ →ᵇ ℝ, Tendsto
        (fun n : ℕ => ∫ k, f (((∑ i, (k i : ℝ)) - n * offspringMean μ) / B n)
          ∂(Measure.pi fun _ : Fin n => μ))
        atTop (𝓝 (∫ y, f y ∂X))

theorem IsStableProcessLaw._proof_1 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  sorry -- construction hole
theorem IsStableProcessLaw._proof_2 : OuterMeasureClass (Measure (Skorokhod.D 1 ℝ)) (Skorokhod.D 1 ℝ) := by
  sorry -- construction hole
theorem IsStableProcessLaw._proof_3 : ∀ (k : ℕ),
    @NeZero ℕ (@Zero.ofOfNat0 ℕ (instOfNatNat (nat_lit 0))) (k + 1) := by
  sorry -- construction hole

/-- `P` is the law on `D([0,1], ℝ)` of the spectrally positive Lévy process `(Y_t)_{0 ≤ t ≤ 1}`
with `E[exp(−λ Y_t)] = exp(t λ^α)`: `Y_0 = 0` almost surely, and for `0 = t_0 < t_1 < ⋯ < t_k ≤ 1`
the increments `Y_{t_{i+1}} − Y_{t_i}` are independent with these Laplace transforms. -/
def IsStableProcessLaw (α : ℝ) (P : Measure (Skorokhod.D 1 ℝ)) : Prop :=
  IsProbabilityMeasure P ∧
    -- `∀ᵐ f ∂P, f 0 = 0`, with the instance proof and the point `0` spelled explicitly
    Filter.Eventually (fun f : Skorokhod.D 1 ℝ => f ⟨0, IsStableProcessLaw._proof_1⟩ = 0)
      (@ae (Skorokhod.D 1 ℝ) (Measure (Skorokhod.D 1 ℝ)) _ IsStableProcessLaw._proof_2 P) ∧
    ∀ (k : ℕ) (s : Fin (k + 1) → Set.Icc (0 : ℝ) 1), StrictMono s →
      (s (@OfNat.ofNat (Fin (k + 1)) (nat_lit 0)
        (@Fin.instOfNat (k + 1) (IsStableProcessLaw._proof_3 k) (nat_lit 0))) : ℝ) = 0 →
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
  sorry -- construction hole

/-- The path of Theorem 3, as an element of `D([0,1], ℝ)`. -/
noncomputable def attachedPath (γ b : ℝ) (t : PlaneTree) : Skorokhod.D 1 ℝ :=
  ⟨attachedPathFun γ b t, isCadlag_attachedPathFun γ b t⟩

/-- The Borel σ-algebra of the Gromov–Hausdorff space. -/
noncomputable def ghMeasurableSpace : MeasurableSpace GromovHausdorff.GHSpace := borel _

theorem scaledTreeGH._proof_1 : ∀ (c : Set.Ioi (0 : ℝ)) (t : PlaneTree),
    @CompactSpace (ScaledMetric c t.Vertex) (ScaledMetric.instTopologicalSpace c) := by
  sorry -- construction hole
theorem scaledTreeGH._proof_2 : ∀ (c : Set.Ioi (0 : ℝ)) (t : PlaneTree),
    Nonempty (ScaledMetric c t.Vertex) := by
  sorry -- construction hole

/-- The isometry class of `c · τ`: the vertices of `τ` with the graph distance multiplied by
`c > 0`. -/
noncomputable def scaledTreeGH (c : Set.Ioi (0 : ℝ)) (t : PlaneTree) : GromovHausdorff.GHSpace :=
  @GromovHausdorff.toGHSpace (MetricMeasure.ScaledMetric c t.Vertex) _
    (scaledTreeGH._proof_1 c t) (scaledTreeGH._proof_2 c t)

theorem logScale._proof_1 : ∀ (n : ℕ),
    (if (0 : ℝ) < Real.log n then (Real.log n)⁻¹ else 1) ∈ Set.Ioi (0 : ℝ) := by
  sorry -- construction hole

/-- The factor `ln(n)^{-1}` (taken to be `1` when `ln n ≤ 0`, that is for `n ≤ 1`). -/
noncomputable def logScale (n : ℕ) : Set.Ioi (0 : ℝ) :=
  ⟨if 0 < Real.log n then (Real.log n)⁻¹ else 1, logScale._proof_1 n⟩

/-! ## The statements

Throughout, `μ` satisfies `(H_θ)`, `𝔪` is its mean and `γ = 1 − 𝔪`; `τ_n` is a `GW_μ` tree
conditioned on having `n` vertices. -/

theorem theorem3._proof_1 : ∀ {μ : Measure ℕ},
    Continuous fun (x : ℝ) => x / (1 - offspringMean μ) := by
  sorry -- construction hole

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
  sorry -- statement

/-- **Theorem 2.** (i) For `i ≥ 0`, `P(U(τ_n) = i) → γ · P_μ(ζ(τ) ≥ i + 1)`.
(ii) `|u⋆(τ_n)|` converges in distribution to a geometric variable of parameter `1 − 𝔪`:
`P(|u⋆(τ_n)| = i) → (1 − 𝔪) 𝔪^i` for `i ≥ 0`. -/
theorem theorem2 (hμ : HTheta μ θ) :
    (∀ i : ℕ, Tendsto (fun n => condProb μ n fun t => firstMaxIndex t = i) atTop
      (𝓝 ((1 - offspringMean μ) * sizeGeProb μ (i + 1)))) ∧
    ∀ i : ℕ, Tendsto (fun n => condProb μ n fun t => (uStar t).length = i) atTop
      (𝓝 ((1 - offspringMean μ) * offspringMean μ ^ i)) := by
  sorry -- statement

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
          ⟨fun x => x / (1 - offspringMean μ), theorem3._proof_1⟩ y) ∂P)) := by
  sorry -- statement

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
  sorry -- statement

/-- **Theorem 4.** For every sequence `(λ_n)` of positive reals tending to infinity,
`P(|H(τ_n) − ln(n) / ln(1/𝔪)| ≤ λ_n) → 1`. -/
theorem theorem4 (hμ : HTheta μ θ) {lam : ℕ → ℝ} (hlam : Tendsto lam atTop atTop) :
    Tendsto (fun n => condProb μ n fun t =>
      |(height t : ℝ) - Real.log n / Real.log (1 / offspringMean μ)| ≤ lam n) atTop (𝓝 1) := by
  sorry -- statement

/-- **Theorem 5.** The sequence `(ln(n)^{-1} · τ_n)_{n ≥ 1}` is not tight for the
Gromov–Hausdorff topology (the scale `ln(n)^{-1}` is replaced by `1` for `n ≤ 1`; tightness is for
the Borel σ-algebra of the Gromov–Hausdorff topology; the family is indexed by all `n`, and the zero
laws at sizes with `P_μ(ζ = n) = 0` do not affect non-tightness). -/
theorem theorem5 (hμ : HTheta μ θ) :
    letI := ghMeasurableSpace
    ¬ IsTightMeasureSet (Set.range fun n => condLaw μ n (scaledTreeGH (logScale n))) := by
  sorry -- statement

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
  sorry -- statement

/-- **Proposition 2.11.** For every `p ≥ 1`, `E[H(τ_n)^p] ∼ ln(n)^p / ln(1/𝔪)^p`. -/
theorem proposition2_11 (hμ : HTheta μ θ) {p : ℝ} (hp : 1 ≤ p) :
    Tendsto (fun n => condExpect μ n (fun t => (height t : ℝ) ^ p) /
      (Real.log n ^ p / Real.log (1 / offspringMean μ) ^ p)) atTop (𝓝 1) := by
  sorry -- statement

end NongenericBGWTrees
