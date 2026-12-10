# Formalization report

## Purpose and scope

This report records how far the Lean formalization covers the numbered results of the paper, and
where the formal statements or arguments differ from the written ones in substance. It is written
for a reader who wants to know what is proved, in what form, and how strongly that is checked. It
does not log every Lean edit.

- **Paper and version:** Igor Kortchemski, *Limit theorems for conditioned non-generic
  Galton–Watson trees*, arXiv:1205.3145v4. The arXiv e-print (SHA-256
  `43af15a0e03c7f11a2aa9dc9c3b2c5bbe0038674013f3920626098e4bbca70e4`) and the arXiv PDF
  (SHA-256 `aa87c5a03a59d52f1aebd68703dd379f4290c9c1d6fa171bce492870baadca56`) were both read.
  Both are arXiv's files for v4. Statements were checked against the TeX source.
- **Publication status:** published, Ann. Inst. Henri Poincaré Probab. Stat. 51(2), 489–511
  (2015), DOI [10.1214/13-AIHP580](https://doi.org/10.1214/13-AIHP580). The author gave this
  answer at the start. The journal version uses the same numbering as arXiv v4. Locations below
  refer to arXiv v4; journal pages are given where a correction is reported.
- **Declared formalization scope:** the author's decision. In scope are the numbered Theorems,
  Propositions, Corollaries and Lemmas, including Theorems 2.1 and 2.9, which the paper cites from
  other works. That makes 20 results: Theorems 1–6, Corollary 1, Propositions 1.4, 1.5, 1.7,
  Theorem 2.1, Propositions 2.2, 2.4, 2.5, 2.6, Corollary 2.7, Theorem 2.9, Lemma 2.10,
  Proposition 2.11 and Lemma 2.12. Out of scope: Remarks 2.3, 2.8 and 2.13, and Section 3
  (extensions and open problems). Definitions 1.1–1.3, 1.6 and 1.8 are encoded only as far as
  the statements need them.
- **Lean repository and revision:** the planned public repository is
  `igor-kortchemski/nongeneric-bgw-trees` on GitHub. It is not published yet, and its release
  revision has not been fixed. All checks below were run on development revision `e00e5fe`. The
  later development commits touch only planning and erratum notes, according to their commit
  messages; they were not checked again for this report.
- **Lean/Mathlib versions:** Lean `v4.35.0`; Mathlib `v4.35.0`
  (`56a005855ea17e0b0958f73ec801ae140b0a1679`); random-trees-lean `v1.0.1`
  (`3fe0ebb65a83f140bcdc288df6a00d659476cba3`), imported as the Lake package `bgw` with root
  namespace `BGW`.

**Outcome.** All 20 in-scope results are proved in Lean. No `sorry` and no custom axiom is used,
and the axioms are the standard `propext`, `Classical.choice` and `Quot.sound`. Theorem 2.1 is
proved in corrected form, because the printed statement is false. The hypothesis of
Proposition 1.4 is corrected. Corollary 2.7 is proved with an explicit convention where the
printed statement leaves a quantity undefined. **The statements are approved only
provisionally**, by two independent AI reviewers who worked blind, and **still await the
author's ratification** (see "Statement preservation" below).

## Result correspondence

Every row has **Coverage: Complete**: a proved Lean theorem with the paper's mathematical content,
or a stronger one that specializes to it as the note explains. The **Form** column reads as
follows:

- **Exact:** same content, up to the representation choices listed in "Definitions and modelling
  choices".
- **Stronger:** Lean proves more, and the paper's statement is a checked special case.
- **Corrected:** the printed statement is false or ill-posed, and Lean proves a corrected form
  (see "Substantive differences").
- **Convention:** a quantity the paper leaves undefined is given an explicit value.

All declarations are in the namespace `NongenericBGWTrees`. "Main" means
`NongenericBGWTrees/Statements.lean`, "Section" means `NongenericBGWTrees/SectionStatements.lean`,
and each proof lives in `NongenericBGWTrees/Proofs/<Name>.lean`. Library names are abbreviated
with `LF` for `BGW.LocallyFinite` and `Spine` for `BGW.Spine`.

| # | Paper result | Location (arXiv v4) | Lean declaration | Module | Form | Proof correspondence | Note |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 1 | Theorem 1 (i)–(iii) | Introduction, p. 3 | `theorem1` | Main; `Proofs/Theorem1.lean` | Exact | Library: `LF.nongeneric_maxDegree_div_tendsto`, `LF.nongeneric_secondMaxDegree_tendsto_zero`, `LF.nongeneric_secondMaxDegree_frechet`, `LF.nongeneric_maxDegree_centered_tendsto` | One slowly varying `L` serves all three parts. In (ii), the case `u = 0` is a separate clause with limit `0`, read as `exp(−∞)`. In (iii), `Y_1` is identified by its Laplace transform. |
| 2 | Theorem 2 (i), (ii) | Introduction, p. 4 | `theorem2` | Main; `Proofs/Theorem2.lean` | Exact | Library: `LF.nongeneric_firstMaxIndex_limit`, `Spine.nongeneric_maxDegreeDepth_limit` | The two convergences actually printed. The text announces "three". |
| 3 | Theorem 3 | Introduction, p. 5 | `theorem3` | Main; `Proofs/Theorem3.lean` | Stronger | Library: `LF.nongeneric_attachedSizeProcess_tendsto` (J1 topology on `D([0,1], ℝ)`) | Proved for every norming sequence `B`. The paper's `B_n` from Theorem 1 is one, by the `IsNorming` clause of `theorem1`. |
| 4 | Corollary 1 | Introduction, p. 5 | `corollary1` | Main; `Proofs/Corollary1.lean` | Stronger | Library: `LF.nongeneric_attachedSizeMax_tendsto_zero`, `LF.nongeneric_attachedSizeMax_frechet` | Proved for every norming sequence, which includes the paper's. |
| 5 | Theorem 4 | Introduction, p. 5 | `theorem4` | Main; `Proofs/Theorem4.lean` | Exact | Library concentration estimate `LF.NongenericHeight.eventually_centered_height_small`; reduction to an arbitrary `λ_n → ∞` proved here | Positivity of `λ_n` is not needed. |
| 6 | Theorem 5 | Introduction, p. 5 | `theorem5` | Main; `Proofs/Theorem5.lean` | Exact | Library: `LF.nongeneric_logScaled_gh_notTight` | Tightness is for the Borel σ-algebra of the Gromov–Hausdorff topology. The scale `ln(n)^{-1}` is replaced by `1` for `n ≤ 1`. |
| 7 | Theorem 6 | Introduction, p. 6 | `theorem6` | Main; `Proofs/Theorem6.lean` | Exact | Library: `LF.nongeneric_height_fdd` | The limit law is written as a sum over the i.i.d. geometric vector `(e_0, …, e_k)`. |
| 8 | Proposition 1.4 | §1.2, p. 9 | `proposition1_4` | Section; `Proofs/Proposition1_4.lean` | Corrected (hypothesis) | Proved here from the library's excursion counting (`BGW.pi_countExcursions`) | `ρ` is a law on `ℤ₊`, not on `ℕ` as printed (see D2). The equality in law is stated atom by atom over finite trees, together with `ζ < ∞` a.s. and the law of `ζ`. |
| 9 | Proposition 1.5 (i), (ii) | §1.2, p. 9 | `proposition1_5` | Section; `Proofs/Proposition1_5.lean` | Exact | Proved here, using the library's ladder-tail and survival-tail lemmas | — |
| 10 | Proposition 1.7 | §1.3, p. 9 | `proposition1_7` | Section; `Proofs/Proposition1_7.lean` | Exact | Proved here (cycle lemma), from the library's bridge/excursion counts (`BGW.cond_pi_countBridges_apply_eq_tsum`, `BGW.cond_pi_countExcursions_apply_eq_tsum`) | The paper's hypothesis `P(W_n = −1) > 0` is kept, although the proof does not use it (see D9). |
| 11 | Theorem 2.1 (Armendáriz–Loulakis, cited) | §2.1, p. 11 | `theorem2_1` | Section; `Proofs/Theorem2_1.lean` | **Corrected** | Library: `LF.IsNongenericLaw.tvDist_swapDrop_linear` | The reference law is that of the centred increment `X̄_1`, not `μ^{⊗(n−1)}` (see D1). Stated in the case `(H_θ)` that the paper uses. |
| 12 | Proposition 2.2 | §2.1, p. 11 | `proposition2_2` | Section; `Proofs/Proposition2_2.lean` | Exact | Library: `LF.IsNongenericLaw.tendsto_bridgePath` | Convergence in law in `D([0,1], ℝ)`. The limit is written as an integral over the uniform `R`. |
| 13 | Proposition 2.4 (i), (ii) | §2.1, p. 14 | `proposition2_4` | Section; `Proofs/Proposition2_4.lean` | Exact | Proved here (the largest proof module), from library total-variation and cyclic-shift lemmas (`LF.IsNongenericLaw.tendsto_tvDist_deletedIncrements`, `LF.nongeneric_uniqueMaxDegree`) and Theorem 1 (i) | — |
| 14 | Proposition 2.5 (i)–(iii) | §2.2, p. 15 | `proposition2_5` | Section; `Proofs/Proposition2_5.lean` | Exact | Proved here (deterministic combinatorics) | Holds for every finite tree. |
| 15 | Proposition 2.6 | §2.2, p. 15 | `proposition2_6` | Section; `Proofs/Proposition2_6.lean` | Exact | Library: `LF.IsNongenericLaw.tendsto_tvDist_deletedIncrements` and `LF.nongeneric_uniqueMaxDegree`; the rotation argument is proved here | Supremum over all subsets of `ℤ^{n−1}`. |
| 16 | Corollary 2.7 | §2.2, p. 16 | `corollary2_7` | Section; `Proofs/Corollary2_7.lean` | Convention | Library: `LF.nongeneric_attachedTreePrefix_tvDist`, plus Theorem 1 (i) to control the convention | `𝒯_i(τ)` is the one-vertex tree for `i > Δ(τ)` (see D3). |
| 17 | Theorem 2.9 (Jonsson–Stefánsson, Janson, cited) | §2.3, p. 17 | `theorem2_9` | Section; `Proofs/Theorem2_9.lean` | Exact | Library: `Spine.sizeConditioned_cappedCylinder_tendsto`; the π-system argument for weak convergence is proved here | "Local convergence" is made explicit as weak convergence on plane trees with degrees in `ℕ ∪ {∞}` (see D7). |
| 18 | Lemma 2.10 | §2.4, p. 18 | `lemma2_10` | Section; `Proofs/Lemma2_10.lean` | Stronger | Library: `LF.subcriticalTotalProgeny_norming_ratio` | Proved for every pair of norming sequences `B`, `B'`. The paper's `B_n = L(n) n^{1/(2∧θ)}` and `B'_n = L'(n) n^{1/(2∧θ)}` are one such pair. |
| 19 | Proposition 2.11 | §2.5, p. 21 | `proposition2_11` | Main; `Proofs/Proposition2_11.lean` | Exact | Library: `LF.nongeneric_height_moment_asymp` | `p` ranges over the reals with `p ≥ 1`, which also covers an integer reading. |
| 20 | Lemma 2.12 | §2.7, p. 22 | `lemma2_12` | Section; `Proofs/Lemma2_12.lean` | Exact | Proved here, from the library's finite-dimensional-marginal auxiliaries | The independence of `e_1` from the walk is encoded by integrating the geometric law against the law of the walk. |

The Comparator check (below) covers the main statements, which are Theorems 1–6, Corollary 1
and Proposition 2.11. The other twelve statements are built and proved in the same library, but
they are not part of the Comparator Challenge.

### What comes from random-trees-lean and what was proved here

random-trees-lean `v1.0.1` already contains, in its own encoding, the probabilistic core of most
results: the non-generic limit theorems in `BGW.LocallyFinite`, the local limit in `BGW.Spine`,
and the Skorokhod space, Gromov–Hausdorff space and random-walk tools. This repository adds the
following:

- **Paper-facing definitions and statements** (`Defs.lean`, `SectionDefs.lean`, `Statements.lean`,
  `SectionStatements.lean`). They are written close to the paper and depend on the library only
  for its data types: plane trees, `D([0,1], ℝ)`, and the extended-tree space of Theorem 2.9.
- **A bridge** (`Bridge.lean`). It proves that the paper-facing definitions agree with the
  library's: the law of `τ_n`, `Δ`, `U`, `u⋆`, `D`, `ξ_j`, `Z_j`, the heights, the norming
  sequences (`isNorming_iff_isStableAttracted`), and the fact that `(H_θ)` is equivalent to the
  library's `IsNongenericLaw`.
- **The càdlàg lemmas** (`Proofs/AttachedPath.lean`) needed to define the paths of Theorem 3 and
  Propositions 2.2 and 2.4.
- **Proofs for each result.**
  - Thin wrappers around a library theorem: Theorems 1, 2, 3, 5 and 6, Corollary 1,
    Theorem 2.1, Proposition 2.2, Lemma 2.10 and Proposition 2.11.
  - Substantial new arguments on top of library lemmas: Theorem 4 (passing from the library's
    estimate to arbitrary `λ_n`), Propositions 1.4, 1.5, 1.7 and 2.6, Corollary 2.7 and
    Theorem 2.9 (weak convergence from cylinder convergence).
  - Essentially new: Proposition 2.4 (no public library counterpart), Proposition 2.5 (pure
    combinatorics of the modified Łukasiewicz path) and Lemma 2.12 (the library proves
    Theorem 6 by another route).

## Definitions and modelling choices

These are representation choices. They do not change what the paper states, except where a later
difference says so.

- **Law of `τ_n` by its atoms.** A `GW_μ` tree is never built as a random variable. Its law is
  given by the weights `P_μ(τ = t) = ∏_{u ∈ t} μ(k_u(t))` (`gwWeight`). The law of `τ_n` is these
  weights normalized over the finitely many plane trees with `n` vertices: `condProb`,
  `condExpect` and `condLaw` in `Defs.lean`. Convergence in distribution is stated by testing
  against bounded continuous functions, or by limits of probabilities.
- **Conventions at null sizes.** If `P_μ(|τ| = n) = 0`, then `τ_n` is undefined. In that case
  `condProb`, `condExpect` and `condLaw` return `0`, the zero measure for `condLaw`. Every
  statement is a limit as `n → ∞`, and under `(H_θ)` the event `{|τ| = n}` has positive
  probability for every large `n`, so the convention never enters. For Theorem 5 the family
  includes these zero laws, which cannot change non-tightness. The conditioned walk laws of
  Propositions 1.7 and 2.2 use Mathlib's conditional measure, which is zero on a null event;
  Proposition 1.7 assumes the event is not null.
- **`Y_1` and `Y` through their Laplace transforms.** No stable density appears in the
  statements.
  - `Y_1` is any probability measure on `ℝ` with `∫ exp(−λ y) = exp(λ^{2∧θ})` for every
    `λ > 0`. This determines the law.
  - `Y` is described by `IsStableProcessLaw (2∧θ) P`. It says that `P` is a law on
    `D([0,1], ℝ)`, that `Y_0 = 0` a.s., and that the increments over every finite subdivision are
    independent with Laplace transforms `exp((t_{i+1} − t_i) λ^{2∧θ})`. The finite-dimensional
    marginals, together with the càdlàg property, determine the law on the Borel σ-algebra of the
    J1 topology.
- **Norming sequences quantified universally.** `IsNorming μ θ B` says that `B_n > 0`
  eventually and that `(k_1 + ⋯ + k_n − 𝔪 n)/B_n` converges in law to `Y_1`. The paper fixes one
  such sequence, `B_n = L(n) n^{1/(2∧θ)}`, in the proof of Theorem 1.
  - `theorem1` asserts that some slowly varying `L` makes `L(n) n^{1/(2∧θ)}` a norming sequence
    and satisfies (i)–(iii).
  - Theorem 3, Corollary 1 and Lemma 2.10 are proved for **every** norming sequence. This is
    slightly stronger than the paper, and it covers the paper's `B_n`.
  - `IsProgenyNorming` plays the same role for the total progeny in Lemma 2.10.
- **Assumption `(H_θ)`** (`HTheta`) means the following: `θ > 1`, `0 < 𝔪 < 1`, and
  `μ_n = 𝓛(n)/n^{1+θ}` for `n ≥ 1`, where `𝓛` is slowly varying (`IsSlowlyVarying`: measurable,
  nonnegative, eventually positive, and `𝓛(tx)/𝓛(x) → 1`). It is equivalent to the library's
  `IsNongenericLaw` (`Bridge.lean`).
- **Index conventions.**
  - Vertices are listed in lexicographical order, starting from `0`.
  - `u⋆(τ)` is an Ulam–Harris label with 0-based child indices.
  - `ξ_j` and `𝒯_j` use the paper's indices `1 ≤ j ≤ Δ(τ)`.
  - Vectors such as `(X̃_1, …, X̃_{n−1})` are indexed from `0` in Lean.
- **The leaf convention of Corollary 2.7.** The vector `(𝒯_1(τ), …, 𝒯_{⌊γηn⌋}(τ))` is defined
  on every tree by setting `𝒯_i(τ)` equal to the one-vertex tree when `i > Δ(τ)`
  (`attachedTree`). By Theorem 1 (i), the event `Δ(τ_n) < ⌊γηn⌋` has vanishing probability, so
  the convention does not affect the limit. The proof bounds its contribution by
  `P(Δ(τ_n) < ⌊γηn⌋) → 0`.
- **Theorem 5.** The Gromov–Hausdorff space carries its Borel σ-algebra (`ghMeasurableSpace`).
  `ln(n)^{-1} · τ_n` is the vertex set of `τ_n` with the graph distance multiplied by `ln(n)^{-1}`,
  and the factor is `1` when `n ≤ 1`.
- **Theorem 2.9.** "Local convergence in distribution" is formalized as weak convergence of the
  law of `τ_n` to the law of `T̂` (`Spine.condensationLawOfMean`). This happens in the space of
  plane trees whose degrees lie in `ℕ ∪ {∞}`, with the topology of coordinatewise convergence of
  the degrees in the one-point compactification of `ℕ`.

## Substantive differences

### D1: Theorem 2.1, reference law (corrected statement)

- **Paper:** `sup_{x ≥ εn} sup_A |μ_{n,x} ∘ T^{−1}[A × ℝ] − μ^{⊗(n−1)}[A]| → 0`.
- **Formalization:** the same statement with `ν̄^{⊗(n−1)}` in place of `μ^{⊗(n−1)}`, where `ν̄`
  is the law of the centred increment `X̄_1 = k_1 − 𝔪` (`theorem2_1`). It is stated in the form
  "for every `δ > 0`, eventually in `n`, for every `x ≥ εn` and every Borel `A`, the difference
  is at most `δ`".
- **Reason:** correction. `μ^{⊗(n−1)}` is carried by `ℤ₊^{n−1}`, while `μ_{n,x} ∘ T^{−1}` is
  carried by `(ℤ − 𝔪)^{n−1}`, which is disjoint from `ℤ^{n−1}` because `0 < 𝔪 < 1`. Taking
  `A = (ℤ − 𝔪)^{n−1}` shows that the printed supremum equals `1` for every `n ≥ 2`.
- **Classification:** error in the paper (statement), confirmed by an independent correction
  audit.
- **Mathematical effect:** correction. The paper's uses of Theorem 2.1 in Propositions 2.2 and
  2.6 rely on the corrected form, so their conclusions are unaffected. Both are proved in Lean
  as printed.
- **Paper argument checked:** not applicable, since the result is cited. The Lean proof wraps the
  library's version of the Armendáriz–Loulakis theorem for `(H_θ)` laws.
- **Manuscript action:** correction (journal p. 497).

### D2: Proposition 1.4, hypothesis "on ℕ" (corrected hypothesis)

- **Paper:** "Let ρ be a critical or subcritical probability distribution on ℕ with ρ(1) < 1."
- **Formalization:** `ρ` is a probability measure on `ℤ₊ = {0, 1, 2, …}` (Lean's `ℕ`). An
  explicit integrability hypothesis makes the mean defined, and the mean is at most `1`.
- **Reason:** correction. In the paper ℕ denotes the positive integers (Definition 1.1), and the
  only critical or subcritical law on ℕ is `δ_1`, which `ρ(1) < 1` excludes. The jump law
  `ν(k) = ρ(k+1)`, `k ≥ −1`, also requires `ρ` to live on `ℤ₊`.
- **Classification:** error in the paper (statement hypothesis; the fix is obvious), confirmed by
  the correction audit.
- **Mathematical effect:** changed hypothesis, to the intended one.
- **Paper argument checked:** not applicable, since the paper cites the proof. Lean proves the
  result from the library's excursion counting.
- **Manuscript action:** correction (journal p. 495).

### D3: Corollary 2.7, domain of `𝒯_i` (convention)

- **Paper:** `sup_A |P((𝒯_1(τ_n), …, 𝒯_{⌊γηn⌋}(τ_n)) ∈ A) − P_μ^{⊗⌊γηn⌋}(A)| → 0`. The vector is
  undefined on `{Δ(τ_n) < ⌊γηn⌋}`, which can have positive probability for a fixed `n`.
- **Formalization:** the leaf convention described above.
- **Classification:** imprecision. The correction audit classed it as an optional clarification.
- **Mathematical effect:** none in the limit.
- **Manuscript action:** a clarifying sentence is recommended.

### D4: Theorem 1 (ii) at `u = 0`

- **Paper:** the limit `exp(u^{−θ}/Γ(1−θ))` for `u ≥ 0`.
- **Formalization:** the limit for `u > 0`, together with a separate clause `P(D_n/B_n ≤ 0) → 0`.
- **Classification:** formalization choice. The audit found no error, since the paper's formula
  at `u = 0` reads as `exp(−∞) = 0`.

### D5: Norming sequences quantified universally (Theorem 3, Corollary 1, Lemma 2.10)

- **Formalization:** proved for every norming sequence instead of the one sequence fixed in the
  proof of Theorem 1, and for every pair `(B, B')` in Lemma 2.10.
- **Classification:** formalization choice. **Effect:** a stronger result. The specialization to
  the paper's sequences goes through `theorem1`.

### D6: Laws through atoms and Laplace transforms

See "Definitions and modelling choices". These choices keep the Comparator Challenge within
Mathlib, with no stable density or Galton–Watson measure on infinite trees.
**Classification:** formalization choice. **Effect:** none.

### D7: Theorem 2.9, form of local convergence and hypotheses

- **Formalization:** the topology is made explicit (see above). The statement also takes three
  hypotheses on the library's extended-real mean: it is nonzero, finite, and its real part is
  `< 1`. They are needed to form the limit law `Spine.condensationLawOfMean`.
- **Classification:** formalization choice. **Effect:** none. The three hypotheses follow from
  `(H_θ)` (`Bridge.offspringMean_ne_zero`, `Bridge.offspringMean_ne_top`,
  `Bridge.offspringMean_toReal_lt_one`), so any user can discharge them.

### D8: Proof routes and the written arguments

- **Paper:** each result has its own proof, built on the conditioned random walk and the
  Armendáriz–Loulakis theorem.
- **Formalization:** most proofs reduce to random-trees-lean theorems that formalize the same
  mathematics in the library's encoding. Propositions 2.4 and 2.5 and Lemma 2.12 are proved here
  along the paper's lines.
- **Paper argument checked:** partly. Lean verifies every statement, but it does not check the
  paper's written proofs line by line where a library theorem replaces them. The proof slips
  listed under "Corrections to the paper" were found by reading the paper, by the statement
  audits and the reviewers. Lean did not find them. A different Lean proof does not repair
  them, so they are recorded as manuscript corrections.

### D9: Proposition 1.7, unused hypothesis

The frozen statement keeps the paper's hypothesis `P(W_n = −1) > 0` as `hpos`, which the Lean
proof does not use. The identity also holds without it, because both conditional laws are then
zero measures under Mathlib's convention. This is recorded rather than changed: the statement is
faithful to the source, and it is frozen.

### Errors in cited works

No error in a work cited by the paper was recorded within the reviewed scope. The Theorem 2.1
issue (D1) lies in the paper's restatement of the cited theorem, so it is listed as an error in
the paper.

## Corrections to the paper

Every item below was confirmed by an independent correction audit: a reviewer that had not
reported the item checked it against arXiv v4 and the journal text. The main results,
Theorems 1–6 and Corollary 1, are not affected by any of them. Whether and how these corrections
are published is the author's decision. Journal pages are those of Ann. Inst. Henri Poincaré
Probab. Stat. 51(2).

**Statement-level errors (proved in corrected form in Lean):**

1. **Theorem 2.1** (§2.1; journal p. 497): the reference law must be `ν̄^{⊗(n−1)}`, the law of the
   centred increments. As printed, the supremum equals `1` (D1).
2. **Proposition 1.4** (§1.2; journal p. 495): "on ℕ" should read "on ℤ₊" (D2).

**Other confirmed errors (none changes a formalized statement):**

3. **Before Proposition 2.11 and after Theorem 4** (journal pp. 492 and 506):
   "`H(τ_n)/ln(n) → ln(1/𝔪)`" should read "`→ 1/ln(1/𝔪)`". Theorem 4's centring `ln(n)/ln(1/𝔪)`,
   as formalized, is correct.
4. **After Theorem 1, and in its proof** (journal pp. 491 and 498): "when `L = c + o(1)` one may
   choose `L` to be a constant function" fails at `θ = 2`. For `μ_k ∼ c/k^3` the variance is
   infinite and `B_n ∼ ½ √(c n ln n)`.
5. **Proof of Theorem 3** (journal p. 505): Corollary 2.7 gives the asymptotic independence of
   the sizes `ξ_1, …, ξ_{⌊γηn⌋}`, not of the partial sums `Z_j`.
6. **Proof of Theorem 5** (journal p. 507): `Bin(⌊γn/2⌋, C n^{η'})` should read
   `Bin(⌊γn/2⌋, C n^{−η'})`.
7. **Proof of Theorem 6** (journal p. 509): Remark 2.8 gives the convergence of
   `n − 1 − ζ̃_{Δ(τ_n)}(τ_n)`, not of `ζ̃_{Δ(τ_n)}(τ_n)`.
8. **Proof of Corollary 2.7** (journal p. 501): the increment cutoff `⌊γ(η+ε)n⌋` should be
   `⌊(η+ε)n⌋`.
9. **Theorem 2** (journal p. 491): it announces "three convergences" but states two. The proof
   heading "(ii) and (iii)" in §2.3 should read "(ii)".
10. **Before Theorem 2** (journal p. 491): in the definition of `U(τ)`, "the first vertex of
    `t_n`" should read "of `τ`".

**Imprecision (clarification recommended):** the domain of `𝒯_i` in Corollary 2.7 (D3).

## Verification and assumptions

All items concern development revision `e00e5fe` and were carried out in December 2026. Their
outputs are kept in the project's records, which are not part of the repository. No build was run
for this report.

- **Checked revision:** `e00e5fe`, with Lean `v4.35.0`, Mathlib `56a0058…` and random-trees-lean
  `v1.0.1` (`3fe0ebb…`), pinned in `lake-manifest.json`. **passed**
- **Build:** `lake build Challenge Solution` passed. The whole library (`NongenericBGWTrees`,
  which imports both statement modules and the bridge) was built by the freeze checks.
  Remaining warnings: the deliberate `sorry`s of `Challenge.lean`, and one linter warning in the
  frozen file `Defs.lean` (`ghMeasurableSpace`, a semireducible definition of class type).
  **passed**
- **Axioms:** Comparator reports that only `propext`, `Quot.sound` and `Classical.choice` occur
  in the axiom closure of the eight compared theorems. The freeze checks with axiom inspection
  passed for all 20 statements and the càdlàg construction lemma, with the same three standard
  axioms and no `sorryAx`. The verbatim `#print axioms` output is not reproduced here. **passed**
- **Semantic dependencies:** the main statements rest on `HTheta`, `IsSlowlyVarying`,
  `offspringMean`, `gwWeight`, `sizeProb`, `sizeGeProb`, `condProb`, `condExpect`, `condLaw`,
  `maxDegree`, `firstMaxIndex`, `uStar`, `secondMaxDegree`, `subtreeAt`, `childSubtreeSize`,
  `childSubtreeSum`, `maxChildSubtreeSize`, `heightAt`, `height`, `IsNorming`,
  `IsStableProcessLaw`, `attachedPath`, `ghMeasurableSpace`, `scaledTreeGH` and `logScale`
  (`Defs.lean`), and on the library's `PlaneTree`, `Skorokhod.D` and the Gromov–Hausdorff
  space. The section statements also rest on `SectionDefs.lean` and on
  `Spine.condensationLawOfMean`. The conventions that differ from the paper are listed under
  "Definitions and modelling choices".
- **Statement preservation:**
  - *Approval:* **provisional, pending the author's ratification.** In December 2026, all 20
    statements were approved by two separate AI reviewers working blind: GPT-6.2 Astra (OpenAI)
    and Gemini Carbon High (Google). Each was given only the paper's TeX, the elaborated Lean
    statements and the printed definitions, with no docstrings, audits or coordinator
    conclusions. The approvals were given under the author's delegation; for the eight main
    statements, the author asked explicitly for Astra's review.
    - Main statements: Astra approved seven in a first round, and Theorem 5 in a second round
      once the binder type of `condLaw` was shown. Carbon approved all eight.
    - The twelve section statements: both reviewers approved them.
    - The corrected Theorem 2.1 and the Corollary 2.7 convention are flagged for the author's
      ratification in particular.
    - The author has not yet ratified any statement. Publication waits for this ratification.
  - *Freeze:* there are two freeze records.
    - Record 1, SHA-256 `027b572b6af959db27f2b8dbb9d74ff1239dc1811edbebb2ca50615bf904b31c`, taken
      at a clean tree, freezes the eight main statements and the càdlàg construction lemma, with
      48 declarations frozen in total.
    - Record 2, SHA-256 `78bef401d9e582f4ddf61449764c01ba17a7a6156a81c2599f7e4f0eb1f4b2f6`,
      freezes `SectionDefs.lean` in full and the twelve section statements, with 66 declarations
      frozen in total. Its tree was not clean only because of one untracked draft file outside
      the frozen set.
    - After the proofs were filled in, both freeze checks passed with axiom inspection.
  - *Replay by outsiders:* the freeze records are not in the repository, so outsiders cannot
    currently replay these checks. **passed (internal)**
- **Source-fidelity review:**
  - Main statements: an audit by a Claude Sonnet model found all eight faithful. Eight blind
    read-backs, one fresh reviewer per statement, restated the intended mathematics and found no
    vacuous hypothesis. Two second-family audits by GPT-6.2 Astra found the statements faithful
    after three fixes to the definitions: measurability and positivity in `IsSlowlyVarying`, the
    documentation of `subtreeAt`, and parentheses in `IsNorming`.
  - Section statements: a Claude Sonnet audit found all twelve faithful. It confirmed the
    Theorem 2.1 correction, and it checked Proposition 2.5 exhaustively on all 65 plane trees
    with at most 6 vertices. No separate read-backs were made for the section statements.
  - Proofs: every proof was re-audited by a model of a different family from its author: Claude
    Sonnet re-audits of the Kimi-written proofs, including the bridge. All twenty were found
    sound.
  - **passed**
- **Comparator:** run locally; this is **not an official Palomar report**.
  - Configuration `comparator.json` (SHA-256
    `8c25bf1c39f28b5f10c80be28d85c337b31b07c0536b302e5d119b68da7d384b`).
  - Compared theorems: `theorem1` through `theorem6`, `corollary1` and `proposition2_11`.
  - Holes: the construction holes of the Challenge, namely `isCadlag_attachedPathFun`, the
    extracted `_proof_N` lemmas, and the J1 metric `BGW.Skorokhod.instMetricSpace` as a
    definition hole constrained by the compared `BGW.Skorokhod.dist_eq_j1Dist`.
  - Permitted axioms: `propext`, `Quot.sound` and `Classical.choice`. NanoDa enabled.
  - `Challenge.lean` (591 lines, Mathlib imports only) has SHA-256
    `2c6fb9b364f950500b398e48f85b61a2e8047960fe5bb48e006287e53abf76cb`.
  - Export hashes: Challenge `f763c8ac3ad8ca1c3b3c174166ba3d434bcbe0c57285421d068414f765564e22`,
    Solution `e64210edbd0b525b529803d4e7c6fcf5f80aa2aa441bb212bf25d9ee60eccb75`.
  - Outcome: statements and reachable constants match; only permitted axioms occur.
  - An earlier run was voided because sources changed during it, and it was superseded by this
    one.
  - The twelve section results are outside the Challenge.
  - **passed (local)**
- **Kernel replay:** `leanchecker` (from the export) and NanoDa ran on the Solution export with no
  error output. **passed**. Full Palomar verification: **not run**.

Building and kernel checking show that the Lean statements are proved from the listed axioms.
They do not show that the statements say what the paper says, and a Challenge and a Solution can
share a misreading of the paper. That is why the statement audits, the blind approvals and the
author's pending ratification matter.

## How the formalization was produced

**Human decisions.** Igor Kortchemski, the paper's author, made the following decisions: the
scope (numbered results, cited Theorems 2.1 and 2.9 included, Remarks excluded); the use of
random-trees-lean `v1.0.1`; the rule that a statement false as printed is proved in corrected
form and reported as a correction; the publication target; and the delegation of statement
approval to two blind reviewers, subject to his ratification.

**AI assistance, by role:**

- *Coordination, statement drafting and integration:* Claude Opus 5.5 (Anthropic), in Claude
  Code. It also made the library coverage map, with a Claude subagent.
- *Lean proofs:* Kimi K3.1 Pro (Moonshot AI), at high reasoning effort. It wrote all twenty
  proofs, the bridge and the càdlàg lemmas.
- *Comparator Challenge:* a Claude Opus worker, at extra-high effort.
- *Statement audits, read-backs, proof re-audits and the correction audit:* Claude Sonnet
  subagents.
- *Second-family statement audits and blind approvals:* GPT-6.2 Astra (OpenAI), at high
  reasoning effort, and Gemini Carbon High (Google).
- *This report:* Claude Opus 5.5.

No transcripts are included.

## Unresolved coverage or correspondence obligations

No coverage obligation remains: all 20 in-scope results are proved. What remains open:

1. **The author's ratification** of the 20 provisionally approved statements, in particular the
   corrected Theorem 2.1 and the Corollary 2.7 convention. Until then the approval status is
   provisional.
2. **The release revision.** The repository, its commit and the Comparator run on that commit are
   still to be fixed. Any change to sources, dependencies or configuration after `e00e5fe`
   requires the affected checks to be run again.
3. **Comparator scope.** The twelve section results are not in the Challenge, so for them
   statement preservation rests on freeze record 2 and the audits.
4. **The written proofs.** Where a library theorem replaces the paper's argument (D8), the
   written proof is not checked by Lean. The confirmed proof slips are listed under "Corrections
   to the paper".
5. **Official Palomar verification:** not run.
