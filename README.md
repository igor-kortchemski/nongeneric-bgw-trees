# Limit theorems for conditioned non-generic Galton–Watson trees

[![CI](https://github.com/igor-kortchemski/nongeneric-bgw-trees/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/igor-kortchemski/nongeneric-bgw-trees/actions/workflows/lean_action_ci.yml?query=branch%3Amain)

December 2026: a local run of the Comparator tools (statement comparison, axiom check,
`leanchecker` and NanoDa replay) passed on the development revision from which this repository
was exported; it has not been rerun on this repository, and the official Palomar preflight has not
been run. The CI badge above shows the build of the current `main`.

Lean 4 formalization of *Limit theorems for conditioned non-generic Galton–Watson trees* by Igor
Kortchemski ([arXiv:1205.3145v4](https://arxiv.org/abs/1205.3145v4)), published in *Ann. Inst.
Henri Poincaré Probab. Stat.* 51(2) (2015), 489–511,
[doi:10.1214/13-AIHP580](https://doi.org/10.1214/13-AIHP580), with the same numbering. **All 20
numbered theorems, propositions, corollaries and lemmas of the paper are proved, including the
cited Theorems 2.1 and 2.9; Theorem 2.1 and the hypothesis of Proposition 1.4 are proved in
corrected form, and Corollary 2.7 with an explicit convention. The proofs use only the axioms
`propext`, `Classical.choice` and `Quot.sound`, with no `sorry` outside the Challenge.**
Links: [statements](NongenericBGWTrees/Statements.lean) ·
[correspondence record](FORMALIZATION_REPORT.md) · [verification](#verify).

## Main results

The offspring law $\mu$ satisfies $(H_\theta)$: $\theta>1$, its mean $\mathfrak m$ lies in
$(0,1)$, and $\mu_n=\mathcal L(n)/n^{1+\theta}$ for $n\ge1$ with $\mathcal L$ slowly varying. Let
$\tau_n$ be a Galton–Watson tree with offspring law $\mu$ conditioned to have $n$ vertices, and
$\gamma=1-\mathfrak m$. The paper shows that $\tau_n$ condenses: one vertex $u_\star(\tau_n)$ has
about $\gamma n$ children, and it describes the fluctuations of this degree, the subtrees grafted
on that vertex, and the height of $\tau_n$, of order $\ln n$. Here $Y$ is the spectrally positive
Lévy process with $E[e^{-\lambda Y_t}]=e^{t\lambda^{2\wedge\theta}}$, and $B_n$ a norming sequence.

| Paper | Lean | Statement |
| --- | --- | --- |
| Theorem 1 | [`theorem1`](NongenericBGWTrees/Statements.lean#L43) | for some slowly varying $L$ and $B_n=L(n)n^{1/(2\wedge\theta)}$: $\Delta(\tau_n)/(\gamma n)\to1$ in probability; the second largest degree over $B_n$ tends to $0$ if $\theta\ge2$ and has a Fréchet limit if $\theta<2$; $(\Delta(\tau_n)-\gamma n)/B_n\to-Y_1$ in distribution |
| Theorem 2 | [`theorem2`](NongenericBGWTrees/Statements.lean#L69) | $P(U(\tau_n)=i)\to\gamma\,P_\mu(\zeta(\tau)\ge i+1)$ and $P(\lvert u_\star(\tau_n)\rvert=i)\to(1-\mathfrak m)\mathfrak m^i$ |
| Theorem 3 | [`theorem3`](NongenericBGWTrees/Statements.lean#L81) | for every norming sequence, $\big((Z_{\lfloor\Delta(\tau_n)t\rfloor}(\tau_n)-\Delta(\tau_n)t/\gamma)/B_n\big)_{t\in[0,1]}\to(Y_t/\gamma)_{t\in[0,1]}$ in distribution in $D([0,1],\mathbb R)$ |
| Corollary 1 | [`corollary1`](NongenericBGWTrees/Statements.lean#L93) | for every norming sequence, $\max_i\xi_i(\tau_n)/B_n\to0$ in probability if $\theta\ge2$, and $P(\max_i\xi_i(\tau_n)/B_n\le u)\to\exp(u^{-\theta}/(\gamma^\theta\Gamma(1-\theta)))$ if $\theta<2$ |
| Theorem 4 | [`theorem4`](NongenericBGWTrees/Statements.lean#L103) | $P(\lvert H(\tau_n)-\ln n/\ln(1/\mathfrak m)\rvert\le\lambda_n)\to1$ for every $\lambda_n\to\infty$ |
| Theorem 5 | [`theorem5`](NongenericBGWTrees/Statements.lean#L112) | $(\tau_n/\ln n)_{n\ge1}$ is not tight for the Gromov–Hausdorff topology |
| Theorem 6 | [`theorem6`](NongenericBGWTrees/Statements.lean#L121) | $(H_{\lfloor nt_1\rfloor}(\tau_n),\dots,H_{\lfloor nt_k\rfloor}(\tau_n))\to(1+e_0+e_1,\dots,1+e_0+e_k)$, with $e_i$ i.i.d. and $P(e_0=i)=(1-\mathfrak m)\mathfrak m^i$ |
| Proposition 2.11 | [`proposition2_11`](NongenericBGWTrees/Statements.lean#L131) | $E[H(\tau_n)^p]\sim(\ln n/\ln(1/\mathfrak m))^p$ for every real $p\ge1$ |
| Theorem 2.1, corrected | [`theorem2_1`](NongenericBGWTrees/SectionStatements.lean#L81) | (Armendáriz–Loulakis) given a large sum, the centred increments without the largest one are close in total variation to i.i.d. centred increments |
| Theorem 2.9 | [`theorem2_9`](NongenericBGWTrees/SectionStatements.lean#L153) | (Jonsson–Stefánsson, Janson) $\tau_n$ converges locally in distribution to the condensation tree $\widehat T$ |

Theorem 2.1 is false as printed: its reference law $\mu^{\otimes(n-1)}$ lives on a lattice
disjoint from that of the centred increments, so the printed supremum equals $1$; it is proved
with the law of the centred increment $k-\mathfrak m$. In Proposition 1.4 the law $\rho$ lives on
$\mathbb Z_+$, not on $\mathbb N=\{1,2,\dots\}$ as printed. In Corollary 2.7 the $i$-th grafted
subtree, undefined when $i>\Delta(\tau)$, is the one-vertex tree; this event has vanishing
probability. Theorems 1–6 and Corollary 1 hold as printed; Theorem 3, Corollary 1 and Lemma 2.10
are proved for every norming sequence. The paper's other corrections, none of which changes a
formalized statement, are listed in the report's
[Corrections to the paper](FORMALIZATION_REPORT.md#corrections-to-the-paper). The remarks and
Section 3 are not formalized. The [correspondence record](FORMALIZATION_REPORT.md) maps all 20
results to Lean and lists the encodings, proof-route differences and steps of the paper not
checked in Lean.

## Where to start

- [Challenge.lean](Challenge.lean): Theorems 1–6, Corollary 1 and Proposition 2.11 with every
  definition they reach (Skorokhod space, plane trees and their graph distance, Galton–Watson
  weights, the law of $\tau_n$, $(H_\theta)$), importing only Mathlib. Its `sorry`s are deliberate
  holes, filled by [Solution.lean](Solution.lean): the eight statements, construction facts used
  inside definitions, and the J1 metric instance, which a compared theorem fixes by its distance.
- [Statements.lean](NongenericBGWTrees/Statements.lean) and
  [SectionStatements.lean](NongenericBGWTrees/SectionStatements.lean): the main results and the
  twelve results of Sections 1 and 2, with the definitions of
  [Defs.lean](NongenericBGWTrees/Defs.lean) and [SectionDefs.lean](NongenericBGWTrees/SectionDefs.lean).
- [Bridge.lean](NongenericBGWTrees/Bridge.lean): the paper-facing definitions agree with the
  library's.
- [Proofs/](NongenericBGWTrees/Proofs): one module per result (`Theorem1.lean`,
  `Proposition2_4.lean`, …).
- [random-trees-lean](https://github.com/igor-kortchemski/random-trees-lean) (v1.0.1, a Lake
  dependency): plane trees, Skorokhod and Gromov–Hausdorff spaces, random walks, and the
  non-generic limit theorems in its own encoding.

## Verify

The project pins Lean `v4.35.0`, Mathlib `v4.35.0` (commit `56a005855ea17e0b0958f73ec801ae140b0a1679`)
and random-trees-lean `v1.0.1` (commit `3fe0ebb65a83f140bcdc288df6a00d659476cba3`); all
dependencies are locked in [lake-manifest.json](lake-manifest.json). Install Lean with the
[official guide](https://leanprover-community.github.io/install/project.html), then run:

```bash
git clone https://github.com/igor-kortchemski/nongeneric-bgw-trees.git
cd nongeneric-bgw-trees
lake exe cache get
lake build NongenericBGWTrees Solution
```

Do not run `lake update`. The build reports one linter warning, in `Defs.lean`
(`ghMeasurableSpace`, a semireducible definition of class type). To print the axioms of the main
results (each should list only `propext`, `Classical.choice` and `Quot.sound`):

```bash
{ echo 'import NongenericBGWTrees'
  printf '#print axioms NongenericBGWTrees.%s\n' theorem1 theorem2 theorem3 corollary1 \
    theorem4 theorem5 theorem6 proposition2_11; } > ../axioms.lean
lake env lean ../axioms.lean
```

To compare the Challenge with the Solution, run `python3 -I scripts/local_compare.py ../compare-out`
from the clone. The output folder (a relative path is taken from the current directory) must lie
outside the checkout and be new or empty. The script builds `Challenge` and `Solution`, exports
both with the toolchain's `leanexport`, checks that the declarations of
[comparator.json](comparator.json) match and use only the permitted axioms, replays the Solution
in `leanchecker` and NanoDa, and writes logs and `result.json` there. It runs without the Linux
sandbox of `lake comparator` and is not an official Palomar report. The
[CI workflow](.github/workflows/lean_action_ci.yml) runs the build above, elaborates the
Challenge and checks the axioms of the 20 declarations that state the numbered results; it does
not run Comparator. To browse the code, open the cloned folder in VS Code with the Lean 4
extension.

## How it was made

The formalization was produced with AI assistance under the direction of Igor Kortchemski, the
author of the paper, who set the scope and the rule that a statement false as printed is proved
in corrected form. Claude Code with Claude Opus 5.5 coordinated, drafted the statements and
integrated the work; Kimi K3.1 Pro wrote the proofs; a Claude Opus worker wrote the Challenge;
Claude Sonnet agents audited the statements, read them back blind and re-audited the proofs.
GPT-6.2 Astra and Gemini Carbon High, working blind from the paper's source and the elaborated
statements, reviewed all twenty statements; the author's ratification of the statements is
pending. Every proof was re-audited by a reviewer from a different model family than its author.
The Lean kernel checks the proofs; no human line-by-line review of the proofs is claimed.

## License and citation

The Lean code is licensed under [Apache-2.0](LICENSE). The license does not cover the paper,
which is not redistributed here. Maintainer: Igor Kortchemski. To cite the mathematics, cite the
paper; to cite this formalization, see [CITATION.cff](CITATION.cff) and give the commit used.
Report problems or propose changes through the
[issue tracker](https://github.com/igor-kortchemski/nongeneric-bgw-trees/issues) or a pull
request, keeping the pinned versions and the statements unchanged.
