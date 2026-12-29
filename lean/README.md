<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

All main theorems of the paper are proved using only Lean's three standard axioms, with no external results assumed.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Lean checked all fifteen proofs with zero open goals and only Lean's three standard axioms. | passed |
| nanoda | An independent proof checker verified the exported proofs. | passed |
| Comparator | The theorems that are proved are exactly the ones we state in `RegistryChallenge.lean`. | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_hadwiger_three_antipodal_classes/
<!-- LIVE-LINKS-END -->

Theorem numbers as in version 1 of the paper.

# Polytopes Whose Vertices Split into Three Antipodal Sets Satisfy Hadwiger's (1957) Illumination Conjecture

Dave Goel · [Paper, version 1](https://doi.org/10.5281/zenodo.25725073) · [Reading guide](WHAT_TO_READ.md) · [Claim map](CLAIM_MAP.tsv)

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_hadwiger_three_antipodal_classes).

## What is proved

All nine numbered theorems and both corollaries of version 1 of the paper (fourteen declarations for the numbered results, and a fifteenth for the volume chain of the abstract, all in `HadwigerThreeClasses.Paper`) are proved unconditionally from Mathlib using only Lean's three standard axioms, with no cited theorems assumed, no numerical checks, and no custom axioms.

Throughout, `d ≥ 1`, `K ⊆ ℝ^d` is a convex body (polytopes are `d`-dimensional), `X ⊆ ∂K` is finite, and `Q ⊆ X`.

| Paper result | Lean declaration | Proof status |
| --- | --- | --- |
| Theorem 1.1 (`body`) | `HadwigerThreeClasses.Paper.theorem_1_1` | **Proved.** For finite `X ⊆ ∂K` with 3-colorable compatibility graph, `m(X) ≤ 2^d`, with equality iff `K` is a parallelotope and `X` contains all extreme points of `K`. |
| Corollary 1.2 (`cor:polytopes`) | `HadwigerThreeClasses.Paper.corollary_1_2` | **Proved.** For a `d`-dimensional convex polytope `K` whose vertex set `V` is 3-colorable, `I(K) ≤ 2^d`, with equality iff `K` is a parallelotope. |
| Theorem 1.3 (`measure`) | `HadwigerThreeClasses.Paper.theorem_1_3` | **Proved.** For 3-colorable `X ⊆ ∂K` and any Borel probability measure `μ` with `μ(int K) = 1`, `V_μ(X) ≥ m(X)`, and `V_μ(X) ≥ m(X) + μ(E)/2` for the simultaneous exclusivity set `E` of any compatible pair `u, v ∈ X`. |
| Abstract & Section 1 chain | `HadwigerThreeClasses.Paper.theorem_1_3_volume` | **Proved.** For 3-colorable `X ⊆ ∂K`, `m(X) ≤ V(X) ≤ 2^d`. |
| Theorem 1.4 (`list`) | `HadwigerThreeClasses.Paper.theorem_1_4` | **Proved.** For `Q ⊆ X` with bipartite missed set `W(t)` for all `t ∈ int K` and any Borel probability measure `μ` with `μ(int K) = 1`, `m(W(·))` is `μ`-integrable and `m(X) - #Q ≤ ∫ m(W(t)) dμ(t) ≤ V_μ(X) - V_μ(Q)`. |
| Theorem 1.5 (`four`, measure) | `HadwigerThreeClasses.Paper.theorem_1_5_measure` | **Proved.** Under a disjoint partition `X = Q ⊔ T ⊔ R` (`T` pairwise antipodal, `R` bipartite), valid chosen max-one supporting slacks `F`, margin condition `(1.2)`, and any Borel probability measure `μ` with `μ(int K) = 1`, `V_μ(X) - V_μ(Q) ≥ m(X) - #Q`; and when `Q` is also pairwise antipodal, `V_μ(X) ≥ m(X)` and `V_μ(X) ≥ m(X) + μ(E)/2` for every compatible pair `u, v ∈ R`. |
| Theorem 1.5 (`four`, rigidity) | `HadwigerThreeClasses.Paper.theorem_1_5_rigidity` | **Proved.** Fix valid chosen max-one supporting slacks `F` on `X`. If for every compatible pair `u, v ∈ X` there is a disjoint partition `X = Q ⊔ T ⊔ R` with `Q` and `T` both pairwise antipodal, `R` bipartite and containing `u, v`, and margin condition `(1.2)` for `F`, then `m(X) ≤ 2^d`, with the same parallelotope equality case as Theorem 1.1. |
| Theorem 1.6 (`binary`) | `HadwigerThreeClasses.Paper.theorem_1_6` | **Proved.** If a sufficient family of supporting slacks for `X` takes at most two values each on `X`, then `m(X) ≤ V(X)`, with equality iff `X` is pairwise antipodal in `K`. |
| Theorem 1.7 (`order`) & Eq. (1.4) | `HadwigerThreeClasses.Paper.theorem_1_7` | **Proved.** For `Q ⊆ X`, under either order condition (1) or (2) on a sufficient slack family for `X \ Q`, `V(X) ≥ V(Q) + max(0, m(X) - #Q)`; and for `Q = ∅` with `X` nonempty, `m(X) = V(X)` iff `P = vert(conv X)` is pairwise antipodal and `K + P = K + X`. |
| Corollary 1.8 (`threelevel`, part 1) | `HadwigerThreeClasses.Paper.corollary_1_8_comparable` | **Proved.** For a `d`-dimensional 3-level polytope `K`, vertex subset `X`, and `Q ⊆ X`, comparability of closed compatibility neighborhoods along every compatibility edge in `X \ Q` implies `V(X) ≥ V(Q) + max(0, m(X) - #Q)`. |
| Corollary 1.8 (`threelevel`, part 2) | `HadwigerThreeClasses.Paper.corollary_1_8_cliques` | **Proved.** For a `d`-dimensional 3-level polytope `K`, vertex subset `X`, and pairwise antipodal `Q ⊆ X`, if the compatibility graph on `X \ Q` is a disjoint union of cliques, then `m(X) ≤ V(X)`. |
| Theorem 1.9 (`levels`, part 1) | `HadwigerThreeClasses.Paper.theorem_1_9_balanced` | **Proved.** If `m(X) ≥ 3` and `U` is a balanced collection of unit outward normals at targets in `X` each taking at most three values on `X`, then `V(X) ≥ 3`. |
| Theorem 1.9 (`levels`, part 2) | `HadwigerThreeClasses.Paper.theorem_1_9_fourlevel` | **Proved.** For every `d`-dimensional 4-level polytope `K` and vertex subset `X` with `m(X) ≥ 3`, `V(X) ≥ 3`. |
| Theorem 6.1 (`deficit`) | `HadwigerThreeClasses.Paper.theorem_6_1` | **Proved.** For `Q ⊆ X` with `R = X \ Q` nonempty, under valid compact inward-normal families `D` and forbidden incompatible pairs `𝒩` on `R` with no opposite preferences at any common light, `V(X) ≥ V(Q) + max(0, m(X) - #Q)`, and for `Q = ∅` equality holds iff `P = vert(conv X)` is pairwise antipodal and `K + P = K + X`. |
| Theorem 9.1 (`multi`) | `HadwigerThreeClasses.Paper.theorem_9_1` | **Proved.** For nonempty `Q ⊆ X` with `m(X) ≥ #Q + 2`, if the minimal-tuple witness graph on `W(t)` is connected for every `t ∈ int K`, then `V(X) ≥ V(Q) + 2`. |

## Assumptions

None. No external theorem, custom Lean axiom, or computer check is assumed. Every theorem in the table above is proved directly from Mathlib `v4.37.1` using only Lean's three standard axioms.

## How to verify

Install Lean `v4.37.1` (via `elan`) and run from this `lean/` directory:

```sh
./scripts/check.sh
```

Expected final line:

```text
PASS Build, source scan and mapped declaration audit.
```

`RegistryChallenge.lean` contains the self-contained definitions and the fifteen compared statements (its fifteen open proof bodies are intentional comparison targets). `RegistrySolution.lean` imports the proved theorems, which have zero open proof bodies. To run Lake Comparator against `comparator.json`:

```sh
lake --no-cache comparator
```

Expected final line: `Your solution is okay!`.

## Rights

Copyright (C) Dave Goel 2026–now. All rights reserved. See `LICENSE`.
