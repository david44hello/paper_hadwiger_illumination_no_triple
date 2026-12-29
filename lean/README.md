<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

All main theorems of the paper are proved using only Lean's three standard axioms, with no external results assumed.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Lean's kernel checked the proofs. | Passed |
| nanoda | An independent kernel checked the exported proofs of all 13 main theorems. | Passed |
| Comparator | The proved theorems match the Lean statements selected for comparison. | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_hadwiger_illumination_no_triple/
<!-- LIVE-LINKS-END -->

Theorem numbers as in version 2 of the paper.

# Hadwiger's (1957) Illumination Conjecture Holds for Polytopes Where No Direction Illuminates Three Vertices

Dave Goel · [Version 2 of the paper](https://doi.org/10.5281/zenodo.25725662)

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_hadwiger_illumination_no_triple).

**Unconditional proofs.** All 13 numbered theorems, propositions, and corollaries of version 2 of the paper are proved unconditionally in Lean 4 using only Lean's three standard axioms, with no external hypotheses, no custom axioms, no unverified computations, and no third-party Lean libraries beyond Mathlib.

## Read the statements

[Definitions](HadwigerNoTriple/Defs.lean) · [Main statements](HadwigerNoTriple/Paper/Statements.lean) · [Comparison statements](RegistryChallenge.lean) · [Claim map](CLAIM_MAP.tsv) · [Proof guide](WHAT_TO_READ.md) · [Axiom probe](PrintAxioms.lean)

All 13 compared results live in `HadwigerNoTriple.Paper`:

- **Theorem 1.1** (`theorem_1_1`): For any convex body `K ⊆ ℝ^d` (`d ≥ 1`) and `X ⊆ ∂K` with no direction illuminating three distinct points of `X`, `X` is finite, `m(X) ≤ V(X) ≤ 2^d`, if `X ⊆ ext(K)` then `m(X) = V(X)` if and only if no two points of `X` share a light, and `m(X) = 2^d` if and only if `K` is a parallelotope and `ext(K) ⊆ X`.
- **Corollary 1.2** (`corollary_1_2`): Every `d`-dimensional convex polytope (`d ≥ 1`) with no direction illuminating three distinct vertices satisfies `I(K) ≤ 2^d`, with equality if and only if `K` is a parallelotope.
- **Theorem 1.3** (`theorem_1_3`): For `d ≥ 3`, every convex body `K ⊆ ℝ^d` containing `2^d - 1` pairwise antipodal points satisfies `I(K) = 2^d` if `K` is a parallelotope and `I(K) = 2^d - 1` otherwise.
- **Corollary 1.4** (`corollary_1_4`): For `d ≥ 3` and any convex body `K ⊆ ℝ^d` that is not a parallelotope, every set of at most `2^d + 2` boundary points can be illuminated by at most `2^d - 1` directions.
- **Theorem 1.5** (`theorem_1_5`): Every full-dimensional vertex-generated polytope `P ⊆ ℝ^d` (`d ≥ 1`, `P + vert(P) = 2P`) with one vertex admitting no common light with any other vertex is a parallelotope. The required face-inheritance property for faces through that vertex is proved directly in Lean.
- **Theorem 1.6** (`theorem_1_6`): For a convex body `K ⊆ ℝ^d` (`d ≥ 1`) and `X ⊆ ∂K` with no lit triple, `m(X) ≤ V_μ(X)` for every Borel probability measure `μ` with `μ(int K) = 1`; if `X ⊆ ext(K)` has a compatible pair then `V_μ(X) ≥ m(X) + δ` for a constant `δ > 0` independent of `μ`; if no two points of `X` are compatible then `V_μ(X) = m(X) = card(X)`.
- **Theorem 1.7** (`theorem_1_7`): For a fixed finite set `S` of boundary points of a convex body `K₂ ⊆ ℝ^{d₂}` (`d₂ ≥ 1`), laminarity of the maximal-lit-set collections `{J(s) : s ∈ S}` is equivalent to product deletion reductions for every `Y ⊆ X × S` over all convex bodies `K₁ ⊆ ℝ^{d₁}` (`d₁ ≥ 1`) and finite boundary sets `X ⊆ ∂K₁` with no lit triple, to the reduction of every `Y ⊆ exampleSet6 × S` in `exampleBody6 × K₂`, and to the reduction of every `Y ⊆ exampleSet8 × S` in `exampleBody8 × K₂`; for no-lit-triple `S` it is equivalent to the compatibility graph being a disjoint union of stars and isolated vertices. The theorem also states that both test bodies are convex bodies, that the 6 and 8 points are extreme boundary points, that the six have no lit triple, and that the compatibility graph of the eight is triangle-free.
- **Theorem 1.8** (`theorem_1_8`): The uniform measure comparison `(1.1)` holds for any convex body `B ⊆ ℝ^d` (`d ≥ 1`) and finite boundary set `Y ⊆ ∂B` that admits a reduction. For finite boundary sets `X ⊆ ∂K₁` and `S ⊆ ∂K₂` of convex bodies `K₁ ⊆ ℝ^{d₁}` and `K₂ ⊆ ℝ^{d₂}` (`d₁, d₂ ≥ 1`), where `X` has no lit triple, it holds in `K₁ × K₂` for every `Y ⊆ X × S` if `{J(s)}` is laminar, and for every `Y ⊆ X × S` with `m(Y) ≤ 4` or at most 8 points if the compatibility graph of `S` is the four-vertex path `P_4`.
- **Proposition 12.1** (`proposition_12_1`): For a `d`-simplex `K ⊆ ℝ^d` (`d ≥ 1`) and any finite nonempty `X ⊆ K`, `m_K(X) · vol(K) ≤ vol(K + X)`.
- **Proposition 14.1** (`proposition_14_1`): For a convex body `K ⊆ ℝ^d` (`d ≥ 1`), finite `S ⊆ ext(K)` with no lit triple and a compatible pair, and nonempty connected `C ⊆ int K`, there is a nonempty relatively open `W ⊆ C` depending only on `K, C, S` such that `V_μ(S) ≥ m(S) + 2^{-card(S)} μ(W)` for every interior Borel probability measure `μ` with `int K ∩ supp μ = C`.
- **Corollary 16.1** (`corollary_16_1`): In a nonempty finite product of convex bodies `∏ K_i` (`K_i ⊆ ℝ^{d_i}`, `d_i ≥ 1`), for finite `Y ⊆ ∏ ext(K_i)` with no-lit-triple coordinate projections, if `Y` has a compatible pair then there exists `δ > 0` depending only on the bodies and `Y` such that for all nonempty sets `S_i ⊆ ext(K_i)` with no lit triple and `Y ⊆ ∏ S_i`, and all Borel probability measures `μ^{(i)}` with `μ^{(i)}(int K_i) = 1` where all but at most one factor admit random matchings on `S_i` matching pairwise common masses and all but at most one (possibly different) factor have a.e. equal positive translate densities on `S_i`, `V_{⊗ μ^{(i)}}(Y) ≥ m(Y) + δ`; if `Y` is pairwise antipodal then `V_{⊗ μ^{(i)}}(Y) = m(Y)` for every tuple of interior Borel probability measures `μ^{(i)}`.
- **Theorem 17.1** (`theorem_17_1`): For a convex body `K₂ ⊆ ℝ^{d₂}` (`d₂ ≥ 1`) and a finite boundary set `S ⊆ ∂K₂` with compatibility graph `P_4`, the least size of `Y ⊆ X × S` without a reduction, over all convex bodies `K₁ ⊆ ℝ^{d₁}` (`d₁ ≥ 1`) and finite boundary sets `X ⊆ ∂K₁`, is 7 when `X` has no lit triple and 9 when the compatibility graph of `X` is triangle-free.
- **Theorem 17.2** (`theorem_17_2`): For a convex body `K ⊆ ℝ^d` (`d ≥ 1`), finite `Y ⊆ ∂K`, and `Q ⊆ Y` with `card(Q) < m(Y)`, every interior Borel probability measure `μ` satisfies `V_μ(Y) ≥ V_μ(Q) + 1`, and if some linear functional attains its maximum on `Y` at two or more points and at no point of `Q` then `V_μ(Y) ≥ V_μ(Q) + 1 + γ` for a constant `γ > 0` independent of `μ`.

## How to verify

Install Lean 4 via `elan` (the package pins Lean `v4.37.1` and Mathlib `v4.37.1` in `lean-toolchain` and `lake-manifest.json`). From this `lean/` directory, run:

```sh
lake exe cache get
scripts/check.sh
lake env lean PrintAxioms.lean
```

Expected final output of `scripts/check.sh`:

```text
PASS Build, source scan and mapped declaration audit.
```

To compare the proved declarations against `RegistryChallenge.lean` with `lake comparator` (including bundled `nanoda`):

```sh
export PATH="$(lean --print-prefix)/bin:$PATH"
lake comparator
```

Expected final line: `Your solution is okay!`

Copyright (C) Dave Goel 2026–now. All rights reserved. See [LICENSE](../LICENSE).
