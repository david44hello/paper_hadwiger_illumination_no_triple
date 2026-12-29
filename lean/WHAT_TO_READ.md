# Guide to the Hadwiger No-Triple Illumination Proof

The [13 main statements](HadwigerNoTriple/Paper/Statements.lean) correspond to Theorems 1.1, 1.3, 1.5, 1.6, 1.7, 1.8, 17.1, 17.2, Corollaries 1.2, 1.4, 16.1, and Propositions 12.1 and 14.1 in [version 2 of the paper](https://doi.org/10.5281/zenodo.25725662). All definitions appearing in those statements live in a single module, [Defs.lean](HadwigerNoTriple/Defs.lean). The [claim map](CLAIM_MAP.tsv) aligns each printed statement with its Lean declaration and TeX line range.

The comments above the compared theorems name all hypotheses. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

## Definitions and conventions

The ambient Euclidean space `ℝ^d` is represented as `Fin d → ℝ` equipped with standard Lebesgue measure (`MeasureTheory.volume`). Every main theorem that works in `ℝ^d` (`d ≥ 1`) states `1 ≤ d` explicitly, matching Section 1 of the paper; Theorem 1.3 and Corollary 1.4 state `3 ≤ d`.

- `IsConvexBody K`: `Convex ℝ K ∧ IsCompact K ∧ (interior K).Nonempty`.
- `Illuminates K u x`: `u ≠ 0 ∧ ∃ s > 0, x + s • u ∈ interior K`. For interior points `x ∈ interior K`, every nonzero vector illuminates `x`, matching Section 12.
- `minLights K X`: the infimum `sInf` in `ℕ` of cardinalities of finite direction sets illuminating `X` (`0` for `X = ∅`, and the true minimum whenever `X` admits a finite illuminating set, which holds for every `X ⊆ K` of a convex body `K` in `ℝ^d`, `d ≥ 1`, as proved in `Basic.lean`).
- `illuminationNumber K`: `minLights K (frontier K)`.
- `volRatio K X`: `(volume (K + X)).toReal / (volume K).toReal`. Since `IsConvexBody K` implies `0 < volume K < ∞`, the denominator is strictly positive and finite (proved in `Basic.lean`).
- `translateMeasure μ x` and `translateEnvelope μ Y`: the pushforward `μ.map (· + x)` and the infimum `(sInf {r : ℝ≥0∞ | ∃ ν, (∀ x ∈ Y, translateMeasure μ x ≤ ν) ∧ ν univ = r}).toReal`. For finite `Y` and probability measure `μ`, this equals the integral of the pointwise maximum of the Radon–Nikodym densities relative to `∑_{x ∈ Y} μ_x` (proved in `Basic.lean`).
- `IsParallelotope K` and `IsSimplex K`: invertible affine image of the unit cube `[0, 1]^d`, and convex hull of `d + 1` affinely independent points, respectively.
- `IsPolytope K` and `IsVertexGenerated P`: convex hull of a finite set, and `P + P.extremePoints ℝ = (2 : ℝ) • P`.
- `IsLaminarMaxLit`, `HasReduction`, `IsStarOrIsolatedGraph`, `IsTriangleFree`, `IsFourVertexPath`, `SatisfiesMeasureComparison`: definitions for Theorems 1.7, 1.8, and 17.1.
- `exampleBody6` / `exampleSet6` (in `ℝ^19`, product of 8 pentagons and 1 truncated prism) and `exampleBody8` / `exampleSet8` (in `ℝ^38`, product of 19 pentagons): the explicit Section 17.3 test constructions.

## Proof structure across modules

1. **[Basic.lean](HadwigerNoTriple/Basic.lean)** — Convex geometry, illumination monotonicity, compactness of boundary covers, finiteness of no-lit-triple sets, link from the graph-theoretic Tutte–Berge formula to `m(X)`, volume positivity/finiteness for convex bodies, and the density-maximum integral representation of `translateEnvelope`.
2. **[Comb.lean](HadwigerNoTriple/Comb.lean)** — Finite combinatorics for Sections 3, 5, 14, and 15: pair-averaging bound and its strict case (`Lemma 3.1`), the crossing lemma (`Lemma 15.1`), the graph-theoretic Tutte–Berge matching formula, and the odd-component decomposition.
3. **[Simplex.lean](HadwigerNoTriple/Simplex.lean)** — Section 12 (**Proposition 12.1**): barycentric coordinate encoding, greedy support-hitting translation partition on `int K \ X`, and injectivity of the `m_K(X)` disjoint translates in `K + X`.
4. **[Isolated.lean](HadwigerNoTriple/Isolated.lean)** — Section 6 (**Theorem 1.5**): proves directly in Lean the case of Artstein-Avidan–Falah–Slomka Lemma 2.2 that is needed (proper positive-dimensional exposed faces through the isolated vertex are vertex-generated), and deduces by dimension induction that a vertex-generated polytope with an isolated vertex is a parallelotope.
5. **[MeasurePass.lean](HadwigerNoTriple/MeasurePass.lean)** — Sections 13 and 17.1 (**Theorem 17.2**): finite-set approximation (`Lemma 13.1`), passage from finite sumset bounds to arbitrary interior Borel probability measures (`Lemma 17.3`), and the exposed-face uniform increment (`Theorem 17.2`).
6. **[FiniteCount.lean](HadwigerNoTriple/FiniteCount.lean)** — Section 14 (**Proposition 14.1**): finite-set lower bound `card(F + S) ≥ m(S) · card(F)` and the connected-support relatively open gain `V_μ(S) ≥ m(S) + 2^{-card(S)} μ(W)` with `W` depending only on `K, C, S`.
7. **[UniformGap.lean](HadwigerNoTriple/UniformGap.lean)** — Section 15 (**Theorem 1.6**, **Theorem 1.1**, **Corollary 1.2**): proves the uniform gap `δ(K, X) > 0` independent of `μ` via the crossing-pair lemma and bounded descent in convex-position generality (as used in `Lemma 17.5`), then specializes to normalized Lebesgue measure on `K` for Theorem 1.1 and combines with Theorem 1.5 for the parallelotope equality case and Corollary 1.2.
8. **[ProductGap.lean](HadwigerNoTriple/ProductGap.lean)** — Section 16 (**Corollary 16.1**): subgraph representation of translate densities, product matching coupling, and uniform product gap with `δ` depending only on the factor bodies and `Y` (independent of both the ambient factor sets `S_i` and the measures `μ^{(i)}`).
9. **[Antipodal1.lean](HadwigerNoTriple/Antipodal1.lean)** and **[Antipodal2.lean](HadwigerNoTriple/Antipodal2.lean)** — Sections 7–11 (**Theorem 1.3**, **Corollary 1.4**): Danzer–Grünbaum antipodal bound (`≤ 2^d`), volume increment for unlit points (`Lemma 7.1`), cap-equality polyhedrality and face counts (`Lemmas 8.1–8.2`), coordinate charts at an unmarked vertex (`Lemmas 9.1–9.3`), reduction to a cube with pairwise nonadjacent missing corners, explicit `(2^d - 1)`-light cover (`Theorem 1.3`), and the `(2^d + 2)`-point bound (`Corollary 1.4`).
10. **[DeletionClass.lean](HadwigerNoTriple/DeletionClass.lean)** — Sections 17.2–17.3 (**Theorem 1.7**): laminarity equivalence, star-and-isolated-vertex characterization for no-lit-triple sets, explicit certification of `exampleBody6`/`exampleSet6` and `exampleBody8`/`exampleSet8`, and proof of necessity via both test sets.
11. **[DeletionP4.lean](HadwigerNoTriple/DeletionP4.lean)** — Sections 17.2 and 17.4 (**Theorem 17.1**, **Theorem 17.2** application in **Theorem 1.8**): sharp threshold analysis for `P_4` (all subsets of size `< 7` for no-lit-triple `X` and `< 9` for triangle-free `X` admit reductions; explicit 7-point and 9-point non-reducible witnesses constructed geometrically), and proof of the uniform measure comparison `(1.1)` under reduction, laminarity, or `P_4` with `m(Y) ≤ 4` or `card(Y) ≤ 8`.

## What the checks mean

- **Lean 4 kernel (`lake build` and `scripts/check.sh`):** Type-checks every module in `HadwigerNoTriple` and `RegistrySolution`, verifies `FROZEN_STATEMENTS_SHA256SUMS`, scans all Lean files for forbidden constructs (allowing only the 13 open `:= by sorry` theorem bodies in `RegistryChallenge.lean`), and audits `#print axioms` for every declaration in `CLAIM_MAP.tsv`.
- **Axiom probe (`PrintAxioms.lean`):** Prints the type and logical axiom dependencies of all 13 main declarations in `HadwigerNoTriple.Paper`. All 13 depend only on Lean's three standard axioms.
- **Comparator (`lake comparator`):** Independently checks that the 13 proved theorems in `RegistrySolution` match the declarations in `RegistryChallenge.lean` (whose definitions are verbatim copies of `HadwigerNoTriple/Defs.lean`) and use only the permitted axioms. Comparator checks Lean declarations against each other; it does not compare Lean syntax against English prose in the paper.
- **nanoda:** An independent proof checker that re-verifies the exported proof terms of all 13 compared theorems (run both inside `lake comparator` with `enable_nanoda: true` and as a standalone check).

## Reproducing the checks

From the `lean/` directory, after installing Lean via `elan`:

```sh
lake exe cache get
scripts/check.sh
lake env lean PrintAxioms.lean
export PATH="$(lean --print-prefix)/bin:$PATH"
lake comparator
```

The project uses Lean `v4.37.1` and Mathlib `v4.37.1` with no third-party dependencies.
