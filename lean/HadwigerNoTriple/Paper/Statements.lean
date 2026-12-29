-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HadwigerNoTriple.Defs
import HadwigerNoTriple.Basic
import HadwigerNoTriple.Simplex
import HadwigerNoTriple.Isolated
import HadwigerNoTriple.DeletionClass
import HadwigerNoTriple.MeasurePass
import HadwigerNoTriple.FiniteCount
import HadwigerNoTriple.UniformGap
import HadwigerNoTriple.ProductGap
import HadwigerNoTriple.Antipodal2
import HadwigerNoTriple.DeletionP4

/-!
# Formal Statements of All 13 Main Results (Version 2)

* `theorem_1_1` (`\label{main}`): Illumination bound and equality cases under no-triple-illumination.
* `corollary_1_2` (`\label{cor:polytopes}`): Hadwiger's conjecture for polytopes with no triple-illuminated vertices.
* `theorem_1_3` (`\label{antipodal}`): Illumination number for `d ≥ 3` bodies with `2^d - 1` pairwise antipodal points.
* `corollary_1_4` (`\label{extra}`): `2^d - 1` directions illuminate any `2^d + 2` boundary points off parallelotopes (`d ≥ 3`).
* `theorem_1_5` (`\label{isolated}`): Full-dimensional vertex-generated polytope with one isolated vertex is a parallelotope.
* `theorem_1_6` (`\label{measure}`): Illumination bound and uniform gap across all interior Borel probability measures.
* `theorem_1_7` (`\label{N-class}`): Laminarity criterion for deletion reductions in products, together with full witness certification for `exampleSet6` and `exampleSet8` (§17.3).
* `theorem_1_8` (`\label{N-comparison}`): Uniform measure comparison `(1.1)` under reduction, laminarity, or `P_4` with `m(Y) ≤ 4` or `#Y ≤ 8`.
* `proposition_12_1` (`\label{simplex}`): Volume comparison `m_K(X) · |K| ≤ |K + X|` on a `d`-simplex (§12).
* `proposition_14_1` (`\label{L-connected}`): Relatively open gain `V_μ(S) ≥ m(S) + 2^{-#S} μ(W)` for connected `int K ∩ supp μ` (§14).
* `corollary_16_1` (`\label{M-prod}`): Uniform gap in finite products with at most one exceptional factor each for matchings and densities (§16).
* `theorem_17_1` (`\label{N-sharp}`): Sharp obstruction sizes `7` and `9` for deletion reductions on `P_4` (§17).
* `theorem_17_2` (`\label{N-inc}`): Uniform translate increment `V_μ(Y) ≥ V_μ(Q) + 1` and exposed-face gain for `#Q < m(Y)` (§17).
-/

open MeasureTheory Set
open scoped Pointwise ENNReal

@[expose] public section

namespace HadwigerNoTriple.Paper

/-- **Theorem 1.1 (`\label{main}`):** For a convex body `K ⊆ ℝ^d` (`d ≥ 1`) and `X ⊆ ∂K`
such that no direction illuminates three distinct points of `X`:
(1) `X` is finite;
(2) `m(X) ≤ V(X) ≤ 2^d`;
(3) if `X ⊆ ext(K)`, then `m(X) = V(X)` iff no direction illuminates two distinct points of `X`;
(4) `m(X) = 2^d` iff `K` is a parallelotope and `X` contains every vertex (extreme point) of `K`. -/
theorem theorem_1_1 {d : ℕ} (hd : 1 ≤ d) {K X : Set (Fin d → ℝ)}
    (hK : IsConvexBody K) (hX : X ⊆ frontier K) (hNoTriple : NoLitTriple K X) :
    X.Finite ∧
    ((minLights K X : ℝ) ≤ volRatio K X ∧ volRatio K X ≤ (2 : ℝ) ^ d) ∧
    (X ⊆ K.extremePoints ℝ →
      ((minLights K X : ℝ) = volRatio K X ↔ ∀ x ∈ X, ∀ y ∈ X, ¬ AreCompatible K x y)) ∧
    (minLights K X = 2 ^ d ↔ IsParallelotope K ∧ K.extremePoints ℝ ⊆ X) :=
  UniformGap.theorem_1_1_proof hd hK hX hNoTriple

/-- **Corollary 1.2 (`\label{cor:polytopes}`):** Let `K ⊆ ℝ^d` (`d ≥ 1`) be a `d`-dimensional
convex polytope such that no direction illuminates three distinct vertices of `K`. Then
`I(K) ≤ 2^d`, with equality iff `K` is a parallelotope. -/
theorem corollary_1_2 {d : ℕ} (hd : 1 ≤ d) {K : Set (Fin d → ℝ)}
    (hK : IsConvexBody K) (hPoly : IsPolytope K)
    (hNoTriple : NoLitTriple K (K.extremePoints ℝ)) :
    illuminationNumber K ≤ 2 ^ d ∧ (illuminationNumber K = 2 ^ d ↔ IsParallelotope K) :=
  UniformGap.corollary_1_2_proof hd hK hPoly hNoTriple

/-- **Theorem 1.3 (`\label{antipodal}`):** For `d ≥ 3`, if a convex body `K ⊆ ℝ^d` contains
`2^d - 1` points pairwise antipodal in `K`, then `I(K) = 2^d` if `K` is a parallelotope and
`I(K) = 2^d - 1` otherwise. -/
theorem theorem_1_3 {d : ℕ} (hd : 3 ≤ d) {K : Set (Fin d → ℝ)}
    (hK : IsConvexBody K) {Q : Finset (Fin d → ℝ)}
    (hQsub : (Q : Set (Fin d → ℝ)) ⊆ K) (hQcard : Q.card = 2 ^ d - 1)
    (hAntip : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → AreAntipodal K x y) :
    (IsParallelotope K → illuminationNumber K = 2 ^ d) ∧
    (¬ IsParallelotope K → illuminationNumber K = 2 ^ d - 1) :=
  Antipodal2.theorem_1_3_proof hd hK hQsub hQcard hAntip

/-- **Corollary 1.4 (`\label{extra}`):** For `d ≥ 3` and any convex body `K ⊆ ℝ^d` that is
not a parallelotope, every set `X ⊆ ∂K` of at most `2^d + 2` boundary points can be illuminated
by at most `2^d - 1` directions. -/
theorem corollary_1_4 {d : ℕ} (hd : 3 ≤ d) {K : Set (Fin d → ℝ)}
    (hK : IsConvexBody K) (hNotPar : ¬ IsParallelotope K)
    {X : Finset (Fin d → ℝ)} (hX : (X : Set (Fin d → ℝ)) ⊆ frontier K)
    (hXcard : X.card ≤ 2 ^ d + 2) :
    minLights K (X : Set (Fin d → ℝ)) ≤ 2 ^ d - 1 :=
  Antipodal2.corollary_1_4_proof hd hK hNotPar hX hXcard

/-- **Theorem 1.5 (`\label{isolated}`):** Let `P ⊆ ℝ^d` (`d ≥ 1`) be a full-dimensional
vertex-generated polytope (`P + vert(P) = 2P`). If one vertex admits no common light with any
other vertex, then `P` is a parallelotope. -/
theorem theorem_1_5 {d : ℕ} (hd : 1 ≤ d) {P : Set (Fin d → ℝ)}
    (hP : IsConvexBody P) (hPoly : IsPolytope P) (hVG : IsVertexGenerated P)
    (hIso : ∃ v ∈ P.extremePoints ℝ, ∀ w ∈ P.extremePoints ℝ, ¬ AreCompatible P v w) :
    IsParallelotope P :=
  Isolated.theorem_1_5_proof hd hP hPoly hVG hIso

/-- **Theorem 1.6 (`\label{measure}`):** For a convex body `K ⊆ ℝ^d` (`d ≥ 1`) and `X ⊆ ∂K`
with no direction illuminating three distinct points of `X`:
(1) `m(X) ≤ V_μ(X)` for every Borel probability measure `μ` with `μ(int K) = 1`;
(2) if `X ⊆ ext(K)` and some direction illuminates two distinct points of `X`, then there
exists `δ > 0` independent of `μ` such that `V_μ(X) ≥ m(X) + δ` for every such `μ`;
(3) if no direction illuminates two distinct points of `X`, then `V_μ(X) = m(X) = #X` for
every such `μ`. -/
theorem theorem_1_6 {d : ℕ} (hd : 1 ≤ d) {K X : Set (Fin d → ℝ)}
    (hK : IsConvexBody K) (hX : X ⊆ frontier K) (hNoTriple : NoLitTriple K X) :
    (∀ μ : Measure (Fin d → ℝ), IsProbabilityMeasure μ → μ (interior K) = 1 →
      (minLights K X : ℝ) ≤ translateEnvelope μ X) ∧
    (X ⊆ K.extremePoints ℝ → (∃ x ∈ X, ∃ y ∈ X, AreCompatible K x y) →
      ∃ δ : ℝ, 0 < δ ∧
        ∀ μ : Measure (Fin d → ℝ), IsProbabilityMeasure μ → μ (interior K) = 1 →
          (minLights K X : ℝ) + δ ≤ translateEnvelope μ X) ∧
    ((∀ x ∈ X, ∀ y ∈ X, ¬ AreCompatible K x y) →
      ∀ μ : Measure (Fin d → ℝ), IsProbabilityMeasure μ → μ (interior K) = 1 →
        translateEnvelope μ X = (minLights K X : ℝ) ∧
        minLights K X = X.ncard) :=
  UniformGap.theorem_1_6_proof hd hK hX hNoTriple

/-- **Theorem 1.7 (`\label{N-class}`):** For a fixed finite boundary set `S ⊆ ∂K₂` of a
convex body `K₂ ⊆ ℝ^{d₂}` (`d₂ ≥ 1`):
(1) The following are equivalent:
    (a) `{J(s) : s ∈ S}` is laminar;
    (b) for every `d₁ ≥ 1`, convex body `K₁ ⊆ ℝ^{d₁}`, and finite `X ⊆ ∂K₁` with no lit triple,
        every `Y ⊆ X × S` admits a reduction in `K₁ × K₂`;
    (c) every `Y ⊆ exampleSet6 × S` admits a reduction in `exampleBody6 × K₂`;
    (d) every `Y ⊆ exampleSet8 × S` admits a reduction in `exampleBody8 × K₂`.
(2) If `S` has no lit triple, then `{J(s) : s ∈ S}` is laminar iff the compatibility graph of `S`
is a disjoint union of stars and isolated vertices.
(3) Witness certification for the §17.3 test sets: `exampleBody6` and `exampleBody8` are convex
bodies, `exampleSet6` consists of 6 extreme boundary points with no lit triple, and `exampleSet8`
consists of 8 extreme boundary points with triangle-free compatibility graph. -/
theorem theorem_1_7 {d₂ : ℕ} (hd₂ : 1 ≤ d₂) {K₂ : Set (Fin d₂ → ℝ)}
    (hK₂ : IsConvexBody K₂) {S : Finset (Fin d₂ → ℝ)}
    (hS : (S : Set (Fin d₂ → ℝ)) ⊆ frontier K₂) :
    ((IsLaminarMaxLit K₂ S ↔
      ∀ (d₁ : ℕ) (_ : 1 ≤ d₁) (K₁ : Set (Fin d₁ → ℝ)) (_ : IsConvexBody K₁)
        (X : Finset (Fin d₁ → ℝ)) (_ : (X : Set (Fin d₁ → ℝ)) ⊆ frontier K₁)
        (_ : NoLitTriple K₁ (X : Set (Fin d₁ → ℝ)))
        (Y : Finset ((Fin d₁ → ℝ) × (Fin d₂ → ℝ))) (_ : Y ⊆ X ×ˢ S),
        HasReduction (K₁ ×ˢ K₂) Y) ∧
    (IsLaminarMaxLit K₂ S ↔
      ∀ Y : Finset ((Fin exampleDim6 → ℝ) × (Fin d₂ → ℝ)), Y ⊆ exampleSet6 ×ˢ S →
        HasReduction (exampleBody6 ×ˢ K₂) Y) ∧
    (IsLaminarMaxLit K₂ S ↔
      ∀ Y : Finset ((Fin exampleDim8 → ℝ) × (Fin d₂ → ℝ)), Y ⊆ exampleSet8 ×ˢ S →
        HasReduction (exampleBody8 ×ˢ K₂) Y) ∧
    (NoLitTriple K₂ (S : Set (Fin d₂ → ℝ)) →
      (IsLaminarMaxLit K₂ S ↔ IsStarOrIsolatedGraph (compatGraph K₂ S)))) ∧
    (IsConvexBody exampleBody6 ∧
      (exampleSet6 : Set (Fin 19 → ℝ)) ⊆ frontier exampleBody6 ∧
      (exampleSet6 : Set (Fin 19 → ℝ)) ⊆ exampleBody6.extremePoints ℝ ∧
      exampleSet6.card = 6 ∧
      NoLitTriple exampleBody6 (exampleSet6 : Set (Fin 19 → ℝ))) ∧
    (IsConvexBody exampleBody8 ∧
      (exampleSet8 : Set (Fin 38 → ℝ)) ⊆ frontier exampleBody8 ∧
      (exampleSet8 : Set (Fin 38 → ℝ)) ⊆ exampleBody8.extremePoints ℝ ∧
      exampleSet8.card = 8 ∧
      IsTriangleFree (compatGraph exampleBody8 exampleSet8)) :=
  ⟨DeletionClass.theorem_1_7_proof hd₂ hK₂ hS,
   DeletionClass.example6_valid,
   DeletionClass.example8_valid⟩

/-- **Theorem 1.8 (`\label{N-comparison}`):**
(1) For any convex body `B ⊆ ℝ^d` (`d ≥ 1`) and finite `Y ⊆ ∂B`, if `Y` admits a reduction
then `Y` satisfies the uniform measure comparison `(1.1)`.
(2) In a product of convex bodies `K₁ × K₂` (`d₁, d₂ ≥ 1`), for finite boundary sets `X ⊆ ∂K₁`
and `S ⊆ ∂K₂`, if `X` has no lit triple and `{J(s) : s ∈ S}` is laminar, then every
`Y ⊆ X × S` satisfies `(1.1)`.
(3) In a product of convex bodies `K₁ × K₂` (`d₁, d₂ ≥ 1`), for finite boundary sets `X ⊆ ∂K₁`
and `S ⊆ ∂K₂`, if `X` has no lit triple and the compatibility graph of `S` is the four-vertex
path `P_4`, then every `Y ⊆ X × S` with `m(Y) ≤ 4` or `#Y ≤ 8` satisfies `(1.1)`. -/
theorem theorem_1_8 :
    (∀ {d : ℕ} (_ : 1 ≤ d) {B : Set (Fin d → ℝ)} (_ : IsConvexBody B)
      {Y : Finset (Fin d → ℝ)} (_ : (Y : Set (Fin d → ℝ)) ⊆ frontier B),
      HasReduction B Y → SatisfiesMeasureComparison B Y) ∧
    (∀ {d₁ d₂ : ℕ} (_ : 1 ≤ d₁) (_ : 1 ≤ d₂)
      {K₁ : Set (Fin d₁ → ℝ)} (_ : IsConvexBody K₁)
      {K₂ : Set (Fin d₂ → ℝ)} (_ : IsConvexBody K₂)
      {X : Finset (Fin d₁ → ℝ)} (_ : (X : Set (Fin d₁ → ℝ)) ⊆ frontier K₁)
      (_ : NoLitTriple K₁ (X : Set (Fin d₁ → ℝ)))
      {S : Finset (Fin d₂ → ℝ)} (_ : (S : Set (Fin d₂ → ℝ)) ⊆ frontier K₂)
      (_ : IsLaminarMaxLit K₂ S)
      {Y : Finset ((Fin d₁ → ℝ) × (Fin d₂ → ℝ))} (_ : Y ⊆ X ×ˢ S),
      SatisfiesMeasureComparison (K₁ ×ˢ K₂) Y) ∧
    (∀ {d₁ d₂ : ℕ} (_ : 1 ≤ d₁) (_ : 1 ≤ d₂)
      {K₁ : Set (Fin d₁ → ℝ)} (_ : IsConvexBody K₁)
      {K₂ : Set (Fin d₂ → ℝ)} (_ : IsConvexBody K₂)
      {X : Finset (Fin d₁ → ℝ)} (_ : (X : Set (Fin d₁ → ℝ)) ⊆ frontier K₁)
      (_ : NoLitTriple K₁ (X : Set (Fin d₁ → ℝ)))
      {S : Finset (Fin d₂ → ℝ)} (_ : (S : Set (Fin d₂ → ℝ)) ⊆ frontier K₂)
      (_ : IsFourVertexPath (compatGraph K₂ S))
      {Y : Finset ((Fin d₁ → ℝ) × (Fin d₂ → ℝ))} (_ : Y ⊆ X ×ˢ S),
      (minLights (K₁ ×ˢ K₂) (Y : Set _) ≤ 4 ∨ Y.card ≤ 8) →
      SatisfiesMeasureComparison (K₁ ×ˢ K₂) Y) :=
  DeletionP4.theorem_1_8_proof

/-- **Proposition 12.1 (`\label{simplex}`):** Let `K ⊆ ℝ^d` (`d ≥ 1`) be a `d`-simplex and
`X ⊆ K` be finite and nonempty. Then `m_K(X) · |K| ≤ |K + X|`. -/
theorem proposition_12_1 {d : ℕ} (hd : 1 ≤ d) {K : Set (Fin d → ℝ)}
    (hK : IsSimplex K) {X : Finset (Fin d → ℝ)}
    (hXne : X.Nonempty) (hX : (X : Set (Fin d → ℝ)) ⊆ K) :
    (minLights K (X : Set (Fin d → ℝ)) : ℝ) * (volume K).toReal ≤
      (volume (K + (X : Set (Fin d → ℝ)))).toReal :=
  Simplex.proposition_11_1_proof hd hK hXne hX

/-- **Proposition 14.1 (`\label{L-connected}`):** Let `K ⊆ ℝ^d` (`d ≥ 1`) be a convex body,
`S ⊆ ext(K)` with no lit triple and at least one compatible pair, and `μ` a Borel probability
measure with `μ(int K) = 1` such that `C = int K ∩ supp μ` is connected. Then there exists a
nonempty relatively open `W ⊆ C` (depending only on `K`, `C`, `S`) such that
`V_μ(S) ≥ m(S) + 2^{-#S} · μ(W)`. -/
theorem proposition_14_1 {d : ℕ} (hd : 1 ≤ d) {K : Set (Fin d → ℝ)}
    (hK : IsConvexBody K) {S : Finset (Fin d → ℝ)}
    (hS : (S : Set (Fin d → ℝ)) ⊆ K.extremePoints ℝ)
    (hNoTriple : NoLitTriple K (S : Set (Fin d → ℝ)))
    (hCompat : ∃ x ∈ S, ∃ y ∈ S, AreCompatible K x y)
    {C : Set (Fin d → ℝ)} (hCsub : C ⊆ interior K) (hCconn : IsConnected C) :
    ∃ W : Set (Fin d → ℝ), W ⊆ C ∧ W.Nonempty ∧
      (∃ U : Set (Fin d → ℝ), IsOpen U ∧ W = C ∩ U) ∧
      ∀ μ : Measure (Fin d → ℝ), IsProbabilityMeasure μ → μ (interior K) = 1 →
        interior K ∩ measureSupport μ = C →
        (minLights K (S : Set (Fin d → ℝ)) : ℝ) + ((2 : ℝ) ^ S.card)⁻¹ * (μ W).toReal ≤
          translateEnvelope μ (S : Set (Fin d → ℝ)) :=
  FiniteCount.proposition_13_1_proof hd hK hS hNoTriple hCompat hCsub hCconn

/-- **Corollary 16.1 (`\label{M-prod}`):** In a nonempty finite product of convex bodies
`∏_i K_i` (`K_i ⊆ ℝ^{d_i}`, `d_i ≥ 1`), for any finite `Y ⊆ ∏_i ext(K_i)` whose coordinate
projections have no lit triple:
(1) if `Y` contains a compatible pair, there exists `δ_Y > 0` depending only on the bodies and
`Y` (independent of both the ambient factor sets `S_i` and the measures `μ^{(i)}`) such that for
every choice of nonempty extreme no-lit-triple factor sets `S_i` with `Y ⊆ ∏_i S_i` and every
tuple of interior Borel probability measures `μ^{(i)}` where all but at most one factor have
random matchings on `S_i` matching pairwise common masses and all but at most one (possibly
different) factor have a.e. equal positive translate densities on `S_i`,
`V_{⊗ μ^{(i)}}(Y) ≥ m(Y) + δ_Y`;
(2) if `Y` is pairwise antipodal, then `V_{⊗ μ^{(i)}}(Y) = m(Y)` for every tuple of interior
Borel probability measures `μ^{(i)}`. -/
theorem corollary_16_1 {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {d : ι → ℕ} (hd : ∀ i, 1 ≤ d i)
    {K : ∀ i, Set (Fin (d i) → ℝ)} (hK : ∀ i, IsConvexBody (K i))
    {Y : Finset (∀ i, Fin (d i) → ℝ)}
    (hYext : ∀ y ∈ Y, ∀ i, y i ∈ (K i).extremePoints ℝ)
    (hYnoT : ∀ i, NoLitTriple (K i) ((Y.image (fun y => y i)) : Set (Fin (d i) → ℝ))) :
    let Kprod : Set (∀ i, Fin (d i) → ℝ) := Set.univ.pi K
    ((∃ x ∈ Y, ∃ y ∈ Y, AreCompatible Kprod x y) →
      ∃ δ : ℝ, 0 < δ ∧
        ∀ (S : ∀ i, Finset (Fin (d i) → ℝ)),
          (∀ i, (S i).Nonempty) →
          (∀ i, (S i : Set (Fin (d i) → ℝ)) ⊆ (K i).extremePoints ℝ) →
          (∀ i, NoLitTriple (K i) (S i : Set (Fin (d i) → ℝ))) →
          (∀ y ∈ Y, ∀ i, y i ∈ S i) →
          ∀ (μ : ∀ i, Measure (Fin (d i) → ℝ)),
            (∀ i, IsProbabilityMeasure (μ i)) →
            (∀ i, μ i (interior (K i)) = 1) →
            (∃ i₀ : ι, ∀ i, i ≠ i₀ → HasRandomMatching (μ i) (S i)) →
            (∃ j₀ : ι, ∀ i, i ≠ j₀ → HasEqualPosTranslateDensities (μ i) (S i)) →
            (minLights Kprod (Y : Set _) : ℝ) + δ ≤
              translateEnvelope (Measure.pi μ) (Y : Set _)) ∧
    ((∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → AreAntipodal Kprod x y) →
      ∀ (μ : ∀ i, Measure (Fin (d i) → ℝ)),
        (∀ i, IsProbabilityMeasure (μ i)) →
        (∀ i, μ i (interior (K i)) = 1) →
        translateEnvelope (Measure.pi μ) (Y : Set _) = (minLights Kprod (Y : Set _) : ℝ)) :=
  ProductGap.corollary_16_1_proof hd hK hYext hYnoT

/-- **Theorem 17.1 (`\label{N-sharp}`):** For any fixed finite boundary set `S ⊆ ∂K₂` of a
convex body `K₂ ⊆ ℝ^{d₂}` (`d₂ ≥ 1`) whose compatibility graph is the four-vertex path `P_4`:
(1) Over all convex bodies `K₁` and finite `X ⊆ ∂K₁` with no lit triple, every `Y ⊆ X × S`
    with `#Y < 7` admits a reduction, and there exist `d₁ ≥ 1`, `K₁`, `X`, and `Y ⊆ X × S`
    with `#Y = 7` admitting no reduction.
(2) Over those where the compatibility graph of `X` is triangle-free, every `Y ⊆ X × S` with
    `#Y < 9` admits a reduction, and there exist `d₁ ≥ 1`, `K₁`, `X`, and `Y ⊆ X × S` with
    `#Y = 9` admitting no reduction. -/
theorem theorem_17_1 {d₂ : ℕ} (hd₂ : 1 ≤ d₂) {K₂ : Set (Fin d₂ → ℝ)}
    (hK₂ : IsConvexBody K₂) {S : Finset (Fin d₂ → ℝ)}
    (hS : (S : Set (Fin d₂ → ℝ)) ⊆ frontier K₂)
    (hP4 : IsFourVertexPath (compatGraph K₂ S)) :
    ((∀ (d₁ : ℕ) (_ : 1 ≤ d₁) (K₁ : Set (Fin d₁ → ℝ)) (_ : IsConvexBody K₁)
        (X : Finset (Fin d₁ → ℝ)) (_ : (X : Set (Fin d₁ → ℝ)) ⊆ frontier K₁)
        (_ : NoLitTriple K₁ (X : Set (Fin d₁ → ℝ)))
        (Y : Finset ((Fin d₁ → ℝ) × (Fin d₂ → ℝ))) (_ : Y ⊆ X ×ˢ S),
        Y.card < 7 → HasReduction (K₁ ×ˢ K₂) Y) ∧
      (∃ (d₁ : ℕ) (_ : 1 ≤ d₁) (K₁ : Set (Fin d₁ → ℝ)) (_ : IsConvexBody K₁)
        (X : Finset (Fin d₁ → ℝ)) (_ : (X : Set (Fin d₁ → ℝ)) ⊆ frontier K₁)
        (_ : NoLitTriple K₁ (X : Set (Fin d₁ → ℝ)))
        (Y : Finset ((Fin d₁ → ℝ) × (Fin d₂ → ℝ))),
        Y ⊆ X ×ˢ S ∧ Y.card = 7 ∧ ¬ HasReduction (K₁ ×ˢ K₂) Y)) ∧
    ((∀ (d₁ : ℕ) (_ : 1 ≤ d₁) (K₁ : Set (Fin d₁ → ℝ)) (_ : IsConvexBody K₁)
        (X : Finset (Fin d₁ → ℝ)) (_ : (X : Set (Fin d₁ → ℝ)) ⊆ frontier K₁)
        (_ : IsTriangleFree (compatGraph K₁ X))
        (Y : Finset ((Fin d₁ → ℝ) × (Fin d₂ → ℝ))) (_ : Y ⊆ X ×ˢ S),
        Y.card < 9 → HasReduction (K₁ ×ˢ K₂) Y) ∧
      (∃ (d₁ : ℕ) (_ : 1 ≤ d₁) (K₁ : Set (Fin d₁ → ℝ)) (_ : IsConvexBody K₁)
        (X : Finset (Fin d₁ → ℝ)) (_ : (X : Set (Fin d₁ → ℝ)) ⊆ frontier K₁)
        (_ : IsTriangleFree (compatGraph K₁ X))
        (Y : Finset ((Fin d₁ → ℝ) × (Fin d₂ → ℝ))),
        Y ⊆ X ×ˢ S ∧ Y.card = 9 ∧ ¬ HasReduction (K₁ ×ˢ K₂) Y)) :=
  DeletionP4.theorem_16_1_proof hd₂ hK₂ hS hP4

/-- **Theorem 17.2 (`\label{N-inc}`):** Let `K ⊆ ℝ^d` (`d ≥ 1`) be a convex body, `Y ⊆ ∂K`
finite, and `Q ⊆ Y` with `#Q < m(Y)`.
(1) For every Borel probability measure `μ` with `μ(int K) = 1`, `V_μ(Y) ≥ V_μ(Q) + 1`.
(2) If some linear functional attains its maximum on `Y` at two or more points and at no
point of `Q`, then there exists `γ > 0` depending only on `K`, `Y`, `Q` such that
`V_μ(Y) ≥ V_μ(Q) + 1 + γ` for every such `μ`. -/
theorem theorem_17_2 {d : ℕ} (hd : 1 ≤ d) {K : Set (Fin d → ℝ)}
    (hK : IsConvexBody K) {Y Q : Finset (Fin d → ℝ)}
    (hY : (Y : Set (Fin d → ℝ)) ⊆ frontier K) (hQ : Q ⊆ Y)
    (hQlt : Q.card < minLights K (Y : Set (Fin d → ℝ))) :
    (∀ μ : Measure (Fin d → ℝ), IsProbabilityMeasure μ → μ (interior K) = 1 →
      translateEnvelope μ (Q : Set (Fin d → ℝ)) + 1 ≤
        translateEnvelope μ (Y : Set (Fin d → ℝ))) ∧
    ((∃ ℓ : (Fin d → ℝ) →ₗ[ℝ] ℝ,
        (∃ a ∈ Y, ∃ b ∈ Y, a ≠ b ∧
          (∀ y ∈ Y, ℓ y ≤ ℓ a) ∧ ℓ b = ℓ a ∧
          ∀ q ∈ Q, ℓ q < ℓ a)) →
      ∃ γ : ℝ, 0 < γ ∧
        ∀ μ : Measure (Fin d → ℝ), IsProbabilityMeasure μ → μ (interior K) = 1 →
          translateEnvelope μ (Q : Set (Fin d → ℝ)) + 1 + γ ≤
            translateEnvelope μ (Y : Set (Fin d → ℝ))) :=
  MeasurePass.theorem_16_2_general (by simp; omega) hK hY hQ hQlt

end HadwigerNoTriple.Paper
