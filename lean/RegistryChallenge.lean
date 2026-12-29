-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Sym.Sym2
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Core Definitions for Hadwiger Illumination Without Illuminated Triples

All definitions referenced by the 13 main statements of version 2 of the paper live in this single file:
- Convex bodies (`IsConvexBody`), polytopes (`IsPolytope`), parallelotopes (`IsParallelotope`),
  simplices (`IsSimplex`), and vertex-generated polytopes (`IsVertexGenerated`).
- Illumination (`Illuminates`, `IlluminatesSet`, `minLights`, `illuminationNumber`),
  lit sets (`IsLitSet`), compatibility (`AreCompatible`, `compatGraph`),
  antipodality (`AreAntipodal`), and no-lit-triple sets (`NoLitTriple`).
- Volume ratio (`volRatio`) and measure translate envelope (`translateMeasure`, `translateEnvelope`).
- Product random matchings (`IsMatchingOn`, `commonMass`, `HasRandomMatching`,
  `HasEqualPosTranslateDensities`).
- Laminar maximal-lit-set families (`maximalLitSets`, `IsLaminarMaxLit`),
  deletion reductions (`HasReduction`), star-union graphs (`IsStarOrIsolatedGraph`),
  triangle-free graphs (`IsTriangleFree`), four-vertex paths (`pathGraph4`, `IsFourVertexPath`),
  and the explicit six-point and eight-point test sets (`exampleBody6`, `exampleSet6`,
  `exampleBody8`, `exampleSet8`) from Section 17.3.
-/

open MeasureTheory Set
open scoped Pointwise ENNReal

@[expose] public section

namespace HadwigerNoTriple

section Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A convex body in a real normed space: a compact convex set with nonempty interior. -/
def IsConvexBody (K : Set E) : Prop :=
  Convex ℝ K ∧ IsCompact K ∧ (interior K).Nonempty

/-- A nonzero vector `u` illuminates `x` in `K` when `x + s • u ∈ interior K` for some `s > 0`.
For `x ∈ interior K`, every nonzero vector automatically illuminates `x`. -/
def Illuminates (K : Set E) (u x : E) : Prop :=
  u ≠ 0 ∧ ∃ s : ℝ, 0 < s ∧ x + s • u ∈ interior K

/-- A finite set of directions `U` illuminates every point of `X` in `K`. -/
def IlluminatesSet (K : Set E) (U : Finset E) (X : Set E) : Prop :=
  ∀ x ∈ X, ∃ u ∈ U, Illuminates K u x

/-- Minimum number `m(X)` of lights needed to illuminate all points of `X` in `K`.
Vanishes for `X = ∅`, and equals the true minimum whenever `X` admits a finite cover
(in particular for every `X ⊆ K` of a convex body `K` in `ℝ^d`, `d ≥ 1`). -/
noncomputable def minLights (K : Set E) (X : Set E) : ℕ :=
  sInf {n : ℕ | ∃ U : Finset E, U.card ≤ n ∧ IlluminatesSet K U X}

/-- The illumination number `I(K) = m(∂K)` of a convex body `K`. -/
noncomputable def illuminationNumber (K : Set E) : ℕ :=
  minLights K (frontier K)

/-- A set `T` of targets is lit if a single direction illuminates every point of `T`. -/
def IsLitSet (K : Set E) (T : Set E) : Prop :=
  ∃ u : E, ∀ x ∈ T, Illuminates K u x

/-- Two distinct targets `x, y` are compatible if some direction illuminates both. -/
def AreCompatible (K : Set E) (x y : E) : Prop :=
  x ≠ y ∧ ∃ u : E, Illuminates K u x ∧ Illuminates K u y

/-- Two points `x, y ∈ K` are antipodal in `K` if some linear functional attains its minimum
on `K` at one and its strictly larger maximum on `K` at the other. -/
def AreAntipodal (K : Set E) (x y : E) : Prop :=
  x ∈ K ∧ y ∈ K ∧ ∃ ℓ : E →ₗ[ℝ] ℝ, ℓ x < ℓ y ∧ ∀ z ∈ K, ℓ x ≤ ℓ z ∧ ℓ z ≤ ℓ y

/-- No direction illuminates three distinct points of `X` in `K`. -/
def NoLitTriple (K : Set E) (X : Set E) : Prop :=
  ∀ u : E, ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X,
    Illuminates K u x → Illuminates K u y → Illuminates K u z →
      x = y ∨ x = z ∨ y = z

/-- A convex polytope is the convex hull of a finite set of points. -/
def IsPolytope (K : Set E) : Prop :=
  ∃ S : Finset E, K = convexHull ℝ (S : Set E)

/-- A polytope `P` is vertex generated if `P + vert(P) = 2 • P`, where `vert(P)` is the
set of extreme points of `P`. -/
def IsVertexGenerated (P : Set E) : Prop :=
  P + P.extremePoints ℝ = (2 : ℝ) • P

/-- The compatibility graph on a finite target set `S`: distinct points are adjacent when
they share a common light in `K`. -/
def compatGraph (K : Set E) (S : Finset E) : SimpleGraph S where
  Adj x y := AreCompatible K x.1 y.1
  symm := ⟨fun _ _ h => ⟨h.1.symm, let ⟨u, hu1, hu2⟩ := h.2; ⟨u, hu2, hu1⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

end Geometry

section EuclideanDefs

/-- The standard unit cube `[0, 1]^d` in `ℝ^d = Fin d → ℝ`. -/
def unitCube (d : ℕ) : Set (Fin d → ℝ) :=
  {x | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}

/-- A parallelotope in `ℝ^d` is an invertible affine image of the unit cube `[0, 1]^d`. -/
def IsParallelotope {d : ℕ} (K : Set (Fin d → ℝ)) : Prop :=
  ∃ e : (Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ), e '' unitCube d = K

/-- A full-dimensional `d`-simplex in `ℝ^d` is the convex hull of `d + 1` affinely independent
points. -/
def IsSimplex {d : ℕ} (K : Set (Fin d → ℝ)) : Prop :=
  ∃ v : Fin (d + 1) → (Fin d → ℝ),
    AffineIndependent ℝ v ∧ K = convexHull ℝ (Set.range v)

/-- The volume ratio `V(X) = vol(K + X) / vol(K)` in `ℝ^d`. Vanishes for `X = ∅`. -/
noncomputable def volRatio {d : ℕ} (K X : Set (Fin d → ℝ)) : ℝ :=
  (volume (K + X)).toReal / (volume K).toReal

end EuclideanDefs

section MeasureDefs

variable {E : Type*} [MeasurableSpace E] [Add E]

/-- Topological support of a measure `μ`: points whose every open neighborhood has positive
`μ`-measure. -/
def measureSupport {E : Type*} [TopologicalSpace E] [MeasurableSpace E] (μ : Measure E) : Set E :=
  {x | ∀ U : Set E, IsOpen U → x ∈ U → 0 < μ U}

/-- The translate `μ_x` of a measure `μ` by `x`, i.e., the pushforward of `μ` under `t ↦ t + x`. -/
noncomputable def translateMeasure (μ : Measure E) (x : E) : Measure E :=
  μ.map (fun t => t + x)

/-- The envelope mass `V_μ(Y)`: the infimum of `ν(univ)` over all measures `ν` majorizing
`μ_x` for every `x ∈ Y`. Vanishes for `Y = ∅`. -/
noncomputable def translateEnvelope (μ : Measure E) (Y : Set E) : ℝ :=
  (sInf {r : ℝ≥0∞ | ∃ ν : Measure E,
    (∀ x ∈ Y, translateMeasure μ x ≤ ν) ∧ ν Set.univ = r}).toReal

/-- Sum of the translates `∑_{x ∈ S} μ_x`. -/
noncomputable def sumTranslates (μ : Measure E) (S : Finset E) : Measure E :=
  ∑ x ∈ S, translateMeasure μ x

/-- Common mass of the translates `μ_a` and `μ_b`, i.e., the integral of the pointwise minimum
of their Radon–Nikodym densities with respect to `λ = ∑_{x ∈ S} μ_x`. -/
noncomputable def commonMass (μ : Measure E) (S : Finset E) (a b : E) : ℝ :=
  let lam := sumTranslates μ S
  (∫⁻ u, min ((translateMeasure μ a).rnDeriv lam u)
             ((translateMeasure μ b).rnDeriv lam u) ∂lam).toReal

/-- A matching on a finite set `S` is a finite set of pairwise disjoint unordered pairs of
distinct elements of `S`. -/
def IsMatchingOn {α : Type*} (S : Finset α) (M : Finset (Sym2 α)) : Prop :=
  (∀ e ∈ M, ¬ e.IsDiag ∧ ∀ x ∈ e, x ∈ S) ∧
    (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ∀ x, x ∈ e₁ → x ∉ e₂)

open scoped Classical in
/-- A finite set `S` admits a random matching matching pairwise common masses of `μ`-translates
if there is a probability distribution over matchings on `S` whose edge marginals equal
`commonMass μ S a b` for all distinct `a, b ∈ S`. -/
def HasRandomMatching (μ : Measure E) (S : Finset E) : Prop :=
  ∃ (Ms : Finset (Finset (Sym2 E))) (p : Finset (Sym2 E) → ℝ),
    (∀ M ∈ Ms, IsMatchingOn S M ∧ 0 ≤ p M) ∧
    (∑ M ∈ Ms, p M = 1) ∧
    ∀ a ∈ S, ∀ b ∈ S, a ≠ b →
      (∑ M ∈ Ms, if s(a, b) ∈ M then p M else 0) = commonMass μ S a b

/-- Almost everywhere with respect to `λ = ∑_{x ∈ S} μ_x`, all translate densities
`dμ_a / dλ` (`a ∈ S`) that are positive at `u` are equal. -/
def HasEqualPosTranslateDensities (μ : Measure E) (S : Finset E) : Prop :=
  let lam := sumTranslates μ S
  ∀ᵐ u ∂lam, ∀ a ∈ S, ∀ b ∈ S,
    0 < (translateMeasure μ a).rnDeriv lam u →
    0 < (translateMeasure μ b).rnDeriv lam u →
    (translateMeasure μ a).rnDeriv lam u = (translateMeasure μ b).rnDeriv lam u

end MeasureDefs

section ProductDeletionDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `J(s)`: the collection of all inclusion-maximal lit subsets of `S` containing `s`. -/
def maximalLitSets (K : Set E) (S : Finset E) (s : E) : Set (Finset E) :=
  {M : Finset E | M ⊆ S ∧ s ∈ M ∧ IsLitSet K (M : Set E) ∧
    ∀ M' : Finset E, M' ⊆ S → IsLitSet K (M' : Set E) → M ⊆ M' → M' = M}

/-- The family `{J(s) : s ∈ S}` is laminar if any two collections `J(s₁), J(s₂)` are either
disjoint or comparable under inclusion. -/
def IsLaminarMaxLit (K : Set E) (S : Finset E) : Prop :=
  ∀ s₁ ∈ S, ∀ s₂ ∈ S,
    Disjoint (maximalLitSets K S s₁) (maximalLitSets K S s₂) ∨
    maximalLitSets K S s₁ ⊆ maximalLitSets K S s₂ ∨
    maximalLitSets K S s₂ ⊆ maximalLitSets K S s₁

/-- `Y` admits a reduction in `K` if some `R ⊆ Y` has `m(R) = m(Y)` and no lit triple. -/
def HasReduction (K : Set E) (Y : Finset E) : Prop :=
  ∃ R : Finset E, R ⊆ Y ∧ minLights K (R : Set E) = minLights K (Y : Set E) ∧
    NoLitTriple K (R : Set E)

/-- A simple graph is a disjoint union of stars and isolated vertices iff every edge has an
endpoint with no other neighbor. -/
def IsStarOrIsolatedGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ u v : V, G.Adj u v → (∀ w, G.Adj u w → w = v) ∨ (∀ w, G.Adj v w → w = u)

/-- A simple graph is triangle-free. -/
def IsTriangleFree {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ a b c : V, G.Adj a b → G.Adj b c → ¬ G.Adj a c

/-- The four-vertex path `P_4` on `Fin 4` with edges `0-1`, `1-2`, `2-3`. -/
def pathGraph4 : SimpleGraph (Fin 4) where
  Adj i j := i.val + 1 = j.val ∨ j.val + 1 = i.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun i h => Or.elim h (fun h1 => Nat.succ_ne_self i.val h1)
    (fun h2 => Nat.succ_ne_self i.val h2)⟩

/-- `G` is isomorphic to the four-vertex path `P_4`. -/
def IsFourVertexPath {V : Type*} (G : SimpleGraph V) : Prop :=
  Nonempty (G ≃g pathGraph4)

/-- The measure comparison `(1.1)` from Theorem 1.8 for a finite boundary set `Y` of a
convex body `B`: `V_μ(Y) ≥ m(Y)` for every interior Borel probability `μ`, and if two
vertices of `conv Y` are compatible then `∃ δ_Y > 0` independent of `μ` with
`V_μ(Y) ≥ m(Y) + δ_Y`. -/
def SatisfiesMeasureComparison {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (B : Set E) (Y : Finset E) : Prop :=
  (∀ μ : Measure E, IsProbabilityMeasure μ → μ (interior B) = 1 →
    (minLights B (Y : Set E) : ℝ) ≤ translateEnvelope μ (Y : Set E)) ∧
  ((∃ x ∈ (convexHull ℝ (Y : Set E)).extremePoints ℝ,
    ∃ y ∈ (convexHull ℝ (Y : Set E)).extremePoints ℝ, AreCompatible B x y) →
    ∃ δ : ℝ, 0 < δ ∧ ∀ μ : Measure E, IsProbabilityMeasure μ → μ (interior B) = 1 →
      (minLights B (Y : Set E) : ℝ) + δ ≤ translateEnvelope μ (Y : Set E))

end ProductDeletionDefs

section ExplicitTestExamples

/-! ### Explicit 6-point and 8-point test bodies and target sets from Section 17.3 -/

/-- The five vertices of the pentagon in `ℝ²` used in Section 17.3:
`L = (-1, 0)`, `O = (0, -1)`, `R = (1, 0)`, `(1, 2)`, `(-1, 2)`. -/
def pentagonL : Fin 2 → ℝ := ![-1, 0]
def pentagonO : Fin 2 → ℝ := ![0, -1]
def pentagonR : Fin 2 → ℝ := ![1, 0]
def pentagonTR : Fin 2 → ℝ := ![1, 2]
def pentagonTL : Fin 2 → ℝ := ![-1, 2]

/-- The pentagon body `conv{L, O, R, (1,2), (-1,2)} ⊂ ℝ²`. -/
def pentagonBody : Set (Fin 2 → ℝ) :=
  convexHull ℝ ({pentagonL, pentagonO, pentagonR, pentagonTR, pentagonTL} : Set (Fin 2 → ℝ))

/-- The 3D truncated-prism body in `ℝ³` from Section 17.3: convex hull of the base triangle
`{(0,0,0), (1,0,0), (0,1,0)}` and the three edge midpoints at height `1`:
`(1/2, 0, 1)`, `(0, 1/2, 1)`, `(1/2, 1/2, 1)`. -/
def prismBase0 : Fin 3 → ℝ := ![0, 0, 0]
def prismBase1 : Fin 3 → ℝ := ![1, 0, 0]
def prismBase2 : Fin 3 → ℝ := ![0, 1, 0]
noncomputable def prismTop0 : Fin 3 → ℝ := ![1 / 2, 0, 1]
noncomputable def prismTop1 : Fin 3 → ℝ := ![0, 1 / 2, 1]
noncomputable def prismTop2 : Fin 3 → ℝ := ![1 / 2, 1 / 2, 1]

/-- The 3D prism body `P_prism ⊂ ℝ³` from Section 17.3. -/
noncomputable def prismBody : Set (Fin 3 → ℝ) :=
  convexHull ℝ ({prismBase0, prismBase1, prismBase2, prismTop0, prismTop1, prismTop2} :
    Set (Fin 3 → ℝ))

/-- The 8 nonedges of the 6-vertex graph `G_6` (vertices `0..4` = path `v_1..v_5`, vertex `5` = `x`
joined to `0, 1, 4`): `{(0,2),(0,3),(0,4),(1,3),(1,4),(2,4),(2,5),(3,5)}`. -/
def nonedges6 : Fin 8 → Fin 6 × Fin 6 :=
  ![(0, 2), (0, 3), (0, 4), (1, 3), (1, 4), (2, 4), (2, 5), (3, 5)]

/-- Ambient dimension of the 6-point test body `exampleBody6`: `8 * 2 + 3 = 19`. -/
abbrev exampleDim6 : ℕ := 19

/-- Helper projecting coordinates `2k` and `2k + 1` of `p : Fin 19 → ℝ` for `k : Fin 8`. -/
def projPair6 (k : Fin 8) (p : Fin 19 → ℝ) : Fin 2 → ℝ :=
  ![p (Fin.mk (2 * k.val) (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left k.isLt Nat.zero_lt_two)
      (Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_self 16))))),
    p (Fin.mk (2 * k.val + 1) (Nat.lt_trans (Nat.succ_lt_succ
      (Nat.mul_lt_mul_of_pos_left k.isLt Nat.zero_lt_two))
      (Nat.lt_succ_of_lt (Nat.lt_succ_self 17))))]

/-- Helper projecting the last 3 coordinates of `p : Fin 19 → ℝ`. -/
def projPrism6 (p : Fin 19 → ℝ) : Fin 3 → ℝ :=
  ![p (16 : Fin 19), p (17 : Fin 19), p (18 : Fin 19)]

/-- The 6-point test body `K_6 ⊂ ℝ^19` (product of 8 pentagons and 1 prism) from Section 17.3. -/
noncomputable def exampleBody6 : Set (Fin 19 → ℝ) :=
  {p | (∀ k : Fin 8, projPair6 k p ∈ pentagonBody) ∧ projPrism6 p ∈ prismBody}

/-- Vertex `v : Fin 6` realized as a point in `ℝ^19` on `∂K_6`.
`v = 0..4` correspond to `v_1..v_5`, `v = 5` corresponds to `x`. -/
noncomputable def examplePoint6 (v : Fin 6) : Fin 19 → ℝ :=
  let pent (k : Fin 8) : Fin 2 → ℝ :=
    if v = (nonedges6 k).1 then pentagonL
    else if v = (nonedges6 k).2 then pentagonR
    else pentagonO
  let pr : Fin 3 → ℝ :=
    if v = 0 then prismTop0
    else if v = 1 then prismTop1
    else prismTop2
  ![pent 0 0, pent 0 1, pent 1 0, pent 1 1, pent 2 0, pent 2 1, pent 3 0, pent 3 1,
    pent 4 0, pent 4 1, pent 5 0, pent 5 1, pent 6 0, pent 6 1, pent 7 0, pent 7 1,
    pr 0, pr 1, pr 2]

/-- The fixed 6-point extreme set `X_6 ⊆ ∂K_6` with no lit triple from Section 17.3. -/
noncomputable def exampleSet6 : Finset (Fin 19 → ℝ) :=
  Finset.univ.image examplePoint6

/-- The 19 nonedges of the 8-vertex triangle-free graph `G_8` (vertices `0..6` = path `v_1..v_7`,
vertex `7` = `x` joined to `0, 3, 6`). -/
def nonedges8 : Fin 19 → Fin 8 × Fin 8 :=
  ![(0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7),
    (2, 4), (2, 5), (2, 6), (2, 7), (3, 5), (3, 6), (4, 6), (4, 7), (5, 7)]

/-- Ambient dimension of the 8-point triangle-free test body `exampleBody8`: `19 * 2 = 38`. -/
abbrev exampleDim8 : ℕ := 38

/-- Helper projecting coordinates `2k` and `2k + 1` of `p : Fin 38 → ℝ` for `k : Fin 19`. -/
def projPair8 (k : Fin 19) (p : Fin 38 → ℝ) : Fin 2 → ℝ :=
  ![p (Fin.mk (2 * k.val) (Nat.mul_lt_mul_of_pos_left k.isLt Nat.zero_lt_two)),
    p (Fin.mk (2 * k.val + 1) (Nat.succ_lt_succ
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_sub_one_of_lt k.isLt))
        (Nat.lt_succ_self 36))))]

/-- The 8-point triangle-free test body `K_8 ⊂ ℝ^38` (product of 19 pentagons) from Section 17.3. -/
def exampleBody8 : Set (Fin 38 → ℝ) :=
  {p | ∀ k : Fin 19, projPair8 k p ∈ pentagonBody}

/-- Vertex `v : Fin 8` realized as a point in `ℝ^38` on `∂K_8`.
`v = 0..6` correspond to `v_1..v_7`, `v = 7` corresponds to `x`. -/
def examplePoint8 (v : Fin 8) : Fin 38 → ℝ :=
  let pent (k : Fin 19) : Fin 2 → ℝ :=
    if v = (nonedges8 k).1 then pentagonL
    else if v = (nonedges8 k).2 then pentagonR
    else pentagonO
  ![pent 0 0, pent 0 1, pent 1 0, pent 1 1, pent 2 0, pent 2 1, pent 3 0, pent 3 1,
    pent 4 0, pent 4 1, pent 5 0, pent 5 1, pent 6 0, pent 6 1, pent 7 0, pent 7 1,
    pent 8 0, pent 8 1, pent 9 0, pent 9 1, pent 10 0, pent 10 1, pent 11 0, pent 11 1,
    pent 12 0, pent 12 1, pent 13 0, pent 13 1, pent 14 0, pent 14 1, pent 15 0, pent 15 1,
    pent 16 0, pent 16 1, pent 17 0, pent 17 1, pent 18 0, pent 18 1]

/-- The fixed 8-point extreme set `X_8 ⊆ ∂K_8` with triangle-free compatibility graph from §17.3. -/
noncomputable def exampleSet8 : Finset (Fin 38 → ℝ) :=
  Finset.univ.image examplePoint8

end ExplicitTestExamples

end HadwigerNoTriple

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
    (minLights K X = 2 ^ d ↔ IsParallelotope K ∧ K.extremePoints ℝ ⊆ X) := by sorry

/-- **Corollary 1.2 (`\label{cor:polytopes}`):** Let `K ⊆ ℝ^d` (`d ≥ 1`) be a `d`-dimensional
convex polytope such that no direction illuminates three distinct vertices of `K`. Then
`I(K) ≤ 2^d`, with equality iff `K` is a parallelotope. -/
theorem corollary_1_2 {d : ℕ} (hd : 1 ≤ d) {K : Set (Fin d → ℝ)}
    (hK : IsConvexBody K) (hPoly : IsPolytope K)
    (hNoTriple : NoLitTriple K (K.extremePoints ℝ)) :
    illuminationNumber K ≤ 2 ^ d ∧ (illuminationNumber K = 2 ^ d ↔ IsParallelotope K) := by sorry

/-- **Theorem 1.3 (`\label{antipodal}`):** For `d ≥ 3`, if a convex body `K ⊆ ℝ^d` contains
`2^d - 1` points pairwise antipodal in `K`, then `I(K) = 2^d` if `K` is a parallelotope and
`I(K) = 2^d - 1` otherwise. -/
theorem theorem_1_3 {d : ℕ} (hd : 3 ≤ d) {K : Set (Fin d → ℝ)}
    (hK : IsConvexBody K) {Q : Finset (Fin d → ℝ)}
    (hQsub : (Q : Set (Fin d → ℝ)) ⊆ K) (hQcard : Q.card = 2 ^ d - 1)
    (hAntip : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → AreAntipodal K x y) :
    (IsParallelotope K → illuminationNumber K = 2 ^ d) ∧
    (¬ IsParallelotope K → illuminationNumber K = 2 ^ d - 1) := by sorry

/-- **Corollary 1.4 (`\label{extra}`):** For `d ≥ 3` and any convex body `K ⊆ ℝ^d` that is
not a parallelotope, every set `X ⊆ ∂K` of at most `2^d + 2` boundary points can be illuminated
by at most `2^d - 1` directions. -/
theorem corollary_1_4 {d : ℕ} (hd : 3 ≤ d) {K : Set (Fin d → ℝ)}
    (hK : IsConvexBody K) (hNotPar : ¬ IsParallelotope K)
    {X : Finset (Fin d → ℝ)} (hX : (X : Set (Fin d → ℝ)) ⊆ frontier K)
    (hXcard : X.card ≤ 2 ^ d + 2) :
    minLights K (X : Set (Fin d → ℝ)) ≤ 2 ^ d - 1 := by sorry

/-- **Theorem 1.5 (`\label{isolated}`):** Let `P ⊆ ℝ^d` (`d ≥ 1`) be a full-dimensional
vertex-generated polytope (`P + vert(P) = 2P`). If one vertex admits no common light with any
other vertex, then `P` is a parallelotope. -/
theorem theorem_1_5 {d : ℕ} (hd : 1 ≤ d) {P : Set (Fin d → ℝ)}
    (hP : IsConvexBody P) (hPoly : IsPolytope P) (hVG : IsVertexGenerated P)
    (hIso : ∃ v ∈ P.extremePoints ℝ, ∀ w ∈ P.extremePoints ℝ, ¬ AreCompatible P v w) :
    IsParallelotope P := by sorry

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
        minLights K X = X.ncard) := by sorry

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
      IsTriangleFree (compatGraph exampleBody8 exampleSet8)) := by sorry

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
      SatisfiesMeasureComparison (K₁ ×ˢ K₂) Y) := by sorry

/-- **Proposition 12.1 (`\label{simplex}`):** Let `K ⊆ ℝ^d` (`d ≥ 1`) be a `d`-simplex and
`X ⊆ K` be finite and nonempty. Then `m_K(X) · |K| ≤ |K + X|`. -/
theorem proposition_12_1 {d : ℕ} (hd : 1 ≤ d) {K : Set (Fin d → ℝ)}
    (hK : IsSimplex K) {X : Finset (Fin d → ℝ)}
    (hXne : X.Nonempty) (hX : (X : Set (Fin d → ℝ)) ⊆ K) :
    (minLights K (X : Set (Fin d → ℝ)) : ℝ) * (volume K).toReal ≤
      (volume (K + (X : Set (Fin d → ℝ)))).toReal := by sorry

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
          translateEnvelope μ (S : Set (Fin d → ℝ)) := by sorry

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
        translateEnvelope (Measure.pi μ) (Y : Set _) = (minLights Kprod (Y : Set _) : ℝ)) := by sorry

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
        Y ⊆ X ×ˢ S ∧ Y.card = 9 ∧ ¬ HasReduction (K₁ ×ˢ K₂) Y)) := by sorry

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
            translateEnvelope μ (Y : Set (Fin d → ℝ))) := by sorry

end HadwigerNoTriple.Paper
