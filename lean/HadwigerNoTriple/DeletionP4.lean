-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HadwigerNoTriple.Basic
public import HadwigerNoTriple.MeasurePass
public import HadwigerNoTriple.FiniteCount
public import HadwigerNoTriple.UniformGap
public import HadwigerNoTriple.DeletionClass

/-!
# Sections 17.2 & 17.4: Lemma `N-reduction`, Theorem 17.1 (`N-sharp`), and Theorem 1.8 (`N-comparison`)

Proves:
- `lemma_N_reduction` (Lemma 17.5): if `Y ⊆ ∂B` has a reduction, then `Y` satisfies `(1.1)`.
- `theorem_16_1_proof` (Theorem 17.1, `\label{N-sharp}`): sharp obstruction sizes `7` (no lit triple) and
  `9` (triangle-free) for `P_4`.
- `theorem_1_8_proof` (`\label{N-comparison}`): uniform measure comparison under reduction,
  laminarity, or `P_4` with `m(Y) ≤ 4` or `#Y ≤ 8`.
-/

open MeasureTheory Set Finset
open scoped Pointwise ENNReal BigOperators Classical

@[expose] public section

namespace HadwigerNoTriple.DeletionP4

/-! ### Section 1: Convex-hull illumination and Lemma 17.3 (`lemma_N_reduction`) -/

section ReductionHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If `U` illuminates every point of a finite set `S ⊆ B`, then `U` illuminates every point of
`convexHull ℝ S`. -/
private theorem illuminates_of_mem_convexHull {B : Set E} (hB : IsConvexBody B)
    {S U : Finset E} (hS : (S : Set E) ⊆ B) (hU : IlluminatesSet B U (S : Set E))
    {x : E} (hx : x ∈ convexHull ℝ (S : Set E)) :
    ∃ u ∈ U, Illuminates B u x := by
  rw [Finset.convexHull_eq] at hx
  obtain ⟨w, hw_nn, hw_sum, hw_eq⟩ := hx
  have hex_pos : ∃ y₀ ∈ S, 0 < w y₀ := by
    by_contra hall
    push Not at hall
    have h0 : ∑ y ∈ S, w y = 0 :=
      Finset.sum_eq_zero fun y hy => le_antisymm (hall y hy) (hw_nn y hy)
    linarith
  obtain ⟨y₀, hy₀, hwy₀⟩ := hex_pos
  obtain ⟨u, huU, hu_ne, s, hs, hs_int⟩ := hU y₀ hy₀
  refine ⟨u, huU, hu_ne, w y₀ * s, mul_pos hwy₀ hs, ?_⟩
  have hwy₀_le : w y₀ ≤ 1 := by
    have := Finset.single_le_sum hw_nn hy₀
    linarith
  rcases eq_or_lt_of_le hwy₀_le with h1 | hlt1
  · have hrest0 : ∀ y ∈ S.erase y₀, w y = 0 := by
      intro y hy
      have hsum_er : w y₀ + ∑ z ∈ S.erase y₀, w z = 1 := by
        rw [Finset.add_sum_erase _ _ hy₀]; exact hw_sum
      have hsum0 : ∑ z ∈ S.erase y₀, w z = 0 := by linarith
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun z hz =>
        hw_nn z (Finset.mem_of_mem_erase hz))).mp hsum0 y hy
    have hx_eq : x = y₀ := by
      rw [← hw_eq, Finset.centerMass_eq_of_sum_1 _ id hw_sum, ← Finset.add_sum_erase _ _ hy₀,
        Finset.sum_eq_zero (fun y hy => by rw [hrest0 y hy, zero_smul]), add_zero, h1, one_smul]
      rfl
    rw [hx_eq, h1, one_mul]
    exact hs_int
  · have h1m_pos : 0 < 1 - w y₀ := sub_pos.mpr hlt1
    let rest := S.erase y₀
    have hrest_sum : ∑ y ∈ rest, w y = 1 - w y₀ := by
      have := Finset.add_sum_erase S w hy₀; linarith
    let z : E := (1 - w y₀)⁻¹ • ∑ y ∈ rest, w y • y
    have hzB : z ∈ B := by
      have hsum_er : ∑ y ∈ rest, (1 - w y₀)⁻¹ * w y = 1 := by
        rw [← Finset.mul_sum, hrest_sum, inv_mul_cancel₀ h1m_pos.ne']
      have hz_eq : z = ∑ y ∈ rest, ((1 - w y₀)⁻¹ * w y) • y := by
        dsimp [z]; rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun y _ => by rw [mul_smul]
      rw [hz_eq]
      exact hB.1.sum_mem (fun y hy => mul_nonneg (inv_nonneg.mpr h1m_pos.le)
        (hw_nn y (Finset.mem_of_mem_erase hy))) hsum_er
        (fun y hy => hS (Finset.mem_of_mem_erase hy))
    have hseg : x + (w y₀ * s) • u ∈ openSegment ℝ (y₀ + s • u) z := by
      refine ⟨w y₀, 1 - w y₀, hwy₀, h1m_pos, by ring, ?_⟩
      have hsum' : w y₀ • y₀ + ∑ y ∈ rest, w y • y = x := by
        rw [← hw_eq, Finset.centerMass_eq_of_sum_1 _ id hw_sum, ← Finset.add_sum_erase _ _ hy₀]
        rfl
      dsimp [z]
      rw [smul_add, smul_smul, ← mul_smul, mul_inv_cancel₀ h1m_pos.ne', one_smul, ← hsum']
      abel
    exact hB.1.openSegment_interior_closure_subset_interior hs_int (subset_closure hzB) hseg

/-- If `S ⊆ Y ⊆ B` and `Y ⊆ conv S`, then `minLights B S = minLights B Y`. -/
private theorem minLights_eq_of_subset_convexHull [FiniteDimensional ℝ E]
    (hdim : 1 ≤ Module.finrank ℝ E) {B : Set E} (hB : IsConvexBody B)
    {S Y : Finset E} (hSY : S ⊆ Y) (hY : (Y : Set E) ⊆ B)
    (hconv : (Y : Set E) ⊆ convexHull ℝ (S : Set E)) :
    minLights B (S : Set E) = minLights B (Y : Set E) := by
  apply le_antisymm
  · exact minLights_mono hdim hB hY (Finset.coe_subset.mpr hSY)
  · obtain ⟨U, hUcard, hU⟩ := exists_minLights_attained hdim hB ((Finset.coe_subset.mpr hSY).trans hY)
    rw [← hUcard]
    exact minLights_le_of_illuminatesSet fun x hx =>
      illuminates_of_mem_convexHull hB ((Finset.coe_subset.mpr hSY).trans hY) hU (hconv hx)

/-- If `r ∈ R` does not lie in `conv (R \ {r})`, then `r` is an extreme point of `conv R`. -/
private theorem mem_extremePoints_convexHull_of_not_mem_erase [DecidableEq E] {R : Finset E} {r : E}
    (hr : r ∈ R) (hnot : r ∉ convexHull ℝ ((R.erase r : Finset E) : Set E)) :
    r ∈ (convexHull ℝ (R : Set E)).extremePoints ℝ := by
  refine ⟨subset_convexHull ℝ (R : Set E) hr, fun a ha b hb hseg => ?_⟩
  by_contra har
  rw [Finset.convexHull_eq] at ha hb
  obtain ⟨α, hα_nn, hα_sum, hα_eq⟩ := ha
  obtain ⟨β, hβ_nn, hβ_sum, hβ_eq⟩ := hb
  obtain ⟨t₁, t₂, ht₁, ht₂, ht12, hcomb⟩ := hseg
  let c : E → ℝ := fun x => t₁ * α x + t₂ * β x
  have hc_nn : ∀ x ∈ R, 0 ≤ c x := fun x hx => by
    dsimp [c]; linarith [mul_nonneg ht₁.le (hα_nn x hx), mul_nonneg ht₂.le (hβ_nn x hx)]
  have hc_sum : ∑ x ∈ R, c x = 1 := by
    dsimp [c]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hα_sum, hβ_sum]
    linarith
  have hcr_lt : c r < 1 := by
    have hαr_lt : α r < 1 := by
      have hle : α r ≤ 1 := by linarith [Finset.single_le_sum hα_nn hr]
      refine lt_of_le_of_ne hle fun h1 => har ?_
      have hrest0 : ∀ x ∈ R.erase r, α x = 0 := by
        intro x hx
        have hsum_er : α r + ∑ z ∈ R.erase r, α z = 1 := by
          rw [Finset.add_sum_erase _ _ hr]; exact hα_sum
        have hsum0 : ∑ z ∈ R.erase r, α z = 0 := by linarith
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun z hz =>
          hα_nn z (Finset.mem_of_mem_erase hz))).mp hsum0 x hx
      rw [← hα_eq, Finset.centerMass_eq_of_sum_1 _ id hα_sum, ← Finset.add_sum_erase _ _ hr,
        Finset.sum_eq_zero (fun x hx => by rw [hrest0 x hx, zero_smul]), add_zero, h1, one_smul]
      rfl
    have hβr_le : β r ≤ 1 := by linarith [Finset.single_le_sum hβ_nn hr]
    dsimp [c]; nlinarith
  have h1m_pos : 0 < 1 - c r := sub_pos.mpr hcr_lt
  have hr_comb : ∑ x ∈ R, c x • x = r := by
    have ha' : ∑ x ∈ R, α x • x = a := by
      rw [← hα_eq, Finset.centerMass_eq_of_sum_1 _ id hα_sum]; rfl
    have hb' : ∑ x ∈ R, β x • x = b := by
      rw [← hβ_eq, Finset.centerMass_eq_of_sum_1 _ id hβ_sum]; rfl
    calc ∑ x ∈ R, c x • x
        = ∑ x ∈ R, (t₁ • (α x • x) + t₂ • (β x • x)) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          dsimp [c]; rw [add_smul, smul_smul, smul_smul]
      _ = t₁ • (∑ x ∈ R, α x • x) + t₂ • (∑ x ∈ R, β x • x) := by
          rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum]
      _ = t₁ • a + t₂ • b := by rw [ha', hb']
      _ = r := hcomb
  have hrest_sum : ∑ x ∈ R.erase r, c x = 1 - c r := by
    have := Finset.add_sum_erase R c hr; linarith
  apply hnot
  rw [Finset.convexHull_eq]
  refine ⟨fun x => c x / (1 - c r),
    fun x hx => div_nonneg (hc_nn x (Finset.mem_of_mem_erase hx)) h1m_pos.le,
    by rw [← Finset.sum_div, hrest_sum, div_self h1m_pos.ne'], ?_⟩
  rw [Finset.centerMass_eq_of_sum_1 _ id
    (by rw [← Finset.sum_div, hrest_sum, div_self h1m_pos.ne'])]
  have hsum_er : c r • r + ∑ x ∈ R.erase r, c x • x = r := by
    rw [Finset.add_sum_erase R (fun x => c x • x) hr]; exact hr_comb
  have hsum_eq : ∑ x ∈ R.erase r, c x • x = (1 - c r) • r := by
    rw [sub_smul, one_smul]
    calc ∑ x ∈ R.erase r, c x • x = (c r • r + ∑ x ∈ R.erase r, c x • x) - c r • r := by abel
      _ = r - c r • r := by rw [hsum_er]
  calc ∑ x ∈ R.erase r, (c x / (1 - c r)) • id x
      = (1 - c r)⁻¹ • ∑ x ∈ R.erase r, c x • x := by
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
        dsimp [id]; rw [div_eq_inv_mul, mul_smul]
    _ = (1 - c r)⁻¹ • ((1 - c r) • r) := by rw [hsum_eq]
    _ = r := by rw [smul_smul, inv_mul_cancel₀ h1m_pos.ne', one_smul]

/-- Filtering a finite set `Y` to the extreme points of `conv Y` preserves `conv Y`. -/
private theorem convexHull_filter_extremePoints [FiniteDimensional ℝ E] (Y : Finset E) :
    (Y : Set E) ⊆ convexHull ℝ
      ((Y.filter (fun y => y ∈ (convexHull ℝ (Y : Set E)).extremePoints ℝ) : Finset E) : Set E) := by
  let Y_ext := Y.filter (fun y => y ∈ (convexHull ℝ (Y : Set E)).extremePoints ℝ)
  have hEq : ((Y_ext : Finset E) : Set E) = (convexHull ℝ (Y : Set E)).extremePoints ℝ := by
    ext x
    simp only [Y_ext, Finset.mem_coe, Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨extremePoints_convexHull_subset h, h⟩⟩
  rw [hEq]
  have hcomp : IsCompact (convexHull ℝ (Y : Set E)) := Y.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  have hcl := closure_convexHull_extremePoints hcomp (convex_convexHull ℝ (Y : Set E))
  have hfin : ((convexHull ℝ (Y : Set E)).extremePoints ℝ).Finite :=
    Y.finite_toSet.subset extremePoints_convexHull_subset
  have hcomp_ext : IsCompact (convexHull ℝ ((convexHull ℝ (Y : Set E)).extremePoints ℝ)) :=
    hfin.isCompact_convexHull (𝕜 := ℝ)
  rw [hcomp_ext.isClosed.closure_eq] at hcl
  rw [hcl]
  exact subset_convexHull ℝ (Y : Set E)

end ReductionHelpers

/-- **Lemma 17.5 (`\label{N-reduction}`):** Polymorphic version: if `Y ⊆ ∂B` has a reduction
in a convex body `B ⊆ E` (`1 ≤ finrank ℝ E`), then `SatisfiesMeasureComparison B Y`. -/
theorem lemma_N_reduction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hdim : 1 ≤ Module.finrank ℝ E) {B : Set E} (hB : IsConvexBody B)
    {Y : Finset E} (hY : (Y : Set E) ⊆ frontier B)
    (hRed : HasReduction B Y) :
    SatisfiesMeasureComparison B Y := by
  -- Choose a minimum-cardinality reduction `R ⊆ Y`
  have hex : ∃ k : ℕ, ∃ R : Finset E, R.card = k ∧ R ⊆ Y ∧
      minLights B (R : Set E) = minLights B (Y : Set E) ∧ NoLitTriple B (R : Set E) := by
    obtain ⟨R₀, hR₀Y, hR₀m, hR₀nt⟩ := hRed
    exact ⟨R₀.card, R₀, rfl, hR₀Y, hR₀m, hR₀nt⟩
  obtain ⟨R, hRcard, hRY, hRm, hRnt⟩ := Nat.find_spec hex
  have hR_front : (R : Set E) ⊆ frontier B := (Finset.coe_subset.mpr hRY).trans hY
  -- `R` is in convex position (`R ⊆ ext(conv R)`)
  have hR_convpos : (R : Set E) ⊆ (convexHull ℝ (R : Set E)).extremePoints ℝ := by
    intro r hr
    refine mem_extremePoints_convexHull_of_not_mem_erase hr fun hmem => ?_
    have hconv : (R : Set E) ⊆ convexHull ℝ ((R.erase r : Finset E) : Set E) := by
      intro x hx
      by_cases hxr : x = r
      · exact hxr ▸ hmem
      · exact subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hxr, hx⟩))
    have hm_eq : minLights B ((R.erase r : Finset E) : Set E) = minLights B (R : Set E) :=
      minLights_eq_of_subset_convexHull hdim hB (Finset.erase_subset r R)
        (hR_front.trans hB.frontier_subset) hconv
    have hnt_er : NoLitTriple B ((R.erase r : Finset E) : Set E) :=
      fun u a ha b hb c hc =>
        hRnt u a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb)
          c (Finset.mem_of_mem_erase hc)
    have hlt : (R.erase r).card < Nat.find hex :=
      hRcard ▸ Finset.card_erase_lt_of_mem hr
    exact Nat.find_min hex hlt ⟨R.erase r, rfl, (Finset.erase_subset r R).trans hRY,
      hm_eq.trans hRm, hnt_er⟩
  constructor
  · -- Part 1: `m(Y) ≤ V_μ(Y)`
    intro μ hprob hμ
    rw [← hRm]
    exact (FiniteCount.envelope_ge_minLights hdim hB hR_front hRnt μ hμ).trans
      (translateEnvelope_mono μ (Finset.coe_subset.mpr hRY) Y.finite_toSet)
  · -- Part 2: strict uniform gap when two extreme points of `conv Y` are compatible
    rintro ⟨v₁, hv₁, v₂, hv₂, hv12⟩
    by_cases hRcompat : ∃ x ∈ R, ∃ y ∈ R, AreCompatible B x y
    · -- Case A: `R` contains a compatible pair
      obtain ⟨δ, hδ, hgap⟩ := UniformGap.uniform_measure_gap_convex_position
        hdim hB hR_front hR_convpos hRnt hRcompat
      refine ⟨δ, hδ, fun μ hprob hμ => ?_⟩
      rw [← hRm]
      exact (hgap μ hprob hμ).trans
        (translateEnvelope_mono μ (Finset.coe_subset.mpr hRY) Y.finite_toSet)
    · -- Case B: `R` is pairwise incompatible (hence pairwise antipodal)
      push Not at hRcompat
      have hRant : ∀ x ∈ R, ∀ y ∈ R, x ≠ y → AreAntipodal B x y := fun x hx y hy hxy =>
        (not_areCompatible_iff_areAntipodal hB (hR_front hx) (hR_front hy) hxy).mp
          (hRcompat x hx y hy)
      have hex_out : ∃ v ∈ (convexHull ℝ (Y : Set E)).extremePoints ℝ, v ∉ R := by
        by_cases h1 : v₁ ∈ R
        · exact ⟨v₂, hv₂, fun h2 => hRcompat v₁ h1 v₂ h2 hv12⟩
        · exact ⟨v₁, hv₁, h1⟩
      obtain ⟨v, hv_ext, hv_notR⟩ := hex_out
      have hvY : v ∈ Y := extremePoints_convexHull_subset hv_ext
      have hYne : Y.Nonempty := ⟨v, hvY⟩
      obtain ⟨ℓ, hℓ_max⟩ := FiniteCount.exists_strict_max_linear_of_extreme hvY hv_ext
      have hT_iff : ∀ y ∈ Y, y ∈ ({v} : Finset E) ↔ ∀ z ∈ Y, ℓ.toLinearMap z ≤ ℓ.toLinearMap y := by
        intro y hy
        simp only [Finset.mem_singleton, ContinuousLinearMap.coe_coe]
        constructor
        · intro hyv z hz
          rw [hyv]
          by_cases hzv : z = v
          · rw [hzv]
          · exact (hℓ_max z hz hzv).le
        · intro hall
          by_contra hyv
          linarith [hall v hvY, hℓ_max y hy hyv]
      have hTQ : ({v} : Finset E) ∩ R = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        obtain ⟨hxv, hxR⟩ := Finset.mem_inter.mp hx
        exact hv_notR (Finset.mem_singleton.mp hxv ▸ hxR)
      obtain ⟨γ, hγ, hbound⟩ := MeasurePass.lemma_N_threshold hB hRY hYne 0 le_rfl
        (fun G _ => by simp) ℓ.toLinearMap {v} (Finset.singleton_nonempty v)
        hT_iff (Finset.singleton_subset_iff.mpr hvY) 1 one_pos
        (fun G _ => by
          rw [hTQ]
          have h1 : (G + (∅ : Finset E)).card = 0 := by simp
          have h2 : (G + ({v} : Finset E)).card = G.card := by
            have heq : G + ({v} : Finset E) = G.image (· + v) := by
              ext z; simp only [Finset.mem_add, Finset.mem_singleton, Finset.mem_image]
              constructor
              · rintro ⟨g, hg, _, rfl, rfl⟩; exact ⟨g, hg, rfl⟩
              · rintro ⟨g, hg, rfl⟩; exact ⟨g, hg, v, rfl, rfl⟩
            rw [heq, Finset.card_image_of_injective _ (add_left_injective v)]
          rw [h1, h2]; simp)
      refine ⟨γ, hγ, fun μ hprob hμ => ?_⟩
      have h1 := hbound μ hprob hμ
      have hV_R : translateEnvelope μ (R : Set E) = (R.card : ℝ) :=
        translateEnvelope_eq_card_of_pairwise_antipodal hB (hR_front.trans hB.frontier_subset)
          hRant μ hμ
      have hm_R : minLights B (R : Set E) = R.card :=
        minLights_eq_card_of_pairwise_antipodal hdim hB hR_front hRant
      rw [← hRm, hm_R, ← hV_R]
      linarith

/-! ### Section 2: Product illumination, covers, partitions, criticality, and `P_4` structure -/

section ProductAndP4

private theorem areCompatible_symm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {x y : E} (h : AreCompatible K x y) : AreCompatible K y x :=
  ⟨h.1.symm, let ⟨u, h1, h2⟩ := h.2; ⟨u, h2, h1⟩⟩

/-- Boundary points in both factors give boundary points in the product body. -/
private theorem frontier_prod_of_mem_frontier {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {K₁ : Set E₁} {K₂ : Set E₂} (hK₁ : IsConvexBody K₁) (hK₂ : IsConvexBody K₂)
    {x : E₁} {s : E₂} (hx : x ∈ frontier K₁) (hs : s ∈ frontier K₂) :
    (x, s) ∈ frontier (K₁ ×ˢ K₂) := by
  rw [(hK₁.prod hK₂).frontier_eq_sdiff, interior_prod_eq]
  exact ⟨⟨hK₁.frontier_subset hx, hK₂.frontier_subset hs⟩, fun h => hx.2 h.1⟩

/-- Product subset boundary helper. -/
private theorem subset_frontier_prod {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {K₁ : Set E₁} {K₂ : Set E₂} (hK₁ : IsConvexBody K₁) (hK₂ : IsConvexBody K₂)
    {X : Finset E₁} {S : Finset E₂}
    (hX : (X : Set E₁) ⊆ frontier K₁) (hS : (S : Set E₂) ⊆ frontier K₂)
    {Y : Finset (E₁ × E₂)} (hY : Y ⊆ X ×ˢ S) :
    (Y : Set (E₁ × E₂)) ⊆ frontier (K₁ ×ˢ K₂) := by
  intro p hp
  have hmem := Finset.mem_product.mp (hY hp)
  exact frontier_prod_of_mem_frontier hK₁ hK₂ (hX hmem.1) (hS hmem.2)

/-- Product illumination splits coordinatewise on boundary points. -/
private theorem illuminates_prod_iff {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {K₁ : Set E₁} {K₂ : Set E₂} (hK₁ : IsConvexBody K₁) (hK₂ : IsConvexBody K₂)
    {x : E₁} {s : E₂} (hx : x ∈ frontier K₁) (hs : s ∈ frontier K₂)
    (u : E₁ × E₂) :
    Illuminates (K₁ ×ˢ K₂) u (x, s) ↔ Illuminates K₁ u.1 x ∧ Illuminates K₂ u.2 s := by
  constructor
  · rintro ⟨_, r, hr, hmem⟩
    rw [interior_prod_eq] at hmem
    have hu1 : u.1 ≠ 0 := by
      intro h0; have := hmem.1; simp [h0] at this; exact hx.2 this
    have hu2 : u.2 ≠ 0 := by
      intro h0; have := hmem.2; simp [h0] at this; exact hs.2 this
    exact ⟨⟨hu1, r, hr, hmem.1⟩, ⟨hu2, r, hr, hmem.2⟩⟩
  · rintro ⟨⟨hu1, r₁, hr₁, h₁⟩, ⟨_, r₂, hr₂, h₂⟩⟩
    let r := min r₁ r₂
    have hr : 0 < r := lt_min hr₁ hr₂
    refine ⟨fun h0 => hu1 (congrArg Prod.fst h0), r, hr, ?_⟩
    rw [interior_prod_eq]
    exact ⟨Illuminates.mono hK₁.1 (hK₁.frontier_subset hx) hr₁ h₁ hr (min_le_left _ _),
      Illuminates.mono hK₂.1 (hK₂.frontier_subset hs) hr₂ h₂ hr (min_le_right _ _)⟩

/-- A subset `T ⊆ X ×ˢ S` is lit in `K₁ ×ˢ K₂` iff its two projections are lit in `K₁` and `K₂`. -/
private theorem isLitSet_prod_iff {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [DecidableEq E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [DecidableEq E₂]
    {K₁ : Set E₁} {K₂ : Set E₂} (hK₁ : IsConvexBody K₁) (hK₂ : IsConvexBody K₂)
    {X : Finset E₁} {S : Finset E₂}
    (hX : (X : Set E₁) ⊆ frontier K₁) (hS : (S : Set E₂) ⊆ frontier K₂)
    {T : Finset (E₁ × E₂)} (hT : T ⊆ X ×ˢ S) :
    IsLitSet (K₁ ×ˢ K₂) (T : Set (E₁ × E₂)) ↔
      IsLitSet K₁ ((T.image Prod.fst : Finset E₁) : Set E₁) ∧
      IsLitSet K₂ ((T.image Prod.snd : Finset E₂) : Set E₂) := by
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨⟨u.1, fun x hx => ?_⟩, ⟨u.2, fun s hs => ?_⟩⟩
    · rw [Finset.mem_coe, Finset.mem_image] at hx
      obtain ⟨p, hpT, rfl⟩ := hx
      have hp := Finset.mem_product.mp (hT hpT)
      exact ((illuminates_prod_iff hK₁ hK₂ (hX hp.1) (hS hp.2) u).mp (hu p hpT)).1
    · rw [Finset.mem_coe, Finset.mem_image] at hs
      obtain ⟨p, hpT, rfl⟩ := hs
      have hp := Finset.mem_product.mp (hT hpT)
      exact ((illuminates_prod_iff hK₁ hK₂ (hX hp.1) (hS hp.2) u).mp (hu p hpT)).2
  · rintro ⟨⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩⟩
    refine ⟨(u₁, u₂), fun p hpT => ?_⟩
    have hp := Finset.mem_product.mp (hT hpT)
    exact (illuminates_prod_iff hK₁ hK₂ (hX hp.1) (hS hp.2) (u₁, u₂)).mpr
      ⟨hu₁ p.1 (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hpT)),
       hu₂ p.2 (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hpT))⟩

/-- Any single boundary point of a convex body is a lit singleton. -/
private theorem isLitSet_singleton_of_frontier {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : IsConvexBody K) {x : E} (hx : x ∈ frontier K) :
    IsLitSet K ({x} : Set E) := by
  obtain ⟨p, hp⟩ := hK.2.2
  have hxp : x ≠ p := fun h => hx.2 (h ▸ hp)
  refine ⟨p - x, fun y hy => ?_⟩
  rcases Set.mem_singleton_iff.mp hy with rfl
  exact illuminates_sub_of_mem_interior hxp hp

/-- Compatibility in `K₁ ×ˢ K₂` splits coordinatewise. -/
private theorem areCompatible_prod_iff {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {K₁ : Set E₁} {K₂ : Set E₂} (hK₁ : IsConvexBody K₁) (hK₂ : IsConvexBody K₂)
    {x₁ x₂ : E₁} {s₁ s₂ : E₂}
    (hx₁ : x₁ ∈ frontier K₁) (hx₂ : x₂ ∈ frontier K₁)
    (hs₁ : s₁ ∈ frontier K₂) (hs₂ : s₂ ∈ frontier K₂)
    (hne : (x₁, s₁) ≠ (x₂, s₂)) :
    AreCompatible (K₁ ×ˢ K₂) (x₁, s₁) (x₂, s₂) ↔
      (x₁ = x₂ ∨ AreCompatible K₁ x₁ x₂) ∧ (s₁ = s₂ ∨ AreCompatible K₂ s₁ s₂) := by
  constructor
  · rintro ⟨_, u, hu1, hu2⟩
    have h1 := (illuminates_prod_iff hK₁ hK₂ hx₁ hs₁ u).mp hu1
    have h2 := (illuminates_prod_iff hK₁ hK₂ hx₂ hs₂ u).mp hu2
    refine ⟨?_, ?_⟩
    · by_cases hx : x₁ = x₂
      · exact Or.inl hx
      · exact Or.inr ⟨hx, u.1, h1.1, h2.1⟩
    · by_cases hs : s₁ = s₂
      · exact Or.inl hs
      · exact Or.inr ⟨hs, u.2, h1.2, h2.2⟩
  · rintro ⟨hx, hs⟩
    have hu1 : ∃ u₁, Illuminates K₁ u₁ x₁ ∧ Illuminates K₁ u₁ x₂ := by
      rcases hx with rfl | ⟨_, u₁, h1, h2⟩
      · obtain ⟨u₁, hu₁⟩ := isLitSet_singleton_of_frontier hK₁ hx₁
        exact ⟨u₁, hu₁ x₁ rfl, hu₁ x₁ rfl⟩
      · exact ⟨u₁, h1, h2⟩
    have hu2 : ∃ u₂, Illuminates K₂ u₂ s₁ ∧ Illuminates K₂ u₂ s₂ := by
      rcases hs with rfl | ⟨_, u₂, h1, h2⟩
      · obtain ⟨u₂, hu₂⟩ := isLitSet_singleton_of_frontier hK₂ hs₁
        exact ⟨u₂, hu₂ s₁ rfl, hu₂ s₁ rfl⟩
      · exact ⟨u₂, h1, h2⟩
    obtain ⟨u₁, h1a, h1b⟩ := hu1
    obtain ⟨u₂, h2a, h2b⟩ := hu2
    exact ⟨hne, (u₁, u₂),
      (illuminates_prod_iff hK₁ hK₂ hx₁ hs₁ (u₁, u₂)).mpr ⟨h1a, h2a⟩,
      (illuminates_prod_iff hK₁ hK₂ hx₂ hs₂ (u₁, u₂)).mpr ⟨h1b, h2b⟩⟩

/-- Triangle-freeness of `compatGraph K X` implies `NoLitTriple K X`. -/
private theorem noLitTriple_of_isTriangleFree {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {X : Finset E} (hTF : IsTriangleFree (compatGraph K X)) :
    NoLitTriple K (X : Set E) := by
  intro u x hx y hy z hz hux huy huz
  by_contra h
  push Not at h
  obtain ⟨hxy, hxz, hyz⟩ := h
  have hab : (compatGraph K X).Adj ⟨x, hx⟩ ⟨y, hy⟩ := ⟨hxy, u, hux, huy⟩
  have hbc : (compatGraph K X).Adj ⟨y, hy⟩ ⟨z, hz⟩ := ⟨hyz, u, huy, huz⟩
  have hac : (compatGraph K X).Adj ⟨x, hx⟩ ⟨z, hz⟩ := ⟨hxz, u, hux, huz⟩
  exact hTF ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩ hab hbc hac

/-- Upper bound on `minLights` from a list of lit subsets covering `Z`. -/
private theorem minLights_le_of_list_lit_cover {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : Set E} {Z : Finset E} (L : List (Finset E))
    (hL : ∀ C ∈ L, IsLitSet B (C : Set E))
    (hcov : ∀ z ∈ Z, ∃ C ∈ L, z ∈ C) :
    minLights B (Z : Set E) ≤ L.length := by
  have hch : ∀ C : {C // C ∈ L}, ∃ u : E, ∀ x ∈ C.1, Illuminates B u x :=
    fun C => hL C.1 C.2
  choose dir hdir using hch
  let U : Finset E := (L.attach.map dir).toFinset
  have hU_card : U.card ≤ L.length := by
    calc U.card ≤ (L.attach.map dir).length := List.toFinset_card_le _
      _ = L.length := by simp
  refine (minLights_le_of_illuminatesSet (U := U) ?_).trans hU_card
  intro z hz
  obtain ⟨C, hCL, hzC⟩ := hcov z hz
  refine ⟨dir ⟨C, hCL⟩, List.mem_toFinset.mpr ?_, hdir ⟨C, hCL⟩ z hzC⟩
  exact List.mem_map.mpr ⟨⟨C, hCL⟩, List.mem_attach L ⟨C, hCL⟩, rfl⟩

/-- Upper bound `minLights B Z ≤ L.length + #(Z \ W)` when `L` covers `W` with lit sets. -/
private theorem minLights_le_add_sdiff {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
    {B : Set E} (hB : IsConvexBody B) {Z W : Finset E} (hZ : (Z : Set E) ⊆ frontier B)
    (L : List (Finset E)) (hL : ∀ C ∈ L, IsLitSet B (C : Set E))
    (hW : ∀ w ∈ W, ∃ C ∈ L, w ∈ C) :
    minLights B (Z : Set E) ≤ L.length + (Z \ W).card := by
  let L' : List (Finset E) := L ++ (Z \ W).toList.map (fun z => ({z} : Finset E))
  have hL' : ∀ C ∈ L', IsLitSet B (C : Set E) := by
    intro C hC
    rcases List.mem_append.mp hC with h1 | h2
    · exact hL C h1
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp h2
      have hzZ : z ∈ Z := (Finset.mem_sdiff.mp (Finset.mem_toList.mp hz)).1
      simpa using isLitSet_singleton_of_frontier hB (hZ hzZ)
  have hcov : ∀ z ∈ Z, ∃ C ∈ L', z ∈ C := by
    intro z hz
    by_cases hzW : z ∈ W
    · obtain ⟨C, hCL, hzC⟩ := hW z hzW
      exact ⟨C, List.mem_append_left _ hCL, hzC⟩
    · have hzrem : z ∈ Z \ W := Finset.mem_sdiff.mpr ⟨hz, hzW⟩
      exact ⟨{z}, List.mem_append_right _ (List.mem_map.mpr ⟨z, Finset.mem_toList.mpr hzrem, rfl⟩),
        Finset.mem_singleton_self z⟩
  have hle := minLights_le_of_list_lit_cover L' hL' hcov
  simpa [L', Finset.length_toList] using hle

/-- Every finite boundary set `Z` admits a partition into `minLights B Z` nonempty lit classes. -/
private theorem exists_lit_partition_of_minLights {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [DecidableEq E]
    (hdim : 1 ≤ Module.finrank ℝ E) {B : Set E} (hB : IsConvexBody B)
    {Z : Finset E} (hZ : (Z : Set E) ⊆ frontier B) :
    ∃ P : Finset (Finset E),
      P.card = minLights B (Z : Set E) ∧
      (∀ C ∈ P, C.Nonempty ∧ C ⊆ Z ∧ IsLitSet B (C : Set E)) ∧
      (P : Set (Finset E)).PairwiseDisjoint id ∧
      P.biUnion id = Z := by
  obtain ⟨U, hUcard, hU⟩ := exists_minLights_attained hdim hB (hZ.trans hB.frontier_subset)
  have hch : ∀ z : Z, ∃ u ∈ U, Illuminates B u z.1 := fun z => hU z.1 z.2
  choose g hgU hgill using hch
  let fib (u : E) : Finset E := Z.filter (fun z => ∃ hz : z ∈ Z, g ⟨z, hz⟩ = u)
  have hfib_ne : ∀ u ∈ U, (fib u).Nonempty := by
    intro u hu
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hU' : IlluminatesSet B (U.erase u) (Z : Set E) := by
      intro z hz
      refine ⟨g ⟨z, hz⟩, Finset.mem_erase.mpr ⟨fun hgu => ?_, hgU ⟨z, hz⟩⟩, hgill ⟨z, hz⟩⟩
      have : z ∈ fib u := Finset.mem_filter.mpr ⟨hz, hz, hgu⟩
      rw [hemp] at this; exact Finset.notMem_empty z this
    have hle := minLights_le_of_illuminatesSet hU'
    have hlt : (U.erase u).card < U.card := Finset.card_erase_lt_of_mem hu
    omega
  have hfib_disj : ∀ u₁ ∈ U, ∀ u₂ ∈ U, u₁ ≠ u₂ → Disjoint (fib u₁) (fib u₂) := by
    intro u₁ _ u₂ _ hne
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    obtain ⟨_, hz, h1⟩ := Finset.mem_filter.mp hz1
    obtain ⟨_, _, h2⟩ := Finset.mem_filter.mp hz2
    exact hne (h1.symm.trans h2)
  have hfib_inj : Set.InjOn fib (U : Set E) := by
    intro u₁ hu₁ u₂ hu₂ heq
    by_contra hne
    obtain ⟨z, hz⟩ := hfib_ne u₁ hu₁
    exact Finset.disjoint_left.mp (hfib_disj u₁ hu₁ u₂ hu₂ hne) hz (heq ▸ hz)
  refine ⟨U.image fib, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn hfib_inj, hUcard]
  · intro C hC
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hC
    refine ⟨hfib_ne u hu, Finset.filter_subset _ _, ⟨u, fun z hz => ?_⟩⟩
    obtain ⟨_, hzZ, hgu⟩ := Finset.mem_filter.mp hz
    exact hgu ▸ hgill ⟨z, hzZ⟩
  · intro C₁ hC₁ C₂ hC₂ hne
    obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hC₁)
    obtain ⟨u₂, hu₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hC₂)
    exact hfib_disj u₁ hu₁ u₂ hu₂ (fun h => hne (congrArg fib h))
  · ext z
    simp only [Finset.mem_biUnion, Finset.mem_image, id_eq]
    constructor
    · rintro ⟨C, ⟨u, _, rfl⟩, hz⟩; exact (Finset.mem_filter.mp hz).1
    · intro hz
      exact ⟨fib (g ⟨z, hz⟩), ⟨g ⟨z, hz⟩, hgU ⟨z, hz⟩, rfl⟩, Finset.mem_filter.mpr ⟨hz, hz, rfl⟩⟩

/-- Deleting one point drops `minLights` by at most 1. -/
private theorem minLights_le_erase_add_one {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [DecidableEq E]
    (hdim : 1 ≤ Module.finrank ℝ E) {B : Set E} (hB : IsConvexBody B)
    {Z : Finset E} (hZ : (Z : Set E) ⊆ frontier B) {e : E} (he : e ∈ Z) :
    minLights B (Z : Set E) ≤ minLights B ((Z.erase e : Finset E) : Set E) + 1 := by
  obtain ⟨U, hUcard, hU⟩ := exists_minLights_attained hdim hB
    ((Finset.coe_subset.mpr (Finset.erase_subset e Z)).trans (hZ.trans hB.frontier_subset))
  obtain ⟨u₀, hu₀⟩ := isLitSet_singleton_of_frontier hB (hZ he)
  have hcov : IlluminatesSet B (insert u₀ U) (Z : Set E) := by
    intro x hx
    by_cases hxe : x = e
    · subst hxe; exact ⟨u₀, Finset.mem_insert_self _ _, hu₀ x rfl⟩
    · obtain ⟨u, huU, hux⟩ := hU x (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hxe, hx⟩))
      exact ⟨u, Finset.mem_insert_of_mem huU, hux⟩
  calc minLights B (Z : Set E) ≤ (insert u₀ U).card := minLights_le_of_illuminatesSet hcov
    _ ≤ U.card + 1 := Finset.card_insert_le u₀ U
    _ = minLights B ((Z.erase e : Finset E) : Set E) + 1 := by rw [hUcard]

/-- A finite target set `Y` is critical in `B` if deleting any element strictly decreases `m`. -/
private def IsCritical {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
    (B : Set E) (Y : Finset E) : Prop :=
  ∀ e ∈ Y, minLights B ((Y.erase e : Finset E) : Set E) < minLights B (Y : Set E)

/-- Every finite boundary set `Y` contains a critical subset `Y'` with `m(Y') = m(Y)`. -/
private theorem exists_critical_subset {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [DecidableEq E]
    (hdim : 1 ≤ Module.finrank ℝ E) {B : Set E} (hB : IsConvexBody B)
    {Y : Finset E} (hY : (Y : Set E) ⊆ frontier B) :
    ∃ Y' : Finset E, Y' ⊆ Y ∧ minLights B (Y' : Set E) = minLights B (Y : Set E) ∧
      IsCritical B Y' := by
  have hex : ∃ k : ℕ, ∃ Y' : Finset E, Y'.card = k ∧ Y' ⊆ Y ∧
      minLights B (Y' : Set E) = minLights B (Y : Set E) :=
    ⟨Y.card, Y, rfl, Finset.Subset.rfl, rfl⟩
  obtain ⟨Y', hcard, hsub, hm⟩ := Nat.find_spec hex
  refine ⟨Y', hsub, hm, fun e he => ?_⟩
  have hle : minLights B ((Y'.erase e : Finset E) : Set E) ≤ minLights B (Y' : Set E) :=
    minLights_mono hdim hB ((Finset.coe_subset.mpr hsub).trans (hY.trans hB.frontier_subset))
      (Finset.coe_subset.mpr (Finset.erase_subset e Y'))
  refine lt_of_le_of_ne hle fun heq => ?_
  have hlt : (Y'.erase e).card < Nat.find hex := hcard ▸ Finset.card_erase_lt_of_mem he
  exact Nat.find_min hex hlt ⟨Y'.erase e, rfl, (Finset.erase_subset e Y').trans hsub, heq.trans hm⟩

/-- On a critical set, deleting any element drops `minLights` by exactly 1. -/
private theorem IsCritical.minLights_erase {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [DecidableEq E]
    (hdim : 1 ≤ Module.finrank ℝ E) {B : Set E} (hB : IsConvexBody B)
    {Y : Finset E} (hY : (Y : Set E) ⊆ frontier B) (hCrit : IsCritical B Y)
    {e : E} (he : e ∈ Y) :
    minLights B ((Y.erase e : Finset E) : Set E) = minLights B (Y : Set E) - 1 := by
  have h1 := hCrit e he
  have h2 := minLights_le_erase_add_one hdim hB hY he
  omega

/-- Bundled structure for a four-vertex path `P_4` (`b - a - c - d`) on `S ⊆ frontier K₂`. -/
private structure P4Data {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (K₂ : Set E₂) (S : Finset E₂) where
  b : E₂
  a : E₂
  c : E₂
  d : E₂
  hb : b ∈ S
  ha : a ∈ S
  hc : c ∈ S
  hd : d ∈ S
  hS_mem : ∀ s : E₂, s ∈ S ↔ s = b ∨ s = a ∨ s = c ∨ s = d
  hba_ne : b ≠ a
  hbc_ne : b ≠ c
  hbd_ne : b ≠ d
  hac_ne : a ≠ c
  had_ne : a ≠ d
  hcd_ne : c ≠ d
  hba : AreCompatible K₂ b a
  hac : AreCompatible K₂ a c
  hcd : AreCompatible K₂ c d
  hbc_not : ¬ AreCompatible K₂ b c
  hbd_not : ¬ AreCompatible K₂ b d
  had_not : ¬ AreCompatible K₂ a d

/-- Reversing the orientation of `P_4`: `(b, a, c, d) ↦ (d, c, a, b)`. -/
private def P4Data.rev {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {K₂ : Set E₂} {S : Finset E₂} (P : P4Data K₂ S) : P4Data K₂ S where
  b := P.d
  a := P.c
  c := P.a
  d := P.b
  hb := P.hd
  ha := P.hc
  hc := P.ha
  hd := P.hb
  hS_mem := fun s => (P.hS_mem s).trans (by tauto)
  hba_ne := P.hcd_ne.symm
  hbc_ne := P.had_ne.symm
  hbd_ne := P.hbd_ne.symm
  hac_ne := P.hac_ne.symm
  had_ne := P.hbc_ne.symm
  hcd_ne := P.hba_ne.symm
  hba := areCompatible_symm P.hcd
  hac := areCompatible_symm P.hac
  hcd := areCompatible_symm P.hba
  hbc_not := fun h => P.had_not (areCompatible_symm h)
  hbd_not := fun h => P.hbd_not (areCompatible_symm h)
  had_not := fun h => P.hbc_not (areCompatible_symm h)

/-- Extract `P4Data` from `IsFourVertexPath (compatGraph K₂ S)`. -/
private noncomputable def P4Data.of_isFourVertexPath {E₂ : Type*}
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {K₂ : Set E₂} {S : Finset E₂} (hP4 : IsFourVertexPath (compatGraph K₂ S)) :
    P4Data K₂ S := by
  let e := (Classical.choice hP4).symm
  have hinj : ∀ i j : Fin 4, (e i).1 = (e j).1 → i = j :=
    fun i j h => e.injective (Subtype.ext h)
  have hadj : ∀ i j : Fin 4, AreCompatible K₂ (e i).1 (e j).1 ↔ pathGraph4.Adj i j :=
    fun i j => e.map_rel_iff
  refine {
    b := (e 0).1
    a := (e 1).1
    c := (e 2).1
    d := (e 3).1
    hb := (e 0).2
    ha := (e 1).2
    hc := (e 2).2
    hd := (e 3).2
    hS_mem := fun x => by
      constructor
      · intro hx
        have h1 := congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)
        generalize hi : e.symm ⟨x, hx⟩ = i at h1
        fin_cases i
        · exact Or.inl h1.symm
        · exact Or.inr (Or.inl h1.symm)
        · exact Or.inr (Or.inr (Or.inl h1.symm))
        · exact Or.inr (Or.inr (Or.inr h1.symm))
      · rintro (rfl | rfl | rfl | rfl)
        · exact (e 0).2
        · exact (e 1).2
        · exact (e 2).2
        · exact (e 3).2
    hba_ne := fun h => absurd (hinj 0 1 h) (by decide)
    hbc_ne := fun h => absurd (hinj 0 2 h) (by decide)
    hbd_ne := fun h => absurd (hinj 0 3 h) (by decide)
    hac_ne := fun h => absurd (hinj 1 2 h) (by decide)
    had_ne := fun h => absurd (hinj 1 3 h) (by decide)
    hcd_ne := fun h => absurd (hinj 2 3 h) (by decide)
    hba := (hadj 0 1).mpr (Or.inl rfl)
    hac := (hadj 1 2).mpr (Or.inl rfl)
    hcd := (hadj 2 3).mpr (Or.inl rfl)
    hbc_not := fun h => by have := (hadj 0 2).mp h; simp [pathGraph4] at this
    hbd_not := fun h => by have := (hadj 0 3).mp h; simp [pathGraph4] at this
    had_not := fun h => by have := (hadj 1 3).mp h; simp [pathGraph4] at this
  }

/-- Exact characterization of lit subsets of `P_4`: `T ⊆ S` is lit iff `T` is contained in one of
the three edges `{b, a}`, `{a, c}`, `{c, d}`. -/
private theorem P4Data.isLitSet_iff {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [DecidableEq E₂] {K₂ : Set E₂} {S : Finset E₂} (P : P4Data K₂ S)
    {T : Finset E₂} (hTS : T ⊆ S) :
    IsLitSet K₂ (T : Set E₂) ↔
      T ⊆ ({P.b, P.a} : Finset E₂) ∨ T ⊆ ({P.a, P.c} : Finset E₂) ∨
      T ⊆ ({P.c, P.d} : Finset E₂) := by
  constructor
  · rintro ⟨u, hu⟩
    by_cases hb : P.b ∈ T
    · refine Or.inl fun s hs => ?_
      rcases (P.hS_mem s).mp (hTS hs) with rfl | rfl | rfl | rfl
      · simp
      · simp
      · exact (P.hbc_not ⟨P.hbc_ne, u, hu P.b hb, hu P.c hs⟩).elim
      · exact (P.hbd_not ⟨P.hbd_ne, u, hu P.b hb, hu P.d hs⟩).elim
    · by_cases hd : P.d ∈ T
      · refine Or.inr (Or.inr fun s hs => ?_)
        rcases (P.hS_mem s).mp (hTS hs) with rfl | rfl | rfl | rfl
        · exact (hb hs).elim
        · exact (P.had_not ⟨P.had_ne, u, hu P.a hs, hu P.d hd⟩).elim
        · simp
        · simp
      · refine Or.inr (Or.inl fun s hs => ?_)
        rcases (P.hS_mem s).mp (hTS hs) with rfl | rfl | rfl | rfl
        · exact (hb hs).elim
        · simp
        · simp
        · exact (hd hs).elim
  · rintro (h | h | h)
    · obtain ⟨_, u, hub, hua⟩ := P.hba
      exact ⟨u, fun s hs => by
        rcases Finset.mem_insert.mp (h hs) with rfl | h2
        · exact hub
        · rw [Finset.mem_singleton.mp h2]; exact hua⟩
    · obtain ⟨_, u, hua, huc⟩ := P.hac
      exact ⟨u, fun s hs => by
        rcases Finset.mem_insert.mp (h hs) with rfl | h2
        · exact hua
        · rw [Finset.mem_singleton.mp h2]; exact huc⟩
    · obtain ⟨_, u, huc, hud⟩ := P.hcd
      exact ⟨u, fun s hs => by
        rcases Finset.mem_insert.mp (h hs) with rfl | h2
        · exact huc
        · rw [Finset.mem_singleton.mp h2]; exact hud⟩

/-- `P_4` has no lit triple. -/
private theorem P4Data.noLitTriple {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [DecidableEq E₂] {K₂ : Set E₂} {S : Finset E₂} (P : P4Data K₂ S) :
    NoLitTriple K₂ (S : Set E₂) := by
  intro u x hx y hy z hz hux huy huz
  have hlit : IsLitSet K₂ (({x, y, z} : Finset E₂) : Set E₂) :=
    ⟨u, fun t ht => by
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> assumption⟩
  have hsub : ({x, y, z} : Finset E₂) ⊆ S := by
    intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> assumption
  rcases (P.isLitSet_iff hsub).mp hlit with h | h | h <;> {
    have hx' := h (by simp : x ∈ ({x, y, z} : Finset E₂))
    have hy' := h (by simp : y ∈ ({x, y, z} : Finset E₂))
    have hz' := h (by simp : z ∈ ({x, y, z} : Finset E₂))
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx' hy' hz'
    rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl <;> rcases hz' with rfl | rfl <;> tauto
  }

/-- Every vertex of `P_4` is exposed in `conv S` (strictly maximizes a linear functional on `S`). -/
private theorem P4Data.exposed_linear {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [FiniteDimensional ℝ E₂] {K₂ : Set E₂} (hK₂ : IsConvexBody K₂)
    {S : Finset E₂} (hS : (S : Set E₂) ⊆ frontier K₂) (P : P4Data K₂ S)
    {s : E₂} (hs : s ∈ S) :
    ∃ ℓ : E₂ →L[ℝ] ℝ, ∀ t ∈ S, t ≠ s → ℓ t < ℓ s := by
  refine FiniteCount.exists_strict_max_linear_of_extreme hs ?_
  refine mem_extremePoints_convexHull_of_not_mem_erase hs fun hmem => ?_
  rw [Finset.convexHull_eq] at hmem
  obtain ⟨w, hw_nn, hw_sum, hw_eq⟩ := hmem
  let T₀ := (S.erase s).filter (fun t => 0 < w t)
  have htransfer : ∀ t ∈ T₀, ∀ u : E₂, Illuminates K₂ u t → Illuminates K₂ u s := by
    intro t ht u ⟨hu_ne, r, hr, hr_int⟩
    obtain ⟨ht_er, hwt⟩ := Finset.mem_filter.mp ht
    refine ⟨hu_ne, w t * r, mul_pos hwt hr, ?_⟩
    have hwt_lt : w t < 1 := by
      have hle : w t ≤ 1 := by linarith [Finset.single_le_sum hw_nn ht_er]
      refine lt_of_le_of_ne hle fun h1 => ?_
      have hrest0 : ∀ y ∈ (S.erase s).erase t, w y = 0 := by
        intro y hy
        have hsum_er : w t + ∑ z ∈ (S.erase s).erase t, w z = 1 := by
          rw [Finset.add_sum_erase _ _ ht_er]; exact hw_sum
        have hsum0 : ∑ z ∈ (S.erase s).erase t, w z = 0 := by linarith
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun z hz =>
          hw_nn z (Finset.mem_of_mem_erase hz))).mp hsum0 y hy
      have hst : s = t := by
        rw [← hw_eq, Finset.centerMass_eq_of_sum_1 _ id hw_sum, ← Finset.add_sum_erase _ _ ht_er,
          Finset.sum_eq_zero (fun y hy => by rw [hrest0 y hy, zero_smul]), add_zero, h1, one_smul]
        rfl
      exact (Finset.mem_erase.mp ht_er).1 hst.symm
    have h1m : 0 < 1 - w t := sub_pos.mpr hwt_lt
    let rest := (S.erase s).erase t
    have hrest_sum : ∑ y ∈ rest, w y = 1 - w t := by
      have := Finset.add_sum_erase (S.erase s) w ht_er; linarith
    let z : E₂ := (1 - w t)⁻¹ • ∑ y ∈ rest, w y • y
    have hzK : z ∈ K₂ := by
      have hsum1 : ∑ y ∈ rest, (1 - w t)⁻¹ * w y = 1 := by
        rw [← Finset.mul_sum, hrest_sum, inv_mul_cancel₀ h1m.ne']
      have hz_eq : z = ∑ y ∈ rest, ((1 - w t)⁻¹ * w y) • y := by
        dsimp [z]; rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun y _ => by rw [mul_smul]
      rw [hz_eq]
      exact hK₂.1.sum_mem (fun y hy => mul_nonneg (inv_nonneg.mpr h1m.le)
        (hw_nn y (Finset.mem_of_mem_erase hy))) hsum1
        (fun y hy => hK₂.frontier_subset (hS (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy))))
    have hseg : s + (w t * r) • u ∈ openSegment ℝ (t + r • u) z := by
      refine ⟨w t, 1 - w t, hwt, h1m, by ring, ?_⟩
      have hsum' : w t • t + ∑ y ∈ rest, w y • y = s := by
        rw [← hw_eq, Finset.centerMass_eq_of_sum_1 _ id hw_sum, ← Finset.add_sum_erase _ _ ht_er]; rfl
      dsimp [z]
      rw [smul_add, smul_smul, ← mul_smul, mul_inv_cancel₀ h1m.ne', one_smul, ← hsum']; abel
    exact hK₂.1.openSegment_interior_closure_subset_interior hr_int (subset_closure hzK) hseg
  have hdeg1 : ∀ t ∈ T₀, AreCompatible K₂ t s ∧ ∀ v ∈ S, AreCompatible K₂ t v → v = s := by
    intro t ht
    have ht_er := (Finset.mem_filter.mp ht).1
    have hts : t ≠ s := (Finset.mem_erase.mp ht_er).1
    have htS : t ∈ S := Finset.mem_of_mem_erase ht_er
    obtain ⟨u₀, hu₀⟩ := isLitSet_singleton_of_frontier hK₂ (hS htS)
    refine ⟨⟨hts, u₀, hu₀ t rfl, htransfer t ht u₀ (hu₀ t rfl)⟩, fun v hvS ⟨htv, u, hut, huv⟩ => ?_⟩
    by_contra hvs
    rcases P.noLitTriple u t htS v hvS s hs hut huv (htransfer t ht u hut) with h | h | h
    · exact htv h
    · exact hts h
    · exact hvs h
  have hT0_card : 2 ≤ T₀.card := by
    by_contra hlt
    have hle1 : T₀.card ≤ 1 := by omega
    have hcard := Finset.card_le_one.mp hle1
    by_cases hne : T₀.Nonempty
    · obtain ⟨t, ht⟩ := hne
      have hsub : T₀ = {t} := Finset.eq_singleton_iff_unique_mem.mpr ⟨ht, fun y hy => hcard y hy t ht⟩
      have hwt1 : w t = 1 := by
        have hsum_T0 : ∑ y ∈ T₀, w y = 1 := by
          rw [← hw_sum]
          refine Finset.sum_subset (Finset.filter_subset _ _) fun y hy hny => ?_
          have hnot : ¬ (0 < w y) := fun hp => hny (Finset.mem_filter.mpr ⟨hy, hp⟩)
          linarith [hw_nn y hy]
        rw [hsub, Finset.sum_singleton] at hsum_T0; exact hsum_T0
      have ht_er := (Finset.mem_filter.mp ht).1
      have hrest0 : ∀ y ∈ (S.erase s).erase t, w y = 0 := by
        intro y hy
        have hsum_er : w t + ∑ z ∈ (S.erase s).erase t, w z = 1 := by
          rw [Finset.add_sum_erase _ _ ht_er]; exact hw_sum
        have hsum0 : ∑ z ∈ (S.erase s).erase t, w z = 0 := by linarith
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun z hz =>
          hw_nn z (Finset.mem_of_mem_erase hz))).mp hsum0 y hy
      have hst : s = t := by
        rw [← hw_eq, Finset.centerMass_eq_of_sum_1 _ id hw_sum, ← Finset.add_sum_erase _ _ ht_er,
          Finset.sum_eq_zero (fun y hy => by rw [hrest0 y hy, zero_smul]), add_zero, hwt1, one_smul]
        rfl
      exact (Finset.mem_erase.mp ht_er).1 hst.symm
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have h0 : ∑ y ∈ S.erase s, w y = 0 := Finset.sum_eq_zero fun y hy => by
        have hnot : ¬ (0 < w y) := fun hp => by
          have : y ∈ T₀ := Finset.mem_filter.mpr ⟨hy, hp⟩
          rw [hne] at this; exact Finset.notMem_empty y this
        linarith [hw_nn y hy]
      linarith
  obtain ⟨t₁, ht₁, t₂, ht₂, ht12⟩ := Finset.one_lt_card.mp (by omega : 1 < T₀.card)
  have ht₁S : t₁ ∈ S := Finset.mem_of_mem_erase (Finset.mem_filter.mp ht₁).1
  have ht₂S : t₂ ∈ S := Finset.mem_of_mem_erase (Finset.mem_filter.mp ht₂).1
  obtain ⟨hc1, hd1⟩ := hdeg1 t₁ ht₁
  obtain ⟨hc2, hd2⟩ := hdeg1 t₂ ht₂
  rcases (P.hS_mem s).mp hs with rfl | rfl | rfl | rfl
  · rcases (P.hS_mem t₁).mp ht₁S with rfl | rfl | rfl | rfl
    · exact hc1.1 rfl
    · rcases (P.hS_mem t₂).mp ht₂S with rfl | rfl | rfl | rfl
      · exact hc2.1 rfl
      · exact ht12 rfl
      · exact P.hbc_not (areCompatible_symm hc2)
      · exact P.hbd_not (areCompatible_symm hc2)
    · exact P.hbc_not (areCompatible_symm hc1)
    · exact P.hbd_not (areCompatible_symm hc1)
  · rcases (P.hS_mem t₁).mp ht₁S with rfl | rfl | rfl | rfl
    · rcases (P.hS_mem t₂).mp ht₂S with rfl | rfl | rfl | rfl
      · exact ht12 rfl
      · exact hc2.1 rfl
      · exact P.had_ne.symm (hd2 P.d P.hd P.hcd)
      · exact P.had_not (areCompatible_symm hc2)
    · exact hc1.1 rfl
    · exact P.had_ne.symm (hd1 P.d P.hd P.hcd)
    · exact P.had_not (areCompatible_symm hc1)
  · rcases (P.hS_mem t₁).mp ht₁S with rfl | rfl | rfl | rfl
    · exact P.hbc_not hc1
    · exact P.hbc_ne (hd1 P.b P.hb (areCompatible_symm P.hba))
    · exact hc1.1 rfl
    · rcases (P.hS_mem t₂).mp ht₂S with rfl | rfl | rfl | rfl
      · exact P.hbc_not hc2
      · exact P.hbc_ne (hd2 P.b P.hb (areCompatible_symm P.hba))
      · exact hc2.1 rfl
      · exact ht12 rfl
  · rcases (P.hS_mem t₁).mp ht₁S with rfl | rfl | rfl | rfl
    · exact P.hbd_not hc1
    · exact P.had_not hc1
    · rcases (P.hS_mem t₂).mp ht₂S with rfl | rfl | rfl | rfl
      · exact P.hbd_not hc2
      · exact P.had_not hc2
      · exact ht12 rfl
      · exact hc2.1 rfl
    · exact hc1.1 rfl

end ProductAndP4

/-! ### Section 3: Critical `P_4` structural analysis (`m ≥ 4`, `n ≥ 7`, `m = 4 → n ≤ 8`, triangle-free `n ≥ 9`) -/

section CriticalP4Analysis

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [DecidableEq E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [DecidableEq E₂]

/-- In a critical `Y ⊆ X ×ˢ S`, no row contains both `b` and `a`. -/
private theorem critical_no_row_ba
    (hdim : 1 ≤ Module.finrank ℝ (E₁ × E₂))
    {K₁ : Set E₁} {K₂ : Set E₂} (hK₁ : IsConvexBody K₁) (hK₂ : IsConvexBody K₂)
    {X : Finset E₁} {S : Finset E₂}
    (hX : (X : Set E₁) ⊆ frontier K₁) (hS : (S : Set E₂) ⊆ frontier K₂)
    (P : P4Data K₂ S) {Y : Finset (E₁ × E₂)} (hY : Y ⊆ X ×ˢ S)
    (hCrit : IsCritical (K₁ ×ˢ K₂) Y) {x : E₁}
    (hxb : (x, P.b) ∈ Y) (hxa : (x, P.a) ∈ Y) : False := by
  have hY_fr := subset_frontier_prod hK₁ hK₂ hX hS hY
  have hB := hK₁.prod hK₂
  obtain ⟨Part, hPcard, hPprops, _, hPunion⟩ := exists_lit_partition_of_minLights hdim hB
    ((Finset.coe_subset.mpr (Finset.erase_subset (x, P.a) Y)).trans hY_fr)
  have hxb_er : (x, P.b) ∈ Y.erase (x, P.a) :=
    Finset.mem_erase.mpr ⟨fun h => P.hba_ne (congrArg Prod.snd h), hxb⟩
  rw [← hPunion] at hxb_er
  obtain ⟨C₀, hC₀P, hxbC₀⟩ := Finset.mem_biUnion.mp hxb_er
  have hC₀_sub : C₀ ⊆ X ×ˢ S :=
    ((hPprops C₀ hC₀P).2.1.trans (Finset.erase_subset _ _)).trans hY
  have hC₀_lit := (isLitSet_prod_iff hK₁ hK₂ hX hS hC₀_sub).mp (hPprops C₀ hC₀P).2.2
  have hC₀_snd_sub : C₀.image Prod.snd ⊆ ({P.b, P.a} : Finset E₂) := by
    have hsubS : C₀.image Prod.snd ⊆ S := by
      intro s hs; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hs
      exact (Finset.mem_product.mp (hC₀_sub hp)).2
    have hb_in : P.b ∈ C₀.image Prod.snd := Finset.mem_image.mpr ⟨(x, P.b), hxbC₀, rfl⟩
    rcases (P.isLitSet_iff hsubS).mp hC₀_lit.2 with h | h | h
    · exact h
    · have := h hb_in; simp [P.hba_ne, P.hbc_ne] at this
    · have := h hb_in; simp [P.hbc_ne, P.hbd_ne] at this
  have hins_lit : IsLitSet (K₁ ×ˢ K₂) ((insert (x, P.a) C₀ : Finset (E₁ × E₂)) : Set (E₁ × E₂)) := by
    have hins_sub : insert (x, P.a) C₀ ⊆ X ×ˢ S := Finset.insert_subset (hY hxa) hC₀_sub
    rw [isLitSet_prod_iff hK₁ hK₂ hX hS hins_sub]
    constructor
    · have hfst : (insert (x, P.a) C₀).image Prod.fst = C₀.image Prod.fst := by
        rw [Finset.image_insert]
        exact Finset.insert_eq_of_mem (Finset.mem_image.mpr ⟨(x, P.b), hxbC₀, rfl⟩)
      rw [hfst]; exact hC₀_lit.1
    · have hsnd_sub : (insert (x, P.a) C₀).image Prod.snd ⊆ ({P.b, P.a} : Finset E₂) := by
        rw [Finset.image_insert]
        exact Finset.insert_subset (by simp) hC₀_snd_sub
      have hsndS : (insert (x, P.a) C₀).image Prod.snd ⊆ S := by
        intro s hs; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hs
        exact (Finset.mem_product.mp (hins_sub hp)).2
      exact (P.isLitSet_iff hsndS).mpr (Or.inl hsnd_sub)
  let L : List (Finset (E₁ × E₂)) := (insert (x, P.a) C₀) :: (Part.erase C₀).toList
  have hL_lit : ∀ C ∈ L, IsLitSet (K₁ ×ˢ K₂) (C : Set (E₁ × E₂)) := by
    intro C hC
    rcases List.mem_cons.mp hC with rfl | hC'
    · exact hins_lit
    · exact (hPprops C (Finset.mem_of_mem_erase (Finset.mem_toList.mp hC'))).2.2
  have hcov : ∀ z ∈ Y, ∃ C ∈ L, z ∈ C := by
    intro z hz
    by_cases hza : z = (x, P.a)
    · subst hza; exact ⟨insert (x, P.a) C₀, List.mem_cons_self, Finset.mem_insert_self _ _⟩
    · have hzer : z ∈ Y.erase (x, P.a) := Finset.mem_erase.mpr ⟨hza, hz⟩
      rw [← hPunion] at hzer
      obtain ⟨C, hCP, hzC⟩ := Finset.mem_biUnion.mp hzer
      by_cases hCC0 : C = C₀
      · subst hCC0
        exact ⟨insert (x, P.a) C, List.mem_cons_self, Finset.mem_insert_of_mem hzC⟩
      · exact ⟨C, List.mem_cons_of_mem _ (Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hCC0, hCP⟩)), hzC⟩
  have hle := minLights_le_of_list_lit_cover L hL_lit hcov
  have hlen : L.length = Part.card := by
    have hpos : 1 ≤ Part.card := Finset.card_pos.mpr ⟨C₀, hC₀P⟩
    simp only [L, List.length_cons, Finset.length_toList, Finset.card_erase_of_mem hC₀P]
    omega
  rw [hlen, hPcard] at hle
  have hlt := hCrit (x, P.a) hxa
  omega

/-- No row contains both `d` and `c` (by reversing `P_4`). -/
private theorem critical_no_row_dc
    (hdim : 1 ≤ Module.finrank ℝ (E₁ × E₂))
    {K₁ : Set E₁} {K₂ : Set E₂} (hK₁ : IsConvexBody K₁) (hK₂ : IsConvexBody K₂)
    {X : Finset E₁} {S : Finset E₂}
    (hX : (X : Set E₁) ⊆ frontier K₁) (hS : (S : Set E₂) ⊆ frontier K₂)
    (P : P4Data K₂ S) {Y : Finset (E₁ × E₂)} (hY : Y ⊆ X ×ˢ S)
    (hCrit : IsCritical (K₁ ×ˢ K₂) Y) {x : E₁}
    (hxd : (x, P.d) ∈ Y) (hxc : (x, P.c) ∈ Y) : False :=
  critical_no_row_ba hdim hK₁ hK₂ hX hS P.rev hY hCrit hxd hxc

omit [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂] in
/-- Any lit subset `C ⊆ X ×ˢ S` meets at most 2 rows (when `X` has no lit triple). -/
private theorem lit_fst_card_le_two
    {K₁ : Set E₁} {K₂ : Set E₂} (hK₁ : IsConvexBody K₁) (hK₂ : IsConvexBody K₂)
    {X : Finset E₁} {S : Finset E₂}
    (hX : (X : Set E₁) ⊆ frontier K₁) (hS : (S : Set E₂) ⊆ frontier K₂)
    (hNoT : NoLitTriple K₁ (X : Set E₁))
    {C : Finset (E₁ × E₂)} (hC : C ⊆ X ×ˢ S) (hClit : IsLitSet (K₁ ×ˢ K₂) (C : Set (E₁ × E₂))) :
    (C.image Prod.fst).card ≤ 2 := by
  obtain ⟨⟨u₁, hu₁⟩, _⟩ := (isLitSet_prod_iff hK₁ hK₂ hX hS hC).mp hClit
  by_contra hgt
  push Not at hgt
  obtain ⟨x₁, hx₁, x₂, hx₂, x₃, hx₃, h12, h13, h23⟩ := Finset.two_lt_card.mp hgt
  have hmemX : ∀ x ∈ C.image Prod.fst, x ∈ X := fun x hx => by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx; exact (Finset.mem_product.mp (hC hp)).1
  rcases hNoT u₁ x₁ (hmemX x₁ hx₁) x₂ (hmemX x₂ hx₂) x₃ (hmemX x₃ hx₃)
    (hu₁ x₁ hx₁) (hu₁ x₂ hx₂) (hu₁ x₃ hx₃) with h | h | h
  · exact h12 h
  · exact h13 h
  · exact h23 h

/-- Any lit subset `C ⊆ Y` containing a `b`-entry has `C.card ≤ 2` (when `Y` is critical). -/
private theorem critical_lit_card_le_two_of_mem_b
    (hdim : 1 ≤ Module.finrank ℝ (E₁ × E₂))
    {K₁ : Set E₁} {K₂ : Set E₂} (hK₁ : IsConvexBody K₁) (hK₂ : IsConvexBody K₂)
    {X : Finset E₁} {S : Finset E₂}
    (hX : (X : Set E₁) ⊆ frontier K₁) (hS : (S : Set E₂) ⊆ frontier K₂)
    (hNoT : NoLitTriple K₁ (X : Set E₁))
    (P : P4Data K₂ S) {Y : Finset (E₁ × E₂)} (hY : Y ⊆ X ×ˢ S)
    (hCrit : IsCritical (K₁ ×ˢ K₂) Y)
    {C : Finset (E₁ × E₂)} (hCY : C ⊆ Y) (hClit : IsLitSet (K₁ ×ˢ K₂) (C : Set (E₁ × E₂)))
    {p₀ : E₁ × E₂} (hp₀ : p₀ ∈ C) (hp₀b : p₀.2 = P.b) :
    C.card ≤ 2 := by
  have hC_sub : C ⊆ X ×ˢ S := hCY.trans hY
  have hClit' := (isLitSet_prod_iff hK₁ hK₂ hX hS hC_sub).mp hClit
  have hsnd_sub : C.image Prod.snd ⊆ ({P.b, P.a} : Finset E₂) := by
    have hsubS : C.image Prod.snd ⊆ S := fun s hs => by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hs; exact (Finset.mem_product.mp (hC_sub hp)).2
    have hb_in : P.b ∈ C.image Prod.snd := Finset.mem_image.mpr ⟨p₀, hp₀, hp₀b⟩
    rcases (P.isLitSet_iff hsubS).mp hClit'.2 with h | h | h
    · exact h
    · have := h hb_in; simp [P.hba_ne, P.hbc_ne] at this
    · have := h hb_in; simp [P.hbc_ne, P.hbd_ne] at this
  have hinj : Set.InjOn Prod.fst (C : Set (E₁ × E₂)) := by
    intro p₁ hp₁ p₂ hp₂ hfst
    have h1 := hsnd_sub (Finset.mem_image_of_mem Prod.snd hp₁)
    have h2 := hsnd_sub (Finset.mem_image_of_mem Prod.snd hp₂)
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with h1b | h1a <;> rcases h2 with h2b | h2a
    · exact Prod.ext hfst (h1b.trans h2b.symm)
    · exfalso
      exact critical_no_row_ba hdim hK₁ hK₂ hX hS P hY hCrit
        (show (p₁.1, P.b) ∈ Y by rw [← h1b]; exact hCY hp₁)
        (show (p₁.1, P.a) ∈ Y by rw [hfst, ← h2a]; exact hCY hp₂)
    · exfalso
      exact critical_no_row_ba hdim hK₁ hK₂ hX hS P hY hCrit
        (show (p₂.1, P.b) ∈ Y by rw [← h2b]; exact hCY hp₂)
        (show (p₂.1, P.a) ∈ Y by rw [← hfst, ← h1a]; exact hCY hp₁)
    · exact Prod.ext hfst (h1a.trans h2a.symm)
  rw [← Finset.card_image_of_injOn hinj]
  exact lit_fst_card_le_two hK₁ hK₂ hX hS hNoT hC_sub hClit

/-- Any lit subset `C ⊆ Y` containing a `d`-entry has `C.card ≤ 2` (when `Y` is critical). -/
private theorem critical_lit_card_le_two_of_mem_d
    (hdim : 1 ≤ Module.finrank ℝ (E₁ × E₂))
    {K₁ : Set E₁} {K₂ : Set E₂} (hK₁ : IsConvexBody K₁) (hK₂ : IsConvexBody K₂)
    {X : Finset E₁} {S : Finset E₂}
    (hX : (X : Set E₁) ⊆ frontier K₁) (hS : (S : Set E₂) ⊆ frontier K₂)
    (hNoT : NoLitTriple K₁ (X : Set E₁))
    (P : P4Data K₂ S) {Y : Finset (E₁ × E₂)} (hY : Y ⊆ X ×ˢ S)
    (hCrit : IsCritical (K₁ ×ˢ K₂) Y)
    {C : Finset (E₁ × E₂)} (hCY : C ⊆ Y) (hClit : IsLitSet (K₁ ×ˢ K₂) (C : Set (E₁ × E₂)))
    {p₀ : E₁ × E₂} (hp₀ : p₀ ∈ C) (hp₀d : p₀.2 = P.d) :
    C.card ≤ 2 :=
  critical_lit_card_le_two_of_mem_b hdim hK₁ hK₂ hX hS hNoT P.rev hY hCrit hCY hClit hp₀ hp₀d

/-- Any lit subset `C ⊆ Y` has `C.card ≤ 4`; if `C.card ≥ 3`, then every entry has label `a` or `c`;
and if `C.card = 4`, then exactly 2 entries have label in `{a, b}`. -/
private theorem critical_lit_size_props
    (hdim : 1 ≤ Module.finrank ℝ (E₁ × E₂))
    {K₁ : Set E₁} {K₂ : Set E₂} (hK₁ : IsConvexBody K₁) (hK₂ : IsConvexBody K₂)
    {X : Finset E₁} {S : Finset E₂}
    (hX : (X : Set E₁) ⊆ frontier K₁) (hS : (S : Set E₂) ⊆ frontier K₂)
    (hNoT : NoLitTriple K₁ (X : Set E₁))
    (P : P4Data K₂ S) {Y : Finset (E₁ × E₂)} (hY : Y ⊆ X ×ˢ S)
    (hCrit : IsCritical (K₁ ×ˢ K₂) Y)
    {C : Finset (E₁ × E₂)} (hCY : C ⊆ Y) (hClit : IsLitSet (K₁ ×ˢ K₂) (C : Set (E₁ × E₂))) :
    C.card ≤ 4 ∧
    (3 ≤ C.card → ∀ p ∈ C, p.2 = P.a ∨ p.2 = P.c) ∧
    (C.card = 4 → (C.filter (fun p => p.2 = P.a ∨ p.2 = P.b)).card = 2) := by
  have hC_sub : C ⊆ X ×ˢ S := hCY.trans hY
  have hfst_le := lit_fst_card_le_two hK₁ hK₂ hX hS hNoT hC_sub hClit
  have hge3 : 3 ≤ C.card → ∀ p ∈ C, p.2 = P.a ∨ p.2 = P.c := by
    intro h3 p hp
    rcases (P.hS_mem p.2).mp (Finset.mem_product.mp (hC_sub hp)).2 with hb | ha | hc | hd
    · exfalso
      have := critical_lit_card_le_two_of_mem_b hdim hK₁ hK₂ hX hS hNoT P hY hCrit hCY hClit hp hb
      omega
    · exact Or.inl ha
    · exact Or.inr hc
    · exfalso
      have := critical_lit_card_le_two_of_mem_d hdim hK₁ hK₂ hX hS hNoT P hY hCrit hCY hClit hp hd
      omega
  have hle4 : C.card ≤ 4 := by
    by_cases h3 : 3 ≤ C.card
    · have hsub : C ⊆ (C.image Prod.fst) ×ˢ ({P.a, P.c} : Finset E₂) := by
        intro p hp
        refine Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, ?_⟩
        rcases hge3 h3 p hp with h | h <;> simp [h]
      calc C.card ≤ ((C.image Prod.fst) ×ˢ ({P.a, P.c} : Finset E₂)).card := Finset.card_le_card hsub
        _ = (C.image Prod.fst).card * ({P.a, P.c} : Finset E₂).card := Finset.card_product _ _
        _ ≤ 2 * 2 := Nat.mul_le_mul hfst_le (by rw [Finset.card_pair P.hac_ne])
        _ = 4 := rfl
    · omega
  refine ⟨hle4, hge3, fun h4 => ?_⟩
  let R := C.image Prod.fst
  have hR_le : R.card ≤ 2 := hfst_le
  have hsub : C ⊆ R ×ˢ ({P.a, P.c} : Finset E₂) := by
    intro p hp
    refine Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, ?_⟩
    rcases hge3 (by omega) p hp with h | h <;> simp [h]
  have hprod_le : (R ×ˢ ({P.a, P.c} : Finset E₂)).card ≤ 4 := by
    rw [Finset.card_product, Finset.card_pair P.hac_ne]; omega
  have hC_eq : C = R ×ˢ ({P.a, P.c} : Finset E₂) :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  have hR_eq2 : R.card = 2 := by
    have hprod_eq : (R ×ˢ ({P.a, P.c} : Finset E₂)).card = 4 := by rw [← hC_eq, h4]
    rw [Finset.card_product, Finset.card_pair P.hac_ne] at hprod_eq
    omega
  have hfilt : C.filter (fun p => p.2 = P.a ∨ p.2 = P.b) = R.image (fun x => (x, P.a)) := by
    ext p
    rw [Finset.mem_filter, Finset.mem_image, hC_eq, Finset.mem_product, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hx, ha | hc⟩, hab⟩
      · exact ⟨p.1, hx, Prod.ext rfl ha.symm⟩
      · rcases hab with ha | hb
        · exact (P.hac_ne (ha.symm.trans hc)).elim
        · exact (P.hbc_ne (hb.symm.trans hc)).elim
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨hx, Or.inl rfl⟩, Or.inl rfl⟩
  rw [hfilt, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h), hR_eq2]

/-- If `¬ NoLitTriple (K₁ ×ˢ K₂) Y` for critical `Y ⊆ X ×ˢ S`, then after possibly reversing `P_4`,
`Y` contains `A = (x, a)`, `C = (x, c)`, `I = (y, a)` with `x ≠ y` and `x ~ y` in `K₁`. -/
private theorem exists_oriented_triple_of_not_noLitTriple
    (hdim : 1 ≤ Module.finrank ℝ (E₁ × E₂))
    {K₁ : Set E₁} {K₂ : Set E₂} (hK₁ : IsConvexBody K₁) (hK₂ : IsConvexBody K₂)
    {X : Finset E₁} {S : Finset E₂}
    (hX : (X : Set E₁) ⊆ frontier K₁) (hS : (S : Set E₂) ⊆ frontier K₂)
    (hNoT : NoLitTriple K₁ (X : Set E₁))
    (P : P4Data K₂ S) {Y : Finset (E₁ × E₂)} (hY : Y ⊆ X ×ˢ S)
    (hCrit : IsCritical (K₁ ×ˢ K₂) Y)
    (hTriple : ¬ NoLitTriple (K₁ ×ˢ K₂) (Y : Set (E₁ × E₂))) :
    ∃ (P' : P4Data K₂ S) (x y : E₁),
      x ≠ y ∧ AreCompatible K₁ x y ∧
      (x, P'.a) ∈ Y ∧ (x, P'.c) ∈ Y ∧ (y, P'.a) ∈ Y := by
  unfold NoLitTriple at hTriple
  push Not at hTriple
  obtain ⟨u, p₁, hp₁, p₂, hp₂, p₃, hp₃, hu1, hu2, hu3, h12, h13, h23⟩ := hTriple
  let T : Finset (E₁ × E₂) := {p₁, p₂, p₃}
  have hTY : T ⊆ Y := by
    intro p hp; simp only [T, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> assumption
  have hTcard : T.card = 3 := by
    dsimp [T]
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
  have hTlit : IsLitSet (K₁ ×ˢ K₂) (T : Set (E₁ × E₂)) := ⟨u, fun p hp => by
    simp only [T, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> assumption⟩
  have hlabels := (critical_lit_size_props hdim hK₁ hK₂ hX hS hNoT P hY hCrit hTY hTlit).2.1
    (by omega)
  have hfst_le := lit_fst_card_le_two hK₁ hK₂ hX hS hNoT (hTY.trans hY) hTlit
  have hfst_ge2 : 2 ≤ (T.image Prod.fst).card := by
    by_contra hlt
    have hle1 : (T.image Prod.fst).card ≤ 1 := by omega
    have hsub : T ⊆ (T.image Prod.fst) ×ˢ ({P.a, P.c} : Finset E₂) := fun p hp =>
      Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp,
        by rcases hlabels p hp with h | h <;> simp [h]⟩
    have hc : T.card ≤ 2 := by
      calc T.card ≤ ((T.image Prod.fst) ×ˢ ({P.a, P.c} : Finset E₂)).card := Finset.card_le_card hsub
        _ = (T.image Prod.fst).card * ({P.a, P.c} : Finset E₂).card := Finset.card_product _ _
        _ ≤ 1 * 2 := Nat.mul_le_mul hle1 (by rw [Finset.card_pair P.hac_ne])
        _ = 2 := rfl
    omega
  have hfst_eq2 : (T.image Prod.fst).card = 2 := by omega
  obtain ⟨r₁, r₂, hr12, hfst_eq⟩ := Finset.card_eq_two.mp hfst_eq2
  have hcompat_r12 : AreCompatible K₁ r₁ r₂ := by
    obtain ⟨⟨u₁, hu₁⟩, _⟩ := (isLitSet_prod_iff hK₁ hK₂ hX hS (hTY.trans hY)).mp hTlit
    exact ⟨hr12, u₁, hu₁ r₁ (by rw [hfst_eq]; simp), hu₁ r₂ (by rw [hfst_eq]; simp)⟩
  have hT_sub_prod : T ⊆ ({r₁, r₂} : Finset E₁) ×ˢ ({P.a, P.c} : Finset E₂) := by
    intro p hp
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · rw [← hfst_eq]; exact Finset.mem_image_of_mem _ hp
    · rcases hlabels p hp with h | h <;> simp [h]
  have h4cases :
      ((r₁, P.a) ∈ T ∧ (r₁, P.c) ∈ T ∧ (r₂, P.a) ∈ T) ∨
      ((r₁, P.a) ∈ T ∧ (r₁, P.c) ∈ T ∧ (r₂, P.c) ∈ T) ∨
      ((r₂, P.a) ∈ T ∧ (r₂, P.c) ∈ T ∧ (r₁, P.a) ∈ T) ∨
      ((r₂, P.a) ∈ T ∧ (r₂, P.c) ∈ T ∧ (r₁, P.c) ∈ T) := by
    have hcard4 : (({r₁, r₂} : Finset E₁) ×ˢ ({P.a, P.c} : Finset E₂)).card = 4 := by
      rw [Finset.card_product, Finset.card_pair hr12, Finset.card_pair P.hac_ne]
    have hsdiff : ((({r₁, r₂} : Finset E₁) ×ˢ ({P.a, P.c} : Finset E₂)) \ T).card = 1 := by
      rw [Finset.card_sdiff_of_subset hT_sub_prod, hcard4, hTcard]
    obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.mp hsdiff
    have hq_mem : q ∈ ({r₁, r₂} : Finset E₁) ×ˢ ({P.a, P.c} : Finset E₂) := by
      have : q ∈ (({r₁, r₂} : Finset E₁) ×ˢ ({P.a, P.c} : Finset E₂)) \ T := by rw [hq_eq]; simp
      exact (Finset.mem_sdiff.mp this).1
    have hmemT : ∀ p ∈ ({r₁, r₂} : Finset E₁) ×ˢ ({P.a, P.c} : Finset E₂), p ≠ q → p ∈ T := by
      intro p hp hpq
      by_contra hnot
      have : p ∈ (({r₁, r₂} : Finset E₁) ×ˢ ({P.a, P.c} : Finset E₂)) \ T :=
        Finset.mem_sdiff.mpr ⟨hp, hnot⟩
      rw [hq_eq, Finset.mem_singleton] at this
      exact hpq this
    obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hq_mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq1 hq2
    rcases hq1 with hq1 | hq1 <;> rcases hq2 with hq2 | hq2
    · have hq : q = (r₁, P.a) := Prod.ext hq1 hq2
      refine Or.inr (Or.inr (Or.inr ⟨hmemT _ (by simp) (by rw [hq]; simp [hr12.symm]),
        hmemT _ (by simp) (by rw [hq]; simp [hr12.symm]),
        hmemT _ (by simp) (by rw [hq]; simp [P.hac_ne.symm])⟩))
    · have hq : q = (r₁, P.c) := Prod.ext hq1 hq2
      refine Or.inr (Or.inr (Or.inl ⟨hmemT _ (by simp) (by rw [hq]; simp [hr12.symm]),
        hmemT _ (by simp) (by rw [hq]; simp [hr12.symm]),
        hmemT _ (by simp) (by rw [hq]; simp [P.hac_ne])⟩))
    · have hq : q = (r₂, P.a) := Prod.ext hq1 hq2
      refine Or.inr (Or.inl ⟨hmemT _ (by simp) (by rw [hq]; simp [hr12]),
        hmemT _ (by simp) (by rw [hq]; simp [hr12]),
        hmemT _ (by simp) (by rw [hq]; simp [P.hac_ne.symm])⟩)
    · have hq : q = (r₂, P.c) := Prod.ext hq1 hq2
      refine Or.inl ⟨hmemT _ (by simp) (by rw [hq]; simp [hr12]),
        hmemT _ (by simp) (by rw [hq]; simp [hr12]),
        hmemT _ (by simp) (by rw [hq]; simp [P.hac_ne])⟩
  rcases h4cases with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact ⟨P, r₁, r₂, hr12, hcompat_r12, hTY h1, hTY h2, hTY h3⟩
  · exact ⟨P.rev, r₁, r₂, hr12, hcompat_r12, hTY h2, hTY h1, hTY h3⟩
  · exact ⟨P, r₂, r₁, hr12.symm, areCompatible_symm hcompat_r12, hTY h1, hTY h2, hTY h3⟩
  · exact ⟨P.rev, r₂, r₁, hr12.symm, areCompatible_symm hcompat_r12, hTY h2, hTY h1, hTY h3⟩

/-- Bundled structural decomposition of a critical `Y ⊆ X ×ˢ S` containing
`A = (x, a)`, `C = (x, c)`, `I = (y, a)` (`x ≠ y`, `x ~ y`). -/
private structure CriticalTripleData {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [DecidableEq E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [DecidableEq E₂]
    (K₁ : Set E₁) (K₂ : Set E₂) (S : Finset E₂) (P : P4Data K₂ S)
    (Y : Finset (E₁ × E₂)) (x y : E₁) where
  B_pt : E₁ × E₂
  D_pt : E₁ × E₂
  J_pt : E₁ × E₂
  F_pt : E₁ × E₂
  P_C : Finset (Finset (E₁ × E₂))
  P_A : Finset (Finset (E₁ × E₂))
  hB_mem : B_pt ∈ Y
  hD_mem : D_pt ∈ Y
  hJ_mem : J_pt ∈ Y
  hF_mem : F_pt ∈ Y
  hB_snd : B_pt.2 = P.b
  hD_snd : D_pt.2 = P.d
  hJ_snd : J_pt.2 = P.c ∨ J_pt.2 = P.d
  hF_snd : F_pt.2 = P.a ∨ F_pt.2 = P.b
  hB_fst_ne : B_pt.1 ≠ x
  hD_fst_ne : D_pt.1 ≠ x
  hB_compat_x : AreCompatible K₁ x B_pt.1
  hD_compat_x : AreCompatible K₁ x D_pt.1
  hDJ_ne : D_pt ≠ J_pt
  hCJ_ne : (x, P.c) ≠ J_pt
  hBF_ne : B_pt ≠ F_pt
  hAF_ne : (x, P.a) ≠ F_pt
  hAB_lit : IsLitSet (K₁ ×ˢ K₂) (({(x, P.a), B_pt} : Finset (E₁ × E₂)) : Set (E₁ × E₂))
  hCD_lit : IsLitSet (K₁ ×ˢ K₂) (({(x, P.c), D_pt} : Finset (E₁ × E₂)) : Set (E₁ × E₂))
  hDJ_lit : IsLitSet (K₁ ×ˢ K₂) (({D_pt, J_pt} : Finset (E₁ × E₂)) : Set (E₁ × E₂))
  hBF_lit : IsLitSet (K₁ ×ˢ K₂) (({B_pt, F_pt} : Finset (E₁ × E₂)) : Set (E₁ × E₂))
  hPC_card : P_C.card = minLights (K₁ ×ˢ K₂) (Y : Set (E₁ × E₂)) - 1
  hPC_props : ∀ C ∈ P_C, C.Nonempty ∧ C ⊆ Y.erase (x, P.c) ∧ IsLitSet (K₁ ×ˢ K₂) (C : Set (E₁ × E₂))
  hPC_disj : (P_C : Set (Finset (E₁ × E₂))).PairwiseDisjoint id
  hPC_union : P_C.biUnion id = Y.erase (x, P.c)
  hAB_in_PC : ({(x, P.a), B_pt} : Finset (E₁ × E₂)) ∈ P_C
  hDJ_in_PC : ({D_pt, J_pt} : Finset (E₁ × E₂)) ∈ P_C
  hPA_card : P_A.card = minLights (K₁ ×ˢ K₂) (Y : Set (E₁ × E₂)) - 1
  hPA_props : ∀ C ∈ P_A, C.Nonempty ∧ C ⊆ Y.erase (x, P.a) ∧ IsLitSet (K₁ ×ˢ K₂) (C : Set (E₁ × E₂))
  hPA_disj : (P_A : Set (Finset (E₁ × E₂))).PairwiseDisjoint id
  hPA_union : P_A.biUnion id = Y.erase (x, P.a)
  hCD_in_PA : ({(x, P.c), D_pt} : Finset (E₁ × E₂)) ∈ P_A
  hBF_in_PA : ({B_pt, F_pt} : Finset (E₁ × E₂)) ∈ P_A

/-- Construct `CriticalTripleData` for any critical `Y ⊆ X ×ˢ S` containing
`A = (x, a)`, `C = (x, c)`, `I = (y, a)`. -/
private noncomputable def buildCriticalTripleData
    (hdim : 1 ≤ Module.finrank ℝ (E₁ × E₂))
    {K₁ : Set E₁} {K₂ : Set E₂} (hK₁ : IsConvexBody K₁) (hK₂ : IsConvexBody K₂)
    {X : Finset E₁} {S : Finset E₂}
    (hX : (X : Set E₁) ⊆ frontier K₁) (hS : (S : Set E₂) ⊆ frontier K₂)
    (hNoT : NoLitTriple K₁ (X : Set E₁))
    (P : P4Data K₂ S) {Y : Finset (E₁ × E₂)} (hY : Y ⊆ X ×ˢ S)
    (hCrit : IsCritical (K₁ ×ˢ K₂) Y)
    {x y : E₁} (_hxy : x ≠ y) (_hxy_c : AreCompatible K₁ x y)
    (hA : (x, P.a) ∈ Y) (hC : (x, P.c) ∈ Y) (_hI : (y, P.a) ∈ Y) :
    CriticalTripleData K₁ K₂ S P Y x y := by
  have hY_fr := subset_frontier_prod hK₁ hK₂ hX hS hY
  have hB := hK₁.prod hK₂
  have hPC_ex := exists_lit_partition_of_minLights hdim hB
    ((Finset.coe_subset.mpr (Finset.erase_subset (x, P.c) Y)).trans hY_fr)
  set P_C := Classical.choose hPC_ex
  have hPC_spec := Classical.choose_spec hPC_ex
  have hPC_card : P_C.card = minLights (K₁ ×ˢ K₂) (Y : Set (E₁ × E₂)) - 1 :=
    hPC_spec.1.trans (hCrit.minLights_erase hdim hB hY_fr hC)
  have hPC_props : ∀ C ∈ P_C, C.Nonempty ∧ C ⊆ Y.erase (x, P.c) ∧ IsLitSet (K₁ ×ˢ K₂) (C : Set (E₁ × E₂)) :=
    hPC_spec.2.1
  have hPC_disj : (P_C : Set (Finset (E₁ × E₂))).PairwiseDisjoint id := hPC_spec.2.2.1
  have hPC_union : P_C.biUnion id = Y.erase (x, P.c) := hPC_spec.2.2.2
  have hPA_ex := exists_lit_partition_of_minLights hdim hB
    ((Finset.coe_subset.mpr (Finset.erase_subset (x, P.a) Y)).trans hY_fr)
  set P_A := Classical.choose hPA_ex
  have hPA_spec := Classical.choose_spec hPA_ex
  have hPA_card : P_A.card = minLights (K₁ ×ˢ K₂) (Y : Set (E₁ × E₂)) - 1 :=
    hPA_spec.1.trans (hCrit.minLights_erase hdim hB hY_fr hA)
  have hPA_props : ∀ C ∈ P_A, C.Nonempty ∧ C ⊆ Y.erase (x, P.a) ∧ IsLitSet (K₁ ×ˢ K₂) (C : Set (E₁ × E₂)) :=
    hPA_spec.2.1
  have hPA_disj : (P_A : Set (Finset (E₁ × E₂))).PairwiseDisjoint id := hPA_spec.2.2.1
  have hPA_union : P_A.biUnion id = Y.erase (x, P.a) := hPA_spec.2.2.2
  -- Class `K_A ∈ P_C` containing `(x, a)`
  have hA_in_PC : (x, P.a) ∈ P_C.biUnion id := by
    rw [hPC_union]; exact Finset.mem_erase.mpr ⟨fun h => P.hac_ne (congrArg Prod.snd h), hA⟩
  have hKA_ex : ∃ K ∈ P_C, (x, P.a) ∈ K := Finset.mem_biUnion.mp hA_in_PC
  set K_A := Classical.choose hKA_ex
  have hKA_mem : K_A ∈ P_C := (Classical.choose_spec hKA_ex).1
  have hA_in_KA : (x, P.a) ∈ K_A := (Classical.choose_spec hKA_ex).2
  have hKA_Y : K_A ⊆ Y := (hPC_props K_A hKA_mem).2.1.trans (Finset.erase_subset _ _)
  have hKA_lit : IsLitSet (K₁ ×ˢ K₂) (K_A : Set (E₁ × E₂)) := (hPC_props K_A hKA_mem).2.2
  have hB_ex : ∃ p ∈ K_A, p.2 = P.b := by
    by_contra hno
    push Not at hno
    have hKA_sub := hKA_Y.trans hY
    have hlit' := (isLitSet_prod_iff hK₁ hK₂ hX hS hKA_sub).mp hKA_lit
    have hsnd_sub : K_A.image Prod.snd ⊆ ({P.a, P.c} : Finset E₂) := by
      have hsubS : K_A.image Prod.snd ⊆ S := fun s hs => by
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hs; exact (Finset.mem_product.mp (hKA_sub hp)).2
      have ha_in : P.a ∈ K_A.image Prod.snd := Finset.mem_image.mpr ⟨(x, P.a), hA_in_KA, rfl⟩
      rcases (P.isLitSet_iff hsubS).mp hlit'.2 with h | h | h
      · intro s hs
        rcases Finset.mem_insert.mp (h hs) with rfl | h2
        · obtain ⟨p, hp, hpb⟩ := Finset.mem_image.mp hs; exact (hno p hp hpb).elim
        · rw [Finset.mem_singleton.mp h2]; simp
      · exact h
      · have := h ha_in; simp [P.hac_ne, P.had_ne] at this
    have hins_lit : IsLitSet (K₁ ×ˢ K₂) ((insert (x, P.c) K_A : Finset _) : Set _) := by
      have hins_sub : insert (x, P.c) K_A ⊆ X ×ˢ S := Finset.insert_subset (hY hC) hKA_sub
      rw [isLitSet_prod_iff hK₁ hK₂ hX hS hins_sub]
      refine ⟨?_, ?_⟩
      · have hfst : (insert (x, P.c) K_A).image Prod.fst = K_A.image Prod.fst := by
          rw [Finset.image_insert]
          exact Finset.insert_eq_of_mem (Finset.mem_image.mpr ⟨(x, P.a), hA_in_KA, rfl⟩)
        rw [hfst]; exact hlit'.1
      · have hsndS : (insert (x, P.c) K_A).image Prod.snd ⊆ S := fun s hs => by
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hs; exact (Finset.mem_product.mp (hins_sub hp)).2
        refine (P.isLitSet_iff hsndS).mpr (Or.inr (Or.inl ?_))
        rw [Finset.image_insert]; exact Finset.insert_subset (by simp) hsnd_sub
    let L : List (Finset (E₁ × E₂)) := (insert (x, P.c) K_A) :: (P_C.erase K_A).toList
    have hle := minLights_le_of_list_lit_cover (B := K₁ ×ˢ K₂) (Z := Y) L
      (fun C' hC' => by
        rcases List.mem_cons.mp hC' with rfl | h2
        · exact hins_lit
        · exact (hPC_props C' (Finset.mem_of_mem_erase (Finset.mem_toList.mp h2))).2.2)
      (fun z hz => by
        by_cases hzc : z = (x, P.c)
        · subst hzc; exact ⟨insert (x, P.c) K_A, List.mem_cons_self, Finset.mem_insert_self _ _⟩
        · have hzer : z ∈ P_C.biUnion id := by rw [hPC_union]; exact Finset.mem_erase.mpr ⟨hzc, hz⟩
          obtain ⟨C', hC'P, hzC'⟩ := Finset.mem_biUnion.mp hzer
          by_cases hC'K : C' = K_A
          · exact ⟨insert (x, P.c) K_A, List.mem_cons_self, Finset.mem_insert_of_mem (hC'K ▸ hzC')⟩
          · exact ⟨C', List.mem_cons_of_mem _ (Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hC'K, hC'P⟩)), hzC'⟩)
    have hlen : L.length = P_C.card := by
      have hpos : 1 ≤ P_C.card := Finset.card_pos.mpr ⟨K_A, hKA_mem⟩
      simp only [L, List.length_cons, Finset.length_toList, Finset.card_erase_of_mem hKA_mem]; omega
    have hlt := hCrit (x, P.c) hC
    rw [hlen, hPC_card] at hle; omega
  set B_pt := Classical.choose hB_ex
  have hB_in_KA : B_pt ∈ K_A := (Classical.choose_spec hB_ex).1
  have hB_snd : B_pt.2 = P.b := (Classical.choose_spec hB_ex).2
  have hB_mem : B_pt ∈ Y := hKA_Y hB_in_KA
  have hAB_ne : (x, P.a) ≠ B_pt := fun h => P.hba_ne.symm (by rw [← hB_snd, ← h])
  have hKA_eq : K_A = {(x, P.a), B_pt} := by
    have hle2 := critical_lit_card_le_two_of_mem_b hdim hK₁ hK₂ hX hS hNoT P hY hCrit
      hKA_Y hKA_lit hB_in_KA hB_snd
    have hsub : ({(x, P.a), B_pt} : Finset (E₁ × E₂)) ⊆ K_A :=
      Finset.insert_subset hA_in_KA (Finset.singleton_subset_iff.mpr hB_in_KA)
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hAB_ne]; exact hle2)).symm
  have hB_fst_ne : B_pt.1 ≠ x := fun h =>
    critical_no_row_ba hdim hK₁ hK₂ hX hS P hY hCrit
      (show (x, P.b) ∈ Y by rw [← h, ← hB_snd]; exact hB_mem) hA
  have hB_compat_x : AreCompatible K₁ x B_pt.1 := by
    obtain ⟨⟨u₁, hu₁⟩, _⟩ := (isLitSet_prod_iff hK₁ hK₂ hX hS (hKA_Y.trans hY)).mp hKA_lit
    exact ⟨hB_fst_ne.symm, u₁, hu₁ x (Finset.mem_image.mpr ⟨(x, P.a), hA_in_KA, rfl⟩),
      hu₁ B_pt.1 (Finset.mem_image.mpr ⟨B_pt, hB_in_KA, rfl⟩)⟩
  -- Class `K_C ∈ P_A` containing `(x, c)`
  have hC_in_PA : (x, P.c) ∈ P_A.biUnion id := by
    rw [hPA_union]; exact Finset.mem_erase.mpr ⟨fun h => P.hac_ne.symm (congrArg Prod.snd h), hC⟩
  have hKC_ex : ∃ K ∈ P_A, (x, P.c) ∈ K := Finset.mem_biUnion.mp hC_in_PA
  set K_C := Classical.choose hKC_ex
  have hKC_mem : K_C ∈ P_A := (Classical.choose_spec hKC_ex).1
  have hC_in_KC : (x, P.c) ∈ K_C := (Classical.choose_spec hKC_ex).2
  have hKC_Y : K_C ⊆ Y := (hPA_props K_C hKC_mem).2.1.trans (Finset.erase_subset _ _)
  have hKC_lit : IsLitSet (K₁ ×ˢ K₂) (K_C : Set (E₁ × E₂)) := (hPA_props K_C hKC_mem).2.2
  have hD_ex : ∃ p ∈ K_C, p.2 = P.d := by
    by_contra hno
    push Not at hno
    have hKC_sub := hKC_Y.trans hY
    have hlit' := (isLitSet_prod_iff hK₁ hK₂ hX hS hKC_sub).mp hKC_lit
    have hsnd_sub : K_C.image Prod.snd ⊆ ({P.a, P.c} : Finset E₂) := by
      have hsubS : K_C.image Prod.snd ⊆ S := fun s hs => by
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hs; exact (Finset.mem_product.mp (hKC_sub hp)).2
      have hc_in : P.c ∈ K_C.image Prod.snd := Finset.mem_image.mpr ⟨(x, P.c), hC_in_KC, rfl⟩
      rcases (P.isLitSet_iff hsubS).mp hlit'.2 with h | h | h
      · have := h hc_in; simp [P.hbc_ne.symm, P.hac_ne.symm] at this
      · exact h
      · intro s hs
        rcases Finset.mem_insert.mp (h hs) with rfl | h2
        · simp
        · rw [Finset.mem_singleton.mp h2] at hs
          obtain ⟨p, hp, hpd⟩ := Finset.mem_image.mp hs; exact (hno p hp hpd).elim
    have hins_lit : IsLitSet (K₁ ×ˢ K₂) ((insert (x, P.a) K_C : Finset _) : Set _) := by
      have hins_sub : insert (x, P.a) K_C ⊆ X ×ˢ S := Finset.insert_subset (hY hA) hKC_sub
      rw [isLitSet_prod_iff hK₁ hK₂ hX hS hins_sub]
      refine ⟨?_, ?_⟩
      · have hfst : (insert (x, P.a) K_C).image Prod.fst = K_C.image Prod.fst := by
          rw [Finset.image_insert]
          exact Finset.insert_eq_of_mem (Finset.mem_image.mpr ⟨(x, P.c), hC_in_KC, rfl⟩)
        rw [hfst]; exact hlit'.1
      · have hsndS : (insert (x, P.a) K_C).image Prod.snd ⊆ S := fun s hs => by
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hs; exact (Finset.mem_product.mp (hins_sub hp)).2
        refine (P.isLitSet_iff hsndS).mpr (Or.inr (Or.inl ?_))
        rw [Finset.image_insert]; exact Finset.insert_subset (by simp) hsnd_sub
    let L : List (Finset (E₁ × E₂)) := (insert (x, P.a) K_C) :: (P_A.erase K_C).toList
    have hle := minLights_le_of_list_lit_cover (B := K₁ ×ˢ K₂) (Z := Y) L
      (fun C' hC' => by
        rcases List.mem_cons.mp hC' with rfl | h2
        · exact hins_lit
        · exact (hPA_props C' (Finset.mem_of_mem_erase (Finset.mem_toList.mp h2))).2.2)
      (fun z hz => by
        by_cases hza : z = (x, P.a)
        · subst hza; exact ⟨insert (x, P.a) K_C, List.mem_cons_self, Finset.mem_insert_self _ _⟩
        · have hzer : z ∈ P_A.biUnion id := by rw [hPA_union]; exact Finset.mem_erase.mpr ⟨hza, hz⟩
          obtain ⟨C', hC'P, hzC'⟩ := Finset.mem_biUnion.mp hzer
          by_cases hC'K : C' = K_C
          · exact ⟨insert (x, P.a) K_C, List.mem_cons_self, Finset.mem_insert_of_mem (hC'K ▸ hzC')⟩
          · exact ⟨C', List.mem_cons_of_mem _ (Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hC'K, hC'P⟩)), hzC'⟩)
    have hlen : L.length = P_A.card := by
      have hpos : 1 ≤ P_A.card := Finset.card_pos.mpr ⟨K_C, hKC_mem⟩
      simp only [L, List.length_cons, Finset.length_toList, Finset.card_erase_of_mem hKC_mem]; omega
    have hlt := hCrit (x, P.a) hA
    rw [hlen, hPA_card] at hle; omega
  set D_pt := Classical.choose hD_ex
  have hD_in_KC : D_pt ∈ K_C := (Classical.choose_spec hD_ex).1
  have hD_snd : D_pt.2 = P.d := (Classical.choose_spec hD_ex).2
  have hD_mem : D_pt ∈ Y := hKC_Y hD_in_KC
  have hCD_ne : (x, P.c) ≠ D_pt := fun h => P.hcd_ne (by rw [← hD_snd, ← h])
  have hKC_eq : K_C = {(x, P.c), D_pt} := by
    have hle2 := critical_lit_card_le_two_of_mem_d hdim hK₁ hK₂ hX hS hNoT P hY hCrit
      hKC_Y hKC_lit hD_in_KC hD_snd
    have hsub : ({(x, P.c), D_pt} : Finset (E₁ × E₂)) ⊆ K_C :=
      Finset.insert_subset hC_in_KC (Finset.singleton_subset_iff.mpr hD_in_KC)
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hCD_ne]; exact hle2)).symm
  have hD_fst_ne : D_pt.1 ≠ x := fun h =>
    critical_no_row_dc hdim hK₁ hK₂ hX hS P hY hCrit
      (show (x, P.d) ∈ Y by rw [← h, ← hD_snd]; exact hD_mem) hC
  have hD_compat_x : AreCompatible K₁ x D_pt.1 := by
    obtain ⟨⟨u₁, hu₁⟩, _⟩ := (isLitSet_prod_iff hK₁ hK₂ hX hS (hKC_Y.trans hY)).mp hKC_lit
    exact ⟨hD_fst_ne.symm, u₁, hu₁ x (Finset.mem_image.mpr ⟨(x, P.c), hC_in_KC, rfl⟩),
      hu₁ D_pt.1 (Finset.mem_image.mpr ⟨D_pt, hD_in_KC, rfl⟩)⟩
  -- Class `K_D ∈ P_C` containing `D_pt`
  have hD_in_PC : D_pt ∈ P_C.biUnion id := by
    rw [hPC_union]; exact Finset.mem_erase.mpr ⟨hCD_ne.symm, hD_mem⟩
  have hKD_ex : ∃ K ∈ P_C, D_pt ∈ K := Finset.mem_biUnion.mp hD_in_PC
  set K_D := Classical.choose hKD_ex
  have hKD_mem : K_D ∈ P_C := (Classical.choose_spec hKD_ex).1
  have hD_in_KD : D_pt ∈ K_D := (Classical.choose_spec hKD_ex).2
  have hKD_Y : K_D ⊆ Y := (hPC_props K_D hKD_mem).2.1.trans (Finset.erase_subset _ _)
  have hKD_lit : IsLitSet (K₁ ×ˢ K₂) (K_D : Set (E₁ × E₂)) := (hPC_props K_D hKD_mem).2.2
  have hJ_ex : ∃ p ∈ K_D, p ≠ D_pt := by
    by_contra hno
    push Not at hno
    have hKD_sing : K_D = {D_pt} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hD_in_KD, hno⟩
    let L : List (Finset (E₁ × E₂)) := ({(x, P.c), D_pt}) :: (P_C.erase K_D).toList
    have hle := minLights_le_of_list_lit_cover (B := K₁ ×ˢ K₂) (Z := Y) L
      (fun C' hC' => by
        rcases List.mem_cons.mp hC' with rfl | h2
        · exact hKC_eq ▸ hKC_lit
        · exact (hPC_props C' (Finset.mem_of_mem_erase (Finset.mem_toList.mp h2))).2.2)
      (fun z hz => by
        by_cases hzc : z = (x, P.c)
        · subst hzc; exact ⟨{(x, P.c), D_pt}, List.mem_cons_self, by simp⟩
        · have hzer : z ∈ P_C.biUnion id := by rw [hPC_union]; exact Finset.mem_erase.mpr ⟨hzc, hz⟩
          obtain ⟨C', hC'P, hzC'⟩ := Finset.mem_biUnion.mp hzer
          by_cases hC'K : C' = K_D
          · have hzD : z = D_pt := by
              have : z ∈ ({D_pt} : Finset (E₁ × E₂)) := hKD_sing ▸ (hC'K ▸ hzC')
              exact Finset.mem_singleton.mp this
            subst hzD; exact ⟨{(x, P.c), D_pt}, List.mem_cons_self, by simp⟩
          · exact ⟨C', List.mem_cons_of_mem _ (Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hC'K, hC'P⟩)), hzC'⟩)
    have hlen : L.length = P_C.card := by
      have hpos : 1 ≤ P_C.card := Finset.card_pos.mpr ⟨K_D, hKD_mem⟩
      simp only [L, List.length_cons, Finset.length_toList, Finset.card_erase_of_mem hKD_mem]; omega
    have hlt := hCrit (x, P.c) hC
    rw [hlen, hPC_card] at hle; omega
  set J_pt := Classical.choose hJ_ex
  have hJ_in_KD : J_pt ∈ K_D := (Classical.choose_spec hJ_ex).1
  have hDJ_ne : D_pt ≠ J_pt := (Classical.choose_spec hJ_ex).2.symm
  have hJ_mem : J_pt ∈ Y := hKD_Y hJ_in_KD
  have hCJ_ne : (x, P.c) ≠ J_pt := (Finset.mem_erase.mp ((hPC_props K_D hKD_mem).2.1 hJ_in_KD)).1.symm
  have hKD_eq : K_D = {D_pt, J_pt} := by
    have hle2 := critical_lit_card_le_two_of_mem_d hdim hK₁ hK₂ hX hS hNoT P hY hCrit
      hKD_Y hKD_lit hD_in_KD hD_snd
    have hsub : ({D_pt, J_pt} : Finset (E₁ × E₂)) ⊆ K_D :=
      Finset.insert_subset hD_in_KD (Finset.singleton_subset_iff.mpr hJ_in_KD)
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hDJ_ne]; exact hle2)).symm
  have hJ_snd : J_pt.2 = P.c ∨ J_pt.2 = P.d := by
    have hKD_sub := hKD_Y.trans hY
    have hlit' := (isLitSet_prod_iff hK₁ hK₂ hX hS hKD_sub).mp hKD_lit
    have hsubS : K_D.image Prod.snd ⊆ S := fun s hs => by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hs; exact (Finset.mem_product.mp (hKD_sub hp)).2
    have hd_in : P.d ∈ K_D.image Prod.snd := Finset.mem_image.mpr ⟨D_pt, hD_in_KD, hD_snd⟩
    have hj_in : J_pt.2 ∈ K_D.image Prod.snd := Finset.mem_image_of_mem _ hJ_in_KD
    rcases (P.isLitSet_iff hsubS).mp hlit'.2 with h | h | h
    · have := h hd_in; simp [P.hbd_ne.symm, P.had_ne.symm] at this
    · have := h hd_in; simp [P.had_ne.symm, P.hcd_ne.symm] at this
    · have := h hj_in; simpa using this
  -- Class `K_B ∈ P_A` containing `B_pt`
  have hB_in_PA : B_pt ∈ P_A.biUnion id := by
    rw [hPA_union]; exact Finset.mem_erase.mpr ⟨hAB_ne.symm, hB_mem⟩
  have hKB_ex : ∃ K ∈ P_A, B_pt ∈ K := Finset.mem_biUnion.mp hB_in_PA
  set K_B := Classical.choose hKB_ex
  have hKB_mem : K_B ∈ P_A := (Classical.choose_spec hKB_ex).1
  have hB_in_KB : B_pt ∈ K_B := (Classical.choose_spec hKB_ex).2
  have hKB_Y : K_B ⊆ Y := (hPA_props K_B hKB_mem).2.1.trans (Finset.erase_subset _ _)
  have hKB_lit : IsLitSet (K₁ ×ˢ K₂) (K_B : Set (E₁ × E₂)) := (hPA_props K_B hKB_mem).2.2
  have hF_ex : ∃ p ∈ K_B, p ≠ B_pt := by
    by_contra hno
    push Not at hno
    have hKB_sing : K_B = {B_pt} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hB_in_KB, hno⟩
    let L : List (Finset (E₁ × E₂)) := ({(x, P.a), B_pt}) :: (P_A.erase K_B).toList
    have hle := minLights_le_of_list_lit_cover (B := K₁ ×ˢ K₂) (Z := Y) L
      (fun C' hC' => by
        rcases List.mem_cons.mp hC' with rfl | h2
        · exact hKA_eq ▸ hKA_lit
        · exact (hPA_props C' (Finset.mem_of_mem_erase (Finset.mem_toList.mp h2))).2.2)
      (fun z hz => by
        by_cases hza : z = (x, P.a)
        · subst hza; exact ⟨{(x, P.a), B_pt}, List.mem_cons_self, by simp⟩
        · have hzer : z ∈ P_A.biUnion id := by rw [hPA_union]; exact Finset.mem_erase.mpr ⟨hza, hz⟩
          obtain ⟨C', hC'P, hzC'⟩ := Finset.mem_biUnion.mp hzer
          by_cases hC'K : C' = K_B
          · have hzB : z = B_pt := by
              have : z ∈ ({B_pt} : Finset (E₁ × E₂)) := hKB_sing ▸ (hC'K ▸ hzC')
              exact Finset.mem_singleton.mp this
            subst hzB; exact ⟨{(x, P.a), B_pt}, List.mem_cons_self, by simp⟩
          · exact ⟨C', List.mem_cons_of_mem _ (Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hC'K, hC'P⟩)), hzC'⟩)
    have hlen : L.length = P_A.card := by
      have hpos : 1 ≤ P_A.card := Finset.card_pos.mpr ⟨K_B, hKB_mem⟩
      simp only [L, List.length_cons, Finset.length_toList, Finset.card_erase_of_mem hKB_mem]; omega
    have hlt := hCrit (x, P.a) hA
    rw [hlen, hPA_card] at hle; omega
  set F_pt := Classical.choose hF_ex
  have hF_in_KB : F_pt ∈ K_B := (Classical.choose_spec hF_ex).1
  have hBF_ne : B_pt ≠ F_pt := (Classical.choose_spec hF_ex).2.symm
  have hF_mem : F_pt ∈ Y := hKB_Y hF_in_KB
  have hAF_ne : (x, P.a) ≠ F_pt := (Finset.mem_erase.mp ((hPA_props K_B hKB_mem).2.1 hF_in_KB)).1.symm
  have hKB_eq : K_B = {B_pt, F_pt} := by
    have hle2 := critical_lit_card_le_two_of_mem_b hdim hK₁ hK₂ hX hS hNoT P hY hCrit
      hKB_Y hKB_lit hB_in_KB hB_snd
    have hsub : ({B_pt, F_pt} : Finset (E₁ × E₂)) ⊆ K_B :=
      Finset.insert_subset hB_in_KB (Finset.singleton_subset_iff.mpr hF_in_KB)
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hBF_ne]; exact hle2)).symm
  have hF_snd : F_pt.2 = P.a ∨ F_pt.2 = P.b := by
    have hKB_sub := hKB_Y.trans hY
    have hlit' := (isLitSet_prod_iff hK₁ hK₂ hX hS hKB_sub).mp hKB_lit
    have hsubS : K_B.image Prod.snd ⊆ S := fun s hs => by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hs; exact (Finset.mem_product.mp (hKB_sub hp)).2
    have hb_in : P.b ∈ K_B.image Prod.snd := Finset.mem_image.mpr ⟨B_pt, hB_in_KB, hB_snd⟩
    have hf_in : F_pt.2 ∈ K_B.image Prod.snd := Finset.mem_image_of_mem _ hF_in_KB
    rcases (P.isLitSet_iff hsubS).mp hlit'.2 with h | h | h
    · have := h hf_in; simp only [Finset.mem_insert, Finset.mem_singleton] at this; exact this.symm
    · have := h hb_in; simp [P.hba_ne, P.hbc_ne] at this
    · have := h hb_in; simp [P.hbc_ne, P.hbd_ne] at this
  exact {
    B_pt, D_pt, J_pt, F_pt, P_C, P_A,
    hB_mem, hD_mem, hJ_mem, hF_mem,
    hB_snd, hD_snd, hJ_snd, hF_snd,
    hB_fst_ne, hD_fst_ne, hB_compat_x, hD_compat_x,
    hDJ_ne, hCJ_ne, hBF_ne, hAF_ne,
    hAB_lit := hKA_eq ▸ hKA_lit,
    hCD_lit := hKC_eq ▸ hKC_lit,
    hDJ_lit := hKD_eq ▸ hKD_lit,
    hBF_lit := hKB_eq ▸ hKB_lit,
    hPC_card, hPC_props, hPC_disj, hPC_union,
    hAB_in_PC := hKA_eq ▸ hKA_mem,
    hDJ_in_PC := hKD_eq ▸ hKD_mem,
    hPA_card, hPA_props, hPA_disj, hPA_union,
    hCD_in_PA := hKC_eq ▸ hKC_mem,
    hBF_in_PA := hKB_eq ▸ hKB_mem
  }

/-- Basic cardinality bounds from `CriticalTripleData`:
`4 ≤ m`, `m + 3 ≤ n`, `7 ≤ n`, and `m = 4 → n ≤ 8` (plus the 6-element distinctness). -/
private theorem CriticalTripleData.card_bounds
    (hdim : 1 ≤ Module.finrank ℝ (E₁ × E₂))
    {K₁ : Set E₁} {K₂ : Set E₂} (hK₁ : IsConvexBody K₁) (hK₂ : IsConvexBody K₂)
    {X : Finset E₁} {S : Finset E₂}
    (hX : (X : Set E₁) ⊆ frontier K₁) (hS : (S : Set E₂) ⊆ frontier K₂)
    (hNoT : NoLitTriple K₁ (X : Set E₁))
    (P : P4Data K₂ S) {Y : Finset (E₁ × E₂)} (hY : Y ⊆ X ×ˢ S)
    (hCrit : IsCritical (K₁ ×ˢ K₂) Y)
    {x y : E₁} (hxy : x ≠ y) (hxy_c : AreCompatible K₁ x y)
    (hA : (x, P.a) ∈ Y) (hC : (x, P.c) ∈ Y) (hI : (y, P.a) ∈ Y)
    (D : CriticalTripleData K₁ K₂ S P Y x y) :
    let m := minLights (K₁ ×ˢ K₂) (Y : Set (E₁ × E₂))
    4 ≤ m ∧ m + 3 ≤ Y.card ∧
    ({(x, P.a), (x, P.c), (y, P.a), D.B_pt, D.D_pt, D.J_pt} : Finset (E₁ × E₂)).card = 6 ∧
    (m = 4 → Y.card ≤ 8) ∧
    (m = 4 → IsLitSet (K₁ ×ˢ K₂) ((Y \ {(x, P.a), (x, P.c), D.B_pt, D.D_pt, D.J_pt} : Finset _) : Set _) ∧
             IsLitSet (K₁ ×ˢ K₂) ((Y \ {(x, P.a), (x, P.c), D.B_pt, D.D_pt, D.F_pt} : Finset _) : Set _)) := by
  intro m
  have hY_fr := subset_frontier_prod hK₁ hK₂ hX hS hY
  have hB := hK₁.prod hK₂
  have hAC : (x, P.a) ≠ (x, P.c) := fun h => P.hac_ne (congrArg Prod.snd h)
  have hAI : (x, P.a) ≠ (y, P.a) := fun h => hxy (congrArg Prod.fst h)
  have hAB : (x, P.a) ≠ D.B_pt := fun h => P.hba_ne.symm (by rw [← D.hB_snd, ← h])
  have hAD : (x, P.a) ≠ D.D_pt := fun h => P.had_ne (by rw [← D.hD_snd, ← h])
  have hAJ : (x, P.a) ≠ D.J_pt := fun h => by
    rcases D.hJ_snd with h1 | h1
    · exact P.hac_ne (by rw [← h1, ← h])
    · exact P.had_ne (by rw [← h1, ← h])
  have hCI : (x, P.c) ≠ (y, P.a) := fun h => P.hac_ne.symm (congrArg Prod.snd h)
  have hCB : (x, P.c) ≠ D.B_pt := fun h => P.hbc_ne.symm (by rw [← D.hB_snd, ← h])
  have hCD : (x, P.c) ≠ D.D_pt := fun h => P.hcd_ne (by rw [← D.hD_snd, ← h])
  have hCJ : (x, P.c) ≠ D.J_pt := D.hCJ_ne
  have hIB : (y, P.a) ≠ D.B_pt := fun h => P.hba_ne.symm (by rw [← D.hB_snd, ← h])
  have hID : (y, P.a) ≠ D.D_pt := fun h => P.had_ne (by rw [← D.hD_snd, ← h])
  have hIJ : (y, P.a) ≠ D.J_pt := fun h => by
    rcases D.hJ_snd with h1 | h1
    · exact P.hac_ne (by rw [← h1, ← h])
    · exact P.had_ne (by rw [← h1, ← h])
  have hBD : D.B_pt ≠ D.D_pt := fun h => P.hbd_ne (by rw [← D.hB_snd, ← D.hD_snd, h])
  have hBJ : D.B_pt ≠ D.J_pt := fun h => by
    rcases D.hJ_snd with h1 | h1
    · exact P.hbc_ne (by rw [← D.hB_snd, ← h1, h])
    · exact P.hbd_ne (by rw [← D.hB_snd, ← h1, h])
  have hDJ : D.D_pt ≠ D.J_pt := D.hDJ_ne
  have hCF : (x, P.c) ≠ D.F_pt := fun h => by
    rcases D.hF_snd with h1 | h1
    · exact P.hac_ne.symm (by rw [← h1, ← h])
    · exact P.hbc_ne.symm (by rw [← h1, ← h])
  have hDF : D.D_pt ≠ D.F_pt := fun h => by
    rcases D.hF_snd with h1 | h1
    · exact P.had_ne.symm (by rw [← D.hD_snd, ← h1, h])
    · exact P.hbd_ne.symm (by rw [← D.hD_snd, ← h1, h])
  have hJF : D.J_pt ≠ D.F_pt := fun h => by
    rcases D.hJ_snd with h1 | h1 <;> rcases D.hF_snd with h2 | h2
    · exact P.hac_ne.symm (by rw [← h1, ← h2, h])
    · exact P.hbc_ne.symm (by rw [← h1, ← h2, h])
    · exact P.had_ne.symm (by rw [← h1, ← h2, h])
    · exact P.hbd_ne.symm (by rw [← h1, ← h2, h])
  let S6 : Finset (E₁ × E₂) := {(x, P.a), (x, P.c), (y, P.a), D.B_pt, D.D_pt, D.J_pt}
  have hS6_card : S6.card = 6 := by
    dsimp [S6]
    rw [Finset.card_insert_of_notMem (by simp [hAC, hAI, hAB, hAD, hAJ]),
        Finset.card_insert_of_notMem (by simp [hCI, hCB, hCD, hCJ]),
        Finset.card_insert_of_notMem (by simp [hIB, hID, hIJ]),
        Finset.card_insert_of_notMem (by simp [hBD, hBJ]),
        Finset.card_pair hDJ]
  have hS6_sub : S6 ⊆ Y := by
    intro p hp; simp only [S6, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hA
    · exact hC
    · exact hI
    · exact D.hB_mem
    · exact D.hD_mem
    · exact D.hJ_mem
  have hI_in_PC : (y, P.a) ∈ D.P_C.biUnion id := by
    rw [D.hPC_union]; exact Finset.mem_erase.mpr ⟨hCI.symm, hI⟩
  obtain ⟨K_I, hKI_mem, hI_in_KI⟩ := Finset.mem_biUnion.mp hI_in_PC
  have hAB_ne_DJ : ({(x, P.a), D.B_pt} : Finset (E₁ × E₂)) ≠ {D.D_pt, D.J_pt} := fun h => by
    have : (x, P.a) ∈ ({D.D_pt, D.J_pt} : Finset (E₁ × E₂)) := h ▸ (by simp)
    simp [hAD, hAJ] at this
  have hKI_ne_AB : K_I ≠ {(x, P.a), D.B_pt} := fun h => by
    rw [h] at hI_in_KI; simp [hAI.symm, hIB] at hI_in_KI
  have hKI_ne_DJ : K_I ≠ {D.D_pt, D.J_pt} := fun h => by
    rw [h] at hI_in_KI; simp [hID, hIJ] at hI_in_KI
  have hPC_ge3 : 3 ≤ D.P_C.card := by
    have hsub3 : ({K_I, {(x, P.a), D.B_pt}, {D.D_pt, D.J_pt}} : Finset (Finset (E₁ × E₂))) ⊆ D.P_C := by
      intro K hK; simp only [Finset.mem_insert, Finset.mem_singleton] at hK
      rcases hK with rfl | rfl | rfl
      · exact hKI_mem
      · exact D.hAB_in_PC
      · exact D.hDJ_in_PC
    have hc3 : ({K_I, {(x, P.a), D.B_pt}, {D.D_pt, D.J_pt}} : Finset (Finset (E₁ × E₂))).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hKI_ne_AB, hKI_ne_DJ]),
          Finset.card_pair hAB_ne_DJ]
    exact hc3 ▸ Finset.card_le_card hsub3
  have hm_ge4 : 4 ≤ m := by have := D.hPC_card; omega
  have hACI_lit : IsLitSet (K₁ ×ˢ K₂) (({(x, P.a), (x, P.c), (y, P.a)} : Finset _) : Set _) := by
    have hsub : ({(x, P.a), (x, P.c), (y, P.a)} : Finset (E₁ × E₂)) ⊆ X ×ˢ S := by
      intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · exact hY hA
      · exact hY hC
      · exact hY hI
    rw [isLitSet_prod_iff hK₁ hK₂ hX hS hsub]
    constructor
    · obtain ⟨_, u₁, h1, h2⟩ := hxy_c
      refine ⟨u₁, fun r hr => ?_⟩
      simp only [Finset.mem_coe, Finset.image_insert, Finset.image_singleton,
        Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl <;> assumption
    · obtain ⟨_, u₂, h1, h2⟩ := P.hac
      refine ⟨u₂, fun s hs => ?_⟩
      simp only [Finset.mem_coe, Finset.image_insert, Finset.image_singleton,
        Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl <;> assumption
  have hm_le_n3 : m + 3 ≤ Y.card := by
    let L : List (Finset (E₁ × E₂)) := [{(x, P.a), (x, P.c), (y, P.a)}, {D.D_pt, D.J_pt}, {D.B_pt}]
    have hL_lit : ∀ C ∈ L, IsLitSet (K₁ ×ˢ K₂) (C : Set (E₁ × E₂)) := by
      intro C hC; simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hC
      rcases hC with rfl | rfl | rfl
      · exact hACI_lit
      · exact D.hDJ_lit
      · simpa using isLitSet_singleton_of_frontier hB (hY_fr D.hB_mem)
    have hW : ∀ w ∈ S6, ∃ C ∈ L, w ∈ C := by
      intro w hw; simp only [S6, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨{(x, P.a), (x, P.c), (y, P.a)}, by simp [L], by simp⟩
      · exact ⟨{(x, P.a), (x, P.c), (y, P.a)}, by simp [L], by simp⟩
      · exact ⟨{(x, P.a), (x, P.c), (y, P.a)}, by simp [L], by simp⟩
      · exact ⟨{D.B_pt}, by simp [L], by simp⟩
      · exact ⟨{D.D_pt, D.J_pt}, by simp [L], by simp⟩
      · exact ⟨{D.D_pt, D.J_pt}, by simp [L], by simp⟩
    have hle := minLights_le_add_sdiff hB hY_fr L hL_lit hW
    rw [Finset.card_sdiff_of_subset hS6_sub, hS6_card] at hle
    have hY6 : 6 ≤ Y.card := hS6_card ▸ Finset.card_le_card hS6_sub
    simp only [L, List.length_cons, List.length_nil] at hle
    change m ≤ _ at hle
    omega
  have hm4_lit : m = 4 →
      IsLitSet (K₁ ×ˢ K₂) ((Y \ {(x, P.a), (x, P.c), D.B_pt, D.D_pt, D.J_pt} : Finset _) : Set _) ∧
      IsLitSet (K₁ ×ˢ K₂) ((Y \ {(x, P.a), (x, P.c), D.B_pt, D.D_pt, D.F_pt} : Finset _) : Set _) := by
    intro hm4
    have hPC3 : D.P_C.card = 3 := by rw [D.hPC_card]; omega
    have hPA3 : D.P_A.card = 3 := by rw [D.hPA_card]; omega
    have hPC_eq : D.P_C = {K_I, {(x, P.a), D.B_pt}, {D.D_pt, D.J_pt}} := by
      have hsub3 : ({K_I, {(x, P.a), D.B_pt}, {D.D_pt, D.J_pt}} : Finset (Finset (E₁ × E₂))) ⊆ D.P_C := by
        intro K hK; simp only [Finset.mem_insert, Finset.mem_singleton] at hK
        rcases hK with rfl | rfl | rfl
        · exact hKI_mem
        · exact D.hAB_in_PC
        · exact D.hDJ_in_PC
      have hc3 : ({K_I, {(x, P.a), D.B_pt}, {D.D_pt, D.J_pt}} : Finset (Finset (E₁ × E₂))).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hKI_ne_AB, hKI_ne_DJ]),
            Finset.card_pair hAB_ne_DJ]
      exact (Finset.eq_of_subset_of_card_le hsub3 (by omega)).symm
    have hKI_eq : K_I = Y \ {(x, P.a), (x, P.c), D.B_pt, D.D_pt, D.J_pt} := by
      ext z
      have h1 : z ∈ D.P_C.biUnion id ↔ z ∈ Y.erase (x, P.c) := by rw [D.hPC_union]
      rw [hPC_eq] at h1
      simp only [Finset.biUnion_insert, Finset.singleton_biUnion, id_eq, Finset.mem_union,
        Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at h1 ⊢
      constructor
      · intro hz
        have hzY : z ∈ Y := (h1.mp (Or.inl hz)).2
        have hzC : z ≠ (x, P.c) := (h1.mp (Or.inl hz)).1
        have hdisj1 : Disjoint K_I {(x, P.a), D.B_pt} :=
          D.hPC_disj hKI_mem D.hAB_in_PC hKI_ne_AB
        have hdisj2 : Disjoint K_I {D.D_pt, D.J_pt} :=
          D.hPC_disj hKI_mem D.hDJ_in_PC hKI_ne_DJ
        refine ⟨hzY, ?_⟩
        rintro (rfl | rfl | rfl | rfl | rfl)
        · exact Finset.disjoint_left.mp hdisj1 hz (by simp)
        · exact hzC rfl
        · exact Finset.disjoint_left.mp hdisj1 hz (by simp)
        · exact Finset.disjoint_left.mp hdisj2 hz (by simp)
        · exact Finset.disjoint_left.mp hdisj2 hz (by simp)
      · rintro ⟨hzY, hznot⟩
        have hzc : z ≠ (x, P.c) := fun h => hznot (Or.inr (Or.inl h))
        rcases h1.mpr ⟨hzc, hzY⟩ with hzK | hzAB | hzDJ
        · exact hzK
        · rcases hzAB with rfl | rfl
          · exact (hznot (Or.inl rfl)).elim
          · exact (hznot (Or.inr (Or.inr (Or.inl rfl)))).elim
        · rcases hzDJ with rfl | rfl
          · exact (hznot (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).elim
          · exact (hznot (Or.inr (Or.inr (Or.inr (Or.inr rfl))))).elim
    have hJ_in_PA : D.J_pt ∈ D.P_A.biUnion id := by
      rw [D.hPA_union]; exact Finset.mem_erase.mpr ⟨hAJ.symm, D.hJ_mem⟩
    obtain ⟨K_J, hKJ_mem, hJ_in_KJ⟩ := Finset.mem_biUnion.mp hJ_in_PA
    have hCD_ne_BF : ({(x, P.c), D.D_pt} : Finset (E₁ × E₂)) ≠ {D.B_pt, D.F_pt} := fun h => by
      have : (x, P.c) ∈ ({D.B_pt, D.F_pt} : Finset (E₁ × E₂)) := h ▸ (by simp)
      simp [hCB, hCF] at this
    have hKJ_ne_CD : K_J ≠ {(x, P.c), D.D_pt} := fun h => by
      rw [h] at hJ_in_KJ; simp [hCJ.symm, hDJ.symm] at hJ_in_KJ
    have hKJ_ne_BF : K_J ≠ {D.B_pt, D.F_pt} := fun h => by
      rw [h] at hJ_in_KJ; simp [hBJ.symm, hJF] at hJ_in_KJ
    have hPA_eq : D.P_A = {K_J, {(x, P.c), D.D_pt}, {D.B_pt, D.F_pt}} := by
      have hsub3 : ({K_J, {(x, P.c), D.D_pt}, {D.B_pt, D.F_pt}} : Finset (Finset (E₁ × E₂))) ⊆ D.P_A := by
        intro K hK; simp only [Finset.mem_insert, Finset.mem_singleton] at hK
        rcases hK with rfl | rfl | rfl
        · exact hKJ_mem
        · exact D.hCD_in_PA
        · exact D.hBF_in_PA
      have hc3 : ({K_J, {(x, P.c), D.D_pt}, {D.B_pt, D.F_pt}} : Finset (Finset (E₁ × E₂))).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hKJ_ne_CD, hKJ_ne_BF]),
            Finset.card_pair hCD_ne_BF]
      exact (Finset.eq_of_subset_of_card_le hsub3 (by omega)).symm
    have hKJ_eq : K_J = Y \ {(x, P.a), (x, P.c), D.B_pt, D.D_pt, D.F_pt} := by
      ext z
      have h1 : z ∈ D.P_A.biUnion id ↔ z ∈ Y.erase (x, P.a) := by rw [D.hPA_union]
      rw [hPA_eq] at h1
      simp only [Finset.biUnion_insert, Finset.singleton_biUnion, id_eq, Finset.mem_union,
        Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at h1 ⊢
      constructor
      · intro hz
        have hzY : z ∈ Y := (h1.mp (Or.inl hz)).2
        have hzA : z ≠ (x, P.a) := (h1.mp (Or.inl hz)).1
        have hdisj1 : Disjoint K_J {(x, P.c), D.D_pt} :=
          D.hPA_disj hKJ_mem D.hCD_in_PA hKJ_ne_CD
        have hdisj2 : Disjoint K_J {D.B_pt, D.F_pt} :=
          D.hPA_disj hKJ_mem D.hBF_in_PA hKJ_ne_BF
        refine ⟨hzY, ?_⟩
        rintro (rfl | rfl | rfl | rfl | rfl)
        · exact hzA rfl
        · exact Finset.disjoint_left.mp hdisj1 hz (by simp)
        · exact Finset.disjoint_left.mp hdisj2 hz (by simp)
        · exact Finset.disjoint_left.mp hdisj1 hz (by simp)
        · exact Finset.disjoint_left.mp hdisj2 hz (by simp)
      · rintro ⟨hzY, hznot⟩
        have hza : z ≠ (x, P.a) := fun h => hznot (Or.inl h)
        rcases h1.mpr ⟨hza, hzY⟩ with hzK | hzCD | hzBF
        · exact hzK
        · rcases hzCD with rfl | rfl
          · exact (hznot (Or.inr (Or.inl rfl))).elim
          · exact (hznot (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).elim
        · rcases hzBF with rfl | rfl
          · exact (hznot (Or.inr (Or.inr (Or.inl rfl)))).elim
          · exact (hznot (Or.inr (Or.inr (Or.inr (Or.inr rfl))))).elim
    exact ⟨hKI_eq ▸ (D.hPC_props K_I hKI_mem).2.2, hKJ_eq ▸ (D.hPA_props K_J hKJ_mem).2.2⟩
  have hm4_le8 : m = 4 → Y.card ≤ 8 := by
    intro hm4
    obtain ⟨hLC_lit, hLA_lit⟩ := hm4_lit hm4
    let S5C : Finset (E₁ × E₂) := {(x, P.a), (x, P.c), D.B_pt, D.D_pt, D.J_pt}
    let S5A : Finset (E₁ × E₂) := {(x, P.a), (x, P.c), D.B_pt, D.D_pt, D.F_pt}
    have hS5C_card : S5C.card = 5 := by
      dsimp [S5C]
      rw [Finset.card_insert_of_notMem (by simp [hAC, hAB, hAD, hAJ]),
          Finset.card_insert_of_notMem (by simp [hCB, hCD, hCJ]),
          Finset.card_insert_of_notMem (by simp [hBD, hBJ]),
          Finset.card_pair hDJ]
    have hS5A_card : S5A.card = 5 := by
      dsimp [S5A]
      rw [Finset.card_insert_of_notMem (by simp [hAC, hAB, hAD, D.hAF_ne]),
          Finset.card_insert_of_notMem (by simp [hCB, hCD, hCF]),
          Finset.card_insert_of_notMem (by simp [hBD, D.hBF_ne]),
          Finset.card_pair hDF]
    have hS5C_sub : S5C ⊆ Y := by
      intro p hp; simp only [S5C, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · exact hA
      · exact hC
      · exact D.hB_mem
      · exact D.hD_mem
      · exact D.hJ_mem
    have hS5A_sub : S5A ⊆ Y := by
      intro p hp; simp only [S5A, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · exact hA
      · exact hC
      · exact D.hB_mem
      · exact D.hD_mem
      · exact D.hF_mem
    have hLC_props := critical_lit_size_props hdim hK₁ hK₂ hX hS hNoT P hY hCrit
      (C := Y \ S5C) Finset.sdiff_subset hLC_lit
    have hLA_props := critical_lit_size_props hdim hK₁ hK₂ hX hS hNoT P hY hCrit
      (C := Y \ S5A) Finset.sdiff_subset hLA_lit
    have hLC_card : (Y \ S5C).card = Y.card - 5 := by
      rw [Finset.card_sdiff_of_subset hS5C_sub, hS5C_card]
    have hLA_card : (Y \ S5A).card = Y.card - 5 := by
      rw [Finset.card_sdiff_of_subset hS5A_sub, hS5A_card]
    have hY5 : 5 ≤ Y.card := hS5C_card ▸ Finset.card_le_card hS5C_sub
    have hle9 : Y.card ≤ 9 := by omega
    by_contra hgt8
    have h9 : Y.card = 9 := by omega
    have hLC4 : (Y \ S5C).card = 4 := by omega
    have hLA4 : (Y \ S5A).card = 4 := by omega
    have habC := hLC_props.2.2 hLC4
    have habA := hLA_props.2.2 hLA4
    let W := Y \ {(x, P.a), (x, P.c), D.B_pt, D.D_pt}
    have hLC_er : Y \ S5C = W.erase D.J_pt := by
      ext z; simp only [S5C, W, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hzY, hnot⟩
        exact ⟨fun h => hnot (Or.inr (Or.inr (Or.inr (Or.inr h)))), hzY, fun h => by
          rcases h with h | h | h | h
          · exact hnot (Or.inl h)
          · exact hnot (Or.inr (Or.inl h))
          · exact hnot (Or.inr (Or.inr (Or.inl h)))
          · exact hnot (Or.inr (Or.inr (Or.inr (Or.inl h))))⟩
      · rintro ⟨hzJ, hzY, hnot⟩
        exact ⟨hzY, fun h => by
          rcases h with h | h | h | h | h
          · exact hnot (Or.inl h)
          · exact hnot (Or.inr (Or.inl h))
          · exact hnot (Or.inr (Or.inr (Or.inl h)))
          · exact hnot (Or.inr (Or.inr (Or.inr h)))
          · exact hzJ h⟩
    have hLA_er : Y \ S5A = W.erase D.F_pt := by
      ext z; simp only [S5A, W, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hzY, hnot⟩
        exact ⟨fun h => hnot (Or.inr (Or.inr (Or.inr (Or.inr h)))), hzY, fun h => by
          rcases h with h | h | h | h
          · exact hnot (Or.inl h)
          · exact hnot (Or.inr (Or.inl h))
          · exact hnot (Or.inr (Or.inr (Or.inl h)))
          · exact hnot (Or.inr (Or.inr (Or.inr (Or.inl h))))⟩
      · rintro ⟨hzF, hzY, hnot⟩
        exact ⟨hzY, fun h => by
          rcases h with h | h | h | h | h
          · exact hnot (Or.inl h)
          · exact hnot (Or.inr (Or.inl h))
          · exact hnot (Or.inr (Or.inr (Or.inl h)))
          · exact hnot (Or.inr (Or.inr (Or.inr h)))
          · exact hzF h⟩
    have hFW : D.F_pt ∈ W := Finset.mem_sdiff.mpr
      ⟨D.hF_mem, by simp [D.hAF_ne.symm, hCF.symm, D.hBF_ne.symm, hDF.symm]⟩
    have hJ_not_ab : ¬ (D.J_pt.2 = P.a ∨ D.J_pt.2 = P.b) := by
      rintro (h1 | h1) <;> rcases D.hJ_snd with h2 | h2
      · exact P.hac_ne (h1.symm.trans h2)
      · exact P.had_ne (h1.symm.trans h2)
      · exact P.hbc_ne (h1.symm.trans h2)
      · exact P.hbd_ne (h1.symm.trans h2)
    have hfiltC : (Y \ S5C).filter (fun p => p.2 = P.a ∨ p.2 = P.b) =
        W.filter (fun p => p.2 = P.a ∨ p.2 = P.b) := by
      rw [hLC_er]; ext z; simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨⟨_, hzW⟩, hab⟩; exact ⟨hzW, hab⟩
      · rintro ⟨hzW, hab⟩; exact ⟨⟨fun h => hJ_not_ab (h ▸ hab), hzW⟩, hab⟩
    have hfiltA : (Y \ S5A).filter (fun p => p.2 = P.a ∨ p.2 = P.b) =
        (W.filter (fun p => p.2 = P.a ∨ p.2 = P.b)).erase D.F_pt := by
      rw [hLA_er]; ext z; simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
    have hF_in_filt : D.F_pt ∈ W.filter (fun p => p.2 = P.a ∨ p.2 = P.b) :=
      Finset.mem_filter.mpr ⟨hFW, D.hF_snd⟩
    rw [hfiltC] at habC
    rw [hfiltA, Finset.card_erase_of_mem hF_in_filt, habC] at habA
    omega
  exact ⟨hm_ge4, hm_le_n3, hS6_card, hm4_le8, hm4_lit⟩

/-- Lower bound 7: any critical `Y ⊆ X ×ˢ S` with a lit triple has `7 ≤ Y.card`. -/
private theorem card_ge_seven_of_critical_not_noLitTriple
    (hdim : 1 ≤ Module.finrank ℝ (E₁ × E₂))
    {K₁ : Set E₁} {K₂ : Set E₂} (hK₁ : IsConvexBody K₁) (hK₂ : IsConvexBody K₂)
    {X : Finset E₁} {S : Finset E₂}
    (hX : (X : Set E₁) ⊆ frontier K₁) (hS : (S : Set E₂) ⊆ frontier K₂)
    (hNoT : NoLitTriple K₁ (X : Set E₁))
    (P : P4Data K₂ S) {Y : Finset (E₁ × E₂)} (hY : Y ⊆ X ×ˢ S)
    (hCrit : IsCritical (K₁ ×ˢ K₂) Y)
    (hTriple : ¬ NoLitTriple (K₁ ×ˢ K₂) (Y : Set (E₁ × E₂))) :
    7 ≤ Y.card := by
  obtain ⟨P', x, y, hxy, hxy_c, hA, hC, hI⟩ :=
    exists_oriented_triple_of_not_noLitTriple hdim hK₁ hK₂ hX hS hNoT P hY hCrit hTriple
  let D := buildCriticalTripleData hdim hK₁ hK₂ hX hS hNoT P' hY hCrit hxy hxy_c hA hC hI
  obtain ⟨hm4, hmn, _, _, _⟩ :=
    D.card_bounds hdim hK₁ hK₂ hX hS hNoT P' hY hCrit hxy hxy_c hA hC hI
  omega

/-- Lower bound 9 (triangle-free `X`): any critical `Y ⊆ X ×ˢ S` with a lit triple has `9 ≤ Y.card`. -/
private theorem card_ge_nine_of_critical_triangleFree_not_noLitTriple
    (hdim : 1 ≤ Module.finrank ℝ (E₁ × E₂))
    {K₁ : Set E₁} {K₂ : Set E₂} (hK₁ : IsConvexBody K₁) (hK₂ : IsConvexBody K₂)
    {X : Finset E₁} {S : Finset E₂}
    (hX : (X : Set E₁) ⊆ frontier K₁) (hS : (S : Set E₂) ⊆ frontier K₂)
    (hTF : IsTriangleFree (compatGraph K₁ X))
    (P : P4Data K₂ S) {Y : Finset (E₁ × E₂)} (hY : Y ⊆ X ×ˢ S)
    (hCrit : IsCritical (K₁ ×ˢ K₂) Y)
    (hTriple : ¬ NoLitTriple (K₁ ×ˢ K₂) (Y : Set (E₁ × E₂))) :
    9 ≤ Y.card := by
  have hNoT : NoLitTriple K₁ (X : Set E₁) := noLitTriple_of_isTriangleFree hTF
  have hY_fr := subset_frontier_prod hK₁ hK₂ hX hS hY
  have hB := hK₁.prod hK₂
  obtain ⟨P', x, y, hxy, hxy_c, hA, hC, hI⟩ :=
    exists_oriented_triple_of_not_noLitTriple hdim hK₁ hK₂ hX hS hNoT P hY hCrit hTriple
  let D := buildCriticalTripleData hdim hK₁ hK₂ hX hS hNoT P' hY hCrit hxy hxy_c hA hC hI
  obtain ⟨hm4, _, hS6_card, _, hm4_lit⟩ :=
    D.card_bounds hdim hK₁ hK₂ hX hS hNoT P' hY hCrit hxy hxy_c hA hC hI
  have hxX : x ∈ X := (Finset.mem_product.mp (hY hA)).1
  have hyX : y ∈ X := (Finset.mem_product.mp (hY hI)).1
  have hwX : D.B_pt.1 ∈ X := (Finset.mem_product.mp (hY D.hB_mem)).1
  have hzX : D.D_pt.1 ∈ X := (Finset.mem_product.mp (hY D.hD_mem)).1
  have hw_ne_y : D.B_pt.1 ≠ y := fun h =>
    critical_no_row_ba hdim hK₁ hK₂ hX hS P' hY hCrit
      (show (y, P'.b) ∈ Y by rw [← h, ← D.hB_snd]; exact D.hB_mem) hI
  have hw_ncompat_y : ¬ AreCompatible K₁ D.B_pt.1 y := fun hwy =>
    hTF ⟨x, hxX⟩ ⟨D.B_pt.1, hwX⟩ ⟨y, hyX⟩ D.hB_compat_x hwy hxy_c
  have hF_ne_I : D.F_pt ≠ (y, P'.a) := by
    intro hFI
    have hBF_sub : ({D.B_pt, D.F_pt} : Finset (E₁ × E₂)) ⊆ X ×ˢ S :=
      Finset.insert_subset (hY D.hB_mem) (Finset.singleton_subset_iff.mpr (hY D.hF_mem))
    obtain ⟨⟨u₁, hu₁⟩, _⟩ := (isLitSet_prod_iff hK₁ hK₂ hX hS hBF_sub).mp D.hBF_lit
    have h1 : Illuminates K₁ u₁ D.B_pt.1 := hu₁ _ (Finset.mem_image.mpr ⟨D.B_pt, by simp, rfl⟩)
    have h2 : Illuminates K₁ u₁ y := by
      have : y = D.F_pt.1 := by rw [hFI]
      rw [this]; exact hu₁ _ (Finset.mem_image.mpr ⟨D.F_pt, by simp, rfl⟩)
    exact hw_ncompat_y ⟨hw_ne_y, u₁, h1, h2⟩
  let S6 : Finset (E₁ × E₂) := {(x, P'.a), (x, P'.c), (y, P'.a), D.B_pt, D.D_pt, D.J_pt}
  have hF_not_S6 : D.F_pt ∉ S6 := by
    simp only [S6, Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h | h | h | h | h)
    · exact D.hAF_ne h.symm
    · rcases D.hF_snd with h1 | h1
      · exact P'.hac_ne (h1.symm.trans (congrArg Prod.snd h))
      · exact P'.hbc_ne (h1.symm.trans (congrArg Prod.snd h))
    · exact hF_ne_I h
    · exact D.hBF_ne h.symm
    · rcases D.hF_snd with h1 | h1
      · exact P'.had_ne (h1.symm.trans (by rw [← D.hD_snd, h]))
      · exact P'.hbd_ne (h1.symm.trans (by rw [← D.hD_snd, h]))
    · rcases D.hF_snd with h1 | h1 <;> rcases D.hJ_snd with h2 | h2
      · exact P'.hac_ne (h1.symm.trans (by rw [← h2, h]))
      · exact P'.had_ne (h1.symm.trans (by rw [← h2, h]))
      · exact P'.hbc_ne (h1.symm.trans (by rw [← h2, h]))
      · exact P'.hbd_ne (h1.symm.trans (by rw [← h2, h]))
  let S7 := insert D.F_pt S6
  have hS7_card : S7.card = 7 := by rw [Finset.card_insert_of_notMem hF_not_S6, hS6_card]
  have hS7_sub : S7 ⊆ Y := by
    intro p hp; simp only [S7, S6, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact D.hF_mem
    · exact hA
    · exact hC
    · exact hI
    · exact D.hB_mem
    · exact D.hD_mem
    · exact D.hJ_mem
  have hACI_lit : IsLitSet (K₁ ×ˢ K₂) (({(x, P'.a), (x, P'.c), (y, P'.a)} : Finset _) : Set _) := by
    have hsub : ({(x, P'.a), (x, P'.c), (y, P'.a)} : Finset (E₁ × E₂)) ⊆ X ×ˢ S := by
      intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · exact hY hA
      · exact hY hC
      · exact hY hI
    rw [isLitSet_prod_iff hK₁ hK₂ hX hS hsub]
    constructor
    · obtain ⟨_, u₁, h1, h2⟩ := hxy_c
      exact ⟨u₁, fun r hr => by
        simp only [Finset.mem_coe, Finset.image_insert, Finset.image_singleton,
          Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl <;> assumption⟩
    · obtain ⟨_, u₂, h1, h2⟩ := P'.hac
      exact ⟨u₂, fun s hs => by
        simp only [Finset.mem_coe, Finset.image_insert, Finset.image_singleton,
          Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl | rfl <;> assumption⟩
  have hm_le_n4 : minLights (K₁ ×ˢ K₂) (Y : Set (E₁ × E₂)) + 4 ≤ Y.card := by
    let L : List (Finset (E₁ × E₂)) := [{(x, P'.a), (x, P'.c), (y, P'.a)}, {D.B_pt, D.F_pt}, {D.D_pt, D.J_pt}]
    have hL_lit : ∀ C ∈ L, IsLitSet (K₁ ×ˢ K₂) (C : Set (E₁ × E₂)) := by
      intro C hC; simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hC
      rcases hC with rfl | rfl | rfl
      · exact hACI_lit
      · exact D.hBF_lit
      · exact D.hDJ_lit
    have hW : ∀ w ∈ S7, ∃ C ∈ L, w ∈ C := by
      intro w hw; simp only [S7, S6, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨{D.B_pt, D.F_pt}, by simp [L], by simp⟩
      · exact ⟨{(x, P'.a), (x, P'.c), (y, P'.a)}, by simp [L], by simp⟩
      · exact ⟨{(x, P'.a), (x, P'.c), (y, P'.a)}, by simp [L], by simp⟩
      · exact ⟨{(x, P'.a), (x, P'.c), (y, P'.a)}, by simp [L], by simp⟩
      · exact ⟨{D.B_pt, D.F_pt}, by simp [L], by simp⟩
      · exact ⟨{D.D_pt, D.J_pt}, by simp [L], by simp⟩
      · exact ⟨{D.D_pt, D.J_pt}, by simp [L], by simp⟩
    have hle := minLights_le_add_sdiff hB hY_fr L hL_lit hW
    rw [Finset.card_sdiff_of_subset hS7_sub, hS7_card] at hle
    have hY7 : 7 ≤ Y.card := hS7_card ▸ Finset.card_le_card hS7_sub
    simp only [L, List.length_cons, List.length_nil] at hle
    omega
  by_contra hlt9
  have hY8 : Y.card = 8 := by omega
  have hm_eq4 : minLights (K₁ ×ˢ K₂) (Y : Set (E₁ × E₂)) = 4 := by omega
  obtain ⟨hLC_lit, hLA_lit⟩ := hm4_lit hm_eq4
  have hdiff1 : (Y \ S7).card = 1 := by rw [Finset.card_sdiff_of_subset hS7_sub, hY8, hS7_card]
  obtain ⟨G, hG_eq⟩ := Finset.card_eq_one.mp hdiff1
  have hG_sdiff : G ∈ Y \ S7 := by rw [hG_eq]; simp
  have hG_mem : G ∈ Y := (Finset.mem_sdiff.mp hG_sdiff).1
  have hG_not_S7 : G ∉ S7 := (Finset.mem_sdiff.mp hG_sdiff).2
  have hY_mem : ∀ z, z ∈ Y ↔ z = G ∨ z ∈ S7 := by
    intro z; constructor
    · intro hz
      by_cases hz7 : z ∈ S7
      · exact Or.inr hz7
      · have : z ∈ Y \ S7 := Finset.mem_sdiff.mpr ⟨hz, hz7⟩
        rw [hG_eq, Finset.mem_singleton] at this; exact Or.inl this
    · rintro (rfl | hz7)
      · exact hG_mem
      · exact hS7_sub hz7
  have hG_ne_I : G ≠ (y, P'.a) := fun h => hG_not_S7 (h ▸ by simp [S7, S6])
  have hG_ne_F : G ≠ D.F_pt := fun h => hG_not_S7 (h ▸ by simp [S7])
  have hG_ne_J : G ≠ D.J_pt := fun h => hG_not_S7 (h ▸ by simp [S7, S6])
  have hI_ne_J : (y, P'.a) ≠ D.J_pt := fun h => by
    rcases D.hJ_snd with h1 | h1
    · exact P'.hac_ne (by rw [← h1, ← h])
    · exact P'.had_ne (by rw [← h1, ← h])
  have hLC_eq : Y \ {(x, P'.a), (x, P'.c), D.B_pt, D.D_pt, D.J_pt} = {(y, P'.a), D.F_pt, G} := by
    ext z
    simp only [Finset.mem_sdiff, hY_mem, Finset.mem_insert, Finset.mem_singleton, S7, S6]
    constructor
    · rintro ⟨hz, hnot⟩
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl rfl)
      · exact (hnot (Or.inl rfl)).elim
      · exact (hnot (Or.inr (Or.inl rfl))).elim
      · exact Or.inl rfl
      · exact (hnot (Or.inr (Or.inr (Or.inl rfl)))).elim
      · exact (hnot (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).elim
      · exact (hnot (Or.inr (Or.inr (Or.inr (Or.inr rfl))))).elim
    · rintro (rfl | rfl | rfl)
      · refine ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), ?_⟩
        rintro (h | h | h | h | h)
        · exact hxy (congrArg Prod.fst h).symm
        · exact P'.hac_ne (congrArg Prod.snd h)
        · exact P'.hba_ne (D.hB_snd.symm.trans (congrArg Prod.snd h).symm)
        · exact P'.had_ne (by rw [← D.hD_snd, ← h])
        · exact hI_ne_J h
      · refine ⟨Or.inr (Or.inl rfl), fun h => hF_not_S6 ?_⟩
        simp only [S6, Finset.mem_insert, Finset.mem_singleton]
        rcases h with h | h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
      · refine ⟨Or.inl rfl, fun h => hG_not_S7 ?_⟩
        simp only [S7, S6, Finset.mem_insert, Finset.mem_singleton]
        rcases h with h | h | h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
  have hLA_eq : Y \ {(x, P'.a), (x, P'.c), D.B_pt, D.D_pt, D.F_pt} = {(y, P'.a), D.J_pt, G} := by
    ext z
    simp only [Finset.mem_sdiff, hY_mem, Finset.mem_insert, Finset.mem_singleton, S7, S6]
    constructor
    · rintro ⟨hz, hnot⟩
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inr rfl)
      · exact (hnot (Or.inr (Or.inr (Or.inr (Or.inr rfl))))).elim
      · exact (hnot (Or.inl rfl)).elim
      · exact (hnot (Or.inr (Or.inl rfl))).elim
      · exact Or.inl rfl
      · exact (hnot (Or.inr (Or.inr (Or.inl rfl)))).elim
      · exact (hnot (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).elim
      · exact Or.inr (Or.inl rfl)
    · rintro (rfl | rfl | rfl)
      · refine ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), ?_⟩
        rintro (h | h | h | h | h)
        · exact hxy (congrArg Prod.fst h).symm
        · exact P'.hac_ne (congrArg Prod.snd h)
        · exact P'.hba_ne (D.hB_snd.symm.trans (congrArg Prod.snd h).symm)
        · exact P'.had_ne (by rw [← D.hD_snd, ← h])
        · exact hF_ne_I h.symm
      · refine ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))), ?_⟩
        rintro (h | h | h | h | h)
        · rcases D.hJ_snd with h1 | h1
          · exact P'.hac_ne.symm (h1.symm.trans (congrArg Prod.snd h))
          · exact P'.had_ne.symm (h1.symm.trans (congrArg Prod.snd h))
        · exact D.hCJ_ne h.symm
        · rcases D.hJ_snd with h1 | h1
          · exact P'.hbc_ne (D.hB_snd.symm.trans (by rw [← h1, h]))
          · exact P'.hbd_ne (D.hB_snd.symm.trans (by rw [← h1, h]))
        · exact D.hDJ_ne h.symm
        · exact hF_not_S6 (h ▸ by simp [S6])
      · refine ⟨Or.inl rfl, fun h => hG_not_S7 ?_⟩
        simp only [S7, S6, Finset.mem_insert, Finset.mem_singleton]
        rcases h with h | h | h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
        · exact Or.inl h
  rw [hLC_eq] at hLC_lit
  rw [hLA_eq] at hLA_lit
  have hLC_subY : ({(y, P'.a), D.F_pt, G} : Finset (E₁ × E₂)) ⊆ Y := by
    rw [← hLC_eq]; exact Finset.sdiff_subset
  have hLA_subY : ({(y, P'.a), D.J_pt, G} : Finset (E₁ × E₂)) ⊆ Y := by
    rw [← hLA_eq]; exact Finset.sdiff_subset
  have hLC_card3 : ({(y, P'.a), D.F_pt, G} : Finset (E₁ × E₂)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hF_ne_I.symm, hG_ne_I.symm]),
        Finset.card_pair hG_ne_F.symm]
  have hLA_card3 : ({(y, P'.a), D.J_pt, G} : Finset (E₁ × E₂)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hI_ne_J, hG_ne_I.symm]),
        Finset.card_pair hG_ne_J.symm]
  have hLC_lbl := (critical_lit_size_props hdim hK₁ hK₂ hX hS hNoT P' hY hCrit hLC_subY hLC_lit).2.1 (by omega)
  have hLA_lbl := (critical_lit_size_props hdim hK₁ hK₂ hX hS hNoT P' hY hCrit hLA_subY hLA_lit).2.1 (by omega)
  have hF_a : D.F_pt.2 = P'.a := by
    rcases hLC_lbl D.F_pt (by simp) with h | h
    · exact h
    · rcases D.hF_snd with h1 | h1
      · exact h1
      · exact (P'.hbc_ne (h1.symm.trans h)).elim
  have hJ_c : D.J_pt.2 = P'.c := by
    rcases hLA_lbl D.J_pt (by simp) with h | h
    · rcases D.hJ_snd with h1 | h1
      · exact h1
      · exact (P'.had_ne (h.symm.trans h1)).elim
    · exact h
  have hG_c : G.2 = P'.c := by
    rcases hLC_lbl G (by simp) with hGa | hGc
    · exfalso
      have hfst_le := lit_fst_card_le_two hK₁ hK₂ hX hS hNoT (hLC_subY.trans hY) hLC_lit
      have hIF : y ≠ D.F_pt.1 := fun h => hF_ne_I (Prod.ext h.symm hF_a)
      have hIG : y ≠ G.1 := fun h => hG_ne_I (Prod.ext h.symm hGa)
      have hFG : D.F_pt.1 ≠ G.1 := fun h => hG_ne_F (Prod.ext h.symm (hGa.trans hF_a.symm))
      have h3 : (({(y, P'.a), D.F_pt, G} : Finset (E₁ × E₂)).image Prod.fst).card = 3 := by
        simp only [Finset.image_insert, Finset.image_singleton]
        rw [Finset.card_insert_of_notMem (by simp [hIF, hIG]), Finset.card_pair hFG]
      omega
    · exact hGc
  have hy_JG : y = D.J_pt.1 ∨ y = G.1 := by
    have hfst_le := lit_fst_card_le_two hK₁ hK₂ hX hS hNoT (hLA_subY.trans hY) hLA_lit
    have hJG : D.J_pt.1 ≠ G.1 := fun h => hG_ne_J (Prod.ext h.symm (hG_c.trans hJ_c.symm))
    by_contra hneither
    push Not at hneither
    have h3 : (({(y, P'.a), D.J_pt, G} : Finset (E₁ × E₂)).image Prod.fst).card = 3 := by
      simp only [Finset.image_insert, Finset.image_singleton]
      rw [Finset.card_insert_of_notMem (by simp [hneither.1, hneither.2]), Finset.card_pair hJG]
    omega
  have hz_ne_y : D.D_pt.1 ≠ y := by
    intro hzy
    rcases hy_JG with hyJ | hyG
    · exact critical_no_row_dc hdim hK₁ hK₂ hX hS P' hY hCrit
        (show (y, P'.d) ∈ Y by rw [← hzy, ← D.hD_snd]; exact D.hD_mem)
        (show (y, P'.c) ∈ Y by rw [hyJ, ← hJ_c]; exact D.hJ_mem)
    · exact critical_no_row_dc hdim hK₁ hK₂ hX hS P' hY hCrit
        (show (y, P'.d) ∈ Y by rw [← hzy, ← D.hD_snd]; exact D.hD_mem)
        (show (y, P'.c) ∈ Y by rw [hyG, ← hG_c]; exact hG_mem)
  have hz_ncompat_y : ¬ AreCompatible K₁ D.D_pt.1 y := fun hzy =>
    hTF ⟨x, hxX⟩ ⟨D.D_pt.1, hzX⟩ ⟨y, hyX⟩ D.hD_compat_x hzy hxy_c
  have hJ_fst_ne_y : D.J_pt.1 ≠ y := by
    intro hJy
    have hDJ_sub : ({D.D_pt, D.J_pt} : Finset (E₁ × E₂)) ⊆ X ×ˢ S :=
      Finset.insert_subset (hY D.hD_mem) (Finset.singleton_subset_iff.mpr (hY D.hJ_mem))
    obtain ⟨⟨u₁, hu₁⟩, _⟩ := (isLitSet_prod_iff hK₁ hK₂ hX hS hDJ_sub).mp D.hDJ_lit
    exact hz_ncompat_y ⟨hz_ne_y, u₁, hu₁ _ (Finset.mem_image.mpr ⟨D.D_pt, by simp, rfl⟩),
      hJy ▸ hu₁ _ (Finset.mem_image.mpr ⟨D.J_pt, by simp, rfl⟩)⟩
  have hG_fst : G.1 = y := by
    rcases hy_JG with hyJ | hyG
    · exact (hJ_fst_ne_y hyJ.symm).elim
    · exact hyG.symm
  have hACIG_lit : IsLitSet (K₁ ×ˢ K₂) (({(x, P'.a), (x, P'.c), (y, P'.a), G} : Finset _) : Set _) := by
    have hsub : ({(x, P'.a), (x, P'.c), (y, P'.a), G} : Finset (E₁ × E₂)) ⊆ X ×ˢ S := by
      intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact hY hA
      · exact hY hC
      · exact hY hI
      · exact hY hG_mem
    rw [isLitSet_prod_iff hK₁ hK₂ hX hS hsub]
    constructor
    · obtain ⟨_, u₁, h1, h2⟩ := hxy_c
      exact ⟨u₁, fun r hr => by
        simp only [Finset.mem_coe, Finset.image_insert, Finset.image_singleton,
          Finset.mem_insert, Finset.mem_singleton, hG_fst] at hr
        rcases hr with rfl | rfl | rfl | rfl <;> assumption⟩
    · obtain ⟨_, u₂, h1, h2⟩ := P'.hac
      exact ⟨u₂, fun s hs => by
        simp only [Finset.mem_coe, Finset.image_insert, Finset.image_singleton,
          Finset.mem_insert, Finset.mem_singleton, hG_c] at hs
        rcases hs with rfl | rfl | rfl | rfl <;> assumption⟩
  let L : List (Finset (E₁ × E₂)) :=
    [{(x, P'.a), (x, P'.c), (y, P'.a), G}, {D.B_pt, D.F_pt}, {D.D_pt, D.J_pt}]
  have hle3 := minLights_le_of_list_lit_cover (B := K₁ ×ˢ K₂) (Z := Y) L
    (fun C' hC' => by
      simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hC'
      rcases hC' with rfl | rfl | rfl
      · exact hACIG_lit
      · exact D.hBF_lit
      · exact D.hDJ_lit)
    (fun z hz => by
      have hz' := (hY_mem z).mp hz
      simp only [S7, S6, Finset.mem_insert, Finset.mem_singleton] at hz'
      rcases hz' with hG | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hG]; exact ⟨{(x, P'.a), (x, P'.c), (y, P'.a), G}, by simp [L], by simp⟩
      · exact ⟨{D.B_pt, D.F_pt}, by simp [L], by simp⟩
      · exact ⟨{(x, P'.a), (x, P'.c), (y, P'.a), G}, by simp [L], by simp⟩
      · exact ⟨{(x, P'.a), (x, P'.c), (y, P'.a), G}, by simp [L], by simp⟩
      · exact ⟨{(x, P'.a), (x, P'.c), (y, P'.a), G}, by simp [L], by simp⟩
      · exact ⟨{D.B_pt, D.F_pt}, by simp [L], by simp⟩
      · exact ⟨{D.D_pt, D.J_pt}, by simp [L], by simp⟩
      · exact ⟨{D.D_pt, D.J_pt}, by simp [L], by simp⟩)
  simp only [L, List.length_cons, List.length_nil] at hle3
  omega

end CriticalP4Analysis

/-! ### Section 4: Explicit 7-point and 9-point obstructions & Theorem 17.1 (`theorem_16_1_proof`) -/

section SharpObstructions

private theorem examplePoint6_injective : Function.Injective examplePoint6 := by
  have hcard : exampleSet6.card = 6 := DeletionClass.example6_valid.2.2.2.1
  have hinj : Set.InjOn examplePoint6 (Finset.univ : Finset (Fin 6)) := by
    rw [← Finset.card_image_iff]
    simpa [exampleSet6] using hcard
  intro u v huv
  exact hinj (Finset.mem_univ u) (Finset.mem_univ v) huv

private theorem examplePoint8_injective : Function.Injective examplePoint8 := by
  have hcard : exampleSet8.card = 8 := DeletionClass.example8_valid.2.2.2.1
  have hinj : Set.InjOn examplePoint8 (Finset.univ : Finset (Fin 8)) := by
    rw [← Finset.card_image_iff]
    simpa [exampleSet8] using hcard
  intro u v huv
  exact hinj (Finset.mem_univ u) (Finset.mem_univ v) huv

/-- Helper: a pair `{(x₁, s₁), (x₂, s₂)}` is lit when `x₁ = x₂ ∨ x₁ ~ x₂` and
`s₁ = s₂ ∨ s₁ ~ s₂`. -/
private theorem isLitSet_pair_prod {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [DecidableEq E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [DecidableEq E₂]
    {K₁ : Set E₁} {K₂ : Set E₂} (hK₁ : IsConvexBody K₁) (hK₂ : IsConvexBody K₂)
    {x₁ x₂ : E₁} {s₁ s₂ : E₂}
    (hx₁ : x₁ ∈ frontier K₁) (hx₂ : x₂ ∈ frontier K₁)
    (hs₁ : s₁ ∈ frontier K₂) (hs₂ : s₂ ∈ frontier K₂)
    (hx : x₁ = x₂ ∨ AreCompatible K₁ x₁ x₂) (hs : s₁ = s₂ ∨ AreCompatible K₂ s₁ s₂) :
    IsLitSet (K₁ ×ˢ K₂) (({(x₁, s₁), (x₂, s₂)} : Finset (E₁ × E₂)) : Set (E₁ × E₂)) := by
  have hu1 : ∃ u₁, Illuminates K₁ u₁ x₁ ∧ Illuminates K₁ u₁ x₂ := by
    rcases hx with rfl | ⟨_, u₁, h1, h2⟩
    · obtain ⟨u₁, hu₁⟩ := isLitSet_singleton_of_frontier hK₁ hx₁
      exact ⟨u₁, hu₁ x₁ rfl, hu₁ x₁ rfl⟩
    · exact ⟨u₁, h1, h2⟩
  have hu2 : ∃ u₂, Illuminates K₂ u₂ s₁ ∧ Illuminates K₂ u₂ s₂ := by
    rcases hs with rfl | ⟨_, u₂, h1, h2⟩
    · obtain ⟨u₂, hu₂⟩ := isLitSet_singleton_of_frontier hK₂ hs₁
      exact ⟨u₂, hu₂ s₁ rfl, hu₂ s₁ rfl⟩
    · exact ⟨u₂, h1, h2⟩
  obtain ⟨u₁, h1a, h1b⟩ := hu1
  obtain ⟨u₂, h2a, h2b⟩ := hu2
  refine ⟨(u₁, u₂), fun p hp => ?_⟩
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl
  · exact (illuminates_prod_iff hK₁ hK₂ hx₁ hs₁ (u₁, u₂)).mpr ⟨h1a, h2a⟩
  · exact (illuminates_prod_iff hK₁ hK₂ hx₂ hs₂ (u₁, u₂)).mpr ⟨h1b, h2b⟩

/-- Explicit 7-point obstruction on `exampleBody6 ×ˢ K₂` with `NoLitTriple`. -/
private theorem exists_obstruction_7 {d₂ : ℕ} (hd₂ : 1 ≤ d₂) {K₂ : Set (Fin d₂ → ℝ)}
    (hK₂ : IsConvexBody K₂) {S : Finset (Fin d₂ → ℝ)}
    (hS : (S : Set (Fin d₂ → ℝ)) ⊆ frontier K₂) (P : P4Data K₂ S) :
    ∃ (d₁ : ℕ) (_ : 1 ≤ d₁) (K₁ : Set (Fin d₁ → ℝ)) (_ : IsConvexBody K₁)
      (X : Finset (Fin d₁ → ℝ)) (_ : (X : Set (Fin d₁ → ℝ)) ⊆ frontier K₁)
      (_ : NoLitTriple K₁ (X : Set (Fin d₁ → ℝ)))
      (Y : Finset ((Fin d₁ → ℝ) × (Fin d₂ → ℝ))),
      Y ⊆ X ×ˢ S ∧ Y.card = 7 ∧ ¬ HasReduction (K₁ ×ˢ K₂) Y := by
  obtain ⟨hK6, hX6_fr, _, _, hX6_nt⟩ := DeletionClass.example6_valid
  let p := examplePoint6
  have hp_inj := examplePoint6_injective
  have hp_mem : ∀ i : Fin 6, p i ∈ exampleSet6 := fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hp_fr : ∀ i : Fin 6, p i ∈ frontier exampleBody6 := fun i => hX6_fr (hp_mem i)
  have hcomp : ∀ i j : Fin 6, i ≠ j →
      (AreCompatible exampleBody6 (p i) (p j) ↔
        ∀ k : Fin 8, ¬ ((i = (nonedges6 k).1 ∧ j = (nonedges6 k).2) ∨
                        (j = (nonedges6 k).1 ∧ i = (nonedges6 k).2))) :=
    DeletionClass.example6_compat_iff
  let e0 : (Fin 19 → ℝ) × (Fin d₂ → ℝ) := (p 5, P.a)
  let e1 : (Fin 19 → ℝ) × (Fin d₂ → ℝ) := (p 5, P.c)
  let e2 : (Fin 19 → ℝ) × (Fin d₂ → ℝ) := (p 0, P.b)
  let e3 : (Fin 19 → ℝ) × (Fin d₂ → ℝ) := (p 1, P.a)
  let e4 : (Fin 19 → ℝ) × (Fin d₂ → ℝ) := (p 2, P.c)
  let e5 : (Fin 19 → ℝ) × (Fin d₂ → ℝ) := (p 3, P.c)
  let e6 : (Fin 19 → ℝ) × (Fin d₂ → ℝ) := (p 4, P.d)
  let Y : Finset ((Fin 19 → ℝ) × (Fin d₂ → ℝ)) := {e0, e1, e2, e3, e4, e5, e6}
  have hY_sub : Y ⊆ exampleSet6 ×ˢ S := by
    intro z hz; simp only [Y, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact Finset.mem_product.mpr ⟨hp_mem _, by first | exact P.ha | exact P.hb | exact P.hc | exact P.hd⟩
  have hne : ∀ (i j : Fin 6) (s₁ s₂ : Fin d₂ → ℝ), i ≠ j → (p i, s₁) ≠ (p j, s₂) :=
    fun _ _ _ _ hij h => hij (hp_inj (congrArg Prod.fst h))
  have hY_card : Y.card = 7 := by
    dsimp [Y, e0, e1, e2, e3, e4, e5, e6]
    rw [Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h => P.hac_ne (congrArg Prod.snd h), hne 5 0 _ _ (by decide),
            hne 5 1 _ _ (by decide), hne 5 2 _ _ (by decide), hne 5 3 _ _ (by decide),
            hne 5 4 _ _ (by decide)⟩),
        Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hne 5 0 _ _ (by decide), hne 5 1 _ _ (by decide), hne 5 2 _ _ (by decide),
            hne 5 3 _ _ (by decide), hne 5 4 _ _ (by decide)⟩),
        Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hne 0 1 _ _ (by decide), hne 0 2 _ _ (by decide), hne 0 3 _ _ (by decide),
            hne 0 4 _ _ (by decide)⟩),
        Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hne 1 2 _ _ (by decide), hne 1 3 _ _ (by decide), hne 1 4 _ _ (by decide)⟩),
        Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hne 2 3 _ _ (by decide), hne 2 4 _ _ (by decide)⟩),
        Finset.card_pair (hne 3 4 _ _ (by decide))]
  have hdim : 1 ≤ Module.finrank ℝ ((Fin 19 → ℝ) × (Fin d₂ → ℝ)) := by
    simp [Module.finrank_prod]; omega
  have h01 : AreCompatible exampleBody6 (p 0) (p 1) := (hcomp 0 1 (by decide)).mpr (by decide)
  have h12 : AreCompatible exampleBody6 (p 1) (p 2) := (hcomp 1 2 (by decide)).mpr (by decide)
  have h23 : AreCompatible exampleBody6 (p 2) (p 3) := (hcomp 2 3 (by decide)).mpr (by decide)
  have h34 : AreCompatible exampleBody6 (p 3) (p 4) := (hcomp 3 4 (by decide)).mpr (by decide)
  have h50 : AreCompatible exampleBody6 (p 5) (p 0) := (hcomp 5 0 (by decide)).mpr (by decide)
  have h51 : AreCompatible exampleBody6 (p 5) (p 1) := (hcomp 5 1 (by decide)).mpr (by decide)
  have h54 : AreCompatible exampleBody6 (p 5) (p 4) := (hcomp 5 4 (by decide)).mpr (by decide)
  have h52_n : ¬ AreCompatible exampleBody6 (p 5) (p 2) := fun h => by
    have := (hcomp 5 2 (by decide)).mp h; exact absurd this (by decide)
  have h53_n : ¬ AreCompatible exampleBody6 (p 5) (p 3) := fun h => by
    have := (hcomp 5 3 (by decide)).mp h; exact absurd this (by decide)
  have h24_n : ¬ AreCompatible exampleBody6 (p 2) (p 4) := fun h => by
    have := (hcomp 2 4 (by decide)).mp h; exact absurd this (by decide)
  have hmY_ge4 : 4 ≤ minLights (exampleBody6 ×ˢ K₂) (Y : Set _) := by
    by_contra hlt4
    have hm_le3 : minLights (exampleBody6 ×ˢ K₂) (Y : Set _) ≤ 3 := by omega
    obtain ⟨Part, hPcard, hPprops, hPdisj, hPunion⟩ :=
      exists_lit_partition_of_minLights hdim (hK6.prod hK₂)
        (subset_frontier_prod hK6 hK₂ hX6_fr hS hY_sub)
    have hC_le3 : ∀ C ∈ Part, C.card ≤ 3 ∧ (C.card = 3 → C = {e0, e1, e3}) := by
      intro C hCP
      have hCY := (hPprops C hCP).2.1
      have hClit := (hPprops C hCP).2.2
      have hfst_le := lit_fst_card_le_two hK6 hK₂ hX6_fr hS hX6_nt (hCY.trans hY_sub) hClit
      -- Fast injectivity of `Prod.fst` on `Y \ {e0}` and `Y \ {e1}` via functional second coordinate
      have hfst_inj0 : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ e0 → y ≠ e0 → x.1 = y.1 → x = y := by
        let snd0 : Fin 6 → (Fin d₂ → ℝ) := ![P.b, P.a, P.c, P.c, P.d, P.c]
        have hrep : ∀ z ∈ Y, z ≠ e0 → ∃ i : Fin 6, z = (p i, snd0 i) := by
          intro z hz hz0
          simp only [Y, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact (hz0 rfl).elim
          · exact ⟨5, rfl⟩
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
          · exact ⟨3, rfl⟩
          · exact ⟨4, rfl⟩
        intro x hx y hy hx0 hy0 hxy
        obtain ⟨i, rfl⟩ := hrep x hx hx0
        obtain ⟨j, rfl⟩ := hrep y hy hy0
        have hij : i = j := hp_inj hxy
        rw [hij]
      have hfst_inj1 : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ e1 → y ≠ e1 → x.1 = y.1 → x = y := by
        let snd1 : Fin 6 → (Fin d₂ → ℝ) := ![P.b, P.a, P.c, P.c, P.d, P.a]
        have hrep : ∀ z ∈ Y, z ≠ e1 → ∃ i : Fin 6, z = (p i, snd1 i) := by
          intro z hz hz1
          simp only [Y, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨5, rfl⟩
          · exact (hz1 rfl).elim
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
          · exact ⟨3, rfl⟩
          · exact ⟨4, rfl⟩
        intro x hx y hy hx1 hy1 hxy
        obtain ⟨i, rfl⟩ := hrep x hx hx1
        obtain ⟨j, rfl⟩ := hrep y hy hy1
        have hij : i = j := hp_inj hxy
        rw [hij]
      have hC_le : C.card ≤ (C.image Prod.fst).card + 1 := by
        have hinj : Set.InjOn (Prod.fst : ((Fin 19 → ℝ) × (Fin d₂ → ℝ)) → _) ↑(C \ {e0}) := by
          intro x hx y hy hxy
          exact hfst_inj0 x (hCY (Finset.mem_sdiff.mp (Finset.mem_coe.mp hx)).1)
            y (hCY (Finset.mem_sdiff.mp (Finset.mem_coe.mp hy)).1)
            (by simpa using (Finset.mem_sdiff.mp (Finset.mem_coe.mp hx)).2)
            (by simpa using (Finset.mem_sdiff.mp (Finset.mem_coe.mp hy)).2) hxy
        have hc1 : (C \ {e0}).card ≤ (C.image Prod.fst).card := by
          rw [← Finset.card_image_of_injOn hinj]
          exact Finset.card_le_card (Finset.image_subset_image Finset.sdiff_subset)
        have hc2 : C.card ≤ (C \ {e0}).card + 1 := by
          have hsub_u : C ⊆ (C \ {e0}) ∪ {e0} := fun z hz => by
            by_cases h : z ∈ ({e0} : Finset _)
            · exact Finset.mem_union_right _ h
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hz, h⟩)
          have h1 := Finset.card_le_card hsub_u
          have h2 := Finset.card_union_le (C \ {e0}) {e0}
          simp only [Finset.card_singleton] at h2
          omega
        omega
      refine ⟨by omega, fun hC3 => ?_⟩
      have he0C : e0 ∈ C := by
        by_contra hnot
        have hinj : Set.InjOn (Prod.fst : ((Fin 19 → ℝ) × (Fin d₂ → ℝ)) → _) ↑C := fun x hx y hy hxy =>
          hfst_inj0 x (hCY (Finset.mem_coe.mp hx)) y (hCY (Finset.mem_coe.mp hy))
            (fun h => hnot (h ▸ Finset.mem_coe.mp hx)) (fun h => hnot (h ▸ Finset.mem_coe.mp hy)) hxy
        rw [← Finset.card_image_of_injOn hinj] at hC3; omega
      have he1C : e1 ∈ C := by
        by_contra hnot
        have hinj : Set.InjOn (Prod.fst : ((Fin 19 → ℝ) × (Fin d₂ → ℝ)) → _) ↑C := fun x hx y hy hxy =>
          hfst_inj1 x (hCY (Finset.mem_coe.mp hx)) y (hCY (Finset.mem_coe.mp hy))
            (fun h => hnot (h ▸ Finset.mem_coe.mp hx)) (fun h => hnot (h ▸ Finset.mem_coe.mp hy)) hxy
        rw [← Finset.card_image_of_injOn hinj] at hC3; omega
      obtain ⟨⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩⟩ := (isLitSet_prod_iff hK6 hK₂ hX6_fr hS (hCY.trans hY_sub)).mp hClit
      have hu1_5 : Illuminates exampleBody6 u₁ (p 5) := hu₁ _ (Finset.mem_image.mpr ⟨e0, he0C, rfl⟩)
      have hu2_a : Illuminates K₂ u₂ P.a := hu₂ _ (Finset.mem_image.mpr ⟨e0, he0C, rfl⟩)
      have hu2_c : Illuminates K₂ u₂ P.c := hu₂ _ (Finset.mem_image.mpr ⟨e1, he1C, rfl⟩)
      have hsub3 : C ⊆ {e0, e1, e3} := by
        intro z hz
        have hzY := hCY hz
        simp only [Y, Finset.mem_insert, Finset.mem_singleton] at hzY
        rcases hzY with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · simp
        · simp
        · exfalso; exact P.hbc_not ⟨P.hbc_ne, u₂, hu₂ _ (Finset.mem_image.mpr ⟨e2, hz, rfl⟩), hu2_c⟩
        · simp
        · exfalso; exact h52_n ⟨fun h => absurd (hp_inj h) (by decide), u₁, hu1_5,
            hu₁ _ (Finset.mem_image.mpr ⟨e4, hz, rfl⟩)⟩
        · exfalso; exact h53_n ⟨fun h => absurd (hp_inj h) (by decide), u₁, hu1_5,
            hu₁ _ (Finset.mem_image.mpr ⟨e5, hz, rfl⟩)⟩
        · exfalso; exact P.had_not ⟨P.had_ne, u₂, hu2_a, hu₂ _ (Finset.mem_image.mpr ⟨e6, hz, rfl⟩)⟩
      have hc3 : ({e0, e1, e3} : Finset _).card = 3 := by
        rw [Finset.card_insert_of_notMem (by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨fun h => P.hac_ne (congrArg Prod.snd h), hne 5 1 _ _ (by decide)⟩),
            Finset.card_pair (hne 5 1 _ _ (by decide))]
      exact Finset.eq_of_subset_of_card_le hsub3 (by omega)
    have hsum7 : ∑ C ∈ Part, C.card = 7 := by
      have h1 : (Part.biUnion id).card = ∑ C ∈ Part, C.card := Finset.card_biUnion hPdisj
      rw [hPunion, hY_card] at h1; exact h1.symm
    have hex3 : ∃ C₀ ∈ Part, C₀.card = 3 := by
      by_contra hno; push Not at hno
      have hle2 : ∑ C ∈ Part, C.card ≤ ∑ _C ∈ Part, 2 :=
        Finset.sum_le_sum fun C hC => by have := (hC_le3 C hC).1; have := hno C hC; omega
      rw [Finset.sum_const, smul_eq_mul] at hle2; omega
    obtain ⟨C₀, hC₀P, hC₀3⟩ := hex3
    have hC₀_eq : C₀ = {e0, e1, e3} := (hC_le3 C₀ hC₀P).2 hC₀3
    -- `e2, e4, e6 ∈ (Part.erase C₀).biUnion id`
    have hmem_rem : ∀ z ∈ ({e2, e4, e6} : Finset _), ∃ C ∈ Part.erase C₀, z ∈ C := by
      intro z hz
      have hzY : z ∈ Y := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> simp [Y]
      rw [← hPunion] at hzY
      obtain ⟨C, hCP, hzC⟩ := Finset.mem_biUnion.mp hzY
      refine ⟨C, Finset.mem_erase.mpr ⟨fun hCC0 => ?_, hCP⟩, hzC⟩
      rw [hCC0, hC₀_eq] at hzC
      simp only [id_eq, Finset.mem_insert, Finset.mem_singleton] at hz hzC
      rcases hz with rfl | rfl | rfl <;> rcases hzC with h | h | h
      · exact hne 0 5 _ _ (by decide) h
      · exact hne 0 5 _ _ (by decide) h
      · exact hne 0 1 _ _ (by decide) h
      · exact hne 2 5 _ _ (by decide) h
      · exact hne 2 5 _ _ (by decide) h
      · exact hne 2 1 _ _ (by decide) h
      · exact hne 4 5 _ _ (by decide) h
      · exact hne 4 5 _ _ (by decide) h
      · exact hne 4 1 _ _ (by decide) h
    obtain ⟨C₂, hC₂P', he2C₂⟩ := hmem_rem e2 (by simp)
    obtain ⟨C₄, hC₄P', he4C₄⟩ := hmem_rem e4 (by simp)
    obtain ⟨C₆, hC₆P', he6C₆⟩ := hmem_rem e6 (by simp)
    -- `C₂, C₄, C₆` are pairwise distinct (`e2 ≁ e4`, `e2 ≁ e6`, `e4 ≁ e6`)!
    have hC2_ne_C4 : C₂ ≠ C₄ := by
      rintro rfl
      obtain ⟨_, ⟨u₂, hu₂⟩⟩ := (isLitSet_prod_iff hK6 hK₂ hX6_fr hS
        ((hPprops C₂ (Finset.mem_of_mem_erase hC₂P')).2.1.trans hY_sub)).mp
        (hPprops C₂ (Finset.mem_of_mem_erase hC₂P')).2.2
      exact P.hbc_not ⟨P.hbc_ne, u₂, hu₂ _ (Finset.mem_image.mpr ⟨e2, he2C₂, rfl⟩),
        hu₂ _ (Finset.mem_image.mpr ⟨e4, he4C₄, rfl⟩)⟩
    have hC2_ne_C6 : C₂ ≠ C₆ := by
      rintro rfl
      obtain ⟨_, ⟨u₂, hu₂⟩⟩ := (isLitSet_prod_iff hK6 hK₂ hX6_fr hS
        ((hPprops C₂ (Finset.mem_of_mem_erase hC₂P')).2.1.trans hY_sub)).mp
        (hPprops C₂ (Finset.mem_of_mem_erase hC₂P')).2.2
      exact P.hbd_not ⟨P.hbd_ne, u₂, hu₂ _ (Finset.mem_image.mpr ⟨e2, he2C₂, rfl⟩),
        hu₂ _ (Finset.mem_image.mpr ⟨e6, he6C₆, rfl⟩)⟩
    have hC4_ne_C6 : C₄ ≠ C₆ := by
      rintro rfl
      obtain ⟨⟨u₁, hu₁⟩, _⟩ := (isLitSet_prod_iff hK6 hK₂ hX6_fr hS
        ((hPprops C₄ (Finset.mem_of_mem_erase hC₄P')).2.1.trans hY_sub)).mp
        (hPprops C₄ (Finset.mem_of_mem_erase hC₄P')).2.2
      exact h24_n ⟨fun h => absurd (hp_inj h) (by decide), u₁,
        hu₁ _ (Finset.mem_image.mpr ⟨e4, he4C₄, rfl⟩),
        hu₁ _ (Finset.mem_image.mpr ⟨e6, he6C₆, rfl⟩)⟩
    have h3le : 3 ≤ (Part.erase C₀).card := by
      have hsub : ({C₂, C₄, C₆} : Finset _) ⊆ Part.erase C₀ := by
        intro C hC; simp only [Finset.mem_insert, Finset.mem_singleton] at hC
        rcases hC with rfl | rfl | rfl <;> assumption
      have hc3 : ({C₂, C₄, C₆} : Finset _).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hC2_ne_C4, hC2_ne_C6]),
            Finset.card_pair hC4_ne_C6]
      exact hc3 ▸ Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hC₀P] at h3le
    omega
  refine ⟨exampleDim6, by decide, exampleBody6, hK6, exampleSet6, hX6_fr, hX6_nt, Y, hY_sub, hY_card, ?_⟩
  rintro ⟨R, hRY, hRm, hRnt⟩
  have htrip_lit : IsLitSet (exampleBody6 ×ˢ K₂) (({e0, e1, e3} : Finset _) : Set _) := by
    have hsub : ({e0, e1, e3} : Finset _) ⊆ exampleSet6 ×ˢ S := fun z hz => hY_sub (by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> simp [Y])
    rw [isLitSet_prod_iff hK6 hK₂ hX6_fr hS hsub]
    constructor
    · obtain ⟨_, u₁, h1, h2⟩ := h51
      exact ⟨u₁, fun r hr => by
        simp only [Finset.mem_coe, Finset.image_insert, Finset.image_singleton,
          Finset.mem_insert, Finset.mem_singleton, e0, e1, e3] at hr
        rcases hr with rfl | rfl | rfl <;> assumption⟩
    · obtain ⟨_, u₂, h1, h2⟩ := P.hac
      exact ⟨u₂, fun s hs => by
        simp only [Finset.mem_coe, Finset.image_insert, Finset.image_singleton,
          Finset.mem_insert, Finset.mem_singleton, e0, e1, e3] at hs
        rcases hs with rfl | rfl | rfl <;> assumption⟩
  have hmiss : e0 ∉ R ∨ e1 ∉ R ∨ e3 ∉ R := by
    by_contra hall; push Not at hall
    obtain ⟨u, hu⟩ := htrip_lit
    rcases hRnt u e0 hall.1 e1 hall.2.1 e3 hall.2.2
      (hu e0 (by simp)) (hu e1 (by simp)) (hu e3 (by simp)) with h | h | h
    · exact P.hac_ne (congrArg Prod.snd h)
    · exact hne 5 1 _ _ (by decide) h
    · exact hne 5 1 _ _ (by decide) h
  have hmR_le3 : minLights (exampleBody6 ×ˢ K₂) (R : Set _) ≤ 3 := by
    rcases hmiss with h0 | h1 | h3
    · refine minLights_le_of_list_lit_cover [{e1, e6}, {e2, e3}, {e4, e5}] ?_ ?_
      · intro C hC; simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
        rcases hC with rfl | rfl | rfl
        · exact isLitSet_pair_prod hK6 hK₂ (hp_fr 5) (hp_fr 4) (hS P.hc) (hS P.hd) (Or.inr h54) (Or.inr P.hcd)
        · exact isLitSet_pair_prod hK6 hK₂ (hp_fr 0) (hp_fr 1) (hS P.hb) (hS P.ha) (Or.inr h01) (Or.inr P.hba)
        · exact isLitSet_pair_prod hK6 hK₂ (hp_fr 2) (hp_fr 3) (hS P.hc) (hS P.hc) (Or.inr h23) (Or.inl rfl)
      · intro z hz; have hzY := hRY hz
        simp only [Y, Finset.mem_insert, Finset.mem_singleton] at hzY
        rcases hzY with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact (h0 hz).elim
        · exact ⟨{e1, e6}, by simp, by simp⟩
        · exact ⟨{e2, e3}, by simp, by simp⟩
        · exact ⟨{e2, e3}, by simp, by simp⟩
        · exact ⟨{e4, e5}, by simp, by simp⟩
        · exact ⟨{e4, e5}, by simp, by simp⟩
        · exact ⟨{e1, e6}, by simp, by simp⟩
    · refine minLights_le_of_list_lit_cover [{e0, e2}, {e3, e4}, {e5, e6}] ?_ ?_
      · intro C hC; simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
        rcases hC with rfl | rfl | rfl
        · exact isLitSet_pair_prod hK6 hK₂ (hp_fr 5) (hp_fr 0) (hS P.ha) (hS P.hb) (Or.inr h50) (Or.inr (areCompatible_symm P.hba))
        · exact isLitSet_pair_prod hK6 hK₂ (hp_fr 1) (hp_fr 2) (hS P.ha) (hS P.hc) (Or.inr h12) (Or.inr P.hac)
        · exact isLitSet_pair_prod hK6 hK₂ (hp_fr 3) (hp_fr 4) (hS P.hc) (hS P.hd) (Or.inr h34) (Or.inr P.hcd)
      · intro z hz; have hzY := hRY hz
        simp only [Y, Finset.mem_insert, Finset.mem_singleton] at hzY
        rcases hzY with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨{e0, e2}, by simp, by simp⟩
        · exact (h1 hz).elim
        · exact ⟨{e0, e2}, by simp, by simp⟩
        · exact ⟨{e3, e4}, by simp, by simp⟩
        · exact ⟨{e3, e4}, by simp, by simp⟩
        · exact ⟨{e5, e6}, by simp, by simp⟩
        · exact ⟨{e5, e6}, by simp, by simp⟩
    · refine minLights_le_of_list_lit_cover [{e0, e2}, {e1, e6}, {e4, e5}] ?_ ?_
      · intro C hC; simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
        rcases hC with rfl | rfl | rfl
        · exact isLitSet_pair_prod hK6 hK₂ (hp_fr 5) (hp_fr 0) (hS P.ha) (hS P.hb) (Or.inr h50) (Or.inr (areCompatible_symm P.hba))
        · exact isLitSet_pair_prod hK6 hK₂ (hp_fr 5) (hp_fr 4) (hS P.hc) (hS P.hd) (Or.inr h54) (Or.inr P.hcd)
        · exact isLitSet_pair_prod hK6 hK₂ (hp_fr 2) (hp_fr 3) (hS P.hc) (hS P.hc) (Or.inr h23) (Or.inl rfl)
      · intro z hz; have hzY := hRY hz
        simp only [Y, Finset.mem_insert, Finset.mem_singleton] at hzY
        rcases hzY with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨{e0, e2}, by simp, by simp⟩
        · exact ⟨{e1, e6}, by simp, by simp⟩
        · exact ⟨{e0, e2}, by simp, by simp⟩
        · exact (h3 hz).elim
        · exact ⟨{e4, e5}, by simp, by simp⟩
        · exact ⟨{e4, e5}, by simp, by simp⟩
        · exact ⟨{e1, e6}, by simp, by simp⟩
  omega

/-- Explicit 9-point obstruction on `exampleBody8 ×ˢ K₂` with triangle-free `X`. -/
private theorem exists_obstruction_9 {d₂ : ℕ} (hd₂ : 1 ≤ d₂) {K₂ : Set (Fin d₂ → ℝ)}
    (hK₂ : IsConvexBody K₂) {S : Finset (Fin d₂ → ℝ)}
    (hS : (S : Set (Fin d₂ → ℝ)) ⊆ frontier K₂) (P : P4Data K₂ S) :
    ∃ (d₁ : ℕ) (_ : 1 ≤ d₁) (K₁ : Set (Fin d₁ → ℝ)) (_ : IsConvexBody K₁)
      (X : Finset (Fin d₁ → ℝ)) (_ : (X : Set (Fin d₁ → ℝ)) ⊆ frontier K₁)
      (_ : IsTriangleFree (compatGraph K₁ X))
      (Y : Finset ((Fin d₁ → ℝ) × (Fin d₂ → ℝ))),
      Y ⊆ X ×ˢ S ∧ Y.card = 9 ∧ ¬ HasReduction (K₁ ×ˢ K₂) Y := by
  obtain ⟨hK8, hX8_fr, _, _, hX8_tf⟩ := DeletionClass.example8_valid
  have hX8_nt : NoLitTriple exampleBody8 (exampleSet8 : Set _) :=
    noLitTriple_of_isTriangleFree hX8_tf
  let q := examplePoint8
  have hq_inj := examplePoint8_injective
  have hq_mem : ∀ i : Fin 8, q i ∈ exampleSet8 := fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hq_fr : ∀ i : Fin 8, q i ∈ frontier exampleBody8 := fun i => hX8_fr (hq_mem i)
  have hcomp : ∀ i j : Fin 8, i ≠ j →
      (AreCompatible exampleBody8 (q i) (q j) ↔
        ∀ k : Fin 19, ¬ ((i = (nonedges8 k).1 ∧ j = (nonedges8 k).2) ∨
                         (j = (nonedges8 k).1 ∧ i = (nonedges8 k).2))) :=
    DeletionClass.example8_compat_iff
  let e0 : (Fin 38 → ℝ) × (Fin d₂ → ℝ) := (q 7, P.a)
  let e1 : (Fin 38 → ℝ) × (Fin d₂ → ℝ) := (q 7, P.c)
  let e2 : (Fin 38 → ℝ) × (Fin d₂ → ℝ) := (q 0, P.b)
  let e3 : (Fin 38 → ℝ) × (Fin d₂ → ℝ) := (q 1, P.a)
  let e4 : (Fin 38 → ℝ) × (Fin d₂ → ℝ) := (q 2, P.a)
  let e5 : (Fin 38 → ℝ) × (Fin d₂ → ℝ) := (q 3, P.a)
  let e6 : (Fin 38 → ℝ) × (Fin d₂ → ℝ) := (q 4, P.c)
  let e7 : (Fin 38 → ℝ) × (Fin d₂ → ℝ) := (q 5, P.c)
  let e8 : (Fin 38 → ℝ) × (Fin d₂ → ℝ) := (q 6, P.d)
  let Y : Finset ((Fin 38 → ℝ) × (Fin d₂ → ℝ)) := {e0, e1, e2, e3, e4, e5, e6, e7, e8}
  have hY_sub : Y ⊆ exampleSet8 ×ˢ S := by
    intro z hz; simp only [Y, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact Finset.mem_product.mpr ⟨hq_mem _, by first | exact P.ha | exact P.hb | exact P.hc | exact P.hd⟩
  have hne : ∀ (i j : Fin 8) (s₁ s₂ : Fin d₂ → ℝ), i ≠ j → (q i, s₁) ≠ (q j, s₂) :=
    fun _ _ _ _ hij h => hij (hq_inj (congrArg Prod.fst h))
  have hY_card : Y.card = 9 := by
    dsimp [Y, e0, e1, e2, e3, e4, e5, e6, e7, e8]
    rw [Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h => P.hac_ne (congrArg Prod.snd h), hne 7 0 _ _ (by decide),
            hne 7 1 _ _ (by decide), hne 7 2 _ _ (by decide), hne 7 3 _ _ (by decide),
            hne 7 4 _ _ (by decide), hne 7 5 _ _ (by decide), hne 7 6 _ _ (by decide)⟩),
        Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hne 7 0 _ _ (by decide), hne 7 1 _ _ (by decide), hne 7 2 _ _ (by decide),
            hne 7 3 _ _ (by decide), hne 7 4 _ _ (by decide), hne 7 5 _ _ (by decide),
            hne 7 6 _ _ (by decide)⟩),
        Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hne 0 1 _ _ (by decide), hne 0 2 _ _ (by decide), hne 0 3 _ _ (by decide),
            hne 0 4 _ _ (by decide), hne 0 5 _ _ (by decide), hne 0 6 _ _ (by decide)⟩),
        Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hne 1 2 _ _ (by decide), hne 1 3 _ _ (by decide), hne 1 4 _ _ (by decide),
            hne 1 5 _ _ (by decide), hne 1 6 _ _ (by decide)⟩),
        Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hne 2 3 _ _ (by decide), hne 2 4 _ _ (by decide), hne 2 5 _ _ (by decide),
            hne 2 6 _ _ (by decide)⟩),
        Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hne 3 4 _ _ (by decide), hne 3 5 _ _ (by decide), hne 3 6 _ _ (by decide)⟩),
        Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hne 4 5 _ _ (by decide), hne 4 6 _ _ (by decide)⟩),
        Finset.card_pair (hne 5 6 _ _ (by decide))]
  have hdim : 1 ≤ Module.finrank ℝ ((Fin 38 → ℝ) × (Fin d₂ → ℝ)) := by
    simp [Module.finrank_prod]; omega
  have h01 : AreCompatible exampleBody8 (q 0) (q 1) := (hcomp 0 1 (by decide)).mpr (by decide)
  have h12 : AreCompatible exampleBody8 (q 1) (q 2) := (hcomp 1 2 (by decide)).mpr (by decide)
  have h23 : AreCompatible exampleBody8 (q 2) (q 3) := (hcomp 2 3 (by decide)).mpr (by decide)
  have h34 : AreCompatible exampleBody8 (q 3) (q 4) := (hcomp 3 4 (by decide)).mpr (by decide)
  have h45 : AreCompatible exampleBody8 (q 4) (q 5) := (hcomp 4 5 (by decide)).mpr (by decide)
  have h56 : AreCompatible exampleBody8 (q 5) (q 6) := (hcomp 5 6 (by decide)).mpr (by decide)
  have h70 : AreCompatible exampleBody8 (q 7) (q 0) := (hcomp 7 0 (by decide)).mpr (by decide)
  have h73 : AreCompatible exampleBody8 (q 7) (q 3) := (hcomp 7 3 (by decide)).mpr (by decide)
  have h76 : AreCompatible exampleBody8 (q 7) (q 6) := (hcomp 7 6 (by decide)).mpr (by decide)
  have h71_n : ¬ AreCompatible exampleBody8 (q 7) (q 1) := fun h => absurd ((hcomp 7 1 (by decide)).mp h) (by decide)
  have h72_n : ¬ AreCompatible exampleBody8 (q 7) (q 2) := fun h => absurd ((hcomp 7 2 (by decide)).mp h) (by decide)
  have h74_n : ¬ AreCompatible exampleBody8 (q 7) (q 4) := fun h => absurd ((hcomp 7 4 (by decide)).mp h) (by decide)
  have h75_n : ¬ AreCompatible exampleBody8 (q 7) (q 5) := fun h => absurd ((hcomp 7 5 (by decide)).mp h) (by decide)
  have h02_n : ¬ AreCompatible exampleBody8 (q 0) (q 2) := fun h => absurd ((hcomp 0 2 (by decide)).mp h) (by decide)
  have h04_n : ¬ AreCompatible exampleBody8 (q 0) (q 4) := fun h => absurd ((hcomp 0 4 (by decide)).mp h) (by decide)
  have h06_n : ¬ AreCompatible exampleBody8 (q 0) (q 6) := fun h => absurd ((hcomp 0 6 (by decide)).mp h) (by decide)
  have h24_n : ¬ AreCompatible exampleBody8 (q 2) (q 4) := fun h => absurd ((hcomp 2 4 (by decide)).mp h) (by decide)
  have h26_n : ¬ AreCompatible exampleBody8 (q 2) (q 6) := fun h => absurd ((hcomp 2 6 (by decide)).mp h) (by decide)
  have h46_n : ¬ AreCompatible exampleBody8 (q 4) (q 6) := fun h => absurd ((hcomp 4 6 (by decide)).mp h) (by decide)
  -- Show `5 ≤ minLights (exampleBody8 ×ˢ K₂) Y`
  have hmY_ge5 : 5 ≤ minLights (exampleBody8 ×ˢ K₂) (Y : Set _) := by
    by_contra hlt5
    have hm_le4 : minLights (exampleBody8 ×ˢ K₂) (Y : Set _) ≤ 4 := by omega
    obtain ⟨Part, hPcard, hPprops, hPdisj, hPunion⟩ :=
      exists_lit_partition_of_minLights hdim (hK8.prod hK₂)
        (subset_frontier_prod hK8 hK₂ hX8_fr hS hY_sub)
    have hC_le3 : ∀ C ∈ Part, C.card ≤ 3 ∧ (C.card = 3 → C = {e0, e1, e5}) := by
      intro C hCP
      have hCY := (hPprops C hCP).2.1
      have hClit := (hPprops C hCP).2.2
      have hfst_le := lit_fst_card_le_two hK8 hK₂ hX8_fr hS hX8_nt (hCY.trans hY_sub) hClit
      have hfst_inj0 : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ e0 → y ≠ e0 → x.1 = y.1 → x = y := by
        let snd0 : Fin 8 → (Fin d₂ → ℝ) := ![P.b, P.a, P.a, P.a, P.c, P.c, P.d, P.c]
        have hrep : ∀ z ∈ Y, z ≠ e0 → ∃ i : Fin 8, z = (q i, snd0 i) := by
          intro z hz hz0
          simp only [Y, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact (hz0 rfl).elim
          · exact ⟨7, rfl⟩
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
          · exact ⟨3, rfl⟩
          · exact ⟨4, rfl⟩
          · exact ⟨5, rfl⟩
          · exact ⟨6, rfl⟩
        intro x hx y hy hx0 hy0 hxy
        obtain ⟨i, rfl⟩ := hrep x hx hx0
        obtain ⟨j, rfl⟩ := hrep y hy hy0
        have hij : i = j := hq_inj hxy
        rw [hij]
      have hfst_inj1 : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ e1 → y ≠ e1 → x.1 = y.1 → x = y := by
        let snd1 : Fin 8 → (Fin d₂ → ℝ) := ![P.b, P.a, P.a, P.a, P.c, P.c, P.d, P.a]
        have hrep : ∀ z ∈ Y, z ≠ e1 → ∃ i : Fin 8, z = (q i, snd1 i) := by
          intro z hz hz1
          simp only [Y, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨7, rfl⟩
          · exact (hz1 rfl).elim
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
          · exact ⟨3, rfl⟩
          · exact ⟨4, rfl⟩
          · exact ⟨5, rfl⟩
          · exact ⟨6, rfl⟩
        intro x hx y hy hx1 hy1 hxy
        obtain ⟨i, rfl⟩ := hrep x hx hx1
        obtain ⟨j, rfl⟩ := hrep y hy hy1
        have hij : i = j := hq_inj hxy
        rw [hij]
      have hC_le : C.card ≤ (C.image Prod.fst).card + 1 := by
        have hinj : Set.InjOn (Prod.fst : ((Fin 38 → ℝ) × (Fin d₂ → ℝ)) → _) ↑(C \ {e0}) := by
          intro x hx y hy hxy
          exact hfst_inj0 x (hCY (Finset.mem_sdiff.mp (Finset.mem_coe.mp hx)).1)
            y (hCY (Finset.mem_sdiff.mp (Finset.mem_coe.mp hy)).1)
            (by simpa using (Finset.mem_sdiff.mp (Finset.mem_coe.mp hx)).2)
            (by simpa using (Finset.mem_sdiff.mp (Finset.mem_coe.mp hy)).2) hxy
        have hc1 : (C \ {e0}).card ≤ (C.image Prod.fst).card := by
          rw [← Finset.card_image_of_injOn hinj]
          exact Finset.card_le_card (Finset.image_subset_image Finset.sdiff_subset)
        have hc2 : C.card ≤ (C \ {e0}).card + 1 := by
          have hsub_u : C ⊆ (C \ {e0}) ∪ {e0} := fun z hz => by
            by_cases h : z ∈ ({e0} : Finset _)
            · exact Finset.mem_union_right _ h
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hz, h⟩)
          have h1 := Finset.card_le_card hsub_u
          have h2 := Finset.card_union_le (C \ {e0}) {e0}
          simp only [Finset.card_singleton] at h2
          omega
        omega
      refine ⟨by omega, fun hC3 => ?_⟩
      have he0C : e0 ∈ C := by
        by_contra hnot
        have hinj : Set.InjOn (Prod.fst : ((Fin 38 → ℝ) × (Fin d₂ → ℝ)) → _) ↑C := fun x hx y hy hxy =>
          hfst_inj0 x (hCY (Finset.mem_coe.mp hx)) y (hCY (Finset.mem_coe.mp hy))
            (fun h => hnot (h ▸ Finset.mem_coe.mp hx)) (fun h => hnot (h ▸ Finset.mem_coe.mp hy)) hxy
        rw [← Finset.card_image_of_injOn hinj] at hC3; omega
      have he1C : e1 ∈ C := by
        by_contra hnot
        have hinj : Set.InjOn (Prod.fst : ((Fin 38 → ℝ) × (Fin d₂ → ℝ)) → _) ↑C := fun x hx y hy hxy =>
          hfst_inj1 x (hCY (Finset.mem_coe.mp hx)) y (hCY (Finset.mem_coe.mp hy))
            (fun h => hnot (h ▸ Finset.mem_coe.mp hx)) (fun h => hnot (h ▸ Finset.mem_coe.mp hy)) hxy
        rw [← Finset.card_image_of_injOn hinj] at hC3; omega
      obtain ⟨⟨u₁, hu₁⟩, ⟨u₂, hu₂⟩⟩ := (isLitSet_prod_iff hK8 hK₂ hX8_fr hS (hCY.trans hY_sub)).mp hClit
      have hu1_7 : Illuminates exampleBody8 u₁ (q 7) := hu₁ _ (Finset.mem_image.mpr ⟨e0, he0C, rfl⟩)
      have hu2_a : Illuminates K₂ u₂ P.a := hu₂ _ (Finset.mem_image.mpr ⟨e0, he0C, rfl⟩)
      have hu2_c : Illuminates K₂ u₂ P.c := hu₂ _ (Finset.mem_image.mpr ⟨e1, he1C, rfl⟩)
      have hsub3 : C ⊆ {e0, e1, e5} := by
        intro z hz
        have hzY := hCY hz
        simp only [Y, Finset.mem_insert, Finset.mem_singleton] at hzY
        rcases hzY with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · simp
        · simp
        · exfalso; exact P.hbc_not ⟨P.hbc_ne, u₂, hu₂ _ (Finset.mem_image.mpr ⟨e2, hz, rfl⟩), hu2_c⟩
        · exfalso; exact h71_n ⟨fun h => absurd (hq_inj h) (by decide), u₁, hu1_7,
            hu₁ _ (Finset.mem_image.mpr ⟨e3, hz, rfl⟩)⟩
        · exfalso; exact h72_n ⟨fun h => absurd (hq_inj h) (by decide), u₁, hu1_7,
            hu₁ _ (Finset.mem_image.mpr ⟨e4, hz, rfl⟩)⟩
        · simp
        · exfalso; exact h74_n ⟨fun h => absurd (hq_inj h) (by decide), u₁, hu1_7,
            hu₁ _ (Finset.mem_image.mpr ⟨e6, hz, rfl⟩)⟩
        · exfalso; exact h75_n ⟨fun h => absurd (hq_inj h) (by decide), u₁, hu1_7,
            hu₁ _ (Finset.mem_image.mpr ⟨e7, hz, rfl⟩)⟩
        · exfalso; exact P.had_not ⟨P.had_ne, u₂, hu2_a, hu₂ _ (Finset.mem_image.mpr ⟨e8, hz, rfl⟩)⟩
      have hc3 : ({e0, e1, e5} : Finset _).card = 3 := by
        rw [Finset.card_insert_of_notMem (by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨fun h => P.hac_ne (congrArg Prod.snd h), hne 7 3 _ _ (by decide)⟩),
            Finset.card_pair (hne 7 3 _ _ (by decide))]
      exact Finset.eq_of_subset_of_card_le hsub3 (by omega)
    have hsum9 : ∑ C ∈ Part, C.card = 9 := by
      have h1 : (Part.biUnion id).card = ∑ C ∈ Part, C.card := Finset.card_biUnion hPdisj
      rw [hPunion, hY_card] at h1; exact h1.symm
    have hex3 : ∃ C₀ ∈ Part, C₀.card = 3 := by
      by_contra hno; push Not at hno
      have hle2 : ∑ C ∈ Part, C.card ≤ ∑ _C ∈ Part, 2 :=
        Finset.sum_le_sum fun C hC => by have := (hC_le3 C hC).1; have := hno C hC; omega
      rw [Finset.sum_const, smul_eq_mul] at hle2; omega
    obtain ⟨C₀, hC₀P, hC₀3⟩ := hex3
    have hC₀_eq : C₀ = {e0, e1, e5} := (hC_le3 C₀ hC₀P).2 hC₀3
    -- Look at the 4 pairwise incompatible elements `e2 (0,b)`, `e4 (2,a)`, `e6 (4,c)`, `e8 (6,d)` in `Y \ C₀`!
    have hmem_rem : ∀ z ∈ ({e2, e4, e6, e8} : Finset _), ∃ C ∈ Part.erase C₀, z ∈ C := by
      intro z hz
      have hzY : z ∈ Y := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl <;> simp [Y]
      rw [← hPunion] at hzY
      obtain ⟨C, hCP, hzC⟩ := Finset.mem_biUnion.mp hzY
      refine ⟨C, Finset.mem_erase.mpr ⟨fun hCC0 => ?_, hCP⟩, hzC⟩
      rw [hCC0, hC₀_eq] at hzC
      simp only [id_eq, Finset.mem_insert, Finset.mem_singleton] at hz hzC
      rcases hz with rfl | rfl | rfl | rfl <;> rcases hzC with h | h | h
      · exact hne 0 7 _ _ (by decide) h
      · exact hne 0 7 _ _ (by decide) h
      · exact hne 0 3 _ _ (by decide) h
      · exact hne 2 7 _ _ (by decide) h
      · exact hne 2 7 _ _ (by decide) h
      · exact hne 2 3 _ _ (by decide) h
      · exact hne 4 7 _ _ (by decide) h
      · exact hne 4 7 _ _ (by decide) h
      · exact hne 4 3 _ _ (by decide) h
      · exact hne 6 7 _ _ (by decide) h
      · exact hne 6 7 _ _ (by decide) h
      · exact hne 6 3 _ _ (by decide) h
    obtain ⟨C₂, hC₂P', he2C₂⟩ := hmem_rem e2 (by simp)
    obtain ⟨C₄, hC₄P', he4C₄⟩ := hmem_rem e4 (by simp)
    obtain ⟨C₆, hC₆P', he6C₆⟩ := hmem_rem e6 (by simp)
    obtain ⟨C₈, hC₈P', he8C₈⟩ := hmem_rem e8 (by simp)
    have hdiff_cls : ∀ {C : Finset _} (hCP' : C ∈ Part.erase C₀) {i j : Fin 8} {s₁ s₂ : Fin d₂ → ℝ},
        i ≠ j → ¬ AreCompatible exampleBody8 (q i) (q j) → (q i, s₁) ∈ C → (q j, s₂) ∈ C → False := by
      intro C hCP' i j s₁ s₂ hij hnot h1 h2
      obtain ⟨⟨u₁, hu₁⟩, _⟩ := (isLitSet_prod_iff hK8 hK₂ hX8_fr hS
        ((hPprops C (Finset.mem_of_mem_erase hCP')).2.1.trans hY_sub)).mp
        (hPprops C (Finset.mem_of_mem_erase hCP')).2.2
      exact hnot ⟨fun h => hij (hq_inj h), u₁,
        hu₁ _ (Finset.mem_image.mpr ⟨(q i, s₁), h1, rfl⟩),
        hu₁ _ (Finset.mem_image.mpr ⟨(q j, s₂), h2, rfl⟩)⟩
    have h24 : C₂ ≠ C₄ := fun h => hdiff_cls hC₂P' (by decide) h02_n he2C₂ (h ▸ he4C₄)
    have h26 : C₂ ≠ C₆ := fun h => hdiff_cls hC₂P' (by decide) h04_n he2C₂ (h ▸ he6C₆)
    have h28 : C₂ ≠ C₈ := fun h => hdiff_cls hC₂P' (by decide) h06_n he2C₂ (h ▸ he8C₈)
    have h46 : C₄ ≠ C₆ := fun h => hdiff_cls hC₄P' (by decide) h24_n he4C₄ (h ▸ he6C₆)
    have h48 : C₄ ≠ C₈ := fun h => hdiff_cls hC₄P' (by decide) h26_n he4C₄ (h ▸ he8C₈)
    have h68 : C₆ ≠ C₈ := fun h => hdiff_cls hC₆P' (by decide) h46_n he6C₆ (h ▸ he8C₈)
    have h4le : 4 ≤ (Part.erase C₀).card := by
      have hsub : ({C₂, C₄, C₆, C₈} : Finset _) ⊆ Part.erase C₀ := by
        intro C hC; simp only [Finset.mem_insert, Finset.mem_singleton] at hC
        rcases hC with rfl | rfl | rfl | rfl <;> assumption
      have hc4 : ({C₂, C₄, C₆, C₈} : Finset _).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [h24, h26, h28]),
            Finset.card_insert_of_notMem (by simp [h46, h48]),
            Finset.card_pair h68]
      exact hc4 ▸ Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hC₀P] at h4le
    omega
  refine ⟨exampleDim8, by decide, exampleBody8, hK8, exampleSet8, hX8_fr, hX8_tf, Y, hY_sub, hY_card, ?_⟩
  rintro ⟨R, hRY, hRm, hRnt⟩
  have htrip_lit : IsLitSet (exampleBody8 ×ˢ K₂) (({e0, e1, e5} : Finset _) : Set _) := by
    have hsub : ({e0, e1, e5} : Finset _) ⊆ exampleSet8 ×ˢ S := fun z hz => hY_sub (by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> simp [Y])
    rw [isLitSet_prod_iff hK8 hK₂ hX8_fr hS hsub]
    constructor
    · obtain ⟨_, u₁, h1, h2⟩ := h73
      exact ⟨u₁, fun r hr => by
        simp only [Finset.mem_coe, Finset.image_insert, Finset.image_singleton,
          Finset.mem_insert, Finset.mem_singleton, e0, e1, e5] at hr
        rcases hr with rfl | rfl | rfl <;> assumption⟩
    · obtain ⟨_, u₂, h1, h2⟩ := P.hac
      exact ⟨u₂, fun s hs => by
        simp only [Finset.mem_coe, Finset.image_insert, Finset.image_singleton,
          Finset.mem_insert, Finset.mem_singleton, e0, e1, e5] at hs
        rcases hs with rfl | rfl | rfl <;> assumption⟩
  have hmiss : e0 ∉ R ∨ e1 ∉ R ∨ e5 ∉ R := by
    by_contra hall; push Not at hall
    obtain ⟨u, hu⟩ := htrip_lit
    rcases hRnt u e0 hall.1 e1 hall.2.1 e5 hall.2.2
      (hu e0 (by simp)) (hu e1 (by simp)) (hu e5 (by simp)) with h | h | h
    · exact P.hac_ne (congrArg Prod.snd h)
    · exact hne 7 3 _ _ (by decide) h
    · exact hne 7 3 _ _ (by decide) h
  have hmR_le4 : minLights (exampleBody8 ×ˢ K₂) (R : Set _) ≤ 4 := by
    rcases hmiss with h0 | h1 | h5
    · refine minLights_le_of_list_lit_cover [{e2, e3}, {e4, e5}, {e6, e7}, {e1, e8}] ?_ ?_
      · intro C hC; simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
        rcases hC with rfl | rfl | rfl | rfl
        · exact isLitSet_pair_prod hK8 hK₂ (hq_fr 0) (hq_fr 1) (hS P.hb) (hS P.ha) (Or.inr h01) (Or.inr P.hba)
        · exact isLitSet_pair_prod hK8 hK₂ (hq_fr 2) (hq_fr 3) (hS P.ha) (hS P.ha) (Or.inr h23) (Or.inl rfl)
        · exact isLitSet_pair_prod hK8 hK₂ (hq_fr 4) (hq_fr 5) (hS P.hc) (hS P.hc) (Or.inr h45) (Or.inl rfl)
        · exact isLitSet_pair_prod hK8 hK₂ (hq_fr 7) (hq_fr 6) (hS P.hc) (hS P.hd) (Or.inr h76) (Or.inr P.hcd)
      · intro z hz; have hzY := hRY hz
        simp only [Y, Finset.mem_insert, Finset.mem_singleton] at hzY
        rcases hzY with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact (h0 hz).elim
        · exact ⟨{e1, e8}, by simp, by simp⟩
        · exact ⟨{e2, e3}, by simp, by simp⟩
        · exact ⟨{e2, e3}, by simp, by simp⟩
        · exact ⟨{e4, e5}, by simp, by simp⟩
        · exact ⟨{e4, e5}, by simp, by simp⟩
        · exact ⟨{e6, e7}, by simp, by simp⟩
        · exact ⟨{e6, e7}, by simp, by simp⟩
        · exact ⟨{e1, e8}, by simp, by simp⟩
    · refine minLights_le_of_list_lit_cover [{e0, e2}, {e3, e4}, {e5, e6}, {e7, e8}] ?_ ?_
      · intro C hC; simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
        rcases hC with rfl | rfl | rfl | rfl
        · exact isLitSet_pair_prod hK8 hK₂ (hq_fr 7) (hq_fr 0) (hS P.ha) (hS P.hb) (Or.inr h70) (Or.inr (areCompatible_symm P.hba))
        · exact isLitSet_pair_prod hK8 hK₂ (hq_fr 1) (hq_fr 2) (hS P.ha) (hS P.ha) (Or.inr h12) (Or.inl rfl)
        · exact isLitSet_pair_prod hK8 hK₂ (hq_fr 3) (hq_fr 4) (hS P.ha) (hS P.hc) (Or.inr h34) (Or.inr P.hac)
        · exact isLitSet_pair_prod hK8 hK₂ (hq_fr 5) (hq_fr 6) (hS P.hc) (hS P.hd) (Or.inr h56) (Or.inr P.hcd)
      · intro z hz; have hzY := hRY hz
        simp only [Y, Finset.mem_insert, Finset.mem_singleton] at hzY
        rcases hzY with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨{e0, e2}, by simp, by simp⟩
        · exact (h1 hz).elim
        · exact ⟨{e0, e2}, by simp, by simp⟩
        · exact ⟨{e3, e4}, by simp, by simp⟩
        · exact ⟨{e3, e4}, by simp, by simp⟩
        · exact ⟨{e5, e6}, by simp, by simp⟩
        · exact ⟨{e5, e6}, by simp, by simp⟩
        · exact ⟨{e7, e8}, by simp, by simp⟩
        · exact ⟨{e7, e8}, by simp, by simp⟩
    · refine minLights_le_of_list_lit_cover [{e0, e2}, {e3, e4}, {e6, e7}, {e1, e8}] ?_ ?_
      · intro C hC; simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
        rcases hC with rfl | rfl | rfl | rfl
        · exact isLitSet_pair_prod hK8 hK₂ (hq_fr 7) (hq_fr 0) (hS P.ha) (hS P.hb) (Or.inr h70) (Or.inr (areCompatible_symm P.hba))
        · exact isLitSet_pair_prod hK8 hK₂ (hq_fr 1) (hq_fr 2) (hS P.ha) (hS P.ha) (Or.inr h12) (Or.inl rfl)
        · exact isLitSet_pair_prod hK8 hK₂ (hq_fr 4) (hq_fr 5) (hS P.hc) (hS P.hc) (Or.inr h45) (Or.inl rfl)
        · exact isLitSet_pair_prod hK8 hK₂ (hq_fr 7) (hq_fr 6) (hS P.hc) (hS P.hd) (Or.inr h76) (Or.inr P.hcd)
      · intro z hz; have hzY := hRY hz
        simp only [Y, Finset.mem_insert, Finset.mem_singleton] at hzY
        rcases hzY with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨{e0, e2}, by simp, by simp⟩
        · exact ⟨{e1, e8}, by simp, by simp⟩
        · exact ⟨{e0, e2}, by simp, by simp⟩
        · exact ⟨{e3, e4}, by simp, by simp⟩
        · exact ⟨{e3, e4}, by simp, by simp⟩
        · exact (h5 hz).elim
        · exact ⟨{e6, e7}, by simp, by simp⟩
        · exact ⟨{e6, e7}, by simp, by simp⟩
        · exact ⟨{e1, e8}, by simp, by simp⟩
  omega

end SharpObstructions

/-- **Theorem 17.1 (`\label{N-sharp}`):** Sharp obstruction sizes `7` and `9` on `P_4`. -/
theorem theorem_16_1_proof {d₂ : ℕ} (hd₂ : 1 ≤ d₂) {K₂ : Set (Fin d₂ → ℝ)}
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
        Y ⊆ X ×ˢ S ∧ Y.card = 9 ∧ ¬ HasReduction (K₁ ×ˢ K₂) Y)) := by
  let P := P4Data.of_isFourVertexPath hP4
  refine ⟨⟨?_, exists_obstruction_7 hd₂ hK₂ hS P⟩, ⟨?_, exists_obstruction_9 hd₂ hK₂ hS P⟩⟩
  · intro d₁ hd₁ K₁ hK₁ X hX hNoT Y hY hcard
    have hdim : 1 ≤ Module.finrank ℝ ((Fin d₁ → ℝ) × (Fin d₂ → ℝ)) := by
      simp [Module.finrank_prod]; omega
    obtain ⟨Y', hY'Y, hY'm, hY'crit⟩ := exists_critical_subset hdim (hK₁.prod hK₂)
      (subset_frontier_prod hK₁ hK₂ hX hS hY)
    by_cases hnt : NoLitTriple (K₁ ×ˢ K₂) (Y' : Set _)
    · exact ⟨Y', hY'Y, hY'm, hnt⟩
    · exfalso
      have h7 := card_ge_seven_of_critical_not_noLitTriple hdim hK₁ hK₂ hX hS hNoT P
        (hY'Y.trans hY) hY'crit hnt
      have hle := Finset.card_le_card hY'Y
      omega
  · intro d₁ hd₁ K₁ hK₁ X hX hTF Y hY hcard
    have hdim : 1 ≤ Module.finrank ℝ ((Fin d₁ → ℝ) × (Fin d₂ → ℝ)) := by
      simp [Module.finrank_prod]; omega
    obtain ⟨Y', hY'Y, hY'm, hY'crit⟩ := exists_critical_subset hdim (hK₁.prod hK₂)
      (subset_frontier_prod hK₁ hK₂ hX hS hY)
    by_cases hnt : NoLitTriple (K₁ ×ˢ K₂) (Y' : Set _)
    · exact ⟨Y', hY'Y, hY'm, hnt⟩
    · exfalso
      have h9 := card_ge_nine_of_critical_triangleFree_not_noLitTriple hdim hK₁ hK₂ hX hS hTF P
        (hY'Y.trans hY) hY'crit hnt
      have hle := Finset.card_le_card hY'Y
      omega

/-! ### Section 5: Component gap for `P_4` and Theorem 1.8 (`theorem_1_8_proof`) -/

section ComponentGapAndTheorem18

/-- Helper: a lit pair `{p, q}` is compatible when `p ≠ q`, and conversely. -/
private theorem isLitSet_pair_of_compat {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [DecidableEq E] {B : Set E} {p q : E} (h : AreCompatible B p q) :
    IsLitSet B (({p, q} : Finset E) : Set E) := by
  obtain ⟨_, u, hp, hq⟩ := h
  refine ⟨u, fun z hz => ?_⟩
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl
  · exact hp
  · exact hq

/-- Core `P_4` component lemma: for critical `Z ⊆ X ×ˢ S` with no isolated vertex, a lit triple,
and `m(Z) ≤ 4 ∨ #Z ≤ 8`, we have `m(Z) = 4` AND there exists a 3-element pairwise incompatible
subset `Q ⊆ Z` avoiding a column `s ∈ S` that contains at least 2 distinct points of `Z`! -/
private theorem component_antipodal_triple_of_critical
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁] [DecidableEq E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] [DecidableEq E₂]
    (hdim : 1 ≤ Module.finrank ℝ (E₁ × E₂))
    {K₁ : Set E₁} {K₂ : Set E₂} (hK₁ : IsConvexBody K₁) (hK₂ : IsConvexBody K₂)
    {X : Finset E₁} {S : Finset E₂}
    (hX : (X : Set E₁) ⊆ frontier K₁) (hS : (S : Set E₂) ⊆ frontier K₂)
    (hNoT : NoLitTriple K₁ (X : Set E₁))
    (P : P4Data K₂ S) {Z : Finset (E₁ × E₂)} (hZ : Z ⊆ X ×ˢ S)
    (hCrit : IsCritical (K₁ ×ˢ K₂) Z)
    (hNoIso : ∀ h ∈ Z, ∃ z ∈ Z, AreCompatible (K₁ ×ˢ K₂) h z)
    (hTriple : ¬ NoLitTriple (K₁ ×ˢ K₂) (Z : Set (E₁ × E₂)))
    (hSmall : minLights (K₁ ×ˢ K₂) (Z : Set (E₁ × E₂)) ≤ 4 ∨ Z.card ≤ 8) :
    minLights (K₁ ×ˢ K₂) (Z : Set (E₁ × E₂)) = 4 ∧
    ∃ (Q : Finset (E₁ × E₂)) (s : E₂),
      Q ⊆ Z ∧ Q.card = 3 ∧
      (∀ u ∈ Q, ∀ v ∈ Q, ¬ AreCompatible (K₁ ×ˢ K₂) u v) ∧
      s ∈ S ∧ (∀ q ∈ Q, q.2 ≠ s) ∧
      (∃ p₁ ∈ Z, ∃ p₂ ∈ Z, p₁ ≠ p₂ ∧ p₁.2 = s ∧ p₂.2 = s) := by
  have hB := hK₁.prod hK₂
  have hZ_fr := subset_frontier_prod hK₁ hK₂ hX hS hZ
  obtain ⟨P', x, y, hxy, hxy_c, hA, hC, hI⟩ :=
    exists_oriented_triple_of_not_noLitTriple hdim hK₁ hK₂ hX hS hNoT P hZ hCrit hTriple
  let D := buildCriticalTripleData hdim hK₁ hK₂ hX hS hNoT P' hZ hCrit hxy hxy_c hA hC hI
  obtain ⟨hm4, hmn, hS6_card, hm4_le8, hm4_lit⟩ :=
    D.card_bounds hdim hK₁ hK₂ hX hS hNoT P' hZ hCrit hxy hxy_c hA hC hI
  let A : E₁ × E₂ := (x, P'.a)
  let C : E₁ × E₂ := (x, P'.c)
  let I : E₁ × E₂ := (y, P'.a)
  let S6 : Finset (E₁ × E₂) := {A, C, I, D.B_pt, D.D_pt, D.J_pt}
  have hS6_sub : S6 ⊆ Z := by
    intro p hp; simp only [S6, A, C, I, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hA
    · exact hC
    · exact hI
    · exact D.hB_mem
    · exact D.hD_mem
    · exact D.hJ_mem
  have hACI_lit : IsLitSet (K₁ ×ˢ K₂) (({A, C, I} : Finset _) : Set _) := by
    have hsub : ({A, C, I} : Finset _) ⊆ X ×ˢ S := by
      intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · exact hZ hA
      · exact hZ hC
      · exact hZ hI
    rw [isLitSet_prod_iff hK₁ hK₂ hX hS hsub]
    constructor
    · obtain ⟨_, u₁, h1, h2⟩ := hxy_c
      exact ⟨u₁, fun r hr => by
        simp only [Finset.mem_coe, Finset.image_insert, Finset.image_singleton,
          Finset.mem_insert, Finset.mem_singleton, A, C, I] at hr
        rcases hr with rfl | rfl | rfl <;> assumption⟩
    · obtain ⟨_, u₂, h1, h2⟩ := P'.hac
      exact ⟨u₂, fun s hs => by
        simp only [Finset.mem_coe, Finset.image_insert, Finset.image_singleton,
          Finset.mem_insert, Finset.mem_singleton, A, C, I] at hs
        rcases hs with rfl | rfl | rfl <;> assumption⟩
  have hAI_ne : A ≠ I := fun h => hxy (congrArg Prod.fst h)
  have hBD_nc : ¬ AreCompatible (K₁ ×ˢ K₂) D.B_pt D.D_pt := by
    intro h
    have h1 := ((areCompatible_prod_iff hK₁ hK₂ (hX (Finset.mem_product.mp (hZ D.hB_mem)).1)
      (hX (Finset.mem_product.mp (hZ D.hD_mem)).1)
      (hS (Finset.mem_product.mp (hZ D.hB_mem)).2)
      (hS (Finset.mem_product.mp (hZ D.hD_mem)).2) h.1).mp h).2
    rw [D.hB_snd, D.hD_snd] at h1
    rcases h1 with heq | hc
    · exact P'.hbd_ne heq
    · exact P'.hbd_not hc
  have hnc_of_snd : ∀ {u v : E₁ × E₂}, u ∈ Z → v ∈ Z → u.2 ≠ v.2 →
      ¬ AreCompatible K₂ u.2 v.2 → ¬ AreCompatible (K₁ ×ˢ K₂) u v := by
    intro u v hu hv hne hnot hc
    have h2 := ((areCompatible_prod_iff hK₁ hK₂ (hX (Finset.mem_product.mp (hZ hu)).1)
      (hX (Finset.mem_product.mp (hZ hv)).1)
      (hS (Finset.mem_product.mp (hZ hu)).2)
      (hS (Finset.mem_product.mp (hZ hv)).2) hc.1).mp hc).2
    rcases h2 with heq | h2c
    · exact hne heq
    · exact hnot h2c
  -- Step 1: Show `m = 4` (rule out `n = 8, m = 5`)
  have hm_eq4 : minLights (K₁ ×ˢ K₂) (Z : Set (E₁ × E₂)) = 4 := by
    rcases hSmall with hle4 | hn8
    · omega
    · by_contra hne4
      have hm5 : minLights (K₁ ×ˢ K₂) (Z : Set (E₁ × E₂)) = 5 := by omega
      have hn_eq8 : Z.card = 8 := by omega
      -- `F = I` (else `ACI, BF, DJ` + 8th element = 4 lights)
      have hFI : D.F_pt = I := by
        by_contra hne_FI
        have hF_not_S6 : D.F_pt ∉ S6 := by
          simp only [S6, A, C, I, Finset.mem_insert, Finset.mem_singleton]
          rintro (h | h | h | h | h | h)
          · exact D.hAF_ne h.symm
          · rcases D.hF_snd with h1 | h1
            · exact P'.hac_ne (h1.symm.trans (congrArg Prod.snd h))
            · exact P'.hbc_ne (h1.symm.trans (congrArg Prod.snd h))
          · exact hne_FI h
          · exact D.hBF_ne h.symm
          · rcases D.hF_snd with h1 | h1
            · exact P'.had_ne (h1.symm.trans (by rw [← D.hD_snd, h]))
            · exact P'.hbd_ne (h1.symm.trans (by rw [← D.hD_snd, h]))
          · rcases D.hF_snd with h1 | h1 <;> rcases D.hJ_snd with h2 | h2
            · exact P'.hac_ne (h1.symm.trans (by rw [← h2, h]))
            · exact P'.had_ne (h1.symm.trans (by rw [← h2, h]))
            · exact P'.hbc_ne (h1.symm.trans (by rw [← h2, h]))
            · exact P'.hbd_ne (h1.symm.trans (by rw [← h2, h]))
        let S7 := insert D.F_pt S6
        have hS7_sub : S7 ⊆ Z := Finset.insert_subset D.hF_mem hS6_sub
        have hS7_card : S7.card = 7 := by rw [Finset.card_insert_of_notMem hF_not_S6, hS6_card]
        let L : List (Finset (E₁ × E₂)) := [{A, C, I}, {D.B_pt, D.F_pt}, {D.D_pt, D.J_pt}]
        have hle := minLights_le_add_sdiff (W := S7) hB hZ_fr L
          (fun K hK => by
            simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hK
            rcases hK with rfl | rfl | rfl
            · exact hACI_lit
            · exact D.hBF_lit
            · exact D.hDJ_lit)
          (fun w hw => by
            simp only [S7, S6, Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨{D.B_pt, D.F_pt}, by simp [L], by simp⟩
            · exact ⟨{A, C, I}, by simp [L], by simp⟩
            · exact ⟨{A, C, I}, by simp [L], by simp⟩
            · exact ⟨{A, C, I}, by simp [L], by simp⟩
            · exact ⟨{D.B_pt, D.F_pt}, by simp [L], by simp⟩
            · exact ⟨{D.D_pt, D.J_pt}, by simp [L], by simp⟩
            · exact ⟨{D.D_pt, D.J_pt}, by simp [L], by simp⟩)
        rw [Finset.card_sdiff_of_subset hS7_sub, hS7_card, hn_eq8] at hle
        simp only [L, List.length_cons, List.length_nil] at hle
        omega
      -- Let `{G, H} = Z \ S6`
      have hdiff2 : (Z \ S6).card = 2 := by rw [Finset.card_sdiff_of_subset hS6_sub, hn_eq8, hS6_card]
      obtain ⟨G₀, H₀, hGH0_ne, hGH0_eq⟩ := Finset.card_eq_two.mp hdiff2
      have hG0_sdiff : G₀ ∈ Z \ S6 := by rw [hGH0_eq]; simp
      have hH0_sdiff : H₀ ∈ Z \ S6 := by rw [hGH0_eq]; simp
      have hG0_mem : G₀ ∈ Z := (Finset.mem_sdiff.mp hG0_sdiff).1
      have hH0_mem : H₀ ∈ Z := (Finset.mem_sdiff.mp hH0_sdiff).1
      have hG0_not : G₀ ∉ S6 := (Finset.mem_sdiff.mp hG0_sdiff).2
      have hH0_not : H₀ ∉ S6 := (Finset.mem_sdiff.mp hH0_sdiff).2
      have hZ_eq : ∀ z, z ∈ Z ↔ z = A ∨ z = C ∨ z = I ∨ z = D.B_pt ∨ z = D.D_pt ∨ z = D.J_pt ∨ z = G₀ ∨ z = H₀ := by
        intro z; constructor
        · intro hz
          by_cases h6 : z ∈ S6
          · simp only [S6, Finset.mem_insert, Finset.mem_singleton] at h6
            rcases h6 with rfl | rfl | rfl | rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
          · have : z ∈ Z \ S6 := Finset.mem_sdiff.mpr ⟨hz, h6⟩
            rw [hGH0_eq, Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with rfl | rfl
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
        · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
          · exact hA
          · exact hC
          · exact hI
          · exact D.hB_mem
          · exact D.hD_mem
          · exact D.hJ_mem
          · exact hG0_mem
          · exact hH0_mem
      -- `G₀ ≁ H₀` (else `ACI, DJ, G₀H₀, B` = 4 lights)
      have hGH0_nc : ¬ AreCompatible (K₁ ×ˢ K₂) G₀ H₀ := by
        intro hc
        let L : List (Finset (E₁ × E₂)) := [{A, C, I}, {D.D_pt, D.J_pt}, {G₀, H₀}, {D.B_pt}]
        have hle := minLights_le_of_list_lit_cover (B := K₁ ×ˢ K₂) (Z := Z) L
          (fun K hK => by
            simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hK
            rcases hK with rfl | rfl | rfl | rfl
            · exact hACI_lit
            · exact D.hDJ_lit
            · exact isLitSet_pair_of_compat hc
            · simpa using isLitSet_singleton_of_frontier hB (hZ_fr D.hB_mem))
          (fun z hz => by
            rcases (hZ_eq z).mp hz with h | h | h | h | h | h | h | h <;> rw [h]
            · exact ⟨{A, C, I}, by simp [L], by simp⟩
            · exact ⟨{A, C, I}, by simp [L], by simp⟩
            · exact ⟨{A, C, I}, by simp [L], by simp⟩
            · exact ⟨{D.B_pt}, by simp [L], by simp⟩
            · exact ⟨{D.D_pt, D.J_pt}, by simp [L], by simp⟩
            · exact ⟨{D.D_pt, D.J_pt}, by simp [L], by simp⟩
            · exact ⟨{G₀, H₀}, by simp [L], by simp⟩
            · exact ⟨{G₀, H₀}, by simp [L], by simp⟩)
        simp only [L, List.length_cons, List.length_nil] at hle; omega
      -- In `P_C` (size 4), `{A, B}` and `{D, J}` leave 2 classes covering `{I, G₀, H₀}`.
      -- Since `G₀ ≁ H₀`, `I` is compatible with `G₀` or `H₀`!
      have hI_GH : AreCompatible (K₁ ×ˢ K₂) I G₀ ∨ AreCompatible (K₁ ×ˢ K₂) I H₀ := by
        have hPC4 : D.P_C.card = 4 := by rw [D.hPC_card]; omega
        have hI_in : I ∈ D.P_C.biUnion id := by
          rw [D.hPC_union]; exact Finset.mem_erase.mpr ⟨fun h => P'.hac_ne (congrArg Prod.snd h), hI⟩
        have hG_in : G₀ ∈ D.P_C.biUnion id := by
          rw [D.hPC_union]; exact Finset.mem_erase.mpr ⟨fun h => hG0_not (h ▸ by simp [S6, C]), hG0_mem⟩
        have hH_in : H₀ ∈ D.P_C.biUnion id := by
          rw [D.hPC_union]; exact Finset.mem_erase.mpr ⟨fun h => hH0_not (h ▸ by simp [S6, C]), hH0_mem⟩
        obtain ⟨K₁c, hK1, hIK1⟩ := Finset.mem_biUnion.mp hI_in
        obtain ⟨K₂c, hK2, hGK2⟩ := Finset.mem_biUnion.mp hG_in
        obtain ⟨K₃c, hK3, hHK3⟩ := Finset.mem_biUnion.mp hH_in
        have hAB_sub6 : ({A, D.B_pt} : Finset _) ⊆ S6 := fun w hw => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl <;> simp [S6]
        have hDJ_sub6 : ({D.D_pt, D.J_pt} : Finset _) ⊆ S6 := fun w hw => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl <;> simp [S6]
        have hne_AB_DJ : ∀ z ∈ ({I, G₀, H₀} : Finset _), z ∉ ({A, D.B_pt} : Finset _) ∧ z ∉ ({D.D_pt, D.J_pt} : Finset _) := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · refine ⟨?_, ?_⟩
            · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨hAI_ne.symm, fun h => P'.hba_ne (D.hB_snd.symm.trans (congrArg Prod.snd h).symm)⟩
            · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨fun h => P'.had_ne (by rw [← D.hD_snd, ← h]), fun h => by
                rcases D.hJ_snd with h1 | h1
                · exact P'.hac_ne (by rw [← h1, ← h])
                · exact P'.had_ne (by rw [← h1, ← h])⟩
          · exact ⟨fun h => hG0_not (hAB_sub6 h), fun h => hG0_not (hDJ_sub6 h)⟩
          · exact ⟨fun h => hH0_not (hAB_sub6 h), fun h => hH0_not (hDJ_sub6 h)⟩
        have hK1_AB : K₁c ≠ {A, D.B_pt} := fun h => (hne_AB_DJ I (by simp)).1 (h ▸ hIK1)
        have hK1_DJ : K₁c ≠ {D.D_pt, D.J_pt} := fun h => (hne_AB_DJ I (by simp)).2 (h ▸ hIK1)
        have hK2_AB : K₂c ≠ {A, D.B_pt} := fun h => (hne_AB_DJ G₀ (by simp)).1 (h ▸ hGK2)
        have hK2_DJ : K₂c ≠ {D.D_pt, D.J_pt} := fun h => (hne_AB_DJ G₀ (by simp)).2 (h ▸ hGK2)
        have hK3_AB : K₃c ≠ {A, D.B_pt} := fun h => (hne_AB_DJ H₀ (by simp)).1 (h ▸ hHK3)
        have hK3_DJ : K₃c ≠ {D.D_pt, D.J_pt} := fun h => (hne_AB_DJ H₀ (by simp)).2 (h ▸ hHK3)
        have hAB_DJ : ({A, D.B_pt} : Finset _) ≠ {D.D_pt, D.J_pt} := fun h => by
          have : A ∈ ({D.D_pt, D.J_pt} : Finset _) := h ▸ (by simp)
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with h1 | h1
          · exact P'.had_ne (by rw [← D.hD_snd, ← h1])
          · rcases D.hJ_snd with h2 | h2
            · exact P'.hac_ne (by rw [← h2, ← h1])
            · exact P'.had_ne (by rw [← h2, ← h1])
        have hK2_ne_K3 : K₂c ≠ K₃c := by
          rintro rfl
          obtain ⟨u, hu⟩ := (D.hPC_props K₂c hK2).2.2
          exact hGH0_nc ⟨hGH0_ne, u, hu G₀ hGK2, hu H₀ hHK3⟩
        by_cases h12 : K₁c = K₂c
        · subst h12
          obtain ⟨u, hu⟩ := (D.hPC_props K₁c hK1).2.2
          exact Or.inl ⟨fun h => hG0_not (h ▸ by simp [S6]), u, hu I hIK1, hu G₀ hGK2⟩
        · by_cases h13 : K₁c = K₃c
          · subst h13
            obtain ⟨u, hu⟩ := (D.hPC_props K₁c hK1).2.2
            exact Or.inr ⟨fun h => hH0_not (h ▸ by simp [S6]), u, hu I hIK1, hu H₀ hHK3⟩
          · exfalso
            have hsub5 : ({K₁c, K₂c, K₃c, {A, D.B_pt}, {D.D_pt, D.J_pt}} : Finset _) ⊆ D.P_C := by
              intro K hK; simp only [Finset.mem_insert, Finset.mem_singleton] at hK
              rcases hK with rfl | rfl | rfl | rfl | rfl
              · exact hK1
              · exact hK2
              · exact hK3
              · exact D.hAB_in_PC
              · exact D.hDJ_in_PC
            have hc5 : ({K₁c, K₂c, K₃c, {A, D.B_pt}, {D.D_pt, D.J_pt}} : Finset (Finset (E₁ × E₂))).card = 5 := by
              rw [Finset.card_insert_of_notMem (by simp [h12, h13, hK1_AB, hK1_DJ]),
                  Finset.card_insert_of_notMem (by simp [hK2_ne_K3, hK2_AB, hK2_DJ]),
                  Finset.card_insert_of_notMem (by simp [hK3_AB, hK3_DJ]),
                  Finset.card_pair hAB_DJ]
            have := Finset.card_le_card hsub5; omega
      -- Similarly in `P_A` (size 4), `{C, D}` and `{B, I}` leave 2 classes covering `{J, G₀, H₀}`,
      -- so `J` is compatible with `G₀` or `H₀`!
      have hJ_GH : AreCompatible (K₁ ×ˢ K₂) D.J_pt G₀ ∨ AreCompatible (K₁ ×ˢ K₂) D.J_pt H₀ := by
        have hPA4 : D.P_A.card = 4 := by rw [D.hPA_card]; omega
        have hJ_in : D.J_pt ∈ D.P_A.biUnion id := by
          rw [D.hPA_union]; refine Finset.mem_erase.mpr ⟨fun h => ?_, D.hJ_mem⟩
          rcases D.hJ_snd with h1 | h1
          · exact P'.hac_ne.symm (h1.symm.trans (congrArg Prod.snd h))
          · exact P'.had_ne.symm (h1.symm.trans (congrArg Prod.snd h))
        have hG_in : G₀ ∈ D.P_A.biUnion id := by
          rw [D.hPA_union]; exact Finset.mem_erase.mpr ⟨fun h => hG0_not (h ▸ by simp [S6, A]), hG0_mem⟩
        have hH_in : H₀ ∈ D.P_A.biUnion id := by
          rw [D.hPA_union]; exact Finset.mem_erase.mpr ⟨fun h => hH0_not (h ▸ by simp [S6, A]), hH0_mem⟩
        obtain ⟨K₁a, hK1, hJK1⟩ := Finset.mem_biUnion.mp hJ_in
        obtain ⟨K₂a, hK2, hGK2⟩ := Finset.mem_biUnion.mp hG_in
        obtain ⟨K₃a, hK3, hHK3⟩ := Finset.mem_biUnion.mp hH_in
        have hBI_in : ({D.B_pt, I} : Finset _) ∈ D.P_A := hFI ▸ D.hBF_in_PA
        have hCD_sub6 : ({C, D.D_pt} : Finset _) ⊆ S6 := fun w hw => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl <;> simp [S6]
        have hBI_sub6 : ({D.B_pt, I} : Finset _) ⊆ S6 := fun w hw => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl <;> simp [S6]
        have hne_CD_BI : ∀ z ∈ ({D.J_pt, G₀, H₀} : Finset _), z ∉ ({C, D.D_pt} : Finset _) ∧ z ∉ ({D.B_pt, I} : Finset _) := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · refine ⟨?_, ?_⟩
            · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨D.hCJ_ne.symm, D.hDJ_ne.symm⟩
            · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              refine ⟨fun h => ?_, fun h => ?_⟩
              · rcases D.hJ_snd with h1 | h1
                · exact P'.hbc_ne (D.hB_snd.symm.trans (by rw [← h1, h]))
                · exact P'.hbd_ne (D.hB_snd.symm.trans (by rw [← h1, h]))
              · rcases D.hJ_snd with h1 | h1
                · exact P'.hac_ne.symm (h1.symm.trans (congrArg Prod.snd h))
                · exact P'.had_ne.symm (h1.symm.trans (congrArg Prod.snd h))
          · exact ⟨fun h => hG0_not (hCD_sub6 h), fun h => hG0_not (hBI_sub6 h)⟩
          · exact ⟨fun h => hH0_not (hCD_sub6 h), fun h => hH0_not (hBI_sub6 h)⟩
        have hK1_CD : K₁a ≠ {C, D.D_pt} := fun h => (hne_CD_BI D.J_pt (by simp)).1 (h ▸ hJK1)
        have hK1_BI : K₁a ≠ {D.B_pt, I} := fun h => (hne_CD_BI D.J_pt (by simp)).2 (h ▸ hJK1)
        have hK2_CD : K₂a ≠ {C, D.D_pt} := fun h => (hne_CD_BI G₀ (by simp)).1 (h ▸ hGK2)
        have hK2_BI : K₂a ≠ {D.B_pt, I} := fun h => (hne_CD_BI G₀ (by simp)).2 (h ▸ hGK2)
        have hK3_CD : K₃a ≠ {C, D.D_pt} := fun h => (hne_CD_BI H₀ (by simp)).1 (h ▸ hHK3)
        have hK3_BI : K₃a ≠ {D.B_pt, I} := fun h => (hne_CD_BI H₀ (by simp)).2 (h ▸ hHK3)
        have hCD_BI : ({C, D.D_pt} : Finset _) ≠ {D.B_pt, I} := fun h => by
          have : C ∈ ({D.B_pt, I} : Finset _) := h ▸ (by simp)
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with h1 | h1
          · exact P'.hbc_ne (D.hB_snd.symm.trans (by rw [← h1]))
          · exact P'.hac_ne (congrArg Prod.snd h1).symm
        have hK2_ne_K3 : K₂a ≠ K₃a := by
          rintro rfl
          obtain ⟨u, hu⟩ := (D.hPA_props K₂a hK2).2.2
          exact hGH0_nc ⟨hGH0_ne, u, hu G₀ hGK2, hu H₀ hHK3⟩
        by_cases h12 : K₁a = K₂a
        · subst h12
          obtain ⟨u, hu⟩ := (D.hPA_props K₁a hK1).2.2
          exact Or.inl ⟨fun h => hG0_not (h ▸ by simp [S6]), u, hu D.J_pt hJK1, hu G₀ hGK2⟩
        · by_cases h13 : K₁a = K₃a
          · subst h13
            obtain ⟨u, hu⟩ := (D.hPA_props K₁a hK1).2.2
            exact Or.inr ⟨fun h => hH0_not (h ▸ by simp [S6]), u, hu D.J_pt hJK1, hu H₀ hHK3⟩
          · exfalso
            have hsub5 : ({K₁a, K₂a, K₃a, {C, D.D_pt}, {D.B_pt, I}} : Finset _) ⊆ D.P_A := by
              intro K hK; simp only [Finset.mem_insert, Finset.mem_singleton] at hK
              rcases hK with rfl | rfl | rfl | rfl | rfl
              · exact hK1
              · exact hK2
              · exact hK3
              · exact D.hCD_in_PA
              · exact hBI_in
            have hc5 : ({K₁a, K₂a, K₃a, {C, D.D_pt}, {D.B_pt, I}} : Finset (Finset (E₁ × E₂))).card = 5 := by
              rw [Finset.card_insert_of_notMem (by simp [h12, h13, hK1_CD, hK1_BI]),
                  Finset.card_insert_of_notMem (by simp [hK2_ne_K3, hK2_CD, hK2_BI]),
                  Finset.card_insert_of_notMem (by simp [hK3_CD, hK3_BI]),
                  Finset.card_pair hCD_BI]
            have := Finset.card_le_card hsub5; omega
      -- Now pick `(G, H)` as a permutation of `(G₀, H₀)` with `I ~ G` and `J ~ G`
      have hGH_ordered : ∃ G H : E₁ × E₂,
          G ∈ Z ∧ H ∈ Z ∧
          (∀ z, z ∈ Z ↔ z = A ∨ z = C ∨ z = I ∨ z = D.B_pt ∨ z = D.D_pt ∨ z = D.J_pt ∨ z = G ∨ z = H) ∧
          AreCompatible (K₁ ×ˢ K₂) I G ∧ AreCompatible (K₁ ×ˢ K₂) D.J_pt G ∧
          ¬ AreCompatible (K₁ ×ˢ K₂) G H := by
        have h4pairs : ∀ (G H : E₁ × E₂),
            (∀ z, z ∈ Z ↔ z = A ∨ z = C ∨ z = I ∨ z = D.B_pt ∨ z = D.D_pt ∨ z = D.J_pt ∨ z = G ∨ z = H) →
            AreCompatible (K₁ ×ˢ K₂) I G → AreCompatible (K₁ ×ˢ K₂) D.J_pt H → False := by
          intro G H hZ' hIG hJH
          let L : List (Finset (E₁ × E₂)) := [{A, D.B_pt}, {C, D.D_pt}, {I, G}, {D.J_pt, H}]
          have hle := minLights_le_of_list_lit_cover (B := K₁ ×ˢ K₂) (Z := Z) L
            (fun K hK => by
              simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hK
              rcases hK with rfl | rfl | rfl | rfl
              · exact D.hAB_lit
              · exact D.hCD_lit
              · exact isLitSet_pair_of_compat hIG
              · exact isLitSet_pair_of_compat hJH)
            (fun z hz => by
              rcases (hZ' z).mp hz with h | h | h | h | h | h | h | h <;> rw [h]
              · exact ⟨{A, D.B_pt}, by simp [L], by simp⟩
              · exact ⟨{C, D.D_pt}, by simp [L], by simp⟩
              · exact ⟨{I, G}, by simp [L], by simp⟩
              · exact ⟨{A, D.B_pt}, by simp [L], by simp⟩
              · exact ⟨{C, D.D_pt}, by simp [L], by simp⟩
              · exact ⟨{D.J_pt, H}, by simp [L], by simp⟩
              · exact ⟨{I, G}, by simp [L], by simp⟩
              · exact ⟨{D.J_pt, H}, by simp [L], by simp⟩)
          simp only [L, List.length_cons, List.length_nil] at hle; omega
        have hZ_swap : ∀ z, z ∈ Z ↔ z = A ∨ z = C ∨ z = I ∨ z = D.B_pt ∨ z = D.D_pt ∨ z = D.J_pt ∨ z = H₀ ∨ z = G₀ := by
          intro z; rw [hZ_eq z]; simp only [or_comm (a := z = G₀)]
        rcases hI_GH with hIG0 | hIH0 <;> rcases hJ_GH with hJG0 | hJH0
        · exact ⟨G₀, H₀, hG0_mem, hH0_mem, hZ_eq, hIG0, hJG0, hGH0_nc⟩
        · exact (h4pairs G₀ H₀ hZ_eq hIG0 hJH0).elim
        · exact (h4pairs H₀ G₀ hZ_swap hIH0 hJG0).elim
        · exact ⟨H₀, G₀, hH0_mem, hG0_mem, hZ_swap, hIH0, hJH0,
            fun h => hGH0_nc (areCompatible_symm h)⟩
      obtain ⟨G, H, hG_mem, hH_mem, hZ', hIG, hJG, hGH_nc⟩ := hGH_ordered
      -- Show `H` is incompatible with EVERY element of `Z`, contradicting `hNoIso`!
      obtain ⟨z, hzZ, hHz⟩ := hNoIso H hH_mem
      have hBI_lit : IsLitSet (K₁ ×ˢ K₂) (({D.B_pt, I} : Finset _) : Set _) := hFI ▸ D.hBF_lit
      rcases (hZ' z).mp hzZ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · -- `H ~ A`: `{H, A}, {B, I}, {C, D}, {J, G}` = 4 lights
        let L : List (Finset (E₁ × E₂)) := [{H, A}, {D.B_pt, I}, {C, D.D_pt}, {D.J_pt, G}]
        have hle := minLights_le_of_list_lit_cover (B := K₁ ×ˢ K₂) (Z := Z) L
          (fun K hK => by
            simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hK
            rcases hK with rfl | rfl | rfl | rfl
            · exact isLitSet_pair_of_compat hHz
            · exact hBI_lit
            · exact D.hCD_lit
            · exact isLitSet_pair_of_compat hJG)
          (fun w hw => by
            rcases (hZ' w).mp hw with h | h | h | h | h | h | h | h <;> rw [h]
            · exact ⟨{H, A}, by simp [L], by simp⟩
            · exact ⟨{C, D.D_pt}, by simp [L], by simp⟩
            · exact ⟨{D.B_pt, I}, by simp [L], by simp⟩
            · exact ⟨{D.B_pt, I}, by simp [L], by simp⟩
            · exact ⟨{C, D.D_pt}, by simp [L], by simp⟩
            · exact ⟨{D.J_pt, G}, by simp [L], by simp⟩
            · exact ⟨{D.J_pt, G}, by simp [L], by simp⟩
            · exact ⟨{H, A}, by simp [L], by simp⟩)
        simp only [L, List.length_cons, List.length_nil] at hle; omega
      · -- `H ~ C`: `{H, C}, {A, B}, {D, J}, {I, G}` = 4 lights
        let L : List (Finset (E₁ × E₂)) := [{H, C}, {A, D.B_pt}, {D.D_pt, D.J_pt}, {I, G}]
        have hle := minLights_le_of_list_lit_cover (B := K₁ ×ˢ K₂) (Z := Z) L
          (fun K hK => by
            simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hK
            rcases hK with rfl | rfl | rfl | rfl
            · exact isLitSet_pair_of_compat hHz
            · exact D.hAB_lit
            · exact D.hDJ_lit
            · exact isLitSet_pair_of_compat hIG)
          (fun w hw => by
            rcases (hZ' w).mp hw with h | h | h | h | h | h | h | h <;> rw [h]
            · exact ⟨{A, D.B_pt}, by simp [L], by simp⟩
            · exact ⟨{H, C}, by simp [L], by simp⟩
            · exact ⟨{I, G}, by simp [L], by simp⟩
            · exact ⟨{A, D.B_pt}, by simp [L], by simp⟩
            · exact ⟨{D.D_pt, D.J_pt}, by simp [L], by simp⟩
            · exact ⟨{D.D_pt, D.J_pt}, by simp [L], by simp⟩
            · exact ⟨{I, G}, by simp [L], by simp⟩
            · exact ⟨{H, C}, by simp [L], by simp⟩)
        simp only [L, List.length_cons, List.length_nil] at hle; omega
      · -- `H ~ I`: `{A, B}, {C, D}, {H, I}, {J, G}` = 4 lights
        let L : List (Finset (E₁ × E₂)) := [{A, D.B_pt}, {C, D.D_pt}, {H, I}, {D.J_pt, G}]
        have hle := minLights_le_of_list_lit_cover (B := K₁ ×ˢ K₂) (Z := Z) L
          (fun K hK => by
            simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hK
            rcases hK with rfl | rfl | rfl | rfl
            · exact D.hAB_lit
            · exact D.hCD_lit
            · exact isLitSet_pair_of_compat hHz
            · exact isLitSet_pair_of_compat hJG)
          (fun w hw => by
            rcases (hZ' w).mp hw with h | h | h | h | h | h | h | h <;> rw [h]
            · exact ⟨{A, D.B_pt}, by simp [L], by simp⟩
            · exact ⟨{C, D.D_pt}, by simp [L], by simp⟩
            · exact ⟨{H, I}, by simp [L], by simp⟩
            · exact ⟨{A, D.B_pt}, by simp [L], by simp⟩
            · exact ⟨{C, D.D_pt}, by simp [L], by simp⟩
            · exact ⟨{D.J_pt, G}, by simp [L], by simp⟩
            · exact ⟨{D.J_pt, G}, by simp [L], by simp⟩
            · exact ⟨{H, I}, by simp [L], by simp⟩)
        simp only [L, List.length_cons, List.length_nil] at hle; omega
      · -- `H ~ B`: `{H, B}, {A, C, I}, {D, J}, {G}` = 4 lights
        let L : List (Finset (E₁ × E₂)) := [{H, D.B_pt}, {A, C, I}, {D.D_pt, D.J_pt}, {G}]
        have hle := minLights_le_of_list_lit_cover (B := K₁ ×ˢ K₂) (Z := Z) L
          (fun K hK => by
            simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hK
            rcases hK with rfl | rfl | rfl | rfl
            · exact isLitSet_pair_of_compat hHz
            · exact hACI_lit
            · exact D.hDJ_lit
            · simpa using isLitSet_singleton_of_frontier hB (hZ_fr hG_mem))
          (fun w hw => by
            rcases (hZ' w).mp hw with h | h | h | h | h | h | h | h <;> rw [h]
            · exact ⟨{A, C, I}, by simp [L], by simp⟩
            · exact ⟨{A, C, I}, by simp [L], by simp⟩
            · exact ⟨{A, C, I}, by simp [L], by simp⟩
            · exact ⟨{H, D.B_pt}, by simp [L], by simp⟩
            · exact ⟨{D.D_pt, D.J_pt}, by simp [L], by simp⟩
            · exact ⟨{D.D_pt, D.J_pt}, by simp [L], by simp⟩
            · exact ⟨{G}, by simp [L], by simp⟩
            · exact ⟨{H, D.B_pt}, by simp [L], by simp⟩)
        simp only [L, List.length_cons, List.length_nil] at hle; omega
      · -- `H ~ D`: `{H, D}, {A, C, I}, {J, G}, {B}` = 4 lights
        let L : List (Finset (E₁ × E₂)) := [{H, D.D_pt}, {A, C, I}, {D.J_pt, G}, {D.B_pt}]
        have hle := minLights_le_of_list_lit_cover (B := K₁ ×ˢ K₂) (Z := Z) L
          (fun K hK => by
            simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hK
            rcases hK with rfl | rfl | rfl | rfl
            · exact isLitSet_pair_of_compat hHz
            · exact hACI_lit
            · exact isLitSet_pair_of_compat hJG
            · simpa using isLitSet_singleton_of_frontier hB (hZ_fr D.hB_mem))
          (fun w hw => by
            rcases (hZ' w).mp hw with h | h | h | h | h | h | h | h <;> rw [h]
            · exact ⟨{A, C, I}, by simp [L], by simp⟩
            · exact ⟨{A, C, I}, by simp [L], by simp⟩
            · exact ⟨{A, C, I}, by simp [L], by simp⟩
            · exact ⟨{D.B_pt}, by simp [L], by simp⟩
            · exact ⟨{H, D.D_pt}, by simp [L], by simp⟩
            · exact ⟨{D.J_pt, G}, by simp [L], by simp⟩
            · exact ⟨{D.J_pt, G}, by simp [L], by simp⟩
            · exact ⟨{H, D.D_pt}, by simp [L], by simp⟩)
        simp only [L, List.length_cons, List.length_nil] at hle; omega
      · -- `H ~ J`: `{A, B}, {C, D}, {I, G}, {H, J}` = 4 lights
        let L : List (Finset (E₁ × E₂)) := [{A, D.B_pt}, {C, D.D_pt}, {I, G}, {H, D.J_pt}]
        have hle := minLights_le_of_list_lit_cover (B := K₁ ×ˢ K₂) (Z := Z) L
          (fun K hK => by
            simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hK
            rcases hK with rfl | rfl | rfl | rfl
            · exact D.hAB_lit
            · exact D.hCD_lit
            · exact isLitSet_pair_of_compat hIG
            · exact isLitSet_pair_of_compat hHz)
          (fun w hw => by
            rcases (hZ' w).mp hw with h | h | h | h | h | h | h | h <;> rw [h]
            · exact ⟨{A, D.B_pt}, by simp [L], by simp⟩
            · exact ⟨{C, D.D_pt}, by simp [L], by simp⟩
            · exact ⟨{I, G}, by simp [L], by simp⟩
            · exact ⟨{A, D.B_pt}, by simp [L], by simp⟩
            · exact ⟨{C, D.D_pt}, by simp [L], by simp⟩
            · exact ⟨{H, D.J_pt}, by simp [L], by simp⟩
            · exact ⟨{I, G}, by simp [L], by simp⟩
            · exact ⟨{H, D.J_pt}, by simp [L], by simp⟩)
        simp only [L, List.length_cons, List.length_nil] at hle; omega
      · exact hGH_nc (areCompatible_symm hHz)
      · exact hHz.1 rfl
  -- Step 2: Now `m = 4` and `Z.card ∈ {7, 8}`!
  refine ⟨hm_eq4, ?_⟩
  have hn_le8 : Z.card ≤ 8 := hm4_le8 hm_eq4
  have hn_ge7 : 7 ≤ Z.card := by omega
  obtain ⟨hLC_lit, hLA_lit⟩ := hm4_lit hm_eq4
  -- Helper: given 3 pairwise incompatible elements `p, q, r ∈ Z` avoiding column `s ∈ S` with 2 elements
  have hmk_triple : ∀ (p q r : E₁ × E₂) (s : E₂),
      p ∈ Z → q ∈ Z → r ∈ Z → p ≠ q → p ≠ r → q ≠ r →
      ¬ AreCompatible (K₁ ×ˢ K₂) p q → ¬ AreCompatible (K₁ ×ˢ K₂) p r → ¬ AreCompatible (K₁ ×ˢ K₂) q r →
      s ∈ S → p.2 ≠ s → q.2 ≠ s → r.2 ≠ s →
      (∃ p₁ ∈ Z, ∃ p₂ ∈ Z, p₁ ≠ p₂ ∧ p₁.2 = s ∧ p₂.2 = s) →
      ∃ (Q : Finset (E₁ × E₂)) (s' : E₂),
        Q ⊆ Z ∧ Q.card = 3 ∧ (∀ u ∈ Q, ∀ v ∈ Q, ¬ AreCompatible (K₁ ×ˢ K₂) u v) ∧
        s' ∈ S ∧ (∀ u ∈ Q, u.2 ≠ s') ∧ (∃ p₁ ∈ Z, ∃ p₂ ∈ Z, p₁ ≠ p₂ ∧ p₁.2 = s' ∧ p₂.2 = s') := by
    intro p q r s hp hq hr hpq hpr hqr hnc1 hnc2 hnc3 hs hps hqs hrs hcol
    refine ⟨{p, q, r}, s, ?_, ?_, ?_, hs, ?_, hcol⟩
    · intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl <;> assumption
    · rw [Finset.card_insert_of_notMem (by simp [hpq, hpr]), Finset.card_pair hqr]
    · intro u hu v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
      · exact fun h => h.1 rfl
      · exact hnc1
      · exact hnc2
      · exact fun h => hnc1 (areCompatible_symm h)
      · exact fun h => h.1 rfl
      · exact hnc3
      · exact fun h => hnc2 (areCompatible_symm h)
      · exact fun h => hnc3 (areCompatible_symm h)
      · exact fun h => h.1 rfl
    · intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl <;> assumption
  have hcol_a : ∃ p₁ ∈ Z, ∃ p₂ ∈ Z, p₁ ≠ p₂ ∧ p₁.2 = P'.a ∧ p₂.2 = P'.a :=
    ⟨A, hA, I, hI, hAI_ne, rfl, rfl⟩
  have hBD_ne : D.B_pt ≠ D.D_pt := fun h => P'.hbd_ne (by rw [← D.hB_snd, ← D.hD_snd, h])
  have hBC_ne : D.B_pt ≠ C := fun h => P'.hbc_ne (by rw [← D.hB_snd, h])
  have hBC_nc : ¬ AreCompatible (K₁ ×ˢ K₂) D.B_pt C :=
    hnc_of_snd D.hB_mem hC (by rw [D.hB_snd]; exact P'.hbc_ne) (by rw [D.hB_snd]; exact P'.hbc_not)
  -- Split into `Z.card = 7` vs `Z.card = 8`
  by_cases hn7 : Z.card = 7
  · -- Case 1: `n = 7, m = 4`. First `F = I` (else `ACI, BF, DJ` = 3 lights)!
    have hFI : D.F_pt = I := by
      by_contra hne_FI
      have hF_not_S6 : D.F_pt ∉ S6 := by
        simp only [S6, A, C, I, Finset.mem_insert, Finset.mem_singleton]
        rintro (h | h | h | h | h | h)
        · exact D.hAF_ne h.symm
        · rcases D.hF_snd with h1 | h1
          · exact P'.hac_ne (h1.symm.trans (congrArg Prod.snd h))
          · exact P'.hbc_ne (h1.symm.trans (congrArg Prod.snd h))
        · exact hne_FI h
        · exact D.hBF_ne h.symm
        · rcases D.hF_snd with h1 | h1
          · exact P'.had_ne (h1.symm.trans (by rw [← D.hD_snd, h]))
          · exact P'.hbd_ne (h1.symm.trans (by rw [← D.hD_snd, h]))
        · rcases D.hF_snd with h1 | h1 <;> rcases D.hJ_snd with h2 | h2
          · exact P'.hac_ne (h1.symm.trans (by rw [← h2, h]))
          · exact P'.had_ne (h1.symm.trans (by rw [← h2, h]))
          · exact P'.hbc_ne (h1.symm.trans (by rw [← h2, h]))
          · exact P'.hbd_ne (h1.symm.trans (by rw [← h2, h]))
      let S7 := insert D.F_pt S6
      have hS7_eq : S7 = Z := Finset.eq_of_subset_of_card_le (Finset.insert_subset D.hF_mem hS6_sub)
        (by rw [Finset.card_insert_of_notMem hF_not_S6, hS6_card, hn7])
      let L : List (Finset (E₁ × E₂)) := [{A, C, I}, {D.B_pt, D.F_pt}, {D.D_pt, D.J_pt}]
      have hle := minLights_le_of_list_lit_cover (B := K₁ ×ˢ K₂) (Z := Z) L
        (fun K hK => by
          simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hK
          rcases hK with rfl | rfl | rfl
          · exact hACI_lit
          · exact D.hBF_lit
          · exact D.hDJ_lit)
        (fun w hw => by
          rw [← hS7_eq] at hw
          simp only [S7, S6, Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨{D.B_pt, D.F_pt}, by simp [L], by simp⟩
          · exact ⟨{A, C, I}, by simp [L], by simp⟩
          · exact ⟨{A, C, I}, by simp [L], by simp⟩
          · exact ⟨{A, C, I}, by simp [L], by simp⟩
          · exact ⟨{D.B_pt, D.F_pt}, by simp [L], by simp⟩
          · exact ⟨{D.D_pt, D.J_pt}, by simp [L], by simp⟩
          · exact ⟨{D.D_pt, D.J_pt}, by simp [L], by simp⟩)
      simp only [L, List.length_cons, List.length_nil] at hle; omega
    have hdiff1 : (Z \ S6).card = 1 := by rw [Finset.card_sdiff_of_subset hS6_sub, hn7, hS6_card]
    obtain ⟨G, hG_eq⟩ := Finset.card_eq_one.mp hdiff1
    have hG_sdiff : G ∈ Z \ S6 := by rw [hG_eq]; simp
    have hG_mem : G ∈ Z := (Finset.mem_sdiff.mp hG_sdiff).1
    have hG_not : G ∉ S6 := (Finset.mem_sdiff.mp hG_sdiff).2
    have hZ_eq : ∀ z, z ∈ Z ↔ z = A ∨ z = C ∨ z = I ∨ z = D.B_pt ∨ z = D.D_pt ∨ z = D.J_pt ∨ z = G := by
      intro z; constructor
      · intro hz
        by_cases h6 : z ∈ S6
        · simp only [S6, Finset.mem_insert, Finset.mem_singleton] at h6
          rcases h6 with h | h | h | h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
        · have : z ∈ Z \ S6 := Finset.mem_sdiff.mpr ⟨hz, h6⟩
          rw [hG_eq, Finset.mem_singleton] at this
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr this)))))
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
        · exact hA
        · exact hC
        · exact hI
        · exact D.hB_mem
        · exact D.hD_mem
        · exact D.hJ_mem
        · exact hG_mem
    have hG_ne_I : G ≠ I := fun h => hG_not (h ▸ by simp [S6])
    have hG_ne_J : G ≠ D.J_pt := fun h => hG_not (h ▸ by simp [S6])
    have hG_ne_B : G ≠ D.B_pt := fun h => hG_not (h ▸ by simp [S6])
    have hG_ne_D : G ≠ D.D_pt := fun h => hG_not (h ▸ by simp [S6])
    have hG_ne_C : G ≠ C := fun h => hG_not (h ▸ by simp [S6])
    -- `I, G ∈ L_C` and `J, G ∈ L_A`, so `I ~ G` and `J ~ G`!
    have hIG : AreCompatible (K₁ ×ˢ K₂) I G := by
      obtain ⟨u, hu⟩ := hLC_lit
      have hI_in : I ∈ Z \ {A, C, D.B_pt, D.D_pt, D.J_pt} := by
        refine Finset.mem_sdiff.mpr ⟨hI, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨hAI_ne.symm, fun h => P'.hac_ne (congrArg Prod.snd h),
          fun h => P'.hba_ne (D.hB_snd.symm.trans (congrArg Prod.snd h).symm),
          fun h => P'.had_ne (by rw [← D.hD_snd, ← h]), fun h => ?_⟩
        rcases D.hJ_snd with h1 | h1
        · exact P'.hac_ne (by rw [← h1, ← h])
        · exact P'.had_ne (by rw [← h1, ← h])
      have hG_in : G ∈ Z \ {A, C, D.B_pt, D.D_pt, D.J_pt} := by
        refine Finset.mem_sdiff.mpr ⟨hG_mem, fun h => hG_not ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with rfl | rfl | rfl | rfl | rfl <;> simp [S6]
      exact ⟨hG_ne_I.symm, u, hu I hI_in, hu G hG_in⟩
    have hJG : AreCompatible (K₁ ×ˢ K₂) D.J_pt G := by
      obtain ⟨u, hu⟩ := hLA_lit
      have hJ_in : D.J_pt ∈ Z \ {A, C, D.B_pt, D.D_pt, D.F_pt} := by
        refine Finset.mem_sdiff.mpr ⟨D.hJ_mem, ?_⟩
        simp only [hFI, Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨fun h => ?_, D.hCJ_ne.symm, fun h => ?_, D.hDJ_ne.symm, fun h => ?_⟩
        · rcases D.hJ_snd with h1 | h1
          · exact P'.hac_ne.symm (h1.symm.trans (congrArg Prod.snd h))
          · exact P'.had_ne.symm (h1.symm.trans (congrArg Prod.snd h))
        · rcases D.hJ_snd with h1 | h1
          · exact P'.hbc_ne (D.hB_snd.symm.trans (by rw [← h1, h]))
          · exact P'.hbd_ne (D.hB_snd.symm.trans (by rw [← h1, h]))
        · rcases D.hJ_snd with h1 | h1
          · exact P'.hac_ne.symm (h1.symm.trans (congrArg Prod.snd h))
          · exact P'.had_ne.symm (h1.symm.trans (congrArg Prod.snd h))
      have hG_in : G ∈ Z \ {A, C, D.B_pt, D.D_pt, D.F_pt} := by
        refine Finset.mem_sdiff.mpr ⟨hG_mem, fun h => hG_not ?_⟩
        rw [hFI] at h
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with rfl | rfl | rfl | rfl | rfl <;> simp [S6]
      exact ⟨hG_ne_J.symm, u, hu D.J_pt hJ_in, hu G hG_in⟩
    rcases (P'.hS_mem G.2).mp (Finset.mem_product.mp (hZ hG_mem)).2 with hGb | hGa | hGc | hGd
    · exfalso
      rcases D.hJ_snd with hJc | hJd
      · exact hnc_of_snd D.hJ_mem hG_mem (by rw [hJc, hGb]; exact P'.hbc_ne.symm)
          (by rw [hJc, hGb]; exact fun h => P'.hbc_not (areCompatible_symm h)) hJG
      · exact hnc_of_snd D.hJ_mem hG_mem (by rw [hJd, hGb]; exact P'.hbd_ne.symm)
          (by rw [hJd, hGb]; exact fun h => P'.hbd_not (areCompatible_symm h)) hJG
    · -- `G.2 = a`: `J.2` must be `c`, and `Q = {B, D, G}` avoids column `c` (`C, J`)!
      have hJc : D.J_pt.2 = P'.c := by
        rcases D.hJ_snd with h | h
        · exact h
        · exfalso; exact hnc_of_snd D.hJ_mem hG_mem (by rw [h, hGa]; exact P'.had_ne.symm)
            (by rw [h, hGa]; exact fun hc => P'.had_not (areCompatible_symm hc)) hJG
      have hBG_nc : ¬ AreCompatible (K₁ ×ˢ K₂) D.B_pt G := by
        intro hc
        let L : List (Finset (E₁ × E₂)) := [{A, C, I}, {D.B_pt, G}, {D.D_pt, D.J_pt}]
        have hle := minLights_le_of_list_lit_cover (B := K₁ ×ˢ K₂) (Z := Z) L
          (fun K hK => by
            simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hK
            rcases hK with rfl | rfl | rfl
            · exact hACI_lit
            · exact isLitSet_pair_of_compat hc
            · exact D.hDJ_lit)
          (fun w hw => by
            rcases (hZ_eq w).mp hw with h | h | h | h | h | h | h <;> rw [h]
            · exact ⟨{A, C, I}, by simp [L], by simp⟩
            · exact ⟨{A, C, I}, by simp [L], by simp⟩
            · exact ⟨{A, C, I}, by simp [L], by simp⟩
            · exact ⟨{D.B_pt, G}, by simp [L], by simp⟩
            · exact ⟨{D.D_pt, D.J_pt}, by simp [L], by simp⟩
            · exact ⟨{D.D_pt, D.J_pt}, by simp [L], by simp⟩
            · exact ⟨{D.B_pt, G}, by simp [L], by simp⟩)
        simp only [L, List.length_cons, List.length_nil] at hle; omega
      have hDG_nc : ¬ AreCompatible (K₁ ×ˢ K₂) D.D_pt G :=
        hnc_of_snd D.hD_mem hG_mem (by rw [D.hD_snd, hGa]; exact P'.had_ne.symm)
          (by rw [D.hD_snd, hGa]; exact fun hc => P'.had_not (areCompatible_symm hc))
      exact hmk_triple D.B_pt D.D_pt G P'.c D.hB_mem D.hD_mem hG_mem
        hBD_ne hG_ne_B.symm hG_ne_D.symm hBD_nc hBG_nc hDG_nc
        P'.hc (by rw [D.hB_snd]; exact P'.hbc_ne) (by rw [D.hD_snd]; exact P'.hcd_ne.symm)
        (by rw [hGa]; exact P'.hac_ne) ⟨C, hC, D.J_pt, D.hJ_mem, D.hCJ_ne, rfl, hJc⟩
    · -- `G.2 = c`: `Q = {B, C, G}` avoids column `a` (`A, I`)!
      have hBG_nc : ¬ AreCompatible (K₁ ×ˢ K₂) D.B_pt G :=
        hnc_of_snd D.hB_mem hG_mem (by rw [D.hB_snd, hGc]; exact P'.hbc_ne)
          (by rw [D.hB_snd, hGc]; exact P'.hbc_not)
      have hCG_nc : ¬ AreCompatible (K₁ ×ˢ K₂) C G := by
        intro hc
        have hfst_c : x = G.1 ∨ AreCompatible K₁ x G.1 :=
          ((areCompatible_prod_iff hK₁ hK₂ (hX (Finset.mem_product.mp (hZ hC)).1)
            (hX (Finset.mem_product.mp (hZ hG_mem)).1)
            (hS (Finset.mem_product.mp (hZ hC)).2)
            (hS (Finset.mem_product.mp (hZ hG_mem)).2) hc.1).mp hc).1
        have hACG_lit : IsLitSet (K₁ ×ˢ K₂) (({A, C, G} : Finset _) : Set _) := by
          have hsub : ({A, C, G} : Finset _) ⊆ X ×ˢ S := by
            intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl | rfl <;> exact hZ (by assumption)
          rw [isLitSet_prod_iff hK₁ hK₂ hX hS hsub]
          constructor
          · rcases hfst_c with hxG | ⟨_, u₁, h1, h2⟩
            · obtain ⟨u₁, hu₁⟩ := isLitSet_singleton_of_frontier hK₁ (hX (Finset.mem_product.mp (hZ hA)).1)
              exact ⟨u₁, fun r hr => by
                simp only [Finset.mem_coe, Finset.image_insert, Finset.image_singleton,
                  Finset.mem_insert, Finset.mem_singleton, A, C, ← hxG] at hr
                rcases hr with h | h | h <;> rw [h] <;> exact hu₁ x rfl⟩
            · exact ⟨u₁, fun r hr => by
                simp only [Finset.mem_coe, Finset.image_insert, Finset.image_singleton,
                  Finset.mem_insert, Finset.mem_singleton, A, C] at hr
                rcases hr with rfl | rfl | rfl <;> assumption⟩
          · obtain ⟨_, u₂, h1, h2⟩ := P'.hac
            exact ⟨u₂, fun s hs => by
              simp only [Finset.mem_coe, Finset.image_insert, Finset.image_singleton,
                Finset.mem_insert, Finset.mem_singleton, A, C, hGc] at hs
              rcases hs with rfl | rfl | rfl <;> assumption⟩
        let L : List (Finset (E₁ × E₂)) := [{A, C, G}, {D.B_pt, I}, {D.D_pt, D.J_pt}]
        have hle := minLights_le_of_list_lit_cover (B := K₁ ×ˢ K₂) (Z := Z) L
          (fun K hK => by
            simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hK
            rcases hK with rfl | rfl | rfl
            · exact hACG_lit
            · exact hFI ▸ D.hBF_lit
            · exact D.hDJ_lit)
          (fun w hw => by
            rcases (hZ_eq w).mp hw with h | h | h | h | h | h | h <;> rw [h]
            · exact ⟨{A, C, G}, by simp [L], by simp⟩
            · exact ⟨{A, C, G}, by simp [L], by simp⟩
            · exact ⟨{D.B_pt, I}, by simp [L], by simp⟩
            · exact ⟨{D.B_pt, I}, by simp [L], by simp⟩
            · exact ⟨{D.D_pt, D.J_pt}, by simp [L], by simp⟩
            · exact ⟨{D.D_pt, D.J_pt}, by simp [L], by simp⟩
            · exact ⟨{A, C, G}, by simp [L], by simp⟩)
        simp only [L, List.length_cons, List.length_nil] at hle; omega
      exact hmk_triple D.B_pt C G P'.a D.hB_mem hC hG_mem
        hBC_ne hG_ne_B.symm hG_ne_C.symm hBC_nc hBG_nc hCG_nc
        P'.ha (by rw [D.hB_snd]; exact P'.hba_ne) P'.hac_ne.symm (by rw [hGc]; exact P'.hac_ne.symm) hcol_a
    · exfalso
      exact hnc_of_snd hI hG_mem (by rw [hGd]; exact P'.had_ne) (by rw [hGd]; exact P'.had_not) hIG
  · -- Case 2: `n = 8, m = 4`
    have hn8 : Z.card = 8 := by omega
    by_cases hFI : D.F_pt = I
    · -- Subcase 2a: `F = I`
      have hdiff2 : (Z \ S6).card = 2 := by rw [Finset.card_sdiff_of_subset hS6_sub, hn8, hS6_card]
      obtain ⟨G₀, H₀, hGH0_ne, hGH0_eq⟩ := Finset.card_eq_two.mp hdiff2
      have hG0_sdiff : G₀ ∈ Z \ S6 := by rw [hGH0_eq]; simp
      have hH0_sdiff : H₀ ∈ Z \ S6 := by rw [hGH0_eq]; simp
      have hG0_mem : G₀ ∈ Z := (Finset.mem_sdiff.mp hG0_sdiff).1
      have hH0_mem : H₀ ∈ Z := (Finset.mem_sdiff.mp hH0_sdiff).1
      have hG0_not : G₀ ∉ S6 := (Finset.mem_sdiff.mp hG0_sdiff).2
      have hH0_not : H₀ ∉ S6 := (Finset.mem_sdiff.mp hH0_sdiff).2
      have hZ_eq : ∀ z, z ∈ Z ↔ z = A ∨ z = C ∨ z = I ∨ z = D.B_pt ∨ z = D.D_pt ∨ z = D.J_pt ∨ z = G₀ ∨ z = H₀ := by
        intro z; constructor
        · intro hz
          by_cases h6 : z ∈ S6
          · simp only [S6, Finset.mem_insert, Finset.mem_singleton] at h6
            rcases h6 with h | h | h | h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
          · have : z ∈ Z \ S6 := Finset.mem_sdiff.mpr ⟨hz, h6⟩
            rw [hGH0_eq, Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with h | h
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
        · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
          · exact hA
          · exact hC
          · exact hI
          · exact D.hB_mem
          · exact D.hD_mem
          · exact D.hJ_mem
          · exact hG0_mem
          · exact hH0_mem
      have hLC_eq : Z \ {A, C, D.B_pt, D.D_pt, D.J_pt} = {I, G₀, H₀} := by
        ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hz, hnot⟩
          rcases (hZ_eq z).mp hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact (hnot (Or.inl rfl)).elim
          · exact (hnot (Or.inr (Or.inl rfl))).elim
          · exact Or.inl rfl
          · exact (hnot (Or.inr (Or.inr (Or.inl rfl)))).elim
          · exact (hnot (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).elim
          · exact (hnot (Or.inr (Or.inr (Or.inr (Or.inr rfl))))).elim
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        · rintro (rfl | rfl | rfl)
          · refine ⟨hI, ?_⟩
            rintro (h | h | h | h | h)
            · exact hAI_ne h.symm
            · exact P'.hac_ne (congrArg Prod.snd h)
            · exact P'.hba_ne (D.hB_snd.symm.trans (congrArg Prod.snd h).symm)
            · exact P'.had_ne (by rw [← D.hD_snd, ← h])
            · rcases D.hJ_snd with h1 | h1
              · exact P'.hac_ne (by rw [← h1, ← h])
              · exact P'.had_ne (by rw [← h1, ← h])
          · refine ⟨hG0_mem, fun h => hG0_not ?_⟩
            rcases h with h | h | h | h | h <;> rw [h] <;> simp [S6]
          · refine ⟨hH0_mem, fun h => hH0_not ?_⟩
            rcases h with h | h | h | h | h <;> rw [h] <;> simp [S6]
      have hLA_eq : Z \ {A, C, D.B_pt, D.D_pt, D.F_pt} = {D.J_pt, G₀, H₀} := by
        rw [hFI]; ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hz, hnot⟩
          rcases (hZ_eq z).mp hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact (hnot (Or.inl rfl)).elim
          · exact (hnot (Or.inr (Or.inl rfl))).elim
          · exact (hnot (Or.inr (Or.inr (Or.inr (Or.inr rfl))))).elim
          · exact (hnot (Or.inr (Or.inr (Or.inl rfl)))).elim
          · exact (hnot (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).elim
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        · rintro (rfl | rfl | rfl)
          · refine ⟨D.hJ_mem, ?_⟩
            rintro (h | h | h | h | h)
            · rcases D.hJ_snd with h1 | h1
              · exact P'.hac_ne.symm (h1.symm.trans (congrArg Prod.snd h))
              · exact P'.had_ne.symm (h1.symm.trans (congrArg Prod.snd h))
            · exact D.hCJ_ne h.symm
            · rcases D.hJ_snd with h1 | h1
              · exact P'.hbc_ne (D.hB_snd.symm.trans (by rw [← h1, h]))
              · exact P'.hbd_ne (D.hB_snd.symm.trans (by rw [← h1, h]))
            · exact D.hDJ_ne h.symm
            · rcases D.hJ_snd with h1 | h1
              · exact P'.hac_ne.symm (h1.symm.trans (congrArg Prod.snd h))
              · exact P'.had_ne.symm (h1.symm.trans (congrArg Prod.snd h))
          · refine ⟨hG0_mem, fun h => hG0_not ?_⟩
            rcases h with h | h | h | h | h <;> rw [h] <;> simp [S6]
          · refine ⟨hH0_mem, fun h => hH0_not ?_⟩
            rcases h with h | h | h | h | h <;> rw [h] <;> simp [S6]
      have hLC_subZ : ({I, G₀, H₀} : Finset _) ⊆ Z := by rw [← hLC_eq]; exact Finset.sdiff_subset
      have hLA_subZ : ({D.J_pt, G₀, H₀} : Finset _) ⊆ Z := by rw [← hLA_eq]; exact Finset.sdiff_subset
      rw [hLC_eq] at hLC_lit
      rw [hLA_eq] at hLA_lit
      have hG0_ne_I : G₀ ≠ I := fun h => hG0_not (h ▸ by simp [S6])
      have hH0_ne_I : H₀ ≠ I := fun h => hH0_not (h ▸ by simp [S6])
      have hG0_ne_J : G₀ ≠ D.J_pt := fun h => hG0_not (h ▸ by simp [S6])
      have hH0_ne_J : H₀ ≠ D.J_pt := fun h => hH0_not (h ▸ by simp [S6])
      have hLC_c3 : ({I, G₀, H₀} : Finset _).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hG0_ne_I.symm, hH0_ne_I.symm]), Finset.card_pair hGH0_ne]
      have hLA_c3 : ({D.J_pt, G₀, H₀} : Finset _).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hG0_ne_J.symm, hH0_ne_J.symm]), Finset.card_pair hGH0_ne]
      have hLC_lbl := (critical_lit_size_props hdim hK₁ hK₂ hX hS hNoT P' hZ hCrit hLC_subZ hLC_lit).2.1 (by omega)
      have hLA_lbl := (critical_lit_size_props hdim hK₁ hK₂ hX hS hNoT P' hZ hCrit hLA_subZ hLA_lit).2.1 (by omega)
      have hJc : D.J_pt.2 = P'.c := by
        rcases hLA_lbl D.J_pt (by simp) with h | h
        · rcases D.hJ_snd with h1 | h1
          · exact h1
          · exact (P'.had_ne (h.symm.trans h1)).elim
        · exact h
      -- `{G₀.2, H₀.2} = {a, c}` (not both `a`, not both `c`)
      have hGH_diff_lbl : (G₀.2 = P'.a ∧ H₀.2 = P'.c) ∨ (G₀.2 = P'.c ∧ H₀.2 = P'.a) := by
        rcases hLC_lbl G₀ (by simp) with hGa | hGc <;> rcases hLC_lbl H₀ (by simp) with hHa | hHc
        · exfalso
          have hfst := lit_fst_card_le_two hK₁ hK₂ hX hS hNoT (hLC_subZ.trans hZ) hLC_lit
          have h1 : y ≠ G₀.1 := fun h => hG0_ne_I (Prod.ext h.symm hGa)
          have h2 : y ≠ H₀.1 := fun h => hH0_ne_I (Prod.ext h.symm hHa)
          have h3 : G₀.1 ≠ H₀.1 := fun h => hGH0_ne (Prod.ext h (hGa.trans hHa.symm))
          have h3c : (({I, G₀, H₀} : Finset _).image Prod.fst).card = 3 := by
            simp only [Finset.image_insert, Finset.image_singleton, I]
            rw [Finset.card_insert_of_notMem (by simp [h1, h2]), Finset.card_pair h3]
          omega
        · exact Or.inl ⟨hGa, hHc⟩
        · exact Or.inr ⟨hGc, hHa⟩
        · exfalso
          have hfst := lit_fst_card_le_two hK₁ hK₂ hX hS hNoT (hLA_subZ.trans hZ) hLA_lit
          have h1 : D.J_pt.1 ≠ G₀.1 := fun h => hG0_ne_J (Prod.ext h.symm (hGc.trans hJc.symm))
          have h2 : D.J_pt.1 ≠ H₀.1 := fun h => hH0_ne_J (Prod.ext h.symm (hHc.trans hJc.symm))
          have h3 : G₀.1 ≠ H₀.1 := fun h => hGH0_ne (Prod.ext h (hGc.trans hHc.symm))
          have h3c : (({D.J_pt, G₀, H₀} : Finset _).image Prod.fst).card = 3 := by
            simp only [Finset.image_insert, Finset.image_singleton]
            rw [Finset.card_insert_of_notMem (by simp [h1, h2]), Finset.card_pair h3]
          omega
      -- Orient `(G, H)` so `G.2 = a, H.2 = c`
      obtain ⟨G, H, hG_mem, hH_mem, hGa, hHc, hH_not_S6, hZ', hIGH_lit, hJGH_lit⟩ :
          ∃ G H : E₁ × E₂, G ∈ Z ∧ H ∈ Z ∧ G.2 = P'.a ∧ H.2 = P'.c ∧ H ∉ S6 ∧
            (∀ z, z ∈ Z ↔ z = A ∨ z = C ∨ z = I ∨ z = D.B_pt ∨ z = D.D_pt ∨ z = D.J_pt ∨ z = G ∨ z = H) ∧
            IsLitSet (K₁ ×ˢ K₂) (({I, G, H} : Finset _) : Set _) ∧
            IsLitSet (K₁ ×ˢ K₂) (({D.J_pt, G, H} : Finset _) : Set _) := by
        rcases hGH_diff_lbl with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨G₀, H₀, hG0_mem, hH0_mem, h1, h2, hH0_not, hZ_eq, hLC_lit, hLA_lit⟩
        · refine ⟨H₀, G₀, hH0_mem, hG0_mem, h2, h1, hG0_not,
            fun z => by rw [hZ_eq z]; simp only [or_comm (a := z = G₀)], ?_, ?_⟩
          · convert hLC_lit using 2; ext z; simp [or_comm, or_assoc]
          · convert hLA_lit using 2; ext z; simp [or_comm, or_assoc]
      -- Show `G.1 = H.1` (else `I, J, G, H` only use rows `{G.1, H.1}` and labels `{a, c}`, giving 3 lights!)
      have hGH_row : G.1 = H.1 := by
        by_contra hGH_ne_fst
        have hIGH_sub : ({I, G, H} : Finset _) ⊆ X ×ˢ S := fun w hw => hZ (by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl <;> assumption)
        have hJGH_sub : ({D.J_pt, G, H} : Finset _) ⊆ X ×ˢ S := fun w hw => hZ (by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl
          · exact D.hJ_mem
          · exact hG_mem
          · exact hH_mem)
        have hI_in_GH : y = G.1 ∨ y = H.1 := by
          have hle := lit_fst_card_le_two hK₁ hK₂ hX hS hNoT hIGH_sub hIGH_lit
          by_contra hno; push Not at hno
          have h3 : (({I, G, H} : Finset _).image Prod.fst).card = 3 := by
            simp only [Finset.image_insert, Finset.image_singleton, I]
            rw [Finset.card_insert_of_notMem (by simp [hno.1, hno.2]), Finset.card_pair hGH_ne_fst]
          omega
        have hJ_in_GH : D.J_pt.1 = G.1 ∨ D.J_pt.1 = H.1 := by
          have hle := lit_fst_card_le_two hK₁ hK₂ hX hS hNoT hJGH_sub hJGH_lit
          by_contra hno; push Not at hno
          have h3 : (({D.J_pt, G, H} : Finset _).image Prod.fst).card = 3 := by
            simp only [Finset.image_insert, Finset.image_singleton]
            rw [Finset.card_insert_of_notMem (by simp [hno.1, hno.2]), Finset.card_pair hGH_ne_fst]
          omega
        obtain ⟨⟨u₁, hu₁⟩, _⟩ := (isLitSet_prod_iff hK₁ hK₂ hX hS hIGH_sub).mp hIGH_lit
        have hIJGH_lit : IsLitSet (K₁ ×ˢ K₂) (({I, D.J_pt, G, H} : Finset _) : Set _) := by
          have hsub : ({I, D.J_pt, G, H} : Finset _) ⊆ X ×ˢ S := fun w hw => hZ (by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl | rfl | rfl
            · exact hI
            · exact D.hJ_mem
            · exact hG_mem
            · exact hH_mem)
          rw [isLitSet_prod_iff hK₁ hK₂ hX hS hsub]
          constructor
          · refine ⟨u₁, fun r hr => ?_⟩
            simp only [Finset.mem_coe, Finset.image_insert, Finset.image_singleton,
              Finset.mem_insert, Finset.mem_singleton, I] at hr
            have hG1 : Illuminates K₁ u₁ G.1 := hu₁ _ (Finset.mem_image.mpr ⟨G, by simp, rfl⟩)
            have hH1 : Illuminates K₁ u₁ H.1 := hu₁ _ (Finset.mem_image.mpr ⟨H, by simp, rfl⟩)
            rcases hr with rfl | rfl | rfl | rfl
            · rcases hI_in_GH with h | h <;> rw [h] <;> assumption
            · rcases hJ_in_GH with h | h <;> rw [h] <;> assumption
            · exact hG1
            · exact hH1
          · obtain ⟨_, u₂, h1, h2⟩ := P'.hac
            exact ⟨u₂, fun s hs => by
              simp only [Finset.mem_coe, Finset.image_insert, Finset.image_singleton,
                Finset.mem_insert, Finset.mem_singleton, I, hJc, hGa, hHc] at hs
              rcases hs with rfl | rfl | rfl | rfl <;> assumption⟩
        let L : List (Finset (E₁ × E₂)) := [{A, D.B_pt}, {C, D.D_pt}, {I, D.J_pt, G, H}]
        have hle := minLights_le_of_list_lit_cover (B := K₁ ×ˢ K₂) (Z := Z) L
          (fun K hK => by
            simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hK
            rcases hK with rfl | rfl | rfl
            · exact D.hAB_lit
            · exact D.hCD_lit
            · exact hIJGH_lit)
          (fun w hw => by
            rcases (hZ' w).mp hw with h | h | h | h | h | h | h | h <;> rw [h]
            · exact ⟨{A, D.B_pt}, by simp [L], by simp⟩
            · exact ⟨{C, D.D_pt}, by simp [L], by simp⟩
            · exact ⟨{I, D.J_pt, G, H}, by simp [L], by simp⟩
            · exact ⟨{A, D.B_pt}, by simp [L], by simp⟩
            · exact ⟨{C, D.D_pt}, by simp [L], by simp⟩
            · exact ⟨{I, D.J_pt, G, H}, by simp [L], by simp⟩
            · exact ⟨{I, D.J_pt, G, H}, by simp [L], by simp⟩
            · exact ⟨{I, D.J_pt, G, H}, by simp [L], by simp⟩)
        simp only [L, List.length_cons, List.length_nil] at hle; omega
      -- Now `C ≁ H` (else `{A, C, G, H}` is lit, leaving `BI, DJ` = 3 lights!)
      have hCH_nc : ¬ AreCompatible (K₁ ×ˢ K₂) C H := by
        intro hc
        have hfst_c : x = H.1 ∨ AreCompatible K₁ x H.1 :=
          ((areCompatible_prod_iff hK₁ hK₂ (hX (Finset.mem_product.mp (hZ hC)).1)
            (hX (Finset.mem_product.mp (hZ hH_mem)).1)
            (hS (Finset.mem_product.mp (hZ hC)).2)
            (hS (Finset.mem_product.mp (hZ hH_mem)).2) hc.1).mp hc).1
        have hACGH_lit : IsLitSet (K₁ ×ˢ K₂) (({A, C, G, H} : Finset _) : Set _) := by
          have hsub : ({A, C, G, H} : Finset _) ⊆ X ×ˢ S := fun w hw => hZ (by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl | rfl | rfl <;> assumption)
          rw [isLitSet_prod_iff hK₁ hK₂ hX hS hsub]
          constructor
          · rcases hfst_c with hxH | ⟨_, u₁, h1, h2⟩
            · obtain ⟨u₁, hu₁⟩ := isLitSet_singleton_of_frontier hK₁ (hX (Finset.mem_product.mp (hZ hA)).1)
              exact ⟨u₁, fun r hr => by
                simp only [Finset.mem_coe, Finset.image_insert, Finset.image_singleton,
                  Finset.mem_insert, Finset.mem_singleton, A, C, hGH_row, ← hxH] at hr
                rcases hr with h | h | h | h <;> rw [h] <;> exact hu₁ x rfl⟩
            · exact ⟨u₁, fun r hr => by
                simp only [Finset.mem_coe, Finset.image_insert, Finset.image_singleton,
                  Finset.mem_insert, Finset.mem_singleton, A, C, hGH_row] at hr
                rcases hr with rfl | rfl | rfl | rfl <;> assumption⟩
          · obtain ⟨_, u₂, h1, h2⟩ := P'.hac
            exact ⟨u₂, fun s hs => by
              simp only [Finset.mem_coe, Finset.image_insert, Finset.image_singleton,
                Finset.mem_insert, Finset.mem_singleton, A, C, hGa, hHc] at hs
              rcases hs with rfl | rfl | rfl | rfl <;> assumption⟩
        let L : List (Finset (E₁ × E₂)) := [{A, C, G, H}, {D.B_pt, I}, {D.D_pt, D.J_pt}]
        have hle := minLights_le_of_list_lit_cover (B := K₁ ×ˢ K₂) (Z := Z) L
          (fun K hK => by
            simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hK
            rcases hK with rfl | rfl | rfl
            · exact hACGH_lit
            · exact hFI ▸ D.hBF_lit
            · exact D.hDJ_lit)
          (fun w hw => by
            rcases (hZ' w).mp hw with h | h | h | h | h | h | h | h <;> rw [h]
            · exact ⟨{A, C, G, H}, by simp [L], by simp⟩
            · exact ⟨{A, C, G, H}, by simp [L], by simp⟩
            · exact ⟨{D.B_pt, I}, by simp [L], by simp⟩
            · exact ⟨{D.B_pt, I}, by simp [L], by simp⟩
            · exact ⟨{D.D_pt, D.J_pt}, by simp [L], by simp⟩
            · exact ⟨{D.D_pt, D.J_pt}, by simp [L], by simp⟩
            · exact ⟨{A, C, G, H}, by simp [L], by simp⟩
            · exact ⟨{A, C, G, H}, by simp [L], by simp⟩)
        simp only [L, List.length_cons, List.length_nil] at hle; omega
      have hBH_nc : ¬ AreCompatible (K₁ ×ˢ K₂) D.B_pt H :=
        hnc_of_snd D.hB_mem hH_mem (by rw [D.hB_snd, hHc]; exact P'.hbc_ne)
          (by rw [D.hB_snd, hHc]; exact P'.hbc_not)
      have hBH_ne : D.B_pt ≠ H := fun h => hH_not_S6 (h ▸ by simp [S6])
      have hCH_ne : C ≠ H := fun h => hH_not_S6 (h ▸ by simp [S6])
      exact hmk_triple D.B_pt C H P'.a D.hB_mem hC hH_mem
        hBC_ne hBH_ne hCH_ne hBC_nc hBH_nc hCH_nc
        P'.ha (by rw [D.hB_snd]; exact P'.hba_ne) P'.hac_ne.symm (by rw [hHc]; exact P'.hac_ne.symm) hcol_a
    · -- Subcase 2b: `n = 8, m = 4, F ≠ I`
      have hF_not_S6 : D.F_pt ∉ S6 := by
        simp only [S6, A, C, I, Finset.mem_insert, Finset.mem_singleton]
        rintro (h | h | h | h | h | h)
        · exact D.hAF_ne h.symm
        · rcases D.hF_snd with h1 | h1
          · exact P'.hac_ne (h1.symm.trans (congrArg Prod.snd h))
          · exact P'.hbc_ne (h1.symm.trans (congrArg Prod.snd h))
        · exact hFI h
        · exact D.hBF_ne h.symm
        · rcases D.hF_snd with h1 | h1
          · exact P'.had_ne (h1.symm.trans (by rw [← D.hD_snd, h]))
          · exact P'.hbd_ne (h1.symm.trans (by rw [← D.hD_snd, h]))
        · rcases D.hF_snd with h1 | h1 <;> rcases D.hJ_snd with h2 | h2
          · exact P'.hac_ne (h1.symm.trans (by rw [← h2, h]))
          · exact P'.had_ne (h1.symm.trans (by rw [← h2, h]))
          · exact P'.hbc_ne (h1.symm.trans (by rw [← h2, h]))
          · exact P'.hbd_ne (h1.symm.trans (by rw [← h2, h]))
      let S7 := insert D.F_pt S6
      have hS7_sub : S7 ⊆ Z := Finset.insert_subset D.hF_mem hS6_sub
      have hS7_card : S7.card = 7 := by rw [Finset.card_insert_of_notMem hF_not_S6, hS6_card]
      have hdiff1 : (Z \ S7).card = 1 := by rw [Finset.card_sdiff_of_subset hS7_sub, hn8, hS7_card]
      obtain ⟨G, hG_eq⟩ := Finset.card_eq_one.mp hdiff1
      have hG_sdiff : G ∈ Z \ S7 := by rw [hG_eq]; simp
      have hG_mem : G ∈ Z := (Finset.mem_sdiff.mp hG_sdiff).1
      have hG_not_S7 : G ∉ S7 := (Finset.mem_sdiff.mp hG_sdiff).2
      have hZ_eq : ∀ z, z ∈ Z ↔ z = G ∨ z = D.F_pt ∨ z = A ∨ z = C ∨ z = I ∨ z = D.B_pt ∨ z = D.D_pt ∨ z = D.J_pt := by
        intro z; constructor
        · intro hz
          by_cases h7 : z ∈ S7
          · simp only [S7, S6, Finset.mem_insert, Finset.mem_singleton] at h7
            rcases h7 with h | h | h | h | h | h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
          · have : z ∈ Z \ S7 := Finset.mem_sdiff.mpr ⟨hz, h7⟩
            rw [hG_eq, Finset.mem_singleton] at this; exact Or.inl this
        · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
          · exact hG_mem
          · exact D.hF_mem
          · exact hA
          · exact hC
          · exact hI
          · exact D.hB_mem
          · exact D.hD_mem
          · exact D.hJ_mem
      have hG_ne_I : G ≠ I := fun h => hG_not_S7 (h ▸ by simp [S7, S6])
      have hG_ne_F : G ≠ D.F_pt := fun h => hG_not_S7 (h ▸ by simp [S7])
      have hG_ne_J : G ≠ D.J_pt := fun h => hG_not_S7 (h ▸ by simp [S7, S6])
      have hG_ne_B : G ≠ D.B_pt := fun h => hG_not_S7 (h ▸ by simp [S7, S6])
      have hG_ne_D : G ≠ D.D_pt := fun h => hG_not_S7 (h ▸ by simp [S7, S6])
      have hI_ne_J : I ≠ D.J_pt := fun h => by
        rcases D.hJ_snd with h1 | h1
        · exact P'.hac_ne (by rw [← h1, ← h])
        · exact P'.had_ne (by rw [← h1, ← h])
      have hLC_eq : Z \ {A, C, D.B_pt, D.D_pt, D.J_pt} = {I, D.F_pt, G} := by
        ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hz, hnot⟩
          rcases (hZ_eq z).mp hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact Or.inr (Or.inr rfl)
          · exact Or.inr (Or.inl rfl)
          · exact (hnot (Or.inl rfl)).elim
          · exact (hnot (Or.inr (Or.inl rfl))).elim
          · exact Or.inl rfl
          · exact (hnot (Or.inr (Or.inr (Or.inl rfl)))).elim
          · exact (hnot (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).elim
          · exact (hnot (Or.inr (Or.inr (Or.inr (Or.inr rfl))))).elim
        · rintro (rfl | rfl | rfl)
          · refine ⟨hI, ?_⟩
            rintro (h | h | h | h | h)
            · exact hAI_ne h.symm
            · exact P'.hac_ne (congrArg Prod.snd h)
            · exact P'.hba_ne (D.hB_snd.symm.trans (congrArg Prod.snd h).symm)
            · exact P'.had_ne (by rw [← D.hD_snd, ← h])
            · exact hI_ne_J h
          · refine ⟨D.hF_mem, fun h => hF_not_S6 ?_⟩
            rcases h with h | h | h | h | h <;> rw [h] <;> simp [S6]
          · refine ⟨hG_mem, fun h => hG_not_S7 ?_⟩
            rcases h with h | h | h | h | h <;> rw [h] <;> simp [S7, S6]
      have hLA_eq : Z \ {A, C, D.B_pt, D.D_pt, D.F_pt} = {I, D.J_pt, G} := by
        ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hz, hnot⟩
          rcases (hZ_eq z).mp hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact Or.inr (Or.inr rfl)
          · exact (hnot (Or.inr (Or.inr (Or.inr (Or.inr rfl))))).elim
          · exact (hnot (Or.inl rfl)).elim
          · exact (hnot (Or.inr (Or.inl rfl))).elim
          · exact Or.inl rfl
          · exact (hnot (Or.inr (Or.inr (Or.inl rfl)))).elim
          · exact (hnot (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).elim
          · exact Or.inr (Or.inl rfl)
        · rintro (rfl | rfl | rfl)
          · refine ⟨hI, ?_⟩
            rintro (h | h | h | h | h)
            · exact hAI_ne h.symm
            · exact P'.hac_ne (congrArg Prod.snd h)
            · exact P'.hba_ne (D.hB_snd.symm.trans (congrArg Prod.snd h).symm)
            · exact P'.had_ne (by rw [← D.hD_snd, ← h])
            · exact hFI h.symm
          · refine ⟨D.hJ_mem, ?_⟩
            rintro (h | h | h | h | h)
            · rcases D.hJ_snd with h1 | h1
              · exact P'.hac_ne.symm (h1.symm.trans (congrArg Prod.snd h))
              · exact P'.had_ne.symm (h1.symm.trans (congrArg Prod.snd h))
            · exact D.hCJ_ne h.symm
            · rcases D.hJ_snd with h1 | h1
              · exact P'.hbc_ne (D.hB_snd.symm.trans (by rw [← h1, h]))
              · exact P'.hbd_ne (D.hB_snd.symm.trans (by rw [← h1, h]))
            · exact D.hDJ_ne h.symm
            · exact hF_not_S6 (h ▸ by simp [S6])
          · refine ⟨hG_mem, fun h => hG_not_S7 ?_⟩
            rcases h with h | h | h | h | h <;> rw [h] <;> simp [S7, S6]
      have hLC_subZ : ({I, D.F_pt, G} : Finset _) ⊆ Z := by rw [← hLC_eq]; exact Finset.sdiff_subset
      have hLA_subZ : ({I, D.J_pt, G} : Finset _) ⊆ Z := by rw [← hLA_eq]; exact Finset.sdiff_subset
      rw [hLC_eq] at hLC_lit
      rw [hLA_eq] at hLA_lit
      have hLC_c3 : ({I, D.F_pt, G} : Finset _).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [Ne.symm hFI, hG_ne_I.symm]), Finset.card_pair hG_ne_F.symm]
      have hLA_c3 : ({I, D.J_pt, G} : Finset _).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hI_ne_J, hG_ne_I.symm]), Finset.card_pair hG_ne_J.symm]
      have hLC_lbl := (critical_lit_size_props hdim hK₁ hK₂ hX hS hNoT P' hZ hCrit hLC_subZ hLC_lit).2.1 (by omega)
      have hLA_lbl := (critical_lit_size_props hdim hK₁ hK₂ hX hS hNoT P' hZ hCrit hLA_subZ hLA_lit).2.1 (by omega)
      have hFa : D.F_pt.2 = P'.a := by
        rcases hLC_lbl D.F_pt (by simp) with h | h
        · exact h
        · rcases D.hF_snd with h1 | h1
          · exact h1
          · exact (P'.hbc_ne (h1.symm.trans h)).elim
      have hJc : D.J_pt.2 = P'.c := by
        rcases hLA_lbl D.J_pt (by simp) with h | h
        · rcases D.hJ_snd with h1 | h1
          · exact h1
          · exact (P'.had_ne (h.symm.trans h1)).elim
        · exact h
      have hGc : G.2 = P'.c := by
        rcases hLC_lbl G (by simp) with hGa | hGc
        · exfalso
          have hfst := lit_fst_card_le_two hK₁ hK₂ hX hS hNoT (hLC_subZ.trans hZ) hLC_lit
          have h1 : y ≠ D.F_pt.1 := fun h => hFI (Prod.ext h.symm hFa)
          have h2 : y ≠ G.1 := fun h => hG_ne_I (Prod.ext h.symm hGa)
          have h3 : D.F_pt.1 ≠ G.1 := fun h => hG_ne_F (Prod.ext h.symm (hGa.trans hFa.symm))
          have h3c : (({I, D.F_pt, G} : Finset _).image Prod.fst).card = 3 := by
            simp only [Finset.image_insert, Finset.image_singleton, I]
            rw [Finset.card_insert_of_notMem (by simp [h1, h2]), Finset.card_pair h3]
          omega
        · exact hGc
      have hy_JG : y = D.J_pt.1 ∨ y = G.1 := by
        have hfst := lit_fst_card_le_two hK₁ hK₂ hX hS hNoT (hLA_subZ.trans hZ) hLA_lit
        have hJG : D.J_pt.1 ≠ G.1 := fun h => hG_ne_J (Prod.ext h.symm (hGc.trans hJc.symm))
        by_contra hno; push Not at hno
        have h3c : (({I, D.J_pt, G} : Finset _).image Prod.fst).card = 3 := by
          simp only [Finset.image_insert, Finset.image_singleton, I]
          rw [Finset.card_insert_of_notMem (by simp [hno.1, hno.2]), Finset.card_pair hJG]
        omega
      -- `G.1 ≠ y` (else `{A, C, I, G}, {B, F}, {D, J}` = 3 lights!)
      have hJy : D.J_pt.1 = y := by
        rcases hy_JG with hyJ | hyG
        · exact hyJ.symm
        · exfalso
          have hACIG_lit : IsLitSet (K₁ ×ˢ K₂) (({A, C, I, G} : Finset _) : Set _) := by
            have hsub : ({A, C, I, G} : Finset _) ⊆ X ×ˢ S := fun w hw => hZ (by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl | rfl | rfl <;> assumption)
            rw [isLitSet_prod_iff hK₁ hK₂ hX hS hsub]
            constructor
            · obtain ⟨_, u₁, h1, h2⟩ := hxy_c
              exact ⟨u₁, fun r hr => by
                simp only [Finset.mem_coe, Finset.image_insert, Finset.image_singleton,
                  Finset.mem_insert, Finset.mem_singleton, A, C, I, ← hyG] at hr
                rcases hr with rfl | rfl | rfl | rfl <;> assumption⟩
            · obtain ⟨_, u₂, h1, h2⟩ := P'.hac
              exact ⟨u₂, fun s hs => by
                simp only [Finset.mem_coe, Finset.image_insert, Finset.image_singleton,
                  Finset.mem_insert, Finset.mem_singleton, A, C, I, hGc] at hs
                rcases hs with rfl | rfl | rfl | rfl <;> assumption⟩
          let L : List (Finset (E₁ × E₂)) := [{A, C, I, G}, {D.B_pt, D.F_pt}, {D.D_pt, D.J_pt}]
          have hle := minLights_le_of_list_lit_cover (B := K₁ ×ˢ K₂) (Z := Z) L
            (fun K hK => by
              simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hK
              rcases hK with rfl | rfl | rfl
              · exact hACIG_lit
              · exact D.hBF_lit
              · exact D.hDJ_lit)
            (fun w hw => by
              rcases (hZ_eq w).mp hw with h | h | h | h | h | h | h | h <;> rw [h]
              · exact ⟨{A, C, I, G}, by simp [L], by simp⟩
              · exact ⟨{D.B_pt, D.F_pt}, by simp [L], by simp⟩
              · exact ⟨{A, C, I, G}, by simp [L], by simp⟩
              · exact ⟨{A, C, I, G}, by simp [L], by simp⟩
              · exact ⟨{A, C, I, G}, by simp [L], by simp⟩
              · exact ⟨{D.B_pt, D.F_pt}, by simp [L], by simp⟩
              · exact ⟨{D.D_pt, D.J_pt}, by simp [L], by simp⟩
              · exact ⟨{D.D_pt, D.J_pt}, by simp [L], by simp⟩)
          simp only [L, List.length_cons, List.length_nil] at hle; omega
      -- Now `D ≁ G` (else `{A, C, I, J}, {B, F}, {D, G}` = 3 lights!)
      have hDG_nc : ¬ AreCompatible (K₁ ×ˢ K₂) D.D_pt G := by
        intro hc
        have hACIJ_lit : IsLitSet (K₁ ×ˢ K₂) (({A, C, I, D.J_pt} : Finset _) : Set _) := by
          have hsub : ({A, C, I, D.J_pt} : Finset _) ⊆ X ×ˢ S := fun w hw => hZ (by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl | rfl | rfl
            · exact hA
            · exact hC
            · exact hI
            · exact D.hJ_mem)
          rw [isLitSet_prod_iff hK₁ hK₂ hX hS hsub]
          constructor
          · obtain ⟨_, u₁, h1, h2⟩ := hxy_c
            exact ⟨u₁, fun r hr => by
              simp only [Finset.mem_coe, Finset.image_insert, Finset.image_singleton,
                Finset.mem_insert, Finset.mem_singleton, A, C, I, hJy] at hr
              rcases hr with rfl | rfl | rfl | rfl <;> assumption⟩
          · obtain ⟨_, u₂, h1, h2⟩ := P'.hac
            exact ⟨u₂, fun s hs => by
              simp only [Finset.mem_coe, Finset.image_insert, Finset.image_singleton,
                Finset.mem_insert, Finset.mem_singleton, A, C, I, hJc] at hs
              rcases hs with rfl | rfl | rfl | rfl <;> assumption⟩
        let L : List (Finset (E₁ × E₂)) := [{A, C, I, D.J_pt}, {D.B_pt, D.F_pt}, {D.D_pt, G}]
        have hle := minLights_le_of_list_lit_cover (B := K₁ ×ˢ K₂) (Z := Z) L
          (fun K hK => by
            simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hK
            rcases hK with rfl | rfl | rfl
            · exact hACIJ_lit
            · exact D.hBF_lit
            · exact isLitSet_pair_of_compat hc)
          (fun w hw => by
            rcases (hZ_eq w).mp hw with h | h | h | h | h | h | h | h <;> rw [h]
            · exact ⟨{D.D_pt, G}, by simp [L], by simp⟩
            · exact ⟨{D.B_pt, D.F_pt}, by simp [L], by simp⟩
            · exact ⟨{A, C, I, D.J_pt}, by simp [L], by simp⟩
            · exact ⟨{A, C, I, D.J_pt}, by simp [L], by simp⟩
            · exact ⟨{A, C, I, D.J_pt}, by simp [L], by simp⟩
            · exact ⟨{D.B_pt, D.F_pt}, by simp [L], by simp⟩
            · exact ⟨{D.D_pt, G}, by simp [L], by simp⟩
            · exact ⟨{A, C, I, D.J_pt}, by simp [L], by simp⟩)
        simp only [L, List.length_cons, List.length_nil] at hle; omega
      have hBG_nc : ¬ AreCompatible (K₁ ×ˢ K₂) D.B_pt G :=
        hnc_of_snd D.hB_mem hG_mem (by rw [D.hB_snd, hGc]; exact P'.hbc_ne)
          (by rw [D.hB_snd, hGc]; exact P'.hbc_not)
      exact hmk_triple D.B_pt D.D_pt G P'.a D.hB_mem D.hD_mem hG_mem
        hBD_ne hG_ne_B.symm hG_ne_D.symm hBD_nc hBG_nc hDG_nc
        P'.ha (by rw [D.hB_snd]; exact P'.hba_ne) (by rw [D.hD_snd]; exact P'.had_ne.symm)
        (by rw [hGc]; exact P'.hac_ne.symm) hcol_a

/-- Component strict measure gap for a critical `P_4`-component with a lit triple and `m ≤ 4 ∨ n ≤ 8`. -/
private theorem component_gap_of_critical
    {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    {K₁ : Set (Fin d₁ → ℝ)} (hK₁ : IsConvexBody K₁)
    {K₂ : Set (Fin d₂ → ℝ)} (hK₂ : IsConvexBody K₂)
    {X : Finset (Fin d₁ → ℝ)} (hX : (X : Set (Fin d₁ → ℝ)) ⊆ frontier K₁)
    (hNoT : NoLitTriple K₁ (X : Set (Fin d₁ → ℝ)))
    {S : Finset (Fin d₂ → ℝ)} (hS : (S : Set (Fin d₂ → ℝ)) ⊆ frontier K₂)
    (P : P4Data K₂ S)
    {Z : Finset ((Fin d₁ → ℝ) × (Fin d₂ → ℝ))} (hZ : Z ⊆ X ×ˢ S)
    (hCrit : IsCritical (K₁ ×ˢ K₂) Z)
    (hNoIso : ∀ h ∈ Z, ∃ z ∈ Z, AreCompatible (K₁ ×ˢ K₂) h z)
    (hTriple : ¬ NoLitTriple (K₁ ×ˢ K₂) (Z : Set _))
    (hSmall : minLights (K₁ ×ˢ K₂) (Z : Set _) ≤ 4 ∨ Z.card ≤ 8) :
    ∃ γ : ℝ, 0 < γ ∧
      ∀ μ : Measure ((Fin d₁ → ℝ) × (Fin d₂ → ℝ)), IsProbabilityMeasure μ →
        μ (interior (K₁ ×ˢ K₂)) = 1 →
        (minLights (K₁ ×ˢ K₂) (Z : Set _) : ℝ) + γ ≤ translateEnvelope μ (Z : Set _) := by
  have hdim : 1 ≤ Module.finrank ℝ ((Fin d₁ → ℝ) × (Fin d₂ → ℝ)) := by
    simp [Module.finrank_prod]; omega
  have hB := hK₁.prod hK₂
  have hZ_fr := subset_frontier_prod hK₁ hK₂ hX hS hZ
  obtain ⟨hm4, Q, s, hQZ, hQ3, hQnc, hsS, hQav, p₁, hp₁Z, p₂, hp₂Z, hp12, hp₁s, hp₂s⟩ :=
    component_antipodal_triple_of_critical hdim hK₁ hK₂ hX hS hNoT P hZ hCrit hNoIso hTriple hSmall
  obtain ⟨ℓs, hℓs⟩ := P.exposed_linear hK₂ hS hsS
  let ℓ : ((Fin d₁ → ℝ) × (Fin d₂ → ℝ)) →ₗ[ℝ] ℝ :=
    ℓs.toLinearMap.comp (LinearMap.snd ℝ (Fin d₁ → ℝ) (Fin d₂ → ℝ))
  have hQlt : Q.card < minLights (K₁ ×ˢ K₂) (Z : Set _) := by omega
  have hpart2 := (MeasurePass.theorem_16_2_general hdim hB hZ_fr hQZ hQlt).2
  obtain ⟨γ, hγ, hbound⟩ := hpart2 ⟨ℓ, p₁, hp₁Z, p₂, hp₂Z, hp12,
    fun y hy => by
      change ℓs y.2 ≤ ℓs p₁.2
      rw [hp₁s]
      by_cases hys : y.2 = s
      · rw [hys]
      · exact (hℓs y.2 (Finset.mem_product.mp (hZ hy)).2 hys).le,
    by change ℓs p₂.2 = ℓs p₁.2; rw [hp₁s, hp₂s],
    fun q hq => by
      change ℓs q.2 < ℓs p₁.2
      rw [hp₁s]
      exact hℓs q.2 (Finset.mem_product.mp (hZ (hQZ hq))).2 (hQav q hq)⟩
  have hQ_fr : (Q : Set _) ⊆ frontier (K₁ ×ˢ K₂) := (Finset.coe_subset.mpr hQZ).trans hZ_fr
  have hQant : ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → AreAntipodal (K₁ ×ˢ K₂) u v := fun u hu v hv huv =>
    (not_areCompatible_iff_areAntipodal hB (hQ_fr hu) (hQ_fr hv) huv).mp (hQnc u hu v hv)
  refine ⟨γ, hγ, fun μ hprob hμ => ?_⟩
  have hVQ : translateEnvelope μ (Q : Set _) = (Q.card : ℝ) :=
    translateEnvelope_eq_card_of_pairwise_antipodal hB (hQ_fr.trans hB.frontier_subset) hQant μ hμ
  have h1 := hbound μ hprob hμ
  rw [hVQ, hQ3] at h1
  rw [hm4]
  push_cast at h1 ⊢
  linarith

/-- Additivity of `minLights` across pairwise incompatible disjoint finsets. -/
private theorem minLights_biUnion_of_pairwise_incompatible {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [DecidableEq E]
    (hdim : 1 ≤ Module.finrank ℝ E) {B : Set E} (hB : IsConvexBody B)
    {ι : Type*} [Fintype ι] (f : ι → Finset E)
    (hf : ∀ i, (f i : Set E) ⊆ frontier B)
    (hnc : ∀ i j, i ≠ j → ∀ x ∈ f i, ∀ y ∈ f j, x ≠ y ∧ ¬ AreCompatible B x y) :
    minLights B ((Finset.univ.biUnion f : Finset E) : Set E) =
      ∑ i : ι, minLights B (f i : Set E) := by
  apply le_antisymm
  · have hch : ∀ i : ι, ∃ U : Finset E, U.card = minLights B (f i : Set E) ∧
        IlluminatesSet B U (f i : Set E) := fun i =>
      exists_minLights_attained hdim hB ((hf i).trans hB.frontier_subset)
    choose U hUcard hUill using hch
    have hcov : IlluminatesSet B (Finset.univ.biUnion U) ((Finset.univ.biUnion f : Finset E) : Set E) := by
      intro x hx
      rw [Finset.mem_coe, Finset.mem_biUnion] at hx
      obtain ⟨i, _, hxi⟩ := hx
      obtain ⟨u, huUi, hux⟩ := hUill i x hxi
      exact ⟨u, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, huUi⟩, hux⟩
    calc minLights B ((Finset.univ.biUnion f : Finset E) : Set E)
        ≤ (Finset.univ.biUnion U).card := minLights_le_of_illuminatesSet hcov
      _ ≤ ∑ i : ι, (U i).card := Finset.card_biUnion_le
      _ = ∑ i : ι, minLights B (f i : Set E) := Finset.sum_congr rfl fun i _ => hUcard i
  · have hsub : ((Finset.univ.biUnion f : Finset E) : Set E) ⊆ B := by
      intro x hx; rw [Finset.mem_coe, Finset.mem_biUnion] at hx
      obtain ⟨i, _, hxi⟩ := hx; exact hB.frontier_subset (hf i hxi)
    obtain ⟨U, hUcard, hUill⟩ := exists_minLights_attained hdim hB hsub
    let Ui (i : ι) : Finset E := U.filter (fun u => ∃ x ∈ f i, Illuminates B u x)
    have hUi_ill : ∀ i, IlluminatesSet B (Ui i) (f i : Set E) := by
      intro i x hx
      obtain ⟨u, huU, hux⟩ := hUill x (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩))
      exact ⟨u, Finset.mem_filter.mpr ⟨huU, x, hx, hux⟩, hux⟩
    have hdisj : Set.PairwiseDisjoint (Set.univ : Set ι) Ui := by
      intro i _ j _ hij
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro u hui huj
      obtain ⟨_, x, hxi, hux⟩ := Finset.mem_filter.mp hui
      obtain ⟨_, y, hyj, huy⟩ := Finset.mem_filter.mp huj
      obtain ⟨hxy, hnot⟩ := hnc i j hij x hxi y hyj
      exact hnot ⟨hxy, u, hux, huy⟩
    calc ∑ i : ι, minLights B (f i : Set E)
        ≤ ∑ i : ι, (Ui i).card := Finset.sum_le_sum fun i _ => minLights_le_of_illuminatesSet (hUi_ill i)
      _ = (Finset.univ.biUnion Ui).card :=
          (Finset.card_biUnion (fun i _ j _ h => hdisj (Set.mem_univ i) (Set.mem_univ j) h)).symm
      _ ≤ U.card := Finset.card_le_card (Finset.biUnion_subset.mpr fun i _ => Finset.filter_subset _ _)
      _ = minLights B ((Finset.univ.biUnion f : Finset E) : Set E) := hUcard

/-- Superadditivity of `translateEnvelope` across pairwise incompatible disjoint finsets. -/
private theorem translateEnvelope_sum_le_biUnion_of_pairwise_incompatible {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [DecidableEq E]
    {B : Set E} (hB : IsConvexBody B)
    {ι : Type*} [Fintype ι] (f : ι → Finset E)
    (hf : ∀ i, (f i : Set E) ⊆ frontier B)
    (hnc : ∀ i j, i ≠ j → ∀ x ∈ f i, ∀ y ∈ f j, x ≠ y ∧ ¬ AreCompatible B x y)
    (μ : Measure E) [IsProbabilityMeasure μ] (hμ : μ (interior B) = 1) :
    ∑ i : ι, translateEnvelope μ (f i : Set E) ≤
      translateEnvelope μ ((Finset.univ.biUnion f : Finset E) : Set E) := by
  let S_of (Z : Finset E) : Set ℝ≥0∞ :=
    {r : ℝ≥0∞ | ∃ ν : Measure E, (∀ x ∈ (Z : Set E), translateMeasure μ x ≤ ν) ∧ ν Set.univ = r}
  let all := Finset.univ.biUnion f
  have hU_open : ∀ i : ι, IsOpen (⋃ x ∈ f i, (fun t => t + x) '' interior B) := fun i =>
    isOpen_biUnion fun x _ => (Homeomorph.addRight x).isOpenMap _ isOpen_interior
  have hU_disj : Set.PairwiseDisjoint (Set.univ : Set ι)
      (fun i => ⋃ x ∈ f i, (fun t => t + x) '' interior B) := by
    intro i _ j _ hij
    dsimp only [Function.onFun]; rw [Set.disjoint_left]
    intro z hzi hzj
    obtain ⟨x, hxi, t₁, ht₁, h1⟩ := Set.mem_iUnion₂.mp hzi
    obtain ⟨y, hyj, t₂, ht₂, h2⟩ := Set.mem_iUnion₂.mp hzj
    obtain ⟨hxy, hnot⟩ := hnc i j hij x hxi y hyj
    exact hnot ((areCompatible_iff_inter_interior_nonempty hB
      (hB.frontier_subset (hf i hxi)) (hB.frontier_subset (hf j hyj)) hxy).mpr
      ⟨z, ⟨t₁, ht₁, h1⟩, ⟨t₂, ht₂, h2⟩⟩)
  have h_enn : ∑ i : ι, sInf (S_of (f i)) ≤ sInf (S_of all) := by
    refine le_sInf ?_
    rintro r ⟨ν, hν, rfl⟩
    let U (i : ι) : Set E := ⋃ x ∈ f i, (fun t => t + x) '' interior B
    have hle_i : ∀ i : ι, sInf (S_of (f i)) ≤ ν (U i) := by
      intro i
      refine sInf_le ⟨ν.restrict (U i), fun x hx => ?_, ?_⟩
      · refine Measure.le_iff.mpr fun A hA => ?_
        have hcont : Continuous (fun t : E => t + x) := continuous_id.add continuous_const
        have hμcompl : μ (interior B)ᶜ = 0 :=
          (prob_compl_eq_zero_iff isOpen_interior.measurableSet).mpr hμ
        have htr_eq : translateMeasure μ x A = translateMeasure μ x (A ∩ (fun t => t + x) '' interior B) := by
          have hopen_img : IsOpen ((fun t => t + x) '' interior B) :=
            (Homeomorph.addRight x).isOpenMap _ isOpen_interior
          rw [translateMeasure, Measure.map_apply hcont.measurable hA,
            Measure.map_apply hcont.measurable (hA.inter hopen_img.measurableSet)]
          have hpre : (fun t => t + x) ⁻¹' (A ∩ (fun t => t + x) '' interior B) =
              (fun t => t + x) ⁻¹' A ∩ interior B := by
            ext t; simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_image]
            constructor
            · rintro ⟨h1, t', ht', hteq⟩; exact ⟨h1, add_right_cancel hteq ▸ ht'⟩
            · rintro ⟨h1, ht⟩; exact ⟨h1, t, ht, rfl⟩
          rw [hpre]
          have hdiff : μ (((fun t => t + x) ⁻¹' A) \ interior B) = 0 :=
            measure_mono_null (fun t ht => ht.2) hμcompl
          conv_lhs => rw [← Set.inter_union_sdiff ((fun t => t + x) ⁻¹' A) (interior B)]
          rw [measure_union (Set.disjoint_sdiff_right.mono_left Set.inter_subset_right)
            ((hA.preimage hcont.measurable).diff isOpen_interior.measurableSet), hdiff, add_zero]
        have hsubU : A ∩ (fun t => t + x) '' interior B ⊆ A ∩ U i :=
          Set.inter_subset_inter_right A (Set.subset_biUnion_of_mem (u := fun y => (fun t => t + y) '' interior B) hx)
        rw [htr_eq, Measure.restrict_apply hA]
        exact (measure_mono hsubU).trans
          (hν x (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩)) (A ∩ U i))
      · rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    calc ∑ i : ι, sInf (S_of (f i)) ≤ ∑ i : ι, ν (U i) := Finset.sum_le_sum fun i _ => hle_i i
      _ = ν (⋃ i ∈ (Finset.univ : Finset ι), U i) :=
          (measure_biUnion_finset (fun i _ j _ h => hU_disj (Set.mem_univ i) (Set.mem_univ j) h)
            (fun i _ => (hU_open i).measurableSet)).symm
      _ ≤ ν Set.univ := measure_mono (Set.subset_univ _)
  have hfin_all : sInf (S_of all) ≠ ⊤ := by
    let ν₀ : Measure E := ∑ x ∈ all, translateMeasure μ x
    have hmem : ν₀ Set.univ ∈ S_of all := by
      refine ⟨ν₀, fun x hx => Measure.le_iff'.mpr fun s => ?_, rfl⟩
      have happ : ν₀ s = ∑ y ∈ all, translateMeasure μ y s := by
        dsimp [ν₀]
        induction all using Finset.induction_on with
        | empty => simp
        | @insert a t ha ih => simp [Finset.sum_insert ha, ih]
      rw [happ]
      exact Finset.single_le_sum (f := fun y => translateMeasure μ y s) (fun _ _ => bot_le) hx
    have hν₀_lt : ν₀ Set.univ < ⊤ := by
      have happ : ν₀ Set.univ = ∑ y ∈ all, translateMeasure μ y Set.univ := by
        dsimp [ν₀]
        induction all using Finset.induction_on with
        | empty => simp
        | @insert a t ha ih => simp [Finset.sum_insert ha, ih]
      rw [happ]
      exact ENNReal.sum_lt_top.mpr fun y _ => (Measure.isFiniteMeasure_map μ _).measure_univ_lt_top
    exact ne_top_of_le_ne_top hν₀_lt.ne (sInf_le hmem)
  have hfin_i : ∀ i ∈ (Finset.univ : Finset ι), sInf (S_of (f i)) ≠ ⊤ := fun i hi =>
    ne_top_of_le_ne_top hfin_all
      ((Finset.single_le_sum (f := fun j => sInf (S_of (f j))) (fun _ _ => bot_le) hi).trans h_enn)
  unfold translateEnvelope
  rw [← ENNReal.toReal_sum hfin_i]
  exact ENNReal.toReal_mono hfin_all h_enn

end ComponentGapAndTheorem18

/-- **Theorem 1.8 (`\label{N-comparison}`):** Full proof. -/
theorem theorem_1_8_proof :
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
      SatisfiesMeasureComparison (K₁ ×ˢ K₂) Y) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part (1): direct call to `lemma_N_reduction`
    intro d hd B hB Y hY hRed
    exact lemma_N_reduction (by simp; omega) hB hY hRed
  · -- Part (2): `IsLaminarMaxLit` implies `HasReduction` by Theorem 1.7, then `lemma_N_reduction`
    intro d₁ d₂ hd₁ hd₂ K₁ hK₁ K₂ hK₂ X hX hNoT S hS hLam Y hY
    have hRed : HasReduction (K₁ ×ˢ K₂) Y :=
      (DeletionClass.theorem_1_7_proof hd₂ hK₂ hS).1.mp hLam d₁ hd₁ K₁ hK₁ X hX hNoT Y hY
    have hdim : 1 ≤ Module.finrank ℝ ((Fin d₁ → ℝ) × (Fin d₂ → ℝ)) := by
      simp [Module.finrank_prod]; omega
    exact lemma_N_reduction hdim (hK₁.prod hK₂) (subset_frontier_prod hK₁ hK₂ hX hS hY) hRed
  · -- Part (3): `P_4` with `m(Y) ≤ 4 ∨ Y.card ≤ 8`
    intro d₁ d₂ hd₁ hd₂ K₁ hK₁ K₂ hK₂ X hX hNoT S hS hP4 Y hY hSmall
    let E := (Fin d₁ → ℝ) × (Fin d₂ → ℝ)
    let B : Set E := K₁ ×ˢ K₂
    have hB : IsConvexBody B := hK₁.prod hK₂
    have hdim : 1 ≤ Module.finrank ℝ E := by simp [E, Module.finrank_prod]; omega
    have hY_fr : (Y : Set E) ⊆ frontier B := subset_frontier_prod hK₁ hK₂ hX hS hY
    let P := P4Data.of_isFourVertexPath hP4
    -- Restrict to extreme points of `conv Y`, then to a critical subset `Y₀` preserving `m`
    let Y_ext : Finset E := Y.filter (fun y => y ∈ (convexHull ℝ (Y : Set E)).extremePoints ℝ)
    have hYext_sub : Y_ext ⊆ Y := Finset.filter_subset _ _
    have hYext_m : minLights B (Y_ext : Set E) = minLights B (Y : Set E) :=
      minLights_eq_of_subset_convexHull hdim hB hYext_sub (hY_fr.trans hB.frontier_subset)
        (convexHull_filter_extremePoints Y)
    obtain ⟨Y₀, hY₀_ext, hY₀_m', hY₀_crit⟩ := exists_critical_subset hdim hB
      ((Finset.coe_subset.mpr hYext_sub).trans hY_fr)
    have hY₀_sub : Y₀ ⊆ Y := hY₀_ext.trans hYext_sub
    have hY₀_m : minLights B (Y₀ : Set E) = minLights B (Y : Set E) := hY₀_m'.trans hYext_m
    have hY₀_fr : (Y₀ : Set E) ⊆ frontier B := (Finset.coe_subset.mpr hY₀_sub).trans hY_fr
    -- If `Y₀` has no compatible pair, it witnesses `HasReduction B Y`!
    by_cases hY₀_compat : ∃ x ∈ Y₀, ∃ y ∈ Y₀, AreCompatible B x y
    · -- `Y₀` has a compatible pair: prove strict uniform gap `m(Y₀) + δ ≤ V_μ(Y₀)` directly!
      suffices hgap : ∃ δ : ℝ, 0 < δ ∧ ∀ μ : Measure E, IsProbabilityMeasure μ → μ (interior B) = 1 →
          (minLights B (Y₀ : Set E) : ℝ) + δ ≤ translateEnvelope μ (Y₀ : Set E) by
        obtain ⟨δ, hδ, hbound⟩ := hgap
        refine ⟨fun μ hprob hμ => ?_, fun _ => ⟨δ, hδ, fun μ hprob hμ => ?_⟩⟩
        · have h1 := hbound μ hprob hμ
          have h2 := translateEnvelope_mono μ (Finset.coe_subset.mpr hY₀_sub) Y.finite_toSet
          rw [← hY₀_m]; linarith
        · have h1 := hbound μ hprob hμ
          have h2 := translateEnvelope_mono μ (Finset.coe_subset.mpr hY₀_sub) Y.finite_toSet
          rw [← hY₀_m]; linarith
      -- Decompose `Y₀` into connected components of `G = compatGraph B Y₀`
      let G := compatGraph B Y₀
      let comp (c : G.ConnectedComponent) : Finset E :=
        Y₀.filter (fun y => ∃ hy : y ∈ Y₀, G.connectedComponentMk ⟨y, hy⟩ = c)
      have hcomp_sub : ∀ c, comp c ⊆ Y₀ := fun _ => Finset.filter_subset _ _
      have hcomp_fr : ∀ c, (comp c : Set E) ⊆ frontier B := fun c =>
        (Finset.coe_subset.mpr (hcomp_sub c)).trans hY₀_fr
      have hcomp_union : Finset.univ.biUnion comp = Y₀ := by
        ext y; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, comp, Finset.mem_filter]
        exact ⟨fun ⟨_, hy, _, _⟩ => hy, fun hy => ⟨G.connectedComponentMk ⟨y, hy⟩, hy, hy, rfl⟩⟩
      have hcomp_nc : ∀ c₁ c₂, c₁ ≠ c₂ → ∀ x ∈ comp c₁, ∀ y ∈ comp c₂, x ≠ y ∧ ¬ AreCompatible B x y := by
        intro c₁ c₂ hne x hx y hy
        obtain ⟨hx0, _, hcx⟩ := Finset.mem_filter.mp hx
        obtain ⟨hy0, _, hcy⟩ := Finset.mem_filter.mp hy
        refine ⟨fun hxy => hne (by rw [← hcx, ← hcy]; congr 1; exact Subtype.ext hxy), fun hc => ?_⟩
        exact hne (hcx.symm.trans ((SimpleGraph.ConnectedComponent.eq.mpr
          (show G.Adj ⟨x, hx0⟩ ⟨y, hy0⟩ from hc).reachable).trans hcy))
      have hm_add : minLights B (Y₀ : Set E) = ∑ c : G.ConnectedComponent, minLights B (comp c : Set E) := by
        have h1 := minLights_biUnion_of_pairwise_incompatible hdim hB comp hcomp_fr hcomp_nc
        rwa [hcomp_union] at h1
      -- Every component is critical
      have hcomp_crit : ∀ c, IsCritical B (comp c) := by
        intro c e he
        have he0 : e ∈ Y₀ := hcomp_sub c he
        let f' : G.ConnectedComponent → Finset E := Function.update comp c ((comp c).erase e)
        have hf'_union : Finset.univ.biUnion f' = Y₀.erase e := by
          ext z; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_erase]
          constructor
          · rintro ⟨c', hzc'⟩
            by_cases hc' : c' = c
            · subst hc'; simp only [f', Function.update_self, Finset.mem_erase] at hzc'
              exact ⟨hzc'.1, hcomp_sub c' hzc'.2⟩
            · simp only [f', Function.update_of_ne hc'] at hzc'
              exact ⟨fun h => (hcomp_nc c' c hc' z hzc' e he).1 h, hcomp_sub c' hzc'⟩
          · rintro ⟨hze, hz0⟩
            let c' := G.connectedComponentMk ⟨z, hz0⟩
            have hzc' : z ∈ comp c' := Finset.mem_filter.mpr ⟨hz0, hz0, rfl⟩
            refine ⟨c', ?_⟩
            by_cases hc' : c' = c
            · subst hc'; simp only [f', Function.update_self]; exact Finset.mem_erase.mpr ⟨hze, hzc'⟩
            · simp only [f', Function.update_of_ne hc']; exact hzc'
        have hf'_fr : ∀ c', (f' c' : Set E) ⊆ frontier B := fun c' => by
          by_cases hc' : c' = c
          · subst hc'; simp only [f', Function.update_self]
            exact (Finset.coe_subset.mpr (Finset.erase_subset e _)).trans (hcomp_fr c')
          · simp only [f', Function.update_of_ne hc']; exact hcomp_fr c'
        have hf'_nc : ∀ c₁ c₂, c₁ ≠ c₂ → ∀ x ∈ f' c₁, ∀ y ∈ f' c₂, x ≠ y ∧ ¬ AreCompatible B x y := by
          intro c₁ c₂ hne x hx y hy
          have hx' : x ∈ comp c₁ := by
            by_cases h1 : c₁ = c
            · subst h1; simp only [f', Function.update_self] at hx; exact Finset.mem_of_mem_erase hx
            · simp only [f', Function.update_of_ne h1] at hx; exact hx
          have hy' : y ∈ comp c₂ := by
            by_cases h2 : c₂ = c
            · subst h2; simp only [f', Function.update_self] at hy; exact Finset.mem_of_mem_erase hy
            · simp only [f', Function.update_of_ne h2] at hy; exact hy
          exact hcomp_nc c₁ c₂ hne x hx' y hy'
        have hm_er : minLights B ((Y₀.erase e : Finset E) : Set E) =
            ∑ c' : G.ConnectedComponent, minLights B (f' c' : Set E) := by
          rw [← hf'_union]
          exact minLights_biUnion_of_pairwise_incompatible hdim hB f' hf'_fr hf'_nc
        have hlt_tot := hY₀_crit e he0
        rw [hm_er, hm_add] at hlt_tot
        rw [← Finset.add_sum_erase Finset.univ (fun c' => minLights B (f' c' : Set E)) (Finset.mem_univ c),
          ← Finset.add_sum_erase Finset.univ (fun c' => minLights B (comp c' : Set E)) (Finset.mem_univ c)] at hlt_tot
        have hrest_eq : ∑ c' ∈ Finset.univ.erase c, minLights B (f' c' : Set E) =
            ∑ c' ∈ Finset.univ.erase c, minLights B (comp c' : Set E) :=
          Finset.sum_congr rfl fun c' hc' => by
            simp only [f', Function.update_of_ne (Finset.ne_of_mem_erase hc')]
        rw [hrest_eq] at hlt_tot
        simp only [f', Function.update_self] at hlt_tot
        omega
      -- Every component is in convex position
      have hcomp_convpos : ∀ c, (comp c : Set E) ⊆ (convexHull ℝ (comp c : Set E)).extremePoints ℝ := by
        intro c y hy
        have hy_ext : y ∈ (convexHull ℝ (Y : Set E)).extremePoints ℝ :=
          (Finset.mem_filter.mp (hY₀_ext (hcomp_sub c hy))).2
        refine ⟨subset_convexHull ℝ _ hy, fun a ha b hb hseg => ?_⟩
        have hsub_hull : convexHull ℝ (comp c : Set E) ⊆ convexHull ℝ (Y : Set E) :=
          convexHull_mono (Finset.coe_subset.mpr ((hcomp_sub c).trans hY₀_sub))
        exact hy_ext.2 (hsub_hull ha) (hsub_hull hb) hseg
      -- Every component `c` has `m(comp c) ≤ V_μ(comp c)`, and if it has a compatible pair then
      -- it has a uniform strict gap `δ_c > 0`!
      have hcomp_noiso : ∀ c, (∃ u ∈ comp c, ∃ v ∈ comp c, AreCompatible B u v) →
          ∀ h ∈ comp c, ∃ z ∈ comp c, AreCompatible B h z := by
        intro c ⟨u, hu, v, hv, huv⟩ h hh
        obtain ⟨hh0, _, hch⟩ := Finset.mem_filter.mp hh
        -- Pick an element `a ∈ comp c` with `a ≠ h`
        have hex_ne : ∃ a ∈ comp c, a ≠ h := by
          by_cases huh : u = h
          · exact ⟨v, hv, fun hvh => huv.1 (huh.trans hvh.symm)⟩
          · exact ⟨u, hu, huh⟩
        obtain ⟨a, ha, hah⟩ := hex_ne
        obtain ⟨ha0, _, hca⟩ := Finset.mem_filter.mp ha
        have hreach : G.Reachable ⟨h, hh0⟩ ⟨a, ha0⟩ :=
          SimpleGraph.ConnectedComponent.eq.mp (hch.trans hca.symm)
        obtain ⟨w⟩ := hreach
        cases w with
        | nil => exact (hah rfl).elim
        | @cons _ z _ hadj _ =>
          have hz_c : z.1 ∈ comp c := Finset.mem_filter.mpr
            ⟨z.2, z.2, (SimpleGraph.ConnectedComponent.eq.mpr hadj.symm.reachable).trans hch⟩
          exact ⟨z.1, hz_c, hadj⟩
      have hcomp_bound : ∀ c,
          (∀ μ : Measure E, IsProbabilityMeasure μ → μ (interior B) = 1 →
            (minLights B (comp c : Set E) : ℝ) ≤ translateEnvelope μ (comp c : Set E)) ∧
          ((∃ u ∈ comp c, ∃ v ∈ comp c, AreCompatible B u v) →
            ∃ γ : ℝ, 0 < γ ∧ ∀ μ : Measure E, IsProbabilityMeasure μ → μ (interior B) = 1 →
              (minLights B (comp c : Set E) : ℝ) + γ ≤ translateEnvelope μ (comp c : Set E)) := by
        intro c
        by_cases hnt : NoLitTriple B (comp c : Set E)
        · refine ⟨fun μ hprob hμ => FiniteCount.envelope_ge_minLights hdim hB (hcomp_fr c) hnt μ hμ,
            fun hcompat => UniformGap.uniform_measure_gap_convex_position
              hdim hB (hcomp_fr c) (hcomp_convpos c) hnt hcompat⟩
        · have hcompat : ∃ u ∈ comp c, ∃ v ∈ comp c, AreCompatible B u v := by
            unfold NoLitTriple at hnt; push Not at hnt
            obtain ⟨u, a, ha, b, hb, _, _, hua, hub, _, hab, _, _⟩ := hnt
            exact ⟨a, ha, b, hb, hab, u, hua, hub⟩
          have hc_small : minLights B (comp c : Set E) ≤ 4 ∨ (comp c).card ≤ 8 := by
            rcases hSmall with hle4 | hn8
            · left
              change minLights B (Y : Set E) ≤ 4 at hle4
              have h1 : minLights B (comp c : Set E) ≤ minLights B (Y₀ : Set E) :=
                minLights_mono hdim hB (hY₀_fr.trans hB.frontier_subset) (Finset.coe_subset.mpr (hcomp_sub c))
              omega
            · right
              have h1 := Finset.card_le_card ((hcomp_sub c).trans hY₀_sub)
              omega
          obtain ⟨γ, hγ, hbound⟩ := component_gap_of_critical hd₁ hd₂ hK₁ hK₂ hX hNoT hS P
            ((hcomp_sub c).trans (hY₀_sub.trans hY)) (hcomp_crit c) (hcomp_noiso c hcompat) hnt hc_small
          exact ⟨fun μ hprob hμ => by linarith [hbound μ hprob hμ], fun _ => ⟨γ, hγ, hbound⟩⟩
      -- Pick a component `c₀` containing the compatible pair of `Y₀`
      obtain ⟨x₀, hx₀, y₀, hy₀, hxy₀⟩ := hY₀_compat
      let c₀ := G.connectedComponentMk ⟨x₀, hx₀⟩
      have hc₀_compat : ∃ u ∈ comp c₀, ∃ v ∈ comp c₀, AreCompatible B u v :=
        ⟨x₀, Finset.mem_filter.mpr ⟨hx₀, hx₀, rfl⟩,
         y₀, Finset.mem_filter.mpr ⟨hy₀, hy₀,
           SimpleGraph.ConnectedComponent.eq.mpr (show G.Adj ⟨y₀, hy₀⟩ ⟨x₀, hx₀⟩ from areCompatible_symm hxy₀).reachable⟩,
         hxy₀⟩
      obtain ⟨δ, hδ, hgap_c₀⟩ := (hcomp_bound c₀).2 hc₀_compat
      refine ⟨δ, hδ, fun μ hprob hμ => ?_⟩
      have hsup : ∑ c : G.ConnectedComponent, translateEnvelope μ (comp c : Set E) ≤
          translateEnvelope μ (Y₀ : Set E) := by
        have h1 := translateEnvelope_sum_le_biUnion_of_pairwise_incompatible hB comp hcomp_fr hcomp_nc μ hμ
        rwa [hcomp_union] at h1
      have hsum_le : (∑ c : G.ConnectedComponent, (minLights B (comp c : Set E) : ℝ)) + δ ≤
          ∑ c : G.ConnectedComponent, translateEnvelope μ (comp c : Set E) := by
        rw [← Finset.add_sum_erase Finset.univ (fun c => (minLights B (comp c : Set E) : ℝ)) (Finset.mem_univ c₀),
          ← Finset.add_sum_erase Finset.univ (fun c => translateEnvelope μ (comp c : Set E)) (Finset.mem_univ c₀)]
        have h1 := hgap_c₀ μ hprob hμ
        have h2 : ∑ c ∈ Finset.univ.erase c₀, (minLights B (comp c : Set E) : ℝ) ≤
            ∑ c ∈ Finset.univ.erase c₀, translateEnvelope μ (comp c : Set E) :=
          Finset.sum_le_sum fun c _ => (hcomp_bound c).1 μ hprob hμ
        linarith
      rw [hm_add, Nat.cast_sum]
      linarith
    · -- `Y₀` has no compatible pair, hence `NoLitTriple B Y₀`, hence `HasReduction B Y`!
      push Not at hY₀_compat
      have hY₀_nt : NoLitTriple B (Y₀ : Set E) := by
        intro u a ha b hb _ _ hua hub _
        by_contra h
        push Not at h
        exact hY₀_compat a ha b hb ⟨h.1, u, hua, hub⟩
      exact lemma_N_reduction hdim hB hY_fr ⟨Y₀, hY₀_sub, hY₀_m, hY₀_nt⟩

end HadwigerNoTriple.DeletionP4
