-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HadwigerNoTriple.Defs
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# Theorem 1.7 (`\label{N-class}`): Laminarity Criterion for Deletion Reductions in Products

Proves Sections 17.2–17.3 of version 2 of the paper:
- Properties of `pentagonBody`, `prismBody`, `exampleBody6`, `exampleSet6`, `exampleBody8`,
  and `exampleSet8` (each is a convex body, points are extreme/boundary, exact compatibility
  graphs, `exampleSet6` has no lit triple, `exampleSet8` is triangle-free).
- Sufficiency of `IsLaminarMaxLit K₂ S` for `HasReduction (K₁ ×ˢ K₂) Y`.
- Necessity via the explicit 6-point and 8-point test sets (`exampleSet6`, `exampleSet8`).
- Characterization for no-lit-triple `S` as `IsStarOrIsolatedGraph (compatGraph K₂ S)`.
-/

open Set Finset
open scoped Classical

@[expose] public section

namespace HadwigerNoTriple.DeletionClass

/-! ### Part 1: General Convexity, Extreme Points, Frontier, and Product Illumination -/

private lemma exists_pos_add_smul_mem_interior {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : Set E} {q : E} (hq : q ∈ interior K) (v : E) :
    ∃ δ : ℝ, 0 < δ ∧ q + δ • v ∈ interior K ∧ q + (-δ) • v ∈ interior K := by
  let g : ℝ → E := fun t => q + t • v
  have hg : Continuous g := continuous_const.add (continuous_id.smul continuous_const)
  have hopen : IsOpen (g ⁻¹' interior K) := isOpen_interior.preimage hg
  have h0 : (0 : ℝ) ∈ g ⁻¹' interior K := by
    change q + (0 : ℝ) • v ∈ interior K
    simpa using hq
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 h0
  refine ⟨ε / 2, by linarith, ?_, ?_⟩
  · apply hball
    rw [Real.ball_eq_Ioo]
    exact ⟨by linarith, by linarith⟩
  · apply hball
    rw [Real.ball_eq_Ioo]
    exact ⟨by linarith, by linarith⟩

private lemma extremePoints_subset_frontier {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : Set E} (hv : ∃ v : E, v ≠ 0) :
    K.extremePoints ℝ ⊆ frontier K := by
  intro x hx
  rw [mem_extremePoints_iff_left] at hx
  refine ⟨subset_closure hx.1, fun hx_int => ?_⟩
  obtain ⟨v, hv0⟩ := hv
  obtain ⟨δ, hδ, h1, h2⟩ := exists_pos_add_smul_mem_interior hx_int v
  have hx1 : x + δ • v ∈ K := interior_subset h1
  have hx2 : x + (-δ) • v ∈ K := interior_subset h2
  have hseg : x ∈ openSegment ℝ (x + δ • v) (x + (-δ) • v) := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    calc (1 / 2 : ℝ) • (x + δ • v) + (1 / 2 : ℝ) • (x + (-δ) • v)
        = ((1 / 2 : ℝ) + (1 / 2 : ℝ)) • x +
            ((1 / 2 : ℝ) * δ + (1 / 2 : ℝ) * (-δ)) • v := by
          rw [smul_add, smul_add, add_add_add_comm, ← add_smul, smul_smul, smul_smul, ← add_smul]
      _ = x := by
        have hsum1 : (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 := by norm_num
        have hsum2 : (1 / 2 : ℝ) * δ + (1 / 2 : ℝ) * (-δ) = 0 := by ring
        rw [hsum1, hsum2, one_smul, zero_smul, add_zero]
  have heq : x + δ • v = x := hx.2 (x + δ • v) hx1 (x + (-δ) • v) hx2 hseg
  have hdv : δ • v = 0 := add_left_cancel (heq.trans (add_zero x).symm)
  rcases smul_eq_zero.mp hdv with hδ0 | hv0'
  · linarith
  · exact hv0 hv0'

private lemma exists_ne_zero_fin {n : ℕ} (hn : 1 ≤ n) : ∃ v : Fin n → ℝ, v ≠ 0 :=
  ⟨fun _ => 1, fun h => one_ne_zero (congrFun h ⟨0, hn⟩)⟩

private lemma illuminates_linear_pos {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : Set E} (f : E →ₗ[ℝ] ℝ) {x u v : E}
    (hmin : ∀ y ∈ K, f x ≤ f y) (hfv : f v < 0) (hill : Illuminates K u x) :
    0 < f u := by
  obtain ⟨_, s, hs, hq⟩ := hill
  obtain ⟨δ, hδ, h1, _⟩ := exists_pos_add_smul_mem_interior hq v
  have hy : (x + s • u) + δ • v ∈ K := interior_subset h1
  have hle : f x ≤ f ((x + s • u) + δ • v) := hmin _ hy
  simp only [map_add, map_smul, smul_eq_mul] at hle
  have hneg : δ * f v < 0 := mul_neg_of_pos_of_neg hδ hfv
  have hsu : 0 < s * f u := by linarith
  nlinarith

private lemma convexHull_ge_of_vertices_ge {E : Type*} [AddCommGroup E]
    [Module ℝ E] {V : Set E} (f : E →ₗ[ℝ] ℝ) {c : ℝ}
    (hV : ∀ v ∈ V, c ≤ f v) :
    ∀ y ∈ convexHull ℝ V, c ≤ f y := by
  have hconv : Convex ℝ {y : E | c ≤ f y} := by
    intro y₁ hy₁ y₂ hy₂ a b ha hb hab
    have h1 : c ≤ f y₁ := hy₁
    have h2 : c ≤ f y₂ := hy₂
    change c ≤ f (a • y₁ + b • y₂)
    simp only [map_add, map_smul, smul_eq_mul]
    have h1' : a * c ≤ a * f y₁ := mul_le_mul_of_nonneg_left h1 ha
    have h2' : b * c ≤ b * f y₂ := mul_le_mul_of_nonneg_left h2 hb
    have h3 : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
    linarith
  have hV' : V ⊆ {y : E | c ≤ f y} := hV
  exact fun y hy => convexHull_min hV' hconv hy

private lemma mem_extremePoints_convexHull_of_strict_max {E : Type*} [AddCommGroup E]
    [Module ℝ E] {V : Set E} {x₀ : E} (hx₀ : x₀ ∈ V) (f : E →ₗ[ℝ] ℝ)
    (hV : ∀ v ∈ V, v = x₀ ∨ f v < f x₀) :
    x₀ ∈ (convexHull ℝ V).extremePoints ℝ := by
  let M : Set E := {y | y = x₀ ∨ f y < f x₀}
  have hM_le : ∀ y ∈ M, f y ≤ f x₀ := by
    rintro y (rfl | hlt)
    · exact le_rfl
    · exact le_of_lt hlt
  have hM_conv : Convex ℝ M := by
    intro y₁ hy₁ y₂ hy₂ a b ha hb hab
    by_cases ha0 : a = 0
    · have hb1 : b = 1 := by linarith
      simpa [ha0, hb1] using hy₂
    by_cases hb0 : b = 0
    · have ha1 : a = 1 := by linarith
      simpa [ha1, hb0] using hy₁
    have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
    rcases hy₁ with rfl | hlt₁
    · rcases hy₂ with rfl | hlt₂
      · left
        rw [← add_smul, hab, one_smul]
      · right
        simp only [map_add, map_smul, smul_eq_mul]
        have h2 : b * f y₂ < b * f y₁ := mul_lt_mul_of_pos_left hlt₂ hb_pos
        have h3 : a * f y₁ + b * f y₁ = f y₁ := by rw [← add_mul, hab, one_mul]
        linarith
    · right
      have hy₂' : f y₂ ≤ f x₀ := hM_le y₂ hy₂
      simp only [map_add, map_smul, smul_eq_mul]
      have h1 : a * f y₁ < a * f x₀ := mul_lt_mul_of_pos_left hlt₁ ha_pos
      have h2 : b * f y₂ ≤ b * f x₀ := mul_le_mul_of_nonneg_left hy₂' hb
      have h3 : a * f x₀ + b * f x₀ = f x₀ := by rw [← add_mul, hab, one_mul]
      linarith
  have hV' : V ⊆ M := hV
  have hsub : convexHull ℝ V ⊆ M := convexHull_min hV' hM_conv
  rw [mem_extremePoints_iff_left]
  refine ⟨subset_convexHull ℝ V hx₀, fun x₁ hx₁ x₂ hx₂ ⟨a, b, ha, hb, hab, hcomb⟩ => ?_⟩
  rcases hsub hx₁ with rfl | hlt₁
  · rfl
  · exfalso
    have hx₂' : f x₂ ≤ f x₀ := hM_le x₂ (hsub hx₂)
    have hfx : f (a • x₁ + b • x₂) = f x₀ := congrArg f hcomb
    simp only [map_add, map_smul, smul_eq_mul] at hfx
    have h1 : a * f x₁ < a * f x₀ := mul_lt_mul_of_pos_left hlt₁ ha
    have h2 : b * f x₂ ≤ b * f x₀ := mul_le_mul_of_nonneg_left hx₂' (le_of_lt hb)
    have h3 : a * f x₀ + b * f x₀ = f x₀ := by rw [← add_mul, hab, one_mul]
    linarith

private lemma illuminates_step_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : Convex ℝ K) {x u : E} (hx : x ∈ closure K)
    {s s' : ℝ} (hs : 0 < s) (hs' : 0 < s') (hle : s' ≤ s)
    (hint : x + s • u ∈ interior K) : x + s' • u ∈ interior K := by
  have ht : s' / s ∈ Set.Ioc (0 : ℝ) 1 := ⟨div_pos hs' hs, (div_le_one hs).mpr hle⟩
  have hmem := hK.add_smul_mem_interior' hx hint ht
  rwa [smul_smul, div_mul_cancel₀ _ (ne_of_gt hs)] at hmem

private lemma illuminates_prod_iff {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {K₁ : Set E₁} {K₂ : Set E₂}
    (hK₁ : Convex ℝ K₁) (hK₂ : Convex ℝ K₂) {x : E₁} {y : E₂}
    (hx : x ∈ frontier K₁) (hy : y ∈ frontier K₂) (u₁ : E₁) (u₂ : E₂) :
    Illuminates (K₁ ×ˢ K₂) (u₁, u₂) (x, y) ↔ Illuminates K₁ u₁ x ∧ Illuminates K₂ u₂ y := by
  constructor
  · rintro ⟨_, s, hs, hint⟩
    rw [interior_prod_eq] at hint
    rcases hint with ⟨h₁, h₂⟩
    change x + s • u₁ ∈ interior K₁ at h₁
    change y + s • u₂ ∈ interior K₂ at h₂
    refine ⟨⟨?_, s, hs, h₁⟩, ⟨?_, s, hs, h₂⟩⟩
    · intro hu₁
      rw [hu₁, smul_zero, add_zero] at h₁
      exact hx.2 h₁
    · intro hu₂
      rw [hu₂, smul_zero, add_zero] at h₂
      exact hy.2 h₂
  · rintro ⟨⟨hu₁, s₁, hs₁, h₁⟩, ⟨_, s₂, hs₂, h₂⟩⟩
    refine ⟨fun h => hu₁ (congrArg Prod.fst h), min s₁ s₂, lt_min hs₁ hs₂, ?_⟩
    rw [interior_prod_eq]
    exact ⟨illuminates_step_le hK₁ hx.1 hs₁ (lt_min hs₁ hs₂) (min_le_left s₁ s₂) h₁,
           illuminates_step_le hK₂ hy.1 hs₂ (lt_min hs₁ hs₂) (min_le_right s₁ s₂) h₂⟩

private lemma interior_preimage_equiv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F) (B : Set F) :
    interior (e ⁻¹' B) = e ⁻¹' interior B := by
  apply Set.Subset.antisymm
  · intro x hx
    have hsub : e.symm ⁻¹' interior (e ⁻¹' B) ⊆ interior B :=
      interior_maximal
        (fun y hy => by
          have hy' : e.symm y ∈ e ⁻¹' B := interior_subset hy
          change e (e.symm y) ∈ B at hy'
          rwa [e.apply_symm_apply] at hy')
        (isOpen_interior.preimage e.symm.continuous)
    have hx' : e x ∈ e.symm ⁻¹' interior (e ⁻¹' B) := by
      change e.symm (e x) ∈ interior (e ⁻¹' B)
      rwa [e.symm_apply_apply]
    exact hsub hx'
  · exact interior_maximal (Set.preimage_mono interior_subset)
      (isOpen_interior.preimage e.continuous)

private lemma isConvexBody_preimage_equiv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F) {B : Set F}
    (hB : IsConvexBody B) : IsConvexBody (e ⁻¹' B) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx y hy a b ha hb hab
    change e (a • x + b • y) ∈ B
    rw [map_add, map_smul, map_smul]
    exact hB.1 hx hy ha hb hab
  · have heq : e ⁻¹' B = e.symm '' B := by
      ext x
      constructor
      · intro hx
        exact ⟨e x, hx, e.symm_apply_apply x⟩
      · rintro ⟨y, hy, rfl⟩
        change e (e.symm y) ∈ B
        rwa [e.apply_symm_apply]
    rw [heq]
    exact hB.2.1.image e.symm.continuous
  · rw [interior_preimage_equiv]
    obtain ⟨y, hy⟩ := hB.2.2
    refine ⟨e.symm y, ?_⟩
    change e (e.symm y) ∈ interior B
    rwa [e.apply_symm_apply]

private lemma mem_extremePoints_preimage_equiv {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F) {B : Set F}
    {x : E} (hx : e x ∈ B.extremePoints ℝ) : x ∈ (e ⁻¹' B).extremePoints ℝ := by
  rw [mem_extremePoints_iff_left] at hx ⊢
  refine ⟨hx.1, fun x₁ hx₁ x₂ hx₂ ⟨a, b, ha, hb, hab, hcomb⟩ => ?_⟩
  have hseg : e x ∈ openSegment ℝ (e x₁) (e x₂) := by
    refine ⟨a, b, ha, hb, hab, ?_⟩
    rw [← hcomb, map_add, map_smul, map_smul]
  have heq : e x₁ = e x := hx.2 (e x₁) hx₁ (e x₂) hx₂ hseg
  calc x₁ = e.symm (e x₁) := (e.symm_apply_apply x₁).symm
    _ = e.symm (e x) := congrArg e.symm heq
    _ = x := e.symm_apply_apply x

private lemma isConvexBody_prod {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {K₁ : Set E₁} {K₂ : Set E₂}
    (hK₁ : IsConvexBody K₁) (hK₂ : IsConvexBody K₂) : IsConvexBody (K₁ ×ˢ K₂) :=
  ⟨hK₁.1.prod hK₂.1, hK₁.2.1.prod hK₂.2.1,
    by rw [interior_prod_eq]; exact hK₁.2.2.prod hK₂.2.2⟩

private lemma isConvexBody_pi {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : Set E} (hK : IsConvexBody K) :
    IsConvexBody (Set.univ.pi fun _ : ι => K) := by
  refine ⟨convex_pi fun _ _ => hK.1, isCompact_univ_pi fun _ => hK.2.1, ?_⟩
  rw [interior_pi_set Set.finite_univ]
  obtain ⟨y, hy⟩ := hK.2.2
  exact ⟨fun _ => y, fun _ _ => hy⟩

/-! ### Part 2: `pentagonBody` and `prismBody` -/

private def lin2 (a b : ℝ) : (Fin 2 → ℝ) →ₗ[ℝ] ℝ where
  toFun p := a * p 0 + b * p 1
  map_add' p q := by simp only [Pi.add_apply]; ring
  map_smul' r p := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

@[simp]
private lemma lin2_apply (a b : ℝ) (p : Fin 2 → ℝ) : lin2 a b p = a * p 0 + b * p 1 := rfl

private def lin3 (a b c : ℝ) : (Fin 3 → ℝ) →ₗ[ℝ] ℝ where
  toFun p := a * p 0 + b * p 1 + c * p 2
  map_add' p q := by simp only [Pi.add_apply]; ring
  map_smul' r p := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

@[simp]
private lemma lin3_apply (a b c : ℝ) (p : Fin 3 → ℝ) :
    lin3 a b c p = a * p 0 + b * p 1 + c * p 2 := rfl

private def openPentBox : Set (Fin 2 → ℝ) :=
  {p | -1 < p 0 ∧ p 0 < 1 ∧ 0 < p 1 ∧ p 1 < 2}

private lemma isOpen_openPentBox : IsOpen openPentBox :=
  (isOpen_lt continuous_const (continuous_apply 0)).inter <|
    (isOpen_lt (continuous_apply 0) continuous_const).inter <|
      (isOpen_lt continuous_const (continuous_apply 1)).inter <|
        isOpen_lt (continuous_apply 1) continuous_const

private lemma openPentBox_subset_pentagonBody : openPentBox ⊆ pentagonBody := by
  intro p ⟨hx0, hx1, hy0, hy1⟩
  have hconv : Convex ℝ pentagonBody := convex_convexHull ℝ _
  have hL : pentagonL ∈ pentagonBody := subset_convexHull ℝ _ (by simp)
  have hR : pentagonR ∈ pentagonBody := subset_convexHull ℝ _ (by simp)
  have hTR : pentagonTR ∈ pentagonBody := subset_convexHull ℝ _ (by simp)
  have hTL : pentagonTL ∈ pentagonBody := subset_convexHull ℝ _ (by simp)
  let a := (1 - p 0) / 2
  let b := (1 + p 0) / 2
  let c := (2 - p 1) / 2
  let d := p 1 / 2
  have q0_mem : a • pentagonL + b • pentagonR ∈ pentagonBody :=
    hconv hL hR (by dsimp [a]; linarith) (by dsimp [b]; linarith) (by dsimp [a, b]; ring)
  have q1_mem : a • pentagonTL + b • pentagonTR ∈ pentagonBody :=
    hconv hTL hTR (by dsimp [a]; linarith) (by dsimp [b]; linarith) (by dsimp [a, b]; ring)
  have hq : c • (a • pentagonL + b • pentagonR) + d • (a • pentagonTL + b • pentagonTR) ∈
      pentagonBody :=
    hconv q0_mem q1_mem (by dsimp [c]; linarith) (by dsimp [d]; linarith) (by dsimp [c, d]; ring)
  have heq : c • (a • pentagonL + b • pentagonR) + d • (a • pentagonTL + b • pentagonTR) = p := by
    ext j
    fin_cases j
    · change c * (a * (-1) + b * 1) + d * (a * (-1) + b * 1) = p 0
      dsimp [a, b, c, d]; ring
    · change c * (a * 0 + b * 0) + d * (a * 2 + b * 2) = p 1
      dsimp [a, b, c, d]; ring
  rwa [heq] at hq

private lemma openPentBox_subset_interior : openPentBox ⊆ interior pentagonBody :=
  interior_maximal openPentBox_subset_pentagonBody isOpen_openPentBox

private lemma isConvexBody_pentagonBody : IsConvexBody pentagonBody := by
  refine ⟨convex_convexHull ℝ _, ?_, ?_⟩
  · have hfin : ({pentagonL, pentagonO, pentagonR, pentagonTR, pentagonTL} :
        Set (Fin 2 → ℝ)).Finite :=
      Set.Finite.insert pentagonL <| Set.Finite.insert pentagonO <| Set.Finite.insert pentagonR <|
        Set.Finite.insert pentagonTR <| Set.finite_singleton pentagonTL
    exact hfin.isCompact_convexHull ℝ
  · refine ⟨![0, 1], openPentBox_subset_interior ?_⟩
    simp only [openPentBox, Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num

private lemma pentagonL_mem_extremePoints : pentagonL ∈ pentagonBody.extremePoints ℝ := by
  apply mem_extremePoints_convexHull_of_strict_max (by simp) (lin2 (-2) (-1))
  intro v hv
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl
  · left; rfl
  · right; simp only [lin2_apply, pentagonO, pentagonL,
      Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  · right; simp only [lin2_apply, pentagonR, pentagonL,
      Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  · right; simp only [lin2_apply, pentagonTR, pentagonL,
      Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  · right; simp only [lin2_apply, pentagonTL, pentagonL,
      Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num

private lemma pentagonO_mem_extremePoints : pentagonO ∈ pentagonBody.extremePoints ℝ := by
  apply mem_extremePoints_convexHull_of_strict_max (by simp) (lin2 0 (-1))
  intro v hv
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl
  · right; simp only [lin2_apply, pentagonL, pentagonO,
      Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  · left; rfl
  · right; simp only [lin2_apply, pentagonR, pentagonO,
      Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  · right; simp only [lin2_apply, pentagonTR, pentagonO,
      Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  · right; simp only [lin2_apply, pentagonTL, pentagonO,
      Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num

private lemma pentagonR_mem_extremePoints : pentagonR ∈ pentagonBody.extremePoints ℝ := by
  apply mem_extremePoints_convexHull_of_strict_max (by simp) (lin2 2 (-1))
  intro v hv
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl
  · right; simp only [lin2_apply, pentagonL, pentagonR,
      Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  · right; simp only [lin2_apply, pentagonO, pentagonR,
      Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  · left; rfl
  · right; simp only [lin2_apply, pentagonTR, pentagonR,
      Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  · right; simp only [lin2_apply, pentagonTL, pentagonR,
      Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num

private lemma not_illuminates_pentagonL_pentagonR (u : Fin 2 → ℝ)
    (hL : Illuminates pentagonBody u pentagonL)
    (hR : Illuminates pentagonBody u pentagonR) : False := by
  have h1 : 0 < lin2 1 0 u := by
    refine illuminates_linear_pos (lin2 1 0) (v := ![-1, 0]) ?_ ?_ hL
    · apply convexHull_ge_of_vertices_ge
      intro v hv
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl <;>
        simp only [lin2_apply, pentagonL, pentagonO, pentagonR, pentagonTR, pentagonTL,
          Matrix.cons_val_zero, Matrix.cons_val_one] <;> norm_num
    · simp only [lin2_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  have h2 : 0 < lin2 (-1) 0 u := by
    refine illuminates_linear_pos (lin2 (-1) 0) (v := ![1, 0]) ?_ ?_ hR
    · apply convexHull_ge_of_vertices_ge
      intro v hv
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl <;>
        simp only [lin2_apply, pentagonL, pentagonO, pentagonR, pentagonTR, pentagonTL,
          Matrix.cons_val_zero, Matrix.cons_val_one] <;> norm_num
    · simp only [lin2_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  simp only [lin2_apply] at h1 h2
  linarith

private noncomputable def dirPentLO : Fin 2 → ℝ := ![1 / 2, 3 / 2]
private noncomputable def dirPentRO : Fin 2 → ℝ := ![-1 / 2, 3 / 2]

private lemma dirPentLO_ne_zero : dirPentLO ≠ 0 := by
  intro h
  have h0 : dirPentLO 0 = 0 := congrFun h 0
  simp only [dirPentLO, Matrix.cons_val_zero] at h0
  norm_num at h0

private lemma dirPentRO_ne_zero : dirPentRO ≠ 0 := by
  intro h
  have h0 : dirPentRO 0 = 0 := congrFun h 0
  simp only [dirPentRO, Matrix.cons_val_zero] at h0
  norm_num at h0

private lemma pentagonL_add_dirPentLO :
    pentagonL + (1 : ℝ) • dirPentLO ∈ interior pentagonBody := by
  apply openPentBox_subset_interior
  simp only [openPentBox, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    pentagonL, dirPentLO, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

private lemma pentagonO_add_dirPentLO :
    pentagonO + (1 : ℝ) • dirPentLO ∈ interior pentagonBody := by
  apply openPentBox_subset_interior
  simp only [openPentBox, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    pentagonO, dirPentLO, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

private lemma pentagonR_add_dirPentRO :
    pentagonR + (1 : ℝ) • dirPentRO ∈ interior pentagonBody := by
  apply openPentBox_subset_interior
  simp only [openPentBox, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    pentagonR, dirPentRO, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

private lemma pentagonO_add_dirPentRO :
    pentagonO + (1 : ℝ) • dirPentRO ∈ interior pentagonBody := by
  apply openPentBox_subset_interior
  simp only [openPentBox, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    pentagonO, dirPentRO, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

private lemma exists_pentCoord_dir {α : Type*} [DecidableEq α] (a b u v : α)
    (hnot : ¬ ((u = a ∧ v = b) ∨ (v = a ∧ u = b))) :
    ∃ d : Fin 2 → ℝ, d ≠ 0 ∧
      (if u = a then pentagonL else if u = b then pentagonR else pentagonO) + (1 : ℝ) • d ∈
        interior pentagonBody ∧
      (if v = a then pentagonL else if v = b then pentagonR else pentagonO) + (1 : ℝ) • d ∈
        interior pentagonBody := by
  by_cases hua : u = a
  · refine ⟨dirPentLO, dirPentLO_ne_zero, ?_, ?_⟩
    · rw [ite_eq_left hua]; exact pentagonL_add_dirPentLO
    · by_cases hva : v = a
      · rw [ite_eq_left hva]; exact pentagonL_add_dirPentLO
      · have hvb : v ≠ b := fun hvb => hnot (Or.inl ⟨hua, hvb⟩)
        rw [ite_eq_right hva, ite_eq_right hvb]; exact pentagonO_add_dirPentLO
  · by_cases hva : v = a
    · refine ⟨dirPentLO, dirPentLO_ne_zero, ?_, ?_⟩
      · have hub : u ≠ b := fun hub => hnot (Or.inr ⟨hva, hub⟩)
        rw [ite_eq_right hua, ite_eq_right hub]; exact pentagonO_add_dirPentLO
      · rw [ite_eq_left hva]; exact pentagonL_add_dirPentLO
    · refine ⟨dirPentRO, dirPentRO_ne_zero, ?_, ?_⟩
      · rw [ite_eq_right hua]
        by_cases hub : u = b
        · rw [ite_eq_left hub]; exact pentagonR_add_dirPentRO
        · rw [ite_eq_right hub]; exact pentagonO_add_dirPentRO
      · rw [ite_eq_right hva]
        by_cases hvb : v = b
        · rw [ite_eq_left hvb]; exact pentagonR_add_dirPentRO
        · rw [ite_eq_right hvb]; exact pentagonO_add_dirPentRO

private def openPrism : Set (Fin 3 → ℝ) :=
  {p | 0 < p 2 ∧ p 2 < 1 ∧ 0 < p 0 ∧ 0 < p 1 ∧ p 0 + p 1 < 1 ∧
       p 0 < 1 - p 2 / 2 ∧ p 1 < 1 - p 2 / 2 ∧ p 2 / 2 < p 0 + p 1}

private lemma isOpen_openPrism : IsOpen openPrism := by
  have c0 : Continuous fun p : Fin 3 → ℝ => p 0 := continuous_apply 0
  have c1 : Continuous fun p : Fin 3 → ℝ => p 1 := continuous_apply 1
  have c2 : Continuous fun p : Fin 3 → ℝ => p 2 := continuous_apply 2
  exact (isOpen_lt continuous_const c2).inter <|
    (isOpen_lt c2 continuous_const).inter <|
      (isOpen_lt continuous_const c0).inter <|
        (isOpen_lt continuous_const c1).inter <|
          (isOpen_lt (c0.add c1) continuous_const).inter <|
            (isOpen_lt c0 (continuous_const.sub (c2.div_const 2))).inter <|
              (isOpen_lt c1 (continuous_const.sub (c2.div_const 2))).inter <|
                isOpen_lt (c2.div_const 2) (c0.add c1)

private lemma openPrism_subset_prismBody : openPrism ⊆ prismBody := by
  intro p ⟨hz0, hz1, hx0, hy0, hxy1, hxz, hyz, hzxy⟩
  let x := p 0
  let y := p 1
  let z := p 2
  let t2 := max (0 : ℝ) (2 * x + 2 * y + z - 2)
  let t1 := max (0 : ℝ) (z - 2 * x)
  let t0 := z - t1 - t2
  let w1 := x - (z - t1) / 2
  let w2 := y - (t1 + t2) / 2
  let w0 := 1 - x - y - z / 2 + t2 / 2
  have ht2_nonneg : 0 ≤ t2 := le_max_left _ _
  have ht1_nonneg : 0 ≤ t1 := le_max_left _ _
  have ht2_le_z : t2 ≤ z := max_le (by linarith) (by linarith)
  have ht2_le_2x : t2 ≤ 2 * x := max_le (by linarith) (by linarith)
  have ht1_le_z : t1 ≤ z - t2 := max_le (by linarith) (by linarith)
  have ht0_nonneg : 0 ≤ t0 := by dsimp [t0]; linarith
  have ht2_le_2y : t2 ≤ 2 * y := max_le (by linarith) (by linarith)
  have ht2_le_2xy : t2 ≤ 2 * x + 2 * y - z := max_le (by linarith) (by linarith)
  have ht1_le_2y : t1 ≤ 2 * y - t2 := max_le (by linarith) (by linarith)
  have hw2_nonneg : 0 ≤ w2 := by dsimp [w2]; linarith
  have hzt1 : z - 2 * x ≤ t1 := le_max_right _ _
  have hw1_nonneg : 0 ≤ w1 := by dsimp [w1]; linarith
  have h2xy_t2 : 2 * x + 2 * y + z - 2 ≤ t2 := le_max_right _ _
  have hw0_nonneg : 0 ≤ w0 := by dsimp [w0]; linarith
  let V : Fin 6 → (Fin 3 → ℝ) :=
    ![prismBase0, prismBase1, prismBase2, prismTop0, prismTop1, prismTop2]
  let W : Fin 6 → ℝ := ![w0, w1, w2, t0, t1, t2]
  have hW0 : ∀ i ∈ (Finset.univ : Finset (Fin 6)), 0 ≤ W i := by
    intro i _
    fin_cases i
    · exact hw0_nonneg
    · exact hw1_nonneg
    · exact hw2_nonneg
    · exact ht0_nonneg
    · exact ht1_nonneg
    · exact ht2_nonneg
  have hW1 : (∑ i : Fin 6, W i) = 1 := by
    rw [Fin.sum_univ_six]
    change w0 + w1 + w2 + t0 + t1 + t2 = 1
    dsimp [w0, w1, w2, t0]
    ring
  have hV_mem : ∀ i ∈ (Finset.univ : Finset (Fin 6)), V i ∈ prismBody := by
    intro i _
    apply subset_convexHull ℝ
    fin_cases i <;> simp [V]
  have hsum_mem : (∑ i : Fin 6, W i • V i) ∈ prismBody :=
    (convex_convexHull ℝ _).sum_mem hW0 hW1 hV_mem
  have hcomb : (∑ i : Fin 6, W i • V i) = p := by
    rw [Fin.sum_univ_six]
    change w0 • prismBase0 + w1 • prismBase1 + w2 • prismBase2 +
      t0 • prismTop0 + t1 • prismTop1 + t2 • prismTop2 = p
    ext j
    fin_cases j
    · change w0 * 0 + w1 * 1 + w2 * 0 + t0 * (1 / 2) + t1 * 0 + t2 * (1 / 2) = x
      dsimp [w0, w1, w2, t0]; ring
    · change w0 * 0 + w1 * 0 + w2 * 1 + t0 * 0 + t1 * (1 / 2) + t2 * (1 / 2) = y
      dsimp [w0, w1, w2, t0]; ring
    · change w0 * 0 + w1 * 0 + w2 * 0 + t0 * 1 + t1 * 1 + t2 * 1 = z
      dsimp [w0, w1, w2, t0]; ring
  rwa [hcomb] at hsum_mem

private lemma openPrism_subset_interior : openPrism ⊆ interior prismBody :=
  interior_maximal openPrism_subset_prismBody isOpen_openPrism

private lemma isConvexBody_prismBody : IsConvexBody prismBody := by
  refine ⟨convex_convexHull ℝ _, ?_, ?_⟩
  · have hfin : ({prismBase0, prismBase1, prismBase2, prismTop0, prismTop1, prismTop2} :
        Set (Fin 3 → ℝ)).Finite :=
      Set.Finite.insert prismBase0 <| Set.Finite.insert prismBase1 <|
        Set.Finite.insert prismBase2 <| Set.Finite.insert prismTop0 <|
          Set.Finite.insert prismTop1 <| Set.finite_singleton prismTop2
    exact hfin.isCompact_convexHull ℝ
  · refine ⟨![1 / 3, 1 / 3, 1 / 2], openPrism_subset_interior ?_⟩
    simp only [openPrism, Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two]
    norm_num

private lemma prismTop0_mem_extremePoints : prismTop0 ∈ prismBody.extremePoints ℝ := by
  apply mem_extremePoints_convexHull_of_strict_max (by simp) (lin3 1 (-1) 1)
  intro v hv
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
  · right; simp only [lin3_apply, prismBase0, prismTop0,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]; norm_num
  · right; simp only [lin3_apply, prismBase1, prismTop0,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]; norm_num
  · right; simp only [lin3_apply, prismBase2, prismTop0,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]; norm_num
  · left; rfl
  · right; simp only [lin3_apply, prismTop1, prismTop0,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]; norm_num
  · right; simp only [lin3_apply, prismTop2, prismTop0,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]; norm_num

private lemma prismTop1_mem_extremePoints : prismTop1 ∈ prismBody.extremePoints ℝ := by
  apply mem_extremePoints_convexHull_of_strict_max (by simp) (lin3 (-1) 1 1)
  intro v hv
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
  · right; simp only [lin3_apply, prismBase0, prismTop1,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]; norm_num
  · right; simp only [lin3_apply, prismBase1, prismTop1,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]; norm_num
  · right; simp only [lin3_apply, prismBase2, prismTop1,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]; norm_num
  · right; simp only [lin3_apply, prismTop0, prismTop1,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]; norm_num
  · left; rfl
  · right; simp only [lin3_apply, prismTop2, prismTop1,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]; norm_num

private lemma prismTop2_mem_extremePoints : prismTop2 ∈ prismBody.extremePoints ℝ := by
  apply mem_extremePoints_convexHull_of_strict_max (by simp) (lin3 1 1 1)
  intro v hv
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
  · right; simp only [lin3_apply, prismBase0, prismTop2,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]; norm_num
  · right; simp only [lin3_apply, prismBase1, prismTop2,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]; norm_num
  · right; simp only [lin3_apply, prismBase2, prismTop2,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]; norm_num
  · right; simp only [lin3_apply, prismTop0, prismTop2,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]; norm_num
  · right; simp only [lin3_apply, prismTop1, prismTop2,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]; norm_num
  · left; rfl

private lemma not_illuminates_prismTop_triple (u : Fin 3 → ℝ)
    (h0 : Illuminates prismBody u prismTop0)
    (h1 : Illuminates prismBody u prismTop1)
    (h2 : Illuminates prismBody u prismTop2) : False := by
  have hu1 : 0 < lin3 0 1 0 u := by
    refine illuminates_linear_pos (lin3 0 1 0) (v := ![0, -1, 0]) ?_ ?_ h0
    · apply convexHull_ge_of_vertices_ge
      intro v hv
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [lin3_apply, prismBase0, prismBase1, prismBase2, prismTop0, prismTop1, prismTop2,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] <;> norm_num
    · simp only [lin3_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      norm_num
  have hu0 : 0 < lin3 1 0 0 u := by
    refine illuminates_linear_pos (lin3 1 0 0) (v := ![-1, 0, 0]) ?_ ?_ h1
    · apply convexHull_ge_of_vertices_ge
      intro v hv
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [lin3_apply, prismBase0, prismBase1, prismBase2, prismTop0, prismTop1, prismTop2,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] <;> norm_num
    · simp only [lin3_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      norm_num
  have hu01 : 0 < lin3 (-1) (-1) 0 u := by
    refine illuminates_linear_pos (lin3 (-1) (-1) 0) (v := ![1, 0, 0]) ?_ ?_ h2
    · apply convexHull_ge_of_vertices_ge
      intro v hv
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [lin3_apply, prismBase0, prismBase1, prismBase2, prismTop0, prismTop1, prismTop2,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] <;> norm_num
    · simp only [lin3_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      norm_num
  simp only [lin3_apply] at hu1 hu0 hu01
  linarith

private noncomputable def dirPrism01 : Fin 3 → ℝ := ![1 / 12, 1 / 12, -1 / 2]
private noncomputable def dirPrism02 : Fin 3 → ℝ := ![-1 / 8, 1 / 24, -1 / 2]
private noncomputable def dirPrism12 : Fin 3 → ℝ := ![1 / 24, -1 / 8, -1 / 2]

private lemma dirPrism01_ne_zero : dirPrism01 ≠ 0 := by
  intro h
  have h0 : dirPrism01 0 = 0 := congrFun h 0
  simp only [dirPrism01, Matrix.cons_val_zero] at h0
  norm_num at h0

private lemma dirPrism02_ne_zero : dirPrism02 ≠ 0 := by
  intro h
  have h0 : dirPrism02 0 = 0 := congrFun h 0
  simp only [dirPrism02, Matrix.cons_val_zero] at h0
  norm_num at h0

private lemma dirPrism12_ne_zero : dirPrism12 ≠ 0 := by
  intro h
  have h0 : dirPrism12 0 = 0 := congrFun h 0
  simp only [dirPrism12, Matrix.cons_val_zero] at h0
  norm_num at h0

private lemma prismTop0_add_dirPrism01 :
    prismTop0 + (1 : ℝ) • dirPrism01 ∈ interior prismBody := by
  apply openPrism_subset_interior
  simp only [openPrism, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    prismTop0, dirPrism01, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  norm_num

private lemma prismTop1_add_dirPrism01 :
    prismTop1 + (1 : ℝ) • dirPrism01 ∈ interior prismBody := by
  apply openPrism_subset_interior
  simp only [openPrism, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    prismTop1, dirPrism01, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  norm_num

private lemma prismTop0_add_dirPrism02 :
    prismTop0 + (1 : ℝ) • dirPrism02 ∈ interior prismBody := by
  apply openPrism_subset_interior
  simp only [openPrism, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    prismTop0, dirPrism02, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  norm_num

private lemma prismTop2_add_dirPrism02 :
    prismTop2 + (1 : ℝ) • dirPrism02 ∈ interior prismBody := by
  apply openPrism_subset_interior
  simp only [openPrism, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    prismTop2, dirPrism02, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  norm_num

private lemma prismTop1_add_dirPrism12 :
    prismTop1 + (1 : ℝ) • dirPrism12 ∈ interior prismBody := by
  apply openPrism_subset_interior
  simp only [openPrism, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    prismTop1, dirPrism12, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  norm_num

private lemma prismTop2_add_dirPrism12 :
    prismTop2 + (1 : ℝ) • dirPrism12 ∈ interior prismBody := by
  apply openPrism_subset_interior
  simp only [openPrism, Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    prismTop2, dirPrism12, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  norm_num

private noncomputable def prismCoord6 (v : Fin 6) : Fin 3 → ℝ :=
  if v = 0 then prismTop0
  else if v = 1 then prismTop1
  else prismTop2

private lemma exists_prismCoord6_dir (u v : Fin 6) :
    ∃ d : Fin 3 → ℝ, d ≠ 0 ∧
      prismCoord6 u + (1 : ℝ) • d ∈ interior prismBody ∧
      prismCoord6 v + (1 : ℝ) • d ∈ interior prismBody := by
  by_cases h0 : u ≠ 0 ∧ v ≠ 0
  · refine ⟨dirPrism12, dirPrism12_ne_zero, ?_, ?_⟩
    · simp only [prismCoord6, ite_eq_right h0.1]
      by_cases hu1 : u = 1
      · rw [ite_eq_left hu1]; exact prismTop1_add_dirPrism12
      · rw [ite_eq_right hu1]; exact prismTop2_add_dirPrism12
    · simp only [prismCoord6, ite_eq_right h0.2]
      by_cases hv1 : v = 1
      · rw [ite_eq_left hv1]; exact prismTop1_add_dirPrism12
      · rw [ite_eq_right hv1]; exact prismTop2_add_dirPrism12
  · by_cases h1 : u ≠ 1 ∧ v ≠ 1
    · refine ⟨dirPrism02, dirPrism02_ne_zero, ?_, ?_⟩
      · simp only [prismCoord6]
        by_cases hu0 : u = 0
        · rw [ite_eq_left hu0]; exact prismTop0_add_dirPrism02
        · rw [ite_eq_right hu0, ite_eq_right h1.1]; exact prismTop2_add_dirPrism02
      · simp only [prismCoord6]
        by_cases hv0 : v = 0
        · rw [ite_eq_left hv0]; exact prismTop0_add_dirPrism02
        · rw [ite_eq_right hv0, ite_eq_right h1.2]; exact prismTop2_add_dirPrism02
    · have hor0 : u = 0 ∨ v = 0 := by
        by_cases hu0 : u = 0
        · exact Or.inl hu0
        · exact Or.inr (Classical.byContradiction fun hv0 => h0 ⟨hu0, hv0⟩)
      have hor1 : u = 1 ∨ v = 1 := by
        by_cases hu1 : u = 1
        · exact Or.inl hu1
        · exact Or.inr (Classical.byContradiction fun hv1 => h1 ⟨hu1, hv1⟩)
      refine ⟨dirPrism01, dirPrism01_ne_zero, ?_, ?_⟩
      · rcases hor0 with rfl | rfl <;> rcases hor1 with h1' | h1'
        · exact False.elim ((by decide : (0 : Fin 6) ≠ 1) h1')
        · simp only [prismCoord6]; exact prismTop0_add_dirPrism01
        · subst h1'
          simp only [prismCoord6, ite_eq_right (by decide : (1 : Fin 6) ≠ 0)]
          exact prismTop1_add_dirPrism01
        · exact False.elim ((by decide : (0 : Fin 6) ≠ 1) h1')
      · rcases hor0 with rfl | rfl <;> rcases hor1 with h1' | h1'
        · exact False.elim ((by decide : (0 : Fin 6) ≠ 1) h1')
        · subst h1'
          simp only [prismCoord6, ite_eq_right (by decide : (1 : Fin 6) ≠ 0)]
          exact prismTop1_add_dirPrism01
        · simp only [prismCoord6]; exact prismTop0_add_dirPrism01
        · exact False.elim ((by decide : (0 : Fin 6) ≠ 1) h1')

/-! ### Part 3: Coordinate Equivalences and Validation of `example6` and `example8` -/

private def split6 (p : Fin 19 → ℝ) : (Fin 8 → Fin 2 → ℝ) × (Fin 3 → ℝ) :=
  (fun k => projPair6 k p, projPrism6 p)

private def join6 (q : (Fin 8 → Fin 2 → ℝ) × (Fin 3 → ℝ)) : Fin 19 → ℝ :=
  fun i => if h : i.val < 16 then q.1 ⟨i.val / 2, by omega⟩ ⟨i.val % 2, by omega⟩
           else q.2 ⟨i.val - 16, by omega⟩

private lemma split6_join6 (q : (Fin 8 → Fin 2 → ℝ) × (Fin 3 → ℝ)) :
    split6 (join6 q) = q := by
  rcases q with ⟨f, g⟩
  apply Prod.ext
  · ext k j
    fin_cases j
    · dsimp [split6, projPair6, join6]
      rw [dite_eq_left (by omega : 2 * k.val < 16)]
      exact congrArg₂ f (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
    · dsimp [split6, projPair6, join6]
      rw [dite_eq_left (by omega : 2 * k.val + 1 < 16)]
      exact congrArg₂ f (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
  · ext j
    fin_cases j <;> rfl

private lemma join6_split6 (p : Fin 19 → ℝ) : join6 (split6 p) = p := by
  ext i
  dsimp [join6, split6]
  by_cases h16 : i.val < 16
  · rw [dite_eq_left h16]
    by_cases hm : i.val % 2 = 0
    · have hj : (⟨i.val % 2, by omega⟩ : Fin 2) = 0 := Fin.ext hm
      rw [hj]
      change p ⟨2 * (i.val / 2), _⟩ = p i
      exact congrArg p (Fin.ext (by dsimp; omega))
    · have hj : (⟨i.val % 2, by omega⟩ : Fin 2) = 1 := Fin.ext (by dsimp; omega)
      rw [hj]
      change p ⟨2 * (i.val / 2) + 1, _⟩ = p i
      exact congrArg p (Fin.ext (by dsimp; omega))
  · rw [dite_eq_right h16]
    have hcases : i.val = 16 ∨ i.val = 17 ∨ i.val = 18 := by omega
    rcases hcases with h | h | h
    · have hj : (⟨i.val - 16, by omega⟩ : Fin 3) = 0 := Fin.ext (by dsimp; omega)
      rw [hj]
      change p 16 = p i
      exact congrArg p (Fin.ext (by dsimp; omega))
    · have hj : (⟨i.val - 16, by omega⟩ : Fin 3) = 1 := Fin.ext (by dsimp; omega)
      rw [hj]
      change p 17 = p i
      exact congrArg p (Fin.ext (by dsimp; omega))
    · have hj : (⟨i.val - 16, by omega⟩ : Fin 3) = 2 := Fin.ext (by dsimp; omega)
      rw [hj]
      change p 18 = p i
      exact congrArg p (Fin.ext (by dsimp; omega))

private def equiv6 : (Fin 19 → ℝ) ≃L[ℝ] ((Fin 8 → Fin 2 → ℝ) × (Fin 3 → ℝ)) where
  toFun := split6
  invFun := join6
  left_inv := join6_split6
  right_inv := split6_join6
  map_add' p q := by
    apply Prod.ext
    · ext k j; fin_cases j <;> rfl
    · ext j; fin_cases j <;> rfl
  map_smul' r p := by
    apply Prod.ext
    · ext k j; fin_cases j <;> rfl
    · ext j; fin_cases j <;> rfl
  continuous_toFun :=
    (continuous_pi fun k => continuous_pi fun j => by fin_cases j <;> exact continuous_apply _).prodMk
      (continuous_pi fun j => by fin_cases j <;> exact continuous_apply _)
  continuous_invFun := continuous_pi fun i => by
    by_cases h : i.val < 16
    · have heq : (fun q : (Fin 8 → Fin 2 → ℝ) × (Fin 3 → ℝ) => join6 q i) =
          (fun q => q.1 ⟨i.val / 2, by omega⟩ ⟨i.val % 2, by omega⟩) :=
        funext fun _ => dite_eq_left h
      rw [heq]
      exact (continuous_apply _).comp ((continuous_apply _).comp continuous_fst)
    · have heq : (fun q : (Fin 8 → Fin 2 → ℝ) × (Fin 3 → ℝ) => join6 q i) =
          (fun q => q.2 ⟨i.val - 16, by omega⟩) :=
        funext fun _ => dite_eq_right h
      rw [heq]
      exact (continuous_apply _).comp continuous_snd

private def split8 (p : Fin 38 → ℝ) : Fin 19 → Fin 2 → ℝ :=
  fun k => projPair8 k p

private def join8 (f : Fin 19 → Fin 2 → ℝ) : Fin 38 → ℝ :=
  fun i => f ⟨i.val / 2, by omega⟩ ⟨i.val % 2, by omega⟩

private lemma split8_join8 (f : Fin 19 → Fin 2 → ℝ) : split8 (join8 f) = f := by
  ext k j
  fin_cases j
  · dsimp [split8, projPair8, join8]
    exact congrArg₂ f (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
  · dsimp [split8, projPair8, join8]
    exact congrArg₂ f (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))

private lemma join8_split8 (p : Fin 38 → ℝ) : join8 (split8 p) = p := by
  ext i
  dsimp [join8, split8]
  by_cases hm : i.val % 2 = 0
  · have hj : (⟨i.val % 2, by omega⟩ : Fin 2) = 0 := Fin.ext hm
    rw [hj]
    change p ⟨2 * (i.val / 2), _⟩ = p i
    exact congrArg p (Fin.ext (by dsimp; omega))
  · have hj : (⟨i.val % 2, by omega⟩ : Fin 2) = 1 := Fin.ext (by dsimp; omega)
    rw [hj]
    change p ⟨2 * (i.val / 2) + 1, _⟩ = p i
    exact congrArg p (Fin.ext (by dsimp; omega))

private def equiv8 : (Fin 38 → ℝ) ≃L[ℝ] (Fin 19 → Fin 2 → ℝ) where
  toFun := split8
  invFun := join8
  left_inv := join8_split8
  right_inv := split8_join8
  map_add' p q := by ext k j; fin_cases j <;> rfl
  map_smul' r p := by ext k j; fin_cases j <;> rfl
  continuous_toFun := continuous_pi fun k => continuous_pi fun j => by
    fin_cases j <;> exact continuous_apply _
  continuous_invFun := continuous_pi fun i =>
    (continuous_apply _).comp (continuous_apply _)

private lemma exampleBody6_eq :
    exampleBody6 = equiv6 ⁻¹' ((Set.univ.pi fun _ : Fin 8 => pentagonBody) ×ˢ prismBody) := by
  ext p
  simp only [exampleBody6, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod, Set.mem_univ_pi]
  rfl

private lemma mem_interior_exampleBody6_iff (p : Fin 19 → ℝ) :
    p ∈ interior exampleBody6 ↔
      (∀ k : Fin 8, projPair6 k p ∈ interior pentagonBody) ∧
        projPrism6 p ∈ interior prismBody := by
  rw [exampleBody6_eq, interior_preimage_equiv, interior_prod_eq,
    interior_pi_set Set.finite_univ]
  simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ_pi]
  rfl

private lemma exampleBody8_eq :
    exampleBody8 = equiv8 ⁻¹' (Set.univ.pi fun _ : Fin 19 => pentagonBody) := by
  ext p
  simp only [exampleBody8, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi]
  rfl

private lemma mem_interior_exampleBody8_iff (p : Fin 38 → ℝ) :
    p ∈ interior exampleBody8 ↔ ∀ k : Fin 19, projPair8 k p ∈ interior pentagonBody := by
  rw [exampleBody8_eq, interior_preimage_equiv, interior_pi_set Set.finite_univ]
  simp only [Set.mem_preimage, Set.mem_univ_pi]
  rfl

private def pentCoord6 (v : Fin 6) (k : Fin 8) : Fin 2 → ℝ :=
  if v = (nonedges6 k).1 then pentagonL
  else if v = (nonedges6 k).2 then pentagonR
  else pentagonO

private def pentCoord8 (v : Fin 8) (k : Fin 19) : Fin 2 → ℝ :=
  if v = (nonedges8 k).1 then pentagonL
  else if v = (nonedges8 k).2 then pentagonR
  else pentagonO

private lemma projPair6_examplePoint6 (v : Fin 6) (k : Fin 8) :
    projPair6 k (examplePoint6 v) = pentCoord6 v k := by
  ext j
  fin_cases k <;> fin_cases j <;> rfl

private lemma projPrism6_examplePoint6 (v : Fin 6) :
    projPrism6 (examplePoint6 v) = prismCoord6 v := by
  ext j
  fin_cases j <;> rfl

private lemma projPair8_examplePoint8 (v : Fin 8) (k : Fin 19) :
    projPair8 k (examplePoint8 v) = pentCoord8 v k := by
  ext j
  fin_cases k <;> fin_cases j <;> rfl

private lemma pentCoord6_mem_extremePoints (v : Fin 6) (k : Fin 8) :
    pentCoord6 v k ∈ pentagonBody.extremePoints ℝ := by
  dsimp [pentCoord6]
  split_ifs
  · exact pentagonL_mem_extremePoints
  · exact pentagonR_mem_extremePoints
  · exact pentagonO_mem_extremePoints

private lemma prismCoord6_mem_extremePoints (v : Fin 6) :
    prismCoord6 v ∈ prismBody.extremePoints ℝ := by
  dsimp [prismCoord6]
  split_ifs
  · exact prismTop0_mem_extremePoints
  · exact prismTop1_mem_extremePoints
  · exact prismTop2_mem_extremePoints

private lemma pentCoord8_mem_extremePoints (v : Fin 8) (k : Fin 19) :
    pentCoord8 v k ∈ pentagonBody.extremePoints ℝ := by
  dsimp [pentCoord8]
  split_ifs
  · exact pentagonL_mem_extremePoints
  · exact pentagonR_mem_extremePoints
  · exact pentagonO_mem_extremePoints

private lemma examplePoint6_mem_extremePoints (v : Fin 6) :
    examplePoint6 v ∈ exampleBody6.extremePoints ℝ := by
  rw [exampleBody6_eq]
  apply mem_extremePoints_preimage_equiv
  rw [extremePoints_prod, extremePoints_pi]
  refine ⟨fun k _ => ?_, ?_⟩
  · change projPair6 k (examplePoint6 v) ∈ pentagonBody.extremePoints ℝ
    rw [projPair6_examplePoint6]
    exact pentCoord6_mem_extremePoints v k
  · change projPrism6 (examplePoint6 v) ∈ prismBody.extremePoints ℝ
    rw [projPrism6_examplePoint6]
    exact prismCoord6_mem_extremePoints v

private lemma examplePoint8_mem_extremePoints (v : Fin 8) :
    examplePoint8 v ∈ exampleBody8.extremePoints ℝ := by
  rw [exampleBody8_eq]
  apply mem_extremePoints_preimage_equiv
  rw [extremePoints_pi]
  intro k _
  change projPair8 k (examplePoint8 v) ∈ pentagonBody.extremePoints ℝ
  rw [projPair8_examplePoint8]
  exact pentCoord8_mem_extremePoints v k

private lemma nonedges6_0 : nonedges6 0 = (0, 2) := rfl
private lemma nonedges6_3 : nonedges6 3 = (1, 3) := rfl
private lemma nonedges6_4 : nonedges6 4 = (1, 4) := rfl
private lemma nonedges6_6 : nonedges6 6 = (2, 5) := rfl

private lemma examplePoint6_injective : Function.Injective examplePoint6 := by
  intro u v h
  have hk : ∀ k : Fin 8, pentCoord6 u k 0 = pentCoord6 v k 0 := fun k => by
    have h1 := congrArg (fun p => projPair6 k p 0) h
    rwa [projPair6_examplePoint6, projPair6_examplePoint6] at h1
  have h0 := hk 0; rw [pentCoord6, pentCoord6, nonedges6_0] at h0
  have h3 := hk 3; rw [pentCoord6, pentCoord6, nonedges6_3] at h3
  have h4 := hk 4; rw [pentCoord6, pentCoord6, nonedges6_4] at h4
  fin_cases u <;> fin_cases v <;>
    first | rfl | simp [pentagonL, pentagonR, pentagonO] at h0 h3 h4
  all_goals linarith

private lemma nonedges8_0 : nonedges8 0 = (0, 2) := rfl
private lemma nonedges8_5 : nonedges8 5 = (1, 3) := rfl
private lemma nonedges8_16 : nonedges8 16 = (4, 6) := rfl
private lemma nonedges8_18 : nonedges8 18 = (5, 7) := rfl

private lemma examplePoint8_injective : Function.Injective examplePoint8 := by
  intro u v h
  have hk : ∀ k : Fin 19, pentCoord8 u k 0 = pentCoord8 v k 0 := fun k => by
    have h1 := congrArg (fun p => projPair8 k p 0) h
    rwa [projPair8_examplePoint8, projPair8_examplePoint8] at h1
  have h0 := hk 0; rw [pentCoord8, pentCoord8, nonedges8_0] at h0
  have h5 := hk 5; rw [pentCoord8, pentCoord8, nonedges8_5] at h5
  have h16 := hk 16; rw [pentCoord8, pentCoord8, nonedges8_16] at h16
  have h18 := hk 18; rw [pentCoord8, pentCoord8, nonedges8_18] at h18
  fin_cases u <;> fin_cases v <;>
    first | rfl | simp [pentagonL, pentagonR, pentagonO] at h0 h5 h16 h18
  all_goals linarith

private lemma projPair6_add_smul (k : Fin 8) (p d : Fin 19 → ℝ) (s : ℝ) :
    projPair6 k (p + s • d) = projPair6 k p + s • projPair6 k d := by
  ext j; fin_cases j <;> rfl

private lemma projPrism6_add_smul (p d : Fin 19 → ℝ) (s : ℝ) :
    projPrism6 (p + s • d) = projPrism6 p + s • projPrism6 d := by
  ext j; fin_cases j <;> rfl

private lemma projPair8_add_smul (k : Fin 19) (p d : Fin 38 → ℝ) (s : ℝ) :
    projPair8 k (p + s • d) = projPair8 k p + s • projPair8 k d := by
  ext j; fin_cases j <;> rfl

private lemma illuminates_projPair6_of_examplePoint6 {v : Fin 6} {d : Fin 19 → ℝ}
    (hd : Illuminates exampleBody6 d (examplePoint6 v)) (k : Fin 8) :
    Illuminates pentagonBody (projPair6 k d) (pentCoord6 v k) := by
  obtain ⟨_, s, hs, hint⟩ := hd
  have hk : projPair6 k (examplePoint6 v + s • d) ∈ interior pentagonBody :=
    ((mem_interior_exampleBody6_iff _).mp hint).1 k
  rw [projPair6_add_smul, projPair6_examplePoint6] at hk
  have hfront : pentCoord6 v k ∈ frontier pentagonBody :=
    extremePoints_subset_frontier (exists_ne_zero_fin (by decide))
      (pentCoord6_mem_extremePoints v k)
  refine ⟨?_, s, hs, hk⟩
  intro h0
  rw [h0, smul_zero, add_zero] at hk
  exact hfront.2 hk

private lemma illuminates_projPrism6_of_examplePoint6 {v : Fin 6} {d : Fin 19 → ℝ}
    (hd : Illuminates exampleBody6 d (examplePoint6 v)) :
    Illuminates prismBody (projPrism6 d) (prismCoord6 v) := by
  obtain ⟨_, s, hs, hint⟩ := hd
  have hp : projPrism6 (examplePoint6 v + s • d) ∈ interior prismBody :=
    ((mem_interior_exampleBody6_iff _).mp hint).2
  rw [projPrism6_add_smul, projPrism6_examplePoint6] at hp
  have hfront : prismCoord6 v ∈ frontier prismBody :=
    extremePoints_subset_frontier (exists_ne_zero_fin (by decide))
      (prismCoord6_mem_extremePoints v)
  refine ⟨?_, s, hs, hp⟩
  intro h0
  rw [h0, smul_zero, add_zero] at hp
  exact hfront.2 hp

private lemma illuminates_projPair8_of_examplePoint8 {v : Fin 8} {d : Fin 38 → ℝ}
    (hd : Illuminates exampleBody8 d (examplePoint8 v)) (k : Fin 19) :
    Illuminates pentagonBody (projPair8 k d) (pentCoord8 v k) := by
  obtain ⟨_, s, hs, hint⟩ := hd
  have hk : projPair8 k (examplePoint8 v + s • d) ∈ interior pentagonBody :=
    (mem_interior_exampleBody8_iff _).mp hint k
  rw [projPair8_add_smul, projPair8_examplePoint8] at hk
  have hfront : pentCoord8 v k ∈ frontier pentagonBody :=
    extremePoints_subset_frontier (exists_ne_zero_fin (by decide))
      (pentCoord8_mem_extremePoints v k)
  refine ⟨?_, s, hs, hk⟩
  intro h0
  rw [h0, smul_zero, add_zero] at hk
  exact hfront.2 hk

private lemma example6_compat_iff_aux (u v : Fin 6) (huv : u ≠ v) :
    AreCompatible exampleBody6 (examplePoint6 u) (examplePoint6 v) ↔
      ∀ k : Fin 8, ¬ ((u = (nonedges6 k).1 ∧ v = (nonedges6 k).2) ∨
                      (v = (nonedges6 k).1 ∧ u = (nonedges6 k).2)) := by
  constructor
  · rintro ⟨_, d, hdu, hdv⟩ k hbad
    have hku := illuminates_projPair6_of_examplePoint6 hdu k
    have hkv := illuminates_projPair6_of_examplePoint6 hdv k
    rcases hbad with ⟨hu, hv⟩ | ⟨hv, hu⟩
    · have hL : pentCoord6 u k = pentagonL := by simp [pentCoord6, hu]
      have hva : (nonedges6 k).2 ≠ (nonedges6 k).1 := fun h => huv (hu.trans (hv.trans h).symm)
      have hR : pentCoord6 v k = pentagonR := by simp [pentCoord6, hv, hva]
      rw [hL] at hku; rw [hR] at hkv
      exact not_illuminates_pentagonL_pentagonR (projPair6 k d) hku hkv
    · have hL : pentCoord6 v k = pentagonL := by simp [pentCoord6, hv]
      have hua : (nonedges6 k).2 ≠ (nonedges6 k).1 := fun h => huv ((hu.trans h).trans hv.symm)
      have hR : pentCoord6 u k = pentagonR := by simp [pentCoord6, hu, hua]
      rw [hR] at hku; rw [hL] at hkv
      exact not_illuminates_pentagonL_pentagonR (projPair6 k d) hkv hku
  · intro hnot
    refine ⟨fun heq => huv (examplePoint6_injective heq), ?_⟩
    choose d hd_ne hdu hdv using fun k : Fin 8 =>
      exists_pentCoord_dir (nonedges6 k).1 (nonedges6 k).2 u v (hnot k)
    obtain ⟨dpr, hdpr_ne, hdpru, hdprv⟩ := exists_prismCoord6_dir u v
    let D : Fin 19 → ℝ := join6 (d, dpr)
    have hD_split : split6 D = (d, dpr) := split6_join6 (d, dpr)
    have hD_pair : ∀ k : Fin 8, projPair6 k D = d k := fun k =>
      congrFun (congrArg Prod.fst hD_split) k
    have hD_prism : projPrism6 D = dpr := congrArg Prod.snd hD_split
    have hD_ne : D ≠ 0 := by
      intro h0
      have h1 : projPrism6 D = projPrism6 0 := congrArg projPrism6 h0
      have h2 : projPrism6 0 = 0 := by ext j; fin_cases j <;> rfl
      rw [hD_prism, h2] at h1
      exact hdpr_ne h1
    refine ⟨D, ⟨hD_ne, 1, zero_lt_one, ?_⟩, ⟨hD_ne, 1, zero_lt_one, ?_⟩⟩
    · rw [mem_interior_exampleBody6_iff]
      refine ⟨fun k => ?_, ?_⟩
      · rw [projPair6_add_smul, projPair6_examplePoint6, hD_pair k]
        exact hdu k
      · rw [projPrism6_add_smul, projPrism6_examplePoint6, hD_prism]
        exact hdpru
    · rw [mem_interior_exampleBody6_iff]
      refine ⟨fun k => ?_, ?_⟩
      · rw [projPair6_add_smul, projPair6_examplePoint6, hD_pair k]
        exact hdv k
      · rw [projPrism6_add_smul, projPrism6_examplePoint6, hD_prism]
        exact hdprv

private lemma example8_compat_iff_aux (u v : Fin 8) (huv : u ≠ v) :
    AreCompatible exampleBody8 (examplePoint8 u) (examplePoint8 v) ↔
      ∀ k : Fin 19, ¬ ((u = (nonedges8 k).1 ∧ v = (nonedges8 k).2) ∨
                       (v = (nonedges8 k).1 ∧ u = (nonedges8 k).2)) := by
  constructor
  · rintro ⟨_, d, hdu, hdv⟩ k hbad
    have hku := illuminates_projPair8_of_examplePoint8 hdu k
    have hkv := illuminates_projPair8_of_examplePoint8 hdv k
    rcases hbad with ⟨hu, hv⟩ | ⟨hv, hu⟩
    · have hL : pentCoord8 u k = pentagonL := by simp [pentCoord8, hu]
      have hva : (nonedges8 k).2 ≠ (nonedges8 k).1 := fun h => huv (hu.trans (hv.trans h).symm)
      have hR : pentCoord8 v k = pentagonR := by simp [pentCoord8, hv, hva]
      rw [hL] at hku; rw [hR] at hkv
      exact not_illuminates_pentagonL_pentagonR (projPair8 k d) hku hkv
    · have hL : pentCoord8 v k = pentagonL := by simp [pentCoord8, hv]
      have hua : (nonedges8 k).2 ≠ (nonedges8 k).1 := fun h => huv ((hu.trans h).trans hv.symm)
      have hR : pentCoord8 u k = pentagonR := by simp [pentCoord8, hu, hua]
      rw [hR] at hku; rw [hL] at hkv
      exact not_illuminates_pentagonL_pentagonR (projPair8 k d) hkv hku
  · intro hnot
    refine ⟨fun heq => huv (examplePoint8_injective heq), ?_⟩
    choose d hd_ne hdu hdv using fun k : Fin 19 =>
      exists_pentCoord_dir (nonedges8 k).1 (nonedges8 k).2 u v (hnot k)
    let D : Fin 38 → ℝ := join8 d
    have hD_pair : ∀ k : Fin 19, projPair8 k D = d k := fun k =>
      congrFun (split8_join8 d) k
    have hD_ne : D ≠ 0 := by
      intro h0
      have h1 : projPair8 0 D = projPair8 0 0 := congrArg (projPair8 0) h0
      have h2 : projPair8 0 0 = 0 := by ext j; fin_cases j <;> rfl
      rw [hD_pair 0, h2] at h1
      exact hd_ne 0 h1
    refine ⟨D, ⟨hD_ne, 1, zero_lt_one, ?_⟩, ⟨hD_ne, 1, zero_lt_one, ?_⟩⟩
    · rw [mem_interior_exampleBody8_iff]
      intro k
      rw [projPair8_add_smul, projPair8_examplePoint8, hD_pair k]
      exact hdu k
    · rw [mem_interior_exampleBody8_iff]
      intro k
      rw [projPair8_add_smul, projPair8_examplePoint8, hD_pair k]
      exact hdv k

private def isNonedge6Bool (u v : Fin 6) (k : Fin 8) : Bool :=
  ((u == (nonedges6 k).1) && (v == (nonedges6 k).2)) ||
  ((v == (nonedges6 k).1) && (u == (nonedges6 k).2))

private def adj6Bool (u v : Fin 6) : Bool :=
  (u != v) && (List.finRange 8).all fun k => !(isNonedge6Bool u v k)

private lemma isNonedge6Bool_eq_true_iff (u v : Fin 6) (k : Fin 8) :
    isNonedge6Bool u v k = true ↔
      ((u = (nonedges6 k).1 ∧ v = (nonedges6 k).2) ∨
       (v = (nonedges6 k).1 ∧ u = (nonedges6 k).2)) := by
  simp [isNonedge6Bool, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]

private lemma adj6Bool_eq_true_iff (u v : Fin 6) :
    adj6Bool u v = true ↔
      AreCompatible exampleBody6 (examplePoint6 u) (examplePoint6 v) := by
  by_cases huv : u = v
  · subst huv
    have hfalse : adj6Bool u u = false := by simp [adj6Bool]
    rw [hfalse]
    exact ⟨fun h => False.elim (Bool.false_ne_true h), fun h => False.elim (h.1 rfl)⟩
  · rw [example6_compat_iff_aux u v huv]
    unfold adj6Bool
    rw [Bool.and_eq_true, bne_iff_ne, List.all_eq_true]
    refine ⟨fun h k hne => ?_, fun h => ⟨huv, fun k _ => ?_⟩⟩
    · have hk := h.2 k (List.mem_finRange k)
      have htrue := (isNonedge6Bool_eq_true_iff u v k).mpr hne
      rw [htrue] at hk
      exact Bool.false_ne_true hk
    · cases hb : isNonedge6Bool u v k
      · rfl
      · exact False.elim (h k ((isNonedge6Bool_eq_true_iff u v k).mp hb))

private lemma adj6Bool_only_triangle_rfl :
    ((List.finRange 6).all fun a =>
      (List.finRange 6).all fun b =>
        (List.finRange 6).all fun c =>
          !(adj6Bool a b && adj6Bool b c && adj6Bool a c) ||
            (((a == 0) || (b == 0) || (c == 0)) &&
             ((a == 1) || (b == 1) || (c == 1)) &&
             ((a == 5) || (b == 5) || (c == 5)))) = true := rfl

private def isNonedge8Bool (u v : Fin 8) (k : Fin 19) : Bool :=
  ((u == (nonedges8 k).1) && (v == (nonedges8 k).2)) ||
  ((v == (nonedges8 k).1) && (u == (nonedges8 k).2))

private def adj8Bool (u v : Fin 8) : Bool :=
  (u != v) && (List.finRange 19).all fun k => !(isNonedge8Bool u v k)

private lemma isNonedge8Bool_eq_true_iff (u v : Fin 8) (k : Fin 19) :
    isNonedge8Bool u v k = true ↔
      ((u = (nonedges8 k).1 ∧ v = (nonedges8 k).2) ∨
       (v = (nonedges8 k).1 ∧ u = (nonedges8 k).2)) := by
  simp [isNonedge8Bool, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]

private lemma adj8Bool_eq_true_iff (u v : Fin 8) :
    adj8Bool u v = true ↔
      AreCompatible exampleBody8 (examplePoint8 u) (examplePoint8 v) := by
  by_cases huv : u = v
  · subst huv
    have hfalse : adj8Bool u u = false := by simp [adj8Bool]
    rw [hfalse]
    exact ⟨fun h => False.elim (Bool.false_ne_true h), fun h => False.elim (h.1 rfl)⟩
  · rw [example8_compat_iff_aux u v huv]
    unfold adj8Bool
    rw [Bool.and_eq_true, bne_iff_ne, List.all_eq_true]
    refine ⟨fun h k hne => ?_, fun h => ⟨huv, fun k _ => ?_⟩⟩
    · have hk := h.2 k (List.mem_finRange k)
      have htrue := (isNonedge8Bool_eq_true_iff u v k).mpr hne
      rw [htrue] at hk
      exact Bool.false_ne_true hk
    · cases hb : isNonedge8Bool u v k
      · rfl
      · exact False.elim (h k ((isNonedge8Bool_eq_true_iff u v k).mp hb))

private lemma adj8Bool_triangleFree_rfl :
    ((List.finRange 8).all fun a =>
      (List.finRange 8).all fun b =>
        (List.finRange 8).all fun c =>
          !(adj8Bool a b && adj8Bool b c && adj8Bool a c)) = true := rfl

/-- `exampleBody6` is a convex body in `ℝ^19`, `exampleSet6 ⊆ ∂exampleBody6`,
`exampleSet6 ⊆ ext(exampleBody6)`, `#exampleSet6 = 6`, and `exampleSet6` has no lit triple. -/
theorem example6_valid :
    IsConvexBody exampleBody6 ∧
    (exampleSet6 : Set (Fin 19 → ℝ)) ⊆ frontier exampleBody6 ∧
    (exampleSet6 : Set (Fin 19 → ℝ)) ⊆ exampleBody6.extremePoints ℝ ∧
    exampleSet6.card = 6 ∧
    NoLitTriple exampleBody6 (exampleSet6 : Set (Fin 19 → ℝ)) := by
  have hK : IsConvexBody exampleBody6 := by
    rw [exampleBody6_eq]
    exact isConvexBody_preimage_equiv equiv6
      (isConvexBody_prod (isConvexBody_pi isConvexBody_pentagonBody) isConvexBody_prismBody)
  have hext : (exampleSet6 : Set (Fin 19 → ℝ)) ⊆ exampleBody6.extremePoints ℝ := by
    intro p hp
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
    exact examplePoint6_mem_extremePoints v
  have hfront : (exampleSet6 : Set (Fin 19 → ℝ)) ⊆ frontier exampleBody6 :=
    hext.trans (extremePoints_subset_frontier (exists_ne_zero_fin (by decide)))
  have hcard : exampleSet6.card = 6 := by
    rw [exampleSet6, Finset.card_image_of_injective _ examplePoint6_injective, Finset.card_fin]
  refine ⟨hK, hfront, hext, hcard, ?_⟩
  intro d x hx y hy z hz hdx hdy hdz
  by_contra hnot
  have hxy : x ≠ y := fun h => hnot (Or.inl h)
  have hxz : x ≠ z := fun h => hnot (Or.inr (Or.inl h))
  have hyz : y ≠ z := fun h => hnot (Or.inr (Or.inr h))
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
  obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
  obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
  have hab : adj6Bool a b = true := (adj6Bool_eq_true_iff a b).mpr ⟨hxy, d, hdx, hdy⟩
  have hbc : adj6Bool b c = true := (adj6Bool_eq_true_iff b c).mpr ⟨hyz, d, hdy, hdz⟩
  have hac : adj6Bool a c = true := (adj6Bool_eq_true_iff a c).mpr ⟨hxz, d, hdx, hdz⟩
  have h1 := (List.all_eq_true.mp adj6Bool_only_triangle_rfl) a (List.mem_finRange a)
  have h2 := (List.all_eq_true.mp h1) b (List.mem_finRange b)
  have h3 := (List.all_eq_true.mp h2) c (List.mem_finRange c)
  rw [hab, hbc, hac] at h3
  change (((a == 0) || (b == 0) || (c == 0)) &&
          ((a == 1) || (b == 1) || (c == 1)) &&
          ((a == 5) || (b == 5) || (c == 5))) = true at h3
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h3
  rcases h3 with ⟨⟨h0, h1'⟩, h5⟩
  have hd0 : Illuminates exampleBody6 d (examplePoint6 0) := by
    rcases h0 with (rfl | rfl) | rfl
    · exact hdx
    · exact hdy
    · exact hdz
  have hd1 : Illuminates exampleBody6 d (examplePoint6 1) := by
    rcases h1' with (rfl | rfl) | rfl
    · exact hdx
    · exact hdy
    · exact hdz
  have hd5 : Illuminates exampleBody6 d (examplePoint6 5) := by
    rcases h5 with (rfl | rfl) | rfl
    · exact hdx
    · exact hdy
    · exact hdz
  have hp0 : Illuminates prismBody (projPrism6 d) prismTop0 :=
    illuminates_projPrism6_of_examplePoint6 hd0
  have hp1 : Illuminates prismBody (projPrism6 d) prismTop1 :=
    illuminates_projPrism6_of_examplePoint6 hd1
  have hp2 : Illuminates prismBody (projPrism6 d) prismTop2 :=
    illuminates_projPrism6_of_examplePoint6 hd5
  exact not_illuminates_prismTop_triple (projPrism6 d) hp0 hp1 hp2

/-- `exampleBody8` is a convex body in `ℝ^38`, `exampleSet8 ⊆ ∂exampleBody8`,
`exampleSet8 ⊆ ext(exampleBody8)`, `#exampleSet8 = 8`, and `compatGraph exampleBody8 exampleSet8`
is triangle-free. -/
theorem example8_valid :
    IsConvexBody exampleBody8 ∧
    (exampleSet8 : Set (Fin 38 → ℝ)) ⊆ frontier exampleBody8 ∧
    (exampleSet8 : Set (Fin 38 → ℝ)) ⊆ exampleBody8.extremePoints ℝ ∧
    exampleSet8.card = 8 ∧
    IsTriangleFree (compatGraph exampleBody8 exampleSet8) := by
  have hK : IsConvexBody exampleBody8 := by
    rw [exampleBody8_eq]
    exact isConvexBody_preimage_equiv equiv8 (isConvexBody_pi isConvexBody_pentagonBody)
  have hext : (exampleSet8 : Set (Fin 38 → ℝ)) ⊆ exampleBody8.extremePoints ℝ := by
    intro p hp
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
    exact examplePoint8_mem_extremePoints v
  have hfront : (exampleSet8 : Set (Fin 38 → ℝ)) ⊆ frontier exampleBody8 :=
    hext.trans (extremePoints_subset_frontier (exists_ne_zero_fin (by decide)))
  have hcard : exampleSet8.card = 8 := by
    rw [exampleSet8, Finset.card_image_of_injective _ examplePoint8_injective, Finset.card_fin]
  refine ⟨hK, hfront, hext, hcard, ?_⟩
  rintro ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩ hxy hyz hxz
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hz
  have hab : adj8Bool a b = true := (adj8Bool_eq_true_iff a b).mpr hxy
  have hbc : adj8Bool b c = true := (adj8Bool_eq_true_iff b c).mpr hyz
  have hac : adj8Bool a c = true := (adj8Bool_eq_true_iff a c).mpr hxz
  have h1 := (List.all_eq_true.mp adj8Bool_triangleFree_rfl) a (List.mem_finRange a)
  have h2 := (List.all_eq_true.mp h1) b (List.mem_finRange b)
  have h3 := (List.all_eq_true.mp h2) c (List.mem_finRange c)
  rw [hab, hbc, hac] at h3
  exact Bool.false_ne_true h3

/-- Exact adjacency in `exampleSet6`: for `u ≠ v : Fin 6`, `examplePoint6 u` and
`examplePoint6 v` are compatible in `exampleBody6` iff `{u, v}` is not in `nonedges6`. -/
theorem example6_compat_iff (u v : Fin 6) (huv : u ≠ v) :
    AreCompatible exampleBody6 (examplePoint6 u) (examplePoint6 v) ↔
      ∀ k : Fin 8, ¬ ((u = (nonedges6 k).1 ∧ v = (nonedges6 k).2) ∨
                      (v = (nonedges6 k).1 ∧ u = (nonedges6 k).2)) :=
  example6_compat_iff_aux u v huv

/-- Exact adjacency in `exampleSet8`: for `u ≠ v : Fin 8`, `examplePoint8 u` and
`examplePoint8 v` are compatible in `exampleBody8` iff `{u, v}` is not in `nonedges8`. -/
theorem example8_compat_iff (u v : Fin 8) (huv : u ≠ v) :
    AreCompatible exampleBody8 (examplePoint8 u) (examplePoint8 v) ↔
      ∀ k : Fin 19, ¬ ((u = (nonedges8 k).1 ∧ v = (nonedges8 k).2) ∨
                       (v = (nonedges8 k).1 ∧ u = (nonedges8 k).2)) :=
  example8_compat_iff_aux u v huv

/-! ### Part 4: Helpers on `minLights`, Maximal Lit Sets, and Sufficiency -/

private lemma illuminates_of_mem_frontier {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hne : (interior K).Nonempty) {x : E} (hx : x ∈ frontier K) :
    ∃ u : E, Illuminates K u x := by
  obtain ⟨q, hq⟩ := hne
  refine ⟨q - x, ?_, 1, zero_lt_one, ?_⟩
  · intro hzero
    have hqx : q = x := sub_eq_zero.mp hzero
    exact hx.2 (hqx ▸ hq)
  · rw [one_smul, add_sub_cancel]
    exact hq

private lemma exists_cover_of_finset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (Z : Finset E) (hall : ∀ z ∈ Z, ∃ u : E, Illuminates K u z) :
    ∃ U : Finset E, IlluminatesSet K U (Z : Set E) := by
  let f : E → E := fun z => if h : ∃ u : E, Illuminates K u z then h.choose else 0
  refine ⟨Z.image f, fun z hz => ?_⟩
  have hzZ : z ∈ Z := Finset.mem_coe.mp hz
  have hex : ∃ u : E, Illuminates K u z := hall z hzZ
  refine ⟨f z, Finset.mem_image_of_mem f hzZ, ?_⟩
  dsimp [f]
  rw [dite_eq_left hex]
  exact hex.choose_spec

private lemma exists_prod_cover {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {K₁ : Set E₁} {K₂ : Set E₂}
    (hK₁ : IsConvexBody K₁) (hK₂ : IsConvexBody K₂)
    (Z : Finset (E₁ × E₂)) (hZ : ∀ p ∈ Z, p.1 ∈ frontier K₁ ∧ p.2 ∈ frontier K₂) :
    ∃ U : Finset (E₁ × E₂), IlluminatesSet (K₁ ×ˢ K₂) U (Z : Set (E₁ × E₂)) := by
  refine exists_cover_of_finset Z fun p hp => ?_
  obtain ⟨hp1, hp2⟩ := hZ p hp
  obtain ⟨u₁, hu₁⟩ := illuminates_of_mem_frontier hK₁.2.2 hp1
  obtain ⟨u₂, hu₂⟩ := illuminates_of_mem_frontier hK₂.2.2 hp2
  exact ⟨(u₁, u₂), (illuminates_prod_iff hK₁.1 hK₂.1 hp1 hp2 u₁ u₂).mpr ⟨hu₁, hu₂⟩⟩

private lemma minLights_le_of_cover {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {X : Set E} {U : Finset E} {n : ℕ}
    (hcard : U.card ≤ n) (hU : IlluminatesSet K U X) :
    minLights K X ≤ n :=
  Nat.sInf_le ⟨U, hcard, hU⟩

private lemma exists_minLights_cover {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {X : Set E} (hne : ∃ U : Finset E, IlluminatesSet K U X) :
    ∃ U : Finset E, U.card ≤ minLights K X ∧ IlluminatesSet K U X := by
  obtain ⟨U₀, hU₀⟩ := hne
  exact Nat.sInf_mem (s := {n : ℕ | ∃ U : Finset E, U.card ≤ n ∧ IlluminatesSet K U X})
    ⟨U₀.card, U₀, le_rfl, hU₀⟩

private lemma le_minLights_of_forall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {X : Set E} (hne : ∃ U : Finset E, IlluminatesSet K U X) (m : ℕ)
    (hall : ∀ U : Finset E, IlluminatesSet K U X → m ≤ U.card) :
    m ≤ minLights K X := by
  obtain ⟨U, hle, hU⟩ := exists_minLights_cover hne
  exact (hall U hU).trans hle

private lemma minLights_mono_of_cover {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {X₁ X₂ : Set E} (hsub : X₁ ⊆ X₂)
    (hne : ∃ U : Finset E, IlluminatesSet K U X₂) :
    minLights K X₁ ≤ minLights K X₂ := by
  obtain ⟨U, hle, hU⟩ := exists_minLights_cover hne
  exact minLights_le_of_cover hle (fun x hx => hU x (hsub hx))

private lemma exists_maximal_lit_superset_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {S : Finset E} :
    ∀ n : ℕ, ∀ T : Finset E, T ⊆ S → IsLitSet K (T : Set E) → S.card - T.card ≤ n →
      ∃ M : Finset E, T ⊆ M ∧ M ⊆ S ∧ IsLitSet K (M : Set E) ∧
        ∀ M' : Finset E, M' ⊆ S → IsLitSet K (M' : Set E) → M ⊆ M' → M' = M
  | 0, T, hTS, hT, hcard => by
    refine ⟨T, Finset.Subset.rfl, hTS, hT, fun M' hM'S _ hTM' => ?_⟩
    have h1 : T.card ≤ M'.card := Finset.card_le_card hTM'
    have h2 : M'.card ≤ S.card := Finset.card_le_card hM'S
    exact (Finset.eq_of_subset_of_card_le hTM' (by omega)).symm
  | n + 1, T, hTS, hT, hcard => by
    by_cases h : ∃ M' : Finset E, M' ⊆ S ∧ IsLitSet K (M' : Set E) ∧ T ⊆ M' ∧ M' ≠ T
    · obtain ⟨M', hM'S, hM'lit, hTM', hne⟩ := h
      have hlt : T.card < M'.card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hTM', hne.symm⟩)
      have hle : M'.card ≤ S.card := Finset.card_le_card hM'S
      obtain ⟨M, hM'M, hMS, hMlit, hMmax⟩ :=
        exists_maximal_lit_superset_aux n M' hM'S hM'lit (by omega)
      exact ⟨M, hTM'.trans hM'M, hMS, hMlit, hMmax⟩
    · refine ⟨T, Finset.Subset.rfl, hTS, hT, fun M' hM'S hM'lit hTM' => ?_⟩
      by_contra hne
      exact h ⟨M', hM'S, hM'lit, hTM', hne⟩

private lemma exists_maximal_lit_superset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {S T : Finset E} (hTS : T ⊆ S) (hT : IsLitSet K (T : Set E)) :
    ∃ M : Finset E, T ⊆ M ∧ M ⊆ S ∧ IsLitSet K (M : Set E) ∧
      ∀ M' : Finset E, M' ⊆ S → IsLitSet K (M' : Set E) → M ⊆ M' → M' = M :=
  exists_maximal_lit_superset_aux (S.card - T.card) T hTS hT le_rfl

private lemma exists_row_representatives {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {S : Finset E} (hLam : IsLaminarMaxLit K S) :
    ∀ A : Finset E, A ⊆ S →
      ∃ B : Finset E, B ⊆ A ∧
        (∀ t ∈ A, ∃ s ∈ B, maximalLitSets K S s ⊆ maximalLitSets K S t) ∧
        (∀ s₁ ∈ B, ∀ s₂ ∈ B, s₁ ≠ s₂ →
          Disjoint (maximalLitSets K S s₁) (maximalLitSets K S s₂)) := by
  intro A
  refine Finset.induction_on A ?_ ?_
  · intro _
    exact ⟨∅, Finset.empty_subset _, fun _ ht => False.elim (Finset.notMem_empty _ ht),
      fun _ hs => False.elim (Finset.notMem_empty _ hs)⟩
  · intro a A _ ih hAS
    have haS : a ∈ S := hAS (Finset.mem_insert_self a A)
    have hA_sub : A ⊆ S := fun x hx => hAS (Finset.mem_insert_of_mem hx)
    obtain ⟨B, hBA, hcov, hdisj⟩ := ih hA_sub
    by_cases hsub : ∃ s ∈ B, maximalLitSets K S s ⊆ maximalLitSets K S a
    · refine ⟨B, fun x hx => Finset.mem_insert_of_mem (hBA hx), ?_, hdisj⟩
      intro t ht
      rcases Finset.mem_insert.mp ht with rfl | htA
      · exact hsub
      · exact hcov t htA
    · let B' : Finset E := insert a (B.filter fun s => ¬ maximalLitSets K S a ⊆ maximalLitSets K S s)
      have hB'_sub : B' ⊆ insert a A := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxF
        · exact Finset.mem_insert_self x A
        · exact Finset.mem_insert_of_mem (hBA (Finset.mem_filter.mp hxF).1)
      have hdich : ∀ s ∈ B,
          Disjoint (maximalLitSets K S a) (maximalLitSets K S s) ∨
          maximalLitSets K S a ⊆ maximalLitSets K S s := by
        intro s hsB
        have hsS : s ∈ S := hA_sub (hBA hsB)
        rcases hLam a haS s hsS with hd | has | hsa
        · exact Or.inl hd
        · exact Or.inr has
        · exact False.elim (hsub ⟨s, hsB, hsa⟩)
      refine ⟨B', hB'_sub, ?_, ?_⟩
      · intro t ht
        rcases Finset.mem_insert.mp ht with rfl | htA
        · exact ⟨t, Finset.mem_insert_self t _, Set.Subset.rfl⟩
        · obtain ⟨s, hsB, hst⟩ := hcov t htA
          by_cases has : maximalLitSets K S a ⊆ maximalLitSets K S s
          · exact ⟨a, Finset.mem_insert_self a _, has.trans hst⟩
          · exact ⟨s, Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hsB, has⟩), hst⟩
      · intro s₁ hs₁ s₂ hs₂ hne
        rcases Finset.mem_insert.mp hs₁ with hs₁a | hs₁F
        · rcases Finset.mem_insert.mp hs₂ with hs₂a | hs₂F
          · exact False.elim (hne (hs₁a.trans hs₂a.symm))
          · rw [hs₁a]
            obtain ⟨hs₂B, hnot₂⟩ := Finset.mem_filter.mp hs₂F
            rcases hdich s₂ hs₂B with hd | has
            · exact hd
            · exact False.elim (hnot₂ has)
        · rcases Finset.mem_insert.mp hs₂ with hs₂a | hs₂F
          · rw [hs₂a]
            obtain ⟨hs₁B, hnot₁⟩ := Finset.mem_filter.mp hs₁F
            rcases hdich s₁ hs₁B with hd | has
            · exact hd.symm
            · exact False.elim (hnot₁ has)
          · exact hdisj s₁ (Finset.mem_filter.mp hs₁F).1 s₂ (Finset.mem_filter.mp hs₂F).1 hne

private lemma laminar_sufficiency {d₂ : ℕ} {K₂ : Set (Fin d₂ → ℝ)}
    (hK₂ : IsConvexBody K₂) {S : Finset (Fin d₂ → ℝ)}
    (hS : (S : Set (Fin d₂ → ℝ)) ⊆ frontier K₂)
    (hLam : IsLaminarMaxLit K₂ S)
    (d₁ : ℕ) (_ : 1 ≤ d₁) (K₁ : Set (Fin d₁ → ℝ)) (hK₁ : IsConvexBody K₁)
    (X : Finset (Fin d₁ → ℝ)) (hX : (X : Set (Fin d₁ → ℝ)) ⊆ frontier K₁)
    (hN₁ : NoLitTriple K₁ (X : Set (Fin d₁ → ℝ)))
    (Y : Finset ((Fin d₁ → ℝ) × (Fin d₂ → ℝ))) (hY : Y ⊆ X ×ˢ S) :
    HasReduction (K₁ ×ˢ K₂) Y := by
  let Sx : (Fin d₁ → ℝ) → Finset (Fin d₂ → ℝ) := fun x => S.filter fun s => (x, s) ∈ Y
  choose Rx hRx_sub hRx_cov hRx_disj using fun x : Fin d₁ → ℝ =>
    exists_row_representatives hLam (Sx x) (Finset.filter_subset _ S)
  let R : Finset ((Fin d₁ → ℝ) × (Fin d₂ → ℝ)) :=
    X.biUnion fun x => (Rx x).image fun s => (x, s)
  have hmemR : ∀ p, p ∈ R ↔ p.1 ∈ X ∧ p.2 ∈ Rx p.1 := by
    rintro ⟨x, s⟩
    constructor
    · intro hp
      obtain ⟨x', hx', hp'⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨s', hs', heq⟩ := Finset.mem_image.mp hp'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact ⟨hx', hs'⟩
    · rintro ⟨hx, hs⟩
      exact Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image.mpr ⟨s, hs, rfl⟩⟩
  have hRY : R ⊆ Y := by
    rintro ⟨x, s⟩ hp
    have h1 := (hmemR (x, s)).mp hp
    exact (Finset.mem_filter.mp (hRx_sub x h1.2)).2
  have hY_front : ∀ p ∈ Y, p.1 ∈ frontier K₁ ∧ p.2 ∈ frontier K₂ := by
    intro p hp
    have hp' := Finset.mem_product.mp (hY hp)
    exact ⟨hX (Finset.mem_coe.mpr hp'.1), hS (Finset.mem_coe.mpr hp'.2)⟩
  have hR_front : ∀ p ∈ R, p.1 ∈ frontier K₁ ∧ p.2 ∈ frontier K₂ :=
    fun p hp => hY_front p (hRY hp)
  have hneY := exists_prod_cover hK₁ hK₂ Y hY_front
  have hneR := exists_prod_cover hK₁ hK₂ R hR_front
  refine ⟨R, hRY, ?_, ?_⟩
  · apply le_antisymm
    · exact minLights_mono_of_cover (Finset.coe_subset.mpr hRY) hneY
    · obtain ⟨U, hU_card, hU_ill⟩ := exists_minLights_cover hneR
      let Tw : ((Fin d₁ → ℝ) × (Fin d₂ → ℝ)) → Finset (Fin d₂ → ℝ) :=
        fun w => S.filter fun s => Illuminates K₂ w.2 s
      have hTw_lit : ∀ w, IsLitSet K₂ (Tw w : Set (Fin d₂ → ℝ)) := fun w =>
        ⟨w.2, fun s hs => (Finset.mem_filter.mp (Finset.mem_coe.mp hs)).2⟩
      choose Mw hTw_Mw hMw_S hMw_lit hMw_max using fun w =>
        exists_maximal_lit_superset (Finset.filter_subset _ S) (hTw_lit w)
      choose u2' hu2' using hMw_lit
      let U' : Finset ((Fin d₁ → ℝ) × (Fin d₂ → ℝ)) := U.image fun w => (w.1, u2' w)
      have hU'_card : U'.card ≤ minLights (K₁ ×ˢ K₂) (R : Set ((Fin d₁ → ℝ) × (Fin d₂ → ℝ))) :=
        Finset.card_image_le.trans hU_card
      refine minLights_le_of_cover hU'_card ?_
      rintro ⟨x, t⟩ hxt_coe
      have hxt : (x, t) ∈ Y := Finset.mem_coe.mp hxt_coe
      obtain ⟨hxX, htS⟩ := Finset.mem_product.mp (hY hxt)
      have htSx : t ∈ Sx x := Finset.mem_filter.mpr ⟨htS, hxt⟩
      obtain ⟨s, hsRx, hJs_Jt⟩ := hRx_cov x t htSx
      have hxsR : (x, s) ∈ R := (hmemR (x, s)).mpr ⟨hxX, hsRx⟩
      have hsS : s ∈ S := (Finset.mem_filter.mp (hRx_sub x hsRx)).1
      obtain ⟨w, hwU, hw_xs⟩ := hU_ill (x, s) (Finset.mem_coe.mpr hxsR)
      have hxF : x ∈ frontier K₁ := hX (Finset.mem_coe.mpr hxX)
      have hsF : s ∈ frontier K₂ := hS (Finset.mem_coe.mpr hsS)
      have htF : t ∈ frontier K₂ := hS (Finset.mem_coe.mpr htS)
      obtain ⟨hw1, hw2⟩ := (illuminates_prod_iff hK₁.1 hK₂.1 hxF hsF w.1 w.2).mp hw_xs
      have hsMw : s ∈ Mw w := hTw_Mw w (Finset.mem_filter.mpr ⟨hsS, hw2⟩)
      have hMw_Js : Mw w ∈ maximalLitSets K₂ S s :=
        ⟨hMw_S w, hsMw, ⟨u2' w, hu2' w⟩, hMw_max w⟩
      have htMw : t ∈ Mw w := (hJs_Jt hMw_Js).2.1
      have hu2'_t : Illuminates K₂ (u2' w) t := hu2' w t (Finset.mem_coe.mpr htMw)
      exact ⟨(w.1, u2' w), Finset.mem_image_of_mem _ hwU,
        (illuminates_prod_iff hK₁.1 hK₂.1 hxF htF w.1 (u2' w)).mpr ⟨hw1, hu2'_t⟩⟩
  · rintro ⟨u₁, u₂⟩ ⟨x₁, s₁⟩ hp₁ ⟨x₂, s₂⟩ hp₂ ⟨x₃, s₃⟩ hp₃ h₁ h₂ h₃
    have hp₁R : (x₁, s₁) ∈ R := Finset.mem_coe.mp hp₁
    have hp₂R : (x₂, s₂) ∈ R := Finset.mem_coe.mp hp₂
    have hp₃R : (x₃, s₃) ∈ R := Finset.mem_coe.mp hp₃
    obtain ⟨hx₁X, hs₁Rx⟩ := (hmemR (x₁, s₁)).mp hp₁R
    obtain ⟨hx₂X, hs₂Rx⟩ := (hmemR (x₂, s₂)).mp hp₂R
    obtain ⟨hx₃X, hs₃Rx⟩ := (hmemR (x₃, s₃)).mp hp₃R
    have hs₁S : s₁ ∈ S := (Finset.mem_filter.mp (hRx_sub x₁ hs₁Rx)).1
    have hs₂S : s₂ ∈ S := (Finset.mem_filter.mp (hRx_sub x₂ hs₂Rx)).1
    have hs₃S : s₃ ∈ S := (Finset.mem_filter.mp (hRx_sub x₃ hs₃Rx)).1
    obtain ⟨hu₁x₁, hu₂s₁⟩ := (illuminates_prod_iff hK₁.1 hK₂.1
      (hX (Finset.mem_coe.mpr hx₁X)) (hS (Finset.mem_coe.mpr hs₁S)) u₁ u₂).mp h₁
    obtain ⟨hu₁x₂, hu₂s₂⟩ := (illuminates_prod_iff hK₁.1 hK₂.1
      (hX (Finset.mem_coe.mpr hx₂X)) (hS (Finset.mem_coe.mpr hs₂S)) u₁ u₂).mp h₂
    obtain ⟨hu₁x₃, hu₂s₃⟩ := (illuminates_prod_iff hK₁.1 hK₂.1
      (hX (Finset.mem_coe.mpr hx₃X)) (hS (Finset.mem_coe.mpr hs₃S)) u₁ u₂).mp h₃
    have hsame_row : ∀ {x : Fin d₁ → ℝ} {a b : Fin d₂ → ℝ},
        a ∈ Rx x → b ∈ Rx x → a ∈ S → b ∈ S →
        Illuminates K₂ u₂ a → Illuminates K₂ u₂ b → a = b := by
      intro x a b haRx hbRx haS hbS hua hub
      by_contra hab
      have hpair_sub : ({a, b} : Finset (Fin d₂ → ℝ)) ⊆ S := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact haS
        · rw [Finset.mem_singleton.mp hz']; exact hbS
      have hpair_lit : IsLitSet K₂ (({a, b} : Finset (Fin d₂ → ℝ)) : Set (Fin d₂ → ℝ)) := by
        refine ⟨u₂, fun z hz => ?_⟩
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hz) with rfl | hz'
        · exact hua
        · rw [Finset.mem_singleton.mp hz']; exact hub
      obtain ⟨M, hpairM, hMS, hMlit, hMmax⟩ := exists_maximal_lit_superset hpair_sub hpair_lit
      have haM : a ∈ M := hpairM (Finset.mem_insert_self a {b})
      have hbM : b ∈ M := hpairM (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
      have hMa : M ∈ maximalLitSets K₂ S a := ⟨hMS, haM, hMlit, hMmax⟩
      have hMb : M ∈ maximalLitSets K₂ S b := ⟨hMS, hbM, hMlit, hMmax⟩
      exact Set.disjoint_left.mp (hRx_disj x a haRx b hbRx hab) hMa hMb
    rcases hN₁ u₁ x₁ (Finset.mem_coe.mpr hx₁X) x₂ (Finset.mem_coe.mpr hx₂X)
      x₃ (Finset.mem_coe.mpr hx₃X) hu₁x₁ hu₁x₂ hu₁x₃ with h12 | h13 | h23
    · subst h12
      exact Or.inl (Prod.ext rfl (hsame_row hs₁Rx hs₂Rx hs₁S hs₂S hu₂s₁ hu₂s₂))
    · subst h13
      exact Or.inr (Or.inl (Prod.ext rfl (hsame_row hs₁Rx hs₃Rx hs₁S hs₃S hu₂s₁ hu₂s₃)))
    · subst h23
      exact Or.inr (Or.inr (Prod.ext rfl (hsame_row hs₂Rx hs₃Rx hs₂S hs₃S hu₂s₂ hu₂s₃)))

/-! ### Part 5: Combinatorial Pigeonhole Matching & Necessity (`exampleSet6` and `exampleSet8`) -/

private lemma card_eq_of_sum_eq {α : Type*} (s : Finset α) (g : α → ℕ) (k : ℕ)
    (hle : ∀ a ∈ s, g a ≤ k) (hsum : ∑ a ∈ s, g a = s.card * k) :
    ∀ a ∈ s, g a = k := by
  intro a ha
  have h1 : g a + ∑ b ∈ s.erase a, g b = ∑ b ∈ s, g b := Finset.add_sum_erase s g ha
  have h2 : ∑ b ∈ s.erase a, g b ≤ ∑ _b ∈ s.erase a, k :=
    Finset.sum_le_sum (fun b hb => hle b (Finset.mem_of_mem_erase hb))
  have h3 : (∑ _b ∈ s.erase a, k) = (s.erase a).card * k := by
    rw [Finset.sum_const, smul_eq_mul]
  have h4 : (s.erase a).card + 1 = s.card := Finset.card_erase_add_one ha
  have h5 : g a ≤ k := hle a ha
  have h6 : (s.erase a).card * k + k = s.card * k := by
    calc (s.erase a).card * k + k = ((s.erase a).card + 1) * k := (Nat.add_one_mul _ _).symm
      _ = s.card * k := by rw [h4]
  omega

private lemma disjoint_of_card_biUnion_eq {α β : Type*} [DecidableEq β] (s : Finset α)
    (f : α → Finset β) (heq : (s.biUnion f).card = ∑ a ∈ s, (f a).card) :
    ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Disjoint (f a) (f b) := by
  intro a ha b hb hab
  rw [Finset.disjoint_left]
  intro x hxa hxb
  have hsub : f a ∪ (s.erase a).biUnion f = s.biUnion f := by
    rw [← Finset.biUnion_insert, Finset.insert_erase ha]
  have hx_rem : x ∈ (s.erase a).biUnion f :=
    Finset.mem_biUnion.mpr ⟨b, Finset.mem_erase.mpr ⟨hab.symm, hb⟩, hxb⟩
  have hinter : 0 < (f a ∩ (s.erase a).biUnion f).card :=
    Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hxa, hx_rem⟩⟩
  have h1 := Finset.card_union_add_card_inter (f a) ((s.erase a).biUnion f)
  rw [hsub] at h1
  have h2 : ((s.erase a).biUnion f).card ≤ ∑ c ∈ s.erase a, (f c).card := Finset.card_biUnion_le
  have h3 : (f a).card + ∑ c ∈ s.erase a, (f c).card = ∑ c ∈ s, (f c).card :=
    Finset.add_sum_erase s (fun c => (f c).card) ha
  omega

private lemma exists_three_of_two_lt_card {α : Type*} {A : Finset α} (h : 2 < A.card) :
    ∃ x ∈ A, ∃ y ∈ A, ∃ z ∈ A, x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
  have hc1 : (A.erase x).card = A.card - 1 := Finset.card_erase_of_mem hx
  obtain ⟨y, hy1⟩ := Finset.card_pos.mp (by omega : 0 < (A.erase x).card)
  obtain ⟨hyx, hy⟩ := Finset.mem_erase.mp hy1
  have hc2 : ((A.erase x).erase y).card = (A.erase x).card - 1 := Finset.card_erase_of_mem hy1
  obtain ⟨z, hz2⟩ := Finset.card_pos.mp (by omega : 0 < ((A.erase x).erase y).card)
  obtain ⟨hzy, hz1⟩ := Finset.mem_erase.mp hz2
  obtain ⟨hzx, hz⟩ := Finset.mem_erase.mp hz1
  exact ⟨x, hx, y, hy, z, hz, hyx.symm, hzx.symm, hzy.symm⟩

private lemma row_matching_of_small_cover {E₁ E₂ : Type*} [DecidableEq E₂]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {m : ℕ} {K₁ : Set E₁} {K₂ : Set E₂} (hK₁ : Convex ℝ K₁) (hK₂ : Convex ℝ K₂)
    {X : Finset E₁} (hN₁ : NoLitTriple K₁ (X : Set E₁))
    (pt : Fin (2 * m) → E₁) (hpt_inj : Function.Injective pt)
    (hptX : ∀ v, pt v ∈ X) (hpt_front : ∀ v, pt v ∈ frontier K₁)
    (rowSet : Fin (2 * m) → Finset E₂)
    (hrow_front : ∀ v, ∀ s ∈ rowSet v, s ∈ frontier K₂)
    (hrow_ne : ∀ v, (rowSet v).Nonempty)
    {U : Finset (E₁ × E₂)} (hU_card : U.card ≤ m)
    (hU_ill : ∀ v : Fin (2 * m), ∀ s ∈ rowSet v, ∃ w ∈ U, Illuminates (K₁ ×ˢ K₂) w (pt v, s)) :
    ∃ partner : Fin (2 * m) → Fin (2 * m),
      (∀ v, partner v ≠ v) ∧
      (∀ v, partner (partner v) = v) ∧
      (∀ v, AreCompatible K₁ (pt v) (pt (partner v))) ∧
      (∀ v, IsLitSet K₂ (((rowSet v ∪ rowSet (partner v)) : Finset E₂) : Set E₂)) := by
  let rows : (E₁ × E₂) → Finset (Fin (2 * m)) := fun w =>
    Finset.univ.filter fun v => ∃ s ∈ rowSet v, Illuminates (K₁ ×ˢ K₂) w (pt v, s)
  have hrows_le : ∀ w ∈ U, (rows w).card ≤ 2 := by
    intro w _
    by_contra hgt
    obtain ⟨v₁, hv₁, v₂, hv₂, v₃, hv₃, h12, h13, h23⟩ :=
      exists_three_of_two_lt_card (by omega : 2 < (rows w).card)
    obtain ⟨_, s₁, hs₁, hw₁⟩ := Finset.mem_filter.mp hv₁
    obtain ⟨_, s₂, hs₂, hw₂⟩ := Finset.mem_filter.mp hv₂
    obtain ⟨_, s₃, hs₃, hw₃⟩ := Finset.mem_filter.mp hv₃
    have hi₁ := ((illuminates_prod_iff hK₁ hK₂ (hpt_front v₁) (hrow_front v₁ s₁ hs₁)
      w.1 w.2).mp hw₁).1
    have hi₂ := ((illuminates_prod_iff hK₁ hK₂ (hpt_front v₂) (hrow_front v₂ s₂ hs₂)
      w.1 w.2).mp hw₂).1
    have hi₃ := ((illuminates_prod_iff hK₁ hK₂ (hpt_front v₃) (hrow_front v₃ s₃ hs₃)
      w.1 w.2).mp hw₃).1
    rcases hN₁ w.1 (pt v₁) (Finset.mem_coe.mpr (hptX v₁))
      (pt v₂) (Finset.mem_coe.mpr (hptX v₂))
      (pt v₃) (Finset.mem_coe.mpr (hptX v₃)) hi₁ hi₂ hi₃ with he12 | he13 | he23
    · exact h12 (hpt_inj he12)
    · exact h13 (hpt_inj he13)
    · exact h23 (hpt_inj he23)
  have hex_w : ∀ v : Fin (2 * m), ∃ w ∈ U, v ∈ rows w := by
    intro v
    obtain ⟨s, hs⟩ := hrow_ne v
    obtain ⟨w, hwU, hw_ill⟩ := hU_ill v s hs
    exact ⟨w, hwU, Finset.mem_filter.mpr ⟨Finset.mem_univ v, s, hs, hw_ill⟩⟩
  have hbi_univ : U.biUnion rows = Finset.univ := by
    rw [Finset.eq_univ_iff_forall]
    intro v
    obtain ⟨w, hwU, hv⟩ := hex_w v
    exact Finset.mem_biUnion.mpr ⟨w, hwU, hv⟩
  have hbi_card : (U.biUnion rows).card = 2 * m := by
    rw [hbi_univ, Finset.card_fin]
  have hbi_le : (U.biUnion rows).card ≤ ∑ w ∈ U, (rows w).card := Finset.card_biUnion_le
  have hsum_le : (∑ w ∈ U, (rows w).card) ≤ U.card * 2 := by
    calc (∑ w ∈ U, (rows w).card) ≤ ∑ _w ∈ U, 2 := Finset.sum_le_sum hrows_le
      _ = U.card * 2 := by rw [Finset.sum_const, smul_eq_mul]
  have hsum_eq : (∑ w ∈ U, (rows w).card) = U.card * 2 := by omega
  have hbi_eq : (U.biUnion rows).card = ∑ w ∈ U, (rows w).card := by omega
  have hrows_eq2 : ∀ w ∈ U, (rows w).card = 2 :=
    card_eq_of_sum_eq U (fun w => (rows w).card) 2 hrows_le hsum_eq
  have hdisj : ∀ w₁ ∈ U, ∀ w₂ ∈ U, w₁ ≠ w₂ → Disjoint (rows w₁) (rows w₂) :=
    disjoint_of_card_biUnion_eq U rows hbi_eq
  choose wOf hwOf_mem hv_in_wOf using hex_w
  have hw_unique : ∀ v w, w ∈ U → v ∈ rows w → w = wOf v := by
    intro v w hw hv
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj w hw (wOf v) (hwOf_mem v) hne) hv (hv_in_wOf v)
  have hex_u : ∀ v : Fin (2 * m), ∃ u, u ∈ (rows (wOf v)).erase v := by
    intro v
    have hc : ((rows (wOf v)).erase v).card = 1 := by
      rw [Finset.card_erase_of_mem (hv_in_wOf v), hrows_eq2 (wOf v) (hwOf_mem v)]
    exact Finset.card_pos.mp (by omega)
  choose partner hpartner_erase using hex_u
  have hpartner_ne : ∀ v, partner v ≠ v := fun v => (Finset.mem_erase.mp (hpartner_erase v)).1
  have hpartner_in : ∀ v, partner v ∈ rows (wOf v) :=
    fun v => (Finset.mem_erase.mp (hpartner_erase v)).2
  have hrows_pair : ∀ v, rows (wOf v) = {v, partner v} := by
    intro v
    have hsub : ({v, partner v} : Finset (Fin (2 * m))) ⊆ rows (wOf v) := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact hv_in_wOf z
      · rw [Finset.mem_singleton.mp hz']; exact hpartner_in v
    have hc1 : ({v, partner v} : Finset (Fin (2 * m))).card = 2 :=
      Finset.card_pair (hpartner_ne v).symm
    have hc2 : (rows (wOf v)).card = 2 := hrows_eq2 (wOf v) (hwOf_mem v)
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  have hwOf_partner : ∀ v, wOf (partner v) = wOf v := fun v =>
    (hw_unique (partner v) (wOf v) (hwOf_mem v) (hpartner_in v)).symm
  have hpartner_inv : ∀ v, partner (partner v) = v := by
    intro v
    have hin : partner (partner v) ∈ rows (wOf v) := by
      rw [← hwOf_partner v]
      exact hpartner_in (partner v)
    rw [hrows_pair v] at hin
    rcases Finset.mem_insert.mp hin with h | h
    · exact h
    · exact False.elim (hpartner_ne (partner v) (Finset.mem_singleton.mp h))
  refine ⟨partner, hpartner_ne, hpartner_inv, ?_, ?_⟩
  · intro v
    obtain ⟨_, s₁, hs₁, hw₁⟩ := Finset.mem_filter.mp (hv_in_wOf v)
    obtain ⟨_, s₂, hs₂, hw₂⟩ := Finset.mem_filter.mp (hpartner_in v)
    have hi₁ := ((illuminates_prod_iff hK₁ hK₂ (hpt_front v) (hrow_front v s₁ hs₁)
      (wOf v).1 (wOf v).2).mp hw₁).1
    have hi₂ := ((illuminates_prod_iff hK₁ hK₂ (hpt_front (partner v))
      (hrow_front (partner v) s₂ hs₂) (wOf v).1 (wOf v).2).mp hw₂).1
    exact ⟨fun heq => hpartner_ne v (hpt_inj heq.symm), (wOf v).1, hi₁, hi₂⟩
  · intro v
    refine ⟨(wOf v).2, fun s hs => ?_⟩
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hs) with hsv | hsp
    · obtain ⟨w, hwU, hw_ill⟩ := hU_ill v s hsv
      have hv_w : v ∈ rows w := Finset.mem_filter.mpr ⟨Finset.mem_univ v, s, hsv, hw_ill⟩
      have heq : w = wOf v := hw_unique v w hwU hv_w
      rw [heq] at hw_ill
      exact ((illuminates_prod_iff hK₁ hK₂ (hpt_front v) (hrow_front v s hsv)
        (wOf v).1 (wOf v).2).mp hw_ill).2
    · obtain ⟨w, hwU, hw_ill⟩ := hU_ill (partner v) s hsp
      have hp_w : partner v ∈ rows w :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, s, hsp, hw_ill⟩
      have heq : w = wOf v := (hw_unique (partner v) w hwU hp_w).trans (hwOf_partner v)
      rw [heq] at hw_ill
      exact ((illuminates_prod_iff hK₁ hK₂ (hpt_front (partner v))
        (hrow_front (partner v) s hsp) (wOf v).1 (wOf v).2).mp hw_ill).2

private lemma exists_pair_row_light {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {K₁ : Set E₁} {K₂ : Set E₂} (hK₁ : Convex ℝ K₁) (hK₂ : Convex ℝ K₂)
    {x₁ x₂ : E₁} (hx₁ : x₁ ∈ frontier K₁) (hx₂ : x₂ ∈ frontier K₁)
    (hcompat : AreCompatible K₁ x₁ x₂)
    {A : Finset E₂} (hA_front : ∀ s ∈ A, s ∈ frontier K₂) (hA_lit : IsLitSet K₂ (A : Set E₂)) :
    ∃ w : E₁ × E₂, ∀ s ∈ A,
      Illuminates (K₁ ×ˢ K₂) w (x₁, s) ∧ Illuminates (K₁ ×ˢ K₂) w (x₂, s) := by
  obtain ⟨_, u₁, hu₁x₁, hu₁x₂⟩ := hcompat
  obtain ⟨u₂, hu₂⟩ := hA_lit
  refine ⟨(u₁, u₂), fun s hs => ?_⟩
  have hsF := hA_front s hs
  have hs2 := hu₂ s (Finset.mem_coe.mpr hs)
  exact ⟨(illuminates_prod_iff hK₁ hK₂ hx₁ hsF u₁ u₂).mpr ⟨hu₁x₁, hs2⟩,
         (illuminates_prod_iff hK₁ hK₂ hx₂ hsF u₁ u₂).mpr ⟨hu₁x₂, hs2⟩⟩

private lemma unpack_not_laminar {E : Type*} [DecidableEq E] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K₂ : Set E} {S : Finset E} {a c : E}
    (hBad : ¬ (Disjoint (maximalLitSets K₂ S a) (maximalLitSets K₂ S c) ∨
      maximalLitSets K₂ S a ⊆ maximalLitSets K₂ S c ∨
      maximalLitSets K₂ S c ⊆ maximalLitSets K₂ S a)) :
    a ≠ c ∧
    IsLitSet K₂ (({a, c} : Finset E) : Set E) ∧
    (∃ D : Finset E, D ∈ maximalLitSets K₂ S a ∧ c ∉ D) ∧
    (∃ E' : Finset E, E' ∈ maximalLitSets K₂ S c ∧ a ∉ E') := by
  have hNotDisj : ¬ Disjoint (maximalLitSets K₂ S a) (maximalLitSets K₂ S c) :=
    fun h => hBad (Or.inl h)
  have hNotSub1 : ¬ (maximalLitSets K₂ S a ⊆ maximalLitSets K₂ S c) :=
    fun h => hBad (Or.inr (Or.inl h))
  have hNotSub2 : ¬ (maximalLitSets K₂ S c ⊆ maximalLitSets K₂ S a) :=
    fun h => hBad (Or.inr (Or.inr h))
  have ⟨M₀, hM₀a, hM₀c⟩ :
      ∃ M₀, M₀ ∈ maximalLitSets K₂ S a ∧ M₀ ∈ maximalLitSets K₂ S c := by
    by_contra h
    apply hNotDisj
    rw [Set.disjoint_left]
    exact fun M h1 h2 => h ⟨M, h1, h2⟩
  have ⟨D, hDa, hDc⟩ :
      ∃ D, D ∈ maximalLitSets K₂ S a ∧ D ∉ maximalLitSets K₂ S c := by
    by_contra h
    apply hNotSub1
    exact fun D h1 => Classical.byContradiction fun h2 => h ⟨D, h1, h2⟩
  have ⟨E', hEc, hEa⟩ :
      ∃ E', E' ∈ maximalLitSets K₂ S c ∧ E' ∉ maximalLitSets K₂ S a := by
    by_contra h
    apply hNotSub2
    exact fun E' h1 => Classical.byContradiction fun h2 => h ⟨E', h1, h2⟩
  have hc_not_D : c ∉ D := fun hcD => hDc ⟨hDa.1, hcD, hDa.2.2.1, hDa.2.2.2⟩
  have ha_not_E : a ∉ E' := fun haE => hEa ⟨hEc.1, haE, hEc.2.2.1, hEc.2.2.2⟩
  have hac : a ≠ c := fun h => hc_not_D (h ▸ hDa.2.1)
  have hac_lit : IsLitSet K₂ (({a, c} : Finset E) : Set E) := by
    obtain ⟨u, hu⟩ := hM₀a.2.2.1
    refine ⟨u, fun s hs => ?_⟩
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hs) with rfl | hs'
    · exact hu s (Finset.mem_coe.mpr hM₀a.2.1)
    · rw [Finset.mem_singleton.mp hs']
      exact hu c (Finset.mem_coe.mpr hM₀c.2.1)
  exact ⟨hac, hac_lit, ⟨D, hDa, hc_not_D⟩, ⟨E', hEc, ha_not_E⟩⟩

private lemma adj6_neighbors_0 (u : Fin 6) (h : adj6Bool 0 u = true) :
    u = 1 ∨ u = 5 := by
  fin_cases u
  · cases h
  · exact Or.inl rfl
  · cases h
  · cases h
  · cases h
  · exact Or.inr rfl

private lemma adj6_neighbors_2 (u : Fin 6) (h : adj6Bool 2 u = true) :
    u = 1 ∨ u = 3 := by
  fin_cases u
  · cases h
  · exact Or.inl rfl
  · cases h
  · exact Or.inr rfl
  · cases h
  · cases h

private lemma adj6_neighbors_5 (u : Fin 6) (h : adj6Bool 5 u = true) :
    u = 0 ∨ u = 1 ∨ u = 4 := by
  fin_cases u
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · cases h
  · cases h
  · exact Or.inr (Or.inr rfl)
  · cases h

private lemma laminar_necessity6 {d₂ : ℕ} {K₂ : Set (Fin d₂ → ℝ)}
    (hK₂ : IsConvexBody K₂) {S : Finset (Fin d₂ → ℝ)}
    (hS : (S : Set (Fin d₂ → ℝ)) ⊆ frontier K₂)
    (hRed : ∀ Y : Finset ((Fin exampleDim6 → ℝ) × (Fin d₂ → ℝ)), Y ⊆ exampleSet6 ×ˢ S →
      HasReduction (exampleBody6 ×ˢ K₂) Y) :
    IsLaminarMaxLit K₂ S := by
  obtain ⟨hK6, hF6, _, _, hN6⟩ := example6_valid
  intro a haS c hcS
  by_contra hBad
  obtain ⟨hac, hac_lit, ⟨D, hDa, hc_not_D⟩, ⟨E', hEc, ha_not_E⟩⟩ := unpack_not_laminar hBad
  let rowSet : Fin 6 → Finset (Fin d₂ → ℝ) := fun v =>
    if v = 0 then D
    else if v = 1 then {a}
    else if v = 2 then {c}
    else if v = 3 then {c}
    else if v = 4 then E'
    else {a, c}
  have hrow_sub : ∀ v, rowSet v ⊆ S := by
    intro v s hs
    fin_cases v <;> dsimp [rowSet] at hs
    · exact hDa.1 hs
    · rw [Finset.mem_singleton.mp hs]; exact haS
    · rw [Finset.mem_singleton.mp hs]; exact hcS
    · rw [Finset.mem_singleton.mp hs]; exact hcS
    · exact hEc.1 hs
    · rcases Finset.mem_insert.mp hs with rfl | hs'
      · exact haS
      · rw [Finset.mem_singleton.mp hs']; exact hcS
  have hrow_ne : ∀ v, (rowSet v).Nonempty := by
    intro v
    fin_cases v <;> dsimp [rowSet]
    · exact ⟨a, hDa.2.1⟩
    · exact ⟨a, Finset.mem_singleton_self a⟩
    · exact ⟨c, Finset.mem_singleton_self c⟩
    · exact ⟨c, Finset.mem_singleton_self c⟩
    · exact ⟨c, hEc.2.1⟩
    · exact ⟨a, Finset.mem_insert_self a {c}⟩
  let Y : Finset ((Fin 19 → ℝ) × (Fin d₂ → ℝ)) :=
    Finset.univ.biUnion fun v : Fin 6 => (rowSet v).image fun s => (examplePoint6 v, s)
  have hmemY_iff : ∀ v s, (examplePoint6 v, s) ∈ Y ↔ s ∈ rowSet v := by
    intro v s
    constructor
    · intro hp
      obtain ⟨v', _, hp'⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨s', hs', heq⟩ := Finset.mem_image.mp hp'
      obtain ⟨hpt, rfl⟩ := Prod.mk.inj heq
      rw [← examplePoint6_injective hpt]
      exact hs'
    · intro hs
      exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, Finset.mem_image.mpr ⟨s, hs, rfl⟩⟩
  have hptX : ∀ v : Fin 6, examplePoint6 v ∈ exampleSet6 := fun v =>
    Finset.mem_image_of_mem examplePoint6 (Finset.mem_univ v)
  have hptF : ∀ v : Fin 6, examplePoint6 v ∈ frontier exampleBody6 := fun v =>
    hF6 (Finset.mem_coe.mpr (hptX v))
  have hY_sub : Y ⊆ exampleSet6 ×ˢ S := by
    intro p hp
    obtain ⟨v, _, hp'⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hp'
    exact Finset.mem_product.mpr ⟨hptX v, hrow_sub v hs⟩
  have hY_front : ∀ p ∈ Y, p.1 ∈ frontier exampleBody6 ∧ p.2 ∈ frontier K₂ := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp (hY_sub hp)
    exact ⟨hF6 (Finset.mem_coe.mpr hp1), hS (Finset.mem_coe.mpr hp2)⟩
  have hneY := exists_prod_cover hK6 hK₂ Y hY_front
  have hY_ge4 : 4 ≤ minLights (exampleBody6 ×ˢ K₂) (Y : Set ((Fin 19 → ℝ) × (Fin d₂ → ℝ))) := by
    refine le_minLights_of_forall hneY 4 fun U hU_ill => ?_
    by_contra hlt
    have hU3 : U.card ≤ 3 := by omega
    obtain ⟨partner, _, hinv, hcompat, hlit⟩ :=
      row_matching_of_small_cover (m := 3) hK6.1 hK₂.1 hN6 examplePoint6 examplePoint6_injective
        hptX hptF rowSet (fun v s hs => hS (Finset.mem_coe.mpr (hrow_sub v hs))) hrow_ne hU3
        (fun v s hs => hU_ill (examplePoint6 v, s) (Finset.mem_coe.mpr ((hmemY_iff v s).mpr hs)))
    have hp0 : partner 0 = 1 ∨ partner 0 = 5 :=
      adj6_neighbors_0 (partner 0) ((adj6Bool_eq_true_iff 0 (partner 0)).mpr (hcompat 0))
    rcases hp0 with hp0_1 | hp0_5
    · have hp1_0 : partner 1 = 0 := by rw [← hp0_1, hinv 0]
      have hp2 : partner 2 = 1 ∨ partner 2 = 3 :=
        adj6_neighbors_2 (partner 2) ((adj6Bool_eq_true_iff 2 (partner 2)).mpr (hcompat 2))
      rcases hp2 with hp2_1 | hp2_3
      · have h20 : (2 : Fin 6) = 0 := by rw [← hinv 2, hp2_1, hp1_0]
        exact (by decide : (2 : Fin 6) ≠ 0) h20
      · have hp5 : partner 5 = 0 ∨ partner 5 = 1 ∨ partner 5 = 4 :=
          adj6_neighbors_5 (partner 5) ((adj6Bool_eq_true_iff 5 (partner 5)).mpr (hcompat 5))
        rcases hp5 with hp5_0 | hp5_1 | hp5_4
        · have h51 : (5 : Fin 6) = 1 := by rw [← hinv 5, hp5_0, hp0_1]
          exact (by decide : (5 : Fin 6) ≠ 1) h51
        · have h50 : (5 : Fin 6) = 0 := by rw [← hinv 5, hp5_1, hp1_0]
          exact (by decide : (5 : Fin 6) ≠ 0) h50
        · have h54_lit := hlit 5
          rw [hp5_4] at h54_lit
          obtain ⟨u₂, hu₂⟩ := h54_lit
          have hsub_S : insert a E' ⊆ S := Finset.insert_subset_iff.mpr ⟨haS, hEc.1⟩
          have hins_lit : IsLitSet K₂ ((insert a E' : Finset (Fin d₂ → ℝ)) : Set (Fin d₂ → ℝ)) := by
            refine ⟨u₂, fun s hs => hu₂ s (Finset.mem_coe.mpr (Finset.mem_union.mpr ?_))⟩
            rcases Finset.mem_insert.mp (Finset.mem_coe.mp hs) with rfl | hs'
            · exact Or.inl (by dsimp [rowSet]; exact Finset.mem_insert_self s {c})
            · exact Or.inr (by dsimp [rowSet]; exact hs')
          have heq : insert a E' = E' :=
            hEc.2.2.2 (insert a E') hsub_S hins_lit (Finset.subset_insert a E')
          exact ha_not_E (heq ▸ Finset.mem_insert_self a E')
    · have h05_lit := hlit 0
      rw [hp0_5] at h05_lit
      obtain ⟨u₂, hu₂⟩ := h05_lit
      have hsub_S : insert c D ⊆ S := Finset.insert_subset_iff.mpr ⟨hcS, hDa.1⟩
      have hins_lit : IsLitSet K₂ ((insert c D : Finset (Fin d₂ → ℝ)) : Set (Fin d₂ → ℝ)) := by
        refine ⟨u₂, fun s hs => hu₂ s (Finset.mem_coe.mpr (Finset.mem_union.mpr ?_))⟩
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hs) with rfl | hs'
        · exact Or.inr (by dsimp [rowSet]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self s))
        · exact Or.inl (by dsimp [rowSet]; exact hs')
      have heq : insert c D = D :=
        hDa.2.2.2 (insert c D) hsub_S hins_lit (Finset.subset_insert c D)
      exact hc_not_D (heq ▸ Finset.mem_insert_self c D)
  obtain ⟨R, hRY, hm_eq, hNR⟩ := hRed Y hY_sub
  have hc6 : ∀ u v : Fin 6, adj6Bool u v = true →
      AreCompatible exampleBody6 (examplePoint6 u) (examplePoint6 v) :=
    fun u v h => (adj6Bool_eq_true_iff u v).mp h
  have ha_lit : IsLitSet K₂ (({a} : Finset (Fin d₂ → ℝ)) : Set (Fin d₂ → ℝ)) := by
    obtain ⟨u, hu⟩ := illuminates_of_mem_frontier hK₂.2.2 (hS (Finset.mem_coe.mpr haS))
    exact ⟨u, fun s hs => by rw [Finset.mem_singleton.mp (Finset.mem_coe.mp hs)]; exact hu⟩
  have hc_lit : IsLitSet K₂ (({c} : Finset (Fin d₂ → ℝ)) : Set (Fin d₂ → ℝ)) := by
    obtain ⟨u, hu⟩ := illuminates_of_mem_frontier hK₂.2.2 (hS (Finset.mem_coe.mpr hcS))
    exact ⟨u, fun s hs => by rw [Finset.mem_singleton.mp (Finset.mem_coe.mp hs)]; exact hu⟩
  have hnot_all3 : ¬ ((examplePoint6 5, a) ∈ R ∧ (examplePoint6 5, c) ∈ R ∧
      (examplePoint6 1, a) ∈ R) := by
    rintro ⟨h1, h2, h3⟩
    obtain ⟨w, hw⟩ := exists_pair_row_light hK6.1 hK₂.1 (hptF 5) (hptF 1)
      (hc6 5 1 rfl) (A := {a, c})
      (fun s hs => hS (Finset.mem_coe.mpr (hrow_sub 5 hs))) hac_lit
    have hw_a := hw a (Finset.mem_insert_self a {c})
    have hw_c := hw c (Finset.mem_insert_of_mem (Finset.mem_singleton_self c))
    rcases hNR w (examplePoint6 5, a) (Finset.mem_coe.mpr h1)
      (examplePoint6 5, c) (Finset.mem_coe.mpr h2)
      (examplePoint6 1, a) (Finset.mem_coe.mpr h3) hw_a.1 hw_c.1 hw_a.2 with heq | heq | heq
    · exact hac (Prod.mk.inj heq).2
    · exact (by decide : (5 : Fin 6) ≠ 1) (examplePoint6_injective (Prod.mk.inj heq).1)
    · exact (by decide : (5 : Fin 6) ≠ 1) (examplePoint6_injective (Prod.mk.inj heq).1)
  have hR_le3 : minLights (exampleBody6 ×ˢ K₂) (R : Set ((Fin 19 → ℝ) × (Fin d₂ → ℝ))) ≤ 3 := by
    by_cases h5c : (examplePoint6 5, c) ∉ R
    · obtain ⟨w1, hw1⟩ := exists_pair_row_light hK6.1 hK₂.1 (hptF 5) (hptF 0)
        (hc6 5 0 rfl) (A := D) (fun s hs => hS (Finset.mem_coe.mpr (hDa.1 hs))) hDa.2.2.1
      obtain ⟨w2, hw2⟩ := exists_pair_row_light hK6.1 hK₂.1 (hptF 1) (hptF 2)
        (hc6 1 2 rfl) (A := {a, c}) (fun s hs => hS (Finset.mem_coe.mpr (hrow_sub 5 hs))) hac_lit
      obtain ⟨w3, hw3⟩ := exists_pair_row_light hK6.1 hK₂.1 (hptF 3) (hptF 4)
        (hc6 3 4 rfl) (A := E') (fun s hs => hS (Finset.mem_coe.mpr (hEc.1 hs))) hEc.2.2.1
      refine minLights_le_of_cover (U := {w1, w2, w3}) Finset.card_le_three ?_
      intro p hp
      have hpR : p ∈ R := Finset.mem_coe.mp hp
      obtain ⟨v, _, hp'⟩ := Finset.mem_biUnion.mp (hRY hpR)
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hp'
      fin_cases v <;> dsimp [rowSet] at hs
      · exact ⟨w1, by simp, (hw1 s hs).2⟩
      · rw [Finset.mem_singleton.mp hs]
        exact ⟨w2, by simp, (hw2 a (Finset.mem_insert_self a {c})).1⟩
      · rw [Finset.mem_singleton.mp hs]
        exact ⟨w2, by simp, (hw2 c (Finset.mem_insert_of_mem (Finset.mem_singleton_self c))).2⟩
      · rw [Finset.mem_singleton.mp hs]
        exact ⟨w3, by simp, (hw3 c hEc.2.1).1⟩
      · exact ⟨w3, by simp, (hw3 s hs).2⟩
      · rcases Finset.mem_insert.mp hs with rfl | hs'
        · exact ⟨w1, by simp, (hw1 s hDa.2.1).1⟩
        · rw [Finset.mem_singleton.mp hs'] at hpR
          exact False.elim (h5c hpR)
    · by_cases h5a : (examplePoint6 5, a) ∉ R
      · obtain ⟨w1, hw1⟩ := exists_pair_row_light hK6.1 hK₂.1 (hptF 0) (hptF 1)
          (hc6 0 1 rfl) (A := D) (fun s hs => hS (Finset.mem_coe.mpr (hDa.1 hs))) hDa.2.2.1
        obtain ⟨w2, hw2⟩ := exists_pair_row_light hK6.1 hK₂.1 (hptF 2) (hptF 3)
          (hc6 2 3 rfl) (A := {c}) (fun s hs => hS (Finset.mem_coe.mpr (hrow_sub 2 hs))) hc_lit
        obtain ⟨w3, hw3⟩ := exists_pair_row_light hK6.1 hK₂.1 (hptF 4) (hptF 5)
          (hc6 4 5 rfl) (A := E') (fun s hs => hS (Finset.mem_coe.mpr (hEc.1 hs))) hEc.2.2.1
        refine minLights_le_of_cover (U := {w1, w2, w3}) Finset.card_le_three ?_
        intro p hp
        have hpR : p ∈ R := Finset.mem_coe.mp hp
        obtain ⟨v, _, hp'⟩ := Finset.mem_biUnion.mp (hRY hpR)
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hp'
        fin_cases v <;> dsimp [rowSet] at hs
        · exact ⟨w1, by simp, (hw1 s hs).1⟩
        · rw [Finset.mem_singleton.mp hs]
          exact ⟨w1, by simp, (hw1 a hDa.2.1).2⟩
        · exact ⟨w2, by simp, (hw2 s hs).1⟩
        · exact ⟨w2, by simp, (hw2 s hs).2⟩
        · exact ⟨w3, by simp, (hw3 s hs).1⟩
        · rcases Finset.mem_insert.mp hs with rfl | hs'
          · exact False.elim (h5a hpR)
          · rw [Finset.mem_singleton.mp hs']
            exact ⟨w3, by simp, (hw3 c hEc.2.1).2⟩
      · have h1a : (examplePoint6 1, a) ∉ R := fun h1a =>
          hnot_all3 ⟨Classical.not_not.mp h5a, Classical.not_not.mp h5c, h1a⟩
        obtain ⟨w1, hw1⟩ := exists_pair_row_light hK6.1 hK₂.1 (hptF 5) (hptF 0)
          (hc6 5 0 rfl) (A := D) (fun s hs => hS (Finset.mem_coe.mpr (hDa.1 hs))) hDa.2.2.1
        obtain ⟨w2, hw2⟩ := exists_pair_row_light hK6.1 hK₂.1 (hptF 2) (hptF 3)
          (hc6 2 3 rfl) (A := {c}) (fun s hs => hS (Finset.mem_coe.mpr (hrow_sub 2 hs))) hc_lit
        obtain ⟨w3, hw3⟩ := exists_pair_row_light hK6.1 hK₂.1 (hptF 4) (hptF 5)
          (hc6 4 5 rfl) (A := E') (fun s hs => hS (Finset.mem_coe.mpr (hEc.1 hs))) hEc.2.2.1
        refine minLights_le_of_cover (U := {w1, w2, w3}) Finset.card_le_three ?_
        intro p hp
        have hpR : p ∈ R := Finset.mem_coe.mp hp
        obtain ⟨v, _, hp'⟩ := Finset.mem_biUnion.mp (hRY hpR)
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hp'
        fin_cases v <;> dsimp [rowSet] at hs
        · exact ⟨w1, by simp, (hw1 s hs).2⟩
        · rw [Finset.mem_singleton.mp hs] at hpR
          exact False.elim (h1a hpR)
        · exact ⟨w2, by simp, (hw2 s hs).1⟩
        · exact ⟨w2, by simp, (hw2 s hs).2⟩
        · exact ⟨w3, by simp, (hw3 s hs).1⟩
        · rcases Finset.mem_insert.mp hs with rfl | hs'
          · exact ⟨w1, by simp, (hw1 s hDa.2.1).1⟩
          · rw [Finset.mem_singleton.mp hs']
            exact ⟨w3, by simp, (hw3 c hEc.2.1).2⟩
  omega

private lemma noLitTriple_of_isTriangleFree {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {X : Finset E} (hTF : IsTriangleFree (compatGraph K X)) :
    NoLitTriple K (X : Set E) := by
  intro u x hx y hy z hz hux huy huz
  by_contra hnot
  have hxy : x ≠ y := fun h => hnot (Or.inl h)
  have hxz : x ≠ z := fun h => hnot (Or.inr (Or.inl h))
  have hyz : y ≠ z := fun h => hnot (Or.inr (Or.inr h))
  have hxX : x ∈ X := Finset.mem_coe.mp hx
  have hyX : y ∈ X := Finset.mem_coe.mp hy
  have hzX : z ∈ X := Finset.mem_coe.mp hz
  exact hTF ⟨x, hxX⟩ ⟨y, hyX⟩ ⟨z, hzX⟩ ⟨hxy, u, hux, huy⟩ ⟨hyz, u, huy, huz⟩ ⟨hxz, u, hux, huz⟩

private lemma adj8_neighbors_0 (u : Fin 8) (h : adj8Bool 0 u = true) :
    u = 1 ∨ u = 7 := by
  fin_cases u
  · cases h
  · exact Or.inl rfl
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · exact Or.inr rfl

private lemma adj8_neighbors_2 (u : Fin 8) (h : adj8Bool 2 u = true) :
    u = 1 ∨ u = 3 := by
  fin_cases u
  · cases h
  · exact Or.inl rfl
  · cases h
  · exact Or.inr rfl
  · cases h
  · cases h
  · cases h
  · cases h

private lemma adj8_neighbors_7 (u : Fin 8) (h : adj8Bool 7 u = true) :
    u = 0 ∨ u = 3 ∨ u = 6 := by
  fin_cases u
  · exact Or.inl rfl
  · cases h
  · cases h
  · exact Or.inr (Or.inl rfl)
  · cases h
  · cases h
  · exact Or.inr (Or.inr rfl)
  · cases h

private lemma laminar_necessity8 {d₂ : ℕ} {K₂ : Set (Fin d₂ → ℝ)}
    (hK₂ : IsConvexBody K₂) {S : Finset (Fin d₂ → ℝ)}
    (hS : (S : Set (Fin d₂ → ℝ)) ⊆ frontier K₂)
    (hRed : ∀ Y : Finset ((Fin exampleDim8 → ℝ) × (Fin d₂ → ℝ)), Y ⊆ exampleSet8 ×ˢ S →
      HasReduction (exampleBody8 ×ˢ K₂) Y) :
    IsLaminarMaxLit K₂ S := by
  obtain ⟨hK8, hF8, _, _, hTF8⟩ := example8_valid
  have hN8 : NoLitTriple exampleBody8 (exampleSet8 : Set (Fin 38 → ℝ)) :=
    noLitTriple_of_isTriangleFree hTF8
  intro a haS c hcS
  by_contra hBad
  obtain ⟨hac, hac_lit, ⟨D, hDa, hc_not_D⟩, ⟨E', hEc, ha_not_E⟩⟩ := unpack_not_laminar hBad
  let rowSet : Fin 8 → Finset (Fin d₂ → ℝ) := fun v =>
    if v = 0 then D
    else if v = 1 then {a}
    else if v = 2 then {a}
    else if v = 3 then {a}
    else if v = 4 then {c}
    else if v = 5 then {c}
    else if v = 6 then E'
    else {a, c}
  have hrow_sub : ∀ v, rowSet v ⊆ S := by
    intro v s hs
    fin_cases v <;> dsimp [rowSet] at hs
    · exact hDa.1 hs
    · rw [Finset.mem_singleton.mp hs]; exact haS
    · rw [Finset.mem_singleton.mp hs]; exact haS
    · rw [Finset.mem_singleton.mp hs]; exact haS
    · rw [Finset.mem_singleton.mp hs]; exact hcS
    · rw [Finset.mem_singleton.mp hs]; exact hcS
    · exact hEc.1 hs
    · rcases Finset.mem_insert.mp hs with rfl | hs'
      · exact haS
      · rw [Finset.mem_singleton.mp hs']; exact hcS
  have hrow_ne : ∀ v, (rowSet v).Nonempty := by
    intro v
    fin_cases v <;> dsimp [rowSet]
    · exact ⟨a, hDa.2.1⟩
    · exact ⟨a, Finset.mem_singleton_self a⟩
    · exact ⟨a, Finset.mem_singleton_self a⟩
    · exact ⟨a, Finset.mem_singleton_self a⟩
    · exact ⟨c, Finset.mem_singleton_self c⟩
    · exact ⟨c, Finset.mem_singleton_self c⟩
    · exact ⟨c, hEc.2.1⟩
    · exact ⟨a, Finset.mem_insert_self a {c}⟩
  let Y : Finset ((Fin 38 → ℝ) × (Fin d₂ → ℝ)) :=
    Finset.univ.biUnion fun v : Fin 8 => (rowSet v).image fun s => (examplePoint8 v, s)
  have hptX : ∀ v : Fin 8, examplePoint8 v ∈ exampleSet8 := fun v =>
    Finset.mem_image_of_mem examplePoint8 (Finset.mem_univ v)
  have hptF : ∀ v : Fin 8, examplePoint8 v ∈ frontier exampleBody8 := fun v =>
    hF8 (Finset.mem_coe.mpr (hptX v))
  have hY_sub : Y ⊆ exampleSet8 ×ˢ S := by
    intro p hp
    obtain ⟨v, _, hp'⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hp'
    exact Finset.mem_product.mpr ⟨hptX v, hrow_sub v hs⟩
  have hY_front : ∀ p ∈ Y, p.1 ∈ frontier exampleBody8 ∧ p.2 ∈ frontier K₂ := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp (hY_sub hp)
    exact ⟨hF8 (Finset.mem_coe.mpr hp1), hS (Finset.mem_coe.mpr hp2)⟩
  have hneY := exists_prod_cover hK8 hK₂ Y hY_front
  have hY_ge5 : 5 ≤ minLights (exampleBody8 ×ˢ K₂) (Y : Set ((Fin 38 → ℝ) × (Fin d₂ → ℝ))) := by
    refine le_minLights_of_forall hneY 5 fun U hU_ill => ?_
    by_contra hlt
    have hU4 : U.card ≤ 4 := by omega
    obtain ⟨partner, _, hinv, hcompat, hlit⟩ :=
      row_matching_of_small_cover (m := 4) hK8.1 hK₂.1 hN8 examplePoint8 examplePoint8_injective
        hptX hptF rowSet (fun v s hs => hS (Finset.mem_coe.mpr (hrow_sub v hs))) hrow_ne hU4
        (fun v s hs => hU_ill (examplePoint8 v, s)
          (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v,
            Finset.mem_image.mpr ⟨s, hs, rfl⟩⟩)))
    have hp0 : partner 0 = 1 ∨ partner 0 = 7 :=
      adj8_neighbors_0 (partner 0) ((adj8Bool_eq_true_iff 0 (partner 0)).mpr (hcompat 0))
    rcases hp0 with hp0_1 | hp0_7
    · have hp1_0 : partner 1 = 0 := by rw [← hp0_1, hinv 0]
      have hp2 : partner 2 = 1 ∨ partner 2 = 3 :=
        adj8_neighbors_2 (partner 2) ((adj8Bool_eq_true_iff 2 (partner 2)).mpr (hcompat 2))
      rcases hp2 with hp2_1 | hp2_3
      · have h20 : (2 : Fin 8) = 0 := by rw [← hinv 2, hp2_1, hp1_0]
        exact (by decide : (2 : Fin 8) ≠ 0) h20
      · have hp3_2 : partner 3 = 2 := by rw [← hp2_3, hinv 2]
        have hp7 : partner 7 = 0 ∨ partner 7 = 3 ∨ partner 7 = 6 :=
          adj8_neighbors_7 (partner 7) ((adj8Bool_eq_true_iff 7 (partner 7)).mpr (hcompat 7))
        rcases hp7 with hp7_0 | hp7_3 | hp7_6
        · have h71 : (7 : Fin 8) = 1 := by rw [← hinv 7, hp7_0, hp0_1]
          exact (by decide : (7 : Fin 8) ≠ 1) h71
        · have h72 : (7 : Fin 8) = 2 := by rw [← hinv 7, hp7_3, hp3_2]
          exact (by decide : (7 : Fin 8) ≠ 2) h72
        · have h76_lit := hlit 7
          rw [hp7_6] at h76_lit
          obtain ⟨u₂, hu₂⟩ := h76_lit
          have hsub_S : insert a E' ⊆ S := Finset.insert_subset_iff.mpr ⟨haS, hEc.1⟩
          have hins_lit : IsLitSet K₂ ((insert a E' : Finset (Fin d₂ → ℝ)) : Set (Fin d₂ → ℝ)) := by
            refine ⟨u₂, fun s hs => hu₂ s (Finset.mem_coe.mpr (Finset.mem_union.mpr ?_))⟩
            rcases Finset.mem_insert.mp (Finset.mem_coe.mp hs) with rfl | hs'
            · exact Or.inl (by dsimp [rowSet]; exact Finset.mem_insert_self s {c})
            · exact Or.inr (by dsimp [rowSet]; exact hs')
          have heq : insert a E' = E' :=
            hEc.2.2.2 (insert a E') hsub_S hins_lit (Finset.subset_insert a E')
          exact ha_not_E (heq ▸ Finset.mem_insert_self a E')
    · have h07_lit := hlit 0
      rw [hp0_7] at h07_lit
      obtain ⟨u₂, hu₂⟩ := h07_lit
      have hsub_S : insert c D ⊆ S := Finset.insert_subset_iff.mpr ⟨hcS, hDa.1⟩
      have hins_lit : IsLitSet K₂ ((insert c D : Finset (Fin d₂ → ℝ)) : Set (Fin d₂ → ℝ)) := by
        refine ⟨u₂, fun s hs => hu₂ s (Finset.mem_coe.mpr (Finset.mem_union.mpr ?_))⟩
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hs) with rfl | hs'
        · exact Or.inr (by dsimp [rowSet]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self s))
        · exact Or.inl (by dsimp [rowSet]; exact hs')
      have heq : insert c D = D :=
        hDa.2.2.2 (insert c D) hsub_S hins_lit (Finset.subset_insert c D)
      exact hc_not_D (heq ▸ Finset.mem_insert_self c D)
  obtain ⟨R, hRY, hm_eq, hNR⟩ := hRed Y hY_sub
  have hc8 : ∀ u v : Fin 8, adj8Bool u v = true →
      AreCompatible exampleBody8 (examplePoint8 u) (examplePoint8 v) :=
    fun u v h => (adj8Bool_eq_true_iff u v).mp h
  have ha_lit : IsLitSet K₂ (({a} : Finset (Fin d₂ → ℝ)) : Set (Fin d₂ → ℝ)) := by
    obtain ⟨u, hu⟩ := illuminates_of_mem_frontier hK₂.2.2 (hS (Finset.mem_coe.mpr haS))
    exact ⟨u, fun s hs => by rw [Finset.mem_singleton.mp (Finset.mem_coe.mp hs)]; exact hu⟩
  have hc_lit : IsLitSet K₂ (({c} : Finset (Fin d₂ → ℝ)) : Set (Fin d₂ → ℝ)) := by
    obtain ⟨u, hu⟩ := illuminates_of_mem_frontier hK₂.2.2 (hS (Finset.mem_coe.mpr hcS))
    exact ⟨u, fun s hs => by rw [Finset.mem_singleton.mp (Finset.mem_coe.mp hs)]; exact hu⟩
  have hnot_all3 : ¬ ((examplePoint8 7, a) ∈ R ∧ (examplePoint8 7, c) ∈ R ∧
      (examplePoint8 3, a) ∈ R) := by
    rintro ⟨h1, h2, h3⟩
    obtain ⟨w, hw⟩ := exists_pair_row_light hK8.1 hK₂.1 (hptF 7) (hptF 3)
      (hc8 7 3 rfl) (A := {a, c})
      (fun s hs => hS (Finset.mem_coe.mpr (hrow_sub 7 hs))) hac_lit
    have hw_a := hw a (Finset.mem_insert_self a {c})
    have hw_c := hw c (Finset.mem_insert_of_mem (Finset.mem_singleton_self c))
    rcases hNR w (examplePoint8 7, a) (Finset.mem_coe.mpr h1)
      (examplePoint8 7, c) (Finset.mem_coe.mpr h2)
      (examplePoint8 3, a) (Finset.mem_coe.mpr h3) hw_a.1 hw_c.1 hw_a.2 with heq | heq | heq
    · exact hac (Prod.mk.inj heq).2
    · exact (by decide : (7 : Fin 8) ≠ 3) (examplePoint8_injective (Prod.mk.inj heq).1)
    · exact (by decide : (7 : Fin 8) ≠ 3) (examplePoint8_injective (Prod.mk.inj heq).1)
  have hR_le4 : minLights (exampleBody8 ×ˢ K₂) (R : Set ((Fin 38 → ℝ) × (Fin d₂ → ℝ))) ≤ 4 := by
    by_cases h7c : (examplePoint8 7, c) ∉ R
    · obtain ⟨w1, hw1⟩ := exists_pair_row_light hK8.1 hK₂.1 (hptF 7) (hptF 0)
        (hc8 7 0 rfl) (A := D) (fun s hs => hS (Finset.mem_coe.mpr (hDa.1 hs))) hDa.2.2.1
      obtain ⟨w2, hw2⟩ := exists_pair_row_light hK8.1 hK₂.1 (hptF 1) (hptF 2)
        (hc8 1 2 rfl) (A := {a}) (fun s hs => hS (Finset.mem_coe.mpr (hrow_sub 1 hs))) ha_lit
      obtain ⟨w3, hw3⟩ := exists_pair_row_light hK8.1 hK₂.1 (hptF 3) (hptF 4)
        (hc8 3 4 rfl) (A := {a, c}) (fun s hs => hS (Finset.mem_coe.mpr (hrow_sub 7 hs))) hac_lit
      obtain ⟨w4, hw4⟩ := exists_pair_row_light hK8.1 hK₂.1 (hptF 5) (hptF 6)
        (hc8 5 6 rfl) (A := E') (fun s hs => hS (Finset.mem_coe.mpr (hEc.1 hs))) hEc.2.2.1
      refine minLights_le_of_cover (U := {w1, w2, w3, w4}) Finset.card_le_four ?_
      intro p hp
      have hpR : p ∈ R := Finset.mem_coe.mp hp
      obtain ⟨v, _, hp'⟩ := Finset.mem_biUnion.mp (hRY hpR)
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hp'
      fin_cases v <;> dsimp [rowSet] at hs
      · exact ⟨w1, by simp, (hw1 s hs).2⟩
      · exact ⟨w2, by simp, (hw2 s hs).1⟩
      · exact ⟨w2, by simp, (hw2 s hs).2⟩
      · rw [Finset.mem_singleton.mp hs]
        exact ⟨w3, by simp, (hw3 a (Finset.mem_insert_self a {c})).1⟩
      · rw [Finset.mem_singleton.mp hs]
        exact ⟨w3, by simp, (hw3 c (Finset.mem_insert_of_mem (Finset.mem_singleton_self c))).2⟩
      · rw [Finset.mem_singleton.mp hs]
        exact ⟨w4, by simp, (hw4 c hEc.2.1).1⟩
      · exact ⟨w4, by simp, (hw4 s hs).2⟩
      · rcases Finset.mem_insert.mp hs with rfl | hs'
        · exact ⟨w1, by simp, (hw1 s hDa.2.1).1⟩
        · rw [Finset.mem_singleton.mp hs'] at hpR
          exact False.elim (h7c hpR)
    · by_cases h7a : (examplePoint8 7, a) ∉ R
      · obtain ⟨w1, hw1⟩ := exists_pair_row_light hK8.1 hK₂.1 (hptF 0) (hptF 1)
          (hc8 0 1 rfl) (A := D) (fun s hs => hS (Finset.mem_coe.mpr (hDa.1 hs))) hDa.2.2.1
        obtain ⟨w2, hw2⟩ := exists_pair_row_light hK8.1 hK₂.1 (hptF 2) (hptF 3)
          (hc8 2 3 rfl) (A := {a}) (fun s hs => hS (Finset.mem_coe.mpr (hrow_sub 2 hs))) ha_lit
        obtain ⟨w3, hw3⟩ := exists_pair_row_light hK8.1 hK₂.1 (hptF 4) (hptF 5)
          (hc8 4 5 rfl) (A := {c}) (fun s hs => hS (Finset.mem_coe.mpr (hrow_sub 4 hs))) hc_lit
        obtain ⟨w4, hw4⟩ := exists_pair_row_light hK8.1 hK₂.1 (hptF 6) (hptF 7)
          (hc8 6 7 rfl) (A := E') (fun s hs => hS (Finset.mem_coe.mpr (hEc.1 hs))) hEc.2.2.1
        refine minLights_le_of_cover (U := {w1, w2, w3, w4}) Finset.card_le_four ?_
        intro p hp
        have hpR : p ∈ R := Finset.mem_coe.mp hp
        obtain ⟨v, _, hp'⟩ := Finset.mem_biUnion.mp (hRY hpR)
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hp'
        fin_cases v <;> dsimp [rowSet] at hs
        · exact ⟨w1, by simp, (hw1 s hs).1⟩
        · rw [Finset.mem_singleton.mp hs]
          exact ⟨w1, by simp, (hw1 a hDa.2.1).2⟩
        · exact ⟨w2, by simp, (hw2 s hs).1⟩
        · exact ⟨w2, by simp, (hw2 s hs).2⟩
        · exact ⟨w3, by simp, (hw3 s hs).1⟩
        · exact ⟨w3, by simp, (hw3 s hs).2⟩
        · exact ⟨w4, by simp, (hw4 s hs).1⟩
        · rcases Finset.mem_insert.mp hs with rfl | hs'
          · exact False.elim (h7a hpR)
          · rw [Finset.mem_singleton.mp hs']
            exact ⟨w4, by simp, (hw4 c hEc.2.1).2⟩
      · have h3a : (examplePoint8 3, a) ∉ R := fun h3a =>
          hnot_all3 ⟨Classical.not_not.mp h7a, Classical.not_not.mp h7c, h3a⟩
        obtain ⟨w1, hw1⟩ := exists_pair_row_light hK8.1 hK₂.1 (hptF 7) (hptF 0)
          (hc8 7 0 rfl) (A := D) (fun s hs => hS (Finset.mem_coe.mpr (hDa.1 hs))) hDa.2.2.1
        obtain ⟨w2, hw2⟩ := exists_pair_row_light hK8.1 hK₂.1 (hptF 1) (hptF 2)
          (hc8 1 2 rfl) (A := {a}) (fun s hs => hS (Finset.mem_coe.mpr (hrow_sub 1 hs))) ha_lit
        obtain ⟨w3, hw3⟩ := exists_pair_row_light hK8.1 hK₂.1 (hptF 4) (hptF 5)
          (hc8 4 5 rfl) (A := {c}) (fun s hs => hS (Finset.mem_coe.mpr (hrow_sub 4 hs))) hc_lit
        obtain ⟨w4, hw4⟩ := exists_pair_row_light hK8.1 hK₂.1 (hptF 6) (hptF 7)
          (hc8 6 7 rfl) (A := E') (fun s hs => hS (Finset.mem_coe.mpr (hEc.1 hs))) hEc.2.2.1
        refine minLights_le_of_cover (U := {w1, w2, w3, w4}) Finset.card_le_four ?_
        intro p hp
        have hpR : p ∈ R := Finset.mem_coe.mp hp
        obtain ⟨v, _, hp'⟩ := Finset.mem_biUnion.mp (hRY hpR)
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hp'
        fin_cases v <;> dsimp [rowSet] at hs
        · exact ⟨w1, by simp, (hw1 s hs).2⟩
        · exact ⟨w2, by simp, (hw2 s hs).1⟩
        · exact ⟨w2, by simp, (hw2 s hs).2⟩
        · rw [Finset.mem_singleton.mp hs] at hpR
          exact False.elim (h3a hpR)
        · exact ⟨w3, by simp, (hw3 s hs).1⟩
        · exact ⟨w3, by simp, (hw3 s hs).2⟩
        · exact ⟨w4, by simp, (hw4 s hs).1⟩
        · rcases Finset.mem_insert.mp hs with rfl | hs'
          · exact ⟨w1, by simp, (hw1 s hDa.2.1).1⟩
          · rw [Finset.mem_singleton.mp hs']
            exact ⟨w4, by simp, (hw4 c hEc.2.1).2⟩
  omega

/-! ### Part 6: No-Lit-Triple Star-Union Characterization & Theorem 1.7 -/

private lemma card_le_two_of_isLitSet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {S M : Finset E} (hN : NoLitTriple K (S : Set E))
    (hMS : M ⊆ S) (hM : IsLitSet K (M : Set E)) : M.card ≤ 2 := by
  by_contra hgt
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ :=
    exists_three_of_two_lt_card (by omega : 2 < M.card)
  obtain ⟨u, hu⟩ := hM
  rcases hN u x (Finset.mem_coe.mpr (hMS hx)) y (Finset.mem_coe.mpr (hMS hy))
    z (Finset.mem_coe.mpr (hMS hz))
    (hu x (Finset.mem_coe.mpr hx)) (hu y (Finset.mem_coe.mpr hy))
    (hu z (Finset.mem_coe.mpr hz)) with heq | heq | heq
  · exact hxy heq
  · exact hxz heq
  · exact hyz heq

private lemma pair_mem_maximalLitSets_of_compat {E : Type*} [DecidableEq E]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {S : Finset E} (hN : NoLitTriple K (S : Set E))
    {s t : E} (hs : s ∈ S) (ht : t ∈ S) (hcompat : AreCompatible K s t) :
    ({s, t} : Finset E) ∈ maximalLitSets K S s := by
  have hsub : ({s, t} : Finset E) ⊆ S := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact hs
    · rw [Finset.mem_singleton.mp hz']; exact ht
  obtain ⟨hst, u, hus, hut⟩ := hcompat
  have hlit : IsLitSet K (({s, t} : Finset E) : Set E) := by
    refine ⟨u, fun z hz => ?_⟩
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hz) with rfl | hz'
    · exact hus
    · rw [Finset.mem_singleton.mp hz']; exact hut
  refine ⟨hsub, Finset.mem_insert_self s {t}, hlit, fun M' hM'S hM'lit hsubM' => ?_⟩
  have hc1 : ({s, t} : Finset E).card = 2 := Finset.card_pair hst
  have hc2 : M'.card ≤ 2 := card_le_two_of_isLitSet hN hM'S hM'lit
  exact (Finset.eq_of_subset_of_card_le hsubM' (by omega)).symm

private lemma laminar_iff_star_of_noLitTriple {d₂ : ℕ} {K₂ : Set (Fin d₂ → ℝ)}
    (_ : IsConvexBody K₂) {S : Finset (Fin d₂ → ℝ)}
    (_ : (S : Set (Fin d₂ → ℝ)) ⊆ frontier K₂)
    (hN₂ : NoLitTriple K₂ (S : Set (Fin d₂ → ℝ))) :
    IsLaminarMaxLit K₂ S ↔ IsStarOrIsolatedGraph (compatGraph K₂ S) := by
  constructor
  · intro hLam u v huv
    have hcompat : AreCompatible K₂ u.1 v.1 := huv
    have hcompat_symm : AreCompatible K₂ v.1 u.1 :=
      ⟨hcompat.1.symm, let ⟨d, h1, h2⟩ := hcompat.2; ⟨d, h2, h1⟩⟩
    have hMu : ({u.1, v.1} : Finset (Fin d₂ → ℝ)) ∈ maximalLitSets K₂ S u.1 :=
      pair_mem_maximalLitSets_of_compat hN₂ u.2 v.2 hcompat
    have hMv : ({u.1, v.1} : Finset (Fin d₂ → ℝ)) ∈ maximalLitSets K₂ S v.1 := by
      rw [Finset.pair_comm]
      exact pair_mem_maximalLitSets_of_compat hN₂ v.2 u.2 hcompat_symm
    rcases hLam u.1 u.2 v.1 v.2 with hdisj | huv_sub | hvu_sub
    · exact False.elim (Set.disjoint_left.mp hdisj hMu hMv)
    · left
      intro w huw
      have hMw : ({u.1, w.1} : Finset (Fin d₂ → ℝ)) ∈ maximalLitSets K₂ S u.1 :=
        pair_mem_maximalLitSets_of_compat hN₂ u.2 w.2 huw
      have hv_mem : v.1 ∈ ({u.1, w.1} : Finset (Fin d₂ → ℝ)) := (huv_sub hMw).2.1
      rcases Finset.mem_insert.mp hv_mem with hvu | hvw
      · exact False.elim (hcompat.1 hvu.symm)
      · exact Subtype.ext (Finset.mem_singleton.mp hvw).symm
    · right
      intro w hvw
      have hMw : ({v.1, w.1} : Finset (Fin d₂ → ℝ)) ∈ maximalLitSets K₂ S v.1 :=
        pair_mem_maximalLitSets_of_compat hN₂ v.2 w.2 hvw
      have hu_mem : u.1 ∈ ({v.1, w.1} : Finset (Fin d₂ → ℝ)) := (hvu_sub hMw).2.1
      rcases Finset.mem_insert.mp hu_mem with huv' | huw'
      · exact False.elim (hcompat.1 huv')
      · exact Subtype.ext (Finset.mem_singleton.mp huw').symm
  · intro hStar s₁ hs₁ s₂ hs₂
    by_cases heq : s₁ = s₂
    · subst heq
      exact Or.inr (Or.inl Set.Subset.rfl)
    · by_cases hcompat : AreCompatible K₂ s₁ s₂
      · have hcompat_symm : AreCompatible K₂ s₂ s₁ :=
          ⟨Ne.symm heq, let ⟨d, h1, h2⟩ := hcompat.2; ⟨d, h2, h1⟩⟩
        rcases hStar ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩ hcompat with hleaf₁ | hleaf₂
        · refine Or.inr (Or.inl fun M hM => ?_)
          have hM_le2 : M.card ≤ 2 := card_le_two_of_isLitSet hN₂ hM.1 hM.2.2.1
          have hnot_single : M ≠ {s₁} := by
            intro hMs
            have hsub_pair : M ⊆ ({s₁, s₂} : Finset (Fin d₂ → ℝ)) := by
              rw [hMs]
              exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_self s₁ {s₂})
            have hpair_mem := pair_mem_maximalLitSets_of_compat hN₂ hs₁ hs₂ hcompat
            have heq_pair : ({s₁, s₂} : Finset (Fin d₂ → ℝ)) = M :=
              hM.2.2.2 {s₁, s₂} hpair_mem.1 hpair_mem.2.2.1 hsub_pair
            have hs₂_in : s₂ ∈ ({s₁} : Finset (Fin d₂ → ℝ)) := by
              rw [← hMs, ← heq_pair]
              exact Finset.mem_insert_of_mem (Finset.mem_singleton_self s₂)
            exact heq (Finset.mem_singleton.mp hs₂_in).symm
          have herase_pos : 0 < (M.erase s₁).card := by
            by_contra h0
            have hempty : M.erase s₁ = ∅ := Finset.card_eq_zero.mp (by omega)
            have hMs : M = {s₁} := by
              rw [← Finset.insert_erase hM.2.1, hempty]
              rfl
            exact hnot_single hMs
          obtain ⟨t, ht_er⟩ := Finset.card_pos.mp herase_pos
          obtain ⟨hts₁, htM⟩ := Finset.mem_erase.mp ht_er
          have htS : t ∈ S := hM.1 htM
          obtain ⟨d, hd⟩ := hM.2.2.1
          have hcompat_t : AreCompatible K₂ s₁ t :=
            ⟨hts₁.symm, d, hd s₁ (Finset.mem_coe.mpr hM.2.1), hd t (Finset.mem_coe.mpr htM)⟩
          have hts₂ : t = s₂ := congrArg Subtype.val (hleaf₁ ⟨t, htS⟩ hcompat_t)
          subst hts₂
          have hpair_sub_M : ({s₁, t} : Finset (Fin d₂ → ℝ)) ⊆ M := by
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact hM.2.1
            · rw [Finset.mem_singleton.mp hz']; exact htM
          have hc_pair : ({s₁, t} : Finset (Fin d₂ → ℝ)).card = 2 := Finset.card_pair heq
          have hM_eq : M = {t, s₁} := by
            rw [Finset.pair_comm]
            exact (Finset.eq_of_subset_of_card_le hpair_sub_M (by omega)).symm
          rw [hM_eq]
          exact pair_mem_maximalLitSets_of_compat hN₂ hs₂ hs₁ hcompat_symm
        · refine Or.inr (Or.inr fun M hM => ?_)
          have hM_le2 : M.card ≤ 2 := card_le_two_of_isLitSet hN₂ hM.1 hM.2.2.1
          have hnot_single : M ≠ {s₂} := by
            intro hMs
            have hsub_pair : M ⊆ ({s₂, s₁} : Finset (Fin d₂ → ℝ)) := by
              rw [hMs]
              exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_self s₂ {s₁})
            have hpair_mem := pair_mem_maximalLitSets_of_compat hN₂ hs₂ hs₁ hcompat_symm
            have heq_pair : ({s₂, s₁} : Finset (Fin d₂ → ℝ)) = M :=
              hM.2.2.2 {s₂, s₁} hpair_mem.1 hpair_mem.2.2.1 hsub_pair
            have hs₁_in : s₁ ∈ ({s₂} : Finset (Fin d₂ → ℝ)) := by
              rw [← hMs, ← heq_pair]
              exact Finset.mem_insert_of_mem (Finset.mem_singleton_self s₁)
            exact heq (Finset.mem_singleton.mp hs₁_in)
          have herase_pos : 0 < (M.erase s₂).card := by
            by_contra h0
            have hempty : M.erase s₂ = ∅ := Finset.card_eq_zero.mp (by omega)
            have hMs : M = {s₂} := by
              rw [← Finset.insert_erase hM.2.1, hempty]
              rfl
            exact hnot_single hMs
          obtain ⟨t, ht_er⟩ := Finset.card_pos.mp herase_pos
          obtain ⟨hts₂, htM⟩ := Finset.mem_erase.mp ht_er
          have htS : t ∈ S := hM.1 htM
          obtain ⟨d, hd⟩ := hM.2.2.1
          have hcompat_t : AreCompatible K₂ s₂ t :=
            ⟨hts₂.symm, d, hd s₂ (Finset.mem_coe.mpr hM.2.1), hd t (Finset.mem_coe.mpr htM)⟩
          have hts₁ : t = s₁ := congrArg Subtype.val (hleaf₂ ⟨t, htS⟩ hcompat_t)
          subst hts₁
          have hpair_sub_M : ({s₂, t} : Finset (Fin d₂ → ℝ)) ⊆ M := by
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact hM.2.1
            · rw [Finset.mem_singleton.mp hz']; exact htM
          have hc_pair : ({s₂, t} : Finset (Fin d₂ → ℝ)).card = 2 := Finset.card_pair (Ne.symm heq)
          have hM_eq : M = {t, s₂} := by
            rw [Finset.pair_comm]
            exact (Finset.eq_of_subset_of_card_le hpair_sub_M (by omega)).symm
          rw [hM_eq]
          exact pair_mem_maximalLitSets_of_compat hN₂ hs₁ hs₂ hcompat
      · left
        rw [Set.disjoint_left]
        intro M hM₁ hM₂
        obtain ⟨d, hd⟩ := hM₁.2.2.1
        exact hcompat ⟨heq, d, hd s₁ (Finset.mem_coe.mpr hM₁.2.1),
          hd s₂ (Finset.mem_coe.mpr hM₂.2.1)⟩

/-- **Theorem 1.7 (`\label{N-class}`):** Full laminarity equivalence and star-union
characterization. -/
theorem theorem_1_7_proof {d₂ : ℕ} (hd₂ : 1 ≤ d₂) {K₂ : Set (Fin d₂ → ℝ)}
    (hK₂ : IsConvexBody K₂) {S : Finset (Fin d₂ → ℝ)}
    (hS : (S : Set (Fin d₂ → ℝ)) ⊆ frontier K₂) :
    (IsLaminarMaxLit K₂ S ↔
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
      (IsLaminarMaxLit K₂ S ↔ IsStarOrIsolatedGraph (compatGraph K₂ S))) := by
  have _ := hd₂
  obtain ⟨hK6, hF6, _, _, hN6⟩ := example6_valid
  obtain ⟨hK8, hF8, _, _, hTF8⟩ := example8_valid
  have hN8 : NoLitTriple exampleBody8 (exampleSet8 : Set (Fin 38 → ℝ)) :=
    noLitTriple_of_isTriangleFree hTF8
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨laminar_sufficiency hK₂ hS,
      fun H => laminar_necessity6 hK₂ hS (H exampleDim6 (by decide) exampleBody6 hK6
        exampleSet6 hF6 hN6)⟩
  · exact ⟨fun hLam => laminar_sufficiency hK₂ hS hLam exampleDim6 (by decide) exampleBody6 hK6
        exampleSet6 hF6 hN6,
      laminar_necessity6 hK₂ hS⟩
  · exact ⟨fun hLam => laminar_sufficiency hK₂ hS hLam exampleDim8 (by decide) exampleBody8 hK8
        exampleSet8 hF8 hN8,
      laminar_necessity8 hK₂ hS⟩
  · exact laminar_iff_star_of_noLitTriple hK₂ hS

end HadwigerNoTriple.DeletionClass
