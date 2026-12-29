-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HadwigerNoTriple.Defs
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.LinearAlgebra.AffineSpace.Basis
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Proposition 12.1 (`\label{simplex}`): Illumination Volume Comparison on a Simplex

Proves Section 12 of version 2 of the paper: for a `d`-simplex `K ⊆ ℝ^d` (`d ≥ 1`) and any finite
nonempty `X ⊆ K` (possibly containing interior points), `m_K(X) · |K| ≤ |K + X|`.

Self-contained proof via barycentric coordinates (identifying `K` affinely with the standard
`d`-simplex `{w : Fin (d + 1) → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}`), characterizing `m_K(X)`
as the minimum hitting set (transversal) size of target supports, and constructing a piecewise
translation injection of `m` copies of `int K \ X` into `K + X`.
-/

open MeasureTheory Set Finset
open scoped Pointwise ENNReal BigOperators Classical

@[expose] public section

namespace HadwigerNoTriple.Simplex

private lemma affineSpan_range_eq_top_of_simplex {d : ℕ} {v : Fin (d + 1) → (Fin d → ℝ)}
    (hv : AffineIndependent ℝ v) : affineSpan ℝ (Set.range v) = ⊤ := by
  have hne : ((affineSpan ℝ (Set.range v) : AffineSubspace ℝ (Fin d → ℝ)) :
      Set (Fin d → ℝ)).Nonempty :=
    ⟨v 0, subset_affineSpan ℝ (Set.range v) (Set.mem_range_self 0)⟩
  rw [← AffineSubspace.direction_eq_top_iff_of_nonempty hne, direction_affineSpan,
    vectorSpan_range_eq_span_range_vsub_right_ne ℝ v 0]
  have hli : LinearIndependent ℝ (fun i : {x : Fin (d + 1) // x ≠ 0} => v i -ᵥ v 0) :=
    (affineIndependent_iff_linearIndependent_vsub ℝ v 0).mp hv
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_span_eq_card hli, Module.finrank_fin_fun ℝ]
  have hmem : ∀ x : Fin (d + 1),
      x ∈ (Finset.univ : Finset (Fin (d + 1))).erase 0 ↔ x ≠ 0 :=
    fun x => ⟨fun h => (Finset.mem_erase.mp h).1,
      fun h => Finset.mem_erase.mpr ⟨h, Finset.mem_univ x⟩⟩
  rw [Fintype.card_of_subtype ((Finset.univ : Finset (Fin (d + 1))).erase 0) hmem,
    Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin (d + 1))),
    Finset.card_univ, Fintype.card_fin]
  omega

private lemma interior_simplex_eq_pos_coord {d : ℕ} (hd : 1 ≤ d)
    (b : AffineBasis (Fin (d + 1)) ℝ (Fin d → ℝ)) :
    interior (convexHull ℝ (Set.range b)) = {x : Fin d → ℝ | ∀ i, 0 < b.coord i x} := by
  haveI : Nontrivial (Fin (d + 1)) := Fin.nontrivial_iff_two_le.mpr (Nat.succ_le_succ hd)
  have hopen : ∀ i : Fin (d + 1), IsOpenMap (b.coord i) := fun i =>
    AffineMap.isOpenMap_linear_iff.mp <|
      (b.coord i).linear.isOpenMap_of_finiteDimensional <|
        (b.coord i).linear_surjective_iff.mpr (b.surjective_coord i)
  have hcont : ∀ i : Fin (d + 1), Continuous (b.coord i) := fun i =>
    (b.coord i).continuous_of_finiteDimensional
  have hconv : convexHull ℝ (Set.range b) = ⋂ i : Fin (d + 1), (b.coord i) ⁻¹' Set.Ici (0 : ℝ) := by
    rw [b.convexHull_eq_nonneg_coord]
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_Ici]
  rw [hconv, interior_iInter_of_finite]
  ext x
  simp only [Set.mem_iInter, Set.mem_setOf_eq]
  refine forall_congr' fun i => ?_
  rw [← (hopen i).preimage_interior_eq_interior_preimage (hcont i) (Set.Ici (0 : ℝ)),
    interior_Ici, Set.mem_preimage, Set.mem_Ioi]

private lemma coord_add_eq {d : ℕ} (b : AffineBasis (Fin (d + 1)) ℝ (Fin d → ℝ))
    (i : Fin (d + 1)) (x u : Fin d → ℝ) :
    b.coord i (x + u) = b.coord i x + (b.coord i).linear u := by
  have h1 : u +ᵥ x = x + u := by rw [vadd_eq_add, add_comm]
  rw [← h1, AffineMap.map_vadd, vadd_eq_add, add_comm]

private lemma coord_add_smul_eq {d : ℕ} (b : AffineBasis (Fin (d + 1)) ℝ (Fin d → ℝ))
    (i : Fin (d + 1)) (x u : Fin d → ℝ) (s : ℝ) :
    b.coord i (x + s • u) = b.coord i x + s * (b.coord i).linear u := by
  rw [coord_add_eq, map_smul, smul_eq_mul]

private lemma illuminates_of_pos_on_zero_coords {d : ℕ} (hd : 1 ≤ d)
    (b : AffineBasis (Fin (d + 1)) ℝ (Fin d → ℝ))
    {x u : Fin d → ℝ} (hx : x ∈ convexHull ℝ (Set.range b)) (hu : u ≠ 0)
    (hpos : ∀ i : Fin (d + 1), b.coord i x = 0 → 0 < (b.coord i).linear u) :
    Illuminates (convexHull ℝ (Set.range b)) u x := by
  have hx_nonneg : ∀ i : Fin (d + 1), 0 ≤ b.coord i x := by
    rw [b.convexHull_eq_nonneg_coord, Set.mem_setOf_eq] at hx
    exact hx
  let M : ℝ := 1 + ∑ j : Fin (d + 1), |(b.coord j).linear u|
  have hsum_nonneg : 0 ≤ ∑ j : Fin (d + 1), |(b.coord j).linear u| :=
    Finset.sum_nonneg fun j _ => abs_nonneg _
  have hM_ge_one : 1 ≤ M := by dsimp only [M]; linarith
  have h2M_pos : 0 < 2 * M := by linarith
  let ε : Fin (d + 1) → ℝ := fun i =>
    if b.coord i x = 0 then 1 else b.coord i x / (2 * M)
  have hε_pos : ∀ i : Fin (d + 1), 0 < ε i := by
    intro i
    dsimp [ε]
    by_cases h0 : b.coord i x = 0
    · rw [if_pos h0]
      exact zero_lt_one
    · rw [if_neg h0]
      have hxi : 0 < b.coord i x := lt_of_le_of_ne (hx_nonneg i) (Ne.symm h0)
      exact div_pos hxi h2M_pos
  let s : ℝ := Finset.univ.inf' Finset.univ_nonempty ε
  have hs_pos : 0 < s := (Finset.lt_inf'_iff _).mpr fun i _ => hε_pos i
  refine ⟨hu, s, hs_pos, ?_⟩
  rw [interior_simplex_eq_pos_coord hd b, Set.mem_setOf_eq]
  intro i
  rw [coord_add_smul_eq]
  by_cases h0 : b.coord i x = 0
  · rw [h0, zero_add]
    exact mul_pos hs_pos (hpos i h0)
  · have hs_le : s ≤ b.coord i x / (2 * M) := by
      have h1 : s ≤ ε i := Finset.inf'_le ε (Finset.mem_univ i)
      dsimp [ε] at h1
      rwa [if_neg h0] at h1
    have hs2M : 2 * (s * M) ≤ b.coord i x := by
      have hmul : s * (2 * M) ≤ (b.coord i x / (2 * M)) * (2 * M) :=
        mul_le_mul_of_nonneg_right hs_le (le_of_lt h2M_pos)
      rw [div_mul_cancel₀ _ (ne_of_gt h2M_pos)] at hmul
      have hring : 2 * (s * M) = s * (2 * M) := by ring
      rw [hring]
      exact hmul
    have habs_le : |(b.coord i).linear u| ≤ ∑ j : Fin (d + 1), |(b.coord j).linear u| :=
      Finset.single_le_sum (f := fun j => |(b.coord j).linear u|)
        (fun j _ => abs_nonneg ((b.coord j).linear u)) (Finset.mem_univ i)
    have hneg_le : -((b.coord i).linear u) ≤ M := by
      have h1 : -((b.coord i).linear u) ≤ |(b.coord i).linear u| :=
        neg_le_abs ((b.coord i).linear u)
      dsimp only [M]
      linarith
    have hsc : -(s * (b.coord i).linear u) ≤ s * M := by
      have hmul : s * (-((b.coord i).linear u)) ≤ s * M :=
        mul_le_mul_of_nonneg_left hneg_le (le_of_lt hs_pos)
      rwa [mul_neg] at hmul
    have hsM_pos : 0 < s * M := mul_pos hs_pos (by linarith)
    linarith

private noncomputable def vertexLight {d : ℕ}
    (b : AffineBasis (Fin (d + 1)) ℝ (Fin d → ℝ)) (i : Fin (d + 1)) : Fin d → ℝ :=
  ∑ j : Fin (d + 1), ((b j : Fin d → ℝ) - b i)

private lemma linear_coord_vertexLight {d : ℕ}
    (b : AffineBasis (Fin (d + 1)) ℝ (Fin d → ℝ)) (i k : Fin (d + 1)) :
    (b.coord k).linear (vertexLight b i) = if k = i then -(d : ℝ) else 1 := by
  dsimp only [vertexLight]
  rw [map_sum]
  have hterm : ∀ j : Fin (d + 1),
      (b.coord k).linear ((b j : Fin d → ℝ) - b i) = b.coord k (b j) - b.coord k (b i) := by
    intro j
    have hv : (b j : Fin d → ℝ) - b i = b j -ᵥ b i := (vsub_eq_sub (b j) (b i)).symm
    rw [hv, AffineMap.linear_apply_vsub, vsub_eq_sub]
  rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_sub_distrib]
  have hfirst : (∑ j : Fin (d + 1), b.coord k (b j)) = 1 := by
    rw [Finset.sum_eq_single k]
    · exact b.coord_apply_eq k
    · intro j _ hjk
      exact b.coord_apply_ne (Ne.symm hjk)
    · intro hk
      exact False.elim (hk (Finset.mem_univ k))
  rw [hfirst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  by_cases hki : k = i
  · subst hki
    rw [if_pos rfl, b.coord_apply_eq, Nat.cast_add, Nat.cast_one]
    ring
  · rw [if_neg hki, b.coord_apply_ne hki]
    ring

private lemma illuminates_vertexLight {d : ℕ} (hd : 1 ≤ d)
    (b : AffineBasis (Fin (d + 1)) ℝ (Fin d → ℝ)) (i : Fin (d + 1))
    {x : Fin d → ℝ} (hx : x ∈ convexHull ℝ (Set.range b)) (hxi : 0 < b.coord i x) :
    Illuminates (convexHull ℝ (Set.range b)) (vertexLight b i) x := by
  have hu_ne : vertexLight b i ≠ 0 := by
    intro h0
    have h1 := linear_coord_vertexLight b i i
    rw [h0, map_zero, if_pos rfl] at h1
    have hd_pos : (0 : ℝ) < (d : ℝ) :=
      Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)
    linarith
  refine illuminates_of_pos_on_zero_coords hd b hx hu_ne ?_
  intro k hk0
  have hki : k ≠ i := by
    intro h
    subst h
    linarith
  rw [linear_coord_vertexLight, if_neg hki]
  exact zero_lt_one

private lemma exists_target_avoiding_of_card_lt {d : ℕ} (hd : 1 ≤ d)
    (b : AffineBasis (Fin (d + 1)) ℝ (Fin d → ℝ))
    {X : Finset (Fin d → ℝ)} (hX : (X : Set (Fin d → ℝ)) ⊆ convexHull ℝ (Set.range b))
    {I : Finset (Fin (d + 1))}
    (hI : I.card < minLights (convexHull ℝ (Set.range b)) (X : Set (Fin d → ℝ))) :
    ∃ x : Fin d → ℝ, x ∈ X ∧ ∀ i ∈ I, b.coord i x = 0 := by
  by_contra h_none
  have h_hit : ∀ x ∈ X, ∃ i ∈ I, b.coord i x ≠ 0 := by
    intro x hx
    by_contra h_all
    exact h_none ⟨x, hx, fun i hi => by
      by_contra hne
      exact h_all ⟨i, hi, hne⟩⟩
  let K := convexHull ℝ (Set.range b)
  let U : Finset (Fin d → ℝ) := I.image (vertexLight b)
  have hU_card : U.card ≤ I.card := Finset.card_image_le
  have hU_illum : IlluminatesSet K U (X : Set (Fin d → ℝ)) := by
    intro x hxX
    have hx_mem : x ∈ X := Finset.mem_coe.mp hxX
    obtain ⟨i, hiI, hxi_ne⟩ := h_hit x hx_mem
    have hxK : x ∈ convexHull ℝ (Set.range b) := hX hxX
    have hx_nonneg : 0 ≤ b.coord i x := by
      have hxK' : x ∈ convexHull ℝ (Set.range b) := hxK
      rw [b.convexHull_eq_nonneg_coord, Set.mem_setOf_eq] at hxK'
      exact hxK' i
    have hxi_pos : 0 < b.coord i x := lt_of_le_of_ne hx_nonneg (Ne.symm hxi_ne)
    exact ⟨vertexLight b i, Finset.mem_image_of_mem (vertexLight b) hiI,
      illuminates_vertexLight hd b i hxK hxi_pos⟩
  have hle : minLights K (X : Set (Fin d → ℝ)) ≤ I.card := by
    unfold minLights
    exact Nat.sInf_le ⟨U, hU_card, hU_illum⟩
  exact Nat.not_lt.mpr hle hI

private noncomputable def firstMaxIdx {n : ℕ} (f : Fin (n + 1) → ℝ) : Fin (n + 1) :=
  let S : Finset (Fin (n + 1)) :=
    Finset.univ.filter (fun i => ∀ j : Fin (n + 1), f j ≤ f i)
  have hS : S.Nonempty := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun j => ?_⟩⟩
    rw [← hi]
    exact Finset.le_sup' f (Finset.mem_univ j)
  S.min' hS

private lemma firstMaxIdx_spec {n : ℕ} (f : Fin (n + 1) → ℝ) :
    (∀ j : Fin (n + 1), f j ≤ f (firstMaxIdx f)) ∧
      (∀ j : Fin (n + 1), j < firstMaxIdx f → f j < f (firstMaxIdx f)) := by
  let S : Finset (Fin (n + 1)) :=
    Finset.univ.filter (fun i => ∀ j : Fin (n + 1), f j ≤ f i)
  have hS : S.Nonempty := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun j => ?_⟩⟩
    rw [← hi]
    exact Finset.le_sup' f (Finset.mem_univ j)
  have hmem : firstMaxIdx f ∈ S := Finset.min'_mem S hS
  have hmax : ∀ j : Fin (n + 1), f j ≤ f (firstMaxIdx f) :=
    (Finset.mem_filter.mp hmem).2
  refine ⟨hmax, fun j hj => ?_⟩
  by_contra hnot
  have hge : f (firstMaxIdx f) ≤ f j := by linarith
  have hj_mem : j ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ j, fun l => le_trans (hmax l) hge⟩
  have hmin : firstMaxIdx f ≤ j := Finset.min'_le S j hj_mem
  exact lt_irrefl j (lt_of_lt_of_le hj hmin)

private lemma firstMaxIdx_eq_iff {n : ℕ} (f : Fin (n + 1) → ℝ) (k : Fin (n + 1)) :
    firstMaxIdx f = k ↔
      (∀ j : Fin (n + 1), f j ≤ f k) ∧ (∀ j : Fin (n + 1), j < k → f j < f k) := by
  constructor
  · rintro rfl
    exact firstMaxIdx_spec f
  · rintro ⟨hk_max, hk_lt⟩
    obtain ⟨h0_max, h0_lt⟩ := firstMaxIdx_spec f
    rcases lt_trichotomy (firstMaxIdx f) k with hlt | heq | hgt
    · exfalso
      have h1 := hk_lt (firstMaxIdx f) hlt
      have h2 := h0_max k
      linarith
    · exact heq
    · exfalso
      have h1 := h0_lt k hgt
      have h2 := hk_max (firstMaxIdx f)
      linarith

private lemma firstMaxIdx_pos_of_sum_zero {n : ℕ} (f : Fin (n + 1) → ℝ)
    (hsum : (∑ i : Fin (n + 1), f i) = 0) (hne : ∃ i : Fin (n + 1), f i ≠ 0) :
    0 < f (firstMaxIdx f) := by
  obtain ⟨hmax, _⟩ := firstMaxIdx_spec f
  by_contra hnot
  have hle0 : f (firstMaxIdx f) ≤ 0 := by linarith
  have hall_le0 : ∀ i ∈ (Finset.univ : Finset (Fin (n + 1))), f i ≤ 0 :=
    fun i _ => le_trans (hmax i) hle0
  have hall_eq0 : ∀ i ∈ (Finset.univ : Finset (Fin (n + 1))), f i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonpos hall_le0).mp hsum
  obtain ⟨i₀, hi₀⟩ := hne
  exact hi₀ (hall_eq0 i₀ (Finset.mem_univ i₀))

private noncomputable def chooseTarget {d : ℕ}
    (b : AffineBasis (Fin (d + 1)) ℝ (Fin d → ℝ))
    (X : Finset (Fin d → ℝ)) (hXne : X.Nonempty)
    (I : Finset (Fin (d + 1))) : Fin d → ℝ :=
  if h : ∃ x : Fin d → ℝ, x ∈ X ∧ ∀ i ∈ I, b.coord i x = 0 then
    Classical.choose h
  else
    Classical.choose hXne

private lemma chooseTarget_spec {d : ℕ} (hd : 1 ≤ d)
    (b : AffineBasis (Fin (d + 1)) ℝ (Fin d → ℝ))
    {X : Finset (Fin d → ℝ)} (hXne : X.Nonempty)
    (hX : (X : Set (Fin d → ℝ)) ⊆ convexHull ℝ (Set.range b))
    {I : Finset (Fin (d + 1))}
    (hI : I.card < minLights (convexHull ℝ (Set.range b)) (X : Set (Fin d → ℝ))) :
    chooseTarget b X hXne I ∈ X ∧
      ∀ i ∈ I, b.coord i (chooseTarget b X hXne I) = 0 := by
  have hex : ∃ x : Fin d → ℝ, x ∈ X ∧ ∀ i ∈ I, b.coord i x = 0 :=
    exists_target_avoiding_of_card_lt hd b hX hI
  dsimp [chooseTarget]
  rw [dif_pos hex]
  exact Classical.choose_spec hex

private noncomputable def stepIdx {d : ℕ}
    (b : AffineBasis (Fin (d + 1)) ℝ (Fin d → ℝ))
    (sel : Finset (Fin (d + 1)) → (Fin d → ℝ))
    (I : Finset (Fin (d + 1))) (t : Fin d → ℝ) : Fin (d + 1) :=
  firstMaxIdx (fun i => b.coord i (sel I) - b.coord i t)

private noncomputable def I_step {d : ℕ}
    (b : AffineBasis (Fin (d + 1)) ℝ (Fin d → ℝ))
    (sel : Finset (Fin (d + 1)) → (Fin d → ℝ)) :
    ℕ → (Fin d → ℝ) → Finset (Fin (d + 1))
  | 0, _ => ∅
  | r + 1, t => insert (stepIdx b sel (I_step b sel r t) t) (I_step b sel r t)

private noncomputable def x_step {d : ℕ}
    (b : AffineBasis (Fin (d + 1)) ℝ (Fin d → ℝ))
    (sel : Finset (Fin (d + 1)) → (Fin d → ℝ))
    (r : ℕ) (t : Fin d → ℝ) : Fin d → ℝ :=
  sel (I_step b sel r t)

private noncomputable def idx_step {d : ℕ}
    (b : AffineBasis (Fin (d + 1)) ℝ (Fin d → ℝ))
    (sel : Finset (Fin (d + 1)) → (Fin d → ℝ))
    (r : ℕ) (t : Fin d → ℝ) : Fin (d + 1) :=
  stepIdx b sel (I_step b sel r t) t

private lemma card_I_step_le {d : ℕ}
    (b : AffineBasis (Fin (d + 1)) ℝ (Fin d → ℝ))
    (sel : Finset (Fin (d + 1)) → (Fin d → ℝ))
    (r : ℕ) (t : Fin d → ℝ) :
    (I_step b sel r t).card ≤ r := by
  induction r with
  | zero =>
    rw [I_step, Finset.card_empty]
  | succ r ih =>
    dsimp only [I_step]
    exact le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right ih 1)

private lemma I_step_mono {d : ℕ}
    (b : AffineBasis (Fin (d + 1)) ℝ (Fin d → ℝ))
    (sel : Finset (Fin (d + 1)) → (Fin d → ℝ))
    {j r : ℕ} (hjr : j ≤ r) (t : Fin d → ℝ) :
    I_step b sel j t ⊆ I_step b sel r t := by
  induction r with
  | zero =>
    have hj0 : j = 0 := by omega
    subst hj0
    exact Finset.Subset.refl _
  | succ r ih =>
    by_cases hle : j ≤ r
    · exact Finset.Subset.trans (ih hle) (Finset.subset_insert _ _)
    · have heq : j = r + 1 := by omega
      subst heq
      exact Finset.Subset.refl _

private lemma idx_step_mem_I_step {d : ℕ}
    (b : AffineBasis (Fin (d + 1)) ℝ (Fin d → ℝ))
    (sel : Finset (Fin (d + 1)) → (Fin d → ℝ))
    {j r : ℕ} (hjr : j < r) (t : Fin d → ℝ) :
    idx_step b sel j t ∈ I_step b sel r t := by
  have hsub : I_step b sel (j + 1) t ⊆ I_step b sel r t :=
    I_step_mono b sel (by omega) t
  exact hsub (Finset.mem_insert_self _ _)

private lemma measurableSet_stepIdx_eq {d : ℕ}
    (b : AffineBasis (Fin (d + 1)) ℝ (Fin d → ℝ))
    (sel : Finset (Fin (d + 1)) → (Fin d → ℝ))
    (S : Finset (Fin (d + 1))) (k : Fin (d + 1)) :
    MeasurableSet {t : Fin d → ℝ | stepIdx b sel S t = k} := by
  let q : Fin d → ℝ := sel S
  have hcont : ∀ i : Fin (d + 1), Continuous (fun t : Fin d → ℝ => b.coord i q - b.coord i t) :=
    fun i => continuous_const.sub (b.coord i).continuous_of_finiteDimensional
  have heq : {t : Fin d → ℝ | stepIdx b sel S t = k} =
      (⋂ j : Fin (d + 1),
        {t : Fin d → ℝ | b.coord j q - b.coord j t ≤ b.coord k q - b.coord k t}) ∩
      (⋂ j ∈ (Finset.univ.filter (fun j : Fin (d + 1) => j < k)),
        {t : Fin d → ℝ | b.coord j q - b.coord j t < b.coord k q - b.coord k t}) := by
    ext t
    rw [Set.mem_setOf_eq, stepIdx, firstMaxIdx_eq_iff, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_iInter₂]
    constructor
    · rintro ⟨hle, hlt⟩
      refine ⟨fun j => hle j, fun j hj => hlt j (Finset.mem_filter.mp hj).2⟩
    · rintro ⟨hle, hlt⟩
      refine ⟨fun j => hle j, fun j hj =>
        hlt j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)⟩
  rw [heq]
  refine MeasurableSet.inter ?_ ?_
  · refine MeasurableSet.iInter fun j => ?_
    exact (isClosed_le (hcont j) (hcont k)).measurableSet
  · refine Finset.measurableSet_biInter _ fun j _ => ?_
    exact (isOpen_lt (hcont j) (hcont k)).measurableSet

private lemma measurableSet_I_step_eq {d : ℕ}
    (b : AffineBasis (Fin (d + 1)) ℝ (Fin d → ℝ))
    (sel : Finset (Fin (d + 1)) → (Fin d → ℝ)) :
    ∀ (r : ℕ) (S : Finset (Fin (d + 1))),
      MeasurableSet {t : Fin d → ℝ | I_step b sel r t = S}
  | 0, S => by
    by_cases h : (∅ : Finset (Fin (d + 1))) = S
    · have heq : {t : Fin d → ℝ | I_step b sel 0 t = S} = Set.univ := by
        ext t
        rw [Set.mem_setOf_eq, I_step]
        exact ⟨fun _ => Set.mem_univ t, fun _ => h⟩
      rw [heq]
      exact MeasurableSet.univ
    · have heq : {t : Fin d → ℝ | I_step b sel 0 t = S} = ∅ := by
        ext t
        rw [Set.mem_setOf_eq, Set.mem_empty_iff_false, I_step]
        exact ⟨fun h0 => h h0, False.elim⟩
      rw [heq]
      exact MeasurableSet.empty
  | r + 1, S' => by
    let pairs : Finset (Finset (Fin (d + 1)) × Fin (d + 1)) :=
      (Finset.univ ×ˢ Finset.univ).filter (fun p => insert p.2 p.1 = S')
    have heq : {t : Fin d → ℝ | I_step b sel (r + 1) t = S'} =
        ⋃ p ∈ pairs,
          ({t : Fin d → ℝ | I_step b sel r t = p.1} ∩
            {t : Fin d → ℝ | stepIdx b sel p.1 t = p.2}) := by
      ext t
      rw [Set.mem_setOf_eq, Set.mem_iUnion₂]
      constructor
      · intro h
        dsimp only [I_step] at h
        refine ⟨(I_step b sel r t, stepIdx b sel (I_step b sel r t) t), ?_, ?_⟩
        · exact Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, h⟩
        · exact ⟨rfl, rfl⟩
      · rintro ⟨⟨S, k⟩, hp, ⟨hI, hk⟩⟩
        have hins : insert k S = S' := (Finset.mem_filter.mp hp).2
        rw [Set.mem_setOf_eq] at hI hk
        dsimp only [I_step] at hI hk ⊢
        rw [hI, hk, hins]
    rw [heq]
    refine Finset.measurableSet_biUnion pairs fun p _ => ?_
    exact (measurableSet_I_step_eq b sel r p.1).inter (measurableSet_stepIdx_eq b sel p.1 p.2)

private lemma measurableSet_x_step_eq {d : ℕ}
    (b : AffineBasis (Fin (d + 1)) ℝ (Fin d → ℝ))
    (sel : Finset (Fin (d + 1)) → (Fin d → ℝ))
    (r : ℕ) (x : Fin d → ℝ) :
    MeasurableSet {t : Fin d → ℝ | x_step b sel r t = x} := by
  let good : Finset (Finset (Fin (d + 1))) :=
    Finset.univ.filter (fun S => sel S = x)
  have heq : {t : Fin d → ℝ | x_step b sel r t = x} =
      ⋃ S ∈ good, {t : Fin d → ℝ | I_step b sel r t = S} := by
    ext t
    rw [Set.mem_setOf_eq, Set.mem_iUnion₂]
    constructor
    · intro h
      refine ⟨I_step b sel r t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩
    · rintro ⟨S, hS, hI⟩
      have hSx : sel S = x := (Finset.mem_filter.mp hS).2
      dsimp only [x_step]
      rw [Set.mem_setOf_eq] at hI
      rw [hI, hSx]
  rw [heq]
  exact Finset.measurableSet_biUnion good fun S _ => measurableSet_I_step_eq b sel r S

private lemma idx_step_score_pos {d : ℕ}
    (b : AffineBasis (Fin (d + 1)) ℝ (Fin d → ℝ))
    (sel : Finset (Fin (d + 1)) → (Fin d → ℝ))
    {X : Finset (Fin d → ℝ)}
    {r : ℕ} {t : Fin d → ℝ}
    (hx_mem : x_step b sel r t ∈ X)
    (ht_notMem : t ∉ (X : Set (Fin d → ℝ))) :
    0 < b.coord (idx_step b sel r t) (x_step b sel r t) -
      b.coord (idx_step b sel r t) t := by
  let x := x_step b sel r t
  have hxt_ne : x ≠ t := by
    intro h
    apply ht_notMem
    rw [← h]
    exact Finset.mem_coe.mpr hx_mem
  let f : Fin (d + 1) → ℝ := fun i => b.coord i x - b.coord i t
  have hsum : (∑ i : Fin (d + 1), f i) = 0 := by
    dsimp [f]
    rw [Finset.sum_sub_distrib, b.sum_coord_apply_eq_one x, b.sum_coord_apply_eq_one t, sub_self]
  have hne : ∃ i : Fin (d + 1), f i ≠ 0 := by
    by_contra hall
    apply hxt_ne
    apply b.ext_elem
    intro i
    have hfi : f i = 0 := by
      by_contra hne_i
      exact hall ⟨i, hne_i⟩
    dsimp [f] at hfi
    linarith
  exact firstMaxIdx_pos_of_sum_zero f hsum hne

private lemma coord_pair_sum_eq {d : ℕ}
    (b : AffineBasis (Fin (d + 1)) ℝ (Fin d → ℝ))
    {t₁ x₁ t₂ x₂ : Fin d → ℝ} (hy : t₁ + x₁ = t₂ + x₂) (i : Fin (d + 1)) :
    b.coord i t₁ + b.coord i x₁ = b.coord i t₂ + b.coord i x₂ := by
  have hsub : t₁ -ᵥ t₂ = x₂ -ᵥ x₁ := by
    rw [vsub_eq_sub, vsub_eq_sub]
    calc
      t₁ - t₂ = (t₁ + x₁) - t₂ - x₁ := by abel
      _ = (t₂ + x₂) - t₂ - x₁ := by rw [hy]
      _ = x₂ - x₁ := by abel
  have hlin := congrArg ((b.coord i).linear) hsub
  rw [AffineMap.linear_apply_vsub, AffineMap.linear_apply_vsub, vsub_eq_sub, vsub_eq_sub] at hlin
  linarith

private lemma step_inj_of_le {d : ℕ} (hd : 1 ≤ d)
    (b : AffineBasis (Fin (d + 1)) ℝ (Fin d → ℝ))
    {X : Finset (Fin d → ℝ)} (hXne : X.Nonempty)
    (hX : (X : Set (Fin d → ℝ)) ⊆ convexHull ℝ (Set.range b))
    {r s : ℕ} (hrs : r ≤ s)
    (hs : s < minLights (convexHull ℝ (Set.range b)) (X : Set (Fin d → ℝ)))
    {t₁ t₂ : Fin d → ℝ}
    (ht₁_int : t₁ ∈ interior (convexHull ℝ (Set.range b)))
    (ht₂_notX : t₂ ∉ (X : Set (Fin d → ℝ)))
    (hy : t₁ + x_step b (chooseTarget b X hXne) r t₁ =
      t₂ + x_step b (chooseTarget b X hXne) s t₂) :
    r = s ∧ t₁ = t₂ := by
  let sel := chooseTarget b X hXne
  let K := convexHull ℝ (Set.range b)
  have hr : r < minLights K (X : Set (Fin d → ℝ)) := lt_of_le_of_lt hrs hs
  let x₁ := x_step b sel r t₁
  let x₂ := x_step b sel s t₂
  have hx₁_spec : x₁ ∈ X ∧ ∀ i ∈ I_step b sel r t₁, b.coord i x₁ = 0 :=
    chooseTarget_spec hd b hXne hX (lt_of_le_of_lt (card_I_step_le b sel r t₁) hr)
  have hx₂_spec : x₂ ∈ X ∧ ∀ i ∈ I_step b sel s t₂, b.coord i x₂ = 0 :=
    chooseTarget_spec hd b hXne hX (lt_of_le_of_lt (card_I_step_le b sel s t₂) hs)
  have hx₁_nonneg : ∀ i : Fin (d + 1), 0 ≤ b.coord i x₁ := by
    have hx₁K : x₁ ∈ convexHull ℝ (Set.range b) := hX (Finset.mem_coe.mpr hx₁_spec.1)
    rw [b.convexHull_eq_nonneg_coord, Set.mem_setOf_eq] at hx₁K
    exact hx₁K
  have hx₂_nonneg : ∀ i : Fin (d + 1), 0 ≤ b.coord i x₂ := by
    have hx₂K : x₂ ∈ convexHull ℝ (Set.range b) := hX (Finset.mem_coe.mpr hx₂_spec.1)
    rw [b.convexHull_eq_nonneg_coord, Set.mem_setOf_eq] at hx₂K
    exact hx₂K
  have hcoord_sum : ∀ i : Fin (d + 1),
      b.coord i t₁ + b.coord i x₁ = b.coord i t₂ + b.coord i x₂ :=
    coord_pair_sum_eq b hy
  have hI_eq : ∀ j : ℕ, j ≤ r → I_step b sel j t₁ = I_step b sel j t₂ := by
    intro j
    induction j with
    | zero =>
      intro _
      rfl
    | succ j ih =>
      intro hj1
      have hjr : j < r := by omega
      have hjs : j < s := lt_of_lt_of_le hjr hrs
      have hIj : I_step b sel j t₁ = I_step b sel j t₂ := ih (by omega)
      suffices hidx : stepIdx b sel (I_step b sel j t₁) t₁ =
          stepIdx b sel (I_step b sel j t₂) t₂ by
        dsimp only [I_step]
        rw [hidx, hIj]
      rw [← hIj]
      let q := sel (I_step b sel j t₁)
      let g : Fin (d + 1) → ℝ := fun i => b.coord i q - (b.coord i t₁ + b.coord i x₁)
      let i₁ := stepIdx b sel (I_step b sel j t₁) t₁
      let i₂ := stepIdx b sel (I_step b sel j t₁) t₂
      have hi₁_mem : i₁ ∈ I_step b sel r t₁ := idx_step_mem_I_step b sel hjr t₁
      have hi₁_zero : b.coord i₁ x₁ = 0 := hx₁_spec.2 i₁ hi₁_mem
      have hi₂_mem : i₂ ∈ I_step b sel s t₂ := by
        have heq2 : i₂ = idx_step b sel j t₂ := by
          dsimp only [i₂, idx_step]
          rw [hIj]
        rw [heq2]
        exact idx_step_mem_I_step b sel hjs t₂
      have hi₂_zero : b.coord i₂ x₂ = 0 := hx₂_spec.2 i₂ hi₂_mem
      have hg_i₁ : firstMaxIdx g = i₁ := by
        obtain ⟨hmax₁, hlt₁⟩ := firstMaxIdx_spec (fun i => b.coord i q - b.coord i t₁)
        rw [firstMaxIdx_eq_iff]
        refine ⟨fun i => ?_, fun i hi => ?_⟩
        · have h1 : b.coord i q - b.coord i t₁ ≤ b.coord i₁ q - b.coord i₁ t₁ := hmax₁ i
          have h2 : 0 ≤ b.coord i x₁ := hx₁_nonneg i
          dsimp only [g]
          linarith
        · have h1 : b.coord i q - b.coord i t₁ < b.coord i₁ q - b.coord i₁ t₁ := hlt₁ i hi
          have h2 : 0 ≤ b.coord i x₁ := hx₁_nonneg i
          dsimp only [g]
          linarith
      have hg_i₂ : firstMaxIdx g = i₂ := by
        obtain ⟨hmax₂, hlt₂⟩ := firstMaxIdx_spec (fun i => b.coord i q - b.coord i t₂)
        rw [firstMaxIdx_eq_iff]
        refine ⟨fun i => ?_, fun i hi => ?_⟩
        · have h1 : b.coord i q - b.coord i t₂ ≤ b.coord i₂ q - b.coord i₂ t₂ := hmax₂ i
          have h2 : 0 ≤ b.coord i x₂ := hx₂_nonneg i
          have h3 := hcoord_sum i
          have h4 := hcoord_sum i₂
          dsimp only [g]
          linarith
        · have h1 : b.coord i q - b.coord i t₂ < b.coord i₂ q - b.coord i₂ t₂ := hlt₂ i hi
          have h2 : 0 ≤ b.coord i x₂ := hx₂_nonneg i
          have h3 := hcoord_sum i
          have h4 := hcoord_sum i₂
          dsimp only [g]
          linarith
      exact hg_i₁.symm.trans hg_i₂
  have hIr : I_step b sel r t₁ = I_step b sel r t₂ := hI_eq r (le_refl r)
  have hxr : x_step b sel r t₂ = x₁ := by
    dsimp only [x₁, x_step]
    rw [hIr]
  have hrs_eq : r = s := by
    by_contra hne
    have hlt : r < s := lt_of_le_of_ne hrs hne
    let k := idx_step b sel r t₂
    have hx_r_t₂_mem : x_step b sel r t₂ ∈ X := by
      rw [hxr]
      exact hx₁_spec.1
    have hpos : 0 < b.coord k (x_step b sel r t₂) - b.coord k t₂ :=
      idx_step_score_pos b sel hx_r_t₂_mem ht₂_notX
    rw [hxr] at hpos
    have hk_mem : k ∈ I_step b sel s t₂ := idx_step_mem_I_step b sel hlt t₂
    have hk_zero : b.coord k x₂ = 0 := hx₂_spec.2 k hk_mem
    have ht₁_pos : 0 < b.coord k t₁ := by
      rw [interior_simplex_eq_pos_coord hd b, Set.mem_setOf_eq] at ht₁_int
      exact ht₁_int k
    have hsum_k := hcoord_sum k
    linarith
  refine ⟨hrs_eq, ?_⟩
  have hx₂_eq : x₂ = x₁ := by
    dsimp only [x₂]
    rw [← hrs_eq]
    exact hxr
  have hy' : t₁ + x₁ = t₂ + x₁ := by
    dsimp only [x₁, x₂] at hy hx₂_eq ⊢
    rwa [hx₂_eq] at hy
  exact add_right_cancel hy'

private lemma image_add_right_eq_preimage {d : ℕ} (A : Set (Fin d → ℝ)) (x : Fin d → ℝ) :
    (fun t => t + x) '' A = (fun t => t + (-x)) ⁻¹' A := by
  ext y
  simp only [Set.mem_image, Set.mem_preimage]
  constructor
  · rintro ⟨t, ht, rfl⟩
    have heq : t + x + -x = t := by abel
    rwa [heq]
  · intro hy
    refine ⟨y + -x, hy, ?_⟩
    abel

private lemma measurableSet_translate {d : ℕ} {A : Set (Fin d → ℝ)}
    (hA : MeasurableSet A) (x : Fin d → ℝ) :
    MeasurableSet ((fun t => t + x) '' A) := by
  rw [image_add_right_eq_preimage]
  exact hA.preimage (continuous_add_const (-x)).measurable

private lemma volume_translate_eq {d : ℕ} (A : Set (Fin d → ℝ)) (x : Fin d → ℝ) :
    volume ((fun t => t + x) '' A) = volume A := by
  rw [image_add_right_eq_preimage]
  exact measure_preimage_add_right volume (-x) A

private lemma volume_interior_diff_finset_eq {d : ℕ} (hd : 1 ≤ d)
    {v : Fin (d + 1) → (Fin d → ℝ)} {K : Set (Fin d → ℝ)}
    (hK_eq : K = convexHull ℝ (Set.range v)) (X : Finset (Fin d → ℝ)) :
    volume (interior K \ (X : Set (Fin d → ℝ))) = volume K := by
  haveI : Nonempty (Fin d) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hd⟩⟩
  have hK_conv : Convex ℝ K := hK_eq ▸ convex_convexHull ℝ (Set.range v)
  have hK_comp : IsCompact K := by
    rw [hK_eq]
    exact (Set.finite_range v).isCompact_convexHull ℝ
  have hK_closed : IsClosed K := hK_comp.isClosed
  have hfront_zero : volume (frontier K) = 0 := hK_conv.addHaar_frontier volume
  have hdiff_eq : K \ interior K = frontier K := by
    rw [frontier, hK_closed.closure_eq]
  have hvol_int : volume (interior K) = volume K := by
    apply le_antisymm (measure_mono interior_subset)
    have hsub : K ⊆ interior K ∪ (K \ interior K) := fun y hy => by
      by_cases hyI : y ∈ interior K
      · exact Or.inl hyI
      · exact Or.inr ⟨hy, hyI⟩
    calc
      volume K ≤ volume (interior K ∪ (K \ interior K)) := measure_mono hsub
      _ ≤ volume (interior K) + volume (K \ interior K) := measure_union_le _ _
      _ = volume (interior K) + 0 := by rw [hdiff_eq, hfront_zero]
      _ = volume (interior K) := add_zero _
  have hX_zero : volume (X : Set (Fin d → ℝ)) = 0 := Finset.measure_zero X volume
  have hvol_diff : volume (interior K \ (X : Set (Fin d → ℝ))) = volume (interior K) := by
    apply le_antisymm (measure_mono Set.sdiff_subset)
    have hsub : interior K ⊆ (interior K \ (X : Set (Fin d → ℝ))) ∪ (X : Set (Fin d → ℝ)) :=
      fun y hy => by
        by_cases hyX : y ∈ (X : Set (Fin d → ℝ))
        · exact Or.inr hyX
        · exact Or.inl ⟨hy, hyX⟩
    calc
      volume (interior K)
        ≤ volume ((interior K \ (X : Set (Fin d → ℝ))) ∪ (X : Set (Fin d → ℝ))) :=
          measure_mono hsub
      _ ≤ volume (interior K \ (X : Set (Fin d → ℝ))) + volume (X : Set (Fin d → ℝ)) :=
          measure_union_le _ _
      _ = volume (interior K \ (X : Set (Fin d → ℝ))) + 0 := by rw [hX_zero]
      _ = volume (interior K \ (X : Set (Fin d → ℝ))) := add_zero _
  exact hvol_diff.trans hvol_int

private lemma volume_simplex_add_finset_lt_top {d : ℕ}
    {v : Fin (d + 1) → (Fin d → ℝ)} {K : Set (Fin d → ℝ)}
    (hK_eq : K = convexHull ℝ (Set.range v)) (X : Finset (Fin d → ℝ)) :
    volume (K + (X : Set (Fin d → ℝ))) < ⊤ := by
  have hK_comp : IsCompact K := by
    rw [hK_eq]
    exact (Set.finite_range v).isCompact_convexHull ℝ
  have hK_lt : volume K < ⊤ := hK_comp.measure_lt_top
  have hsub : K + (X : Set (Fin d → ℝ)) ⊆ ⋃ x ∈ X, (fun t => t + x) '' K := by
    intro y hy
    rcases Set.mem_add.mp hy with ⟨t, ht, x, hx, rfl⟩
    exact Set.mem_iUnion₂.mpr ⟨x, Finset.mem_coe.mp hx, ⟨t, ht, rfl⟩⟩
  refine lt_of_le_of_lt (measure_mono hsub) ?_
  refine lt_of_le_of_lt (measure_biUnion_finset_le X (fun x => (fun t => t + x) '' K)) ?_
  rw [ENNReal.sum_lt_top]
  intro x _
  rw [volume_translate_eq]
  exact hK_lt

/-- **Proposition 12.1 (`\label{simplex}`):** Let `K ⊆ ℝ^d` (`d ≥ 1`) be a `d`-simplex and
`X ⊆ K` be finite and nonempty. Then `m_K(X) · |K| ≤ |K + X|`. -/
theorem proposition_11_1_proof {d : ℕ} (hd : 1 ≤ d) {K : Set (Fin d → ℝ)}
    (hK : IsSimplex K) {X : Finset (Fin d → ℝ)}
    (hXne : X.Nonempty) (hX : (X : Set (Fin d → ℝ)) ⊆ K) :
    (minLights K (X : Set (Fin d → ℝ)) : ℝ) * (volume K).toReal ≤
      (volume (K + (X : Set (Fin d → ℝ)))).toReal := by
  obtain ⟨v, hv_ind, hK_eq⟩ := hK
  let b : AffineBasis (Fin (d + 1)) ℝ (Fin d → ℝ) :=
    ⟨v, hv_ind, affineSpan_range_eq_top_of_simplex hv_ind⟩
  have hKb : K = convexHull ℝ (Set.range b) := hK_eq
  have hXb : (X : Set (Fin d → ℝ)) ⊆ convexHull ℝ (Set.range b) := by
    rwa [← hKb]
  let m : ℕ := minLights K (X : Set (Fin d → ℝ))
  have hm_eq : m = minLights (convexHull ℝ (Set.range b)) (X : Set (Fin d → ℝ)) := by
    dsimp only [m]
    rw [hKb]
  let sel : Finset (Fin (d + 1)) → (Fin d → ℝ) := chooseTarget b X hXne
  let T₀ : Set (Fin d → ℝ) := interior K \ (X : Set (Fin d → ℝ))
  have hT₀_meas : MeasurableSet T₀ :=
    isOpen_interior.measurableSet.diff X.finite_toSet.isClosed.measurableSet
  have hT₀_vol : volume T₀ = volume K :=
    volume_interior_diff_finset_eq hd hK_eq X
  let A : Fin m → (Fin d → ℝ) → Set (Fin d → ℝ) :=
    fun r x => T₀ ∩ {t : Fin d → ℝ | x_step b sel r.val t = x}
  have hA_meas : ∀ (r : Fin m) (x : Fin d → ℝ), MeasurableSet (A r x) :=
    fun r x => hT₀_meas.inter (measurableSet_x_step_eq b sel r.val x)
  have hA_sum : ∀ r : Fin m, (∑ x ∈ X, volume (A r x)) = volume K := by
    intro r
    have hr_lt : r.val < minLights (convexHull ℝ (Set.range b)) (X : Set (Fin d → ℝ)) := by
      rw [← hm_eq]
      exact r.isLt
    have hdisj : Set.PairwiseDisjoint (X : Set (Fin d → ℝ)) (A r) := by
      intro x₁ _ x₂ _ hne
      rw [Function.onFun, Set.disjoint_left]
      intro t ht₁ ht₂
      have hx₁ : x_step b sel r.val t = x₁ := ht₁.2
      have hx₂ : x_step b sel r.val t = x₂ := ht₂.2
      exact hne (hx₁.symm.trans hx₂)
    have hunion : (⋃ x ∈ X, A r x) = T₀ := by
      ext t
      rw [Set.mem_iUnion₂]
      constructor
      · rintro ⟨x, _, htx⟩
        exact htx.1
      · intro ht
        have hmemX : x_step b sel r.val t ∈ X :=
          (chooseTarget_spec hd b hXne hXb
            (lt_of_le_of_lt (card_I_step_le b sel r.val t) hr_lt)).1
        exact ⟨x_step b sel r.val t, hmemX, ⟨ht, rfl⟩⟩
    rw [← measure_biUnion_finset hdisj (fun x _ => hA_meas r x), hunion, hT₀_vol]
  let P : Finset (Fin m × (Fin d → ℝ)) := Finset.univ ×ˢ X
  let B : Fin m × (Fin d → ℝ) → Set (Fin d → ℝ) :=
    fun p => (fun t => t + p.2) '' A p.1 p.2
  have hB_meas : ∀ p : Fin m × (Fin d → ℝ), MeasurableSet (B p) :=
    fun p => measurableSet_translate (hA_meas p.1 p.2) p.2
  have hB_disj : Set.PairwiseDisjoint (P : Set (Fin m × (Fin d → ℝ))) B := by
    intro p₁ _ p₂ _ hp_ne
    rw [Function.onFun, Set.disjoint_left]
    rintro y ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, hy⟩
    have ht₁_int : t₁ ∈ interior (convexHull ℝ (Set.range b)) := by
      rw [← hKb]
      exact ht₁.1.1
    have ht₁_notX : t₁ ∉ (X : Set (Fin d → ℝ)) := ht₁.1.2
    have ht₂_int : t₂ ∈ interior (convexHull ℝ (Set.range b)) := by
      rw [← hKb]
      exact ht₂.1.1
    have ht₂_notX : t₂ ∉ (X : Set (Fin d → ℝ)) := ht₂.1.2
    have hx₁_eq : x_step b sel p₁.1.val t₁ = p₁.2 := ht₁.2
    have hx₂_eq : x_step b sel p₂.1.val t₂ = p₂.2 := ht₂.2
    have hy_step : t₁ + x_step b sel p₁.1.val t₁ = t₂ + x_step b sel p₂.1.val t₂ := by
      rw [hx₁_eq, hx₂_eq]
      exact hy.symm
    have hp₁_lt : p₁.1.val < minLights (convexHull ℝ (Set.range b)) (X : Set (Fin d → ℝ)) := by
      rw [← hm_eq]
      exact p₁.1.isLt
    have hp₂_lt : p₂.1.val < minLights (convexHull ℝ (Set.range b)) (X : Set (Fin d → ℝ)) := by
      rw [← hm_eq]
      exact p₂.1.isLt
    have hrt_eq : p₁.1.val = p₂.1.val ∧ t₁ = t₂ := by
      rcases le_total p₁.1.val p₂.1.val with hle | hle
      · exact step_inj_of_le hd b hXne hXb hle hp₂_lt ht₁_int ht₂_notX hy_step
      · obtain ⟨hsr, ht₂₁⟩ :=
          step_inj_of_le hd b hXne hXb hle hp₁_lt ht₂_int ht₁_notX hy_step.symm
        exact ⟨hsr.symm, ht₂₁.symm⟩
    have hr_eq : p₁.1 = p₂.1 := Fin.ext hrt_eq.1
    have hx_eq : p₁.2 = p₂.2 := by
      rw [← hx₁_eq, ← hx₂_eq, hrt_eq.1, hrt_eq.2]
    exact hp_ne (Prod.ext hr_eq hx_eq)
  have hB_sub : (⋃ p ∈ P, B p) ⊆ K + (X : Set (Fin d → ℝ)) := by
    intro y hy
    rw [Set.mem_iUnion₂] at hy
    rcases hy with ⟨p, hp, ⟨t, ht, rfl⟩⟩
    have htK : t ∈ K := interior_subset ht.1.1
    have hpX : p.2 ∈ (X : Set (Fin d → ℝ)) :=
      Finset.mem_coe.mpr (Finset.mem_product.mp hp).2
    exact Set.add_mem_add htK hpX
  have hsum_B : (∑ p ∈ P, volume (B p)) = (m : ℝ≥0∞) * volume K := by
    dsimp only [P]
    rw [Finset.sum_product]
    calc
      (∑ r ∈ (Finset.univ : Finset (Fin m)), ∑ x ∈ X, volume (B (r, x)))
        = ∑ r ∈ (Finset.univ : Finset (Fin m)), ∑ x ∈ X, volume (A r x) := by
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun x _ => ?_
            exact volume_translate_eq (A r x) x
      _ = ∑ _r ∈ (Finset.univ : Finset (Fin m)), volume K := by
            refine Finset.sum_congr rfl fun r _ => ?_
            exact hA_sum r
      _ = (m : ℝ≥0∞) * volume K := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hvol_le : (m : ℝ≥0∞) * volume K ≤ volume (K + (X : Set (Fin d → ℝ))) := by
    rw [← hsum_B, ← measure_biUnion_finset hB_disj (fun p _ => hB_meas p)]
    exact measure_mono hB_sub
  have hKX_ne_top : volume (K + (X : Set (Fin d → ℝ))) ≠ ⊤ :=
    ne_of_lt (volume_simplex_add_finset_lt_top hK_eq X)
  have htoReal := ENNReal.toReal_mono hKX_ne_top hvol_le
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at htoReal
  exact htoReal

end HadwigerNoTriple.Simplex
