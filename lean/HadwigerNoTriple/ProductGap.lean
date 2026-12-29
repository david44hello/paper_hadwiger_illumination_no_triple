-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HadwigerNoTriple.Basic
public import HadwigerNoTriple.UniformGap
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Section 16: Uniform Gap in Products (Corollary 16.1)

Proves Corollary 16.1 (`\label{M-prod}`) of version 2 of the paper via the subgraph representation
`{(u_i, t_i) | 0 ≤ t_i < f_{i, a}(u_i)}`, the union measure `B(Z)`, fiber slicing with
independent random matchings outside one factor, inclusion-exclusion tradeoff, and the
nested-box equality `B(Y) = V_{⊗ μ^{(i)}}(Y)` under `HasEqualPosTranslateDensities`.
-/

open MeasureTheory Set Finset
open scoped Pointwise ENNReal BigOperators Classical

@[expose] public section

namespace HadwigerNoTriple.ProductGap

/-! ### Section 1: Product Geometry, Illumination, and Algebraic Tradeoff -/

private lemma finrank_pi_pos {κ : Type*} [Fintype κ] [Nonempty κ]
    {d : κ → ℕ} (hd : ∀ i, 1 ≤ d i) :
    1 ≤ Module.finrank ℝ (∀ i : κ, Fin (d i) → ℝ) := by
  rw [Module.finrank_pi_fintype]
  obtain ⟨i₀⟩ := ‹Nonempty κ›
  calc 1 ≤ d i₀ := hd i₀
    _ = Module.finrank ℝ (Fin (d i₀) → ℝ) := by simp
    _ ≤ ∑ i : κ, Module.finrank ℝ (Fin (d i) → ℝ) :=
        Finset.single_le_sum (f := fun i => Module.finrank ℝ (Fin (d i) → ℝ))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i₀)

private lemma mem_frontier_pi_of_mem_frontier {κ : Type*} [Fintype κ]
    {d : κ → ℕ} {K : ∀ i : κ, Set (Fin (d i) → ℝ)} (hK : ∀ i, IsConvexBody (K i))
    {x : ∀ i : κ, Fin (d i) → ℝ} (hxK : ∀ i, x i ∈ K i)
    (hxF : ∃ i, x i ∈ frontier (K i)) :
    x ∈ frontier (Set.univ.pi K) := by
  rw [(IsConvexBody.pi hK).frontier_eq_sdiff]
  refine ⟨fun i _ => hxK i, fun hxint => ?_⟩
  rw [interior_pi_set Set.finite_univ] at hxint
  obtain ⟨i, hi⟩ := hxF
  exact hi.2 (hxint i (Set.mem_univ i))

private lemma illuminates_pi_of_forall {κ : Type*} [Fintype κ] [Nonempty κ]
    {d : κ → ℕ} {K : ∀ i : κ, Set (Fin (d i) → ℝ)} (hK : ∀ i, IsConvexBody (K i))
    {u x : ∀ i : κ, Fin (d i) → ℝ} (hxK : ∀ i, x i ∈ K i)
    (hu : ∀ i, Illuminates (K i) (u i) (x i)) :
    Illuminates (Set.univ.pi K) u x := by
  obtain ⟨i₀⟩ := ‹Nonempty κ›
  have hu_ne : u ≠ 0 := fun h0 => (hu i₀).1 (congrFun h0 i₀)
  choose s hs_pos hs_int using fun i => (hu i).2
  let s₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty s
  have hs₀_pos : 0 < s₀ := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty s
    rw [show s₀ = s i from hi]; exact hs_pos i
  refine ⟨hu_ne, s₀, hs₀_pos, ?_⟩
  rw [interior_pi_set Set.finite_univ]
  intro i _
  exact Illuminates.mono (hK i).1 (hxK i) (hs_pos i) (hs_int i) hs₀_pos
    (Finset.inf'_le s (Finset.mem_univ i))

private lemma areCompatible_pi_iff {κ : Type*} [Fintype κ]
    {d : κ → ℕ} {K : ∀ i : κ, Set (Fin (d i) → ℝ)} (hK : ∀ i, IsConvexBody (K i))
    {x y : ∀ i : κ, Fin (d i) → ℝ} (hx : ∀ i, x i ∈ K i) (hy : ∀ i, y i ∈ K i) :
    AreCompatible (Set.univ.pi K) x y ↔
      x ≠ y ∧ ∀ i, x i = y i ∨ AreCompatible (K i) (x i) (y i) := by
  constructor
  · intro h
    refine ⟨h.1, fun i => ?_⟩
    by_cases hxy : x i = y i
    · exact Or.inl hxy
    · right
      rw [areCompatible_iff_inter_interior_nonempty (IsConvexBody.pi hK)
        (fun j _ => hx j) (fun j _ => hy j) h.1] at h
      rw [areCompatible_iff_inter_interior_nonempty (hK i) (hx i) (hy i) hxy]
      obtain ⟨z, ⟨p, hp, hpz⟩, ⟨q, hq, hqz⟩⟩ := h
      rw [interior_pi_set Set.finite_univ] at hp hq
      exact ⟨z i, ⟨p i, hp i (Set.mem_univ i), congrFun hpz i⟩,
        ⟨q i, hq i (Set.mem_univ i), congrFun hqz i⟩⟩
  · rintro ⟨hxy, hall⟩
    rw [areCompatible_iff_inter_interior_nonempty (IsConvexBody.pi hK)
      (fun j _ => hx j) (fun j _ => hy j) hxy]
    have hcoord : ∀ i : κ, ∃ p ∈ interior (K i), ∃ q ∈ interior (K i), p + x i = q + y i := by
      intro i
      rcases hall i with heq | hcomp
      · obtain ⟨p, hp⟩ := (hK i).2.2
        exact ⟨p, hp, p, hp, by rw [heq]⟩
      · rw [areCompatible_iff_inter_interior_nonempty (hK i) (hx i) (hy i) hcomp.1] at hcomp
        obtain ⟨z, ⟨p, hp, hpz⟩, ⟨q, hq, hqz⟩⟩ := hcomp
        exact ⟨p, hp, q, hq, hpz.trans hqz.symm⟩
    choose p hp q hq hpq using hcoord
    refine ⟨p + x, ⟨p, ?_, rfl⟩, ⟨q, ?_, ?_⟩⟩
    · rw [interior_pi_set Set.finite_univ]; exact fun i _ => hp i
    · rw [interior_pi_set Set.finite_univ]; exact fun i _ => hq i
    · funext i; exact (hpq i).symm

private lemma minLights_le_card {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} (hK : IsConvexBody K) {Z : Finset E} (hZ : (Z : Set E) ⊆ frontier K) :
    minLights K (Z : Set E) ≤ Z.card := by
  obtain ⟨p, hp⟩ := hK.2.2
  refine (minLights_le_of_illuminatesSet (U := Z.image (fun z => p - z)) ?_).trans
    Finset.card_image_le
  intro z hz
  exact ⟨p - z, Finset.mem_image_of_mem _ hz,
    illuminates_sub_of_mem_interior (fun h => (hZ hz).2 (h ▸ hp)) hp⟩

private lemma minLights_add_one_le_card_of_compat {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : Set E} (hK : IsConvexBody K) {Z : Finset E}
    (hZ : (Z : Set E) ⊆ frontier K)
    (hCompat : ∃ x ∈ Z, ∃ y ∈ Z, AreCompatible K x y) :
    minLights K (Z : Set E) + 1 ≤ Z.card := by
  obtain ⟨x, hxZ, y, hyZ, hxy_ne, u, hux, huy⟩ := hCompat
  obtain ⟨p, hp⟩ := hK.2.2
  let rest := (Z.erase x).erase y
  let U : Finset E := insert u (rest.image (fun z => p - z))
  have hUill : IlluminatesSet K U (Z : Set E) := by
    intro z hz
    by_cases hzx : z = x
    · subst hzx; exact ⟨u, Finset.mem_insert_self _ _, hux⟩
    · by_cases hzy : z = y
      · subst hzy; exact ⟨u, Finset.mem_insert_self _ _, huy⟩
      · have hzrest : z ∈ rest :=
          Finset.mem_erase.mpr ⟨hzy, Finset.mem_erase.mpr ⟨hzx, hz⟩⟩
        exact ⟨p - z, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hzrest),
          illuminates_sub_of_mem_interior (fun h => (hZ hz).2 (h ▸ hp)) hp⟩
  have hUcard : U.card ≤ 1 + rest.card := by
    calc U.card ≤ (rest.image (fun z => p - z)).card + 1 := Finset.card_insert_le _ _
      _ ≤ rest.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
      _ = 1 + rest.card := Nat.add_comm _ _
  have hy_in : y ∈ Z.erase x := Finset.mem_erase.mpr ⟨hxy_ne.symm, hyZ⟩
  have hrest_card : rest.card = Z.card - 2 := by
    dsimp [rest]
    rw [Finset.card_erase_of_mem hy_in, Finset.card_erase_of_mem hxZ]
    omega
  have hZcard : 2 ≤ Z.card := Finset.one_lt_card.mpr ⟨x, hxZ, y, hyZ, hxy_ne⟩
  have hm := minLights_le_of_illuminatesSet hUill
  omega

private lemma minLights_biUnion_le {E α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] (hdim : 1 ≤ Module.finrank ℝ E)
    {K : Set E} (hK : IsConvexBody K) (I : Finset α) (Z : α → Finset E)
    (hZ : ∀ a ∈ I, (Z a : Set E) ⊆ K) :
    minLights K ((I.biUnion Z : Finset E) : Set E) ≤ ∑ a ∈ I, minLights K (Z a : Set E) := by
  have hch : ∀ a ∈ I, ∃ U : Finset E, U.card = minLights K (Z a : Set E) ∧
      IlluminatesSet K U (Z a : Set E) := fun a ha =>
    exists_minLights_attained hdim hK (hZ a ha)
  choose U hUcard hUill using hch
  let Uall : Finset E := I.attach.biUnion (fun a => U a.1 a.2)
  have hUall_ill : IlluminatesSet K Uall ((I.biUnion Z : Finset E) : Set E) := by
    intro x hx
    obtain ⟨a, haI, hxa⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hx)
    obtain ⟨u, huU, huill⟩ := hUill a haI x hxa
    exact ⟨u, Finset.mem_biUnion.mpr ⟨⟨a, haI⟩, Finset.mem_attach _ _, huU⟩, huill⟩
  calc minLights K ((I.biUnion Z : Finset E) : Set E)
      ≤ Uall.card := minLights_le_of_illuminatesSet hUall_ill
    _ ≤ ∑ a ∈ I.attach, (U a.1 a.2).card := Finset.card_biUnion_le
    _ = ∑ a ∈ I.attach, minLights K (Z a.1 : Set E) :=
        Finset.sum_congr rfl fun a _ => hUcard a.1 a.2
    _ = ∑ a ∈ I, minLights K (Z a : Set E) :=
        Finset.sum_attach I (fun a => minLights K (Z a : Set E))

private lemma max_tradeoff {β δ N q D : ℝ} (_hβ : 0 < β) (hδ : 0 < δ) (hN : 0 ≤ N)
    (h1 : β - N * q ≤ D) (h2 : δ * q ≤ D) :
    β * δ / (N + δ) ≤ D := by
  have hden : 0 < N + δ := by linarith
  rw [div_le_iff₀ hden]
  nlinarith

/-! ### Section 2: Measure-Theoretic Helpers for `Measure.pi`, `sumTranslates`, and `dens` -/

private lemma finset_sum_measure_apply {E α : Type*} [MeasurableSpace E]
    (S : Finset α) (f : α → Measure E) (s : Set E) :
    (∑ x ∈ S, f x) s = ∑ x ∈ S, f x s := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih => simp [Finset.sum_insert ha, ih]

private lemma single_le_finset_sum_measure {E α : Type*} [MeasurableSpace E]
    (S : Finset α) (f : α → Measure E) {a : α} (ha : a ∈ S) :
    f a ≤ ∑ x ∈ S, f x :=
  Measure.le_iff'.mpr fun s => by
    rw [finset_sum_measure_apply]
    exact Finset.single_le_sum (f := fun x => f x s) (fun _ _ => bot_le) ha

private lemma isProbabilityMeasure_translateMeasure {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsProbabilityMeasure μ] (x : E) :
    IsProbabilityMeasure (translateMeasure μ x) := by
  constructor
  have hcont : Continuous (fun t : E => t + x) := continuous_id.add continuous_const
  rw [translateMeasure, Measure.map_apply hcont.measurable MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

private lemma lintegral_finset_sum_eq {Ω α : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (s : Finset α) (f : α → Ω → ℝ≥0∞)
    (hf : ∀ a ∈ s, Measurable (f a)) :
    ∫⁻ x, ∑ a ∈ s, f a x ∂μ = ∑ a ∈ s, ∫⁻ x, f a x ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa : Measurable (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ b ∈ s, Measurable (f b) := fun b hb => hf b (Finset.mem_insert_of_mem hb)
    simp_rw [Finset.sum_insert ha]
    rw [lintegral_add_left hfa, ih hfs]

private lemma sum_piFinset_prod {κ : Type*} [Fintype κ] [DecidableEq κ]
    {α : κ → Type*} {R : Type*} [CommSemiring R]
    (t : ∀ i : κ, Finset (α i)) (f : ∀ i : κ, α i → R) :
    ∑ p ∈ Fintype.piFinset t, ∏ i : κ, f i (p i) = ∏ i : κ, ∑ a ∈ t i, f i a := by
  have h := Fintype.prod_sum (fun (i : κ) (a : t i) => f i a.1)
  have hL : (∏ i : κ, ∑ a : t i, f i a.1) = ∏ i : κ, ∑ a ∈ t i, f i a :=
    Finset.prod_congr rfl fun i _ => by rw [Finset.univ_eq_attach, Finset.sum_attach (t i) (f i)]
  rw [hL] at h
  rw [h]
  refine Finset.sum_bij (fun p hp i => ⟨p i, Fintype.mem_piFinset.mp hp i⟩) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro p₁ _ p₂ _ heq; funext i; exact congrArg Subtype.val (congrFun heq i)
  · intro q _; exact ⟨fun i => (q i).1, Fintype.mem_piFinset.mpr fun i => (q i).2, rfl⟩
  · intro _ _; rfl

private lemma isFiniteMeasure_sumTranslates {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsProbabilityMeasure μ] (S : Finset E) :
    IsFiniteMeasure (sumTranslates μ S) := by
  constructor
  change (∑ x ∈ S, translateMeasure μ x) Set.univ < ⊤
  rw [finset_sum_measure_apply]
  refine ENNReal.sum_lt_top.mpr fun x _ => ?_
  have := isProbabilityMeasure_translateMeasure μ x
  exact measure_lt_top _ _

/-- The uniform probability measure on `[0, 1] ⊂ ℝ`. -/
private noncomputable def unitVol : Measure ℝ :=
  volume.restrict (Set.Icc (0 : ℝ) 1)

private instance isProbabilityMeasure_unitVol : IsProbabilityMeasure unitVol := by
  constructor
  simp [unitVol, Real.volume_Icc]

private lemma unitVol_Ico {r : ℝ} (_hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    unitVol (Set.Ico (0 : ℝ) r) = ENNReal.ofReal r := by
  rw [unitVol, Measure.restrict_apply measurableSet_Ico]
  have hsub : Set.Ico (0 : ℝ) r ⊆ Set.Icc (0 : ℝ) 1 := fun t ht => ⟨ht.1, ht.2.le.trans hr1⟩
  rw [Set.inter_eq_left.mpr hsub, Real.volume_Ico, sub_zero]

/-- Capped real-valued Radon–Nikodym density `min (dμ_a / dλ) 1`, everywhere in `[0, 1]`. -/
private noncomputable def dens {d : ℕ} (μ : Measure (Fin d → ℝ)) (S : Finset (Fin d → ℝ))
    (a : Fin d → ℝ) (u : Fin d → ℝ) : ℝ :=
  (min ((translateMeasure μ a).rnDeriv (sumTranslates μ S) u) 1).toReal

private lemma measurable_dens {d : ℕ} (μ : Measure (Fin d → ℝ)) (S : Finset (Fin d → ℝ))
    (a : Fin d → ℝ) : Measurable (dens μ S a) :=
  ((Measure.measurable_rnDeriv _ _).min measurable_const).ennreal_toReal

private lemma dens_nonneg {d : ℕ} (μ : Measure (Fin d → ℝ)) (S : Finset (Fin d → ℝ))
    (a u : Fin d → ℝ) : 0 ≤ dens μ S a u :=
  ENNReal.toReal_nonneg

private lemma dens_le_one {d : ℕ} (μ : Measure (Fin d → ℝ)) (S : Finset (Fin d → ℝ))
    (a u : Fin d → ℝ) : dens μ S a u ≤ 1 := by
  unfold dens
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simp)

private lemma ofReal_dens {d : ℕ} (μ : Measure (Fin d → ℝ)) (S : Finset (Fin d → ℝ))
    (a u : Fin d → ℝ) :
    ENNReal.ofReal (dens μ S a u) = min ((translateMeasure μ a).rnDeriv (sumTranslates μ S) u) 1 := by
  unfold dens
  exact ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _))

private lemma rnDeriv_le_one_ae {d : ℕ} (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    (S : Finset (Fin d → ℝ)) {a : Fin d → ℝ} (ha : a ∈ S) :
    (translateMeasure μ a).rnDeriv (sumTranslates μ S) ≤ᵐ[sumTranslates μ S] 1 := by
  have := isProbabilityMeasure_translateMeasure μ a
  have := isFiniteMeasure_sumTranslates μ S
  have hle : translateMeasure μ a ≤ sumTranslates μ S :=
    single_le_finset_sum_measure S (fun y => translateMeasure μ y) ha
  have hac : translateMeasure μ a ≪ sumTranslates μ S := Measure.absolutelyContinuous_of_le hle
  refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv _ _)
    fun s _ _ => ?_
  rw [Measure.setLIntegral_rnDeriv hac s]
  simp only [Pi.one_apply, setLIntegral_one]
  exact hle s

private lemma ofReal_dens_ae_eq_rnDeriv {d : ℕ} (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    (S : Finset (Fin d → ℝ)) {a : Fin d → ℝ} (ha : a ∈ S) :
    (fun u => ENNReal.ofReal (dens μ S a u)) =ᵐ[sumTranslates μ S]
      (translateMeasure μ a).rnDeriv (sumTranslates μ S) := by
  filter_upwards [rnDeriv_le_one_ae μ S ha] with u hu
  rw [ofReal_dens, min_eq_left (by simpa using hu)]

private lemma translateMeasure_eq_withDensity_dens {d : ℕ} (μ : Measure (Fin d → ℝ))
    [IsProbabilityMeasure μ] (S : Finset (Fin d → ℝ)) {a : Fin d → ℝ} (ha : a ∈ S) :
    translateMeasure μ a =
      (sumTranslates μ S).withDensity (fun u => ENNReal.ofReal (dens μ S a u)) := by
  have := isProbabilityMeasure_translateMeasure μ a
  have := isFiniteMeasure_sumTranslates μ S
  have hle : translateMeasure μ a ≤ sumTranslates μ S :=
    single_le_finset_sum_measure S (fun y => translateMeasure μ y) ha
  have hac : translateMeasure μ a ≪ sumTranslates μ S := Measure.absolutelyContinuous_of_le hle
  calc translateMeasure μ a
      = (sumTranslates μ S).withDensity ((translateMeasure μ a).rnDeriv (sumTranslates μ S)) :=
        (Measure.withDensity_rnDeriv_eq _ _ hac).symm
    _ = (sumTranslates μ S).withDensity (fun u => ENNReal.ofReal (dens μ S a u)) :=
        withDensity_congr_ae (ofReal_dens_ae_eq_rnDeriv μ S ha).symm

/-- Envelope characterization relative to ANY finite dominating reference measure `lam`
whose densities represent `translateMeasure μ x` for all `x ∈ Y`. -/
private lemma translateEnvelope_eq_lintegral_sup_of_withDensity
    {E : Type*} [MeasurableSpace E] [Add E]
    (μ : Measure E) [IsProbabilityMeasure μ]
    (Y : Finset E) (lam : Measure E) [IsFiniteMeasure lam]
    (f : E → E → ℝ≥0∞)
    (hf_meas : ∀ x ∈ Y, Measurable (f x))
    (hf_eq : ∀ x ∈ Y, translateMeasure μ x = lam.withDensity (f x)) :
    translateEnvelope μ (Y : Set E) = (∫⁻ u, Y.sup (fun x => f x u) ∂lam).toReal := by
  let g : E → ℝ≥0∞ := fun u => Y.sup (fun x => f x u)
  have h_enn : sInf {r : ℝ≥0∞ | ∃ ν : Measure E,
      (∀ x ∈ (Y : Set E), translateMeasure μ x ≤ ν) ∧ ν Set.univ = r} = ∫⁻ u, g u ∂lam := by
    apply le_antisymm
    · refine sInf_le ⟨lam.withDensity g, fun x hx => ?_, ?_⟩
      · rw [hf_eq x hx]
        exact withDensity_mono (Filter.Eventually.of_forall fun u =>
          Finset.le_sup (f := fun y => f y u) hx)
      · rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    · refine le_sInf ?_
      rintro r ⟨ν, hν, rfl⟩
      by_cases hνtop : ν Set.univ = ⊤
      · rw [hνtop]; exact le_top
      have : IsFiniteMeasure ν := ⟨lt_top_iff_ne_top.mpr hνtop⟩
      have hle_ae : ∀ x ∈ Y, f x ≤ᵐ[lam] ν.rnDeriv lam := by
        intro x hx
        have hac : translateMeasure μ x ≪ lam := by
          rw [hf_eq x hx]; exact withDensity_absolutelyContinuous lam (f x)
        obtain ⟨A, hAm, hAsing, hAlam⟩ := ν.mutuallySingular_singularPart lam
        refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (hf_meas x hx) fun s hs _ => ?_
        have h1 : ∫⁻ u in s, f x u ∂lam = translateMeasure μ x s := by
          rw [hf_eq x hx, withDensity_apply _ hs]
        have h2 : translateMeasure μ x s = translateMeasure μ x (s ∩ A) := by
          have hdiff : translateMeasure μ x (s \ A) = 0 :=
            measure_mono_null (Set.sdiff_subset_compl s A) (hac hAlam)
          have hunion : s = (s ∩ A) ∪ (s \ A) := (Set.inter_union_sdiff s A).symm
          conv_lhs => rw [hunion]
          rw [measure_union (Set.disjoint_sdiff_right.mono_left Set.inter_subset_right) (hs.diff hAm),
            hdiff, add_zero]
        have h3 : translateMeasure μ x (s ∩ A) ≤ ν (s ∩ A) := hν x hx (s ∩ A)
        have h4 : ν (s ∩ A) = ∫⁻ u in s ∩ A, ν.rnDeriv lam u ∂lam := by
          have hdec := ν.haveLebesgueDecomposition_add lam
          conv_lhs => rw [hdec]
          simp only [add_apply]
          have h0 : ν.singularPart lam (s ∩ A) = 0 :=
            measure_mono_null Set.inter_subset_right hAsing
          rw [h0, zero_add, withDensity_apply _ (hs.inter hAm)]
        rw [h1, h2]
        exact h3.trans (h4.le.trans (lintegral_mono_set Set.inter_subset_left))
      have hg_ae : g ≤ᵐ[lam] ν.rnDeriv lam := by
        have hall : ∀ᵐ u ∂lam, ∀ x ∈ Y, f x u ≤ ν.rnDeriv lam u :=
          (ae_ball_iff Y.countable_toSet).mpr hle_ae
        filter_upwards [hall] with u hu
        exact Finset.sup_le hu
      calc ∫⁻ u, g u ∂lam ≤ ∫⁻ u, ν.rnDeriv lam u ∂lam := lintegral_mono_ae hg_ae
        _ ≤ ν Set.univ := Measure.lintegral_rnDeriv_le
  unfold translateEnvelope
  rw [h_enn]

/-- Positive common mass between distinct points `a, b ∈ S ⊆ K` implies compatibility in `K`. -/
private lemma areCompatible_of_commonMass_pos {d : ℕ} {K : Set (Fin d → ℝ)} (hK : IsConvexBody K)
    {S : Finset (Fin d → ℝ)} (hSK : (S : Set (Fin d → ℝ)) ⊆ K)
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] (hμint : μ (interior K) = 1)
    {a b : Fin d → ℝ} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
    (hpos : 0 < commonMass μ S a b) :
    AreCompatible K a b := by
  by_contra hnot
  have hdisj : ((fun t => t + a) '' interior K) ∩ ((fun t => t + b) '' interior K) = ∅ := by
    by_contra hne
    exact hnot ((areCompatible_iff_inter_interior_nonempty hK (hSK ha) (hSK hb) hab).mpr
      (Set.ne_empty_iff_nonempty.mp hne))
  let Aa : Set (Fin d → ℝ) := (fun t => t + a) '' interior K
  let Ab : Set (Fin d → ℝ) := (fun t => t + b) '' interior K
  have hAa_m : MeasurableSet Aa :=
    ((Homeomorph.addRight a).isOpenMap _ isOpen_interior).measurableSet
  have hAb_m : MeasurableSet Ab :=
    ((Homeomorph.addRight b).isOpenMap _ isOpen_interior).measurableSet
  have htr_eq : ∀ x : Fin d → ℝ,
      translateMeasure μ x ((fun t => t + x) '' interior K) = 1 := fun x => by
    have hcont : Continuous (fun t : Fin d → ℝ => t + x) := continuous_id.add continuous_const
    have hm : MeasurableSet ((fun t => t + x) '' interior K) :=
      ((Homeomorph.addRight x).isOpenMap _ isOpen_interior).measurableSet
    rw [translateMeasure, Measure.map_apply hcont.measurable hm,
      Set.preimage_image_eq _ (add_left_injective x), hμint]
  have htr_compl : ∀ x : Fin d → ℝ,
      translateMeasure μ x ((fun t => t + x) '' interior K)ᶜ = 0 := fun x => by
    have := isProbabilityMeasure_translateMeasure μ x
    have hm : MeasurableSet ((fun t => t + x) '' interior K) :=
      ((Homeomorph.addRight x).isOpenMap _ isOpen_interior).measurableSet
    rw [prob_compl_eq_zero_iff hm]
    exact htr_eq x
  have := isFiniteMeasure_sumTranslates μ S
  have := isProbabilityMeasure_translateMeasure μ a
  have := isProbabilityMeasure_translateMeasure μ b
  let lam := sumTranslates μ S
  have hac_a : translateMeasure μ a ≪ lam :=
    Measure.absolutelyContinuous_of_le (single_le_finset_sum_measure S _ ha)
  have hac_b : translateMeasure μ b ≪ lam :=
    Measure.absolutelyContinuous_of_le (single_le_finset_sum_measure S _ hb)
  have hAa_sub : Aa ⊆ Abᶜ := Set.disjoint_iff_inter_eq_empty.mpr hdisj |>.subset_compl_right
  have hzero : ∫⁻ u, min ((translateMeasure μ a).rnDeriv lam u)
      ((translateMeasure μ b).rnDeriv lam u) ∂lam = 0 := by
    rw [← lintegral_add_compl _ hAa_m]
    have h1 : ∫⁻ u in Aa, min ((translateMeasure μ a).rnDeriv lam u)
        ((translateMeasure μ b).rnDeriv lam u) ∂lam = 0 := by
      refine le_antisymm ?_ bot_le
      calc ∫⁻ u in Aa, min ((translateMeasure μ a).rnDeriv lam u)
              ((translateMeasure μ b).rnDeriv lam u) ∂lam
          ≤ ∫⁻ u in Aa, (translateMeasure μ b).rnDeriv lam u ∂lam :=
            setLIntegral_mono' hAa_m fun u _ => min_le_right _ _
        _ = translateMeasure μ b Aa := Measure.setLIntegral_rnDeriv hac_b Aa
        _ ≤ translateMeasure μ b Abᶜ := measure_mono hAa_sub
        _ = 0 := htr_compl b
    have h2 : ∫⁻ u in Aaᶜ, min ((translateMeasure μ a).rnDeriv lam u)
        ((translateMeasure μ b).rnDeriv lam u) ∂lam = 0 := by
      refine le_antisymm ?_ bot_le
      calc ∫⁻ u in Aaᶜ, min ((translateMeasure μ a).rnDeriv lam u)
              ((translateMeasure μ b).rnDeriv lam u) ∂lam
          ≤ ∫⁻ u in Aaᶜ, (translateMeasure μ a).rnDeriv lam u ∂lam :=
            setLIntegral_mono' hAa_m.compl fun u _ => min_le_left _ _
        _ = translateMeasure μ a Aaᶜ := Measure.setLIntegral_rnDeriv hac_a Aaᶜ
        _ = 0 := htr_compl a
    rw [h1, h2, add_zero]
  unfold commonMass at hpos
  change 0 < (∫⁻ u, min ((translateMeasure μ a).rnDeriv lam u)
      ((translateMeasure μ b).rnDeriv lam u) ∂lam).toReal at hpos
  rw [hzero, ENNReal.toReal_zero] at hpos
  exact lt_irrefl 0 hpos

/-! ### Section 3: Subgraph Representation, `factorMeasure`, `prodRepMeasure`, `unionMass` -/

/-- The subgraph representing set `R_{a} = {(u, t) | 0 ≤ t < dens μ S a u}`. -/
private def repSet {d : ℕ} (μ : Measure (Fin d → ℝ)) (S : Finset (Fin d → ℝ))
    (a : Fin d → ℝ) : Set ((Fin d → ℝ) × ℝ) :=
  {p | 0 ≤ p.2 ∧ p.2 < dens μ S a p.1}

private lemma measurableSet_repSet {d : ℕ} (μ : Measure (Fin d → ℝ))
    (S : Finset (Fin d → ℝ)) (a : Fin d → ℝ) : MeasurableSet (repSet μ S a) := by
  have h1 : MeasurableSet {p : (Fin d → ℝ) × ℝ | (0 : ℝ) ≤ p.2} :=
    measurableSet_le measurable_const measurable_snd
  have h2 : MeasurableSet {p : (Fin d → ℝ) × ℝ | p.2 < dens μ S a p.1} :=
    measurableSet_lt measurable_snd ((measurable_dens μ S a).comp measurable_fst)
  exact h1.inter h2

/-- Single-factor measure `ρ = (sumTranslates μ S).prod unitVol`. -/
private noncomputable def factorMeasure {d : ℕ} (μ : Measure (Fin d → ℝ))
    (S : Finset (Fin d → ℝ)) : Measure ((Fin d → ℝ) × ℝ) :=
  (sumTranslates μ S).prod unitVol

private lemma isFiniteMeasure_factorMeasure {d : ℕ} (μ : Measure (Fin d → ℝ))
    [IsProbabilityMeasure μ] (S : Finset (Fin d → ℝ)) :
    IsFiniteMeasure (factorMeasure μ S) := by
  have := isFiniteMeasure_sumTranslates μ S
  unfold factorMeasure
  infer_instance

private lemma factorMeasure_repSet {d : ℕ} (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    (S : Finset (Fin d → ℝ)) {a : Fin d → ℝ} (ha : a ∈ S) :
    factorMeasure μ S (repSet μ S a) = 1 := by
  have := isFiniteMeasure_sumTranslates μ S
  have := isProbabilityMeasure_translateMeasure μ a
  rw [factorMeasure, Measure.prod_apply (measurableSet_repSet μ S a)]
  have hslice : ∀ u, unitVol (Prod.mk u ⁻¹' repSet μ S a) = ENNReal.ofReal (dens μ S a u) := by
    intro u
    have hpre : Prod.mk u ⁻¹' repSet μ S a = Set.Ico (0 : ℝ) (dens μ S a u) := rfl
    rw [hpre, unitVol_Ico (dens_nonneg μ S a u) (dens_le_one μ S a u)]
  simp_rw [hslice]
  rw [lintegral_congr_ae (ofReal_dens_ae_eq_rnDeriv μ S ha)]
  have hac : translateMeasure μ a ≪ sumTranslates μ S :=
    Measure.absolutelyContinuous_of_le (single_le_finset_sum_measure S _ ha)
  rw [← setLIntegral_univ, Measure.setLIntegral_rnDeriv hac Set.univ]
  exact measure_univ

private lemma factorMeasure_repSet_inter {d : ℕ} (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    (S : Finset (Fin d → ℝ)) {a b : Fin d → ℝ} (ha : a ∈ S) (hb : b ∈ S) :
    factorMeasure μ S (repSet μ S a ∩ repSet μ S b) = ENNReal.ofReal (commonMass μ S a b) := by
  have := isFiniteMeasure_sumTranslates μ S
  have := isProbabilityMeasure_translateMeasure μ a
  rw [factorMeasure, Measure.prod_apply ((measurableSet_repSet μ S a).inter (measurableSet_repSet μ S b))]
  have hslice : ∀ u, unitVol (Prod.mk u ⁻¹' (repSet μ S a ∩ repSet μ S b)) =
      min (ENNReal.ofReal (dens μ S a u)) (ENNReal.ofReal (dens μ S b u)) := by
    intro u
    have hpre : Prod.mk u ⁻¹' (repSet μ S a ∩ repSet μ S b) =
        Set.Ico (0 : ℝ) (min (dens μ S a u) (dens μ S b u)) := by
      ext t; simp [repSet, lt_min_iff]; tauto
    rw [hpre, unitVol_Ico (le_min (dens_nonneg μ S a u) (dens_nonneg μ S b u))
      ((min_le_left _ _).trans (dens_le_one μ S a u))]
    rcases le_total (dens μ S a u) (dens μ S b u) with hle | hle
    · rw [min_eq_left hle, min_eq_left (ENNReal.ofReal_le_ofReal hle)]
    · rw [min_eq_right hle, min_eq_right (ENNReal.ofReal_le_ofReal hle)]
  simp_rw [hslice]
  have hae : (fun u => min (ENNReal.ofReal (dens μ S a u)) (ENNReal.ofReal (dens μ S b u))) =ᵐ[sumTranslates μ S]
      (fun u => min ((translateMeasure μ a).rnDeriv (sumTranslates μ S) u)
                    ((translateMeasure μ b).rnDeriv (sumTranslates μ S) u)) := by
    filter_upwards [ofReal_dens_ae_eq_rnDeriv μ S ha, ofReal_dens_ae_eq_rnDeriv μ S hb] with u hua hub
    rw [hua, hub]
  rw [lintegral_congr_ae hae]
  have hfin : ∫⁻ u, min ((translateMeasure μ a).rnDeriv (sumTranslates μ S) u)
      ((translateMeasure μ b).rnDeriv (sumTranslates μ S) u) ∂(sumTranslates μ S) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    calc ∫⁻ u, min ((translateMeasure μ a).rnDeriv (sumTranslates μ S) u)
            ((translateMeasure μ b).rnDeriv (sumTranslates μ S) u) ∂(sumTranslates μ S)
        ≤ ∫⁻ u, (translateMeasure μ a).rnDeriv (sumTranslates μ S) u ∂(sumTranslates μ S) :=
          lintegral_mono fun u => min_le_left _ _
      _ ≤ translateMeasure μ a Set.univ := Measure.lintegral_rnDeriv_le
      _ = 1 := measure_univ
  unfold commonMass
  exact (ENNReal.ofReal_toReal hfin).symm

private lemma commonMass_self_eq_one {d : ℕ} (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    (S : Finset (Fin d → ℝ)) {a : Fin d → ℝ} (ha : a ∈ S) :
    commonMass μ S a a = 1 := by
  have h := factorMeasure_repSet_inter μ S ha ha
  rw [Set.inter_self, factorMeasure_repSet μ S ha] at h
  have h1 := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_one, ENNReal.toReal_ofReal (by unfold commonMass; exact ENNReal.toReal_nonneg)] at h1
  exact h1.symm

private lemma commonMass_nonneg {d : ℕ} (μ : Measure (Fin d → ℝ)) (S : Finset (Fin d → ℝ))
    (a b : Fin d → ℝ) : 0 ≤ commonMass μ S a b :=
  ENNReal.toReal_nonneg

private lemma commonMass_le_one {d : ℕ} (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    (S : Finset (Fin d → ℝ)) {a b : Fin d → ℝ} (ha : a ∈ S) (hb : b ∈ S) :
    commonMass μ S a b ≤ 1 := by
  have h := factorMeasure_repSet_inter μ S ha hb
  have hle : factorMeasure μ S (repSet μ S a ∩ repSet μ S b) ≤ factorMeasure μ S (repSet μ S a) :=
    measure_mono Set.inter_subset_left
  rw [h, factorMeasure_repSet μ S ha] at hle
  have := ENNReal.toReal_mono ENNReal.one_ne_top hle
  rwa [ENNReal.toReal_ofReal (commonMass_nonneg μ S a b), ENNReal.toReal_one] at this

private lemma factorMeasure_repUnion_eq_translateEnvelope {d : ℕ}
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    (S : Finset (Fin d → ℝ)) {T : Finset (Fin d → ℝ)} (hTS : T ⊆ S) :
    factorMeasure μ S (⋃ a ∈ T, repSet μ S a) = ENNReal.ofReal (translateEnvelope μ (T : Set _)) := by
  have := isFiniteMeasure_sumTranslates μ S
  have hm : MeasurableSet (⋃ a ∈ T, repSet μ S a) :=
    Finset.measurableSet_biUnion T fun a _ => measurableSet_repSet μ S a
  rw [factorMeasure, Measure.prod_apply hm]
  have hslice : ∀ u, unitVol (Prod.mk u ⁻¹' (⋃ a ∈ T, repSet μ S a)) =
      T.sup (fun a => ENNReal.ofReal (dens μ S a u)) := by
    intro u
    by_cases hT : T.Nonempty
    · obtain ⟨a₀, ha₀T, ha₀max⟩ := Finset.exists_max_image T (fun a => dens μ S a u) hT
      have hpre : Prod.mk u ⁻¹' (⋃ a ∈ T, repSet μ S a) = Set.Ico (0 : ℝ) (dens μ S a₀ u) := by
        ext t
        simp only [Set.mem_preimage, Set.mem_iUnion, repSet, Set.mem_ofPred_eq, Set.mem_Ico]
        constructor
        · rintro ⟨a, haT, ht0, hta⟩
          exact ⟨ht0, lt_of_lt_of_le hta (ha₀max a haT)⟩
        · rintro ⟨ht0, hta₀⟩
          exact ⟨a₀, ha₀T, ht0, hta₀⟩
      rw [hpre, unitVol_Ico (dens_nonneg μ S a₀ u) (dens_le_one μ S a₀ u)]
      symm
      refine le_antisymm ?_ (Finset.le_sup (f := fun a => ENNReal.ofReal (dens μ S a u)) ha₀T)
      exact Finset.sup_le fun a haT => ENNReal.ofReal_le_ofReal (ha₀max a haT)
    · rw [Finset.not_nonempty_iff_eq_empty] at hT
      subst hT; simp
  simp_rw [hslice]
  have hfin : ∫⁻ u, T.sup (fun a => ENNReal.ofReal (dens μ S a u)) ∂(sumTranslates μ S) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (measure_lt_top (sumTranslates μ S) Set.univ).ne ?_
    calc ∫⁻ u, T.sup (fun a => ENNReal.ofReal (dens μ S a u)) ∂(sumTranslates μ S)
        ≤ ∫⁻ _u, (1 : ℝ≥0∞) ∂(sumTranslates μ S) :=
          lintegral_mono fun u => Finset.sup_le fun a _ =>
            by rw [ofReal_dens]; exact min_le_right _ _
      _ = (sumTranslates μ S) Set.univ := by simp
  have henv := translateEnvelope_eq_lintegral_sup_of_withDensity μ T (sumTranslates μ S)
    (fun a u => ENNReal.ofReal (dens μ S a u))
    (fun a _ => ENNReal.measurable_ofReal.comp (measurable_dens μ S a))
    (fun a ha => translateMeasure_eq_withDensity_dens μ S (hTS ha))
  rw [henv, ENNReal.ofReal_toReal hfin]

/-- Product subgraph measure `∏_i ρ_i` on `∀ i : κ, (Fin (d i) → ℝ) × ℝ`. -/
private noncomputable def prodRepMeasure {κ : Type*} [Fintype κ] {d : κ → ℕ}
    (μ : ∀ i : κ, Measure (Fin (d i) → ℝ)) (S : ∀ i : κ, Finset (Fin (d i) → ℝ)) :
    Measure (∀ i : κ, (Fin (d i) → ℝ) × ℝ) :=
  Measure.pi (fun i => factorMeasure (μ i) (S i))

private lemma isFiniteMeasure_prodRepMeasure {κ : Type*} [Fintype κ] {d : κ → ℕ}
    (μ : ∀ i : κ, Measure (Fin (d i) → ℝ)) [∀ i, IsProbabilityMeasure (μ i)]
    (S : ∀ i : κ, Finset (Fin (d i) → ℝ)) :
    IsFiniteMeasure (prodRepMeasure μ S) := by
  have : ∀ i, IsFiniteMeasure (factorMeasure (μ i) (S i)) :=
    fun i => isFiniteMeasure_factorMeasure (μ i) (S i)
  unfold prodRepMeasure
  infer_instance

/-- Representing product box `∏_i R_{i, z i}` for a tuple `z`. -/
private def repBox {κ : Type*} {d : κ → ℕ}
    (μ : ∀ i : κ, Measure (Fin (d i) → ℝ)) (S : ∀ i : κ, Finset (Fin (d i) → ℝ))
    (z : ∀ i : κ, Fin (d i) → ℝ) : Set (∀ i : κ, (Fin (d i) → ℝ) × ℝ) :=
  Set.univ.pi (fun i => repSet (μ i) (S i) (z i))

private lemma measurableSet_repBox {κ : Type*} [Fintype κ] {d : κ → ℕ}
    (μ : ∀ i : κ, Measure (Fin (d i) → ℝ)) (S : ∀ i : κ, Finset (Fin (d i) → ℝ))
    (z : ∀ i : κ, Fin (d i) → ℝ) : MeasurableSet (repBox μ S z) :=
  MeasurableSet.univ_pi fun i => measurableSet_repSet (μ i) (S i) (z i)

/-- Union of representing boxes `⋃_{z ∈ Z} repBox z`. -/
private def repUnion {κ : Type*} {d : κ → ℕ}
    (μ : ∀ i : κ, Measure (Fin (d i) → ℝ)) (S : ∀ i : κ, Finset (Fin (d i) → ℝ))
    (Z : Finset (∀ i : κ, Fin (d i) → ℝ)) : Set (∀ i : κ, (Fin (d i) → ℝ) × ℝ) :=
  ⋃ z ∈ Z, repBox μ S z

private lemma measurableSet_repUnion {κ : Type*} [Fintype κ] {d : κ → ℕ}
    (μ : ∀ i : κ, Measure (Fin (d i) → ℝ)) (S : ∀ i : κ, Finset (Fin (d i) → ℝ))
    (Z : Finset (∀ i : κ, Fin (d i) → ℝ)) : MeasurableSet (repUnion μ S Z) :=
  Finset.measurableSet_biUnion Z fun z _ => measurableSet_repBox μ S z

/-- Real-valued union measure `B(Z)`. -/
private noncomputable def unionMass {κ : Type*} [Fintype κ] {d : κ → ℕ}
    (μ : ∀ i : κ, Measure (Fin (d i) → ℝ)) (S : ∀ i : κ, Finset (Fin (d i) → ℝ))
    (Z : Finset (∀ i : κ, Fin (d i) → ℝ)) : ℝ :=
  (prodRepMeasure μ S (repUnion μ S Z)).toReal

/-- Product pair intersection mass `Q(x, y) = ∏_i commonMass (μ i) (S i) (x i) (y i)`. -/
private noncomputable def pairMass {κ : Type*} [Fintype κ] {d : κ → ℕ}
    (μ : ∀ i : κ, Measure (Fin (d i) → ℝ)) (S : ∀ i : κ, Finset (Fin (d i) → ℝ))
    (x y : ∀ i : κ, Fin (d i) → ℝ) : ℝ :=
  ∏ i : κ, commonMass (μ i) (S i) (x i) (y i)

private lemma pairMass_nonneg {κ : Type*} [Fintype κ] {d : κ → ℕ}
    (μ : ∀ i : κ, Measure (Fin (d i) → ℝ)) (S : ∀ i : κ, Finset (Fin (d i) → ℝ))
    (x y : ∀ i : κ, Fin (d i) → ℝ) : 0 ≤ pairMass μ S x y :=
  Finset.prod_nonneg fun i _ => commonMass_nonneg (μ i) (S i) (x i) (y i)

private lemma prodRepMeasure_repBox {κ : Type*} [Fintype κ] {d : κ → ℕ}
    (μ : ∀ i : κ, Measure (Fin (d i) → ℝ)) [∀ i, IsProbabilityMeasure (μ i)]
    (S : ∀ i : κ, Finset (Fin (d i) → ℝ))
    {z : ∀ i : κ, Fin (d i) → ℝ} (hz : ∀ i, z i ∈ S i) :
    prodRepMeasure μ S (repBox μ S z) = 1 := by
  have : ∀ i, IsFiniteMeasure (factorMeasure (μ i) (S i)) :=
    fun i => isFiniteMeasure_factorMeasure (μ i) (S i)
  rw [prodRepMeasure, repBox, Measure.pi_pi]
  exact Finset.prod_eq_one fun i _ => factorMeasure_repSet (μ i) (S i) (hz i)

private lemma prodRepMeasure_repBox_inter {κ : Type*} [Fintype κ] {d : κ → ℕ}
    (μ : ∀ i : κ, Measure (Fin (d i) → ℝ)) [∀ i, IsProbabilityMeasure (μ i)]
    (S : ∀ i : κ, Finset (Fin (d i) → ℝ))
    {x y : ∀ i : κ, Fin (d i) → ℝ} (hx : ∀ i, x i ∈ S i) (hy : ∀ i, y i ∈ S i) :
    prodRepMeasure μ S (repBox μ S x ∩ repBox μ S y) = ENNReal.ofReal (pairMass μ S x y) := by
  have : ∀ i, IsFiniteMeasure (factorMeasure (μ i) (S i)) :=
    fun i => isFiniteMeasure_factorMeasure (μ i) (S i)
  have hinter : repBox μ S x ∩ repBox μ S y =
      Set.univ.pi (fun i => repSet (μ i) (S i) (x i) ∩ repSet (μ i) (S i) (y i)) := by
    ext q; simp [repBox, forall_and]
  rw [hinter, prodRepMeasure, Measure.pi_pi]
  simp_rw [fun i => factorMeasure_repSet_inter (μ i) (S i) (hx i) (hy i)]
  rw [pairMass, ENNReal.ofReal_prod_of_nonneg fun i _ => commonMass_nonneg (μ i) (S i) (x i) (y i)]

/-! ### Section 4: Splitting a Product at One Factor and Bonferroni Bounds -/

/-- Splitting `(∀ j : κ, α j)` into `α j₀ × (∀ j : {j : κ // j ≠ j₀}, α j.1)`. -/
private def piSplitAtEquiv {κ : Type*} [DecidableEq κ] (α : κ → Type*)
    [∀ j, MeasurableSpace (α j)] (j₀ : κ) :
    (∀ j : κ, α j) ≃ᵐ α j₀ × (∀ j : {j : κ // j ≠ j₀}, α j.1) :=
  (MeasurableEquiv.piEquivPiSubtypeProd α (fun j => j = j₀)).trans
    ((MeasurableEquiv.piUnique (fun j : {j : κ // j = j₀} => α j.1)).prodCongr
      (MeasurableEquiv.refl _))

private lemma piSplitAtEquiv_apply {κ : Type*} [DecidableEq κ] (α : κ → Type*)
    [∀ j, MeasurableSpace (α j)] (j₀ : κ) (f : ∀ j : κ, α j) :
    piSplitAtEquiv α j₀ f = (f j₀, fun j : {j : κ // j ≠ j₀} => f j.1) := rfl

private lemma piSplitAtEquiv_symm_apply_self {κ : Type*} [DecidableEq κ] (α : κ → Type*)
    [∀ j, MeasurableSpace (α j)] (j₀ : κ) (x : α j₀) (g : ∀ j : {j : κ // j ≠ j₀}, α j.1) :
    (piSplitAtEquiv α j₀).symm (x, g) j₀ = x :=
  congrArg Prod.fst ((piSplitAtEquiv α j₀).apply_symm_apply (x, g))

private lemma piSplitAtEquiv_symm_apply_ne {κ : Type*} [DecidableEq κ] (α : κ → Type*)
    [∀ j, MeasurableSpace (α j)] (j₀ : κ) (x : α j₀) (g : ∀ j : {j : κ // j ≠ j₀}, α j.1)
    (j : {j : κ // j ≠ j₀}) :
    (piSplitAtEquiv α j₀).symm (x, g) j.1 = g j :=
  congrFun (congrArg Prod.snd ((piSplitAtEquiv α j₀).apply_symm_apply (x, g))) j

private lemma measurePreserving_piSplitAt {κ : Type*} [Fintype κ] [DecidableEq κ]
    {α : κ → Type*} [∀ j, MeasurableSpace (α j)]
    (μ : ∀ j : κ, Measure (α j)) [∀ j, SigmaFinite (μ j)] (j₀ : κ) :
    MeasurePreserving (piSplitAtEquiv α j₀) (Measure.pi μ)
      ((μ j₀).prod (Measure.pi (fun j : {j : κ // j ≠ j₀} => μ j.1))) := by
  have h1 := measurePreserving_piEquivPiSubtypeProd μ (fun j => j = j₀)
  have h2 := @measurePreserving_piUnique {j : κ // j = j₀} (Subtype.fintype _)
    (fun j => α j.1) inferInstance _ (fun j => μ j.1)
  exact (h2.prod (MeasurePreserving.id _)).comp h1

/-- General Bonferroni 2-term lower bound for a finite family of measurable sets. -/
private lemma bonferroni_finset {Ω α : Type*} [MeasurableSpace Ω] [DecidableEq α]
    (ν : Measure Ω) [IsFiniteMeasure ν] (I : Finset α) (F : α → Set Ω)
    (hFm : ∀ a ∈ I, MeasurableSet (F a)) :
    ∑ a ∈ I, (ν (F a)).toReal ≤
      (ν (⋃ a ∈ I, F a)).toReal +
        (1 / 2 : ℝ) * ∑ a ∈ I, ∑ b ∈ I.erase a, (ν (F a ∩ F b)).toReal := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a I ha ih =>
    have hFmI : ∀ b ∈ I, MeasurableSet (F b) := fun b hb => hFm b (Finset.mem_insert_of_mem hb)
    have hFa : MeasurableSet (F a) := hFm a (Finset.mem_insert_self a I)
    have hFI : MeasurableSet (⋃ b ∈ I, F b) := Finset.measurableSet_biUnion I hFmI
    have hUI : (⋃ b ∈ insert a I, F b) = F a ∪ ⋃ b ∈ I, F b := Finset.set_biUnion_insert a I F
    have hadd_enn : ν (F a) + ν (⋃ b ∈ I, F b) =
        ν (F a ∪ ⋃ b ∈ I, F b) + ν (F a ∩ ⋃ b ∈ I, F b) :=
      (measure_union_add_inter' hFa _).symm
    have hadd_real : (ν (F a)).toReal + (ν (⋃ b ∈ I, F b)).toReal =
        (ν (F a ∪ ⋃ b ∈ I, F b)).toReal + (ν (F a ∩ ⋃ b ∈ I, F b)).toReal := by
      have := congrArg ENNReal.toReal hadd_enn
      rwa [ENNReal.toReal_add (measure_ne_top ν _) (measure_ne_top ν _),
        ENNReal.toReal_add (measure_ne_top ν _) (measure_ne_top ν _)] at this
    have hinter_le : (ν (F a ∩ ⋃ b ∈ I, F b)).toReal ≤ ∑ b ∈ I, (ν (F a ∩ F b)).toReal := by
      have h1 : F a ∩ ⋃ b ∈ I, F b = ⋃ b ∈ I, (F a ∩ F b) := Set.inter_iUnion₂ _ _
      rw [h1]
      have h2 := measure_biUnion_finset_le (μ := ν) I (fun b => F a ∩ F b)
      have hfin : ∑ b ∈ I, ν (F a ∩ F b) ≠ ⊤ :=
        ne_of_lt (ENNReal.sum_lt_top.mpr fun b _ => measure_lt_top ν _)
      calc (ν (⋃ b ∈ I, (F a ∩ F b))).toReal
          ≤ (∑ b ∈ I, ν (F a ∩ F b)).toReal := ENNReal.toReal_mono hfin h2
        _ = ∑ b ∈ I, (ν (F a ∩ F b)).toReal := ENNReal.toReal_sum fun b _ => measure_ne_top ν _
    have hdouble : ∑ x ∈ insert a I, ∑ y ∈ (insert a I).erase x, (ν (F x ∩ F y)).toReal =
        2 * (∑ b ∈ I, (ν (F a ∩ F b)).toReal) +
          ∑ x ∈ I, ∑ y ∈ I.erase x, (ν (F x ∩ F y)).toReal := by
      rw [Finset.sum_insert ha, Finset.erase_insert ha]
      have hinner : ∀ x ∈ I, ∑ y ∈ (insert a I).erase x, (ν (F x ∩ F y)).toReal =
          (ν (F a ∩ F x)).toReal + ∑ y ∈ I.erase x, (ν (F x ∩ F y)).toReal := by
        intro x hx
        have hax : a ≠ x := fun h => ha (h ▸ hx)
        rw [Finset.erase_insert_of_ne hax, Finset.sum_insert (fun h => ha (Finset.mem_of_mem_erase h)),
          Set.inter_comm]
      rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib]
      ring
    rw [Finset.sum_insert ha, hUI, hdouble]
    linarith [ih hFmI]

/-- Bonferroni lower bound on `unionMass μ S Z`: `Z.card - (Z.card.choose 2) * q ≤ unionMass Z`. -/
private lemma unionMass_ge_card_sub_pairs {κ : Type*} [Fintype κ] [DecidableEq κ] {d : κ → ℕ}
    (μ : ∀ i : κ, Measure (Fin (d i) → ℝ)) [∀ i, IsProbabilityMeasure (μ i)]
    (S : ∀ i : κ, Finset (Fin (d i) → ℝ))
    (Z : Finset (∀ i : κ, Fin (d i) → ℝ)) (hZ : ∀ z ∈ Z, ∀ i, z i ∈ S i)
    {q : ℝ} (hq : ∀ x ∈ Z, ∀ y ∈ Z, x ≠ y → pairMass μ S x y ≤ q) :
    (Z.card : ℝ) - (Z.card.choose 2 : ℝ) * q ≤ unionMass μ S Z := by
  have := isFiniteMeasure_prodRepMeasure μ S
  have hbonf := bonferroni_finset (prodRepMeasure μ S) Z (repBox μ S)
    (fun z _ => measurableSet_repBox μ S z)
  have hsum1 : ∑ z ∈ Z, (prodRepMeasure μ S (repBox μ S z)).toReal = (Z.card : ℝ) := by
    have h1 : ∀ z ∈ Z, (prodRepMeasure μ S (repBox μ S z)).toReal = 1 := fun z hz => by
      rw [prodRepMeasure_repBox μ S (hZ z hz), ENNReal.toReal_one]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hsum2 : ∑ x ∈ Z, ∑ y ∈ Z.erase x, (prodRepMeasure μ S (repBox μ S x ∩ repBox μ S y)).toReal ≤
      (2 * Z.card.choose 2 : ℝ) * q := by
    have hterm : ∀ x ∈ Z, ∑ y ∈ Z.erase x,
        (prodRepMeasure μ S (repBox μ S x ∩ repBox μ S y)).toReal ≤ ((Z.erase x).card : ℝ) * q := by
      intro x hx
      calc ∑ y ∈ Z.erase x, (prodRepMeasure μ S (repBox μ S x ∩ repBox μ S y)).toReal
          ≤ ∑ _y ∈ Z.erase x, q := Finset.sum_le_sum fun y hy => by
            rw [prodRepMeasure_repBox_inter μ S (hZ x hx) (hZ y (Finset.mem_of_mem_erase hy)),
              ENNReal.toReal_ofReal (pairMass_nonneg μ S x y)]
            exact hq x hx y (Finset.mem_of_mem_erase hy) (Finset.ne_of_mem_erase hy).symm
        _ = ((Z.erase x).card : ℝ) * q := by rw [Finset.sum_const, nsmul_eq_mul]
    calc ∑ x ∈ Z, ∑ y ∈ Z.erase x, (prodRepMeasure μ S (repBox μ S x ∩ repBox μ S y)).toReal
        ≤ ∑ x ∈ Z, ((Z.erase x).card : ℝ) * q := Finset.sum_le_sum hterm
      _ = (∑ x ∈ Z, ((Z.card - 1 : ℕ) : ℝ)) * q := by
          rw [← Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [Finset.card_erase_of_mem hx]
      _ = ((Z.card * (Z.card - 1) : ℕ) : ℝ) * q := by
          rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_mul]
      _ = (2 * Z.card.choose 2 : ℝ) * q := by
          congr 1
          have hchoose : 2 * Z.card.choose 2 = Z.card * (Z.card - 1) := by
            rw [Nat.choose_two_right]
            exact Nat.mul_div_cancel' (Nat.even_mul_pred_self Z.card).two_dvd
          exact_mod_cast hchoose.symm
  rw [hsum1] at hbonf
  have h2q : (2 * (Z.card.choose 2 : ℝ)) * q = 2 * ((Z.card.choose 2 : ℝ) * q) := by ring
  unfold unionMass repUnion
  linarith

/-! ### Section 5: Matching Classes, Single-Factor Bound, and Multi-Factor Slicing -/

/-- The equivalence class of `x ∈ S` under a matching `M` on `S`: `{x, y}` if `s(x, y) ∈ M`,
or `{x}` if `x` is unmatched. -/
private noncomputable def matchingClass {E : Type*} [DecidableEq E]
    (S : Finset E) (M : Finset (Sym2 E)) (x : E) : Finset E :=
  S.filter (fun y => y = x ∨ s(x, y) ∈ M)

private lemma mem_matchingClass_self {E : Type*} [DecidableEq E] {S : Finset E} {M : Finset (Sym2 E)}
    {x : E} (hx : x ∈ S) : x ∈ matchingClass S M x :=
  Finset.mem_filter.mpr ⟨hx, Or.inl rfl⟩

private lemma matchingClass_subset {E : Type*} [DecidableEq E] {S : Finset E} {M : Finset (Sym2 E)} (x : E) :
    matchingClass S M x ⊆ S :=
  Finset.filter_subset _ _

private lemma matchingClass_eq_iff {E : Type*} [DecidableEq E] {S : Finset E} {M : Finset (Sym2 E)}
    (hM : IsMatchingOn S M) {x y : E} (hx : x ∈ S) (hy : y ∈ S) :
    matchingClass S M x = matchingClass S M y ↔ x = y ∨ s(x, y) ∈ M := by
  constructor
  · intro heq
    have hxm : x ∈ matchingClass S M y := heq ▸ mem_matchingClass_self hx
    rcases (Finset.mem_filter.mp hxm).2 with h | h
    · exact Or.inl h
    · exact Or.inr (by rwa [Sym2.eq_swap])
  · intro h
    ext z
    simp only [matchingClass, Finset.mem_filter]
    constructor
    · rintro ⟨hzS, rfl | hxz⟩
      · rcases h with rfl | hxy
        · exact ⟨hzS, Or.inl rfl⟩
        · exact ⟨hzS, Or.inr (by rwa [Sym2.eq_swap])⟩
      · rcases h with rfl | hxy
        · exact ⟨hzS, Or.inr hxz⟩
        · have heq_e : s(x, z) = s(x, y) := by
            by_contra hne
            exact hM.2 s(x, z) hxz s(x, y) hxy hne x (Sym2.mem_mk_left x z) (Sym2.mem_mk_left x y)
          have hzm : z ∈ s(x, y) := heq_e ▸ Sym2.mem_mk_right x z
          rcases Sym2.mem_iff.mp hzm with rfl | rfl
          · exact absurd (Sym2.mk_isDiag_iff.mpr rfl) (hM.1 s(z, z) hxz).1
          · exact ⟨hzS, Or.inl rfl⟩
    · rintro ⟨hzS, rfl | hyz⟩
      · rcases h with rfl | hxy
        · exact ⟨hzS, Or.inl rfl⟩
        · exact ⟨hzS, Or.inr hxy⟩
      · rcases h with rfl | hxy
        · exact ⟨hzS, Or.inr hyz⟩
        · have heq_e : s(y, z) = s(x, y) := by
            by_contra hne
            exact hM.2 s(y, z) hyz s(x, y) hxy hne y (Sym2.mem_mk_left y z) (Sym2.mem_mk_right x y)
          have hzm : z ∈ s(x, y) := heq_e ▸ Sym2.mem_mk_right y z
          rcases Sym2.mem_iff.mp hzm with rfl | rfl
          · exact ⟨hzS, Or.inl rfl⟩
          · exact absurd (Sym2.mk_isDiag_iff.mpr rfl) (hM.1 s(z, z) hyz).1

/-- Deterministic cardinality identity for classes of a matching `M` meeting `A ⊆ S`:
`#(A.image (matchingClass S M)) = #A - (1/2) * ∑_{a ∈ A} ∑_{b ∈ A.erase a} 1_{s(a, b) ∈ M}`. -/
private lemma card_image_matchingClass {E : Type*} [DecidableEq E] {S : Finset E} {M : Finset (Sym2 E)}
    (hM : IsMatchingOn S M) {A : Finset E} (hAS : A ⊆ S) :
    ((A.image (matchingClass S M)).card : ℝ) =
      (A.card : ℝ) - (1 / 2 : ℝ) * ∑ a ∈ A, ∑ b ∈ A.erase a, if s(a, b) ∈ M then (1 : ℝ) else 0 := by
  have hfib_sum : ∀ C ∈ A.image (matchingClass S M),
      let AC := A.filter (fun a => matchingClass S M a = C)
      (AC.card : ℝ) - (1 / 2 : ℝ) * ∑ a ∈ AC, ∑ b ∈ A.erase a, (if s(a, b) ∈ M then (1 : ℝ) else 0) = 1 := by
    intro C hC
    dsimp only
    set AC := A.filter (fun a => matchingClass S M a = C)
    obtain ⟨x₀, hx₀A, hx₀C⟩ := Finset.mem_image.mp hC
    have hAC_ne : AC.Nonempty := ⟨x₀, Finset.mem_filter.mpr ⟨hx₀A, hx₀C⟩⟩
    have hAC_le2 : AC.card ≤ 2 := by
      by_contra hgt
      push Not at hgt
      obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp hgt
      have ha' := Finset.mem_filter.mp ha
      have hb' := Finset.mem_filter.mp hb
      have hc' := Finset.mem_filter.mp hc
      have h1 : s(a, b) ∈ M :=
        ((matchingClass_eq_iff hM (hAS ha'.1) (hAS hb'.1)).mp (ha'.2.trans hb'.2.symm)).resolve_left hab
      have h2 : s(a, c) ∈ M :=
        ((matchingClass_eq_iff hM (hAS ha'.1) (hAS hc'.1)).mp (ha'.2.trans hc'.2.symm)).resolve_left hac
      have heq : s(a, b) = s(a, c) := by
        by_contra hne
        exact hM.2 s(a, b) h1 s(a, c) h2 hne a (Sym2.mem_mk_left a b) (Sym2.mem_mk_left a c)
      have hbm : b ∈ s(a, c) := heq ▸ Sym2.mem_mk_right a b
      rcases Sym2.mem_iff.mp hbm with rfl | rfl
      · exact hab rfl
      · exact hbc rfl
    have hAC_pos : 1 ≤ AC.card := Finset.card_pos.mpr hAC_ne
    have hcase : AC.card = 1 ∨ AC.card = 2 := by omega
    rcases hcase with h1 | h2
    · obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp h1
      have haAC : a ∈ AC := by rw [ha_eq]; simp
      have haA : a ∈ A := (Finset.mem_filter.mp haAC).1
      have haC : matchingClass S M a = C := (Finset.mem_filter.mp haAC).2
      have h0 : ∑ b ∈ A.erase a, (if s(a, b) ∈ M then (1 : ℝ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun b hb => ?_
        have hba : b ≠ a := (Finset.mem_erase.mp hb).1
        have hbA : b ∈ A := (Finset.mem_erase.mp hb).2
        split_ifs with hmem
        · exfalso
          have hbC : matchingClass S M b = C :=
            ((matchingClass_eq_iff hM (hAS haA) (hAS hbA)).mpr (Or.inr hmem)).symm.trans haC
          have hbAC : b ∈ AC := Finset.mem_filter.mpr ⟨hbA, hbC⟩
          rw [ha_eq] at hbAC
          exact hba (Finset.mem_singleton.mp hbAC)
        · rfl
      rw [ha_eq, Finset.card_singleton, Finset.sum_singleton, h0]
      norm_num
    · obtain ⟨a, b, hab, hab_eq⟩ := Finset.card_eq_two.mp h2
      have haAC : a ∈ AC := by rw [hab_eq]; simp
      have hbAC : b ∈ AC := by rw [hab_eq]; simp
      have haA : a ∈ A := (Finset.mem_filter.mp haAC).1
      have hbA : b ∈ A := (Finset.mem_filter.mp hbAC).1
      have haC : matchingClass S M a = C := (Finset.mem_filter.mp haAC).2
      have hbC : matchingClass S M b = C := (Finset.mem_filter.mp hbAC).2
      have habM : s(a, b) ∈ M :=
        ((matchingClass_eq_iff hM (hAS haA) (hAS hbA)).mp (haC.trans hbC.symm)).resolve_left hab
      have hsum_a : ∑ c ∈ A.erase a, (if s(a, c) ∈ M then (1 : ℝ) else 0) = 1 := by
        rw [Finset.sum_eq_single b]
        · simp [habM]
        · intro c hc hcb
          split_ifs with hmem
          · exfalso
            have hcA := (Finset.mem_erase.mp hc).2
            have hca := (Finset.mem_erase.mp hc).1
            have hcC : matchingClass S M c = C :=
              ((matchingClass_eq_iff hM (hAS haA) (hAS hcA)).mpr (Or.inr hmem)).symm.trans haC
            have hcAC : c ∈ AC := Finset.mem_filter.mpr ⟨hcA, hcC⟩
            rw [hab_eq] at hcAC
            rcases Finset.mem_insert.mp hcAC with rfl | hcb'
            · exact hca rfl
            · exact hcb (Finset.mem_singleton.mp hcb')
          · rfl
        · intro h; exact absurd (Finset.mem_erase.mpr ⟨hab.symm, hbA⟩) h
      have hsum_b : ∑ c ∈ A.erase b, (if s(b, c) ∈ M then (1 : ℝ) else 0) = 1 := by
        rw [Finset.sum_eq_single a]
        · simp [Sym2.eq_swap, habM]
        · intro c hc hca
          split_ifs with hmem
          · exfalso
            have hcA := (Finset.mem_erase.mp hc).2
            have hcb := (Finset.mem_erase.mp hc).1
            have hcC : matchingClass S M c = C :=
              ((matchingClass_eq_iff hM (hAS hbA) (hAS hcA)).mpr (Or.inr hmem)).symm.trans hbC
            have hcAC : c ∈ AC := Finset.mem_filter.mpr ⟨hcA, hcC⟩
            rw [hab_eq] at hcAC
            rcases Finset.mem_insert.mp hcAC with rfl | hcb'
            · exact hca rfl
            · exact hcb (Finset.mem_singleton.mp hcb')
          · rfl
        · intro h; exact absurd (Finset.mem_erase.mpr ⟨hab, haA⟩) h
      rw [hab_eq, Finset.card_pair hab, Finset.sum_pair hab, hsum_a, hsum_b]
      norm_num
  have htot := Finset.sum_congr rfl hfib_sum
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.sum_sub_distrib, ← Finset.mul_sum] at htot
  have h1 : ∑ C ∈ A.image (matchingClass S M), ((A.filter (fun a => matchingClass S M a = C)).card : ℝ) =
      (A.card : ℝ) := by
    have hnat : ∑ C ∈ A.image (matchingClass S M), (A.filter (fun a => matchingClass S M a = C)).card =
        A.card := by
      simp_rw [Finset.card_eq_sum_ones]
      rw [Finset.sum_fiberwise_of_maps_to (g := matchingClass S M)
        (fun a ha => Finset.mem_image_of_mem _ ha) (fun _ => 1),
        Finset.sum_const, smul_eq_mul, mul_one]
    exact_mod_cast hnat
  have h2 : ∑ C ∈ A.image (matchingClass S M),
      ∑ a ∈ A.filter (fun a => matchingClass S M a = C),
        ∑ b ∈ A.erase a, (if s(a, b) ∈ M then (1 : ℝ) else 0) =
      ∑ a ∈ A, ∑ b ∈ A.erase a, (if s(a, b) ∈ M then (1 : ℝ) else 0) :=
    Finset.sum_fiberwise_of_maps_to (fun a ha => Finset.mem_image_of_mem _ ha) _
  rw [h1, h2] at htot
  exact htot.symm

/-- Single-factor expected class bound in `ℝ≥0∞`:
`∑_{M ∈ Ms} p(M) * #(A.image (matchingClass S M)) ≤ ρ (⋃_{a ∈ A} repSet a)`. -/
private lemma expected_classesMeeting_le_repUnion {d : ℕ}
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] (S : Finset (Fin d → ℝ))
    {Ms : Finset (Finset (Sym2 (Fin d → ℝ)))} {p : Finset (Sym2 (Fin d → ℝ)) → ℝ}
    (hp_match : ∀ M ∈ Ms, IsMatchingOn S M ∧ 0 ≤ p M)
    (hp_sum : ∑ M ∈ Ms, p M = 1)
    (hp_marg : ∀ a ∈ S, ∀ b ∈ S, a ≠ b →
      (∑ M ∈ Ms, if s(a, b) ∈ M then p M else 0) = commonMass μ S a b)
    {A : Finset (Fin d → ℝ)} (hAS : A ⊆ S) :
    ∑ M ∈ Ms, ENNReal.ofReal (p M) * ((A.image (matchingClass S M)).card : ℝ≥0∞) ≤
      factorMeasure μ S (⋃ a ∈ A, repSet μ S a) := by
  have := isFiniteMeasure_factorMeasure μ S
  -- First prove the real inequality using the pointwise `2k ≤ 2·1_{k>0} + k(k-1)` trick in `ℝ≥0∞`!
  let oneF : ((Fin d → ℝ) × ℝ) → ℝ≥0∞ := 1
  have hpoint : ∀ q : (Fin d → ℝ) × ℝ,
      2 * ∑ a ∈ A, (repSet μ S a).indicator oneF q ≤
        2 * (⋃ a ∈ A, repSet μ S a).indicator oneF q +
          ∑ a ∈ A, ∑ b ∈ A.erase a, (repSet μ S a ∩ repSet μ S b).indicator oneF q := by
    intro q
    let Aq := A.filter (fun a => q ∈ repSet μ S a)
    have h1 : ∑ a ∈ A, (repSet μ S a).indicator oneF q = (Aq.card : ℝ≥0∞) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp [oneF, Set.indicator]
    have h2 : (⋃ a ∈ A, repSet μ S a).indicator oneF q =
        ((if 0 < Aq.card then 1 else 0 : ℕ) : ℝ≥0∞) := by
      by_cases hne : Aq.Nonempty
      · have hpos : 0 < Aq.card := Finset.card_pos.mpr hne
        obtain ⟨a, ha⟩ := hne
        have hmem : q ∈ ⋃ a ∈ A, repSet μ S a :=
          Set.mem_iUnion₂.mpr ⟨a, (Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2⟩
        simp [oneF, hpos, hmem]
      · have h0 : Aq.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)
        have hnot : q ∉ ⋃ a ∈ A, repSet μ S a := by
          intro hmem
          obtain ⟨a, haA, haq⟩ := Set.mem_iUnion₂.mp hmem
          exact hne ⟨a, Finset.mem_filter.mpr ⟨haA, haq⟩⟩
        simp [oneF, h0, hnot]
    have h3 : ∑ a ∈ A, ∑ b ∈ A.erase a, (repSet μ S a ∩ repSet μ S b).indicator oneF q =
        ((Aq.card * (Aq.card - 1) : ℕ) : ℝ≥0∞) := by
      have hinner : ∀ a ∈ A, ∑ b ∈ A.erase a,
          (repSet μ S a ∩ repSet μ S b).indicator oneF q =
          if a ∈ Aq then ((Aq.card - 1 : ℕ) : ℝ≥0∞) else 0 := by
        intro a ha
        by_cases haq : a ∈ Aq
        · have haq' : q ∈ repSet μ S a := (Finset.mem_filter.mp haq).2
          rw [ite_eq_left_iff.mpr fun h => (h haq).elim]
          have hsub : (A.erase a).filter (fun b => q ∈ repSet μ S b) = Aq.erase a := by
            ext b; simp [Aq]; tauto
          rw [← Finset.card_erase_of_mem haq, ← hsub, Finset.card_eq_sum_ones, Nat.cast_sum,
            Finset.sum_filter]
          refine Finset.sum_congr rfl fun b _ => ?_
          simp [oneF, Set.indicator, haq']
        · have hnaq : q ∉ repSet μ S a := fun h => haq (Finset.mem_filter.mpr ⟨ha, h⟩)
          rw [ite_eq_right_iff.mpr fun h => (haq h).elim]
          exact Finset.sum_eq_zero fun b _ => by simp [oneF, Set.indicator, hnaq]
      rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hflt : A.filter (fun a => a ∈ Aq) = Aq := by ext a; simp [Aq]
      rw [hflt, Nat.cast_mul]
    rw [h1, h2, h3]
    have hnat : 2 * Aq.card ≤ 2 * (if 0 < Aq.card then 1 else 0) + Aq.card * (Aq.card - 1) := by
      rcases Aq.card with _ | _ | k
      · simp
      · simp
      · simp only [Nat.succ_pos', ↓reduceIte, Nat.add_sub_cancel]; nlinarith
    exact_mod_cast hnat
  have hone : Measurable oneF := measurable_const
  have hint := lintegral_mono (μ := factorMeasure μ S) hpoint
  have hL : ∫⁻ q, 2 * ∑ a ∈ A, (repSet μ S a).indicator oneF q ∂(factorMeasure μ S) =
      2 * ∑ a ∈ A, factorMeasure μ S (repSet μ S a) := by
    rw [lintegral_const_mul _ (Finset.measurable_sum A fun a _ =>
        hone.indicator (measurableSet_repSet μ S a)),
      lintegral_finset_sum_eq _ A _ (fun a _ => hone.indicator (measurableSet_repSet μ S a))]
    congr 1
    refine Finset.sum_congr rfl fun a _ => lintegral_indicator_one (measurableSet_repSet μ S a)
  have hR : ∫⁻ q, (2 * (⋃ a ∈ A, repSet μ S a).indicator oneF q +
        ∑ a ∈ A, ∑ b ∈ A.erase a, (repSet μ S a ∩ repSet μ S b).indicator oneF q) ∂(factorMeasure μ S) =
      2 * factorMeasure μ S (⋃ a ∈ A, repSet μ S a) +
        ∑ a ∈ A, ∑ b ∈ A.erase a, factorMeasure μ S (repSet μ S a ∩ repSet μ S b) := by
    rw [lintegral_add_left (Measurable.const_mul (hone.indicator
        (Finset.measurableSet_biUnion A fun a _ => measurableSet_repSet μ S a)) 2),
      lintegral_const_mul _ (hone.indicator
        (Finset.measurableSet_biUnion A fun a _ => measurableSet_repSet μ S a)),
      lintegral_indicator_one (Finset.measurableSet_biUnion A fun a _ => measurableSet_repSet μ S a),
      lintegral_finset_sum_eq _ A _ (fun a _ => Finset.measurable_sum (A.erase a) fun b _ =>
        hone.indicator ((measurableSet_repSet μ S a).inter (measurableSet_repSet μ S b)))]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [lintegral_finset_sum_eq _ (A.erase a) _ (fun b _ =>
        hone.indicator ((measurableSet_repSet μ S a).inter (measurableSet_repSet μ S b)))]
    refine Finset.sum_congr rfl fun b _ =>
      lintegral_indicator_one ((measurableSet_repSet μ S a).inter (measurableSet_repSet μ S b))
  rw [hL, hR] at hint
  have hLHS_enn : ∑ a ∈ A, factorMeasure μ S (repSet μ S a) = (A.card : ℝ≥0∞) := by
    rw [Finset.sum_congr rfl fun a ha => factorMeasure_repSet μ S (hAS ha),
      Finset.sum_const, nsmul_eq_mul, mul_one]
  have hRHS_pairs : ∑ a ∈ A, ∑ b ∈ A.erase a, factorMeasure μ S (repSet μ S a ∩ repSet μ S b) =
      ENNReal.ofReal (∑ a ∈ A, ∑ b ∈ A.erase a, commonMass μ S a b) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun a _ => Finset.sum_nonneg fun b _ => commonMass_nonneg μ S a b]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun b _ => commonMass_nonneg μ S a b]
    refine Finset.sum_congr rfl fun b hb => ?_
    exact factorMeasure_repSet_inter μ S (hAS ha) (hAS (Finset.mem_of_mem_erase hb))
  rw [hLHS_enn, hRHS_pairs] at hint
  have hfin_rhs : 2 * factorMeasure μ S (⋃ a ∈ A, repSet μ S a) +
      ENNReal.ofReal (∑ a ∈ A, ∑ b ∈ A.erase a, commonMass μ S a b) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofNat_ne_top (measure_ne_top _ _),
      ENNReal.ofReal_ne_top⟩
  have hint_real := ENNReal.toReal_mono hfin_rhs hint
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_natCast,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (measure_ne_top _ _)) ENNReal.ofReal_ne_top,
    ENNReal.toReal_mul, ENNReal.toReal_ofNat,
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => commonMass_nonneg μ S a b)] at hint_real
  -- Compute expected cardinality in `ℝ`:
  have hexp_real : ∑ M ∈ Ms, p M * ((A.image (matchingClass S M)).card : ℝ) =
      (A.card : ℝ) - (1 / 2 : ℝ) * ∑ a ∈ A, ∑ b ∈ A.erase a, commonMass μ S a b := by
    have h1 : ∑ M ∈ Ms, p M * ((A.image (matchingClass S M)).card : ℝ) =
        ∑ M ∈ Ms, (p M * (A.card : ℝ) -
          (1 / 2 : ℝ) * ∑ a ∈ A, ∑ b ∈ A.erase a, if s(a, b) ∈ M then p M else 0) := by
      refine Finset.sum_congr rfl fun M hM => ?_
      rw [card_image_matchingClass (hp_match M hM).1 hAS, mul_sub]
      congr 1
      rw [← mul_assoc, mul_comm (p M) (1 / 2 : ℝ), mul_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by split_ifs <;> ring
    rw [h1, Finset.sum_sub_distrib, ← Finset.sum_mul, hp_sum, one_mul, ← Finset.mul_sum]
    congr 2
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b hb => ?_
    exact hp_marg a (hAS ha) b (hAS (Finset.mem_of_mem_erase hb)) (Finset.ne_of_mem_erase hb).symm
  have hreal_le : ∑ M ∈ Ms, p M * ((A.image (matchingClass S M)).card : ℝ) ≤
      (factorMeasure μ S (⋃ a ∈ A, repSet μ S a)).toReal := by linarith
  have hLHS_eq : ∑ M ∈ Ms, ENNReal.ofReal (p M) * ((A.image (matchingClass S M)).card : ℝ≥0∞) =
      ENNReal.ofReal (∑ M ∈ Ms, p M * ((A.image (matchingClass S M)).card : ℝ)) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun M hM => mul_nonneg (hp_match M hM).2 (Nat.cast_nonneg _)]
    refine Finset.sum_congr rfl fun M hM => ?_
    rw [ENNReal.ofReal_mul (hp_match M hM).2, ENNReal.ofReal_natCast]
  rw [hLHS_eq, ← ENNReal.ofReal_toReal (measure_ne_top (factorMeasure μ S) _)]
  exact ENNReal.ofReal_le_ofReal hreal_le

/-- Class tuples of `W` under a tuple of matchings `M`. -/
private noncomputable def classTuples {κ : Type*} [Fintype κ] {d : κ → ℕ}
    (S : ∀ j : κ, Finset (Fin (d j) → ℝ))
    (M : ∀ j : κ, Finset (Sym2 (Fin (d j) → ℝ)))
    (W : Finset (∀ j : κ, Fin (d j) → ℝ)) :
    Finset (∀ j : κ, Finset (Fin (d j) → ℝ)) :=
  W.image (fun w j => matchingClass (S j) (M j) (w j))

/-- Multi-factor expected class-tuple count bound in `ℝ≥0∞`, proved by induction on `Fintype.card κ`. -/
private lemma expected_classTuples_le_prodRepMeasure :
    ∀ (n : ℕ) {κ : Type*} [Fintype κ] [DecidableEq κ] (_hcard : Fintype.card κ = n)
      {d : κ → ℕ}
      (μ : ∀ j : κ, Measure (Fin (d j) → ℝ)) [∀ j, IsProbabilityMeasure (μ j)]
      (S : ∀ j : κ, Finset (Fin (d j) → ℝ))
      (Ms : ∀ j : κ, Finset (Finset (Sym2 (Fin (d j) → ℝ))))
      (p : ∀ j : κ, Finset (Sym2 (Fin (d j) → ℝ)) → ℝ)
      (_hp_match : ∀ j, ∀ M ∈ Ms j, IsMatchingOn (S j) M ∧ 0 ≤ p j M)
      (_hp_sum : ∀ j, ∑ M ∈ Ms j, p j M = 1)
      (_hp_marg : ∀ j, ∀ a ∈ S j, ∀ b ∈ S j, a ≠ b →
        (∑ M ∈ Ms j, if s(a, b) ∈ M then p j M else 0) = commonMass (μ j) (S j) a b)
      (W : Finset (∀ j : κ, Fin (d j) → ℝ)) (_hW : ∀ w ∈ W, ∀ j, w j ∈ S j),
      ∑ M ∈ Fintype.piFinset Ms,
        (∏ j : κ, ENNReal.ofReal (p j (M j))) * ((classTuples S M W).card : ℝ≥0∞) ≤
        prodRepMeasure μ S (repUnion μ S W) := by
  intro n
  induction n with
  | zero =>
    intro κ _ _ hcard d μ _ S Ms p _ _ _ W _
    have : IsEmpty κ := Fintype.card_eq_zero_iff.mp hcard
    have : ∀ j : κ, IsFiniteMeasure (factorMeasure (μ j) (S j)) :=
      fun j => isFiniteMeasure_factorMeasure (μ j) (S j)
    by_cases hWne : W.Nonempty
    · have hpi1 : (Fintype.piFinset Ms).card = 1 := by
        rw [Fintype.card_piFinset, Finset.prod_eq_one (fun j => (IsEmpty.false j).elim)]
      have hct1 : ∀ M, (classTuples S M W).card = 1 := fun M => by
        obtain ⟨w₀, hw₀⟩ := hWne
        have heq : classTuples S M W = {fun j => matchingClass (S j) (M j) (w₀ j)} := by
          ext c; simp only [classTuples, Finset.mem_image, Finset.mem_singleton]
          constructor
          · rintro ⟨w, _, rfl⟩; ext j; exact (IsEmpty.false j).elim
          · rintro rfl; exact ⟨w₀, hw₀, rfl⟩
        rw [heq, Finset.card_singleton]
      have hLHS : ∑ M ∈ Fintype.piFinset Ms,
          (∏ j : κ, ENNReal.ofReal (p j (M j))) * ((classTuples S M W).card : ℝ≥0∞) = 1 := by
        have hterm : ∀ M ∈ Fintype.piFinset Ms,
            (∏ j : κ, ENNReal.ofReal (p j (M j))) * ((classTuples S M W).card : ℝ≥0∞) = 1 := by
          intro M _
          rw [Finset.prod_eq_one (fun j => (IsEmpty.false j).elim), hct1 M]
          simp
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, hpi1, one_smul]
      have hRHS : prodRepMeasure μ S (repUnion μ S W) = 1 := by
        obtain ⟨w₀, hw₀⟩ := hWne
        have huniv : repUnion μ S W = Set.univ.pi (fun j : κ => (Set.univ : Set _)) := by
          ext q; simp only [repUnion, repBox, Set.mem_iUnion, Set.mem_univ_pi]
          exact ⟨fun _ j => Set.mem_univ _, fun _ => ⟨w₀, hw₀, fun j => (IsEmpty.false j).elim⟩⟩
        rw [huniv, prodRepMeasure, Measure.pi_pi, Finset.prod_eq_one (fun j => (IsEmpty.false j).elim)]
      rw [hLHS, hRHS]
    · rw [Finset.not_nonempty_iff_eq_empty] at hWne
      subst hWne
      simp [classTuples]
  | succ n ih =>
    intro κ _ _ hcard d μ _ S Ms p hp_match hp_sum hp_marg W hW
    have : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨j₀⟩ := ‹Nonempty κ›
    let κ' := {j : κ // j ≠ j₀}
    have hcard' : Fintype.card κ' = n := by
      have h1 : Fintype.card {j : κ // j = j₀} = 1 := Fintype.card_subtype_eq j₀
      have h2 := Fintype.card_subtype_compl (fun j : κ => j = j₀)
      change Fintype.card κ' = Fintype.card κ - Fintype.card {j : κ // j = j₀} at h2
      omega
    let μ' : ∀ j : κ', Measure (Fin (d j.1) → ℝ) := fun j => μ j.1
    let S' : ∀ j : κ', Finset (Fin (d j.1) → ℝ) := fun j => S j.1
    let Ms' : ∀ j : κ', Finset (Finset (Sym2 (Fin (d j.1) → ℝ))) := fun j => Ms j.1
    let p' : ∀ j : κ', Finset (Sym2 (Fin (d j.1) → ℝ)) → ℝ := fun j => p j.1
    let proj' : (∀ j : κ, Fin (d j) → ℝ) → (∀ j : κ', Fin (d j.1) → ℝ) := fun w j => w j.1
    let combM : Finset (Sym2 (Fin (d j₀) → ℝ)) →
        (∀ j : κ', Finset (Sym2 (Fin (d j.1) → ℝ))) →
        (∀ j : κ, Finset (Sym2 (Fin (d j) → ℝ))) :=
      fun M0 M' j => if h : j = j₀ then h ▸ M0 else M' ⟨j, h⟩
    -- Reindex `Fintype.piFinset Ms` as `(Ms j₀) ×ˢ (Fintype.piFinset Ms')`
    have hsum_split :
        ∑ M ∈ Fintype.piFinset Ms,
          (∏ j : κ, ENNReal.ofReal (p j (M j))) * ((classTuples S M W).card : ℝ≥0∞) =
        ∑ M' ∈ Fintype.piFinset Ms', (∏ j : κ', ENNReal.ofReal (p' j (M' j))) *
          ∑ M0 ∈ Ms j₀, ENNReal.ofReal (p j₀ M0) * ((classTuples S (combM M0 M') W).card : ℝ≥0∞) := by
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_product']
      have hprod_factor : ∀ (M0 : Finset (Sym2 (Fin (d j₀) → ℝ)))
          (M' : ∀ j : κ', Finset (Sym2 (Fin (d j.1) → ℝ))),
          (∏ j : κ, ENNReal.ofReal (p j (combM M0 M' j))) =
            ENNReal.ofReal (p j₀ M0) * ∏ j : κ', ENNReal.ofReal (p' j (M' j)) := by
        intro M0 M'
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
        congr 1
        · simp [combM]
        · refine Finset.prod_bij (fun j hj => ⟨j, (Finset.mem_erase.mp hj).1⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro _ _ _ _ h; exact congrArg Subtype.val h
          · intro j _; exact ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, rfl⟩
          · intro j hj
            have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
            simp [combM, hne, p']
      have hbij : ∑ M ∈ Fintype.piFinset Ms,
          (∏ j : κ, ENNReal.ofReal (p j (M j))) * ((classTuples S M W).card : ℝ≥0∞) =
          ∑ x ∈ (Fintype.piFinset Ms') ×ˢ (Ms j₀),
            (∏ j : κ, ENNReal.ofReal (p j (combM x.2 x.1 j))) *
              ((classTuples S (combM x.2 x.1) W).card : ℝ≥0∞) := by
        symm
        refine Finset.sum_bij (fun x _ => combM x.2 x.1) ?_ ?_ ?_ ?_
        · intro x hx
          obtain ⟨hx1, hx2⟩ := Finset.mem_product.mp hx
          rw [Fintype.mem_piFinset] at hx1 ⊢
          intro j; dsimp [combM]; split_ifs with h
          · subst h; exact hx2
          · exact hx1 ⟨j, h⟩
        · intro x₁ _ x₂ _ heq
          refine Prod.ext (funext fun j => ?_) ?_
          · have hj := congrFun heq j.1
            dsimp [combM] at hj; simp [j.2] at hj; exact hj
          · have hj0 := congrFun heq j₀
            simpa [combM] using hj0
        · intro M hM
          rw [Fintype.mem_piFinset] at hM
          refine ⟨(fun j => M j.1, M j₀), Finset.mem_product.mpr
            ⟨Fintype.mem_piFinset.mpr fun j => hM j.1, hM j₀⟩, ?_⟩
          ext j; dsimp [combM]; split_ifs with h
          · subst h; rfl
          · rfl
        · intro _ _; rfl
      rw [hbij]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hprod_factor x.2 x.1]
      ring
    -- Wait: `Finset.sum_product'` puts the outer sum first and inner sum second with `mul_sum`!
    -- Let's rewrite the inner `M0` sum cleanly using `Finset.mul_sum` directly!
    have hinner_bound : ∀ M' ∈ Fintype.piFinset Ms',
        ∑ M0 ∈ Ms j₀, ENNReal.ofReal (p j₀ M0) * ((classTuples S (combM M0 M') W).card : ℝ≥0∞) ≤
        ∫⁻ q₀, ((classTuples S' M' ((W.filter (fun w => q₀ ∈ repSet (μ j₀) (S j₀) (w j₀))).image proj')).card : ℝ≥0∞)
          ∂(factorMeasure (μ j₀) (S j₀)) := by
      intro M' _
      let W' := W.image proj'
      let CT' := classTuples S' M' W'
      let slice (c' : ∀ j : κ', Finset (Fin (d j.1) → ℝ)) : Finset (Fin (d j₀) → ℝ) :=
        (W.filter (fun w => (fun j : κ' => matchingClass (S j.1) (M' j) (w j.1)) = c')).image (fun w => w j₀)
      have hslice_sub : ∀ c', slice c' ⊆ S j₀ := fun c' a ha => by
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp ha
        exact hW w (Finset.mem_filter.mp hw).1 j₀
      have hcard_split : ∀ M0 ∈ Ms j₀,
          (classTuples S (combM M0 M') W).card =
            ∑ c' ∈ CT', ((slice c').image (matchingClass (S j₀) M0)).card := by
        intro M0 _
        let projC : (∀ j : κ, Finset (Fin (d j) → ℝ)) → (∀ j : κ', Finset (Fin (d j.1) → ℝ)) :=
          fun c j => c j.1
        have hmaps : ∀ c ∈ classTuples S (combM M0 M') W, projC c ∈ CT' := by
          intro c hc
          obtain ⟨w, hwW, rfl⟩ := Finset.mem_image.mp hc
          refine Finset.mem_image.mpr ⟨proj' w, Finset.mem_image_of_mem _ hwW, ?_⟩
          funext j; simp [projC, proj', combM, j.2, S']; rfl
        rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hmaps]
        refine Finset.sum_congr rfl fun c' _ => ?_
        rw [Finset.sum_const, smul_eq_mul, mul_one]
        refine Finset.card_bij (fun c _ => c j₀) ?_ ?_ ?_
        · intro c hc
          obtain ⟨hcCT, hcproj⟩ := Finset.mem_filter.mp hc
          obtain ⟨w, hwW, rfl⟩ := Finset.mem_image.mp hcCT
          have hw_eq : (fun j : κ' => matchingClass (S j.1) (M' j) (w j.1)) = c' := by
            rw [← hcproj]; funext j; simp [projC, combM, j.2]; rfl
          refine Finset.mem_image.mpr ⟨w j₀,
            Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hwW, hw_eq⟩), ?_⟩
          simp [combM]
        · intro c₁ hc₁ c₂ hc₂ h0
          have hp1 := (Finset.mem_filter.mp hc₁).2
          have hp2 := (Finset.mem_filter.mp hc₂).2
          funext j
          by_cases hj : j = j₀
          · subst hj; exact h0
          · exact congrFun (hp1.trans hp2.symm) ⟨j, hj⟩
        · intro C hC
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hC
          obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp ha
          obtain ⟨hwW, hw_eq⟩ := Finset.mem_filter.mp hw
          refine ⟨fun j => matchingClass (S j) (combM M0 M' j) (w j),
            Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hwW, ?_⟩, ?_⟩
          · rw [← hw_eq]; funext j; simp [projC, combM, j.2]; rfl
          · simp [combM]
      calc ∑ M0 ∈ Ms j₀, ENNReal.ofReal (p j₀ M0) * ((classTuples S (combM M0 M') W).card : ℝ≥0∞)
          = ∑ M0 ∈ Ms j₀, ENNReal.ofReal (p j₀ M0) *
              ∑ c' ∈ CT', (((slice c').image (matchingClass (S j₀) M0)).card : ℝ≥0∞) := by
            refine Finset.sum_congr rfl fun M0 hM0 => by rw [hcard_split M0 hM0, Nat.cast_sum]
        _ = ∑ c' ∈ CT', ∑ M0 ∈ Ms j₀,
              ENNReal.ofReal (p j₀ M0) * (((slice c').image (matchingClass (S j₀) M0)).card : ℝ≥0∞) := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        _ ≤ ∑ c' ∈ CT', factorMeasure (μ j₀) (S j₀) (⋃ a ∈ slice c', repSet (μ j₀) (S j₀) a) :=
            Finset.sum_le_sum fun c' _ =>
              expected_classesMeeting_le_repUnion (μ j₀) (S j₀) (hp_match j₀) (hp_sum j₀)
                (hp_marg j₀) (hslice_sub c')
        _ = ∑ c' ∈ CT', ∫⁻ q₀, (⋃ a ∈ slice c', repSet (μ j₀) (S j₀) a).indicator 1 q₀
              ∂(factorMeasure (μ j₀) (S j₀)) := by
            refine Finset.sum_congr rfl fun c' _ => ?_
            rw [lintegral_indicator_one (Finset.measurableSet_biUnion _ fun a _ =>
              measurableSet_repSet (μ j₀) (S j₀) a)]
        _ = ∫⁻ q₀, ∑ c' ∈ CT', (⋃ a ∈ slice c', repSet (μ j₀) (S j₀) a).indicator 1 q₀
              ∂(factorMeasure (μ j₀) (S j₀)) :=
            (lintegral_finset_sum_eq _ CT' _ fun c' _ =>
              measurable_const.indicator (Finset.measurableSet_biUnion _ fun a _ =>
                measurableSet_repSet (μ j₀) (S j₀) a)).symm
        _ = ∫⁻ q₀, ((classTuples S' M' ((W.filter (fun w => q₀ ∈ repSet (μ j₀) (S j₀) (w j₀))).image proj')).card : ℝ≥0∞)
              ∂(factorMeasure (μ j₀) (S j₀)) := by
            refine lintegral_congr fun q₀ => ?_
            have hset_eq : classTuples S' M' ((W.filter (fun w => q₀ ∈ repSet (μ j₀) (S j₀) (w j₀))).image proj') =
                CT'.filter (fun c' => q₀ ∈ ⋃ a ∈ slice c', repSet (μ j₀) (S j₀) a) := by
              ext c'
              simp only [classTuples, CT', W', slice, Finset.mem_filter, Finset.mem_image,
                Set.mem_iUnion, exists_prop]
              constructor
              · rintro ⟨w', ⟨w, ⟨hwW, hwq⟩, rfl⟩, rfl⟩
                refine ⟨⟨proj' w, ⟨w, hwW, rfl⟩, rfl⟩, w j₀, ⟨w, ⟨hwW, rfl⟩, rfl⟩, hwq⟩
              · rintro ⟨_, a, ⟨w, ⟨hwW, hwc⟩, rfl⟩, hwq⟩
                exact ⟨proj' w, ⟨w, ⟨hwW, hwq⟩, rfl⟩, hwc⟩
            rw [hset_eq, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
            refine Finset.sum_congr rfl fun c' _ => ?_
            simp [Set.indicator]
    -- Combine with the induction hypothesis on `κ'` and Fubini (`measurePreserving_piSplitAt`)!
    have hmeas_q₀ : ∀ M' : ∀ j : κ', Finset (Sym2 (Fin (d j.1) → ℝ)),
        Measurable (fun q₀ : (Fin (d j₀) → ℝ) × ℝ =>
          ((classTuples S' M' ((W.filter (fun w => q₀ ∈ repSet (μ j₀) (S j₀) (w j₀))).image proj')).card : ℝ≥0∞)) := by
      intro M'
      let CT' := classTuples S' M' (W.image proj')
      let slice (c' : ∀ j : κ', Finset (Fin (d j.1) → ℝ)) : Finset (Fin (d j₀) → ℝ) :=
        (W.filter (fun w => (fun j : κ' => matchingClass (S j.1) (M' j) (w j.1)) = c')).image (fun w => w j₀)
      have heq : (fun q₀ => ((classTuples S' M' ((W.filter (fun w => q₀ ∈ repSet (μ j₀) (S j₀) (w j₀))).image proj')).card : ℝ≥0∞)) =
          fun q₀ => ∑ c' ∈ CT', (⋃ a ∈ slice c', repSet (μ j₀) (S j₀) a).indicator 1 q₀ := by
        funext q₀
        have hset_eq : classTuples S' M' ((W.filter (fun w => q₀ ∈ repSet (μ j₀) (S j₀) (w j₀))).image proj') =
            CT'.filter (fun c' => q₀ ∈ ⋃ a ∈ slice c', repSet (μ j₀) (S j₀) a) := by
          ext c'
          simp only [classTuples, CT', slice, Finset.mem_filter, Finset.mem_image,
            Set.mem_iUnion, exists_prop]
          constructor
          · rintro ⟨w', ⟨w, ⟨hwW, hwq⟩, rfl⟩, rfl⟩
            refine ⟨⟨proj' w, ⟨w, hwW, rfl⟩, rfl⟩, w j₀, ⟨w, ⟨hwW, rfl⟩, rfl⟩, hwq⟩
          · rintro ⟨_, a, ⟨w, ⟨hwW, hwc⟩, rfl⟩, hwq⟩
            exact ⟨proj' w, ⟨w, ⟨hwW, hwq⟩, rfl⟩, hwc⟩
        rw [hset_eq, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun c' _ => by simp [Set.indicator]
      rw [heq]
      exact Finset.measurable_sum CT' fun c' _ =>
        measurable_const.indicator (Finset.measurableSet_biUnion _ fun a _ =>
          measurableSet_repSet (μ j₀) (S j₀) a)
    have hsplit_eq :
        ∫⁻ q₀, prodRepMeasure μ' S' (repUnion μ' S'
          ((W.filter (fun w => q₀ ∈ repSet (μ j₀) (S j₀) (w j₀))).image proj'))
          ∂(factorMeasure (μ j₀) (S j₀)) =
        prodRepMeasure μ S (repUnion μ S W) := by
      have : ∀ j : κ, IsFiniteMeasure (factorMeasure (μ j) (S j)) :=
        fun j => isFiniteMeasure_factorMeasure (μ j) (S j)
      have : IsFiniteMeasure (prodRepMeasure μ' S') := isFiniteMeasure_prodRepMeasure μ' S'
      let e := piSplitAtEquiv (fun j : κ => (Fin (d j) → ℝ) × ℝ) j₀
      have hmp := measurePreserving_piSplitAt (fun j : κ => factorMeasure (μ j) (S j)) j₀
      have hpre_m : MeasurableSet (e.symm ⁻¹' repUnion μ S W) :=
        e.symm.measurable (measurableSet_repUnion μ S W)
      have hmp_eq : prodRepMeasure μ S (repUnion μ S W) =
          ((factorMeasure (μ j₀) (S j₀)).prod (prodRepMeasure μ' S')) (e.symm ⁻¹' repUnion μ S W) := by
        unfold prodRepMeasure
        change (Measure.pi fun j => factorMeasure (μ j) (S j)) (repUnion μ S W) =
          ((factorMeasure (μ j₀) (S j₀)).prod (Measure.pi fun j : κ' => factorMeasure (μ j.1) (S j.1)))
            (e.symm ⁻¹' repUnion μ S W)
        rw [← hmp.map_eq, Measure.map_apply e.measurable hpre_m]
        congr 1; ext q; simp
      rw [hmp_eq, Measure.prod_apply hpre_m]
      refine lintegral_congr fun q₀ => ?_
      congr 1
      ext q'
      simp only [Set.mem_preimage, repUnion, repBox, Set.mem_iUnion, Set.mem_univ_pi,
        Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨w', ⟨w, ⟨hwW, hwq₀⟩, rfl⟩, hq'⟩
        refine ⟨w, hwW, fun j => ?_⟩
        by_cases hj : j = j₀
        · subst hj
          rw [piSplitAtEquiv_symm_apply_self (fun i : κ => (Fin (d i) → ℝ) × ℝ) j q₀ q']
          exact hwq₀
        · rw [piSplitAtEquiv_symm_apply_ne (fun i : κ => (Fin (d i) → ℝ) × ℝ) j₀ q₀ q' ⟨j, hj⟩]
          exact hq' ⟨j, hj⟩
      · rintro ⟨w, hwW, hq⟩
        have hwq₀ : q₀ ∈ repSet (μ j₀) (S j₀) (w j₀) := by
          have h0 := hq j₀
          rwa [piSplitAtEquiv_symm_apply_self (fun i : κ => (Fin (d i) → ℝ) × ℝ) j₀ q₀ q'] at h0
        refine ⟨proj' w, ⟨w, ⟨hwW, hwq₀⟩, rfl⟩, fun j => ?_⟩
        have hj := hq j.1
        rwa [piSplitAtEquiv_symm_apply_ne (fun i : κ => (Fin (d i) → ℝ) × ℝ) j₀ q₀ q' j] at hj
    calc ∑ M ∈ Fintype.piFinset Ms,
            (∏ j : κ, ENNReal.ofReal (p j (M j))) * ((classTuples S M W).card : ℝ≥0∞)
        = ∑ M' ∈ Fintype.piFinset Ms', (∏ j : κ', ENNReal.ofReal (p' j (M' j))) *
            ∑ M0 ∈ Ms j₀, ENNReal.ofReal (p j₀ M0) * ((classTuples S (combM M0 M') W).card : ℝ≥0∞) :=
          hsum_split
      _ ≤ ∑ M' ∈ Fintype.piFinset Ms', (∏ j : κ', ENNReal.ofReal (p' j (M' j))) *
            ∫⁻ q₀, ((classTuples S' M' ((W.filter (fun w => q₀ ∈ repSet (μ j₀) (S j₀) (w j₀))).image proj')).card : ℝ≥0∞)
              ∂(factorMeasure (μ j₀) (S j₀)) :=
          Finset.sum_le_sum fun M' hM' => mul_le_mul_right (hinner_bound M' hM') _
      _ = ∑ M' ∈ Fintype.piFinset Ms',
            ∫⁻ q₀, (∏ j : κ', ENNReal.ofReal (p' j (M' j))) *
              ((classTuples S' M' ((W.filter (fun w => q₀ ∈ repSet (μ j₀) (S j₀) (w j₀))).image proj')).card : ℝ≥0∞)
              ∂(factorMeasure (μ j₀) (S j₀)) := by
          refine Finset.sum_congr rfl fun M' _ => (lintegral_const_mul _ (hmeas_q₀ M')).symm
      _ = ∫⁻ q₀, ∑ M' ∈ Fintype.piFinset Ms',
            (∏ j : κ', ENNReal.ofReal (p' j (M' j))) *
              ((classTuples S' M' ((W.filter (fun w => q₀ ∈ repSet (μ j₀) (S j₀) (w j₀))).image proj')).card : ℝ≥0∞)
            ∂(factorMeasure (μ j₀) (S j₀)) := by
          rw [lintegral_finset_sum_eq _ _ _ fun M' _ => (hmeas_q₀ M').const_mul _]
      _ ≤ ∫⁻ q₀, prodRepMeasure μ' S' (repUnion μ' S'
            ((W.filter (fun w => q₀ ∈ repSet (μ j₀) (S j₀) (w j₀))).image proj'))
            ∂(factorMeasure (μ j₀) (S j₀)) := by
          refine lintegral_mono fun q₀ => ?_
          refine ih hcard' μ' S' Ms' p' (fun j => hp_match j.1) (fun j => hp_sum j.1)
            (fun j => hp_marg j.1) _ fun w' hw' j => ?_
          obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hw'
          exact hW w (Finset.mem_filter.mp hw).1 j.1
      _ = prodRepMeasure μ S (repUnion μ S W) := hsplit_eq

/-! ### Section 6: Key Slicing Bound `\eqref{M-pair}` and Product Gap -/

/-- Key slicing bound `\eqref{M-pair}`: in any nonempty subproduct `κ` where every factor `j ≠ i₀`
admits a random matching, we have `B(Z) ≥ m(Z)` AND whenever `x, y ∈ Z` differ in coordinate `i₀`,
`B(Z) - m(Z) ≥ δ₀ * pairMass μ S x y`. -/
private lemma slicing_bound {κ : Type*} [Fintype κ] [DecidableEq κ]
    {d : κ → ℕ} (hd : ∀ j, 1 ≤ d j)
    {K : ∀ j : κ, Set (Fin (d j) → ℝ)} (hK : ∀ j, IsConvexBody (K j))
    {S : ∀ j : κ, Finset (Fin (d j) → ℝ)}
    (hSfront : ∀ j, (S j : Set (Fin (d j) → ℝ)) ⊆ frontier (K j))
    (hSnoT : ∀ j, NoLitTriple (K j) (S j : Set (Fin (d j) → ℝ)))
    (μ : ∀ j : κ, Measure (Fin (d j) → ℝ)) [∀ j, IsProbabilityMeasure (μ j)]
    (hμint : ∀ j, μ j (interior (K j)) = 1)
    {δ₀ : ℝ} (hδ₀_pos : 0 < δ₀)
    (hδ₀ : ∀ j : κ, ∀ T : Finset (Fin (d j) → ℝ), T ⊆ S j →
      (∃ a ∈ T, ∃ b ∈ T, AreCompatible (K j) a b) →
      (minLights (K j) (T : Set _) : ℝ) + δ₀ ≤ translateEnvelope (μ j) (T : Set _))
    (i₀ : κ)
    (hmatch : ∀ j : κ, j ≠ i₀ → HasRandomMatching (μ j) (S j))
    (Z : Finset (∀ j : κ, Fin (d j) → ℝ)) (hZ : ∀ z ∈ Z, ∀ j, z j ∈ S j) :
    (minLights (Set.univ.pi K) (Z : Set _) : ℝ) ≤ unionMass μ S Z ∧
    ∀ x ∈ Z, ∀ y ∈ Z, x i₀ ≠ y i₀ →
      (minLights (Set.univ.pi K) (Z : Set _) : ℝ) + δ₀ * pairMass μ S x y ≤ unionMass μ S Z := by
  have : Nonempty κ := ⟨i₀⟩
  let κ' := {j : κ // j ≠ i₀}
  let μ' : ∀ j : κ', Measure (Fin (d j.1) → ℝ) := fun j => μ j.1
  let S' : ∀ j : κ', Finset (Fin (d j.1) → ℝ) := fun j => S j.1
  let proj' : (∀ j : κ, Fin (d j) → ℝ) → (∀ j : κ', Fin (d j.1) → ℝ) := fun z j => z j.1
  -- Extract random matchings for all `j : κ'`
  have hrm : ∀ j : κ', HasRandomMatching (μ' j) (S' j) := fun j => hmatch j.1 j.2
  choose Ms p hp_match hp_sum hp_marg_raw using hrm
  have hp_marg : ∀ (j : κ'), ∀ a ∈ S' j, ∀ b ∈ S' j, a ≠ b →
      (∑ M ∈ Ms j, if s(a, b) ∈ M then p j M else 0) = commonMass (μ' j) (S' j) a b :=
    fun j a ha b hb hab => by convert hp_marg_raw j a ha b hb hab
  let Mall := Fintype.piFinset Ms
  let prob : (∀ j : κ', Finset (Sym2 (Fin (d j.1) → ℝ))) → ℝ := fun M' => ∏ j : κ', p j (M' j)
  have hprob_nn : ∀ M' ∈ Mall, 0 ≤ prob M' := fun M' hM' =>
    Finset.prod_nonneg fun j _ => (hp_match j (M' j) (Fintype.mem_piFinset.mp hM' j)).2
  have hprob_sum : ∑ M' ∈ Mall, prob M' = 1 := by
    dsimp [Mall, prob]
    rw [sum_piFinset_prod]
    exact Finset.prod_eq_one fun j _ => hp_sum j
  let CT' (M' : ∀ j : κ', Finset (Sym2 (Fin (d j.1) → ℝ))) :=
    classTuples S' M' (Z.image proj')
  let fiberT (M' : ∀ j : κ', Finset (Sym2 (Fin (d j.1) → ℝ)))
      (c' : ∀ j : κ', Finset (Fin (d j.1) → ℝ)) : Finset (Fin (d i₀) → ℝ) :=
    (Z.filter (fun z => (fun j : κ' => matchingClass (S j.1) (M' j) (z j.1)) = c')).image (fun z => z i₀)
  have hfiberT_sub : ∀ M' c', fiberT M' c' ⊆ S i₀ := fun M' c' a ha => by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ha
    exact hZ z (Finset.mem_filter.mp hz).1 i₀
  -- Step A: Upper bound `∑ M' ∈ Mall, prob M' * ∑ c' ∈ CT' M', V_{μ i₀}(fiberT M' c') ≤ unionMass μ S Z`
  have hexp_upper :
      ∑ M' ∈ Mall, prob M' * ∑ c' ∈ CT' M', translateEnvelope (μ i₀) (fiberT M' c' : Set _) ≤
        unionMass μ S Z := by
    have : ∀ j : κ, IsFiniteMeasure (factorMeasure (μ j) (S j)) :=
      fun j => isFiniteMeasure_factorMeasure (μ j) (S j)
    have : IsFiniteMeasure (prodRepMeasure μ S) := isFiniteMeasure_prodRepMeasure μ S
    have : IsFiniteMeasure (prodRepMeasure μ' S') := isFiniteMeasure_prodRepMeasure μ' S'
    have hV_nn : ∀ M' c', 0 ≤ translateEnvelope (μ i₀) (fiberT M' c' : Set _) := fun M' c' =>
      ENNReal.toReal_nonneg
    -- Work in `ℝ≥0∞` using `factorMeasure_repUnion_eq_translateEnvelope` + `expected_classTuples_le_prodRepMeasure`!
    have h_enn :
        ∑ M' ∈ Mall, (∏ j : κ', ENNReal.ofReal (p j (M' j))) *
          ∑ c' ∈ CT' M', ENNReal.ofReal (translateEnvelope (μ i₀) (fiberT M' c' : Set _)) ≤
        prodRepMeasure μ S (repUnion μ S Z) := by
      have hinner : ∀ M' ∈ Mall,
          ∑ c' ∈ CT' M', ENNReal.ofReal (translateEnvelope (μ i₀) (fiberT M' c' : Set _)) =
          ∫⁻ q₀, ((classTuples S' M' ((Z.filter (fun z => q₀ ∈ repSet (μ i₀) (S i₀) (z i₀))).image proj')).card : ℝ≥0∞)
            ∂(factorMeasure (μ i₀) (S i₀)) := by
        intro M' _
        calc ∑ c' ∈ CT' M', ENNReal.ofReal (translateEnvelope (μ i₀) (fiberT M' c' : Set _))
            = ∑ c' ∈ CT' M', factorMeasure (μ i₀) (S i₀) (⋃ a ∈ fiberT M' c', repSet (μ i₀) (S i₀) a) :=
              Finset.sum_congr rfl fun c' _ =>
                (factorMeasure_repUnion_eq_translateEnvelope (μ i₀) (S i₀) (hfiberT_sub M' c')).symm
          _ = ∑ c' ∈ CT' M', ∫⁻ q₀, (⋃ a ∈ fiberT M' c', repSet (μ i₀) (S i₀) a).indicator 1 q₀
                ∂(factorMeasure (μ i₀) (S i₀)) := by
              refine Finset.sum_congr rfl fun c' _ => ?_
              rw [lintegral_indicator_one (Finset.measurableSet_biUnion _ fun a _ =>
                measurableSet_repSet (μ i₀) (S i₀) a)]
          _ = ∫⁻ q₀, ∑ c' ∈ CT' M', (⋃ a ∈ fiberT M' c', repSet (μ i₀) (S i₀) a).indicator 1 q₀
                ∂(factorMeasure (μ i₀) (S i₀)) :=
              (lintegral_finset_sum_eq _ _ _ fun c' _ =>
                measurable_const.indicator (Finset.measurableSet_biUnion _ fun a _ =>
                  measurableSet_repSet (μ i₀) (S i₀) a)).symm
          _ = ∫⁻ q₀, ((classTuples S' M' ((Z.filter (fun z => q₀ ∈ repSet (μ i₀) (S i₀) (z i₀))).image proj')).card : ℝ≥0∞)
                ∂(factorMeasure (μ i₀) (S i₀)) := by
              refine lintegral_congr fun q₀ => ?_
              have hset_eq : classTuples S' M' ((Z.filter (fun z => q₀ ∈ repSet (μ i₀) (S i₀) (z i₀))).image proj') =
                  (CT' M').filter (fun c' => q₀ ∈ ⋃ a ∈ fiberT M' c', repSet (μ i₀) (S i₀) a) := by
                ext c'
                simp only [classTuples, CT', fiberT, Finset.mem_filter, Finset.mem_image,
                  Set.mem_iUnion, exists_prop]
                constructor
                · rintro ⟨z', ⟨z, ⟨hzZ, hzq⟩, rfl⟩, rfl⟩
                  refine ⟨⟨proj' z, ⟨z, hzZ, rfl⟩, rfl⟩, z i₀, ⟨z, ⟨hzZ, rfl⟩, rfl⟩, hzq⟩
                · rintro ⟨_, a, ⟨z, ⟨hzZ, hzc⟩, rfl⟩, hzq⟩
                  exact ⟨proj' z, ⟨z, ⟨hzZ, hzq⟩, rfl⟩, hzc⟩
              rw [hset_eq, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
              refine Finset.sum_congr rfl fun c' _ => by simp [Set.indicator]
      have hmeas_q₀ : ∀ M',
          Measurable (fun q₀ : (Fin (d i₀) → ℝ) × ℝ =>
            ((classTuples S' M' ((Z.filter (fun z => q₀ ∈ repSet (μ i₀) (S i₀) (z i₀))).image proj')).card : ℝ≥0∞)) := by
        intro M'
        have heq : (fun q₀ => ((classTuples S' M' ((Z.filter (fun z => q₀ ∈ repSet (μ i₀) (S i₀) (z i₀))).image proj')).card : ℝ≥0∞)) =
            fun q₀ => ∑ c' ∈ CT' M', (⋃ a ∈ fiberT M' c', repSet (μ i₀) (S i₀) a).indicator 1 q₀ := by
          funext q₀
          have hset_eq : classTuples S' M' ((Z.filter (fun z => q₀ ∈ repSet (μ i₀) (S i₀) (z i₀))).image proj') =
              (CT' M').filter (fun c' => q₀ ∈ ⋃ a ∈ fiberT M' c', repSet (μ i₀) (S i₀) a) := by
            ext c'
            simp only [classTuples, CT', fiberT, Finset.mem_filter, Finset.mem_image,
              Set.mem_iUnion, exists_prop]
            constructor
            · rintro ⟨z', ⟨z, ⟨hzZ, hzq⟩, rfl⟩, rfl⟩
              refine ⟨⟨proj' z, ⟨z, hzZ, rfl⟩, rfl⟩, z i₀, ⟨z, ⟨hzZ, rfl⟩, rfl⟩, hzq⟩
            · rintro ⟨_, a, ⟨z, ⟨hzZ, hzc⟩, rfl⟩, hzq⟩
              exact ⟨proj' z, ⟨z, ⟨hzZ, hzq⟩, rfl⟩, hzc⟩
          rw [hset_eq, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun c' _ => by simp [Set.indicator]
        rw [heq]
        exact Finset.measurable_sum _ fun c' _ =>
          measurable_const.indicator (Finset.measurableSet_biUnion _ fun a _ =>
            measurableSet_repSet (μ i₀) (S i₀) a)
      have hsplit_eq :
          ∫⁻ q₀, prodRepMeasure μ' S' (repUnion μ' S'
            ((Z.filter (fun z => q₀ ∈ repSet (μ i₀) (S i₀) (z i₀))).image proj'))
            ∂(factorMeasure (μ i₀) (S i₀)) =
          prodRepMeasure μ S (repUnion μ S Z) := by
        let e := piSplitAtEquiv (fun j : κ => (Fin (d j) → ℝ) × ℝ) i₀
        have hmp := measurePreserving_piSplitAt (fun j : κ => factorMeasure (μ j) (S j)) i₀
        have hpre_m : MeasurableSet (e.symm ⁻¹' repUnion μ S Z) :=
          e.symm.measurable (measurableSet_repUnion μ S Z)
        have hmp_eq : prodRepMeasure μ S (repUnion μ S Z) =
            ((factorMeasure (μ i₀) (S i₀)).prod (prodRepMeasure μ' S')) (e.symm ⁻¹' repUnion μ S Z) := by
          unfold prodRepMeasure
          change (Measure.pi fun j => factorMeasure (μ j) (S j)) (repUnion μ S Z) =
            ((factorMeasure (μ i₀) (S i₀)).prod (Measure.pi fun j : κ' => factorMeasure (μ j.1) (S j.1)))
              (e.symm ⁻¹' repUnion μ S Z)
          rw [← hmp.map_eq, Measure.map_apply e.measurable hpre_m]
          congr 1; ext q; simp
        rw [hmp_eq, Measure.prod_apply hpre_m]
        refine lintegral_congr fun q₀ => ?_
        congr 1; ext q'
        simp only [Set.mem_preimage, repUnion, repBox, Set.mem_iUnion, Set.mem_univ_pi,
          Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨z', ⟨z, ⟨hzZ, hzq₀⟩, rfl⟩, hq'⟩
          refine ⟨z, hzZ, fun j => ?_⟩
          by_cases hj : j = i₀
          · subst hj
            rw [piSplitAtEquiv_symm_apply_self (fun i : κ => (Fin (d i) → ℝ) × ℝ) j q₀ q']
            exact hzq₀
          · rw [piSplitAtEquiv_symm_apply_ne (fun i : κ => (Fin (d i) → ℝ) × ℝ) i₀ q₀ q' ⟨j, hj⟩]
            exact hq' ⟨j, hj⟩
        · rintro ⟨z, hzZ, hq⟩
          have hzq₀ : q₀ ∈ repSet (μ i₀) (S i₀) (z i₀) := by
            have h0 := hq i₀
            rwa [piSplitAtEquiv_symm_apply_self (fun i : κ => (Fin (d i) → ℝ) × ℝ) i₀ q₀ q'] at h0
          refine ⟨proj' z, ⟨z, ⟨hzZ, hzq₀⟩, rfl⟩, fun j => ?_⟩
          have hj := hq j.1
          rwa [piSplitAtEquiv_symm_apply_ne (fun i : κ => (Fin (d i) → ℝ) × ℝ) i₀ q₀ q' j] at hj
      calc ∑ M' ∈ Mall, (∏ j : κ', ENNReal.ofReal (p j (M' j))) *
              ∑ c' ∈ CT' M', ENNReal.ofReal (translateEnvelope (μ i₀) (fiberT M' c' : Set _))
          = ∑ M' ∈ Mall, (∏ j : κ', ENNReal.ofReal (p j (M' j))) *
              ∫⁻ q₀, ((classTuples S' M' ((Z.filter (fun z => q₀ ∈ repSet (μ i₀) (S i₀) (z i₀))).image proj')).card : ℝ≥0∞)
                ∂(factorMeasure (μ i₀) (S i₀)) :=
            Finset.sum_congr rfl fun M' hM' => by rw [hinner M' hM']
        _ = ∑ M' ∈ Mall, ∫⁻ q₀, (∏ j : κ', ENNReal.ofReal (p j (M' j))) *
              ((classTuples S' M' ((Z.filter (fun z => q₀ ∈ repSet (μ i₀) (S i₀) (z i₀))).image proj')).card : ℝ≥0∞)
              ∂(factorMeasure (μ i₀) (S i₀)) :=
            Finset.sum_congr rfl fun M' _ => (lintegral_const_mul _ (hmeas_q₀ M')).symm
        _ = ∫⁻ q₀, ∑ M' ∈ Mall, (∏ j : κ', ENNReal.ofReal (p j (M' j))) *
              ((classTuples S' M' ((Z.filter (fun z => q₀ ∈ repSet (μ i₀) (S i₀) (z i₀))).image proj')).card : ℝ≥0∞)
              ∂(factorMeasure (μ i₀) (S i₀)) := by
            rw [lintegral_finset_sum_eq _ _ _ fun M' _ => (hmeas_q₀ M').const_mul _]
        _ ≤ ∫⁻ q₀, prodRepMeasure μ' S' (repUnion μ' S'
              ((Z.filter (fun z => q₀ ∈ repSet (μ i₀) (S i₀) (z i₀))).image proj'))
              ∂(factorMeasure (μ i₀) (S i₀)) := by
            refine lintegral_mono fun q₀ => ?_
            refine expected_classTuples_le_prodRepMeasure (Fintype.card κ') rfl μ' S' Ms p
              hp_match hp_sum hp_marg _ fun z' hz' j => ?_
            obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hz'
            exact hZ z (Finset.mem_filter.mp hz).1 j.1
        _ = prodRepMeasure μ S (repUnion μ S Z) := hsplit_eq
    have hLHS_ofReal :
        ENNReal.ofReal (∑ M' ∈ Mall, prob M' * ∑ c' ∈ CT' M', translateEnvelope (μ i₀) (fiberT M' c' : Set _)) =
        ∑ M' ∈ Mall, (∏ j : κ', ENNReal.ofReal (p j (M' j))) *
          ∑ c' ∈ CT' M', ENNReal.ofReal (translateEnvelope (μ i₀) (fiberT M' c' : Set _)) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun M' hM' =>
        mul_nonneg (hprob_nn M' hM') (Finset.sum_nonneg fun c' _ => hV_nn M' c')]
      refine Finset.sum_congr rfl fun M' hM' => ?_
      rw [ENNReal.ofReal_mul (hprob_nn M' hM'),
        ENNReal.ofReal_prod_of_nonneg fun j _ => (hp_match j (M' j) (Fintype.mem_piFinset.mp hM' j)).2,
        ENNReal.ofReal_sum_of_nonneg fun c' _ => hV_nn M' c']
    rw [← hLHS_ofReal] at h_enn
    have htoReal := ENNReal.toReal_mono (measure_ne_top (prodRepMeasure μ S) _) h_enn
    rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun M' hM' =>
      mul_nonneg (hprob_nn M' hM') (Finset.sum_nonneg fun c' _ => hV_nn M' c'))] at htoReal
  -- Step B: For every `M' ∈ Mall` with `0 < prob M'`, `m(Z) ≤ ∑ c' ∈ CT' M', m(fiberT M' c')`!
  have hlight_bound : ∀ M' ∈ Mall, 0 < prob M' →
      minLights (Set.univ.pi K) (Z : Set _) ≤
        ∑ c' ∈ CT' M', minLights (K i₀) (fiberT M' c' : Set _) := by
    intro M' hM' hpos
    have hp_pos : ∀ j : κ', 0 < p j (M' j) := by
      intro j
      by_contra hle
      have h0 : p j (M' j) = 0 :=
        le_antisymm (not_lt.mp hle) (hp_match j (M' j) (Fintype.mem_piFinset.mp hM' j)).2
      have hprob0 : prob M' = 0 := Finset.prod_eq_zero (Finset.mem_univ j) h0
      linarith
    -- Every class `matchingClass (S j.1) (M' j) a` (`a ∈ S j.1`) is lit in `K j.1`!
    have hclass_lit : ∀ (j : κ') (a : Fin (d j.1) → ℝ), a ∈ S j.1 →
        IsLitSet (K j.1) (matchingClass (S j.1) (M' j) a : Set _) := by
      intro j a ha
      have hMj := (hp_match j (M' j) (Fintype.mem_piFinset.mp hM' j)).1
      by_cases hex : ∃ b ∈ S j.1, b ≠ a ∧ s(a, b) ∈ M' j
      · obtain ⟨b, hbS, hba, habM⟩ := hex
        have hcm_pos : 0 < commonMass (μ j.1) (S j.1) a b := by
          rw [← hp_marg j a ha b hbS hba.symm]
          have hle : p j (M' j) ≤ ∑ M ∈ Ms j, if s(a, b) ∈ M then p j M else 0 := by
            have hterm : p j (M' j) = if s(a, b) ∈ M' j then p j (M' j) else 0 := by simp [habM]
            rw [hterm]
            exact Finset.single_le_sum (f := fun M => if s(a, b) ∈ M then p j M else 0)
              (fun M hM => by split_ifs; exact (hp_match j M hM).2; exact le_rfl)
              (Fintype.mem_piFinset.mp hM' j)
          linarith [hp_pos j]
        have hcompat := areCompatible_of_commonMass_pos (hK j.1)
          ((hSfront j.1).trans (hK j.1).frontier_subset) (μ j.1) (hμint j.1) ha hbS hba.symm hcm_pos
        obtain ⟨_, u, hua, hub⟩ := hcompat
        refine ⟨u, fun x hx => ?_⟩
        rcases (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2 with rfl | hax
        · exact hua
        · have heq : s(a, x) = s(a, b) := by
            by_contra hne
            exact hMj.2 s(a, x) hax s(a, b) habM hne a (Sym2.mem_mk_left a x) (Sym2.mem_mk_left a b)
          have hxm : x ∈ s(a, b) := heq ▸ Sym2.mem_mk_right a x
          rcases Sym2.mem_iff.mp hxm with rfl | rfl
          · exact hua
          · exact hub
      · push Not at hex
        obtain ⟨q, hq⟩ := (hK j.1).2.2
        refine ⟨q - a, fun x hx => ?_⟩
        have hxS := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).1
        rcases (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2 with rfl | hax
        · exact illuminates_sub_of_mem_interior (fun h => (hSfront j.1 hxS).2 (h ▸ hq)) hq
        · by_cases hxa : x = a
          · subst hxa; exact illuminates_sub_of_mem_interior (fun h => (hSfront j.1 hxS).2 (h ▸ hq)) hq
          · exact (hex x hxS hxa hax).elim
    -- Partition `Z` by `c' ∈ CT' M'` and illuminate each piece using `minLights (K i₀) (fiberT M' c')` lights!
    let Zpiece (c' : ∀ j : κ', Finset (Fin (d j.1) → ℝ)) :=
      Z.filter (fun z => (fun j : κ' => matchingClass (S j.1) (M' j) (z j.1)) = c')
    have hZeq : Z = (CT' M').biUnion Zpiece := by
      ext z; simp only [Finset.mem_biUnion, Zpiece, CT', classTuples, Finset.mem_filter, Finset.mem_image]
      constructor
      · intro hzZ
        exact ⟨fun j : κ' => matchingClass (S j.1) (M' j) (z j.1),
          ⟨proj' z, ⟨z, hzZ, rfl⟩, rfl⟩, hzZ, rfl⟩
      · rintro ⟨_, _, hzZ, _⟩; exact hzZ
    have hpiece_le : ∀ c' ∈ CT' M',
        minLights (Set.univ.pi K) (Zpiece c' : Set _) ≤ minLights (K i₀) (fiberT M' c' : Set _) := by
      intro c' hc'
      obtain ⟨z', hz', hc'eq⟩ := Finset.mem_image.mp hc'
      obtain ⟨z₀, hz₀Z, rfl⟩ := Finset.mem_image.mp hz'
      have hc'lit : ∀ j : κ', ∃ u : Fin (d j.1) → ℝ, ∀ a ∈ c' j, Illuminates (K j.1) u a := by
        intro j
        rw [← hc'eq]
        exact hclass_lit j (z₀ j.1) (hZ z₀ hz₀Z j.1)
      choose u' hu' using hc'lit
      obtain ⟨U₀, hU₀card, hU₀ill⟩ := exists_minLights_attained (by simp; exact hd i₀) (hK i₀)
        ((Finset.coe_subset.mpr (hfiberT_sub M' c')).trans
          ((hSfront i₀).trans (hK i₀).frontier_subset))
      let liftU : (Fin (d i₀) → ℝ) → (∀ j : κ, Fin (d j) → ℝ) :=
        fun v j => if h : j = i₀ then h ▸ v else u' ⟨j, h⟩
      refine (minLights_le_of_illuminatesSet (U := U₀.image liftU) ?_).trans
        (Finset.card_image_le.trans hU₀card.le)
      intro z hz
      obtain ⟨hzZ, hzc'⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hz)
      have hzi₀ : z i₀ ∈ fiberT M' c' :=
        Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hzZ, hzc'⟩)
      obtain ⟨v, hvU₀, hvill⟩ := hU₀ill (z i₀) hzi₀
      refine ⟨liftU v, Finset.mem_image_of_mem _ hvU₀,
        illuminates_pi_of_forall hK (fun j => (hK j).frontier_subset (hSfront j (hZ z hzZ j))) fun j => ?_⟩
      dsimp [liftU]
      split_ifs with hj
      · subst hj; exact hvill
      · apply hu' ⟨j, hj⟩ (z j)
        rw [← hzc']
        exact mem_matchingClass_self (hZ z hzZ j)
    calc minLights (Set.univ.pi K) (Z : Set _)
        = minLights (Set.univ.pi K) (((CT' M').biUnion Zpiece : Finset _) : Set _) := by rw [← hZeq]
      _ ≤ ∑ c' ∈ CT' M', minLights (Set.univ.pi K) (Zpiece c' : Set _) :=
          minLights_biUnion_le (finrank_pi_pos hd) (IsConvexBody.pi hK) (CT' M') Zpiece
            fun c' _ z hz => fun j _ => (hK j).frontier_subset (hSfront j (hZ z (Finset.mem_filter.mp hz).1 j))
      _ ≤ ∑ c' ∈ CT' M', minLights (K i₀) (fiberT M' c' : Set _) := Finset.sum_le_sum hpiece_le
  -- Single-factor weak bound `m(T) ≤ V_{μ i₀}(T)` for all `T ⊆ S i₀`
  have hsingle_weak : ∀ T : Finset (Fin (d i₀) → ℝ), T ⊆ S i₀ →
      (minLights (K i₀) (T : Set _) : ℝ) ≤ translateEnvelope (μ i₀) (T : Set _) := fun T hTS =>
    FiniteCount.envelope_ge_minLights (by simp; exact hd i₀) (hK i₀)
      ((Finset.coe_subset.mpr hTS).trans (hSfront i₀))
      (fun u a ha b hb c hc => hSnoT i₀ u a (hTS ha) b (hTS hb) c (hTS hc))
      (μ i₀) (hμint i₀)
  -- Now deduce BOTH parts of the conclusion!
  constructor
  · -- Part 1: `m(Z) ≤ unionMass μ S Z`
    calc (minLights (Set.univ.pi K) (Z : Set _) : ℝ)
        = ∑ M' ∈ Mall, prob M' * (minLights (Set.univ.pi K) (Z : Set _) : ℝ) := by
          rw [← Finset.sum_mul, hprob_sum, one_mul]
      _ ≤ ∑ M' ∈ Mall, prob M' * ∑ c' ∈ CT' M', translateEnvelope (μ i₀) (fiberT M' c' : Set _) := by
          refine Finset.sum_le_sum fun M' hM' => ?_
          rcases eq_or_lt_of_le (hprob_nn M' hM') with h0 | hpos
          · rw [← h0]; simp
          · refine mul_le_mul_of_nonneg_left ?_ hpos.le
            calc (minLights (Set.univ.pi K) (Z : Set _) : ℝ)
                ≤ ∑ c' ∈ CT' M', (minLights (K i₀) (fiberT M' c' : Set _) : ℝ) := by
                  exact_mod_cast hlight_bound M' hM' hpos
              _ ≤ ∑ c' ∈ CT' M', translateEnvelope (μ i₀) (fiberT M' c' : Set _) :=
                  Finset.sum_le_sum fun c' _ => hsingle_weak _ (hfiberT_sub M' c')
      _ ≤ unionMass μ S Z := hexp_upper
  · -- Part 2: `x i₀ ≠ y i₀ → m(Z) + δ₀ * pairMass μ S x y ≤ unionMass μ S Z`
    intro x hxZ y hyZ hxy_i₀
    rcases eq_or_lt_of_le (pairMass_nonneg μ S x y) with hq0 | hqpos
    · rw [← hq0, mul_zero, add_zero]
      calc (minLights (Set.univ.pi K) (Z : Set _) : ℝ)
          = ∑ M' ∈ Mall, prob M' * (minLights (Set.univ.pi K) (Z : Set _) : ℝ) := by
            rw [← Finset.sum_mul, hprob_sum, one_mul]
        _ ≤ ∑ M' ∈ Mall, prob M' * ∑ c' ∈ CT' M', translateEnvelope (μ i₀) (fiberT M' c' : Set _) := by
            refine Finset.sum_le_sum fun M' hM' => ?_
            rcases eq_or_lt_of_le (hprob_nn M' hM') with h0 | hpos
            · rw [← h0]; simp
            · refine mul_le_mul_of_nonneg_left ?_ hpos.le
              calc (minLights (Set.univ.pi K) (Z : Set _) : ℝ)
                  ≤ ∑ c' ∈ CT' M', (minLights (K i₀) (fiberT M' c' : Set _) : ℝ) := by
                    exact_mod_cast hlight_bound M' hM' hpos
                _ ≤ ∑ c' ∈ CT' M', translateEnvelope (μ i₀) (fiberT M' c' : Set _) :=
                    Finset.sum_le_sum fun c' _ => hsingle_weak _ (hfiberT_sub M' c')
        _ ≤ unionMass μ S Z := hexp_upper
    · -- `pairMass μ S x y > 0`!
      have hfactor_pair : pairMass μ S x y =
          commonMass (μ i₀) (S i₀) (x i₀) (y i₀) *
            ∏ j : κ', commonMass (μ j.1) (S j.1) (x j.1) (y j.1) := by
        unfold pairMass
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
        congr 1
        refine Finset.prod_bij (fun j hj => ⟨j, (Finset.mem_erase.mp hj).1⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro _ _ _ _ h; exact congrArg Subtype.val h
        · intro j _; exact ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, rfl⟩
        · intro _ _; rfl
      have hcm_i₀_pos : 0 < commonMass (μ i₀) (S i₀) (x i₀) (y i₀) := by
        by_contra hle
        have h0 : commonMass (μ i₀) (S i₀) (x i₀) (y i₀) = 0 :=
          le_antisymm (not_lt.mp hle) (commonMass_nonneg _ _ _ _)
        rw [hfactor_pair, h0, zero_mul] at hqpos
        exact lt_irrefl 0 hqpos
      have hcompat_i₀ : AreCompatible (K i₀) (x i₀) (y i₀) :=
        areCompatible_of_commonMass_pos (hK i₀) ((hSfront i₀).trans (hK i₀).frontier_subset)
          (μ i₀) (hμint i₀) (hZ x hxZ i₀) (hZ y hyZ i₀) hxy_i₀ hcm_i₀_pos
      -- Matching event `E_xy`: `x` and `y` lie in the same class in every `j : κ'`!
      let Exy := Mall.filter (fun M' =>
        ∀ j : κ', matchingClass (S j.1) (M' j) (x j.1) = matchingClass (S j.1) (M' j) (y j.1))
      have hExy_prob : ∑ M' ∈ Exy, prob M' =
          ∏ j : κ', commonMass (μ j.1) (S j.1) (x j.1) (y j.1) := by
        have hflt : Exy = Fintype.piFinset (fun j : κ' =>
            (Ms j).filter (fun M => x j.1 = y j.1 ∨ s(x j.1, y j.1) ∈ M)) := by
          ext M'
          simp only [Exy, Mall, Finset.mem_filter, Fintype.mem_piFinset]
          constructor
          · rintro ⟨hM', hsame⟩ j
            exact ⟨hM' j, (matchingClass_eq_iff (hp_match j (M' j) (hM' j)).1
              (hZ x hxZ j.1) (hZ y hyZ j.1)).mp (hsame j)⟩
          · intro hall
            refine ⟨fun j => (hall j).1, fun j => ?_⟩
            exact (matchingClass_eq_iff (hp_match j (M' j) (hall j).1).1
              (hZ x hxZ j.1) (hZ y hyZ j.1)).mpr (hall j).2
        rw [hflt]
        dsimp [prob]
        rw [sum_piFinset_prod]
        refine Finset.prod_congr rfl fun j _ => ?_
        by_cases hxyj : x j.1 = y j.1
        · have hflt_all : (Ms j).filter (fun M => x j.1 = y j.1 ∨ s(x j.1, y j.1) ∈ M) = Ms j := by
            ext M; simp [hxyj]
          rw [hflt_all, hp_sum j, hxyj, commonMass_self_eq_one (μ j.1) (S j.1) (hZ y hyZ j.1)]
        · rw [Finset.sum_filter]
          have hcongr : ∑ M ∈ Ms j, (if x j.1 = y j.1 ∨ s(x j.1, y j.1) ∈ M then p j M else 0) =
              ∑ M ∈ Ms j, if s(x j.1, y j.1) ∈ M then p j M else 0 :=
            Finset.sum_congr rfl fun M _ => by simp [hxyj]
          rw [hcongr]
          exact hp_marg j (x j.1) (hZ x hxZ j.1) (y j.1) (hZ y hyZ j.1) hxyj
      have hExy_ge : pairMass μ S x y ≤ ∑ M' ∈ Exy, prob M' := by
        rw [hExy_prob, hfactor_pair]
        have hle1 : commonMass (μ i₀) (S i₀) (x i₀) (y i₀) ≤ 1 :=
          commonMass_le_one (μ i₀) (S i₀) (hZ x hxZ i₀) (hZ y hyZ i₀)
        have hprod_nn : 0 ≤ ∏ j : κ', commonMass (μ j.1) (S j.1) (x j.1) (y j.1) :=
          Finset.prod_nonneg fun j _ => commonMass_nonneg _ _ _ _
        nlinarith
      -- On `M' ∈ Exy` with `0 < prob M'`, gain `δ₀`!
      have hgain : ∀ M' ∈ Mall, 0 < prob M' →
          (minLights (Set.univ.pi K) (Z : Set _) : ℝ) + (if M' ∈ Exy then δ₀ else 0) ≤
            ∑ c' ∈ CT' M', translateEnvelope (μ i₀) (fiberT M' c' : Set _) := by
        intro M' hM' hpos
        by_cases hE : M' ∈ Exy
        · rw [ite_eq_left_iff.mpr fun h => (h hE).elim]
          let c₀' : ∀ j : κ', Finset (Fin (d j.1) → ℝ) :=
            fun j => matchingClass (S j.1) (M' j) (x j.1)
          have hc₀'_mem : c₀' ∈ CT' M' :=
            Finset.mem_image.mpr ⟨proj' x, Finset.mem_image_of_mem _ hxZ, rfl⟩
          have hsame : (fun j : κ' => matchingClass (S j.1) (M' j) (y j.1)) = c₀' :=
            funext fun j => ((Finset.mem_filter.mp hE).2 j).symm
          have hx_in : x i₀ ∈ fiberT M' c₀' :=
            Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hxZ, rfl⟩)
          have hy_in : y i₀ ∈ fiberT M' c₀' :=
            Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hyZ, hsame⟩)
          have hgap0 : (minLights (K i₀) (fiberT M' c₀' : Set _) : ℝ) + δ₀ ≤
              translateEnvelope (μ i₀) (fiberT M' c₀' : Set _) :=
            hδ₀ i₀ (fiberT M' c₀') (hfiberT_sub M' c₀') ⟨x i₀, hx_in, y i₀, hy_in, hcompat_i₀⟩
          have hsum_gap : (∑ c' ∈ CT' M', (minLights (K i₀) (fiberT M' c' : Set _) : ℝ)) + δ₀ ≤
              ∑ c' ∈ CT' M', translateEnvelope (μ i₀) (fiberT M' c' : Set _) := by
            rw [← Finset.add_sum_erase _ _ hc₀'_mem, ← Finset.add_sum_erase _ _ hc₀'_mem]
            have hrest : ∑ c' ∈ (CT' M').erase c₀', (minLights (K i₀) (fiberT M' c' : Set _) : ℝ) ≤
                ∑ c' ∈ (CT' M').erase c₀', translateEnvelope (μ i₀) (fiberT M' c' : Set _) :=
              Finset.sum_le_sum fun c' _ => hsingle_weak _ (hfiberT_sub M' c')
            linarith
          have hlb : (minLights (Set.univ.pi K) (Z : Set _) : ℝ) ≤
              ∑ c' ∈ CT' M', (minLights (K i₀) (fiberT M' c' : Set _) : ℝ) := by
            exact_mod_cast hlight_bound M' hM' hpos
          linarith
        · rw [ite_eq_right_iff.mpr fun h => (hE h).elim, add_zero]
          calc (minLights (Set.univ.pi K) (Z : Set _) : ℝ)
              ≤ ∑ c' ∈ CT' M', (minLights (K i₀) (fiberT M' c' : Set _) : ℝ) := by
                exact_mod_cast hlight_bound M' hM' hpos
            _ ≤ ∑ c' ∈ CT' M', translateEnvelope (μ i₀) (fiberT M' c' : Set _) :=
                Finset.sum_le_sum fun c' _ => hsingle_weak _ (hfiberT_sub M' c')
      calc (minLights (Set.univ.pi K) (Z : Set _) : ℝ) + δ₀ * pairMass μ S x y
          ≤ (minLights (Set.univ.pi K) (Z : Set _) : ℝ) + δ₀ * ∑ M' ∈ Exy, prob M' := by
            gcongr
        _ = ∑ M' ∈ Mall, prob M' *
              ((minLights (Set.univ.pi K) (Z : Set _) : ℝ) + if M' ∈ Exy then δ₀ else 0) := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hprob_sum, one_mul]
            congr 1
            have hsum_exy : ∑ M' ∈ Exy, prob M' = ∑ M' ∈ Mall, if M' ∈ Exy then prob M' else 0 := by
              rw [← Finset.sum_filter]
              congr 1; ext M'; simp [Exy]
            rw [hsum_exy, Finset.mul_sum]
            refine Finset.sum_congr rfl fun M' _ => by split_ifs <;> ring
        _ ≤ ∑ M' ∈ Mall, prob M' * ∑ c' ∈ CT' M', translateEnvelope (μ i₀) (fiberT M' c' : Set _) := by
            refine Finset.sum_le_sum fun M' hM' => ?_
            rcases eq_or_lt_of_le (hprob_nn M' hM') with h0 | hpos
            · rw [← h0]; simp
            · exact mul_le_mul_of_nonneg_left (hgain M' hM' hpos) hpos.le
        _ ≤ unionMass μ S Z := hexp_upper

/-- All-factors-matched subproduct gap: if every `j : κ` has a random matching and `Z` has a
compatible pair, then `B(Z) ≥ m(Z) + δ₀ / (Z.card.choose 2 + δ₀)`. -/
private lemma unionMass_gap_all_matched {κ : Type*} [Fintype κ] [Nonempty κ] [DecidableEq κ]
    {d : κ → ℕ} (hd : ∀ j, 1 ≤ d j)
    {K : ∀ j : κ, Set (Fin (d j) → ℝ)} (hK : ∀ j, IsConvexBody (K j))
    {S : ∀ j : κ, Finset (Fin (d j) → ℝ)}
    (hSfront : ∀ j, (S j : Set (Fin (d j) → ℝ)) ⊆ frontier (K j))
    (hSnoT : ∀ j, NoLitTriple (K j) (S j : Set (Fin (d j) → ℝ)))
    (μ : ∀ j : κ, Measure (Fin (d j) → ℝ)) [∀ j, IsProbabilityMeasure (μ j)]
    (hμint : ∀ j, μ j (interior (K j)) = 1)
    {δ₀ : ℝ} (hδ₀_pos : 0 < δ₀)
    (hδ₀ : ∀ j : κ, ∀ T : Finset (Fin (d j) → ℝ), T ⊆ S j →
      (∃ a ∈ T, ∃ b ∈ T, AreCompatible (K j) a b) →
      (minLights (K j) (T : Set _) : ℝ) + δ₀ ≤ translateEnvelope (μ j) (T : Set _))
    (hmatch : ∀ j : κ, HasRandomMatching (μ j) (S j))
    (Z : Finset (∀ j : κ, Fin (d j) → ℝ)) (hZ : ∀ z ∈ Z, ∀ j, z j ∈ S j)
    (hCompat : ∃ x ∈ Z, ∃ y ∈ Z, AreCompatible (Set.univ.pi K) x y) :
    (minLights (Set.univ.pi K) (Z : Set _) : ℝ) + δ₀ / ((Z.card.choose 2 : ℝ) + δ₀) ≤
      unionMass μ S Z := by
  obtain ⟨j_any⟩ := ‹Nonempty κ›
  have hZfront : (Z : Set _) ⊆ frontier (Set.univ.pi K) := fun z hz =>
    mem_frontier_pi_of_mem_frontier hK (fun j => (hK j).frontier_subset (hSfront j (hZ z hz j)))
      ⟨j_any, hSfront j_any (hZ z hz j_any)⟩
  have hm_save : (minLights (Set.univ.pi K) (Z : Set _) : ℝ) + 1 ≤ (Z.card : ℝ) := by
    exact_mod_cast minLights_add_one_le_card_of_compat (IsConvexBody.pi hK) hZfront hCompat
  obtain ⟨x₁, hx₁Z, y₁, hy₁Z, hxy₁⟩ := hCompat
  have hoff_ne : Z.offDiag.Nonempty :=
    ⟨(x₁, y₁), Finset.mem_offDiag.mpr ⟨hx₁Z, hy₁Z, hxy₁.1⟩⟩
  obtain ⟨⟨x₀, y₀⟩, hxy₀_mem, hxy₀_max⟩ :=
    Finset.exists_max_image Z.offDiag (fun p => pairMass μ S p.1 p.2) hoff_ne
  obtain ⟨hx₀Z, hy₀Z, hxy₀_ne⟩ := Finset.mem_offDiag.mp hxy₀_mem
  set q := pairMass μ S x₀ y₀
  have hbonf : (Z.card : ℝ) - (Z.card.choose 2 : ℝ) * q ≤ unionMass μ S Z :=
    unionMass_ge_card_sub_pairs μ S Z hZ fun x hx y hy hxy =>
      hxy₀_max (x, y) (Finset.mem_offDiag.mpr ⟨hx, hy, hxy⟩)
  have hdiff_j : ∃ j : κ, x₀ j ≠ y₀ j := by
    by_contra hall; push Not at hall
    exact hxy₀_ne (funext hall)
  obtain ⟨j₀, hj₀⟩ := hdiff_j
  have hslice := (slicing_bound hd hK hSfront hSnoT μ hμint hδ₀_pos hδ₀ j₀
    (fun j _ => hmatch j) Z hZ).2 x₀ hx₀Z y₀ hy₀Z hj₀
  have hD1 : 1 - (Z.card.choose 2 : ℝ) * q ≤ unionMass μ S Z - (minLights (Set.univ.pi K) (Z : Set _) : ℝ) := by
    linarith
  have hD2 : δ₀ * q ≤ unionMass μ S Z - (minLights (Set.univ.pi K) (Z : Set _) : ℝ) := by
    linarith
  have htr := max_tradeoff one_pos hδ₀_pos (Nat.cast_nonneg _) hD1 hD2
  rw [one_mul] at htr
  linarith

/-- Full-product `unionMass` gap with at most one exceptional matching factor `i₀`. -/
private lemma unionMass_gap_full {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {d : ι → ℕ} (hd : ∀ i, 1 ≤ d i)
    {K : ∀ i : ι, Set (Fin (d i) → ℝ)} (hK : ∀ i, IsConvexBody (K i))
    {S : ∀ i : ι, Finset (Fin (d i) → ℝ)}
    (hSfront : ∀ i, (S i : Set (Fin (d i) → ℝ)) ⊆ frontier (K i))
    (hSnoT : ∀ i, NoLitTriple (K i) (S i : Set (Fin (d i) → ℝ)))
    (μ : ∀ i : ι, Measure (Fin (d i) → ℝ)) [∀ i, IsProbabilityMeasure (μ i)]
    (hμint : ∀ i, μ i (interior (K i)) = 1)
    {δ₀ : ℝ} (hδ₀_pos : 0 < δ₀)
    (hδ₀ : ∀ i : ι, ∀ T : Finset (Fin (d i) → ℝ), T ⊆ S i →
      (∃ a ∈ T, ∃ b ∈ T, AreCompatible (K i) a b) →
      (minLights (K i) (T : Set _) : ℝ) + δ₀ ≤ translateEnvelope (μ i) (T : Set _))
    (i₀ : ι) (hmatch : ∀ i : ι, i ≠ i₀ → HasRandomMatching (μ i) (S i))
    (Y : Finset (∀ i : ι, Fin (d i) → ℝ)) (hY : ∀ y ∈ Y, ∀ i, y i ∈ S i)
    (hCompat : ∃ x ∈ Y, ∃ y ∈ Y, AreCompatible (Set.univ.pi K) x y) :
    let NY : ℝ := (Y.card.choose 2 : ℝ)
    let β : ℝ := min 1 (δ₀ / (NY + δ₀))
    let cY : ℝ := min δ₀ (β * δ₀ / (NY + δ₀))
    (minLights (Set.univ.pi K) (Y : Set _) : ℝ) + cY ≤ unionMass μ S Y := by
  intro NY β cY
  have hNY_nn : 0 ≤ NY := Nat.cast_nonneg _
  have hden_pos : 0 < NY + δ₀ := by linarith
  have hβ_pos : 0 < β := lt_min one_pos (div_pos hδ₀_pos hden_pos)
  have hβ_le1 : β ≤ 1 := min_le_left _ _
  have hcY_le_main : cY ≤ β * δ₀ / (NY + δ₀) := min_le_right _ _
  have hcY_le_β : cY ≤ β := by
    refine hcY_le_main.trans ?_
    rw [div_le_iff₀ hden_pos]
    nlinarith
  let κ' := {i : ι // i ≠ i₀}
  by_cases hκ'_empty : IsEmpty κ'
  · -- Single factor (`#ι = 1`): `x i₀ ≠ y i₀` for the compatible pair!
    have : Subsingleton ι := ⟨fun a b => by
      by_cases ha : a = i₀
      · by_cases hb : b = i₀
        · exact ha.trans hb.symm
        · exact (IsEmpty.false (⟨b, hb⟩ : κ')).elim
      · exact (IsEmpty.false (⟨a, ha⟩ : κ')).elim⟩
    obtain ⟨x, hxY, y, hyY, hxy_ne, hxy_u⟩ := hCompat
    have hxy_i₀ : x i₀ ≠ y i₀ := fun h => hxy_ne (funext fun i => by rw [Subsingleton.elim i i₀]; exact h)
    -- Direct single-factor comparison via `piUnique`!
    let : Unique ι := ⟨⟨i₀⟩, fun i => Subsingleton.elim i i₀⟩
    have : ∀ i : ι, IsFiniteMeasure (factorMeasure (μ i) (S i)) :=
      fun i => isFiniteMeasure_factorMeasure (μ i) (S i)
    let T : Finset (Fin (d i₀) → ℝ) := Y.image (fun z => z i₀)
    have hTS : T ⊆ S i₀ := fun a ha => by obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ha; exact hY z hz i₀
    have hTcompat : ∃ a ∈ T, ∃ b ∈ T, AreCompatible (K i₀) a b := by
      have hiff := (areCompatible_pi_iff hK (fun i => (hK i).frontier_subset (hSfront i (hY x hxY i)))
        (fun i => (hK i).frontier_subset (hSfront i (hY y hyY i)))).mp ⟨hxy_ne, hxy_u⟩
      exact ⟨x i₀, Finset.mem_image_of_mem _ hxY, y i₀, Finset.mem_image_of_mem _ hyY,
        (hiff.2 i₀).resolve_left hxy_i₀⟩
    have hm_le : minLights (Set.univ.pi K) (Y : Set _) ≤ minLights (K i₀) (T : Set _) := by
      obtain ⟨U₀, hU₀card, hU₀ill⟩ := exists_minLights_attained (by simp; exact hd i₀) (hK i₀)
        ((Finset.coe_subset.mpr hTS).trans ((hSfront i₀).trans (hK i₀).frontier_subset))
      let liftU : (Fin (d i₀) → ℝ) → (∀ i : ι, Fin (d i) → ℝ) := fun v i => (Subsingleton.elim i i₀) ▸ v
      refine (minLights_le_of_illuminatesSet (U := U₀.image liftU) ?_).trans
        (Finset.card_image_le.trans hU₀card.le)
      intro z hz
      obtain ⟨v, hvU₀, hvill⟩ := hU₀ill (z i₀) (Finset.mem_image_of_mem _ hz)
      refine ⟨liftU v, Finset.mem_image_of_mem _ hvU₀,
        illuminates_pi_of_forall hK (fun i => (hK i).frontier_subset (hSfront i (hY z hz i))) fun i => ?_⟩
      cases Subsingleton.elim i i₀
      simpa [liftU] using hvill
    have hB_eq : unionMass μ S Y = translateEnvelope (μ i₀) (T : Set _) := by
      let e := MeasurableEquiv.piUnique (fun i : ι => (Fin (d i) → ℝ) × ℝ)
      have hmp := measurePreserving_piUnique (fun i : ι => factorMeasure (μ i) (S i))
      have hpre : e ⁻¹' (⋃ a ∈ T, repSet (μ i₀) (S i₀) a) = repUnion μ S Y := by
        ext q
        simp only [e, MeasurableEquiv.piUnique, Set.mem_preimage, Set.mem_iUnion, repUnion, repBox,
          Set.mem_univ_pi, T, Finset.mem_image]
        constructor
        · rintro ⟨a, ⟨z, hzY, rfl⟩, haq⟩
          refine ⟨z, hzY, fun i => ?_⟩
          have h1 : i = i₀ := Subsingleton.elim i i₀
          subst h1; exact haq
        · rintro ⟨z, hzY, hzq⟩
          exact ⟨z i₀, ⟨z, hzY, rfl⟩, hzq i₀⟩
      have hm_T : MeasurableSet (⋃ a ∈ T, repSet (μ i₀) (S i₀) a) :=
        Finset.measurableSet_biUnion T fun a _ => measurableSet_repSet _ _ a
      have hmeas_eq : prodRepMeasure μ S (repUnion μ S Y) =
          factorMeasure (μ i₀) (S i₀) (⋃ a ∈ T, repSet (μ i₀) (S i₀) a) := by
        have h1 := hmp.measure_preimage hm_T.nullMeasurableSet
        rw [hpre] at h1
        rw [prodRepMeasure, h1]
        rfl
      rw [unionMass, hmeas_eq, factorMeasure_repUnion_eq_translateEnvelope (μ i₀) (S i₀) hTS]
      exact ENNReal.toReal_ofReal (by unfold translateEnvelope; exact ENNReal.toReal_nonneg)
    have hgap := hδ₀ i₀ T hTS hTcompat
    have hm_le_R : (minLights (Set.univ.pi K) (Y : Set _) : ℝ) ≤ (minLights (K i₀) (T : Set _) : ℝ) := by
      exact_mod_cast hm_le
    have hcY_le_δ₀ : cY ≤ δ₀ := min_le_left _ _
    linarith
  · -- At least two factors (`Nonempty κ'`)!
    rw [not_isEmpty_iff] at hκ'_empty
    have : Nonempty κ' := hκ'_empty
    let K' : ∀ j : κ', Set (Fin (d j.1) → ℝ) := fun j => K j.1
    let S' : ∀ j : κ', Finset (Fin (d j.1) → ℝ) := fun j => S j.1
    let μ' : ∀ j : κ', Measure (Fin (d j.1) → ℝ) := fun j => μ j.1
    let proj' : (∀ i : ι, Fin (d i) → ℝ) → (∀ j : κ', Fin (d j.1) → ℝ) := fun z j => z j.1
    let lift (a : Fin (d i₀) → ℝ) (z' : ∀ j : κ', Fin (d j.1) → ℝ) : ∀ i : ι, Fin (d i) → ℝ :=
      fun i => if h : i = i₀ then h ▸ a else z' ⟨i, h⟩
    let Yfib (a : Fin (d i₀) → ℝ) : Finset (∀ j : κ', Fin (d j.1) → ℝ) :=
      (Y.filter (fun y => y i₀ = a)).image proj'
    have hYfib_mem : ∀ a, ∀ z' ∈ Yfib a, ∀ j : κ', z' j ∈ S' j := fun a z' hz' j => by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz'
      exact hY y (Finset.mem_filter.mp hy).1 j.1
    have hYfib_card : ∀ a, (Yfib a).card = (Y.filter (fun y => y i₀ = a)).card := fun a => by
      refine Finset.card_image_of_injOn fun y₁ hy₁ y₂ hy₂ heq => ?_
      have h1 := (Finset.mem_filter.mp hy₁).2
      have h2 := (Finset.mem_filter.mp hy₂).2
      funext i
      by_cases hi : i = i₀
      · subst hi; exact h1.trans h2.symm
      · exact congrFun heq ⟨i, hi⟩
    have hYfib_card_le : ∀ a, (Yfib a).card ≤ Y.card := fun a => by
      rw [hYfib_card a]; exact Finset.card_filter_le _ _
    have hsum_card : ∑ a ∈ S i₀, (Yfib a).card = Y.card := by
      simp_rw [hYfib_card]
      have h := Finset.sum_fiberwise_of_maps_to (g := fun y => y i₀)
        (fun y hy => hY y hy i₀) (fun _ => (1 : ℕ))
      simpa using h
    -- Lighting each fiber separately bounds `m(Y) ≤ ∑ a ∈ S i₀, m'(Yfib a)`!
    have hm_fibers : minLights (Set.univ.pi K) (Y : Set _) ≤
        ∑ a ∈ S i₀, minLights (Set.univ.pi K') (Yfib a : Set _) := by
      let Ya (a : Fin (d i₀) → ℝ) := Y.filter (fun y => y i₀ = a)
      have hYeq : Y = (S i₀).biUnion Ya := by
        ext y; simp only [Finset.mem_biUnion, Ya, Finset.mem_filter]
        exact ⟨fun hy => ⟨y i₀, hY y hy i₀, hy, rfl⟩, fun ⟨_, _, hy, _⟩ => hy⟩
      have hYa_le : ∀ a ∈ S i₀, minLights (Set.univ.pi K) (Ya a : Set _) ≤
          minLights (Set.univ.pi K') (Yfib a : Set _) := by
        intro a haS
        obtain ⟨U', hU'card, hU'ill⟩ := exists_minLights_attained (finrank_pi_pos fun j : κ' => hd j.1)
          (IsConvexBody.pi fun j : κ' => hK j.1)
          (fun z' hz' j _ => (hK j.1).frontier_subset (hSfront j.1 (hYfib_mem a z' hz' j)))
        obtain ⟨p₀, hp₀⟩ := (hK i₀).2.2
        let u₀ := p₀ - a
        have hu₀ : Illuminates (K i₀) u₀ a :=
          illuminates_sub_of_mem_interior (fun h => (hSfront i₀ haS).2 (h ▸ hp₀)) hp₀
        refine (minLights_le_of_illuminatesSet (U := U'.image (lift u₀)) ?_).trans
          (Finset.card_image_le.trans hU'card.le)
        intro y hy
        obtain ⟨hyY, hyi₀⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hy)
        obtain ⟨v', hv'U', hv'ill⟩ := hU'ill (proj' y) (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hyY, hyi₀⟩))
        obtain ⟨_, s', hs'_pos, hs'_int⟩ := hv'ill
        rw [interior_pi_set Set.finite_univ] at hs'_int
        refine ⟨lift u₀ v', Finset.mem_image_of_mem _ hv'U',
          illuminates_pi_of_forall hK (fun i => (hK i).frontier_subset (hSfront i (hY y hyY i))) fun i => ?_⟩
        dsimp [lift]
        split_ifs with hi
        · subst hi; rw [hyi₀]; exact hu₀
        · have hv'_ne : v' ⟨i, hi⟩ ≠ 0 := by
            intro h0
            have hmem : y i ∈ interior (K i) := by
              have := hs'_int ⟨i, hi⟩ (Set.mem_univ _)
              simpa [proj', h0] using this
            exact (hSfront i (hY y hyY i)).2 hmem
          exact ⟨hv'_ne, s', hs'_pos, hs'_int ⟨i, hi⟩ (Set.mem_univ _)⟩
      calc minLights (Set.univ.pi K) (Y : Set _)
          = minLights (Set.univ.pi K) (((S i₀).biUnion Ya : Finset _) : Set _) := by rw [← hYeq]
        _ ≤ ∑ a ∈ S i₀, minLights (Set.univ.pi K) (Ya a : Set _) :=
            minLights_biUnion_le (finrank_pi_pos hd) (IsConvexBody.pi hK) (S i₀) Ya
              fun a _ y hy => fun i _ => (hK i).frontier_subset (hSfront i (hY y (Finset.mem_filter.mp hy).1 i))
        _ ≤ ∑ a ∈ S i₀, minLights (Set.univ.pi K') (Yfib a : Set _) := Finset.sum_le_sum hYa_le
    -- Every fiber satisfies `m'(Yfib a) ≤ unionMass' (Yfib a)`
    obtain ⟨j_any⟩ := ‹Nonempty κ'›
    have hfib_weak : ∀ a ∈ S i₀,
        (minLights (Set.univ.pi K') (Yfib a : Set _) : ℝ) ≤ unionMass μ' S' (Yfib a) := fun a _ =>
      (slicing_bound (fun j : κ' => hd j.1) (fun j : κ' => hK j.1) (fun j : κ' => hSfront j.1)
        (fun j : κ' => hSnoT j.1) μ' (fun j : κ' => hμint j.1) hδ₀_pos (fun j : κ' => hδ₀ j.1) j_any
        (fun j _ => hmatch j.1 j.2) (Yfib a) (hYfib_mem a)).1
    -- Lower bound `∑ a ∈ S i₀, unionMass' (Yfib a) ≥ m(Y) + β`!
    have hsum_fib_ge : (minLights (Set.univ.pi K) (Y : Set _) : ℝ) + β ≤
        ∑ a ∈ S i₀, unionMass μ' S' (Yfib a) := by
      by_cases hex : ∃ a ∈ S i₀, ∃ x' ∈ Yfib a, ∃ y' ∈ Yfib a, AreCompatible (Set.univ.pi K') x' y'
      · obtain ⟨a₀, ha₀S, hcomp_a₀⟩ := hex
        have hgap_a₀ := unionMass_gap_all_matched (fun j : κ' => hd j.1) (fun j : κ' => hK j.1)
          (fun j : κ' => hSfront j.1) (fun j : κ' => hSnoT j.1) μ' (fun j : κ' => hμint j.1) hδ₀_pos
          (fun j : κ' => hδ₀ j.1) (fun j : κ' => hmatch j.1 j.2) (Yfib a₀) (hYfib_mem a₀) hcomp_a₀
        have hβ_le_a₀ : β ≤ δ₀ / (((Yfib a₀).card.choose 2 : ℝ) + δ₀) := by
          refine (min_le_right _ _).trans ?_
          have hch : ((Yfib a₀).card.choose 2 : ℝ) ≤ NY := by
            dsimp only [NY]; exact_mod_cast Nat.choose_le_choose 2 (hYfib_card_le a₀)
          exact div_le_div_of_nonneg_left hδ₀_pos.le (by positivity) (by linarith)
        have hsum_strict : (∑ a ∈ S i₀, (minLights (Set.univ.pi K') (Yfib a : Set _) : ℝ)) + β ≤
            ∑ a ∈ S i₀, unionMass μ' S' (Yfib a) := by
          rw [← Finset.add_sum_erase _ _ ha₀S, ← Finset.add_sum_erase _ _ ha₀S]
          have hrest : ∑ a ∈ (S i₀).erase a₀, (minLights (Set.univ.pi K') (Yfib a : Set _) : ℝ) ≤
              ∑ a ∈ (S i₀).erase a₀, unionMass μ' S' (Yfib a) :=
            Finset.sum_le_sum fun a ha => hfib_weak a (Finset.mem_of_mem_erase ha)
          linarith
        have hm_R : (minLights (Set.univ.pi K) (Y : Set _) : ℝ) ≤
            ∑ a ∈ S i₀, (minLights (Set.univ.pi K') (Yfib a : Set _) : ℝ) := by
          exact_mod_cast hm_fibers
        linarith
      · push Not at hex
        have hfib_eq_card : ∀ a ∈ S i₀, minLights (Set.univ.pi K') (Yfib a : Set _) = (Yfib a).card := by
          intro a haS
          have hfr' : (Yfib a : Set _) ⊆ frontier (Set.univ.pi K') := fun z' hz' =>
            mem_frontier_pi_of_mem_frontier (fun j => hK j.1)
              (fun j => (hK j.1).frontier_subset (hSfront j.1 (hYfib_mem a z' hz' j)))
              ⟨j_any, hSfront j_any.1 (hYfib_mem a z' hz' j_any)⟩
          exact minLights_eq_card_of_pairwise_antipodal (finrank_pi_pos fun j : κ' => hd j.1)
            (IsConvexBody.pi fun j : κ' => hK j.1) hfr' fun x' hx' y' hy' hne =>
            (not_areCompatible_iff_areAntipodal (IsConvexBody.pi fun j : κ' => hK j.1)
              (hfr' hx') (hfr' hy') hne).mp (hex a haS x' hx' y' hy')
        have hYfr : (Y : Set _) ⊆ frontier (Set.univ.pi K) := fun y hy =>
          mem_frontier_pi_of_mem_frontier hK (fun i => (hK i).frontier_subset (hSfront i (hY y hy i)))
            ⟨i₀, hSfront i₀ (hY y hy i₀)⟩
        have hm_save : (minLights (Set.univ.pi K) (Y : Set _) : ℝ) + 1 ≤ (Y.card : ℝ) := by
          exact_mod_cast minLights_add_one_le_card_of_compat (IsConvexBody.pi hK) hYfr hCompat
        calc (minLights (Set.univ.pi K) (Y : Set _) : ℝ) + β
            ≤ (minLights (Set.univ.pi K) (Y : Set _) : ℝ) + 1 := by linarith
          _ ≤ (Y.card : ℝ) := hm_save
          _ = ∑ a ∈ S i₀, ((Yfib a).card : ℝ) := by exact_mod_cast hsum_card.symm
          _ = ∑ a ∈ S i₀, (minLights (Set.univ.pi K') (Yfib a : Set _) : ℝ) :=
              Finset.sum_congr rfl fun a ha => by rw [hfib_eq_card a ha]
          _ ≤ ∑ a ∈ S i₀, unionMass μ' S' (Yfib a) := Finset.sum_le_sum hfib_weak
    -- Relate each fiber's `repUnion` in the full space to `unionMass' (Yfib a)`!
    let Fset (a : Fin (d i₀) → ℝ) : Set (∀ i : ι, (Fin (d i) → ℝ) × ℝ) :=
      repUnion μ S (Y.filter (fun y => y i₀ = a))
    have hFset_meas : ∀ a ∈ S i₀, MeasurableSet (Fset a) := fun a _ =>
      measurableSet_repUnion μ S _
    have hFset_union : (⋃ a ∈ S i₀, Fset a) = repUnion μ S Y := by
      ext q
      simp only [Fset, repUnion, Set.mem_iUnion, Finset.mem_filter]
      constructor
      · rintro ⟨a, _, y, ⟨hyY, _⟩, hqy⟩; exact ⟨y, hyY, hqy⟩
      · rintro ⟨y, hyY, hqy⟩; exact ⟨y i₀, hY y hyY i₀, y, ⟨hyY, rfl⟩, hqy⟩
    have hFset_val : ∀ a ∈ S i₀, (prodRepMeasure μ S (Fset a)).toReal = unionMass μ' S' (Yfib a) := by
      intro a haS
      have : ∀ i : ι, IsFiniteMeasure (factorMeasure (μ i) (S i)) :=
        fun i => isFiniteMeasure_factorMeasure (μ i) (S i)
      have : IsFiniteMeasure (prodRepMeasure μ' S') := isFiniteMeasure_prodRepMeasure μ' S'
      let e := piSplitAtEquiv (fun i : ι => (Fin (d i) → ℝ) × ℝ) i₀
      have hmp := measurePreserving_piSplitAt (fun i : ι => factorMeasure (μ i) (S i)) i₀
      have hpre : e ⁻¹' (repSet (μ i₀) (S i₀) a ×ˢ repUnion μ' S' (Yfib a)) = Fset a := by
        ext q
        simp only [e, piSplitAtEquiv_apply, Set.mem_preimage, Set.mem_prod, Fset, repUnion, repBox,
          Set.mem_iUnion, Set.mem_univ_pi, Yfib, Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨hqa, z', ⟨y, ⟨hyY, hyi₀⟩, rfl⟩, hqz'⟩
          refine ⟨y, ⟨hyY, hyi₀⟩, fun i => ?_⟩
          by_cases hi : i = i₀
          · subst hi; rw [hyi₀]; exact hqa
          · exact hqz' ⟨i, hi⟩
        · rintro ⟨y, ⟨hyY, hyi₀⟩, hqy⟩
          exact ⟨hyi₀ ▸ hqy i₀, proj' y, ⟨y, ⟨hyY, hyi₀⟩, rfl⟩, fun j => hqy j.1⟩
      have hprod_m : MeasurableSet (repSet (μ i₀) (S i₀) a ×ˢ repUnion μ' S' (Yfib a)) :=
        (measurableSet_repSet (μ i₀) (S i₀) a).prod (measurableSet_repUnion μ' S' (Yfib a))
      have hm_eq := hmp.measure_preimage hprod_m.nullMeasurableSet
      rw [hpre, Measure.prod_prod, factorMeasure_repSet (μ i₀) (S i₀) haS, one_mul] at hm_eq
      unfold prodRepMeasure unionMass
      rw [hm_eq]
      rfl
    -- Apply Bonferroni to `{Fset a | a ∈ S i₀}`!
    have := isFiniteMeasure_prodRepMeasure μ S
    have hbonf := bonferroni_finset (prodRepMeasure μ S) (S i₀) Fset hFset_meas
    rw [hFset_union, Finset.sum_congr rfl hFset_val] at hbonf
    let Cross := Y.offDiag.filter (fun p => p.1 i₀ ≠ p.2 i₀)
    have hcross_bound :
        ∑ a ∈ S i₀, ∑ b ∈ (S i₀).erase a, (prodRepMeasure μ S (Fset a ∩ Fset b)).toReal ≤
          ∑ p ∈ Cross, pairMass μ S p.1 p.2 := by
      have hpair_le : ∀ a ∈ S i₀, ∀ b ∈ (S i₀).erase a,
          (prodRepMeasure μ S (Fset a ∩ Fset b)).toReal ≤
            ∑ x ∈ Y.filter (fun y => y i₀ = a), ∑ y ∈ Y.filter (fun y => y i₀ = b), pairMass μ S x y := by
        intro a _ b _
        have hinter_eq : Fset a ∩ Fset b =
            ⋃ p ∈ (Y.filter (fun y => y i₀ = a)) ×ˢ (Y.filter (fun y => y i₀ = b)),
              (repBox μ S p.1 ∩ repBox μ S p.2) := by
          ext q
          simp only [Fset, repUnion, Set.mem_inter_iff, Set.mem_iUnion, Finset.mem_product, exists_prop]
          constructor
          · rintro ⟨⟨x, hx, hqx⟩, ⟨y, hy, hqy⟩⟩
            exact ⟨(x, y), ⟨hx, hy⟩, hqx, hqy⟩
          · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, hqx, hqy⟩
            exact ⟨⟨x, hx, hqx⟩, ⟨y, hy, hqy⟩⟩
        rw [hinter_eq]
        have hle_enn := measure_biUnion_finset_le (μ := prodRepMeasure μ S)
          ((Y.filter (fun y => y i₀ = a)) ×ˢ (Y.filter (fun y => y i₀ = b)))
          (fun p => repBox μ S p.1 ∩ repBox μ S p.2)
        have hfin : ∑ p ∈ (Y.filter (fun y => y i₀ = a)) ×ˢ (Y.filter (fun y => y i₀ = b)),
            prodRepMeasure μ S (repBox μ S p.1 ∩ repBox μ S p.2) ≠ ⊤ :=
          ne_of_lt (ENNReal.sum_lt_top.mpr fun p _ => measure_lt_top _ _)
        calc (prodRepMeasure μ S (⋃ p ∈ (Y.filter (fun y => y i₀ = a)) ×ˢ (Y.filter (fun y => y i₀ = b)),
                (repBox μ S p.1 ∩ repBox μ S p.2))).toReal
            ≤ (∑ p ∈ (Y.filter (fun y => y i₀ = a)) ×ˢ (Y.filter (fun y => y i₀ = b)),
                prodRepMeasure μ S (repBox μ S p.1 ∩ repBox μ S p.2)).toReal :=
              ENNReal.toReal_mono hfin hle_enn
          _ = ∑ p ∈ (Y.filter (fun y => y i₀ = a)) ×ˢ (Y.filter (fun y => y i₀ = b)),
                (prodRepMeasure μ S (repBox μ S p.1 ∩ repBox μ S p.2)).toReal :=
              ENNReal.toReal_sum fun p _ => measure_ne_top _ _
          _ = ∑ p ∈ (Y.filter (fun y => y i₀ = a)) ×ˢ (Y.filter (fun y => y i₀ = b)), pairMass μ S p.1 p.2 := by
              refine Finset.sum_congr rfl fun p hp => ?_
              obtain ⟨hx, hy⟩ := Finset.mem_product.mp hp
              rw [prodRepMeasure_repBox_inter μ S (hY p.1 (Finset.mem_filter.mp hx).1)
                (hY p.2 (Finset.mem_filter.mp hy).1), ENNReal.toReal_ofReal (pairMass_nonneg _ _ _ _)]
          _ = ∑ x ∈ Y.filter (fun y => y i₀ = a), ∑ y ∈ Y.filter (fun y => y i₀ = b), pairMass μ S x y :=
              Finset.sum_product _ _ _
      calc ∑ a ∈ S i₀, ∑ b ∈ (S i₀).erase a, (prodRepMeasure μ S (Fset a ∩ Fset b)).toReal
          ≤ ∑ a ∈ S i₀, ∑ b ∈ (S i₀).erase a,
              ∑ x ∈ Y.filter (fun y => y i₀ = a), ∑ y ∈ Y.filter (fun y => y i₀ = b), pairMass μ S x y :=
            Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => hpair_le a ha b hb
        _ = ∑ p ∈ Cross, pairMass μ S p.1 p.2 := by
            -- Fiberwise partition of `Cross` by `(p.1 i₀, p.2 i₀) ∈ (S i₀).offDiag`!
            have hmaps : ∀ p ∈ Cross, (p.1 i₀, p.2 i₀) ∈ (S i₀).offDiag := fun p hp => by
              obtain ⟨hoff, hdiff⟩ := Finset.mem_filter.mp hp
              obtain ⟨h1, h2, _⟩ := Finset.mem_offDiag.mp hoff
              exact Finset.mem_offDiag.mpr ⟨hY p.1 h1 i₀, hY p.2 h2 i₀, hdiff⟩
            rw [← Finset.sum_fiberwise_of_maps_to hmaps]
            have hoff_eq : ∑ ab ∈ (S i₀).offDiag,
                ∑ p ∈ Cross.filter (fun p => (p.1 i₀, p.2 i₀) = ab), pairMass μ S p.1 p.2 =
                ∑ a ∈ S i₀, ∑ b ∈ (S i₀).erase a,
                  ∑ p ∈ Cross.filter (fun p => (p.1 i₀, p.2 i₀) = (a, b)), pairMass μ S p.1 p.2 := by
              rw [show (S i₀).offDiag = ((S i₀) ×ˢ (S i₀)).filter (fun ab => ab.1 ≠ ab.2) from by
                ext ⟨a, b⟩; simp only [Finset.mem_offDiag, Finset.mem_filter, Finset.mem_product]; tauto]
              rw [Finset.sum_filter, Finset.sum_product]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [← Finset.sum_filter]
              refine Finset.sum_congr ?_ fun _ _ => rfl
              ext b; simp only [Finset.mem_erase, Finset.mem_filter]; tauto
            rw [hoff_eq]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b hb => ?_
            have hba : b ≠ a := (Finset.mem_erase.mp hb).1
            rw [← Finset.sum_product']
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext ⟨x, y⟩
            simp only [Cross, Finset.mem_product, Finset.mem_filter, Finset.mem_offDiag, Prod.mk.injEq]
            constructor
            · rintro ⟨⟨hxY, hxa⟩, ⟨hyY, hyb⟩⟩
              refine ⟨⟨⟨hxY, hyY, fun h => hba (hyb.symm.trans (by rw [h] at hxa; exact hxa))⟩,
                by rw [hxa, hyb]; exact hba.symm⟩, hxa, hyb⟩
            · rintro ⟨⟨⟨hxY, hyY, _⟩, _⟩, hxa, hyb⟩
              exact ⟨⟨hxY, hxa⟩, ⟨hyY, hyb⟩⟩
    have hcomb_bonf : (minLights (Set.univ.pi K) (Y : Set _) : ℝ) + β ≤
        unionMass μ S Y + (1 / 2 : ℝ) * ∑ p ∈ Cross, pairMass μ S p.1 p.2 := by
      have h1 : (minLights (Set.univ.pi K) (Y : Set _) : ℝ) + β ≤
          (prodRepMeasure μ S (repUnion μ S Y)).toReal +
            (1 / 2 : ℝ) * ∑ a ∈ S i₀, ∑ b ∈ (S i₀).erase a, (prodRepMeasure μ S (Fset a ∩ Fset b)).toReal :=
        hsum_fib_ge.trans hbonf
      unfold unionMass
      linarith
    by_cases hCross : Cross.Nonempty
    · obtain ⟨⟨x₀, y₀⟩, hxy₀_mem, hxy₀_max⟩ :=
        Finset.exists_max_image Cross (fun p => pairMass μ S p.1 p.2) hCross
      obtain ⟨hxy₀_off, hxy₀_i₀⟩ := Finset.mem_filter.mp hxy₀_mem
      obtain ⟨hx₀Y, hy₀Y, _⟩ := Finset.mem_offDiag.mp hxy₀_off
      set q := pairMass μ S x₀ y₀
      have hCross_card : (Cross.card : ℝ) ≤ 2 * NY := by
        have h1 : Cross.card ≤ Y.offDiag.card := Finset.card_filter_le _ _
        have h2 : Y.offDiag.card = 2 * Y.card.choose 2 := by
          rw [Finset.offDiag_card, Nat.choose_two_right,
            Nat.mul_div_cancel' (Nat.even_mul_pred_self Y.card).two_dvd]
          cases Y.card with
          | zero => simp
          | succ n => simp [Nat.mul_succ]
        dsimp only [NY]
        exact_mod_cast (h1.trans_eq h2)
      have hsum_cross_le : (1 / 2 : ℝ) * ∑ p ∈ Cross, pairMass μ S p.1 p.2 ≤ NY * q := by
        have hq_nn : 0 ≤ q := pairMass_nonneg μ S x₀ y₀
        have h1 : ∑ p ∈ Cross, pairMass μ S p.1 p.2 ≤ (2 * NY) * q :=
          calc ∑ p ∈ Cross, pairMass μ S p.1 p.2
              ≤ ∑ _p ∈ Cross, q := Finset.sum_le_sum fun p hp => hxy₀_max p hp
            _ = (Cross.card : ℝ) * q := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (2 * NY) * q := mul_le_mul_of_nonneg_right hCross_card hq_nn
        have h2 : (2 * NY) * q = 2 * (NY * q) := by ring
        linarith
      have hD1 : β - NY * q ≤ unionMass μ S Y - (minLights (Set.univ.pi K) (Y : Set _) : ℝ) := by
        linarith
      have hslice := (slicing_bound hd hK hSfront hSnoT μ hμint hδ₀_pos hδ₀ i₀ hmatch Y hY).2
        x₀ hx₀Y y₀ hy₀Y hxy₀_i₀
      have hD2 : δ₀ * q ≤ unionMass μ S Y - (minLights (Set.univ.pi K) (Y : Set _) : ℝ) := by
        linarith
      have htr := max_tradeoff hβ_pos hδ₀_pos hNY_nn hD1 hD2
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hCross
      rw [hCross, Finset.sum_empty] at hcomb_bonf
      linarith

/-! ### Section 7: Nested-Box Equality `B(Y) = translateEnvelope (Measure.pi μ) Y` -/

/-- Dependent measurable equivalence `(∀ i, α i × β i) ≃ᵐ (∀ i, α i) × (∀ i, β i)`. -/
private def piProdEquiv {ι : Type*} {α β : ι → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)] :
    (∀ i, α i × β i) ≃ᵐ (∀ i, α i) × (∀ i, β i) where
  toFun f := (fun i => (f i).1, fun i => (f i).2)
  invFun p i := (p.1 i, p.2 i)
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun :=
    (measurable_pi_iff.mpr fun i => measurable_fst.comp (measurable_pi_apply i)).prodMk
      (measurable_pi_iff.mpr fun i => measurable_snd.comp (measurable_pi_apply i))
  measurable_invFun :=
    measurable_pi_iff.mpr fun i =>
      ((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd)

private lemma measure_pi_ext_scale {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i : ι, Measure (α i)) [∀ i, IsFiniteMeasure (μ i)]
    (c : ℝ≥0∞) (hc : c ≠ ⊤) (M : Measure (∀ i : ι, α i))
    (hrect : ∀ s : ∀ i : ι, Set (α i), (∀ i, MeasurableSet (s i)) →
      M (Set.univ.pi s) = c * ∏ i, μ i (s i)) :
    M = c • Measure.pi μ := by
  by_cases hc0 : c = 0
  · subst hc0
    rw [zero_smul]
    ext s _
    have huniv : M Set.univ = 0 := by
      have h := hrect (fun _ => Set.univ) (fun _ => MeasurableSet.univ)
      simpa using h
    exact le_antisymm ((measure_mono (Set.subset_univ s)).trans huniv.le) bot_le
  · have hinv : Measure.pi μ = c⁻¹ • M := by
      refine Measure.pi_eq fun s hs => ?_
      rw [smul_apply, smul_eq_mul, hrect s hs, ← mul_assoc,
        ENNReal.inv_mul_cancel hc0 hc, one_mul]
    rw [hinv, smul_smul, ENNReal.mul_inv_cancel hc0 hc, one_smul]

private lemma measurePreserving_piProdEquiv {ι : Type*} [Fintype ι]
    {α β : ι → Type*} [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)]
    (μ₁ : ∀ i : ι, Measure (α i)) [∀ i, IsFiniteMeasure (μ₁ i)]
    (μ₂ : ∀ i : ι, Measure (β i)) [∀ i, IsFiniteMeasure (μ₂ i)] :
    MeasurePreserving (piProdEquiv (α := α) (β := β))
      (Measure.pi (fun i => (μ₁ i).prod (μ₂ i)))
      ((Measure.pi μ₁).prod (Measure.pi μ₂)) := by
  refine ⟨piProdEquiv.measurable, ?_⟩
  let ν := Measure.map piProdEquiv (Measure.pi (fun i => (μ₁ i).prod (μ₂ i)))
  change ν = (Measure.pi μ₁).prod (Measure.pi μ₂)
  symm
  refine Measure.prod_eq fun A B hAm hBm => ?_
  -- Step 1: For any measurable rectangle `A = univ.pi a`, show `ν (univ.pi a ×ˢ B) = (pi μ₁ (univ.pi a)) * (pi μ₂ B)`.
  have hstep1 : ∀ (a : ∀ i : ι, Set (α i)), (∀ i, MeasurableSet (a i)) →
      ν (Set.univ.pi a ×ˢ B) = Measure.pi μ₁ (Set.univ.pi a) * Measure.pi μ₂ B := by
    intro a ha
    let M : Measure (∀ i, β i) :=
      (ν.restrict (Set.univ.pi a ×ˢ Set.univ)).map Prod.snd
    have hM_eq : ∀ s : Set (∀ i, β i), MeasurableSet s → M s = ν (Set.univ.pi a ×ˢ s) := by
      intro s hs
      rw [Measure.map_apply measurable_snd hs,
        Measure.restrict_apply (hs.preimage measurable_snd)]
      congr 1; ext ⟨x, y⟩; simp [and_comm]
    have hM_pi : M = Measure.pi μ₁ (Set.univ.pi a) • Measure.pi μ₂ := by
      refine measure_pi_ext_scale μ₂ (Measure.pi μ₁ (Set.univ.pi a)) (measure_ne_top _ _) M fun b hb => ?_
      rw [hM_eq (Set.univ.pi b) (MeasurableSet.univ_pi hb)]
      dsimp [ν]
      rw [Measure.map_apply piProdEquiv.measurable ((MeasurableSet.univ_pi ha).prod (MeasurableSet.univ_pi hb))]
      have hpre : piProdEquiv ⁻¹' (Set.univ.pi a ×ˢ Set.univ.pi b) = Set.univ.pi (fun i => a i ×ˢ b i) := by
        ext f; simp [piProdEquiv, forall_and]
      rw [hpre, Measure.pi_pi]
      simp_rw [Measure.prod_prod]
      rw [Finset.prod_mul_distrib, Measure.pi_pi]
    have h := congrArg (fun m : Measure _ => m B) hM_pi
    rw [hM_eq B hBm, smul_apply, smul_eq_mul] at h
    exact h
  -- Step 2: Fix measurable `B`, vary `A`!
  let N : Measure (∀ i, α i) := (ν.restrict (Set.univ ×ˢ B)).map Prod.fst
  have hN_eq : ∀ s : Set (∀ i, α i), MeasurableSet s → N s = ν (s ×ˢ B) := by
    intro s hs
    rw [Measure.map_apply measurable_fst hs,
      Measure.restrict_apply (hs.preimage measurable_fst)]
    congr 1; ext ⟨x, y⟩; simp
  have hN_pi : N = Measure.pi μ₂ B • Measure.pi μ₁ := by
    refine measure_pi_ext_scale μ₁ (Measure.pi μ₂ B) (measure_ne_top _ _) N fun a ha => ?_
    rw [hN_eq (Set.univ.pi a) (MeasurableSet.univ_pi ha), hstep1 a ha, Measure.pi_pi, mul_comm]
  have h := congrArg (fun m : Measure _ => m A) hN_pi
  rw [hN_eq A hAm, smul_apply, smul_eq_mul, mul_comm] at h
  exact h

/-- `lintegral` of a product function over `Measure.pi` factors as the product of `lintegral`s. -/
private lemma lintegral_pi_prod :
    ∀ (n : ℕ) {κ : Type*} [Fintype κ] [DecidableEq κ] (_hcard : Fintype.card κ = n)
      {α : κ → Type*} [∀ i, MeasurableSpace (α i)]
      (μ : ∀ i : κ, Measure (α i)) [∀ i, SigmaFinite (μ i)]
      (g : ∀ i : κ, α i → ℝ≥0∞) (_hg : ∀ i, Measurable (g i)),
      ∫⁻ u, (∏ i : κ, g i (u i)) ∂(Measure.pi μ) = ∏ i : κ, ∫⁻ x, g i x ∂(μ i) := by
  intro n
  induction n with
  | zero =>
    intro κ _ _ hcard α _ μ _ g _
    have : IsEmpty κ := Fintype.card_eq_zero_iff.mp hcard
    have hprod1 : (fun u : ∀ i : κ, α i => ∏ i : κ, g i (u i)) = fun _ => 1 := by
      funext u; exact Finset.prod_eq_one fun i => (IsEmpty.false i).elim
    rw [hprod1, lintegral_one]
    have huniv : (Set.univ : Set (∀ i : κ, α i)) = Set.univ.pi (fun _ => Set.univ) := by
      ext u; simp
    rw [huniv, Measure.pi_pi, Finset.prod_eq_one fun i => (IsEmpty.false i).elim,
      Finset.prod_eq_one fun i => (IsEmpty.false i).elim]
  | succ n ih =>
    intro κ _ _ hcard α _ μ _ g hg
    have : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨j₀⟩ := ‹Nonempty κ›
    let κ' := {j : κ // j ≠ j₀}
    have hcard' : Fintype.card κ' = n := by
      have h1 : Fintype.card {j : κ // j = j₀} = 1 := Fintype.card_subtype_eq j₀
      have h2 := Fintype.card_subtype_compl (fun j : κ => j = j₀)
      change Fintype.card κ' = Fintype.card κ - Fintype.card {j : κ // j = j₀} at h2
      omega
    let e := piSplitAtEquiv α j₀
    have hmp := measurePreserving_piSplitAt μ j₀
    have hfactor_u : ∀ u : ∀ i : κ, α i,
        (∏ i : κ, g i (u i)) = g j₀ (u j₀) * ∏ j : κ', g j.1 (u j.1) := by
      intro u
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
      congr 1
      refine Finset.prod_bij (fun j hj => ⟨j, (Finset.mem_erase.mp hj).1⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro _ _ _ _ h; exact congrArg Subtype.val h
      · intro j _; exact ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, rfl⟩
      · intro _ _; rfl
    have hfactor_rhs :
        (∏ i : κ, ∫⁻ x, g i x ∂(μ i)) =
          (∫⁻ x, g j₀ x ∂(μ j₀)) * ∏ j : κ', ∫⁻ x, g j.1 x ∂(μ j.1) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
      congr 1
      refine Finset.prod_bij (fun j hj => ⟨j, (Finset.mem_erase.mp hj).1⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro _ _ _ _ h; exact congrArg Subtype.val h
      · intro j _; exact ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, rfl⟩
      · intro _ _; rfl
    let g2 : (∀ j : κ', α j.1) → ℝ≥0∞ := fun u' => ∏ j : κ', g j.1 (u' j)
    have hg2 : Measurable g2 :=
      Finset.measurable_prod _ fun j : κ' => fun _ => (hg j.1).comp (measurable_pi_apply j)
    let F : α j₀ × (∀ j : κ', α j.1) → ℝ≥0∞ := fun p => g j₀ p.1 * g2 p.2
    rw [show (∫⁻ u, ∏ i : κ, g i (u i) ∂Measure.pi μ) = ∫⁻ u, F (e u) ∂Measure.pi μ from
      lintegral_congr fun u => hfactor_u u, hmp.lintegral_comp_emb e.measurableEmbedding F]
    dsimp only [F]
    rw [lintegral_prod_mul (hg j₀).aemeasurable hg2.aemeasurable]
    rw [ih hcard' (fun j : κ' => μ j.1) (fun j : κ' => g j.1) (fun j : κ' => hg j.1), ← hfactor_rhs]

private lemma pi_withDensity {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (lam : ∀ i : ι, Measure (α i)) [∀ i, IsFiniteMeasure (lam i)]
    (f : ∀ i : ι, α i → ℝ≥0∞) (hf_m : ∀ i, Measurable (f i))
    (hf_fin : ∀ i, IsFiniteMeasure ((lam i).withDensity (f i))) :
    Measure.pi (fun i => (lam i).withDensity (f i)) =
      (Measure.pi lam).withDensity (fun u => ∏ i, f i (u i)) := by
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have hind : (Set.univ.pi s).indicator (fun u : ∀ i, α i => ∏ i, f i (u i)) =
      fun u => ∏ i, (s i).indicator (f i) (u i) := by
    funext u
    by_cases hu : u ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hu]
      exact Finset.prod_congr rfl fun i _ => (Set.indicator_of_mem (hu i (Set.mem_univ i)) _).symm
    · rw [Set.indicator_of_notMem hu]
      simp only [Set.mem_univ_pi, not_forall] at hu
      obtain ⟨i, hi⟩ := hu
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)
  rw [hind, lintegral_pi_prod (Fintype.card ι) rfl lam _ (fun i => (hf_m i).indicator (hs i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [lintegral_indicator (hs i), withDensity_apply _ (hs i)]

/-- Lifting an a.e. property on one coordinate to `Measure.pi` of finite measures. -/
private lemma ae_pi_of_ae_coord {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (lam : ∀ i : ι, Measure (α i)) [∀ i, IsFiniteMeasure (lam i)]
    (i : ι) {P : α i → Prop} (hP : ∀ᵐ x ∂(lam i), P x) :
    ∀ᵐ u ∂(Measure.pi lam), P (u i) := by
  rw [ae_iff] at hP ⊢
  have hsub : {u : ∀ j, α j | ¬ P (u i)} =
      Set.univ.pi (Function.update (fun j => (Set.univ : Set (α j))) i {x | ¬ P x}) := by
    ext u; simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]
    constructor
    · intro hu j
      by_cases hj : j = i
      · subst hj; simpa using hu
      · simp [hj]
    · intro hall
      have hi := hall i
      simpa using hi
  rw [hsub, Measure.pi_pi]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simpa using hP)

/-- Nested-box equality: when all factors except at most `j₀` satisfy
`HasEqualPosTranslateDensities`, we have `unionMass μ S Y = translateEnvelope (Measure.pi μ) Y`. -/
private lemma unionMass_eq_translateEnvelope_of_equalPos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → ℕ}
    (S : ∀ i : ι, Finset (Fin (d i) → ℝ))
    (μ : ∀ i : ι, Measure (Fin (d i) → ℝ)) [∀ i, IsProbabilityMeasure (μ i)]
    (j₀ : ι) (heqPos : ∀ i : ι, i ≠ j₀ → HasEqualPosTranslateDensities (μ i) (S i))
    (Y : Finset (∀ i : ι, Fin (d i) → ℝ)) (hY : ∀ y ∈ Y, ∀ i, y i ∈ S i) :
    unionMass μ S Y = translateEnvelope (Measure.pi μ) (Y : Set _) := by
  let lam : ∀ i : ι, Measure (Fin (d i) → ℝ) := fun i => sumTranslates (μ i) (S i)
  have : ∀ i, IsFiniteMeasure (lam i) := fun i => isFiniteMeasure_sumTranslates (μ i) (S i)
  let lamProd : Measure (∀ i : ι, Fin (d i) → ℝ) := Measure.pi lam
  let volProd : Measure (ι → ℝ) := Measure.pi (fun _ : ι => unitVol)
  -- Step 1: Express `translateEnvelope (Measure.pi μ) Y` via `lamProd` and product densities!
  have htr_prod : ∀ y ∈ Y,
      translateMeasure (Measure.pi μ) y =
        lamProd.withDensity (fun u => ∏ i : ι, ENNReal.ofReal (dens (μ i) (S i) (y i) (u i))) := by
    intro y hy
    have hmap : translateMeasure (Measure.pi μ) y =
        Measure.pi (fun i => translateMeasure (μ i) (y i)) := by
      unfold translateMeasure
      have : ∀ i, IsProbabilityMeasure (Measure.map (fun t : Fin (d i) → ℝ => t + y i) (μ i)) :=
        fun i => isProbabilityMeasure_translateMeasure (μ i) (y i)
      exact Measure.pi_map_pi fun i => (continuous_id.add continuous_const).measurable.aemeasurable
    rw [hmap]
    have hfac : (fun i => translateMeasure (μ i) (y i)) =
        fun i => (lam i).withDensity (fun u_i => ENNReal.ofReal (dens (μ i) (S i) (y i) u_i)) :=
      funext fun i => translateMeasure_eq_withDensity_dens (μ i) (S i) (hY y hy i)
    rw [hfac]
    exact pi_withDensity lam (fun i u_i => ENNReal.ofReal (dens (μ i) (S i) (y i) u_i))
      (fun i => ENNReal.measurable_ofReal.comp (measurable_dens (μ i) (S i) (y i)))
      (fun i => by
        rw [← translateMeasure_eq_withDensity_dens (μ i) (S i) (hY y hy i)]
        have := isProbabilityMeasure_translateMeasure (μ i) (y i)
        infer_instance)
  have henv := translateEnvelope_eq_lintegral_sup_of_withDensity (Measure.pi μ) Y lamProd
    (fun y u => ∏ i : ι, ENNReal.ofReal (dens (μ i) (S i) (y i) (u i)))
    (fun y _ => Finset.measurable_prod _ fun i _ =>
      (ENNReal.measurable_ofReal.comp (measurable_dens (μ i) (S i) (y i))).comp (measurable_pi_apply i))
    htr_prod
  -- Step 2: Express `prodRepMeasure μ S (repUnion μ S Y)` via `lamProd.prod volProd`!
  let e := piProdEquiv (α := fun i : ι => Fin (d i) → ℝ) (β := fun _ : ι => ℝ)
  have hmp := measurePreserving_piProdEquiv lam (fun _ : ι => unitVol)
  have hpre_m : MeasurableSet (e.symm ⁻¹' repUnion μ S Y) :=
    e.symm.measurable (measurableSet_repUnion μ S Y)
  have hrep_eq : prodRepMeasure μ S (repUnion μ S Y) =
      ∫⁻ u, volProd (⋃ y ∈ Y, Set.univ.pi (fun i => Set.Ico (0 : ℝ) (dens (μ i) (S i) (y i) (u i))))
        ∂lamProd := by
    have h1 : prodRepMeasure μ S (repUnion μ S Y) = (lamProd.prod volProd) (e.symm ⁻¹' repUnion μ S Y) := by
      rw [prodRepMeasure]
      change Measure.pi (fun i => (lam i).prod unitVol) (repUnion μ S Y) = _
      rw [← hmp.map_eq, Measure.map_apply e.measurable hpre_m]
      congr 1
    rw [h1, Measure.prod_apply hpre_m]
    refine lintegral_congr fun u => ?_
    congr 1; ext t
    simp only [Set.mem_preimage, repUnion, repBox, repSet, e, piProdEquiv,
      Set.mem_iUnion, Set.mem_univ_pi, Set.mem_ofPred_eq, Set.mem_Ico]
    rfl
  -- Step 3: Lift `HasEqualPosTranslateDensities` for all `i ≠ j₀` to `lamProd`-a.e. `u`!
  have hae_coord : ∀ i : ι, i ≠ j₀ →
      ∀ᵐ u ∂lamProd, ∀ a ∈ S i, ∀ b ∈ S i,
        0 < dens (μ i) (S i) a (u i) → 0 < dens (μ i) (S i) b (u i) →
        dens (μ i) (S i) a (u i) = dens (μ i) (S i) b (u i) := by
    intro i hi
    dsimp only [lamProd]
    refine ae_pi_of_ae_coord lam i (P := fun x => ∀ a ∈ S i, ∀ b ∈ S i,
      0 < dens (μ i) (S i) a x → 0 < dens (μ i) (S i) b x →
      dens (μ i) (S i) a x = dens (μ i) (S i) b x) ?_
    have hle1 : ∀ᵐ x ∂(lam i), ∀ a ∈ S i, (translateMeasure (μ i) a).rnDeriv (lam i) x ≤ 1 :=
      (ae_ball_iff (S i).countable_toSet).mpr fun a ha => rnDeriv_le_one_ae (μ i) (S i) ha
    filter_upwards [heqPos i hi, hle1] with x hx_eq hx_le1 a ha b hb hda hdb
    have hda' : 0 < (translateMeasure (μ i) a).rnDeriv (lam i) x := by
      have h1 : (0 : ℝ≥0∞) < ENNReal.ofReal (dens (μ i) (S i) a x) := ENNReal.ofReal_pos.mpr hda
      rw [ofReal_dens, min_eq_left (hx_le1 a ha)] at h1
      exact h1
    have hdb' : 0 < (translateMeasure (μ i) b).rnDeriv (lam i) x := by
      have h1 : (0 : ℝ≥0∞) < ENNReal.ofReal (dens (μ i) (S i) b x) := ENNReal.ofReal_pos.mpr hdb
      rw [ofReal_dens, min_eq_left (hx_le1 b hb)] at h1
      exact h1
    have heq_rn := hx_eq a ha b hb hda' hdb'
    unfold dens
    rw [heq_rn]
  have hae_all : ∀ᵐ u ∂lamProd, ∀ i : ι, i ≠ j₀ → ∀ a ∈ S i, ∀ b ∈ S i,
      0 < dens (μ i) (S i) a (u i) → 0 < dens (μ i) (S i) b (u i) →
      dens (μ i) (S i) a (u i) = dens (μ i) (S i) b (u i) := by
    rw [ae_all_iff]
    intro i
    by_cases hi : i = j₀
    · exact Filter.Eventually.of_forall fun _ h => (h hi).elim
    · exact Filter.Eventually.mono (hae_coord i hi) fun _ hu _ => hu
  -- Step 4: Pointwise nested-box equality at every such `u`!
  have hpt_ae :
      (fun u => volProd (⋃ y ∈ Y, Set.univ.pi (fun i => Set.Ico (0 : ℝ) (dens (μ i) (S i) (y i) (u i))))) =ᵐ[lamProd]
      (fun u => Y.sup (fun y => ∏ i : ι, ENNReal.ofReal (dens (μ i) (S i) (y i) (u i)))) := by
    filter_upwards [hae_all] with u hu
    let box (y : ∀ i : ι, Fin (d i) → ℝ) : Set (ι → ℝ) :=
      Set.univ.pi (fun i => Set.Ico (0 : ℝ) (dens (μ i) (S i) (y i) (u i)))
    let volY (y : ∀ i : ι, Fin (d i) → ℝ) : ℝ≥0∞ :=
      ∏ i : ι, ENNReal.ofReal (dens (μ i) (S i) (y i) (u i))
    have hvol_box : ∀ y, volProd (box y) = volY y := fun y => by
      dsimp [volProd, box, volY]
      rw [Measure.pi_pi]
      exact Finset.prod_congr rfl fun i _ =>
        unitVol_Ico (dens_nonneg (μ i) (S i) (y i) (u i)) (dens_le_one (μ i) (S i) (y i) (u i))
    let Ypos := Y.filter (fun y => ∀ i, 0 < dens (μ i) (S i) (y i) (u i))
    have hunion_pos : (⋃ y ∈ Y, box y) = ⋃ y ∈ Ypos, box y := by
      ext t; simp only [Set.mem_iUnion, Ypos, Finset.mem_filter]
      constructor
      · rintro ⟨y, hyY, ht⟩
        refine ⟨y, ⟨hyY, fun i => ?_⟩, ht⟩
        have hti := ht i (Set.mem_univ i)
        exact lt_of_le_of_lt hti.1 hti.2
      · rintro ⟨y, ⟨hyY, _⟩, ht⟩; exact ⟨y, hyY, ht⟩
    have hsup_pos : Y.sup volY = Ypos.sup volY := by
      refine le_antisymm ?_ (Finset.sup_mono (Finset.filter_subset _ _))
      refine Finset.sup_le fun y hyY => ?_
      by_cases hyP : y ∈ Ypos
      · exact Finset.le_sup (f := volY) hyP
      · have hzero : volY y = 0 := by
          simp only [Ypos, Finset.mem_filter, not_and, not_forall, not_lt] at hyP
          obtain ⟨i, hi⟩ := hyP hyY
          have h0 : dens (μ i) (S i) (y i) (u i) = 0 :=
            le_antisymm hi (dens_nonneg _ _ _ _)
          exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h0, ENNReal.ofReal_zero])
        rw [hzero]; exact bot_le
    rw [hunion_pos, hsup_pos]
    by_cases hne : Ypos.Nonempty
    · obtain ⟨y_star, hy_star, hmax⟩ :=
        Finset.exists_max_image Ypos (fun y => dens (μ j₀) (S j₀) (y j₀) (u j₀)) hne
      have hcoord_le : ∀ y ∈ Ypos, ∀ i : ι,
          dens (μ i) (S i) (y i) (u i) ≤ dens (μ i) (S i) (y_star i) (u i) := by
        intro y hy i
        by_cases hi : i = j₀
        · subst hi; exact hmax y hy
        · have heq := hu i hi (y i) (hY y (Finset.mem_filter.mp hy).1 i)
            (y_star i) (hY y_star (Finset.mem_filter.mp hy_star).1 i)
            ((Finset.mem_filter.mp hy).2 i) ((Finset.mem_filter.mp hy_star).2 i)
          exact heq.le
      have hunion_eq : (⋃ y ∈ Ypos, box y) = box y_star := by
        refine Set.Subset.antisymm ?_ (Set.subset_biUnion_of_mem hy_star)
        intro t ht
        obtain ⟨y, hy, hty⟩ := Set.mem_iUnion₂.mp ht
        intro i _
        have hti := hty i (Set.mem_univ i)
        exact ⟨hti.1, lt_of_lt_of_le hti.2 (hcoord_le y hy i)⟩
      have hsup_eq : Ypos.sup volY = volY y_star := by
        refine le_antisymm ?_ (Finset.le_sup (f := volY) hy_star)
        refine Finset.sup_le fun y hy => Finset.prod_le_prod fun i _ =>
          ENNReal.ofReal_le_ofReal (hcoord_le y hy i)
      rw [hunion_eq, hsup_eq, hvol_box]
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne]; simp
  rw [unionMass, hrep_eq, lintegral_congr_ae hpt_ae, henv]

/-! ### Section 8: Main Theorem (Corollary 16.1 / `\label{M-prod}`) -/

/-- **Corollary 16.1 (`\label{M-prod}`):** Uniform gap in finite products with at most one
exceptional factor for random matchings and at most one (possibly different) exceptional
factor for a.e. equal positive translate densities. -/
theorem corollary_15_1_proof {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {d : ι → ℕ} (hd : ∀ i, 1 ≤ d i)
    {K : ∀ i, Set (Fin (d i) → ℝ)} (hK : ∀ i, IsConvexBody (K i))
    {S : ∀ i, Finset (Fin (d i) → ℝ)} (hSne : ∀ i, (S i).Nonempty)
    (hSext : ∀ i, (S i : Set (Fin (d i) → ℝ)) ⊆ (K i).extremePoints ℝ)
    (hSnoT : ∀ i, NoLitTriple (K i) (S i : Set (Fin (d i) → ℝ)))
    {Y : Finset (∀ i, Fin (d i) → ℝ)}
    (hY : ∀ y ∈ Y, ∀ i, y i ∈ S i) :
    let Kprod : Set (∀ i, Fin (d i) → ℝ) := Set.univ.pi K
    ((∃ x ∈ Y, ∃ y ∈ Y, AreCompatible Kprod x y) →
      ∃ δ : ℝ, 0 < δ ∧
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
        translateEnvelope (Measure.pi μ) (Y : Set _) = (minLights Kprod (Y : Set _) : ℝ)) := by
  intro Kprod
  let _ := hSne
  have hSfront : ∀ i, (S i : Set (Fin (d i) → ℝ)) ⊆ frontier (K i) := fun i =>
    (hSext i).trans ((hK i).extremePoints_subset_frontier (hd i))
  have hKprod : IsConvexBody Kprod := IsConvexBody.pi hK
  obtain ⟨i_any⟩ := ‹Nonempty ι›
  have hYfront : (Y : Set _) ⊆ frontier Kprod := fun y hy =>
    mem_frontier_pi_of_mem_frontier hK (fun i => (hK i).frontier_subset (hSfront i (hY y hy i)))
      ⟨i_any, hSfront i_any (hY y hy i_any)⟩
  constructor
  · -- Part (1): Compatible pair case
    intro hCompat
    -- Step 1: Uniform single-factor gap `δ₀ > 0` across all `i : ι` and all `T ⊆ S i` with a compatible pair!
    have hfactor_gap : ∀ (i : ι) (T : Finset (Fin (d i) → ℝ)),
        T ⊆ S i → (∃ a ∈ T, ∃ b ∈ T, AreCompatible (K i) a b) →
        ∃ δ : ℝ, 0 < δ ∧ ∀ μi : Measure (Fin (d i) → ℝ),
          IsProbabilityMeasure μi → μi (interior (K i)) = 1 →
          (minLights (K i) (T : Set _) : ℝ) + δ ≤ translateEnvelope μi (T : Set _) := by
      intro i T hTS hTcomp
      have hText : (T : Set _) ⊆ (K i).extremePoints ℝ := (Finset.coe_subset.mpr hTS).trans (hSext i)
      have hTfr : (T : Set _) ⊆ frontier (K i) := (Finset.coe_subset.mpr hTS).trans (hSfront i)
      have hTnoT : NoLitTriple (K i) (T : Set _) :=
        fun u a ha b hb c hc => hSnoT i u a (hTS ha) b (hTS hb) c (hTS hc)
      have hTcomp' : ∃ a ∈ (T : Set _), ∃ b ∈ (T : Set _), AreCompatible (K i) a b := hTcomp
      exact (UniformGap.theorem_1_6_proof (hd i) (hK i) hTfr hTnoT).2.1 hText hTcomp'
    let δfun (i : ι) (T : Finset (Fin (d i) → ℝ)) : ℝ :=
      if h : T ⊆ S i ∧ ∃ a ∈ T, ∃ b ∈ T, AreCompatible (K i) a b then
        min 1 (Classical.choose (hfactor_gap i T h.1 h.2))
      else 1
    have hδfun_pos : ∀ i T, 0 < δfun i T := by
      intro i T; dsimp [δfun]; split_ifs with h
      · exact lt_min one_pos (Classical.choose_spec (hfactor_gap i T h.1 h.2)).1
      · exact one_pos
    let δ₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty fun i : ι =>
      ((S i).powerset).inf' ⟨∅, Finset.empty_mem_powerset _⟩ (δfun i)
    have hδ₀_pos : 0 < δ₀ := by
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (fun i : ι => ((S i).powerset).inf' ⟨∅, Finset.empty_mem_powerset _⟩ (δfun i))
      rw [show δ₀ = _ from hi]
      obtain ⟨T, _, hT⟩ := Finset.exists_mem_eq_inf' ⟨∅, Finset.empty_mem_powerset _⟩ (δfun i)
      rw [hT]; exact hδfun_pos i T
    have hδ₀_spec : ∀ (i : ι) (T : Finset (Fin (d i) → ℝ)),
        T ⊆ S i → (∃ a ∈ T, ∃ b ∈ T, AreCompatible (K i) a b) →
        ∀ μi : Measure (Fin (d i) → ℝ), IsProbabilityMeasure μi → μi (interior (K i)) = 1 →
        (minLights (K i) (T : Set _) : ℝ) + δ₀ ≤ translateEnvelope μi (T : Set _) := by
      intro i T hTS hTcomp μi hprob hint
      have hle : δ₀ ≤ δfun i T :=
        (Finset.inf'_le _ (Finset.mem_univ i)).trans
          (Finset.inf'_le (δfun i) (Finset.mem_powerset.mpr hTS))
      have hcond : T ⊆ S i ∧ ∃ a ∈ T, ∃ b ∈ T, AreCompatible (K i) a b := ⟨hTS, hTcomp⟩
      have hspec := (Classical.choose_spec (hfactor_gap i T hTS hTcomp)).2 μi hprob hint
      have hle2 : δfun i T ≤ Classical.choose (hfactor_gap i T hTS hTcomp) := by
        dsimp [δfun]; simp only [hcond]; exact min_le_right _ _
      linarith
    -- Step 2: Explicit positive constant `cY` depending only on `δ₀` and `Y.card`!
    let NY : ℝ := (Y.card.choose 2 : ℝ)
    let β : ℝ := min 1 (δ₀ / (NY + δ₀))
    let cY : ℝ := min δ₀ (β * δ₀ / (NY + δ₀))
    have hden_pos : 0 < NY + δ₀ := by linarith [Nat.cast_nonneg (α := ℝ) (Y.card.choose 2)]
    have hβ_pos : 0 < β := lt_min one_pos (div_pos hδ₀_pos hden_pos)
    have hcY_pos : 0 < cY := lt_min hδ₀_pos (div_pos (mul_pos hβ_pos hδ₀_pos) hden_pos)
    refine ⟨cY, hcY_pos, fun μ hμprob hμint hi₀ hj₀ => ?_⟩
    have : ∀ i, IsProbabilityMeasure (μ i) := hμprob
    obtain ⟨i₀, hi₀⟩ := hi₀
    obtain ⟨j₀, hj₀⟩ := hj₀
    have hgap := unionMass_gap_full hd hK hSfront hSnoT μ hμint hδ₀_pos
      (fun i T hTS hTc => hδ₀_spec i T hTS hTc (μ i) (hμprob i) (hμint i)) i₀ hi₀ Y hY hCompat
    have heq := unionMass_eq_translateEnvelope_of_equalPos S μ j₀ hj₀ Y hY
    rw [← heq]
    exact hgap
  · -- Part (2): Pairwise antipodal case
    intro hAnt μ hμprob hμint
    have : ∀ i, IsProbabilityMeasure (μ i) := hμprob
    have hμprod_int : (Measure.pi μ) (interior Kprod) = 1 := by
      change (Measure.pi μ) (interior (Set.univ.pi K)) = 1
      rw [interior_pi_set Set.finite_univ, Measure.pi_pi]
      exact Finset.prod_eq_one fun i _ => hμint i
    rw [translateEnvelope_eq_card_of_pairwise_antipodal hKprod (hYfront.trans hKprod.frontier_subset)
      hAnt (Measure.pi μ) hμprod_int,
      minLights_eq_card_of_pairwise_antipodal (finrank_pi_pos hd) hKprod hYfront hAnt]

/-! ### Section 9: Subset Restriction and Quantifier-Exact Corollary 16.1 (`\label{M-prod}`) -/

private lemma sumTranslates_le_of_subset {d : ℕ} (μ : Measure (Fin d → ℝ))
    {T S : Finset (Fin d → ℝ)} (hTS : T ⊆ S) :
    sumTranslates μ T ≤ sumTranslates μ S :=
  Measure.le_iff'.mpr fun s => by
    simp only [sumTranslates, finset_sum_measure_apply]
    exact Finset.sum_le_sum_of_subset hTS

private lemma rnDeriv_chain_ae {d : ℕ} (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    {T S : Finset (Fin d → ℝ)} (hTS : T ⊆ S) {a : Fin d → ℝ} (ha : a ∈ T) :
    (translateMeasure μ a).rnDeriv (sumTranslates μ S) =ᵐ[sumTranslates μ S]
      fun u => (sumTranslates μ T).rnDeriv (sumTranslates μ S) u *
        (translateMeasure μ a).rnDeriv (sumTranslates μ T) u := by
  let lamT := sumTranslates μ T
  let lamS := sumTranslates μ S
  have : IsFiniteMeasure lamT := isFiniteMeasure_sumTranslates μ T
  have : IsFiniteMeasure lamS := isFiniteMeasure_sumTranslates μ S
  have : IsProbabilityMeasure (translateMeasure μ a) := isProbabilityMeasure_translateMeasure μ a
  have hT_ac_S : lamT ≪ lamS := Measure.absolutelyContinuous_of_le (sumTranslates_le_of_subset μ hTS)
  have ha_ac_T : translateMeasure μ a ≪ lamT :=
    Measure.absolutelyContinuous_of_le (single_le_finset_sum_measure T _ ha)
  have ha_ac_S : translateMeasure μ a ≪ lamS := ha_ac_T.trans hT_ac_S
  let g := lamT.rnDeriv lamS
  let f := (translateMeasure μ a).rnDeriv lamT
  have hg_m : Measurable g := Measure.measurable_rnDeriv _ _
  have hf_m : Measurable f := Measure.measurable_rnDeriv _ _
  have hset_eq : ∀ s : Set (Fin d → ℝ), MeasurableSet s →
      ∫⁻ u in s, (translateMeasure μ a).rnDeriv lamS u ∂lamS =
        ∫⁻ u in s, (g * f) u ∂lamS := by
    intro s hs
    calc ∫⁻ u in s, (translateMeasure μ a).rnDeriv lamS u ∂lamS
        = translateMeasure μ a s := Measure.setLIntegral_rnDeriv ha_ac_S s
      _ = ∫⁻ u in s, f u ∂lamT := (Measure.setLIntegral_rnDeriv ha_ac_T s).symm
      _ = ∫⁻ u in s, f u ∂(lamS.withDensity g) := by
          rw [Measure.withDensity_rnDeriv_eq lamT lamS hT_ac_S]
      _ = ∫⁻ u in s, (g * f) u ∂lamS :=
          setLIntegral_withDensity_eq_setLIntegral_mul lamS hg_m hf_m hs
  have hle1 : (translateMeasure μ a).rnDeriv lamS ≤ᵐ[lamS] g * f :=
    ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv _ _)
      fun s hs _ => (hset_eq s hs).le
  have hle2 : g * f ≤ᵐ[lamS] (translateMeasure μ a).rnDeriv lamS :=
    ae_le_of_forall_setLIntegral_le_of_sigmaFinite (hg_m.mul hf_m)
      fun s hs _ => (hset_eq s hs).symm.le
  exact hle1.antisymm hle2

private lemma commonMass_eq_of_subset {d : ℕ} (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    {T S : Finset (Fin d → ℝ)} (hTS : T ⊆ S) {a b : Fin d → ℝ} (ha : a ∈ T) (hb : b ∈ T) :
    commonMass μ S a b = commonMass μ T a b := by
  let lamT := sumTranslates μ T
  let lamS := sumTranslates μ S
  have : IsFiniteMeasure lamT := isFiniteMeasure_sumTranslates μ T
  have : IsFiniteMeasure lamS := isFiniteMeasure_sumTranslates μ S
  have hT_ac_S : lamT ≪ lamS := Measure.absolutelyContinuous_of_le (sumTranslates_le_of_subset μ hTS)
  let g := lamT.rnDeriv lamS
  let fa := (translateMeasure μ a).rnDeriv lamT
  let fb := (translateMeasure μ b).rnDeriv lamT
  have hae : (fun u => min ((translateMeasure μ a).rnDeriv lamS u)
        ((translateMeasure μ b).rnDeriv lamS u)) =ᵐ[lamS]
      (g * fun u => min (fa u) (fb u)) := by
    filter_upwards [rnDeriv_chain_ae μ hTS ha, rnDeriv_chain_ae μ hTS hb] with u hua hub
    change min ((translateMeasure μ a).rnDeriv lamS u) ((translateMeasure μ b).rnDeriv lamS u) =
      g u * min (fa u) (fb u)
    rw [hua, hub]
    rcases le_total (fa u) (fb u) with h | h
    · rw [min_eq_left h, min_eq_left (mul_le_mul_right h (g u))]
    · rw [min_eq_right h, min_eq_right (mul_le_mul_right h (g u))]
  unfold commonMass
  dsimp only
  congr 1
  calc ∫⁻ u, min ((translateMeasure μ a).rnDeriv lamS u) ((translateMeasure μ b).rnDeriv lamS u) ∂lamS
      = ∫⁻ u, (g * fun u => min (fa u) (fb u)) u ∂lamS := lintegral_congr_ae hae
    _ = ∫⁻ u, min (fa u) (fb u) ∂(lamS.withDensity g) :=
        (lintegral_withDensity_eq_lintegral_mul lamS (Measure.measurable_rnDeriv _ _)
          ((Measure.measurable_rnDeriv _ _).min (Measure.measurable_rnDeriv _ _))).symm
    _ = ∫⁻ u, min (fa u) (fb u) ∂lamT := by
        rw [Measure.withDensity_rnDeriv_eq lamT lamS hT_ac_S]

private lemma hasRandomMatching_subset {d : ℕ} (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    {T S : Finset (Fin d → ℝ)} (hTS : T ⊆ S) (hRM : HasRandomMatching μ S) :
    HasRandomMatching μ T := by
  obtain ⟨Ms, p, hp_match, hp_sum, hp_marg⟩ := hRM
  let restr : Finset (Sym2 (Fin d → ℝ)) → Finset (Sym2 (Fin d → ℝ)) :=
    fun M => M.filter (fun e => ∀ x ∈ e, x ∈ T)
  let Ms' : Finset (Finset (Sym2 (Fin d → ℝ))) := Ms.image restr
  let p' : Finset (Sym2 (Fin d → ℝ)) → ℝ :=
    fun M' => ∑ M ∈ Ms.filter (fun M => restr M = M'), p M
  refine ⟨Ms', p', ?_, ?_, ?_⟩
  · intro M' hM'
    obtain ⟨M₀, hM₀, rfl⟩ := Finset.mem_image.mp hM'
    have hM₀_m := (hp_match M₀ hM₀).1
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro e he
      obtain ⟨heM₀, heT⟩ := Finset.mem_filter.mp he
      exact ⟨(hM₀_m.1 e heM₀).1, heT⟩
    · intro e₁ he₁ e₂ he₂ hne x hx₁ hx₂
      exact hM₀_m.2 e₁ (Finset.mem_filter.mp he₁).1 e₂ (Finset.mem_filter.mp he₂).1 hne x hx₁ hx₂
    · exact Finset.sum_nonneg fun M hM => (hp_match M (Finset.mem_filter.mp hM).1).2
  · dsimp only [Ms', p']
    rw [Finset.sum_fiberwise_of_maps_to (fun M hM => Finset.mem_image_of_mem restr hM), hp_sum]
  · intro a ha b hb hab
    have hmem_restr : ∀ M, s(a, b) ∈ restr M ↔ s(a, b) ∈ M := fun M => by
      simp only [restr, Finset.mem_filter, Sym2.mem_iff]
      exact ⟨fun h => h.1, fun h => ⟨h, fun x hx => by rcases hx with rfl | rfl <;> assumption⟩⟩
    have hrewrite :
        (∑ M' ∈ Ms', if s(a, b) ∈ M' then p' M' else 0) =
          ∑ M ∈ Ms, if s(a, b) ∈ M then p M else 0 := by
      calc (∑ M' ∈ Ms', if s(a, b) ∈ M' then p' M' else 0)
          = ∑ M' ∈ Ms', ∑ M ∈ Ms.filter (fun M => restr M = M'),
              if s(a, b) ∈ M then p M else 0 := by
            refine Finset.sum_congr rfl fun M' _ => ?_
            split_ifs with hM'
            · refine Finset.sum_congr rfl fun M hM => ?_
              have hEq := (Finset.mem_filter.mp hM).2
              have hM_in : s(a, b) ∈ M := (hmem_restr M).mp (hEq.symm ▸ hM')
              simp [hM_in]
            · symm
              refine Finset.sum_eq_zero fun M hM => ?_
              have hEq := (Finset.mem_filter.mp hM).2
              have hM_not : s(a, b) ∉ M := fun h => hM' (hEq ▸ (hmem_restr M).mpr h)
              simp [hM_not]
        _ = ∑ M ∈ Ms, if s(a, b) ∈ M then p M else 0 :=
            Finset.sum_fiberwise_of_maps_to (fun M hM => Finset.mem_image_of_mem restr hM) _
    have hmarg' : (∑ M ∈ Ms, if s(a, b) ∈ M then p M else 0) = commonMass μ S a b := by
      convert hp_marg a (hTS ha) b (hTS hb) hab
    convert hrewrite.trans (hmarg'.trans (commonMass_eq_of_subset μ hTS ha hb))

private lemma hasEqualPosTranslateDensities_subset {d : ℕ} (μ : Measure (Fin d → ℝ))
    [IsProbabilityMeasure μ] {T S : Finset (Fin d → ℝ)} (hTS : T ⊆ S)
    (hEqS : HasEqualPosTranslateDensities μ S) :
    HasEqualPosTranslateDensities μ T := by
  let lamT := sumTranslates μ T
  let lamS := sumTranslates μ S
  have : IsFiniteMeasure lamT := isFiniteMeasure_sumTranslates μ T
  have : IsFiniteMeasure lamS := isFiniteMeasure_sumTranslates μ S
  have hT_ac_S : lamT ≪ lamS := Measure.absolutelyContinuous_of_le (sumTranslates_le_of_subset μ hTS)
  let g := lamT.rnDeriv lamS
  have hg_pos : ∀ᵐ u ∂lamT, 0 < g u := by
    rw [ae_iff]
    have hset : {u | ¬ 0 < g u} = {u | g u = 0} := by ext u; simp [pos_iff_ne_zero]
    rw [hset]
    have hm : MeasurableSet {u | g u = 0} :=
      measurableSet_eq_fun (Measure.measurable_rnDeriv _ _) measurable_const
    rw [← Measure.withDensity_rnDeriv_eq lamT lamS hT_ac_S, withDensity_apply _ hm]
    have hzero : ∫⁻ u in {u | g u = 0}, g u ∂lamS = ∫⁻ _u in {u | g u = 0}, (0 : ℝ≥0∞) ∂lamS :=
      setLIntegral_congr_fun hm fun u hu => hu
    rw [hzero, lintegral_zero]
  have hg_lt_top : ∀ᵐ u ∂lamT, g u < ⊤ :=
    hT_ac_S (Measure.rnDeriv_lt_top lamT lamS)
  have hchain_T : ∀ᵐ u ∂lamT, ∀ a ∈ T,
      (translateMeasure μ a).rnDeriv lamS u = g u * (translateMeasure μ a).rnDeriv lamT u :=
    (ae_ball_iff T.countable_toSet).mpr fun a ha => hT_ac_S (rnDeriv_chain_ae μ hTS ha)
  have hEq_T : ∀ᵐ u ∂lamT, ∀ a ∈ S, ∀ b ∈ S,
      0 < (translateMeasure μ a).rnDeriv lamS u →
      0 < (translateMeasure μ b).rnDeriv lamS u →
      (translateMeasure μ a).rnDeriv lamS u = (translateMeasure μ b).rnDeriv lamS u :=
    hT_ac_S hEqS
  change ∀ᵐ u ∂lamT, ∀ a ∈ T, ∀ b ∈ T,
    0 < (translateMeasure μ a).rnDeriv lamT u →
    0 < (translateMeasure μ b).rnDeriv lamT u →
    (translateMeasure μ a).rnDeriv lamT u = (translateMeasure μ b).rnDeriv lamT u
  filter_upwards [hg_pos, hg_lt_top, hchain_T, hEq_T] with u hgp hgt hch heq a ha b hb hfa hfb
  have hfaS : 0 < (translateMeasure μ a).rnDeriv lamS u := by
    rw [hch a ha]; exact ENNReal.mul_pos hgp.ne' hfa.ne'
  have hfbS : 0 < (translateMeasure μ b).rnDeriv lamS u := by
    rw [hch b hb]; exact ENNReal.mul_pos hgp.ne' hfb.ne'
  have heqS := heq a (hTS ha) b (hTS hb) hfaS hfbS
  rw [hch a ha, hch b hb] at heqS
  exact (ENNReal.mul_right_inj hgp.ne' hgt.ne).mp heqS

/-- **Corollary 16.1 (`\label{M-prod}`), quantifier-exact:** the uniform positive constant
`δ > 0` depends ONLY on `K` and `Y` (not on the ambient factor sets `S_i`, measures `μ_i`,
or exceptional indices `i₀, j₀`). -/
theorem corollary_16_1_proof {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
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
        translateEnvelope (Measure.pi μ) (Y : Set _) = (minLights Kprod (Y : Set _) : ℝ)) := by
  intro Kprod
  have hKprod : IsConvexBody Kprod := IsConvexBody.pi hK
  obtain ⟨i_any⟩ := ‹Nonempty ι›
  have hYfront : (Y : Set _) ⊆ frontier Kprod := fun y hy =>
    mem_frontier_pi_of_mem_frontier hK
      (fun i => (hK i).frontier_subset ((hK i).extremePoints_subset_frontier (hd i) (hYext y hy i)))
      ⟨i_any, (hK i_any).extremePoints_subset_frontier (hd i_any) (hYext y hy i_any)⟩
  constructor
  · intro hCompat
    have ⟨x₀, hx₀Y, _, _, _⟩ := hCompat
    let Sproj : ∀ i, Finset (Fin (d i) → ℝ) := fun i => Y.image (fun y => y i)
    have hSproj_ne : ∀ i, (Sproj i).Nonempty := fun i =>
      ⟨x₀ i, Finset.mem_image_of_mem _ hx₀Y⟩
    have hSproj_ext : ∀ i, (Sproj i : Set (Fin (d i) → ℝ)) ⊆ (K i).extremePoints ℝ := by
      intro i a ha
      obtain ⟨y, hyY, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
      exact hYext y hyY i
    have hYproj : ∀ y ∈ Y, ∀ i, y i ∈ Sproj i := fun y hy i =>
      Finset.mem_image_of_mem _ hy
    obtain ⟨δ, hδ_pos, hgap⟩ :=
      (corollary_15_1_proof hd hK hSproj_ne hSproj_ext hYnoT hYproj).1 hCompat
    refine ⟨δ, hδ_pos, fun S _ _ _ hYS μ hμprob hμint ⟨i₀, hi₀⟩ ⟨j₀, hj₀⟩ => ?_⟩
    have : ∀ i, IsProbabilityMeasure (μ i) := hμprob
    have hsub : ∀ i, Sproj i ⊆ S i := fun i a ha => by
      obtain ⟨y, hyY, rfl⟩ := Finset.mem_image.mp ha
      exact hYS y hyY i
    exact hgap μ hμprob hμint
      ⟨i₀, fun i hi => hasRandomMatching_subset (μ i) (hsub i) (hi₀ i hi)⟩
      ⟨j₀, fun i hi => hasEqualPosTranslateDensities_subset (μ i) (hsub i) (hj₀ i hi)⟩
  · intro hAnt μ hμprob hμint
    have : ∀ i, IsProbabilityMeasure (μ i) := hμprob
    have hμprod_int : (Measure.pi μ) (interior Kprod) = 1 := by
      change (Measure.pi μ) (interior (Set.univ.pi K)) = 1
      rw [interior_pi_set Set.finite_univ, Measure.pi_pi]
      exact Finset.prod_eq_one fun i _ => hμint i
    rw [translateEnvelope_eq_card_of_pairwise_antipodal hKprod (hYfront.trans hKprod.frontier_subset)
      hAnt (Measure.pi μ) hμprod_int,
      minLights_eq_card_of_pairwise_antipodal (finrank_pi_pos hd) hKprod hYfront hAnt]

end HadwigerNoTriple.ProductGap
