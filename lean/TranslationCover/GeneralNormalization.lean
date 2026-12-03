import TranslationCover.MinimumWidth
import TranslationCover.SectionRepresentation
import TranslationCover.EndDisk
import TranslationCover.MainStatement

/-!
# Normalizing an arbitrary convex translation cover

The minimum-width direction gives a containing strip. Its difference disk
provides a horizontal chord joining the two support lines. A rigid motion
places that chord on the horizontal axis, after which the actual extremal
sections give continuous nonnegative concave functions.
-/

noncomputable section

open Set Metric Filter Topology
open scoped InnerProductSpace Pointwise

namespace TranslationCover

theorem Congruent.refl (K : Set Plane) : Congruent K K := by
  refine ⟨LinearIsometryEquiv.refl ℝ Plane, 0, ?_⟩
  simp

theorem Congruent.symm {K H : Set Plane} (h : Congruent K H) : Congruent H K := by
  obtain ⟨e, t, rfl⟩ := h
  refine ⟨e.symm, -(e.symm t), ?_⟩
  ext p
  constructor
  · intro hp
    exact ⟨e p + t, ⟨p, hp, rfl⟩, by simp⟩
  · rintro ⟨q, ⟨r, hr, rfl⟩, he⟩
    have hrp : r = p := by simpa using he
    exact hrp ▸ hr

theorem Congruent.trans {K H J : Set Plane} (hKH : Congruent K H)
    (hHJ : Congruent H J) : Congruent K J := by
  obtain ⟨e, t, hK⟩ := hKH
  obtain ⟨f, s, hH⟩ := hHJ
  refine ⟨f.trans e, e s + t, ?_⟩
  rw [hK, hH, Set.image_image]
  congr 1
  funext p
  simp [add_assoc]

theorem Congruent.area_eq {K H : Set Plane} (h : Congruent K H) : area K = area H := by
  obtain ⟨e, t, rfl⟩ := h
  have he : (fun p => e p + t) '' H = (fun p => p + t) '' (e '' H) :=
    (Set.image_image (fun p : Plane => p + t) (fun p : Plane => e p) H).symm
  rw [he, area_translate, area_linearIsometryEquiv]

theorem difference_disk_linearIsometryEquiv {K : Set Plane} {L : ℝ}
    (hd : closedBall (0 : Plane) L ⊆ K - K) (e : Plane ≃ₗᵢ[ℝ] Plane) :
    closedBall (0 : Plane) L ⊆ (e '' K) - (e '' K) := by
  intro z hz
  have hez : e.symm z ∈ closedBall (0 : Plane) L := by
    simpa only [mem_closedBall, dist_zero_right, e.symm.norm_map] using hz
  obtain ⟨p, hp, q, hq, he⟩ := Set.mem_sub.mp (hd hez)
  refine Set.mem_sub.mpr ⟨e p, ⟨p, hp, rfl⟩, e q, ⟨q, hq, rfl⟩, ?_⟩
  rw [← map_sub, he]
  exact e.apply_symm_apply z

theorem difference_disk_translate {K : Set Plane} {L : ℝ}
    (hd : closedBall (0 : Plane) L ⊆ K - K) (t : Plane) :
    closedBall (0 : Plane) L ⊆ ((fun p => p + t) '' K) - ((fun p => p + t) '' K) := by
  intro z hz
  obtain ⟨p, hp, q, hq, he⟩ := Set.mem_sub.mp (hd hz)
  refine Set.mem_sub.mpr ⟨p + t, ⟨p, hp, rfl⟩, q + t, ⟨q, hq, rfl⟩, ?_⟩
  simpa only [add_sub_add_right_eq_sub] using he

theorem horizontal_segment_of_endpoints {K : Set Plane} (hK : Convex ℝ K)
    {L : ℝ} (hL : 0 < L) (hleft : point 0 0 ∈ K) (hright : point L 0 ∈ K) :
    ∀ x ∈ Icc (0 : ℝ) L, point x 0 ∈ K := by
  intro x hx
  have ha : 0 ≤ 1 - x / L := sub_nonneg.mpr ((div_le_one hL).mpr hx.2)
  have hb : 0 ≤ x / L := div_nonneg hx.1 hL.le
  have hm := hK hleft hright ha hb (by ring : 1 - x / L + x / L = 1)
  convert hm using 1
  ext i
  fin_cases i
  · simp [point, ne_of_gt hL]
  · simp [point]

theorem exists_minimumWidth_strip {K : Set Plane} (hK : IsCompact K) :
    ∃ u : Plane, ‖u‖ = 1 ∧ ∃ a : ℝ, InStrip K u a (a + minimumWidth K) := by
  obtain ⟨u, hu, he, _⟩ := exists_minimumWidth_direction hK
  refine ⟨u, hu, sInf ((fun p => ⟪u, p⟫_ℝ) '' K), ?_⟩
  have h := inStrip_extreme_projections hK u
  have hb : sInf ((fun p => ⟪u, p⟫_ℝ) '' K) + minimumWidth K =
      sSup ((fun p => ⟪u, p⟫_ℝ) '' K) := by
    rw [← he, directionalWidth]
    ring
  rwa [hb]

/-- The normalizing map consists only of an orthogonal map and a translation;
in particular both the cover property and Euclidean area are preserved. -/
theorem exists_minimumWidth_rigidNormalization {K : Set Plane}
    (hK : IsConvexTranslationCover K) :
    ∃ H : Set Plane, IsConvexTranslationCover H ∧
      (∀ p ∈ H, 0 ≤ p 0 ∧ p 0 ≤ minimumWidth K) ∧
      (∀ x ∈ Icc (0 : ℝ) (minimumWidth K), point x 0 ∈ H) ∧
      area H = area K ∧
      (closedBall (0 : Plane) (minimumWidth K) ⊆ H - H) ∧ Congruent H K := by
  let L := minimumWidth K
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one (minimumWidth_ge_one hK)
  obtain ⟨u, hu, a, ha⟩ := exists_minimumWidth_strip hK.1
  obtain ⟨e, he⟩ := exists_coordinates_for_unit_normal u hu
  let E : Set Plane := e '' K
  have hE : IsConvexTranslationCover E :=
    ⟨hK.1.image e.continuous, hK.2.1.linear_image e.toLinearMap,
      cover_linearIsometryEquiv hK.2.2 e⟩
  have hEs : ∀ p ∈ E, a ≤ p 0 ∧ p 0 ≤ a + L := by
    rintro p ⟨q, hq, rfl⟩
    simpa only [he] using ha q hq
  have hEd : closedBall (0 : Plane) L ⊆ E - E :=
    difference_disk_linearIsometryEquiv (cover_minimumWidth_difference_disk hK) e
  have hv : point L 0 ∈ closedBall (0 : Plane) L := by
    rw [mem_closedBall, ← point_coordinates (0 : Plane), dist_point]
    simp [Real.sqrt_sq_eq_abs, abs_of_pos hL]
  obtain ⟨p, hp, q, hq, hpq⟩ := Set.mem_sub.mp (hEd hv)
  have hx : p 0 - q 0 = L := congrArg (fun r : Plane => r 0) hpq
  have hy : p 1 - q 1 = 0 := congrArg (fun r : Plane => r 1) hpq
  have hqx : q 0 = a := by linarith [(hEs p hp).2, (hEs q hq).1]
  have hpx : p 0 = a + L := by linarith
  let t : Plane := point (-a) (-(q 1))
  let H : Set Plane := (fun r => r + t) '' E
  have hH : IsConvexTranslationCover H := by
    refine ⟨hE.1.image (continuous_id.add continuous_const), ?_, cover_translate hE.2.2 t⟩
    simpa only [add_comm] using hE.2.1.translate t
  have hleft : point 0 0 ∈ H := by
    refine ⟨q, hq, ?_⟩
    ext i
    fin_cases i <;> simp [t, point, hqx]
  have hright : point L 0 ∈ H := by
    refine ⟨p, hp, ?_⟩
    ext i
    fin_cases i
    · simp [t, point, hpx]
    · simpa [t, point] using hy
  refine ⟨H, hH, ?_, horizontal_segment_of_endpoints hH.2.1 hL hleft hright, ?_, ?_, ?_⟩
  · rintro r ⟨s, hs, rfl⟩
    change 0 ≤ s 0 + -a ∧ s 0 + -a ≤ L
    constructor <;> linarith [(hEs s hs).1, (hEs s hs).2]
  · exact (area_translate E t).trans (area_linearIsometryEquiv K e)
  · exact difference_disk_translate hEd t
  · refine ⟨e, t, ?_⟩
    exact Set.image_image _ _ _

theorem exists_minimumWidth_normalization {K : Set Plane}
    (hK : IsConvexTranslationCover K) :
    ∃ H : Set Plane, IsConvexTranslationCover H ∧
      (∀ p ∈ H, 0 ≤ p 0 ∧ p 0 ≤ minimumWidth K) ∧
      (∀ x ∈ Icc (0 : ℝ) (minimumWidth K), point x 0 ∈ H) ∧
      area H = area K ∧
      closedBall (0 : Plane) (minimumWidth K) ⊆ H - H := by
  obtain ⟨H, hH, hs, hseg, ha, hd, _⟩ := exists_minimumWidth_rigidNormalization hK
  exact ⟨H, hH, hs, hseg, ha, hd⟩

theorem upperSection_concave_on_interval {K : Set Plane} {L : ℝ}
    (hK : IsCompact K) (hconv : Convex ℝ K)
    (hseg : ∀ x ∈ Icc (0 : ℝ) L, point x 0 ∈ K) :
    ConcaveOn ℝ (Icc (0 : ℝ) L) (upperSection K) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy a b ha hb hab
  change a * upperSection K x + b * upperSection K y ≤
    upperSection K (a * x + b * y)
  apply le_upperSection hK
  have hm := hconv (upperSection_mem hK ⟨0, hseg x hx⟩)
    (upperSection_mem hK ⟨0, hseg y hy⟩) ha hb hab
  convert hm using 1
  ext i
  fin_cases i <;> simp [point]

theorem upperSection_upperSemicontinuousOn_interval {K : Set Plane} {L : ℝ}
    (hK : IsCompact K) (hseg : ∀ x ∈ Icc (0 : ℝ) L, point x 0 ∈ K) :
    UpperSemicontinuousOn (upperSection K) (Icc (0 : ℝ) L) := by
  intro x hx r hr
  let F : Set ℝ := (fun p : Plane => p 0) '' (K ∩ {p : Plane | r ≤ p 1})
  have hFc : IsClosed F :=
    ((hK.inter_right (isClosed_le continuous_const (by fun_prop))).image
      (by fun_prop : Continuous (fun p : Plane => p 0))).isClosed
  have hxn : x ∉ F := by
    rintro ⟨p, ⟨hp, hpr⟩, hpx⟩
    have htop : p 1 ≤ upperSection K x := by
      apply le_upperSection hK
      rw [← hpx, point_coordinates]
      exact hp
    change r ≤ p 1 at hpr
    linarith
  have hnb : Fᶜ ∈ 𝓝 x := hFc.isOpen_compl.mem_nhds hxn
  have hnbw : Fᶜ ∈ 𝓝[Icc (0 : ℝ) L] x := nhdsWithin_le_nhds hnb
  filter_upwards [hnbw, self_mem_nhdsWithin] with y hy hyI
  by_contra hn
  have hyr : r ≤ upperSection K y := le_of_not_gt hn
  apply hy
  exact ⟨point y (upperSection K y),
    ⟨upperSection_mem hK ⟨0, hseg y hyI⟩, hyr⟩, rfl⟩

theorem concave_lowerSemicontinuousOn_interval {f : ℝ → ℝ} {L : ℝ}
    (hL : 0 < L) (hf : ConcaveOn ℝ (Icc (0 : ℝ) L) f) :
    LowerSemicontinuousOn f (Icc (0 : ℝ) L) := by
  let chord : ℝ → ℝ := fun x => (1 - x / L) * f 0 + (x / L) * f L
  have hchord : Continuous chord := by dsimp [chord]; fun_prop
  have hbelow : ∀ x ∈ Icc (0 : ℝ) L, chord x ≤ f x := by
    intro x hx
    have h := hf.2 (show (0 : ℝ) ∈ Icc (0 : ℝ) L from ⟨le_refl _, hL.le⟩)
      (show L ∈ Icc (0 : ℝ) L from ⟨hL.le, le_refl _⟩)
      (sub_nonneg.mpr ((div_le_one hL).mpr hx.2))
      (div_nonneg hx.1 hL.le) (by ring : 1 - x / L + x / L = 1)
    simpa [chord, smul_eq_mul, ne_of_gt hL] using h
  intro x hx
  by_cases hx0 : x = 0
  · subst x
    intro r hr
    have h0 : chord 0 = f 0 := by simp [chord]
    have hnb : ∀ᶠ y in 𝓝[Icc (0 : ℝ) L] (0 : ℝ), r < chord y :=
      hchord.continuousAt.continuousWithinAt.lowerSemicontinuousWithinAt r (h0.symm ▸ hr)
    filter_upwards [hnb, self_mem_nhdsWithin] with y hy hyI
    exact hy.trans_le (hbelow y hyI)
  by_cases hxL : x = L
  · subst x
    intro r hr
    have h1 : chord L = f L := by simp [chord, ne_of_gt hL]
    have hnb : ∀ᶠ y in 𝓝[Icc (0 : ℝ) L] L, r < chord y :=
      hchord.continuousAt.continuousWithinAt.lowerSemicontinuousWithinAt r (h1.symm ▸ hr)
    filter_upwards [hnb, self_mem_nhdsWithin] with y hy hyI
    exact hy.trans_le (hbelow y hyI)
  have hxi : x ∈ Ioo (0 : ℝ) L :=
    ⟨lt_of_le_of_ne hx.1 (Ne.symm hx0), lt_of_le_of_ne hx.2 hxL⟩
  have hci : ContinuousOn f (Ioo (0 : ℝ) L) := by
    simpa using hf.continuousOn_interior
  exact ((hci x hxi).continuousAt (isOpen_Ioo.mem_nhds hxi)).continuousWithinAt.lowerSemicontinuousWithinAt

theorem upperSection_continuousOn_interval {K : Set Plane} {L : ℝ} (hL : 0 < L)
    (hK : IsCompact K) (hconv : Convex ℝ K)
    (hseg : ∀ x ∈ Icc (0 : ℝ) L, point x 0 ∈ K) :
    ContinuousOn (upperSection K) (Icc (0 : ℝ) L) := by
  apply continuousOn_iff_lower_upperSemicontinuousOn.mpr
  exact ⟨concave_lowerSemicontinuousOn_interval hL
    (upperSection_concave_on_interval hK hconv hseg),
    upperSection_upperSemicontinuousOn_interval hK hseg⟩

/-- The general-width version of the section representation, including the
endpoint continuity and the separate nonnegativity of both sections. -/
theorem exists_continuous_concave_sections_general {K : Set Plane} {L : ℝ}
    (hL : 0 < L) (hK : IsCompact K) (hconv : Convex ℝ K)
    (hstrip : ∀ p ∈ K, 0 ≤ p 0 ∧ p 0 ≤ L)
    (hseg : ∀ x ∈ Icc (0 : ℝ) L, point x 0 ∈ K) :
    ∃ f g : ℝ → ℝ,
      K = sectionBody f g L ∧
      ContinuousOn f (Icc (0 : ℝ) L) ∧ ContinuousOn g (Icc (0 : ℝ) L) ∧
      ConcaveOn ℝ (Icc (0 : ℝ) L) f ∧ ConcaveOn ℝ (Icc (0 : ℝ) L) g ∧
      (∀ x ∈ Icc (0 : ℝ) L, 0 ≤ f x) ∧ (∀ x ∈ Icc (0 : ℝ) L, 0 ≤ g x) := by
  let f : ℝ → ℝ := upperSection K
  let g : ℝ → ℝ := upperSection (reflectVertical '' K)
  have hKr : IsCompact (reflectVertical '' K) := hK.image isometry_reflectVertical.continuous
  have hcr : Convex ℝ (reflectVertical '' K) := hconv.linear_image reflectVerticalLinear
  have hsr : ∀ x ∈ Icc (0 : ℝ) L, point x 0 ∈ reflectVertical '' K := by
    intro x hx
    exact ⟨point x 0, hseg x hx, by simp [reflectVertical]⟩
  refine ⟨f, g, ?_, upperSection_continuousOn_interval hL hK hconv hseg,
    upperSection_continuousOn_interval hL hKr hcr hsr,
    upperSection_concave_on_interval hK hconv hseg,
    upperSection_concave_on_interval hKr hcr hsr, ?_, ?_⟩
  · ext p
    constructor
    · intro hp
      have hupper : p 1 ≤ f (p 0) := by
        apply le_upperSection hK
        simpa only [point_coordinates] using hp
      have hlower : -p 1 ≤ g (p 0) := le_upperSection hKr ⟨p, hp, rfl⟩
      exact ⟨(hstrip p hp).1, (hstrip p hp).2, by linarith, hupper⟩
    · rintro ⟨hp0, hp1, hlo, hhi⟩
      have hx : p 0 ∈ Icc (0 : ℝ) L := ⟨hp0, hp1⟩
      have htop : f (p 0) ∈ verticalFiber K (p 0) :=
        upperSection_mem hK ⟨0, hseg (p 0) hx⟩
      have hbottom : -g (p 0) ∈ verticalFiber K (p 0) := by
        have ht := upperSection_mem hKr ⟨0, hsr (p 0) hx⟩
        apply mem_reflectVertical_image_iff.mp
        simpa [reflectVertical] using ht
      have hm := (verticalFiber_convex hconv (p 0)).ordConnected.out hbottom htop ⟨hlo, hhi⟩
      change point (p 0) (p 1) ∈ K at hm
      simpa only [point_coordinates] using hm
  · exact fun x hx => upperSection_nonneg hK (hseg x hx)
  · exact fun x hx => upperSection_nonneg hKr (hsr x hx)

/-- The section model and its difference disk are conclusions for every
compact convex cover; they are not extra geometric hypotheses. -/
theorem exists_minimumWidth_sections_congruent {K : Set Plane} (hK : IsConvexTranslationCover K) :
    ∃ f g : ℝ → ℝ,
      IsConvexTranslationCover (sectionBody f g (minimumWidth K)) ∧
      area (sectionBody f g (minimumWidth K)) = area K ∧
      ContinuousOn f (Icc (0 : ℝ) (minimumWidth K)) ∧
      ContinuousOn g (Icc (0 : ℝ) (minimumWidth K)) ∧
      ConcaveOn ℝ (Icc (0 : ℝ) (minimumWidth K)) f ∧
      ConcaveOn ℝ (Icc (0 : ℝ) (minimumWidth K)) g ∧
      (∀ x ∈ Icc (0 : ℝ) (minimumWidth K), 0 ≤ f x) ∧
      (∀ x ∈ Icc (0 : ℝ) (minimumWidth K), 0 ≤ g x) ∧
      (closedBall (0 : Plane) (minimumWidth K) ⊆
        sectionBody f g (minimumWidth K) - sectionBody f g (minimumWidth K)) ∧
      Congruent (sectionBody f g (minimumWidth K)) K := by
  obtain ⟨H, hH, hs, hseg, ha, hd, hcongr⟩ := exists_minimumWidth_rigidNormalization hK
  have hL : 0 < minimumWidth K := lt_of_lt_of_le zero_lt_one (minimumWidth_ge_one hK)
  obtain ⟨f, g, he, hfc, hgc, hf, hg, hfn, hgn⟩ :=
    exists_continuous_concave_sections_general hL hH.1 hH.2.1 hs hseg
  subst H
  exact ⟨f, g, hH, ha, hfc, hgc, hf, hg, hfn, hgn, hd, hcongr⟩

theorem exists_minimumWidth_sections {K : Set Plane} (hK : IsConvexTranslationCover K) :
    ∃ f g : ℝ → ℝ,
      IsConvexTranslationCover (sectionBody f g (minimumWidth K)) ∧
      area (sectionBody f g (minimumWidth K)) = area K ∧
      ContinuousOn f (Icc (0 : ℝ) (minimumWidth K)) ∧
      ContinuousOn g (Icc (0 : ℝ) (minimumWidth K)) ∧
      ConcaveOn ℝ (Icc (0 : ℝ) (minimumWidth K)) f ∧
      ConcaveOn ℝ (Icc (0 : ℝ) (minimumWidth K)) g ∧
      (∀ x ∈ Icc (0 : ℝ) (minimumWidth K), 0 ≤ f x) ∧
      (∀ x ∈ Icc (0 : ℝ) (minimumWidth K), 0 ≤ g x) ∧
      closedBall (0 : Plane) (minimumWidth K) ⊆
        sectionBody f g (minimumWidth K) - sectionBody f g (minimumWidth K) := by
  obtain ⟨f, g, hc, ha, hfc, hgc, hf, hg, hfn, hgn, hd, _⟩ :=
    exists_minimumWidth_sections_congruent hK
  exact ⟨f, g, hc, ha, hfc, hgc, hf, hg, hfn, hgn, hd⟩

end TranslationCover
