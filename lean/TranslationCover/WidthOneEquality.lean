import TranslationCover.OrientedWidthOne

/-!
# Equality at width one forces containment in a unit square

The supporting-line argument is proved here using explicit parabolic arcs
inside the contained disk.  This avoids assuming a supporting-hyperplane lemma.
-/

noncomputable section

open Set Metric MeasureTheory

namespace TranslationCover

/-- A concave function touching a quadratic lower bound at its peak cannot
rise above the peak anywhere on the interval. -/
lemma concave_le_half_of_parabolic_lower {f : ℝ → ℝ}
    (hf : ConcaveOn ℝ (Icc (0 : ℝ) 1) f)
    (hmid : f (1 / 2) = 1 / 2)
    (hpar : ∀ s ∈ Icc (-(1 / 2 : ℝ)) (1 / 2), 1 / 2 - 2 * s^2 ≤ f (1 / 2 + s)) :
    ∀ x ∈ Icc (0 : ℝ) 1, f x ≤ 1 / 2 := by
  intro x hx
  by_contra hn
  have hdelta : 0 < f x - 1 / 2 := by linarith
  let e : ℝ := min 1 (f x - 1 / 2)
  have he : 0 < e := lt_min (by norm_num) hdelta
  have he1 : e ≤ 1 := min_le_left _ _
  have hed : e ≤ f x - 1 / 2 := min_le_right _ _
  let s : ℝ := -e * (x - 1 / 2)
  let q : ℝ := 1 / 2 + s
  have hs : s ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) := by
    have hl := mul_le_mul_of_nonneg_left
      (show -(1 / 2 : ℝ) ≤ x - 1 / 2 by linarith [hx.1]) he.le
    have hr := mul_le_mul_of_nonneg_left
      (show x - 1 / 2 ≤ (1 / 2 : ℝ) by linarith [hx.2]) he.le
    dsimp [s]
    constructor <;> nlinarith
  have hq : q ∈ Icc (0 : ℝ) 1 := by dsimp [q]; constructor <;> linarith [hs.1, hs.2]
  have hden : 0 < 1 + e := by linarith
  have hab : e / (1 + e) + 1 / (1 + e) = 1 := by field_simp; ring
  have hcombo := hf.2 hx hq (div_nonneg he.le hden.le)
    (div_nonneg (by norm_num : (0 : ℝ) ≤ 1) hden.le) hab
  change e / (1 + e) * f x + 1 / (1 + e) * f q ≤
    f (e / (1 + e) * x + 1 / (1 + e) * q) at hcombo
  have harg : e / (1 + e) * x + 1 / (1 + e) * q = 1 / 2 := by
    dsimp [q, s]
    field_simp
    ring
  rw [harg, hmid] at hcombo
  have hscaled := mul_le_mul_of_nonneg_left hcombo hden.le
  have hscale : (1 + e) * (e / (1 + e) * f x + 1 / (1 + e) * f q) =
      e * f x + f q := by field_simp
  rw [hscale] at hscaled
  have hparq : 1 / 2 - 2 * s^2 ≤ f q := hpar s hs
  have hdx : (x - 1 / 2)^2 ≤ (1 / 4 : ℝ) := by
    nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]
  have hsq : s^2 ≤ e^2 / 4 := by
    calc
      _ = e^2 * (x - 1 / 2)^2 := by dsimp [s]; ring
      _ ≤ e^2 * (1 / 4 : ℝ) := mul_le_mul_of_nonneg_left hdx (sq_nonneg e)
      _ = _ := by ring
  have hed' := mul_le_mul_of_nonneg_left hed he.le
  have hpos := mul_pos he hdelta
  nlinarith

/-- Two explicit parabolic arcs contained in the disk used for normalization. -/
lemma parabola_points_mem_halfBall (s : ℝ) (hs : s ∈ Icc (-(1 / 2 : ℝ)) (1 / 2)) :
    point (1 / 2 + s) (1 / 2 - 2 * s^2) ∈ closedBall (point (1 / 2) 0) (1 / 2) ∧
      point (1 / 2 + s) (-(1 / 2 - 2 * s^2)) ∈ closedBall (point (1 / 2) 0) (1 / 2) := by
  have hsq : s^2 ≤ (1 / 4 : ℝ) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr hs.1)]
  have hfour := mul_nonneg (sq_nonneg s) (show 0 ≤ 1 / 4 - s^2 by linarith)
  constructor
  · rw [mem_closedBall, dist_point, Real.sqrt_le_iff]
    constructor
    · norm_num
    · nlinarith
  · rw [mem_closedBall, dist_point, Real.sqrt_le_iff]
    constructor
    · norm_num
    · nlinarith

def centeredUnitSquare : Set Plane := sectionBody (fun _ => 1 / 2) (fun _ => 1 / 2) 1

/-- Equality in the proved width-one bound, together with its normalized disk,
forces the body inside the corresponding unit square. -/
theorem normalized_equality_subset_unitSquare {f g : ℝ → ℝ}
    (hc : IsCompact (sectionBody f g 1))
    (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (hfc : ConcaveOn ℝ (Icc 0 1) f) (hgc : ConcaveOn ℝ (Icc 0 1) g)
    (hn : ∀ x ∈ Icc 0 1, 0 ≤ f x + g x)
    (hK : IsTranslationCover (sectionBody f g 1))
    (hball : closedBall (point (1 / 2) 0) (1 / 2) ⊆ sectionBody f g 1)
    (heq : area (sectionBody f g 1) = optimalArea) :
    sectionBody f g 1 ⊆ centeredUnitSquare := by
  have hsum := normalized_width_one_middle_eq_one hc hf hg hfc hgc hn hK heq
  have hp0 := parabola_points_mem_halfBall 0 (by norm_num)
  have hup := (hball hp0.1).2.2.2
  have hlo := (hball hp0.2).2.2.1
  simp only [point_zero, point_one, zero_pow (by decide : 2 ≠ 0), mul_zero,
    sub_zero, add_zero] at hup hlo
  have hfm : f (1 / 2) = 1 / 2 := by linarith
  have hgm : g (1 / 2) = 1 / 2 := by linarith
  have hpf : ∀ s ∈ Icc (-(1 / 2 : ℝ)) (1 / 2), 1 / 2 - 2 * s^2 ≤ f (1 / 2 + s) := by
    intro s hs
    exact (hball (parabola_points_mem_halfBall s hs).1).2.2.2
  have hpg : ∀ s ∈ Icc (-(1 / 2 : ℝ)) (1 / 2), 1 / 2 - 2 * s^2 ≤ g (1 / 2 + s) := by
    intro s hs
    have h := (hball (parabola_points_mem_halfBall s hs).2).2.2.1
    change -g (1 / 2 + s) ≤ -(1 / 2 - 2 * s^2) at h
    linarith
  have hfu := concave_le_half_of_parabolic_lower hfc hfm hpf
  have hgu := concave_le_half_of_parabolic_lower hgc hgm hpg
  intro p hp
  have hpI : p 0 ∈ Icc (0 : ℝ) 1 := ⟨hp.1, hp.2.1⟩
  exact ⟨hp.1, hp.2.1, by linarith [hgu (p 0) hpI, hp.2.2.1],
    hp.2.2.2.trans (hfu (p 0) hpI)⟩

/-- An equality case in the unit horizontal strip also lies in a unit vertical strip. -/
theorem unitStrip_equality_has_vertical_unitStrip {K : Set Plane}
    (hK : IsConvexTranslationCover K) (hs : InUnitStrip K)
    (heq : area K = optimalArea) :
    ∃ b : ℝ, ∀ p ∈ K, b ≤ p 1 ∧ p 1 ≤ b + 1 := by
  obtain ⟨z, hz⟩ := cover_contains_halfBall hK.2.2
  have hxcenter := halfBall_center_of_unitStrip hs hz
  let t : Plane := point 0 (-(z 1))
  let H : Set Plane := (fun p => p + t) '' K
  have hH : IsConvexTranslationCover H := by
    refine ⟨hK.1.image (continuous_id.add continuous_const), ?_, cover_translate hK.2.2 t⟩
    simpa only [add_comm] using hK.2.1.translate t
  have hstrip : InUnitStrip H := by
    rintro p ⟨q, hq, rfl⟩
    change 0 ≤ q 0 + t 0 ∧ q 0 + t 0 ≤ 1
    simpa [t] using hs q hq
  have hct : z + t = point (1 / 2) 0 := by
    ext i
    fin_cases i <;> simp [t, point, hxcenter]
  have hballH : closedBall (point (1 / 2) 0) (1 / 2) ⊆ H := by
    intro p hp
    have hmem : p - t ∈ closedBall z (1 / 2) := by
      rw [mem_closedBall, dist_eq_norm] at hp ⊢
      have hv : p - t - z = p - point (1 / 2) 0 := by rw [← hct]; abel
      rw [hv]
      exact hp
    exact ⟨p - t, hz hmem, sub_add_cancel p t⟩
  have hseg : ∀ x ∈ Icc (0 : ℝ) 1, point x 0 ∈ H := by
    intro x hx
    apply hballH
    rw [mem_closedBall, dist_point]
    simp only [sub_self, zero_pow (by decide : 2 ≠ 0), add_zero, Real.sqrt_sq_eq_abs]
    exact abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨f, g, hrep, hf, hg, hfc, hgc, hfn, hgn⟩ :=
    exists_continuous_concave_sections hH.1 hH.2.1 hstrip hseg
  have hcompact : IsCompact (sectionBody f g 1) := hrep ▸ hH.1
  have hcover : IsTranslationCover (sectionBody f g 1) := hrep ▸ hH.2.2
  have hball : closedBall (point (1 / 2) 0) (1 / 2) ⊆ sectionBody f g 1 := hrep ▸ hballH
  have harea : area (sectionBody f g 1) = optimalArea := by
    rw [← hrep]
    change area ((fun p => p + t) '' K) = optimalArea
    rw [area_translate, heq]
  have hsq := normalized_equality_subset_unitSquare hcompact hf hg hfc hgc
    (fun x hx => add_nonneg (hfn x hx) (hgn x hx)) hcover hball harea
  refine ⟨z 1 - 1 / 2, ?_⟩
  intro p hp
  have hmem : p + t ∈ sectionBody f g 1 := by
    rw [← hrep]
    exact ⟨p, hp, rfl⟩
  have hv := hsq hmem
  have hl := hv.2.2.1
  have hr := hv.2.2.2
  change -(1 / 2 : ℝ) ≤ p 1 + -(z 1) at hl
  change p 1 + -(z 1) ≤ (1 / 2 : ℝ) at hr
  constructor <;> linarith

theorem horizontal_unitStrip_equality_has_vertical_unitStrip {K : Set Plane}
    (hK : IsConvexTranslationCover K) {a : ℝ}
    (hs : ∀ p ∈ K, a ≤ p 0 ∧ p 0 ≤ a + 1)
    (heq : area K = optimalArea) :
    ∃ b : ℝ, ∀ p ∈ K, b ≤ p 1 ∧ p 1 ≤ b + 1 := by
  let t : Plane := point (-a) 0
  let H : Set Plane := (fun p => p + t) '' K
  have hH : IsConvexTranslationCover H := by
    refine ⟨hK.1.image (continuous_id.add continuous_const), ?_, cover_translate hK.2.2 t⟩
    simpa only [add_comm] using hK.2.1.translate t
  have hstrip : InUnitStrip H := by
    rintro p ⟨q, hq, rfl⟩
    change 0 ≤ q 0 + -a ∧ q 0 + -a ≤ 1
    obtain ⟨hq0, hq1⟩ := hs q hq
    constructor <;> linarith
  have harea : area H = optimalArea := (area_translate K t).trans heq
  obtain ⟨b, hb⟩ := unitStrip_equality_has_vertical_unitStrip hH hstrip harea
  refine ⟨b, ?_⟩
  intro p hp
  have h := hb (p + t) ⟨p, hp, rfl⟩
  change b ≤ p 1 + 0 ∧ p 1 + 0 ≤ b + 1 at h
  simpa only [add_zero] using h

/-- Every equality case with a width-one direction is contained in an actual
unit square after an orthogonal change of coordinates. -/
theorem equality_contained_in_unitSquare {K : Set Plane}
    (hK : IsConvexTranslationCover K)
    (hs : ∃ u : Plane, ‖u‖ = 1 ∧ ∃ a : ℝ, InStrip K u a (a + 1))
    (heq : area K = optimalArea) :
    ∃ e : Plane ≃ₗᵢ[ℝ] Plane, ∃ a b : ℝ, ∀ p ∈ K,
      a ≤ (e p) 0 ∧ (e p) 0 ≤ a + 1 ∧ b ≤ (e p) 1 ∧ (e p) 1 ≤ b + 1 := by
  obtain ⟨u, hu, a, ha⟩ := hs
  obtain ⟨e, he⟩ := exists_coordinates_for_unit_normal u hu
  have hKe : IsConvexTranslationCover (e '' K) :=
    ⟨hK.1.image e.continuous, hK.2.1.linear_image e.toLinearMap,
      cover_linearIsometryEquiv hK.2.2 e⟩
  have hse : ∀ p ∈ e '' K, a ≤ p 0 ∧ p 0 ≤ a + 1 := by
    rintro p ⟨q, hq, rfl⟩
    simpa only [he] using ha q hq
  have hae : area (e '' K) = optimalArea := (area_linearIsometryEquiv K e).trans heq
  obtain ⟨b, hb⟩ := horizontal_unitStrip_equality_has_vertical_unitStrip hKe hse hae
  refine ⟨e, a, b, ?_⟩
  intro p hp
  have hpimage : e p ∈ e '' K := ⟨p, hp, rfl⟩
  exact ⟨(hse _ hpimage).1, (hse _ hpimage).2, (hb _ hpimage).1, (hb _ hpimage).2⟩

end TranslationCover
