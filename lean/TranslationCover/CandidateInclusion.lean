import TranslationCover.CandidateShape

/-! # Normalized diameter-one targets lie in the truncated square

This direction uses only the diameter bound and four coordinate contacts.
It does not assume the target is a Reuleaux triangle or a translation cover.
-/

noncomputable section
open Set Real Metric

namespace TranslationCover
open WidthOne

theorem inUnitSquare_squareFlip_image {Y : Set Plane} (h : InUnitSquare Y)
    (fx fy : Bool) : InUnitSquare (squareFlip fx fy '' Y) := by
  rintro p ⟨q, hq, rfl⟩
  obtain ⟨h0, h1, h2, h3⟩ := h q hq
  cases fx <;> cases fy <;>
    simp only [squareFlip, Bool.false_eq_true, if_false, if_true, point_zero, point_one] <;>
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem spansUnitSquare_squareFlip_image {Y : Set Plane} (h : SpansUnitSquare Y)
    (fx fy : Bool) : SpansUnitSquare (squareFlip fx fy '' Y) := by
  obtain ⟨⟨l, hl, hl0⟩, ⟨r, hr, hr0⟩, ⟨b, hb, hb1⟩, ⟨u, hu, hu1⟩⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases fx
    · exact ⟨squareFlip false fy l, mem_image_of_mem _ hl, by simpa [squareFlip] using hl0⟩
    · exact ⟨squareFlip true fy r, mem_image_of_mem _ hr, by simp [squareFlip, hr0]⟩
  · cases fx
    · exact ⟨squareFlip false fy r, mem_image_of_mem _ hr, by simpa [squareFlip] using hr0⟩
    · exact ⟨squareFlip true fy l, mem_image_of_mem _ hl, by simp [squareFlip, hl0]⟩
  · cases fy
    · exact ⟨squareFlip fx false b, mem_image_of_mem _ hb, by simpa [squareFlip] using hb1⟩
    · exact ⟨squareFlip fx true u, mem_image_of_mem _ hu, by simp [squareFlip, hu1]⟩
  · cases fy
    · exact ⟨squareFlip fx false u, mem_image_of_mem _ hu, by simpa [squareFlip] using hu1⟩
    · exact ⟨squareFlip fx true b, mem_image_of_mem _ hb, by simp [squareFlip, hb1]⟩

lemma cos_surjective_B_Icc {x : ℝ} (hx : x ∈ Icc candidateB 1) :
    ∃ p ∈ Icc (0 : ℝ) angle, Real.cos p = x := by
  have h := intermediate_value_Icc' angle_nonneg Real.continuous_cos.continuousOn
  have hx' : x ∈ Icc (Real.cos angle) (Real.cos 0) := by
    simpa only [cos_angle, Real.cos_zero] using hx
  exact h hx'

lemma sin_angle_interval_bounds {p : ℝ} (hp : p ∈ Icc (0 : ℝ) angle) :
    0 ≤ Real.sin p ∧ Real.sin p ≤ (1 / 2 : ℝ) := by
  constructor
  · exact Real.sin_nonneg_of_nonneg_of_le_pi hp.1
      (by dsimp [angle] at hp; linarith [Real.pi_pos, hp.2])
  · have h := Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [hp.1, Real.pi_pos] : -(Real.pi / 2) ≤ p)
      (by dsimp [angle]; linarith [Real.pi_pos] : angle ≤ Real.pi / 2) hp.2
    simpa only [sin_angle] using h

/-- The two adjacent contacts rule out every point beyond the retained arc. -/
theorem normalized_target_upperRight {Y : Set Plane}
    (hdiam : UnitDiameter Y) (hbox : InUnitSquare Y) (hspan : SpansUnitSquare Y)
    {X : Plane} (hX : X ∈ Y) (hx : candidateB ≤ X 0) (hy : candidateB ≤ X 1) :
    X 1 ≤ candidateArc (X 0) := by
  obtain ⟨p, hp, hpX⟩ := cos_surjective_B_Icc ⟨hx, (hbox X hX).2.1⟩
  obtain ⟨q, hq, hqX⟩ := cos_surjective_B_Icc ⟨hy, (hbox X hX).2.2.2⟩
  obtain ⟨⟨Yl, hYl, hYl0⟩, _, ⟨Yb, hYb, hYb1⟩, _⟩ := hspan
  have hdp := hdiam X hX Yl hYl
  have hdq := hdiam X hX Yb hYb
  have hdlb := hdiam Yl hYl Yb hYb
  have hdXY : (X 0)^2 + (X 1 - Yl 1)^2 ≤ 1 := by
    rw [← point_coordinates X, ← point_coordinates Yl, dist_point] at hdp
    simpa only [point_zero, point_one, hYl0, sub_zero, one_pow] using
      (Real.sqrt_le_iff.mp hdp).2
  have hdXZ : (X 0 - Yb 0)^2 + (X 1)^2 ≤ 1 := by
    rw [← point_coordinates X, ← point_coordinates Yb, dist_point] at hdq
    simpa only [point_zero, point_one, hYb1, sub_zero, one_pow] using
      (Real.sqrt_le_iff.mp hdq).2
  have hdYZ : (Yb 0)^2 + (Yl 1)^2 ≤ 1 := by
    rw [← point_coordinates Yl, ← point_coordinates Yb, dist_point] at hdlb
    simpa only [point_zero, point_one, hYl0, hYb1, zero_sub, neg_sq, sub_zero,
      one_pow] using (Real.sqrt_le_iff.mp hdlb).2
  have hsp := sin_angle_interval_bounds hp
  have hsq := sin_angle_interval_bounds hq
  have hpunit := Real.sin_sq_add_cos_sq p
  have hqunit := Real.sin_sq_add_cos_sq q
  have hyl : Real.cos q - Real.sin p ≤ Yl 1 := by
    rw [← hpX, ← hqX] at hdXY
    nlinarith [sq_nonneg (Real.cos q - Yl 1 - Real.sin p)]
  have hzb : Real.cos p - Real.sin q ≤ Yb 0 := by
    rw [← hpX, ← hqX] at hdXZ
    nlinarith [sq_nonneg (Real.cos p - Yb 0 - Real.sin q)]
  have hyl0 : 0 ≤ Real.cos q - Real.sin p := by
    rw [hqX]
    linarith [candidateB_bounds.1, hsp.2]
  have hzb0 : 0 ≤ Real.cos p - Real.sin q := by
    rw [hpX]
    linarith [candidateB_bounds.1, hsq.2]
  have hyb := mul_nonneg (sub_nonneg.mpr hyl)
    (add_nonneg (hbox Yl hYl).2.2.1 hyl0)
  have hbb := mul_nonneg (sub_nonneg.mpr hzb)
    (add_nonneg (hbox Yb hYb).1 hzb0)
  have hsineq : (1 / 2 : ℝ) ≤ Real.sin (p + q) := by
    rw [Real.sin_add]
    nlinarith
  have ha : angle ≤ p + q := by
    by_contra hn
    have hlt := Real.sin_lt_sin_of_lt_of_le_pi_div_two
      (by linarith [hp.1, hq.1, Real.pi_pos] : -(Real.pi / 2) ≤ p + q)
      (by dsimp [angle]; linarith [Real.pi_pos] : angle ≤ Real.pi / 2)
      (lt_of_not_ge hn)
    rw [sin_angle] at hlt
    exact (not_lt_of_ge hsineq) hlt
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi
    (by linarith [hp.2] : 0 ≤ angle - p)
    (by dsimp [angle] at hq; linarith [hq.2, Real.pi_pos] : q ≤ Real.pi)
    (by linarith : angle - p ≤ q)
  have hsqrt : Real.sqrt (1 - Real.cos p ^ 2) = Real.sin p := by
    have hrad : 1 - Real.cos p ^ 2 = Real.sin p ^ 2 := by linarith
    rw [hrad, Real.sqrt_sq hsp.1]
  rw [← hpX, ← hqX, candidateArc, hsqrt]
  simpa only [Real.cos_sub, cos_angle, sin_angle, candidateB,
    div_eq_mul_inv, one_mul, mul_comm (2 : ℝ)⁻¹] using hcos

theorem normalized_target_upper {Y : Set Plane}
    (hdiam : UnitDiameter Y) (hbox : InUnitSquare Y) (hspan : SpansUnitSquare Y)
    {X : Plane} (hX : X ∈ Y) : X 1 ≤ candidateUpper (X 0) := by
  have hxI : X 0 ∈ Icc (0 : ℝ) 1 := ⟨(hbox X hX).1, (hbox X hX).2.1⟩
  by_cases hy : X 1 ≤ candidateB
  · exact hy.trans (candidateUpper_bounds hxI).1
  have hyB : candidateB ≤ X 1 := (lt_of_not_ge hy).le
  by_cases hl : X 0 ≤ candidateC
  · have hxB : candidateB ≤ 1 - X 0 := by dsimp [candidateC] at hl; linarith
    have h := normalized_target_upperRight
      (hdiam.isometry_image (isometry_squareFlip true false))
      (inUnitSquare_squareFlip_image hbox true false)
      (spansUnitSquare_squareFlip_image hspan true false)
      (mem_image_of_mem (squareFlip true false) hX) hxB hyB
    simpa only [squareFlip, if_true, Bool.false_eq_true, if_false, point_zero, point_one,
      candidateUpper, if_pos hl, candidateArc] using h
  by_cases hr : X 0 ≤ candidateB
  · simpa only [candidateUpper, if_neg hl, if_pos hr] using (hbox X hX).2.2.2
  · have h := normalized_target_upperRight hdiam hbox hspan hX (lt_of_not_ge hr).le hyB
    simpa only [candidateUpper, if_neg hl, if_neg hr, candidateArc] using h

/-- Every diameter-one target with all four unit-square contacts belongs to
the candidate. -/
theorem normalized_unitDiameter_subset_truncatedSquare {Y : Set Plane}
    (hdiam : UnitDiameter Y) (hbox : InUnitSquare Y) (hspan : SpansUnitSquare Y) :
    Y ⊆ truncatedSquare := by
  intro p hp
  have hup := normalized_target_upper hdiam hbox hspan hp
  have hlo := normalized_target_upper
    (hdiam.isometry_image (isometry_squareFlip false true))
    (inUnitSquare_squareFlip_image hbox false true)
    (spansUnitSquare_squareFlip_image hspan false true)
    (mem_image_of_mem (squareFlip false true) hp)
  simp only [squareFlip, Bool.false_eq_true, if_false, if_true, point_zero, point_one] at hlo
  exact ⟨(hbox p hp).1, (hbox p hp).2.1, by dsimp; linarith, hup⟩

end TranslationCover
