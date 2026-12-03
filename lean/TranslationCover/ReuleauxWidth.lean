import TranslationCover.CandidateInclusion
import TranslationCover.OrientedWidthOne

/-! # Width and normalized placement of the canonical Reuleaux triangle -/

noncomputable section
open Set Real Metric
open scoped InnerProductSpace

namespace TranslationCover

def candidateReuleaux : Set Plane :=
  closedBall (point 0 0) 1 ∩ closedBall (point 1 0) 1 ∩
    closedBall (point (1 / 2) candidateB) 1

theorem candidateReuleaux_convex : Convex ℝ candidateReuleaux :=
  ((convex_closedBall (point 0 0) 1).inter
    (convex_closedBall (point 1 0) 1)).inter
      (convex_closedBall (point (1 / 2) candidateB) 1)

theorem candidateReuleaux_compact : IsCompact candidateReuleaux :=
  ((isCompact_closedBall (point 0 0) 1).inter_right isClosed_closedBall).inter_right
    isClosed_closedBall

theorem zero_mem_candidateReuleaux : (0 : Plane) ∈ candidateReuleaux := by
  have hzero : (0 : Plane) = point 0 0 := by ext i; fin_cases i <;> rfl
  rw [hzero]
  simp only [candidateReuleaux, mem_inter_iff, mem_closedBall, dist_point]
  norm_num [candidateB_sq]

theorem point_zero_mem_candidateReuleaux : point 0 0 ∈ candidateReuleaux := by
  have hzero : (0 : Plane) = point 0 0 := by ext i; fin_cases i <;> rfl
  simpa only [hzero] using zero_mem_candidateReuleaux

lemma mem_candidateReuleaux_iff (p : Plane) : p ∈ candidateReuleaux ↔
    (p 0)^2 + (p 1)^2 ≤ 1 ∧
      (p 0 - 1)^2 + (p 1)^2 ≤ 1 ∧
      (p 0 - 1 / 2)^2 + (p 1 - candidateB)^2 ≤ 1 := by
  rw [← point_coordinates p]
  simp only [candidateReuleaux, mem_inter_iff, mem_closedBall, dist_point,
    point_zero, point_one, sub_zero, Real.sqrt_le_iff]
  norm_num
  tauto

lemma candidateReuleaux_reflectHorizontal {p : Plane} (hp : p ∈ candidateReuleaux) :
    reflectHorizontal p ∈ candidateReuleaux := by
  rw [mem_candidateReuleaux_iff] at hp ⊢
  simp only [reflectHorizontal, point_zero, point_one]
  constructor
  · nlinarith [hp.2.1]
  constructor
  · nlinarith [hp.1]
  · nlinarith [hp.2.2]

lemma dot_le_one_of_unit {u v x y : ℝ} (hu : u^2 + v^2 = 1)
    (hx : x^2 + y^2 ≤ 1) : u * x + v * y ≤ 1 := by
  have hmul := congrArg (fun r : ℝ => r * (x^2 + y^2)) hu
  nlinarith [sq_nonneg (u * y - v * x), sq_nonneg (u * x + v * y - 1)]

/-- The direction cone from `(0,0)` supplies one third of the needed
antipodal supporting pairs, up to reversing the normal. -/
lemma candidateReuleaux_support_A {u v : ℝ} (hu : u^2 + v^2 = 1)
    (hu0 : 0 ≤ u) (hv0 : 0 ≤ v) (hcone : v ≤ 2 * candidateB * u) :
    point u v ∈ candidateReuleaux ∧
      ∀ p ∈ candidateReuleaux, 0 ≤ u * p 0 + v * p 1 ∧ u * p 0 + v * p 1 ≤ 1 := by
  have hB := candidateB_sq
  have hBpos : 0 < candidateB := lt_trans (by norm_num) candidateB_bounds.1
  have hvsq : v^2 ≤ 3 * u^2 := by
    calc
      v^2 ≤ (2 * candidateB * u)^2 := pow_le_pow_left₀ hv0 hcone 2
      _ = 3 * u^2 := by ring_nf; rw [hB]; ring
  have huHalf : 1 / 2 ≤ u := by nlinarith
  have hsum : 1 ≤ u + v := by nlinarith [mul_nonneg hu0 hv0]
  have hcoeff := mul_le_mul_of_nonneg_right
    (show (1 : ℝ) ≤ 2 * candidateB by linarith [candidateB_bounds.1]) hv0
  have hthird : 1 ≤ u + 2 * candidateB * v := by nlinarith
  constructor
  · rw [mem_candidateReuleaux_iff]
    simp only [point_zero, point_one]
    exact ⟨hu.le, by nlinarith, by nlinarith⟩
  · intro p hp
    rw [mem_candidateReuleaux_iff] at hp
    have hpx : 0 ≤ p 0 := by nlinarith [hp.1, hp.2.1]
    have hpc : 0 ≤ p 0 / 2 + candidateB * p 1 := by
      nlinarith [hp.1, hp.2.2]
    have hscaled : 0 ≤ 2 * candidateB * (u * p 0 + v * p 1) := by
      have h1 := mul_nonneg (sub_nonneg.mpr hcone) hpx
      have h2 := mul_nonneg hv0 hpc
      nlinarith
    exact ⟨nonneg_of_mul_nonneg_right hscaled (mul_pos (by norm_num) hBpos),
      dot_le_one_of_unit hu hp.1⟩

lemma candidateReuleaux_support_C {u v : ℝ} (hu : u^2 + v^2 = 1)
    (hv0 : 0 ≤ v) (hcone1 : 2 * candidateB * u ≤ v)
    (hcone2 : -(2 * candidateB * u) ≤ v) :
    point (1 / 2 - u) (candidateB - v) ∈ candidateReuleaux ∧
      point (1 / 2) candidateB ∈ candidateReuleaux ∧
      ∀ p ∈ candidateReuleaux,
        0 ≤ u * (1 / 2 - p 0) + v * (candidateB - p 1) ∧
          u * (1 / 2 - p 0) + v * (candidateB - p 1) ≤ 1 := by
  have hB := candidateB_sq
  have hBpos : 0 < candidateB := lt_trans (by norm_num) candidateB_bounds.1
  have hconeprod := mul_nonneg (sub_nonneg.mpr hcone1) (sub_nonneg.mpr hcone2)
  have hBmul := congrArg (fun z : ℝ => 4 * z * u^2) hB
  have hslope : 3 * u^2 ≤ v^2 := by nlinarith
  have hubounds : -(1 / 2 : ℝ) ≤ u ∧ u ≤ 1 / 2 := by constructor <;> nlinarith
  have hvB : candidateB ≤ v := by nlinarith
  have hBv := mul_le_mul_of_nonneg_left hvB candidateB_nonneg
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_candidateReuleaux_iff]
    simp only [point_zero, point_one]
    exact ⟨by nlinarith [hubounds.1], by nlinarith [hubounds.2], by nlinarith⟩
  · rw [mem_candidateReuleaux_iff]
    simp only [point_zero, point_one]
    exact ⟨by nlinarith, by nlinarith, by norm_num⟩
  · intro p hp
    rw [mem_candidateReuleaux_iff] at hp
    have hleft : 0 ≤ (1 / 2 - p 0) / 2 + candidateB * (candidateB - p 1) := by
      nlinarith [hp.1, sq_nonneg (1 / 2 - p 0), sq_nonneg (candidateB - p 1)]
    have hright : 0 ≤ -(1 / 2 - p 0) / 2 + candidateB * (candidateB - p 1) := by
      nlinarith [hp.2.1, sq_nonneg (1 / 2 - p 0), sq_nonneg (candidateB - p 1)]
    have hscaled : 0 ≤ candidateB *
        (u * (1 / 2 - p 0) + v * (candidateB - p 1)) := by
      have h1 := mul_nonneg (show 0 ≤ v / 2 + candidateB * u by linarith) hleft
      have h2 := mul_nonneg (show 0 ≤ v / 2 - candidateB * u by linarith) hright
      nlinarith
    refine ⟨nonneg_of_mul_nonneg_right hscaled hBpos, ?_⟩
    apply dot_le_one_of_unit hu
    nlinarith [hp.2.2]

theorem candidateReuleaux_support_upperHalf {u v : ℝ} (hu : u^2 + v^2 = 1)
    (hv : 0 ≤ v) :
    ∃ l ∈ candidateReuleaux, ∃ r ∈ candidateReuleaux,
      (∀ p ∈ candidateReuleaux,
        u * l 0 + v * l 1 ≤ u * p 0 + v * p 1 ∧
          u * p 0 + v * p 1 ≤ u * r 0 + v * r 1) ∧
      (u * r 0 + v * r 1) - (u * l 0 + v * l 1) = 1 := by
  by_cases hA : 0 ≤ u ∧ v ≤ 2 * candidateB * u
  · obtain ⟨hr, hb⟩ := candidateReuleaux_support_A hu hA.1 hv hA.2
    refine ⟨point 0 0, point_zero_mem_candidateReuleaux, point u v, hr, ?_, ?_⟩
    · intro p hp
      have h := hb p hp
      simp only [point_zero, point_one, mul_zero, add_zero]
      constructor <;> nlinarith [h.1, h.2]
    · simp only [point_zero, point_one, mul_zero, add_zero, sub_zero]
      nlinarith
  by_cases hB : u ≤ 0 ∧ v ≤ -(2 * candidateB * u)
  · have hu' : (-u)^2 + v^2 = 1 := by nlinarith
    have hcone : v ≤ 2 * candidateB * (-u) := by nlinarith [hB.2]
    obtain ⟨hr, hb⟩ := candidateReuleaux_support_A hu' (neg_nonneg.mpr hB.1) hv hcone
    have hl : point 1 0 ∈ candidateReuleaux := by
      simpa only [reflectHorizontal, point_zero, point_one, sub_zero] using
        candidateReuleaux_reflectHorizontal point_zero_mem_candidateReuleaux
    refine ⟨point 1 0, hl, reflectHorizontal (point (-u) v),
      candidateReuleaux_reflectHorizontal hr, ?_, ?_⟩
    · intro p hp
      have h := hb _ (candidateReuleaux_reflectHorizontal hp)
      simp only [reflectHorizontal, point_zero, point_one] at h ⊢
      constructor <;> nlinarith [h.1, h.2]
    · simp only [reflectHorizontal, point_zero, point_one]
      nlinarith
  have hc1 : 2 * candidateB * u ≤ v := by
    by_cases hu0 : 0 ≤ u
    · exact (lt_of_not_ge (fun hvu => hA ⟨hu0, hvu⟩)).le
    · exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) candidateB_nonneg)
        (le_of_not_ge hu0)).trans hv
  have hc2 : -(2 * candidateB * u) ≤ v := by
    by_cases hu0 : u ≤ 0
    · exact (lt_of_not_ge (fun hvu => hB ⟨hu0, hvu⟩)).le
    · exact (neg_nonpos.mpr (mul_nonneg (mul_nonneg (by norm_num) candidateB_nonneg)
        (le_of_not_ge hu0))).trans hv
  obtain ⟨hl, hr, hb⟩ := candidateReuleaux_support_C hu hv hc1 hc2
  refine ⟨point (1 / 2 - u) (candidateB - v), hl, point (1 / 2) candidateB, hr, ?_, ?_⟩
  · intro p hp
    have h := hb p hp
    simp only [point_zero, point_one]
    constructor <;> nlinarith [h.1, h.2]
  · simp only [point_zero, point_one]
    nlinarith

theorem candidateReuleaux_support_coordinates {u v : ℝ} (hu : u^2 + v^2 = 1) :
    ∃ l ∈ candidateReuleaux, ∃ r ∈ candidateReuleaux,
      (∀ p ∈ candidateReuleaux,
        u * l 0 + v * l 1 ≤ u * p 0 + v * p 1 ∧
          u * p 0 + v * p 1 ≤ u * r 0 + v * r 1) ∧
      (u * r 0 + v * r 1) - (u * l 0 + v * l 1) = 1 := by
  by_cases hv : 0 ≤ v
  · exact candidateReuleaux_support_upperHalf hu hv
  have hu' : (-u)^2 + (-v)^2 = 1 := by nlinarith
  obtain ⟨l, hl, r, hr, hb, he⟩ :=
    candidateReuleaux_support_upperHalf hu' (neg_nonneg.mpr (le_of_not_ge hv))
  refine ⟨r, hr, l, hl, ?_, ?_⟩
  · intro p hp
    have h := hb p hp
    constructor <;> linarith [h.1, h.2]
  · linarith

lemma inner_plane_coordinates (u p : Plane) :
    ⟪u, p⟫_ℝ = u 0 * p 0 + u 1 * p 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

/-- In every direction the canonical Reuleaux triangle has two supporting
points exactly one unit apart in projection. -/
theorem candidateReuleaux_unit_support (u : Plane) (hu : ‖u‖ = 1) :
    ∃ l ∈ candidateReuleaux, ∃ r ∈ candidateReuleaux,
      (∀ p ∈ candidateReuleaux, ⟪u, l⟫_ℝ ≤ ⟪u, p⟫_ℝ ∧ ⟪u, p⟫_ℝ ≤ ⟪u, r⟫_ℝ) ∧
      ⟪u, r⟫_ℝ - ⟪u, l⟫_ℝ = 1 := by
  have hn := real_inner_self_eq_norm_sq u
  rw [inner_plane_coordinates, hu] at hn
  have hc : (u 0)^2 + (u 1)^2 = 1 := by nlinarith
  simpa only [inner_plane_coordinates] using candidateReuleaux_support_coordinates hc

theorem candidateReuleaux_unitDiameter : UnitDiameter candidateReuleaux := by
  intro p hp q hq
  by_cases he : p = q
  · simp [he]
  have hn : ‖p - q‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr he)
  let u : Plane := ‖p - q‖⁻¹ • (p - q)
  have hu : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hn]
  obtain ⟨l, hl, r, hr, hb, heq⟩ := candidateReuleaux_unit_support u hu
  have hp' := hb p hp
  have hq' := hb q hq
  have hle : ⟪u, p⟫_ℝ - ⟪u, q⟫_ℝ ≤ 1 := by linarith [hp'.2, hq'.1]
  have hid : ⟪u, p - q⟫_ℝ = ‖p - q‖ := by
    change ⟪‖p - q‖⁻¹ • (p - q), p - q⟫_ℝ = ‖p - q‖
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp [hn]
    ring
  rw [inner_sub_right] at hid
  rw [dist_eq_norm, ← hid]
  exact hle

/-- Every orthogonal image has a translate whose two coordinate projections
are exactly the unit interval. -/
theorem candidateReuleaux_unitSquare_placement (e : Plane ≃ₗᵢ[ℝ] Plane) :
    ∃ t : Plane,
      InUnitSquare ((fun p => e p + t) '' candidateReuleaux) ∧
        SpansUnitSquare ((fun p => e p + t) '' candidateReuleaux) := by
  have hcoord (i : Fin 2) :
      ∃ l ∈ candidateReuleaux, ∃ r ∈ candidateReuleaux,
        (∀ p ∈ candidateReuleaux, (e l) i ≤ (e p) i ∧ (e p) i ≤ (e r) i) ∧
        (e r) i - (e l) i = 1 := by
    let u : Plane := e.symm (EuclideanSpace.single i 1)
    have hu : ‖u‖ = 1 := by simp [u]
    have hid (p : Plane) : (e p) i = ⟪u, p⟫_ℝ := by
      have h := e.inner_map_map u p
      simpa only [u, LinearIsometryEquiv.apply_symm_apply,
        EuclideanSpace.inner_single_left, conj_trivial, one_mul] using h
    simpa only [← hid] using candidateReuleaux_unit_support u hu
  obtain ⟨lx, hlx, rx, hrx, hbx, hex⟩ := hcoord 0
  obtain ⟨ly, hly, ry, hry, hby, hey⟩ := hcoord 1
  let t : Plane := point (-((e lx) 0)) (-((e ly) 1))
  refine ⟨t, ?_, ?_⟩
  · rintro p ⟨q, hq, rfl⟩
    obtain ⟨hx0, hx1⟩ := hbx q hq
    obtain ⟨hy0, hy1⟩ := hby q hq
    change 0 ≤ (e q) 0 + -((e lx) 0) ∧ (e q) 0 + -((e lx) 0) ≤ 1 ∧
      0 ≤ (e q) 1 + -((e ly) 1) ∧ (e q) 1 + -((e ly) 1) ≤ 1
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · refine ⟨⟨e lx + t, ⟨lx, hlx, rfl⟩, ?_⟩,
      ⟨e rx + t, ⟨rx, hrx, rfl⟩, ?_⟩,
      ⟨e ly + t, ⟨ly, hly, rfl⟩, ?_⟩,
      ⟨e ry + t, ⟨ry, hry, rfl⟩, ?_⟩⟩
    · change (e lx) 0 + -((e lx) 0) = 0
      ring
    · change (e rx) 0 + -((e lx) 0) = 1
      linarith
    · change (e ly) 1 + -((e ly) 1) = 0
      ring
    · change (e ry) 1 + -((e ly) 1) = 1
      linarith

/-- Every oriented Reuleaux triangle fits in the candidate by translation. -/
theorem candidateReuleaux_fits_candidate (e : Plane ≃ₗᵢ[ℝ] Plane) :
    FitsByTranslation (e '' candidateReuleaux) truncatedSquare := by
  obtain ⟨t, hbox, hspan⟩ := candidateReuleaux_unitSquare_placement e
  have hd : UnitDiameter ((fun p => e p + t) '' candidateReuleaux) :=
    candidateReuleaux_unitDiameter.isometry_image ((isometry_add_right t).comp e.isometry)
  have hin := normalized_unitDiameter_subset_truncatedSquare hd hbox hspan
  refine ⟨t, ?_⟩
  rintro y ⟨p, hp, rfl⟩
  exact hin ⟨p, hp, rfl⟩

end TranslationCover
