import Mathlib

/-!
# The geometric objects in the translation-cover problem

The ambient norm is the Euclidean norm. In particular, this file does not use
the product (maximum) norm on `Real × Real`.

`IsTranslationCover` includes the empty target, which always fits and therefore
does not change the paper's convention of testing nonempty targets.
-/

noncomputable section

open Set Metric MeasureTheory
open scoped InnerProductSpace

namespace TranslationCover

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def point (x y : ℝ) : Plane := !₂[x, y]

@[simp] theorem point_zero (x y : ℝ) : point x y 0 = x := rfl
@[simp] theorem point_one (x y : ℝ) : point x y 1 = y := rfl

theorem dist_point (x y u v : ℝ) :
    dist (point x y) (point u v) = Real.sqrt ((x - u) ^ 2 + (y - v) ^ 2) := by
  simp [point, EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]

def reflectVertical (p : Plane) : Plane := point (p 0) (-(p 1))

def reflectHorizontal (p : Plane) : Plane := point (1 - p 0) (p 1)

theorem point_coordinates (p : Plane) : point (p 0) (p 1) = p := by
  ext i
  fin_cases i <;> rfl

theorem isometry_reflectVertical : Isometry reflectVertical := by
  apply Isometry.of_dist_eq
  intro p q
  rw [reflectVertical, reflectVertical, dist_point]
  rw [← point_coordinates p, ← point_coordinates q, dist_point]
  congr 1
  simp only [point_zero, point_one]
  ring

theorem isometry_reflectHorizontal : Isometry reflectHorizontal := by
  apply Isometry.of_dist_eq
  intro p q
  rw [reflectHorizontal, reflectHorizontal, dist_point]
  rw [← point_coordinates p, ← point_coordinates q, dist_point]
  congr 1
  simp only [point_zero, point_one]
  ring

/-- A diameter bound expressed without conventions for the empty set. -/
def UnitDiameter (Y : Set Plane) : Prop :=
  ∀ x ∈ Y, ∀ y ∈ Y, dist x y ≤ 1

theorem UnitDiameter.isometry_image {Y : Set Plane} (hY : UnitDiameter Y)
    {e : Plane → Plane} (he : Isometry e) : UnitDiameter (e '' Y) := by
  rintro x ⟨u, hu, rfl⟩ y ⟨v, hv, rfl⟩
  simpa only [he.dist_eq] using hY u hu v hv

/-- The orientation of the target is retained. Only a translation is allowed. -/
def FitsByTranslation (Y K : Set Plane) : Prop :=
  ∃ t : Plane, ∀ y ∈ Y, y + t ∈ K

/-- The covering property, separated from compactness and convexity. -/
def IsTranslationCover (K : Set Plane) : Prop :=
  ∀ Y : Set Plane, UnitDiameter Y → FitsByTranslation Y K

/-- The class considered in the minimum-area problem. -/
def IsConvexTranslationCover (K : Set Plane) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ IsTranslationCover K

/-- Lebesgue area. Uses of this real-valued area require finite measure. -/
def area (K : Set Plane) : ℝ := (volume K).toReal

/-- The proposed sharp constant. -/
def optimalArea : ℝ := Real.pi / 6 + 2 * Real.sqrt 3 - 3

theorem fits_empty (K : Set Plane) : FitsByTranslation ∅ K := by
  exact ⟨0, by simp⟩

theorem unitDiameter_mono {X Y : Set Plane} (hXY : X ⊆ Y)
    (hY : UnitDiameter Y) : UnitDiameter X := by
  intro x hx y hy
  exact hY x (hXY hx) y (hXY hy)

theorem fits_mono {Y K H : Set Plane} (hKH : K ⊆ H)
    (h : FitsByTranslation Y K) : FitsByTranslation Y H := by
  obtain ⟨t, ht⟩ := h
  exact ⟨t, fun y hy => hKH (ht y hy)⟩

theorem cover_mono {K H : Set Plane} (hKH : K ⊆ H)
    (hK : IsTranslationCover K) : IsTranslationCover H := by
  intro Y hY
  exact fits_mono hKH (hK Y hY)

theorem cover_iff_nonempty_targets (K : Set Plane) :
    IsTranslationCover K ↔
      ∀ Y : Set Plane, Y.Nonempty → UnitDiameter Y → FitsByTranslation Y K := by
  constructor
  · intro h Y _ hY
    exact h Y hY
  · intro h Y hY
    by_cases hne : Y.Nonempty
    · exact h Y hne hY
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]
      exact fits_empty K

theorem cover_nonempty {K : Set Plane} (hK : IsTranslationCover K) : K.Nonempty := by
  have hz : UnitDiameter ({0} : Set Plane) := by
    intro x hx y hy
    simp only [mem_singleton_iff] at hx hy
    subst x
    subst y
    norm_num
  obtain ⟨t, ht⟩ := hK {0} hz
  exact ⟨t, by simpa using ht 0 (by simp)⟩

theorem cover_translate {K : Set Plane} (hK : IsTranslationCover K) (v : Plane) :
    IsTranslationCover ((fun x => x + v) '' K) := by
  intro Y hY
  obtain ⟨t, ht⟩ := hK Y hY
  refine ⟨t + v, ?_⟩
  intro y hy
  exact ⟨y + t, ht y hy, by simp [add_assoc]⟩

/-- Rotations and reflections preserve the family of targets. -/
theorem cover_linearIsometryEquiv {K : Set Plane} (hK : IsTranslationCover K)
    (e : Plane ≃ₗᵢ[ℝ] Plane) : IsTranslationCover (e '' K) := by
  intro Y hY
  have hpre : UnitDiameter (e.symm '' Y) := by
    rintro x ⟨a, ha, rfl⟩ y ⟨b, hb, rfl⟩
    simpa using hY a ha b hb
  obtain ⟨t, ht⟩ := hK (e.symm '' Y) hpre
  refine ⟨e t, ?_⟩
  intro y hy
  refine ⟨e.symm y + t, ht (e.symm y) ⟨y, hy, rfl⟩, ?_⟩
  simp

theorem unitDiameter_halfBall (z : Plane) : UnitDiameter (closedBall z (1 / 2)) := by
  intro x hx y hy
  have hxz : dist x z ≤ (1 : ℝ) / 2 := hx
  have hzy : dist z y ≤ (1 : ℝ) / 2 := by simpa [dist_comm] using hy
  linarith [dist_triangle x z y]

/-- Every translation cover contains an actual Euclidean disk of radius 1/2. -/
theorem cover_contains_halfBall {K : Set Plane} (hK : IsTranslationCover K) :
    ∃ z : Plane, closedBall z (1 / 2) ⊆ K := by
  obtain ⟨t, ht⟩ := hK (closedBall 0 (1 / 2)) (unitDiameter_halfBall 0)
  refine ⟨t, ?_⟩
  intro x hx
  have hmem : x - t ∈ closedBall (0 : Plane) (1 / 2) := by
    simpa only [mem_closedBall, dist_zero_right, dist_eq_norm, sub_zero] using hx
  simpa using ht (x - t) hmem

/-- A direction-dependent containing strip. Its width is `b - a` for unit `u`. -/
def InStrip (K : Set Plane) (u : Plane) (a b : ℝ) : Prop :=
  ∀ x ∈ K, a ≤ ⟪u, x⟫_ℝ ∧ ⟪u, x⟫_ℝ ≤ b

/-- Every containing strip of a translation cover has width at least one. -/
theorem strip_width_ge_one {K : Set Plane} (hK : IsTranslationCover K)
    {u : Plane} (hu : ‖u‖ = 1) {a b : ℝ} (hs : InStrip K u a b) :
    1 ≤ b - a := by
  obtain ⟨z, hz⟩ := cover_contains_halfBall hK
  have hp : z + (1 / 2 : ℝ) • u ∈ closedBall z (1 / 2) := by
    simp [mem_closedBall, dist_eq_norm, norm_smul, hu]
  have hm : z - (1 / 2 : ℝ) • u ∈ closedBall z (1 / 2) := by
    simp [mem_closedBall, dist_eq_norm, norm_smul, hu]
  have hplus := (hs _ (hz hp)).2
  have hminus := (hs _ (hz hm)).1
  simp only [inner_add_right, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hu, one_pow, mul_one] at hplus hminus
  linarith

/-- Every vector of norm at most one is a difference of two points in the cover. -/
theorem unitBall_subset_difference {K : Set Plane} (hK : IsTranslationCover K)
    {v : Plane} (hv : ‖v‖ ≤ 1) :
    ∃ x ∈ K, ∃ y ∈ K, x - y = v := by
  have hpair : UnitDiameter ({0, v} : Set Plane) := by
    intro x hx y hy
    simp only [mem_insert_iff, mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      simpa [dist_eq_norm] using hv
  obtain ⟨t, ht⟩ := hK {0, v} hpair
  refine ⟨v + t, ht v (by simp), t, ?_, ?_⟩
  · simpa using ht 0 (by simp)
  · simp

/-- An elementary, weaker area bound, fully connected to the geometric definition. -/
theorem pi_div_four_le_area {K : Set Plane} (hc : IsCompact K)
    (hK : IsTranslationCover K) : Real.pi / 4 ≤ area K := by
  obtain ⟨z, hz⟩ := cover_contains_halfBall hK
  have hm : volume (closedBall z (1 / 2)) ≤ volume K := measure_mono hz
  have hfin : volume K ≠ ⊤ := hc.measure_ne_top
  have hr := ENNReal.toReal_mono hfin hm
  rw [EuclideanSpace.volume_closedBall_fin_two] at hr
  norm_num [area, ENNReal.toReal_mul, ENNReal.toReal_pow, Real.pi_nonneg] at hr ⊢
  linarith

end TranslationCover
