import TranslationCover.Basic
import TranslationCover.WidthOne

/-!
# Four-point targets forcing the paired section inequalities

The lower-bound proof does not need the full geometry of a Reuleaux triangle.
The four points below have diameter at most one and include points with first
coordinates zero and one.  They therefore force the horizontal translation in
a width-one strip to vanish.  Their vertical reflections give the second mixed
section inequality.
-/

open Set Real

noncomputable section

namespace TranslationCover.WidthOne

def targetP (t : ℝ) : Plane := point (leftAbscissa t) (Real.cos t)
def targetQ (t : ℝ) : Plane := point (centerAbscissa t) 0
def targetT (t : ℝ) : Plane := point 1 (Real.sin (angle + t))
def targetX (t : ℝ) : Plane := point 0 (Real.sin (angle + t))

def fourPointTarget (t : ℝ) : Set Plane := {targetP t, targetQ t, targetT t, targetX t}

@[simp] lemma targetP_zero (t : ℝ) : targetP t 0 = leftAbscissa t := rfl
@[simp] lemma targetP_one (t : ℝ) : targetP t 1 = Real.cos t := rfl
@[simp] lemma targetQ_zero (t : ℝ) : targetQ t 0 = centerAbscissa t := rfl
@[simp] lemma targetQ_one (t : ℝ) : targetQ t 1 = 0 := rfl
@[simp] lemma targetT_zero (t : ℝ) : targetT t 0 = 1 := rfl
@[simp] lemma targetT_one (t : ℝ) : targetT t 1 = Real.sin (angle + t) := rfl
@[simp] lemma targetX_zero (t : ℝ) : targetX t 0 = 0 := rfl
@[simp] lemma targetX_one (t : ℝ) : targetX t 1 = Real.sin (angle + t) := rfl

@[simp] lemma targetP_mem (t : ℝ) : targetP t ∈ fourPointTarget t := by
  simp [fourPointTarget]
@[simp] lemma targetQ_mem (t : ℝ) : targetQ t ∈ fourPointTarget t := by
  simp [fourPointTarget]
@[simp] lemma targetT_mem (t : ℝ) : targetT t ∈ fourPointTarget t := by
  simp [fourPointTarget]
@[simp] lemma targetX_mem (t : ℝ) : targetX t ∈ fourPointTarget t := by
  simp [fourPointTarget]

lemma paired_horizontal_difference (t : ℝ) :
    leftAbscissa t - centerAbscissa t = -Real.sin t := by
  dsimp [leftAbscissa, centerAbscissa]
  rw [Real.cos_add, Real.cos_sub, sin_angle]
  ring

lemma paired_vertical_difference (t : ℝ) :
    Real.cos t - Real.sin (angle + t) = Real.sin (angle - t) := by
  rw [Real.sin_add, Real.sin_sub, sin_angle]
  ring

lemma dist_targetP_targetQ (t : ℝ) : dist (targetP t) (targetQ t) = 1 := by
  rw [targetP, targetQ, dist_point, paired_horizontal_difference]
  have h := Real.sin_sq_add_cos_sq t
  have he : (-Real.sin t)^2 + (Real.cos t - 0)^2 = 1 := by nlinarith
  rw [he, Real.sqrt_one]

lemma dist_targetP_targetT (t : ℝ) : dist (targetP t) (targetT t) = 1 := by
  rw [targetP, targetT, dist_point, paired_vertical_difference]
  have h := Real.sin_sq_add_cos_sq (angle - t)
  have he : (leftAbscissa t - 1)^2 + (Real.sin (angle - t))^2 = 1 := by
    dsimp [leftAbscissa]
    nlinarith
  rw [he, Real.sqrt_one]

lemma dist_targetQ_targetT (t : ℝ) : dist (targetQ t) (targetT t) = 1 := by
  rw [targetQ, targetT, dist_point]
  have h := Real.sin_sq_add_cos_sq (angle + t)
  have he : (centerAbscissa t - 1)^2 + (0 - Real.sin (angle + t))^2 = 1 := by
    dsimp [centerAbscissa]
    nlinarith
  rw [he, Real.sqrt_one]

lemma dist_targetT_targetX (t : ℝ) : dist (targetT t) (targetX t) = 1 := by
  norm_num [targetT, targetX, dist_point]

lemma dist_targetP_targetX_le (t : ℝ) (ht : t ∈ Icc 0 angle) :
    dist (targetP t) (targetX t) ≤ 1 := by
  rw [targetP, targetX, dist_point, paired_vertical_difference, Real.sqrt_le_iff]
  constructor
  · norm_num
  · have h := Real.sin_sq_add_cos_sq (angle - t)
    have hz := leftAbscissa_mem t ht
    have hc := corner_le_half
    dsimp [leftAbscissa] at hz ⊢
    nlinarith [hz.2]

lemma dist_targetQ_targetX_le (t : ℝ) (ht : t ∈ Icc 0 angle) :
    dist (targetQ t) (targetX t) ≤ 1 := by
  rw [targetQ, targetX, dist_point, Real.sqrt_le_iff]
  constructor
  · norm_num
  · have h := Real.sin_sq_add_cos_sq (angle + t)
    have hs := centerAbscissa_mem t ht
    dsimp [centerAbscissa] at hs ⊢
    nlinarith [hs.2]

/-- An explicit four-point target of diameter at most one, for every required angle. -/
theorem fourPointTarget_unitDiameter (t : ℝ) (ht : t ∈ Icc 0 angle) :
    UnitDiameter (fourPointTarget t) := by
  have hpq := (dist_targetP_targetQ t).le
  have hpt := (dist_targetP_targetT t).le
  have hqt := (dist_targetQ_targetT t).le
  have htx := (dist_targetT_targetX t).le
  have hpx := dist_targetP_targetX_le t ht
  have hqx := dist_targetQ_targetX_le t ht
  intro p hp q hq
  simp only [fourPointTarget, mem_insert_iff, mem_singleton_iff] at hp hq
  rcases hp with rfl | rfl | rfl | rfl
  · rcases hq with rfl | rfl | rfl | rfl
    · simp
    · exact hpq
    · exact hpt
    · exact hpx
  · rcases hq with rfl | rfl | rfl | rfl
    · simpa [dist_comm] using hpq
    · simp
    · exact hqt
    · exact hqx
  · rcases hq with rfl | rfl | rfl | rfl
    · simpa [dist_comm] using hpt
    · simpa [dist_comm] using hqt
    · simp
    · exact htx
  · rcases hq with rfl | rfl | rfl | rfl
    · simpa [dist_comm] using hpx
    · simpa [dist_comm] using hqx
    · simpa [dist_comm] using htx
    · simp

theorem fourPointTarget_reflectVertical_unitDiameter (t : ℝ) (ht : t ∈ Icc 0 angle) :
    UnitDiameter (reflectVertical '' fourPointTarget t) :=
  (fourPointTarget_unitDiameter t ht).isometry_image isometry_reflectVertical

theorem fourPointTarget_reflectHorizontal_unitDiameter (t : ℝ) (ht : t ∈ Icc 0 angle) :
    UnitDiameter (reflectHorizontal '' fourPointTarget t) :=
  (fourPointTarget_unitDiameter t ht).isometry_image isometry_reflectHorizontal

end TranslationCover.WidthOne
