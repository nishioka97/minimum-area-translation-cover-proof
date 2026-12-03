import TranslationCover.TargetGeometry

/-!
# Corner arcs forced inside every translation cover in a unit square

Adding a fifth point to the four-point targets forces both translation
coordinates to vanish. Consequently every convex translation cover lying in
the unit square contains the convex hull of the four candidate corner arcs.
No identification of that hull with a coordinate-defined candidate is assumed.
-/

noncomputable section

open Set Real

namespace TranslationCover

def InUnitSquare (K : Set Plane) : Prop :=
  ∀ p ∈ K, 0 ≤ p 0 ∧ p 0 ≤ 1 ∧ 0 ≤ p 1 ∧ p 1 ≤ 1

def SpansUnitSquare (Y : Set Plane) : Prop :=
  (∃ l ∈ Y, l 0 = 0) ∧ (∃ r ∈ Y, r 0 = 1) ∧
    (∃ b ∈ Y, b 1 = 0) ∧ (∃ u ∈ Y, u 1 = 1)

/-- A target spanning both unit coordinate intervals has a unique possible
translation into any subset of the unit square. -/
theorem target_subset_of_unitSquare_cover {K Y : Set Plane}
    (hK : IsTranslationCover K) (hs : InUnitSquare K)
    (hY : UnitDiameter Y) (hspan : SpansUnitSquare Y) : Y ⊆ K := by
  obtain ⟨t, ht⟩ := hK Y hY
  obtain ⟨⟨l, hl, hl0⟩, ⟨r, hr, hr0⟩, ⟨b, hb, hb1⟩, ⟨u, hu, hu1⟩⟩ := hspan
  have hleft := (hs _ (ht l hl)).1
  have hright := (hs _ (ht r hr)).2.1
  have hbottom := (hs _ (ht b hb)).2.2.1
  have htop := (hs _ (ht u hu)).2.2.2
  change 0 ≤ l 0 + t 0 at hleft
  change r 0 + t 0 ≤ 1 at hright
  change 0 ≤ b 1 + t 1 at hbottom
  change u 1 + t 1 ≤ 1 at htop
  rw [hl0] at hleft
  rw [hr0] at hright
  rw [hb1] at hbottom
  rw [hu1] at htop
  have ht0 : t 0 = 0 := by linarith
  have ht1 : t 1 = 0 := by linarith
  have htz : t = 0 := by ext i; fin_cases i <;> simpa using (by assumption)
  intro p hp
  simpa only [htz, add_zero] using ht p hp

/-- Reflection in either or both midlines of the unit square. -/
def squareFlip (flipX flipY : Bool) (p : Plane) : Plane :=
  point (if flipX then 1 - p 0 else p 0) (if flipY then 1 - p 1 else p 1)

theorem isometry_squareFlip (flipX flipY : Bool) : Isometry (squareFlip flipX flipY) := by
  apply Isometry.of_dist_eq
  intro p q
  have hd := dist_point (p 0) (p 1) (q 0) (q 1)
  rw [point_coordinates, point_coordinates] at hd
  rw [squareFlip, squareFlip, dist_point, hd]
  congr 1
  cases flipX <;> cases flipY <;> simp <;> ring

namespace WidthOne

def targetY (t : ℝ) : Plane := point (centerAbscissa t) 1
def fivePointTarget (t : ℝ) : Set Plane := insert (targetY t) (fourPointTarget t)

@[simp] lemma targetY_zero (t : ℝ) : targetY t 0 = centerAbscissa t := rfl
@[simp] lemma targetY_one (t : ℝ) : targetY t 1 = 1 := rfl
@[simp] lemma targetY_mem (t : ℝ) : targetY t ∈ fivePointTarget t := by simp [fivePointTarget]

lemma sin_angle_add_ge_half (t : ℝ) (ht : t ∈ Icc 0 angle) :
    (1 / 2 : ℝ) ≤ Real.sin (angle + t) := by
  have h := Real.sin_le_sin_of_le_of_le_pi_div_two
    (x := angle) (y := angle + t)
    (by unfold angle; linarith [Real.pi_pos])
    (by unfold angle at *; linarith [ht.2, Real.pi_pos]) (by linarith [ht.1])
  simpa only [sin_angle] using h

lemma cos_ge_half (t : ℝ) (ht : t ∈ Icc 0 angle) :
    (1 / 2 : ℝ) ≤ Real.cos t := by
  have h := Real.cos_le_cos_of_nonneg_of_le_pi ht.1
    (by unfold angle; linarith [Real.pi_pos]) ht.2
  rw [cos_angle] at h
  have hc := corner_le_half
  dsimp [corner] at hc
  linarith

lemma dist_targetP_targetY_le (t : ℝ) (ht : t ∈ Icc 0 angle) :
    dist (targetP t) (targetY t) ≤ 1 := by
  rw [targetP, targetY, dist_point, paired_horizontal_difference, Real.sqrt_le_iff]
  constructor
  · norm_num
  · have h := Real.sin_sq_add_cos_sq t
    have hc := cos_ge_half t ht
    nlinarith

lemma dist_targetQ_targetY (t : ℝ) : dist (targetQ t) (targetY t) = 1 := by
  norm_num [targetQ, targetY, dist_point]

lemma dist_targetT_targetY_le (t : ℝ) (ht : t ∈ Icc 0 angle) :
    dist (targetT t) (targetY t) ≤ 1 := by
  rw [targetT, targetY, dist_point, Real.sqrt_le_iff]
  constructor
  · norm_num
  · have h := Real.sin_sq_add_cos_sq (angle + t)
    have hs := sin_angle_add_ge_half t ht
    dsimp [centerAbscissa]
    nlinarith

lemma dist_targetX_targetY_le (t : ℝ) (ht : t ∈ Icc 0 angle) :
    dist (targetX t) (targetY t) ≤ 1 := by
  rw [targetX, targetY, dist_point, Real.sqrt_le_iff]
  constructor
  · norm_num
  · have h := Real.sin_sq_add_cos_sq (angle + t)
    have hs := sin_angle_add_ge_half t ht
    have hc := (centerAbscissa_mem t ht).2
    dsimp [centerAbscissa] at hc ⊢
    nlinarith

theorem fivePointTarget_unitDiameter (t : ℝ) (ht : t ∈ Icc 0 angle) :
    UnitDiameter (fivePointTarget t) := by
  have hfour := fourPointTarget_unitDiameter t ht
  have hnew : ∀ p ∈ fourPointTarget t, dist p (targetY t) ≤ 1 := by
    intro p hp
    simp only [fourPointTarget, mem_insert_iff, mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact dist_targetP_targetY_le t ht
    · exact (dist_targetQ_targetY t).le
    · exact dist_targetT_targetY_le t ht
    · exact dist_targetX_targetY_le t ht
  intro p hp q hq
  simp only [fivePointTarget, mem_insert_iff] at hp hq
  rcases hp with rfl | hp
  · rcases hq with rfl | hq
    · simp
    · simpa only [dist_comm] using hnew q hq
  · rcases hq with rfl | hq
    · exact hnew p hp
    · exact hfour p hp q hq

theorem flipped_fivePointTarget_spans (flipX flipY : Bool) (t : ℝ) :
    SpansUnitSquare (squareFlip flipX flipY '' fivePointTarget t) := by
  have himage (p : Plane) (hp : p ∈ fivePointTarget t) :
      squareFlip flipX flipY p ∈ squareFlip flipX flipY '' fivePointTarget t := ⟨p, hp, rfl⟩
  have hP : targetP t ∈ fivePointTarget t := by simp [fivePointTarget]
  have hQ : targetQ t ∈ fivePointTarget t := by simp [fivePointTarget]
  have hT : targetT t ∈ fivePointTarget t := by simp [fivePointTarget]
  have hX : targetX t ∈ fivePointTarget t := by simp [fivePointTarget]
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases flipX
    · exact ⟨squareFlip false flipY (targetX t), himage _ hX, by simp [squareFlip]⟩
    · exact ⟨squareFlip true flipY (targetT t), himage _ hT, by simp [squareFlip]⟩
  · cases flipX
    · exact ⟨squareFlip false flipY (targetT t), himage _ hT, by simp [squareFlip]⟩
    · exact ⟨squareFlip true flipY (targetX t), himage _ hX, by simp [squareFlip]⟩
  · cases flipY
    · exact ⟨squareFlip flipX false (targetQ t), himage _ hQ, by simp [squareFlip]⟩
    · exact ⟨squareFlip flipX true (targetY t), himage _ (targetY_mem t), by simp [squareFlip]⟩
  · cases flipY
    · exact ⟨squareFlip flipX false (targetY t), himage _ (targetY_mem t), by simp [squareFlip]⟩
    · exact ⟨squareFlip flipX true (targetQ t), himage _ hQ, by simp [squareFlip]⟩

/-- The union of the four explicit elliptic corner arcs, defined parametrically. -/
def cornerArcs : Set Plane :=
  {p | ∃ flipX flipY : Bool, ∃ t ∈ Icc (0 : ℝ) angle,
    p = squareFlip flipX flipY (targetP t)}

def cornerArcHull : Set Plane := convexHull ℝ cornerArcs

theorem cornerArcs_subset_of_unitSquare_cover {K : Set Plane}
    (hK : IsTranslationCover K) (hs : InUnitSquare K) : cornerArcs ⊆ K := by
  rintro p ⟨flipX, flipY, t, ht, rfl⟩
  have hdiam := (fivePointTarget_unitDiameter t ht).isometry_image (isometry_squareFlip flipX flipY)
  have hsub := target_subset_of_unitSquare_cover hK hs hdiam
    (flipped_fivePointTarget_spans flipX flipY t)
  apply hsub
  exact ⟨targetP t, by simp [fivePointTarget], rfl⟩

/-- Every convex translation cover contained in the unit square contains the
convex hull of the four candidate corner arcs. -/
theorem cornerArcHull_subset_of_unitSquare_cover {K : Set Plane}
    (hconv : Convex ℝ K) (hK : IsTranslationCover K) (hs : InUnitSquare K) :
    cornerArcHull ⊆ K :=
  convexHull_min (cornerArcs_subset_of_unitSquare_cover hK hs) hconv

end WidthOne
end TranslationCover
