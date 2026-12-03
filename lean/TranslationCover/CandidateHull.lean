import TranslationCover.CandidateArea
import TranslationCover.SectionRepresentation

/-! # Identification of the four-arc convex hull with the coordinate candidate -/

noncomputable section
open Set Real

namespace TranslationCover
open WidthOne

theorem cornerArcs_subset_truncatedSquare : cornerArcs ⊆ truncatedSquare := by
  rintro p ⟨fx, fy, t, ht, rfl⟩
  have hz := (abscissae_unit_interval t ht).1
  have hu := candidateUpper_leftAbscissa t ht
  have hc := cos_ge_half t ht
  cases fx <;> cases fy <;>
    simp only [truncatedSquare, sectionBody, mem_setOf_eq, squareFlip, targetP,
      Bool.false_eq_true, if_false, if_true, point_zero, point_one, candidateUpper_symm, hu] <;>
    (repeat' constructor) <;> linarith [hz.1, hz.2]

theorem cornerArcHull_subset_truncatedSquare : cornerArcHull ⊆ truncatedSquare :=
  convexHull_min cornerArcs_subset_truncatedSquare truncatedSquare_convex

def candidateBoundaryPoint (flipY : Bool) (x : ℝ) : Plane :=
  point x (if flipY then 1 - candidateUpper x else candidateUpper x)

lemma leftAbscissa_surjective {x : ℝ} (hx : x ∈ Icc (0 : ℝ) candidateC) :
    ∃ t ∈ Icc (0 : ℝ) angle, leftAbscissa t = x := by
  have h := intermediate_value_Icc' angle_nonneg continuous_leftAbscissa.continuousOn
  have hx' : x ∈ Icc (leftAbscissa angle) (leftAbscissa 0) := by
    simpa only [leftAbscissa_angle, leftAbscissa_zero] using hx
  exact h hx'

lemma candidateBoundary_left_mem_hull (flipY : Bool) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) candidateC) : candidateBoundaryPoint flipY x ∈ cornerArcHull := by
  obtain ⟨t, ht, rfl⟩ := leftAbscissa_surjective hx
  have hm : squareFlip false flipY (targetP t) ∈ cornerArcHull :=
    subset_convexHull ℝ cornerArcs ⟨false, flipY, t, ht, rfl⟩
  simpa only [candidateBoundaryPoint, candidateUpper_leftAbscissa t ht, squareFlip,
    Bool.false_eq_true, if_false, targetP, point_zero, point_one] using hm

lemma candidateBoundary_right_mem_hull (flipY : Bool) {x : ℝ}
    (hx : x ∈ Icc candidateB (1 : ℝ)) : candidateBoundaryPoint flipY x ∈ cornerArcHull := by
  have hx' : 1 - x ∈ Icc (0 : ℝ) candidateC := by
    dsimp [candidateC]
    constructor <;> linarith [hx.1, hx.2]
  obtain ⟨t, ht, he⟩ := leftAbscissa_surjective hx'
  have hxval : x = 1 - leftAbscissa t := by linarith
  have hm : squareFlip true flipY (targetP t) ∈ cornerArcHull :=
    subset_convexHull ℝ cornerArcs ⟨true, flipY, t, ht, rfl⟩
  rw [hxval]
  simpa only [candidateBoundaryPoint, candidateUpper_symm,
    candidateUpper_leftAbscissa t ht, squareFlip, if_true, targetP, point_zero, point_one] using hm

lemma horizontalFiber_convex {K : Set Plane} (hconv : Convex ℝ K) (y : ℝ) :
    Convex ℝ {x : ℝ | point x y ∈ K} := by
  intro x hx z hz a b ha hb hab
  change point (a * x + b * z) y ∈ K
  have hm := hconv hx hz ha hb hab
  convert hm using 1
  ext i
  fin_cases i
  · simp [point]
  · simp [point]
    nlinarith [congrArg (fun r : ℝ => r * y) hab]

lemma candidateBoundary_central_mem_hull (flipY : Bool) {x : ℝ}
    (hx : x ∈ Icc candidateC candidateB) : candidateBoundaryPoint flipY x ∈ cornerArcHull := by
  let y : ℝ := if flipY then 0 else 1
  have hc : point candidateC y ∈ cornerArcHull := by
    have h := candidateBoundary_left_mem_hull flipY ⟨candidateC_nonneg, le_rfl⟩
    simpa only [candidateBoundaryPoint, candidateUpper_central ⟨le_rfl, candidateC_le_B⟩,
      sub_self, y] using h
  have hb : point candidateB y ∈ cornerArcHull := by
    have h := candidateBoundary_right_mem_hull flipY ⟨le_rfl, candidateB_bounds.2.le⟩
    simpa only [candidateBoundaryPoint, candidateUpper_central ⟨candidateC_le_B, le_rfl⟩,
      sub_self, y] using h
  have hm := (horizontalFiber_convex (convex_convexHull ℝ cornerArcs) y).ordConnected.out hc hb hx
  simpa only [candidateBoundaryPoint, candidateUpper_central hx, sub_self, y] using hm

theorem candidateBoundary_mem_hull (flipY : Bool) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) : candidateBoundaryPoint flipY x ∈ cornerArcHull := by
  by_cases hl : x ≤ candidateC
  · exact candidateBoundary_left_mem_hull flipY ⟨hx.1, hl⟩
  by_cases hr : x ≤ candidateB
  · exact candidateBoundary_central_mem_hull flipY ⟨le_of_not_ge hl, hr⟩
  · exact candidateBoundary_right_mem_hull flipY ⟨le_of_not_ge hr, hx.2⟩

theorem truncatedSquare_subset_cornerArcHull : truncatedSquare ⊆ cornerArcHull := by
  intro p hp
  have hx : p 0 ∈ Icc (0 : ℝ) 1 := ⟨hp.1, hp.2.1⟩
  have ht : candidateUpper (p 0) ∈ verticalFiber cornerArcHull (p 0) :=
    candidateBoundary_mem_hull false hx
  have hb : 1 - candidateUpper (p 0) ∈ verticalFiber cornerArcHull (p 0) :=
    candidateBoundary_mem_hull true hx
  have hbetween : p 1 ∈ Icc (1 - candidateUpper (p 0)) (candidateUpper (p 0)) := by
    have hlo := hp.2.2.1
    change -(candidateUpper (p 0) - 1) ≤ p 1 at hlo
    exact ⟨by linarith, hp.2.2.2⟩
  have h := (verticalFiber_convex (convex_convexHull ℝ cornerArcs) (p 0)).ordConnected.out hb ht hbetween
  change point (p 0) (p 1) ∈ cornerArcHull at h
  simpa only [point_coordinates] using h

theorem cornerArcHull_eq_truncatedSquare : cornerArcHull = truncatedSquare :=
  subset_antisymm cornerArcHull_subset_truncatedSquare truncatedSquare_subset_cornerArcHull

/-- The coordinate-defined candidate is forced inside every convex translation
cover contained in the unit square. -/
theorem truncatedSquare_subset_of_unitSquare_cover {K : Set Plane}
    (hconv : Convex ℝ K) (hK : IsTranslationCover K) (hs : InUnitSquare K) :
    truncatedSquare ⊆ K := by
  rw [← cornerArcHull_eq_truncatedSquare]
  exact cornerArcHull_subset_of_unitSquare_cover hconv hK hs

end TranslationCover
