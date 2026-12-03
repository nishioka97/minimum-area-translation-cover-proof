import TranslationCover.MainStatement
import TranslationCover.WidthOne
import TranslationCover.FivePointTarget

/-! # The explicit truncated-square candidate: continuity, convexity and compactness -/

noncomputable section
open Set Real Metric

namespace TranslationCover

lemma candidateB_sq : candidateB ^ 2 = (3 / 4 : ℝ) := by
  dsimp [candidateB]
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

lemma candidateB_nonneg : 0 ≤ candidateB := by dsimp [candidateB]; positivity

lemma candidateB_bounds : (1 / 2 : ℝ) < candidateB ∧ candidateB < 1 := by
  have h := candidateB_sq
  have hn := candidateB_nonneg
  constructor <;> nlinarith

lemma candidateC_nonneg : 0 ≤ candidateC := by
  dsimp [candidateC]
  linarith [candidateB_bounds.2]

lemma candidateC_le_B : candidateC ≤ candidateB := by
  dsimp [candidateC]
  linarith [candidateB_bounds.1]

def candidateArc (v : ℝ) : ℝ := candidateB * v + Real.sqrt (1 - v^2) / 2
def candidateClamp (x : ℝ) : ℝ := max candidateB (max x (1 - x))

lemma candidateArc_at_B : candidateArc candidateB = 1 := by
  have hb := candidateB_sq
  have hs : Real.sqrt (1 - candidateB^2) = (1 / 2 : ℝ) := by rw [hb]; norm_num
  dsimp [candidateArc]
  rw [hs]
  nlinarith

lemma candidateArc_at_one : candidateArc 1 = candidateB := by simp [candidateArc]

/-- A single continuous formula for the three pieces of the candidate boundary. -/
theorem candidateUpper_eq_arc_clamp (x : ℝ) :
    candidateUpper x = candidateArc (candidateClamp x) := by
  unfold candidateUpper candidateClamp
  split_ifs with hl hr
  · have h1 : candidateB ≤ 1 - x := by dsimp [candidateC] at hl; linarith
    have hx : x ≤ 1 - x := by
      dsimp [candidateC] at hl
      linarith [candidateB_bounds.1]
    rw [max_eq_right hx, max_eq_right h1]
    rfl
  · have h1 : 1 - x ≤ candidateB := by dsimp [candidateC] at hl; linarith
    rw [max_eq_left (max_le hr h1), candidateArc_at_B]
  · have hx : 1 - x ≤ x := by linarith [candidateB_bounds.1]
    rw [max_eq_left hx, max_eq_right (le_of_not_ge hr)]
    rfl

theorem candidateUpper_continuous : Continuous candidateUpper := by
  have he : candidateUpper = fun x => candidateArc (candidateClamp x) :=
    funext candidateUpper_eq_arc_clamp
  rw [he]
  unfold candidateArc candidateClamp
  fun_prop

lemma candidateUpper_symm (x : ℝ) : candidateUpper (1 - x) = candidateUpper x := by
  simp only [candidateUpper_eq_arc_clamp, candidateClamp]
  congr 2
  have he : 1 - (1 - x) = x := by ring
  rw [he, max_comm]

lemma candidateClamp_mem {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    candidateClamp x ∈ Icc candidateB 1 := by
  refine ⟨le_max_left _ _, ?_⟩
  exact max_le candidateB_bounds.2.le (max_le hx.2 (by linarith [hx.1]))

lemma one_sub_sq_nonneg_of_B_Icc {x : ℝ} (hx : x ∈ Icc candidateB 1) : 0 ≤ 1 - x^2 := by
  have hx0 := candidateB_nonneg.trans hx.1
  nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hx.2)]

lemma semicircle_concave_B :
    ConcaveOn ℝ (Icc candidateB 1) (fun x : ℝ => Real.sqrt (1 - x^2)) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy a b ha hb hab
  have hxrad := one_sub_sq_nonneg_of_B_Icc hx
  have hyrad := one_sub_sq_nonneg_of_B_Icc hy
  have hs := Real.strictConcaveOn_sqrt.concaveOn.2 hxrad hyrad ha hb hab
  simp only [smul_eq_mul] at hs ⊢
  have he : 1 - (a * x + b * y)^2 - (a * (1 - x^2) + b * (1 - y^2)) =
      a * b * (x - y)^2 := by
    have hbe : b = 1 - a := by linarith
    rw [hbe]
    ring
  have hrad : a * (1 - x^2) + b * (1 - y^2) ≤ 1 - (a * x + b * y)^2 := by
    have hp := mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))
    linarith
  exact hs.trans (Real.sqrt_le_sqrt hrad)

lemma candidateArc_concave : ConcaveOn ℝ (Icc candidateB 1) candidateArc := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy a b ha hb hab
  have hs := semicircle_concave_B.2 hx hy ha hb hab
  simp only [smul_eq_mul] at hs ⊢
  dsimp [candidateArc]
  nlinarith

lemma semicircle_le_half {x : ℝ} (hx : x ∈ Icc candidateB 1) :
    Real.sqrt (1 - x^2) ≤ (1 / 2 : ℝ) := by
  rw [Real.sqrt_le_iff]
  constructor
  · norm_num
  · have hprod := mul_nonneg (sub_nonneg.mpr hx.1) (add_nonneg
      (candidateB_nonneg.trans hx.1) candidateB_nonneg)
    nlinarith [candidateB_sq]

lemma candidateArc_antitone : AntitoneOn candidateArc (Icc candidateB 1) := by
  intro x hx y hy hxy
  have hx0 := candidateB_nonneg.trans hx.1
  have hy0 := candidateB_nonneg.trans hy.1
  have hradx := one_sub_sq_nonneg_of_B_Icc hx
  have hrady := one_sub_sq_nonneg_of_B_Icc hy
  have hsx := Real.sq_sqrt hradx
  have hsy := Real.sq_sqrt hrady
  have hsle : Real.sqrt (1 - y^2) ≤ Real.sqrt (1 - x^2) := by
    apply Real.sqrt_le_sqrt
    nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (add_nonneg hx0 hy0)]
  have hsum : Real.sqrt (1 - x^2) + Real.sqrt (1 - y^2) ≤ 1 := by
    linarith [semicircle_le_half hx, semicircle_le_half hy]
  have hsmall := mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hsle)
  have hbig := mul_le_mul_of_nonneg_left
    (show 2 * candidateB ≤ x + y by linarith [hx.1, hy.1]) (sub_nonneg.mpr hxy)
  dsimp [candidateArc]
  nlinarith

lemma candidateUpper_bounds {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    candidateB ≤ candidateUpper x ∧ candidateUpper x ≤ 1 := by
  have hm := candidateClamp_mem hx
  have hb : candidateB ∈ Icc candidateB (1 : ℝ) := ⟨le_rfl, candidateB_bounds.2.le⟩
  have h1 : (1 : ℝ) ∈ Icc candidateB 1 := ⟨candidateB_bounds.2.le, le_rfl⟩
  rw [candidateUpper_eq_arc_clamp]
  constructor
  · simpa only [candidateArc_at_one] using candidateArc_antitone hm h1 hm.2
  · simpa only [candidateArc_at_B] using candidateArc_antitone hb hm hm.1

lemma candidateClamp_convex : ConvexOn ℝ (Icc (0 : ℝ) 1) candidateClamp := by
  have hr : ConvexOn ℝ (Icc (0 : ℝ) 1) (fun x : ℝ => 1 - x) :=
    (convexOn_const 1 (convex_Icc _ _)).sub (concaveOn_id (convex_Icc _ _))
  exact (convexOn_const candidateB (convex_Icc _ _)).sup
    ((convexOn_id (convex_Icc _ _)).sup hr)

theorem candidateUpper_concave : ConcaveOn ℝ (Icc (0 : ℝ) 1) candidateUpper := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul, candidateUpper_eq_arc_clamp]
  have hcx := candidateClamp_mem hx
  have hcy := candidateClamp_mem hy
  have hcombo := (convex_Icc candidateB 1) hcx hcy ha hb hab
  have hxy := (convex_Icc (0 : ℝ) 1) hx hy ha hb hab
  have hcm := candidateClamp_mem hxy
  have hc := candidateClamp_convex.2 hx hy ha hb hab
  have hs := candidateArc_concave.2 hcx hcy ha hb hab
  simp only [smul_eq_mul] at hcombo hxy hcm hc hs
  exact hs.trans (candidateArc_antitone hcm hcombo hc)

theorem sectionBody_convex_of_concave {f g : ℝ → ℝ} {L : ℝ}
    (hf : ConcaveOn ℝ (Icc (0 : ℝ) L) f)
    (hg : ConcaveOn ℝ (Icc (0 : ℝ) L) g) : Convex ℝ (sectionBody f g L) := by
  intro p hp q hq a b ha hb hab
  have hpI : p 0 ∈ Icc (0 : ℝ) L := ⟨hp.1, hp.2.1⟩
  have hqI : q 0 ∈ Icc (0 : ℝ) L := ⟨hq.1, hq.2.1⟩
  have hx := (convex_Icc (0 : ℝ) L) hpI hqI ha hb hab
  have hupper := hf.2 hpI hqI ha hb hab
  have hlower := hg.2 hpI hqI ha hb hab
  simp only [smul_eq_mul] at hx hupper hlower
  change 0 ≤ a * p 0 + b * q 0 ∧ a * p 0 + b * q 0 ≤ L ∧
    -g (a * p 0 + b * q 0) ≤ a * p 1 + b * q 1 ∧
      a * p 1 + b * q 1 ≤ f (a * p 0 + b * q 0)
  have hu1 := mul_le_mul_of_nonneg_left hp.2.2.2 ha
  have hu2 := mul_le_mul_of_nonneg_left hq.2.2.2 hb
  have hl1 := mul_le_mul_of_nonneg_left hp.2.2.1 ha
  have hl2 := mul_le_mul_of_nonneg_left hq.2.2.1 hb
  exact ⟨hx.1, hx.2, by linarith, by linarith⟩

theorem truncatedSquare_convex : Convex ℝ truncatedSquare := by
  apply sectionBody_convex_of_concave candidateUpper_concave
  simpa only [sub_eq_add_neg] using candidateUpper_concave.add_const (-1)

theorem truncatedSquare_in_unitSquare : InUnitSquare truncatedSquare := by
  intro p hp
  have hbound := candidateUpper_bounds ⟨hp.1, hp.2.1⟩
  change 0 ≤ p 0 ∧ p 0 ≤ 1 ∧ 0 ≤ p 1 ∧ p 1 ≤ 1
  have hlo := hp.2.2.1
  change -(candidateUpper (p 0) - 1) ≤ p 1 at hlo
  exact ⟨hp.1, hp.2.1, by linarith [hbound.2], hp.2.2.2.trans hbound.2⟩

theorem truncatedSquare_closed : IsClosed truncatedSquare := by
  change IsClosed {p : Plane | 0 ≤ p 0 ∧ p 0 ≤ 1 ∧
    -(candidateUpper (p 0) - 1) ≤ p 1 ∧ p 1 ≤ candidateUpper (p 0)}
  simp only [setOf_and]
  have h0 : Continuous (fun p : Plane => p 0) := by fun_prop
  have h1 : Continuous (fun p : Plane => p 1) := by fun_prop
  have hF : Continuous (fun p : Plane => candidateUpper (p 0)) := candidateUpper_continuous.comp h0
  exact (isClosed_le continuous_const h0).inter
    ((isClosed_le h0 continuous_const).inter
      ((isClosed_le (hF.sub continuous_const).neg h1).inter (isClosed_le h1 hF)))

theorem truncatedSquare_compact : IsCompact truncatedSquare := by
  apply Metric.isCompact_iff_isClosed_bounded.mpr
  refine ⟨truncatedSquare_closed, (Metric.isBounded_iff_subset_closedBall (point 0 0)).mpr ⟨2, ?_⟩⟩
  intro p hp
  have hs := truncatedSquare_in_unitSquare p hp
  rw [mem_closedBall, ← point_coordinates p, dist_point, Real.sqrt_le_iff]
  constructor
  · norm_num
  · simp only [sub_zero]
    have h0 := mul_nonneg hs.1 (sub_nonneg.mpr hs.2.1)
    have h1 := mul_nonneg hs.2.2.1 (sub_nonneg.mpr hs.2.2.2)
    nlinarith

end TranslationCover
