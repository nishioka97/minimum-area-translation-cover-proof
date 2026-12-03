import TranslationCover.Basic

/-!
# Translation placements and vertical sections

The section body has vertical section `[-g(x), f(x)]` over `[0,L]`.
The paired-section inequality is derived here from the covering property and
the diameter of a target, rather than assumed as a geometric axiom.
-/

noncomputable section

open Set Metric MeasureTheory

namespace TranslationCover

def sectionBody (f g : ℝ → ℝ) (L : ℝ) : Set Plane :=
  {p | 0 ≤ p 0 ∧ p 0 ≤ L ∧ -g (p 0) ≤ p 1 ∧ p 1 ≤ f (p 0)}

theorem horizontal_shift_zero {f g : ℝ → ℝ} {Y : Set Plane}
    {l r t : Plane} (hl : l ∈ Y) (hr : r ∈ Y)
    (hl0 : l 0 = 0) (hr0 : r 0 = 1)
    (ht : ∀ y ∈ Y, y + t ∈ sectionBody f g 1) : t 0 = 0 := by
  have hleft := (ht l hl).1
  have hright := (ht r hr).2.1
  change 0 ≤ l 0 + t 0 at hleft
  change r 0 + t 0 ≤ 1 at hright
  rw [hl0] at hleft
  rw [hr0] at hright
  linarith

theorem cross_section_bound_of_fits {f g : ℝ → ℝ} {Y : Set Plane}
    {l r p q : Plane} (hl : l ∈ Y) (hr : r ∈ Y)
    (hl0 : l 0 = 0) (hr0 : r 0 = 1)
    (hp : p ∈ Y) (hq : q ∈ Y)
    (hfit : FitsByTranslation Y (sectionBody f g 1)) :
    p 1 - q 1 ≤ f (p 0) + g (q 0) := by
  obtain ⟨t, ht⟩ := hfit
  have hzero := horizontal_shift_zero hl hr hl0 hr0 ht
  have hup := (ht p hp).2.2.2
  have hlo := (ht q hq).2.2.1
  change p 1 + t 1 ≤ f (p 0 + t 0) at hup
  change -g (q 0 + t 0) ≤ q 1 + t 1 at hlo
  simp only [hzero, add_zero] at hup hlo
  linarith

/-- A target and its reflection force the paired section inequality. -/
theorem paired_sections_of_target {f g : ℝ → ℝ} {Y : Set Plane}
    (hK : IsTranslationCover (sectionBody f g 1)) (hY : UnitDiameter Y)
    {l r p q : Plane} (hl : l ∈ Y) (hr : r ∈ Y)
    (hl0 : l 0 = 0) (hr0 : r 0 = 1) (hp : p ∈ Y) (hq : q ∈ Y) :
    2 * (p 1 - q 1) ≤ (f (p 0) + g (p 0)) + (f (q 0) + g (q 0)) := by
  have hfirst := cross_section_bound_of_fits hl hr hl0 hr0 hp hq (hK Y hY)
  let Yr := reflectVertical '' Y
  have hYr : UnitDiameter Yr := hY.isometry_image isometry_reflectVertical
  have hsecond := cross_section_bound_of_fits
    (Y := Yr) (l := reflectVertical l) (r := reflectVertical r)
    (p := reflectVertical q) (q := reflectVertical p)
    ⟨l, hl, rfl⟩ ⟨r, hr, rfl⟩
    (by simpa [reflectVertical] using hl0)
    (by simpa [reflectVertical] using hr0)
    ⟨q, hq, rfl⟩ ⟨p, hp, rfl⟩ (hK Yr hYr)
  simp only [reflectVertical, point_zero, point_one] at hsecond
  linarith

/-- The reflected target supplies the second pair of section inequalities. -/
theorem paired_reflected_sections_of_target {f g : ℝ → ℝ} {Y : Set Plane}
    (hK : IsTranslationCover (sectionBody f g 1)) (hY : UnitDiameter Y)
    {l r p q : Plane} (hl : l ∈ Y) (hr : r ∈ Y)
    (hl0 : l 0 = 0) (hr0 : r 0 = 1) (hp : p ∈ Y) (hq : q ∈ Y) :
    2 * (p 1 - q 1) ≤
      (f (1 - p 0) + g (1 - p 0)) + (f (1 - q 0) + g (1 - q 0)) := by
  have hYr := hY.isometry_image isometry_reflectHorizontal
  have h := paired_sections_of_target hK hYr
    (l := reflectHorizontal r) (r := reflectHorizontal l)
    (p := reflectHorizontal p) (q := reflectHorizontal q)
    ⟨r, hr, rfl⟩ ⟨l, hl, rfl⟩
    (by simp [reflectHorizontal, hr0])
    (by simp [reflectHorizontal, hl0])
    ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
  simpa only [reflectHorizontal, point_zero, point_one] using h

end TranslationCover
