import TranslationCover.EndDisk
import TranslationCover.TargetGeometry

/-! # Paired inequalities for the actual sliding maximum -/

noncomputable section
open Set

namespace TranslationCover

theorem cross_section_shift_of_fits {f g : ℝ → ℝ} {Y : Set Plane} {d : ℝ}
    {l r p q : Plane} (hl : l ∈ Y) (hr : r ∈ Y)
    (hl0 : l 0 = 0) (hr0 : r 0 = 1)
    (hp : p ∈ Y) (hq : q ∈ Y)
    (hfit : FitsByTranslation Y (sectionBody f g (1 + d))) :
    ∃ u ∈ Icc (0 : ℝ) d, p 1 - q 1 ≤ f (p 0 + u) + g (q 0 + u) := by
  obtain ⟨t, ht⟩ := hfit
  have hleft := (ht l hl).1
  have hright := (ht r hr).2.1
  change 0 ≤ l 0 + t 0 at hleft
  change r 0 + t 0 ≤ 1 + d at hright
  rw [hl0] at hleft
  rw [hr0] at hright
  refine ⟨t 0, ⟨by linarith, by linarith⟩, ?_⟩
  have hup := (ht p hp).2.2.2
  have hlo := (ht q hq).2.2.1
  change p 1 + t 1 ≤ f (p 0 + t 0) at hup
  change -g (q 0 + t 0) ≤ q 1 + t 1 at hlo
  linarith

theorem paired_sliding_of_target {f g : ℝ → ℝ} {d : ℝ} (hd : 0 ≤ d)
    (hfc : ContinuousOn f (Icc 0 (1 + d)))
    (hgc : ContinuousOn g (Icc 0 (1 + d)))
    (hf : ConcaveOn ℝ (Icc 0 (1 + d)) f)
    (hg : ConcaveOn ℝ (Icc 0 (1 + d)) g)
    {Y : Set Plane} (hK : IsTranslationCover (sectionBody f g (1 + d)))
    (hY : UnitDiameter Y) {l r p q : Plane}
    (hl : l ∈ Y) (hr : r ∈ Y) (hl0 : l 0 = 0) (hr0 : r 0 = 1)
    (hp : p ∈ Y) (hq : q ∈ Y)
    (hp0 : p 0 ∈ Icc (0 : ℝ) 1) (hq0 : q 0 ∈ Icc (0 : ℝ) 1) :
    2 * (p 1 - q 1) ≤ Sliding.windowMaximum (fun x => f x + g x) d (p 0) +
      Sliding.windowMaximum (fun x => f x + g x) d (q 0) := by
  obtain ⟨u, hu, hfirst⟩ := cross_section_shift_of_fits
    hl hr hl0 hr0 hp hq (hK Y hY)
  have hYr := hY.isometry_image isometry_reflectVertical
  obtain ⟨v, hv, hsecond⟩ := cross_section_shift_of_fits
    (Y := reflectVertical '' Y) (l := reflectVertical l) (r := reflectVertical r)
    (p := reflectVertical q) (q := reflectVertical p)
    ⟨l, hl, rfl⟩ ⟨r, hr, rfl⟩
    (by simpa [reflectVertical] using hl0)
    (by simpa [reflectVertical] using hr0)
    ⟨q, hq, rfl⟩ ⟨p, hp, rfl⟩ (hK _ hYr)
  simp only [reflectVertical, point_zero, point_one] at hsecond
  have hin {x s : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) d) :
      x + s ∈ Icc (0 : ℝ) (1 + d) := ⟨by linarith [hx.1, hs.1], by linarith [hx.2, hs.2]⟩
  obtain ⟨m, hm, hmax⟩ := Sliding.exists_maximizer (fun x => f x + g x)
    (1 + d) (by linarith) (hfc.add hgc)
  have hbound {x s : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) d) :
      f (x + s) + g (x + s) ≤ Sliding.windowMaximum (fun x => f x + g x) d x := by
    have he := Sliding.windowValue_isGreatest (fun x => f x + g x)
      (1 + d) d m x (hf.add hg) hm hmax hd hx.1 (by linarith [hx.2])
    rw [Sliding.windowMaximum, he.csSup_eq]
    exact he.2 ⟨x + s, ⟨by linarith [hs.1], by linarith [hs.2]⟩, rfl⟩
  rcases le_total (p 0) (q 0) with hpq | hqp
  · rcases le_total u v with huv | hvu
    · have hre := EndDisk.concave_rearrangement hf (hin hp0 hu) (hin hq0 hv)
        (c := p 0 + v) (e := q 0 + u)
        (by linarith) (by linarith) (by linarith) (by linarith) (by ring)
      linarith [hbound hp0 hv, hbound hq0 hu]
    · have hre := EndDisk.concave_rearrangement hg (hin hp0 hv) (hin hq0 hu)
        (c := p 0 + u) (e := q 0 + v)
        (by linarith) (by linarith) (by linarith) (by linarith) (by ring)
      linarith [hbound hp0 hu, hbound hq0 hv]
  · rcases le_total u v with huv | hvu
    · have hre := EndDisk.concave_rearrangement hg (hin hq0 hu) (hin hp0 hv)
        (c := q 0 + v) (e := p 0 + u)
        (by linarith) (by linarith) (by linarith) (by linarith) (by ring)
      linarith [hbound hp0 hu, hbound hq0 hv]
    · have hre := EndDisk.concave_rearrangement hf (hin hq0 hv) (hin hp0 hu)
        (c := q 0 + u) (e := p 0 + v)
        (by linarith) (by linarith) (by linarith) (by linarith) (by ring)
      linarith [hbound hp0 hv, hbound hq0 hu]

open WidthOne

/-- The two inequalities of Lemma 4.2 follow from explicit finite targets. -/
theorem sliding_cover_pairs {f g : ℝ → ℝ} {d : ℝ} (hd : 0 ≤ d)
    (hfc : ContinuousOn f (Icc 0 (1 + d)))
    (hgc : ContinuousOn g (Icc 0 (1 + d)))
    (hf : ConcaveOn ℝ (Icc 0 (1 + d)) f)
    (hg : ConcaveOn ℝ (Icc 0 (1 + d)) g)
    (hK : IsTranslationCover (sectionBody f g (1 + d)))
    (t : ℝ) (ht : t ∈ Icc 0 angle) :
    2 * Real.cos t ≤ Sliding.windowMaximum (fun x => f x + g x) d (leftAbscissa t) +
      Sliding.windowMaximum (fun x => f x + g x) d (centerAbscissa t) ∧
    2 * Real.cos t ≤ Sliding.windowMaximum (fun x => f x + g x) d (1 - leftAbscissa t) +
      Sliding.windowMaximum (fun x => f x + g x) d (1 - centerAbscissa t) := by
  have habs := abscissae_unit_interval t ht
  constructor
  · simpa using paired_sliding_of_target hd hfc hgc hf hg hK
      (fourPointTarget_unitDiameter t ht) (targetX_mem t) (targetT_mem t)
      (targetX_zero t) (targetT_zero t) (targetP_mem t) (targetQ_mem t)
      habs.1 habs.2.1
  · have hr := (fourPointTarget_unitDiameter t ht).isometry_image isometry_reflectHorizontal
    have h := paired_sliding_of_target hd hfc hgc hf hg hK hr
      (l := reflectHorizontal (targetT t)) (r := reflectHorizontal (targetX t))
      (p := reflectHorizontal (targetP t)) (q := reflectHorizontal (targetQ t))
      ⟨_, targetT_mem t, rfl⟩ ⟨_, targetX_mem t, rfl⟩
      (by simp [reflectHorizontal]) (by simp [reflectHorizontal])
      ⟨_, targetP_mem t, rfl⟩ ⟨_, targetQ_mem t, rfl⟩
      (by simpa [reflectHorizontal] using habs.2.2.1)
      (by simpa [reflectHorizontal] using habs.2.2.2)
    simpa [reflectHorizontal] using h

/-- The sliding integral is at least the candidate area for every width. -/
theorem sliding_cover_integral_lower_bound {f g : ℝ → ℝ} {d : ℝ} (hd : 0 ≤ d)
    (hfc : ContinuousOn f (Icc 0 (1 + d)))
    (hgc : ContinuousOn g (Icc 0 (1 + d)))
    (hf : ConcaveOn ℝ (Icc 0 (1 + d)) f)
    (hg : ConcaveOn ℝ (Icc 0 (1 + d)) g)
    (hK : IsTranslationCover (sectionBody f g (1 + d))) :
    optimalArea ≤ ∫ x in (0 : ℝ)..1, Sliding.windowMaximum (fun x => f x + g x) d x := by
  obtain ⟨m, hm, hmax⟩ := Sliding.exists_maximizer (fun x => f x + g x)
    (1 + d) (by linarith) (hfc.add hgc)
  have hV := Sliding.windowMaximum_continuousOn (fun x => f x + g x) d m
    hd (hfc.add hgc) (hf.add hg) hm hmax
  have hVc := Sliding.windowMaximum_concaveOn (fun x => f x + g x) d m
    hd (hf.add hg) hm hmax
  exact concave_paired_section_lower_bound _ hV hVc
    (fun t ht => (sliding_cover_pairs hd hfc hgc hf hg hK t ht).1)
    (fun t ht => (sliding_cover_pairs hd hfc hgc hf hg hK t ht).2)

theorem sliding_middle_ge_one {f g : ℝ → ℝ} {d : ℝ} (hd : 0 ≤ d)
    (hfc : ContinuousOn f (Icc 0 (1 + d)))
    (hgc : ContinuousOn g (Icc 0 (1 + d)))
    (hf : ConcaveOn ℝ (Icc 0 (1 + d)) f)
    (hg : ConcaveOn ℝ (Icc 0 (1 + d)) g)
    (hK : IsTranslationCover (sectionBody f g (1 + d))) :
    1 ≤ Sliding.windowMaximum (fun x => f x + g x) d (1 / 2) := by
  obtain ⟨m, hm, hmax⟩ := Sliding.exists_maximizer (fun x => f x + g x)
    (1 + d) (by linarith) (hfc.add hgc)
  have hVc := Sliding.windowMaximum_concaveOn (fun x => f x + g x) d m
    hd (hf.add hg) hm hmax
  apply central_bound_of_concave hVc
    (fun t ht => (sliding_cover_pairs hd hfc hgc hf hg hK t ht).1)
    (fun t ht => (sliding_cover_pairs hd hfc hgc hf hg hK t ht).2)
  exact ⟨corner_le_half, by have := corner_le_half; unfold corner at this; linarith⟩

end TranslationCover
