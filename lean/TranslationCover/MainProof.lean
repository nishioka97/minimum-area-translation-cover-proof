import TranslationCover.StrictGeometric
import TranslationCover.CentralSliding
import TranslationCover.CandidateFeasibility
import TranslationCover.CandidateUniqueness

/-! # Minimum area and the complete equality classification -/

noncomputable section
open Set Metric MeasureTheory
open scoped Pointwise

namespace TranslationCover

theorem strict_section_cover_width_gt_one {f g : ℝ → ℝ} {d : ℝ}
    (hd : 0 < d)
    (hK : IsConvexTranslationCover (sectionBody f g (1 + d)))
    (hfc : ContinuousOn f (Icc 0 (1 + d)))
    (hgc : ContinuousOn g (Icc 0 (1 + d)))
    (hf : ConcaveOn ℝ (Icc 0 (1 + d)) f)
    (hg : ConcaveOn ℝ (Icc 0 (1 + d)) g)
    (hfn : ∀ x ∈ Icc (0 : ℝ) (1 + d), 0 ≤ f x)
    (hgn : ∀ x ∈ Icc (0 : ℝ) (1 + d), 0 ≤ g x)
    (hdiff : closedBall (0 : Plane) (1 + d) ⊆
      sectionBody f g (1 + d) - sectionBody f g (1 + d)) :
    optimalArea < area (sectionBody f g (1 + d)) := by
  have hheight := sectionMaximum_ge_width hd.le hfc hgc hdiff
  have hleft := fun t ht => (sliding_cover_pairs hd.le hfc hgc hf hg hK.2.2 t ht).1
  have hright := fun t ht => (sliding_cover_pairs hd.le hfc hgc hf hg hK.2.2 t ht).2
  by_cases hsmall : d ≤ 5 / 24
  · have hcentral := CentralAnalysis.sliding_mixed_central (fun x => f x + g x) d hd
      (hfc.add hgc) (hf.add hg) hheight hleft hright
    apply strict_small_width_of_central hd hsmall hK hfc hgc hf hg hfn hgn hdiff
    simpa only [sectionMaximum, slidingExcess, optimalArea, WidthOne.targetArea] using hcentral
  · have hcentral := CentralAnalysis.sliding_uniform_central (fun x => f x + g x) d hd
      (hfc.add hgc) (hf.add hg) hheight hleft hright
    change (29 / 125 + 3 / 10 * min d (3 / 10)) * (sectionMaximum f g d - 1) ≤
      slidingExcess f g d at hcentral
    have hn : ∀ x ∈ Icc (0 : ℝ) (1 + d), 0 ≤ f x + g x :=
      fun x hx => add_nonneg (hfn x hx) (hgn x hx)
    by_cases hmedium : d ≤ 3 / 10
    · rw [min_eq_left hmedium] at hcentral
      exact strict_intermediate_width_of_central (le_of_not_ge hsmall) hmedium
        hK.1 hfc hgc hf hg hn hdiff hcentral
    · rw [min_eq_right (le_of_not_ge hmedium)] at hcentral
      norm_num at hcentral
      exact strict_large_width_of_fixed_central (le_of_not_ge hmedium)
        hK.1 hfc hgc hf hg hn hdiff hcentral

theorem strict_of_minimumWidth_gt_one {K : Set Plane}
    (hK : IsConvexTranslationCover K) (hw : 1 < minimumWidth K) :
    optimalArea < area K := by
  obtain ⟨f, g, hS, ha, hfc, hgc, hf, hg, hfn, hgn, hdiff⟩ :=
    exists_minimumWidth_sections hK
  let d := minimumWidth K - 1
  have hd : 0 < d := by dsimp [d]; linarith
  have hL : minimumWidth K = 1 + d := by dsimp [d]; ring
  rw [hL] at hS ha hfc hgc hf hg hfn hgn hdiff
  rw [← ha]
  exact strict_section_cover_width_gt_one hd hS hfc hgc hf hg hfn hgn hdiff

/-- The sharp area bound for every compact convex translation cover. -/
theorem area_lower_bound {K : Set Plane} (hK : IsConvexTranslationCover K) :
    optimalArea ≤ area K := by
  have hw := minimumWidth_ge_one hK
  rcases hw.eq_or_lt with he | hgt
  · obtain ⟨u, hu, a, hs⟩ := exists_minimumWidth_strip hK.1
    rw [← he] at hs
    exact oriented_unitStrip_cover_lower_bound hK hu hs
  · exact (strict_of_minimumWidth_gt_one hK hgt).le

/-- Equality holds exactly for rigid motions of the explicitly defined candidate. -/
theorem area_eq_iff_congruent_truncatedSquare {K : Set Plane}
    (hK : IsConvexTranslationCover K) :
    area K = optimalArea ↔ Congruent K truncatedSquare := by
  constructor
  · intro heq
    have hw := minimumWidth_ge_one hK
    have hwidth : minimumWidth K = 1 := by
      apply le_antisymm _ hw
      by_contra hn
      have hstrict := strict_of_minimumWidth_gt_one hK (lt_of_not_ge hn)
      linarith
    obtain ⟨u, hu, a, hs⟩ := exists_minimumWidth_strip hK.1
    rw [hwidth] at hs
    exact widthOne_cover_equality_congruent hK ⟨u, hu, a, hs⟩ heq
  · intro hcongr
    exact hcongr.area_eq.trans truncatedSquare_area

/-- The full theorem: feasibility, exact minimum, and uniqueness up to congruence. -/
theorem minimumAreaTranslationCover : MinimumAreaTranslationCoverClaim := by
  refine ⟨truncatedSquare_isConvexTranslationCover, truncatedSquare_area, ?_⟩
  intro K hK
  exact ⟨area_lower_bound hK, area_eq_iff_congruent_truncatedSquare hK⟩

end TranslationCover
