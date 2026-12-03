import TranslationCover.ArcGeometricEstimate
import TranslationCover.LargeWidthGeometry

/-!
# Strictness with the geometric end estimates discharged

These theorems connect the actual arc and difference-disk estimates to the
area.  The central estimate is left explicit so the final analytic module can
be connected without duplicating the convex-geometric normalization.
-/

noncomputable section
open Set Metric MeasureTheory
open scoped Pointwise

namespace TranslationCover

theorem strict_small_width_of_central {f g : ℝ → ℝ} {d : ℝ}
    (hd : 0 < d) (hdmax : d ≤ 5 / 24)
    (hK : IsConvexTranslationCover (sectionBody f g (1 + d)))
    (hfc : ContinuousOn f (Icc 0 (1 + d)))
    (hgc : ContinuousOn g (Icc 0 (1 + d)))
    (hf : ConcaveOn ℝ (Icc 0 (1 + d)) f)
    (hg : ConcaveOn ℝ (Icc 0 (1 + d)) g)
    (hfn : ∀ x ∈ Icc (0 : ℝ) (1 + d), 0 ≤ f x)
    (hgn : ∀ x ∈ Icc (0 : ℝ) (1 + d), 0 ≤ g x)
    (hdiff : closedBall (0 : Plane) (1 + d) ⊆
      sectionBody f g (1 + d) - sectionBody f g (1 + d))
    (hcentral : (29 / 250 + 3 / 5 * min d (1 / 6)) * (sectionMaximum f g d - 1) +
      29 / 250 * (Sliding.windowMaximum (fun x => f x + g x) d (1 / 2) - 1) ≤
        slidingExcess f g d) :
    optimalArea < area (sectionBody f g (1 + d)) := by
  have hheight := sectionMaximum_ge_width hd.le hfc hgc hdiff
  have harc := Alignment.geometric_arc_bound hd hdmax hK hfc hgc hf hg hfn hgn hheight
  exact strict_small_width_of_central_and_arc hd hdmax hK.1 hfc hgc hf hg
    (fun x hx => add_nonneg (hfn x hx) (hgn x hx)) hK.2.2 hdiff hcentral harc

theorem strict_intermediate_width_of_central {f g : ℝ → ℝ} {d : ℝ}
    (hdmin : 5 / 24 ≤ d) (hdmax : d ≤ 3 / 10)
    (hc : IsCompact (sectionBody f g (1 + d)))
    (hfc : ContinuousOn f (Icc 0 (1 + d)))
    (hgc : ContinuousOn g (Icc 0 (1 + d)))
    (hf : ConcaveOn ℝ (Icc 0 (1 + d)) f)
    (hg : ConcaveOn ℝ (Icc 0 (1 + d)) g)
    (hn : ∀ x ∈ Icc (0 : ℝ) (1 + d), 0 ≤ f x + g x)
    (hdiff : closedBall (0 : Plane) (1 + d) ⊆
      sectionBody f g (1 + d) - sectionBody f g (1 + d))
    (hcentral : (29 / 125 + 3 / 10 * d) * (sectionMaximum f g d - 1) ≤
      slidingExcess f g d) :
    optimalArea < area (sectionBody f g (1 + d)) := by
  have hd : 0 ≤ d := by linarith
  have hheight := sectionMaximum_ge_width hd hfc hgc hdiff
  have hdisk := EndDisk.diskIntegral_le_endMaximumCorrection f g d hd hfc hgc hf hg hdiff
  have hstrict := DiskIntegral.large_parameter_positive_of_estimates d
    (sectionMaximum f g d - 1) (slidingExcess f g d)
    (Sliding.endMaximumCorrection (fun x => f x + g x) d)
    hdmin hdmax (by linarith) hcentral hdisk
  have hidentity := Sliding.sliding_area_identity_intrinsic (fun x => f x + g x) d
    hd (hfc.add hgc) (hf.add hg)
  have harea := section_integral_le_area (by linarith) hfc hgc hn hc
  unfold slidingExcess sectionMaximum at hstrict
  linarith

end TranslationCover
