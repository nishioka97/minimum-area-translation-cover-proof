import TranslationCover.SlidingPairs
import TranslationCover.SectionArea

/-!
# A conditional intermediate reduction for strictness

The geometric difference-disk bound, actual sliding maxima, actual integrals,
and Lebesgue area are connected here. The strong central estimate and the
aligned-arc estimate are EXPLICIT HYPOTHESES of this intermediate lemma.
`CentralSliding.lean` and `ArcGeometricEstimate.lean` discharge them from the
geometric conditions; `MainProof.lean` completes the unconditional theorem.
-/

noncomputable section
open Set Metric MeasureTheory
open scoped Pointwise

namespace TranslationCover

def sectionMaximum (f g : ℝ → ℝ) (d : ℝ) : ℝ :=
  sSup ((fun x => f x + g x) '' Icc 0 (1 + d))

def slidingExcess (f g : ℝ → ℝ) (d : ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..1, Sliding.windowMaximum (fun x => f x + g x) d x) - optimalArea

theorem sectionMaximum_ge_width {f g : ℝ → ℝ} {d : ℝ} (hd : 0 ≤ d)
    (hfc : ContinuousOn f (Icc 0 (1 + d)))
    (hgc : ContinuousOn g (Icc 0 (1 + d)))
    (hdiff : closedBall (0 : Plane) (1 + d) ⊆
      sectionBody f g (1 + d) - sectionBody f g (1 + d)) :
    1 + d ≤ sectionMaximum f g d := by
  have hzero : point 0 0 = (0 : Plane) := by ext i; fin_cases i <;> rfl
  have hball : point 0 (1 + d) ∈ closedBall (0 : Plane) (1 + d) := by
    rw [mem_closedBall, ← hzero, dist_point]
    simp [Real.sqrt_sq (by linarith : 0 ≤ 1 + d)]
  obtain ⟨p, hp, q, hq, hpq⟩ := Set.mem_sub.mp (hdiff hball)
  have hx : p 0 = q 0 := by
    have := congrArg (fun v : Plane => v 0) hpq
    change p 0 - q 0 = 0 at this
    linarith
  have hy : p 1 - q 1 = 1 + d := congrArg (fun v : Plane => v 1) hpq
  change 0 ≤ p 0 ∧ p 0 ≤ 1 + d ∧ -g (p 0) ≤ p 1 ∧ p 1 ≤ f (p 0) at hp
  change 0 ≤ q 0 ∧ q 0 ≤ 1 + d ∧ -g (q 0) ≤ q 1 ∧ q 1 ≤ f (q 0) at hq
  have hlower : 1 + d ≤ f (p 0) + g (p 0) := by
    rw [← hx] at hq
    linarith [hp.2.2.2, hq.2.2.1]
  have hbound := (isCompact_Icc.image_of_continuousOn (hfc.add hgc)).bddAbove
  exact hlower.trans (le_csSup hbound ⟨p 0, ⟨hp.1, hp.2.1⟩, rfl⟩)

theorem strict_small_width_of_central_and_arc {f g : ℝ → ℝ} {d : ℝ}
    (hd : 0 < d) (hdmax : d ≤ 5 / 24)
    (hc : IsCompact (sectionBody f g (1 + d)))
    (hfc : ContinuousOn f (Icc 0 (1 + d)))
    (hgc : ContinuousOn g (Icc 0 (1 + d)))
    (hf : ConcaveOn ℝ (Icc 0 (1 + d)) f)
    (hg : ConcaveOn ℝ (Icc 0 (1 + d)) g)
    (hn : ∀ x ∈ Icc 0 (1 + d), 0 ≤ f x + g x)
    (hK : IsTranslationCover (sectionBody f g (1 + d)))
    (hdiff : closedBall (0 : Plane) (1 + d) ⊆
      sectionBody f g (1 + d) - sectionBody f g (1 + d))
    (hcentral : (29 / 250 + 3 / 5 * min d (1 / 6)) * (sectionMaximum f g d - 1) +
      29 / 250 * (Sliding.windowMaximum (fun x => f x + g x) d (1 / 2) - 1) ≤
        slidingExcess f g d)
    (harc : 3 * d / 2 * (433 / 250 -
      Sliding.windowMaximum (fun x => f x + g x) d (1 / 2)) + d ^ 2 / 6 ≤
        Sliding.endMaximumCorrection (fun x => f x + g x) d) :
    optimalArea < area (sectionBody f g (1 + d)) := by
  have hheight := sectionMaximum_ge_width hd.le hfc hgc hdiff
  have hmiddle := sliding_middle_ge_one hd.le hfc hgc hf hg hK
  have hdisk := EndDisk.diskIntegral_le_endMaximumCorrection f g d hd.le hfc hgc hf hg hdiff
  have hstrict := DiskIntegral.scalar_positive_of_geometric_estimates d
    (sectionMaximum f g d - 1)
    (Sliding.windowMaximum (fun x => f x + g x) d (1 / 2))
    (slidingExcess f g d) (Sliding.endMaximumCorrection (fun x => f x + g x) d)
    hd hdmax (by linarith) hmiddle hcentral harc hdisk
  have hidentity := Sliding.sliding_area_identity_intrinsic (fun x => f x + g x) d
    hd.le (hfc.add hgc) (hf.add hg)
  have harea := section_integral_le_area (by linarith) hfc hgc hn hc
  unfold slidingExcess sectionMaximum at hstrict
  linarith

end TranslationCover
