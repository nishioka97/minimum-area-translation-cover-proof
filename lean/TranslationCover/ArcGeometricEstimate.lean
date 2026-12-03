import TranslationCover.ArcAggregation
import TranslationCover.StrictFromEstimates
import TranslationCover.SlidingMiddle

/-! # The integrated arc inequality derived from target containment -/

noncomputable section
open Set MeasureTheory

namespace TranslationCover.Alignment

theorem continuousOn_reflected_interval {F : ℝ → ℝ} {L : ℝ}
    (hF : ContinuousOn F (Icc 0 L)) :
    ContinuousOn (fun x => F (L - x)) (Icc 0 L) := by
  apply hF.comp (continuous_const.sub continuous_id).continuousOn
  intro x hx
  dsimp only [id]
  exact ⟨by linarith [hx.2], by linarith [hx.1]⟩

theorem concaveOn_reflected_interval {F : ℝ → ℝ} {L : ℝ}
    (hF : ConcaveOn ℝ (Icc 0 L) F) :
    ConcaveOn ℝ (Icc 0 L) (fun x => F (L - x)) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy a b ha hb hab
  have h := hF.2 (show L - x ∈ Icc (0 : ℝ) L from
    ⟨by linarith [hx.2], by linarith [hx.1]⟩)
    (show L - y ∈ Icc (0 : ℝ) L from ⟨by linarith [hy.2], by linarith [hy.1]⟩)
    ha hb hab
  simp only [smul_eq_mul] at h ⊢
  convert h using 1
  congr 1
  nlinarith [congrArg (fun t : ℝ => t * L) hab]

theorem anchor_from_circle_bound (F : ℝ → ℝ) (q d L p H : ℝ)
    (hd : 0 < d) (hdL : d ≤ L) (hp0 : 0 ≤ p) (hp2d : p ≤ 2 * d) (hpL : p ≤ L)
    (hcont : ContinuousOn F (Icc 0 L)) (hconc : ConcaveOn ℝ (Icc 0 L) F)
    (hn : ∀ x ∈ Icc 0 L, 0 ≤ F x)
    (harc : ∀ x ∈ Icc (0 : ℝ) d, H + arcRise q x ≤ F (p + x)) :
    (d - p / 2) * H + arcIntegral q (max 0 (d - p)) ≤ ∫ x in (0 : ℝ)..d, F x := by
  apply anchor_arc_integral_lower F q d L p H hd hdL hp0 hp2d hpL hcont hconc hn
  · simpa [arcRise] using harc 0 ⟨le_rfl, hd.le⟩
  · intro x hx
    have h := harc (x - p) ⟨by linarith [hx.1], by linarith [hx.2]⟩
    simpa only [add_sub_cancel] using h

theorem four_integrals_le_endMaximumCorrection {f g : ℝ → ℝ} {d : ℝ}
    (hd : 0 ≤ d)
    (hfc : ContinuousOn f (Icc 0 (1 + d)))
    (hgc : ContinuousOn g (Icc 0 (1 + d)))
    (hf : ConcaveOn ℝ (Icc 0 (1 + d)) f)
    (hg : ConcaveOn ℝ (Icc 0 (1 + d)) g) :
    (∫ x in (0 : ℝ)..d, f x) + (∫ x in (0 : ℝ)..d, f (1 + d - x)) +
      (∫ x in (0 : ℝ)..d, g x) + (∫ x in (0 : ℝ)..d, g (1 + d - x)) ≤
      Sliding.endMaximumCorrection (fun x => f x + g x) d := by
  let W := fun x => f x + g x
  have hWc : ContinuousOn W (Icc 0 (1 + d)) := hfc.add hgc
  have hW : ConcaveOn ℝ (Icc 0 (1 + d)) W := hf.add hg
  obtain ⟨m, hm, hmax⟩ := Sliding.exists_maximizer W (1 + d) (by linarith) hWc
  rw [Sliding.endMaximumCorrection_eq W d m hd hW hm hmax]
  have hsub : Icc (0 : ℝ) d ⊆ Icc 0 (1 + d) := by intro x hx; exact ⟨hx.1, by linarith [hx.2]⟩
  have hleft := (Sliding.leftProfile_continuousOn W (1 + d) m hWc hm).mono hsub
  have hright := (continuousOn_reflected_interval
    (Sliding.rightProfile_continuousOn W (1 + d) m hWc hm)).mono hsub
  have hlow : ContinuousOn (fun x => W x + W (1 + d - x)) (Icc 0 d) :=
    (hWc.mono hsub).add ((continuousOn_reflected_interval hWc).mono hsub)
  have hpoint : ∀ x ∈ Icc (0 : ℝ) d,
      W x + W (1 + d - x) ≤
        Sliding.leftProfile W m x + Sliding.rightProfile W m (1 + d - x) := by
    intro x hx
    have hxL := hsub hx
    have hrx : 1 + d - x ∈ Icc (0 : ℝ) (1 + d) :=
      ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hl := (Sliding.leftProfile_isGreatest W (1 + d) m x hW hm hmax hxL).2
      ⟨x, ⟨hx.1, le_rfl⟩, rfl⟩
    have hr := (Sliding.rightProfile_isGreatest W (1 + d) m (1 + d - x) hW hm hmax hrx).2
      ⟨1 + d - x, ⟨le_rfl, hrx.2⟩, rfl⟩
    linarith
  have h := intervalIntegral.integral_mono_on (μ := volume) hd
    (hlow.intervalIntegrable_of_Icc hd)
    ((hleft.add hright).intervalIntegrable_of_Icc hd) hpoint
  have hfi : IntervalIntegrable f volume 0 d := (hfc.mono hsub).intervalIntegrable_of_Icc hd
  have hgi : IntervalIntegrable g volume 0 d := (hgc.mono hsub).intervalIntegrable_of_Icc hd
  have hfri : IntervalIntegrable (fun x => f (1 + d - x)) volume 0 d :=
    ((continuousOn_reflected_interval hfc).mono hsub).intervalIntegrable_of_Icc hd
  have hgri : IntervalIntegrable (fun x => g (1 + d - x)) volume 0 d :=
    ((continuousOn_reflected_interval hgc).mono hsub).intervalIntegrable_of_Icc hd
  dsimp [W] at h
  rw [intervalIntegral.integral_add (hfi.add hgi) (hfri.add hgri),
    intervalIntegral.integral_add hfi hgi, intervalIntegral.integral_add hfri hgri] at h
  exact (by convert h using 1 <;> ring)

theorem anchors_and_rises_le_end {f g : ℝ → ℝ} {d φ : ℝ} {p q : Plane}
    (hd : 0 < d) (hdmax : d ≤ 5 / 24) (hφ : φ ∈ Icc 0 WidthOne.angle)
    (hfc : ContinuousOn f (Icc 0 (1 + d)))
    (hgc : ContinuousOn g (Icc 0 (1 + d)))
    (hf : ConcaveOn ℝ (Icc 0 (1 + d)) f)
    (hg : ConcaveOn ℝ (Icc 0 (1 + d)) g)
    (hfn : ∀ x ∈ Icc (0 : ℝ) (1 + d), 0 ≤ f x)
    (hgn : ∀ x ∈ Icc (0 : ℝ) (1 + d), 0 ≤ g x)
    (halign : p 0 = q 0)
    (harcs : ∀ θ ∈ Icc (-WidthOne.angle) WidthOne.angle,
      arcPoint φ θ + p ∈ sectionBody f g (1 + d) ∧
      -arcPoint φ θ + q ∈ sectionBody f g (1 + d)) :
    let u := p 0 - qPlus φ
    let v := p 0 + qPlus φ - 1
    anchorSum φ d u v (p 1) (q 1) +
      (arcIntegral (qPlus φ) (d - u) +
      arcIntegral (qMinus φ) (max 0 (u - rotationError φ)) +
      arcIntegral (qMinus φ) (max 0 (d - v - rotationError φ)) +
      arcIntegral (qPlus φ) v) ≤
      Sliding.endMaximumCorrection (fun x => f x + g x) d := by
  let u := p 0 - qPlus φ
  let v := p 0 + qPlus φ - 1
  change anchorSum φ d u v (p 1) (q 1) + _ ≤ _
  have hs := aligned_shifts hφ halign harcs
  change u ∈ Icc (0 : ℝ) d ∧ v ∈ Icc (0 : ℝ) d ∧ _ at hs
  have hη := rotationError_bounds hφ hdmax (aligned_gap_le halign harcs)
  have hqm := hη.2.2.2.le
  have h2dL : 2 * d ≤ 1 + d := by linarith
  have hright : p 0 + qMinus φ = 1 + d - (d - u + rotationError φ) := by
    have hsum := qPlus_qMinus φ
    dsimp [u, rotationError]
    linarith
  have hleftg : q 0 - qMinus φ = v + rotationError φ := by
    have hsum := qPlus_qMinus φ
    dsimp [v, rotationError]
    linarith
  have hrightg : q 0 + qPlus φ = 1 + d - (d - v) := by dsimp [v]; linarith
  have hbd₁ : ∀ x ∈ Icc (0 : ℝ) d,
      (p 1 + circleHeight (qPlus φ)) + arcRise (qPlus φ) x ≤ f (u + x) := by
    intro x hx
    have h := (left_right_arc_bounds hφ hqm harcs hx).1
    change _ ≤ f (u + x) at h
    unfold arcRise
    linarith
  have hbd₂ : ∀ x ∈ Icc (0 : ℝ) d,
      (p 1 + circleHeight (qMinus φ)) + arcRise (qMinus φ) x ≤
        f (1 + d - ((d - u + rotationError φ) + x)) := by
    intro x hx
    have h := (left_right_arc_bounds hφ hqm harcs hx).2.1
    rw [hright] at h
    rw [show 1 + d - (d - u + rotationError φ) - x =
      1 + d - ((d - u + rotationError φ) + x) by ring] at h
    unfold arcRise
    linarith
  have hbd₃ : ∀ x ∈ Icc (0 : ℝ) d,
      (circleHeight (qMinus φ) - q 1) + arcRise (qMinus φ) x ≤
        g ((v + rotationError φ) + x) := by
    intro x hx
    have h := (left_right_arc_bounds hφ hqm harcs hx).2.2.1
    rw [hleftg] at h
    unfold arcRise
    linarith
  have hbd₄ : ∀ x ∈ Icc (0 : ℝ) d,
      (circleHeight (qPlus φ) - q 1) + arcRise (qPlus φ) x ≤
        g (1 + d - ((d - v) + x)) := by
    intro x hx
    have h := (left_right_arc_bounds hφ hqm harcs hx).2.2.2
    rw [hrightg] at h
    rw [show 1 + d - (d - v) - x = 1 + d - ((d - v) + x) by ring] at h
    unfold arcRise
    linarith
  have hfrn : ∀ x ∈ Icc (0 : ℝ) (1 + d), 0 ≤ f (1 + d - x) := by
    intro x hx
    exact hfn _ ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hgrn : ∀ x ∈ Icc (0 : ℝ) (1 + d), 0 ≤ g (1 + d - x) := by
    intro x hx
    exact hgn _ ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have h₁ := anchor_from_circle_bound f (qPlus φ) d (1 + d) u
    (p 1 + circleHeight (qPlus φ)) hd (by linarith) hs.1.1
    (by linarith [hs.1.2]) (by linarith [hs.1.2]) hfc hf hfn hbd₁
  have h₂ := anchor_from_circle_bound (fun x => f (1 + d - x)) (qMinus φ) d (1 + d)
    (d - u + rotationError φ) (p 1 + circleHeight (qMinus φ)) hd (by linarith)
    (by linarith [hs.1.2, hη.1]) (by linarith [hs.1.1, hη.2.2.1])
    (by linarith [hs.1.1, hη.2.2.1])
    (continuousOn_reflected_interval hfc) (concaveOn_reflected_interval hf) hfrn hbd₂
  have h₃ := anchor_from_circle_bound g (qMinus φ) d (1 + d)
    (v + rotationError φ) (circleHeight (qMinus φ) - q 1) hd (by linarith)
    (by linarith [hs.2.1.1, hη.1]) (by linarith [hs.2.1.2, hη.2.2.1])
    (by linarith [hs.2.1.2, hη.2.2.1]) hgc hg hgn hbd₃
  have h₄ := anchor_from_circle_bound (fun x => g (1 + d - x)) (qPlus φ) d (1 + d)
    (d - v) (circleHeight (qPlus φ) - q 1) hd (by linarith)
    (by linarith [hs.2.1.2]) (by linarith [hs.2.1.1]) (by linarith [hs.2.1.1])
    (continuousOn_reflected_interval hgc) (concaveOn_reflected_interval hg) hgrn hbd₄
  rw [max_eq_right (by linarith [hs.1.2] : 0 ≤ d - u)] at h₁
  rw [show d - (d - u + rotationError φ) = u - rotationError φ by ring] at h₂
  rw [show d - (v + rotationError φ) = d - v - rotationError φ by ring] at h₃
  rw [show d - (d - v) = v by ring, max_eq_right hs.2.1.1] at h₄
  have hend := four_integrals_le_endMaximumCorrection hd.le hfc hgc hf hg
  unfold anchorSum
  linarith

theorem integrated_arc_bound_of_aligned {f g : ℝ → ℝ} {d φ T : ℝ} {p q : Plane}
    (hd : 0 < d) (hdmax : d ≤ 5 / 24) (hφ : φ ∈ Icc 0 WidthOne.angle)
    (hfc : ContinuousOn f (Icc 0 (1 + d)))
    (hgc : ContinuousOn g (Icc 0 (1 + d)))
    (hf : ConcaveOn ℝ (Icc 0 (1 + d)) f)
    (hg : ConcaveOn ℝ (Icc 0 (1 + d)) g)
    (hfn : ∀ x ∈ Icc (0 : ℝ) (1 + d), 0 ≤ f x)
    (hgn : ∀ x ∈ Icc (0 : ℝ) (1 + d), 0 ≤ g x)
    (halign : p 0 = q 0) (hsep : q 1 - p 1 ≤ T)
    (harcs : ∀ θ ∈ Icc (-WidthOne.angle) WidthOne.angle,
      arcPoint φ θ + p ∈ sectionBody f g (1 + d) ∧
      -arcPoint φ θ + q ∈ sectionBody f g (1 + d)) :
    3 * d / 2 * (Real.sqrt 3 - T) + ArcAnalytic.circleCorrection d -
      (Real.sqrt 3 * (1 + d) - T) * rotationError φ / 2 -
      rotationError φ ^ 2 / Real.sqrt 3 ≤
        Sliding.endMaximumCorrection (fun x => f x + g x) d := by
  have hs := aligned_shifts hφ halign harcs
  have hη := rotationError_bounds hφ hdmax (aligned_gap_le halign harcs)
  have ha := anchorSum_lower hφ hd.le hη.2.2.1 hs.2.2.1 hsep
  have hr := four_arc_rises_lower hφ hd hdmax hs.1 hs.2.1 hs.2.2.1
  have hi := anchors_and_rises_le_end hd hdmax hφ hfc hgc hf hg hfn hgn halign harcs
  dsimp only at hi
  linarith only [ha, hr, hi]

theorem aligned_separation_le_window {f g : ℝ → ℝ} {d φ : ℝ} {p q : Plane}
    (hφ : φ ∈ Icc 0 WidthOne.angle)
    (hfc : ContinuousOn f (Icc 0 (1 + d)))
    (hgc : ContinuousOn g (Icc 0 (1 + d)))
    (hp : p ∈ sectionBody f g (1 + d)) (hq : q ∈ sectionBody f g (1 + d))
    (halign : p 0 = q 0)
    (harcs : ∀ θ ∈ Icc (-WidthOne.angle) WidthOne.angle,
      arcPoint φ θ + p ∈ sectionBody f g (1 + d) ∧
      -arcPoint φ θ + q ∈ sectionBody f g (1 + d)) :
    q 1 - p 1 ≤ Sliding.windowMaximum (fun x => f x + g x) d (1 / 2) := by
  have hs := aligned_shifts hφ halign harcs
  dsimp only at hs
  have hx : p 0 ∈ Icc (1 / 2 : ℝ) (1 / 2 + d) :=
    ⟨by linarith [hs.1.1, hs.2.1.1, hs.2.2.2],
      by linarith [hs.1.2, hs.2.1.2, hs.2.2.2]⟩
  have hb : BddAbove ((fun x => f x + g x) '' Icc (1 / 2 : ℝ) (1 / 2 + d)) := by
    apply IsCompact.bddAbove
    apply isCompact_Icc.image_of_continuousOn
    apply (hfc.add hgc).mono
    intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hw := le_csSup hb (show f (p 0) + g (p 0) ∈
    (fun x => f x + g x) '' Icc (1 / 2 : ℝ) (1 / 2 + d) from ⟨p 0, hx, rfl⟩)
  have hlo := hp.2.2.1
  have hhi := hq.2.2.2
  rw [← halign] at hhi
  unfold Sliding.windowMaximum
  linarith

theorem rational_arc_bound_of_aligned {f g : ℝ → ℝ} {d φ T : ℝ} {p q : Plane}
    (hd : 0 < d) (hdmax : d ≤ 5 / 24) (hφ : φ ∈ Icc 0 WidthOne.angle)
    (hfc : ContinuousOn f (Icc 0 (1 + d)))
    (hgc : ContinuousOn g (Icc 0 (1 + d)))
    (hf : ConcaveOn ℝ (Icc 0 (1 + d)) f)
    (hg : ConcaveOn ℝ (Icc 0 (1 + d)) g)
    (hfn : ∀ x ∈ Icc (0 : ℝ) (1 + d), 0 ≤ f x)
    (hgn : ∀ x ∈ Icc (0 : ℝ) (1 + d), 0 ≤ g x)
    (halign : p 0 = q 0) (hsep : q 1 - p 1 ≤ T) (hT : 1 + d / 3 ≤ T)
    (harcs : ∀ θ ∈ Icc (-WidthOne.angle) WidthOne.angle,
      arcPoint φ θ + p ∈ sectionBody f g (1 + d) ∧
      -arcPoint φ θ + q ∈ sectionBody f g (1 + d)) :
    3 * d / 2 * (433 / 250 - T) + d ^ 2 / 6 ≤
      Sliding.endMaximumCorrection (fun x => f x + g x) d := by
  have hη := rotationError_bounds hφ hdmax (aligned_gap_le halign harcs)
  exact ArcAnalytic.rational_arc_bound_of_integrated_bound d T (rotationError φ) _
    hd.le hdmax hT hη.1 hη.2.1
    (integrated_arc_bound_of_aligned hd hdmax hφ hfc hgc hf hg hfn hgn halign hsep harcs)

theorem reflectVertical_mem_swapped_section {f g : ℝ → ℝ} {L : ℝ} {p : Plane}
    (hp : p ∈ sectionBody f g L) : reflectVertical p ∈ sectionBody g f L := by
  refine ⟨hp.1, hp.2.1, ?_, ?_⟩
  · change -f (p 0) ≤ -p 1
    linarith [hp.2.2.2]
  · change -p 1 ≤ g (p 0)
    linarith [hp.2.2.1]

theorem reflected_arc_placements {f g : ℝ → ℝ} {L φ : ℝ} {p q : Plane}
    (harcs : ∀ θ ∈ Icc (-WidthOne.angle) WidthOne.angle,
      arcPoint φ θ + p ∈ sectionBody f g L ∧
      -arcPoint φ θ + q ∈ sectionBody f g L) :
    ∀ θ ∈ Icc (-WidthOne.angle) WidthOne.angle,
      arcPoint (-φ) θ + reflectVertical q ∈ sectionBody g f L ∧
      -arcPoint (-φ) θ + reflectVertical p ∈ sectionBody g f L := by
  intro θ hθ
  have h := harcs (-θ) ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  have h₁ := reflectVertical_mem_swapped_section h.2
  have h₂ := reflectVertical_mem_swapped_section h.1
  have he₁ : reflectVertical (-arcPoint φ (-θ) + q) = arcPoint (-φ) θ + reflectVertical q := by
    ext i
    fin_cases i <;> simp [reflectVertical, arcPoint, point,
      show -θ - φ = -(θ + φ) by ring] <;>
      rw [show -φ + -θ = -(θ + φ) by ring] <;>
      simp only [Real.sin_neg, Real.cos_neg, neg_neg, add_comm]
  have he₂ : reflectVertical (arcPoint φ (-θ) + p) = -arcPoint (-φ) θ + reflectVertical p := by
    ext i
    fin_cases i <;> simp [reflectVertical, arcPoint, point,
      show -θ - φ = -(θ + φ) by ring] <;>
      rw [show -φ + -θ = -(θ + φ) by ring] <;>
      simp only [Real.sin_neg, Real.cos_neg, neg_neg, add_comm]
  rw [he₁] at h₁
  rw [he₂] at h₂
  exact ⟨h₁, h₂⟩

/-- The end estimate now follows from the genuine geometric cover property.
No aligned-placement or arc-integral inequality remains as a hypothesis. -/
theorem geometric_arc_bound {f g : ℝ → ℝ} {d : ℝ}
    (hd : 0 < d) (hdmax : d ≤ 5 / 24)
    (hK : IsConvexTranslationCover (sectionBody f g (1 + d)))
    (hfc : ContinuousOn f (Icc 0 (1 + d)))
    (hgc : ContinuousOn g (Icc 0 (1 + d)))
    (hf : ConcaveOn ℝ (Icc 0 (1 + d)) f)
    (hg : ConcaveOn ℝ (Icc 0 (1 + d)) g)
    (hfn : ∀ x ∈ Icc (0 : ℝ) (1 + d), 0 ≤ f x)
    (hgn : ∀ x ∈ Icc (0 : ℝ) (1 + d), 0 ≤ g x)
    (hheight : 1 + d ≤ sectionMaximum f g d) :
    3 * d / 2 * (433 / 250 - Sliding.windowMaximum (fun x => f x + g x) d (1 / 2)) +
      d ^ 2 / 6 ≤ Sliding.endMaximumCorrection (fun x => f x + g x) d := by
  have hT := sliding_middle_ge_one_add_third hd.le hfc hgc hf hg hK.2.2 hheight
  obtain ⟨φ, hφ, p, q, hp, hq, halign, harcs⟩ := exists_aligned_arc_placements hK
    (by linarith [Certificate.sqrt_three_bracket.1] : 1 + d ≤ Real.sqrt 3)
    (fun p hp => ⟨hp.1, hp.2.1⟩)
  by_cases hφ0 : 0 ≤ φ
  · have hpφ : φ ∈ Icc 0 WidthOne.angle := ⟨hφ0, hφ.2⟩
    exact rational_arc_bound_of_aligned hd hdmax hpφ hfc hgc hf hg hfn hgn halign
      (aligned_separation_le_window hpφ hfc hgc hp hq halign harcs) hT harcs
  · have hpφ : -φ ∈ Icc 0 WidthOne.angle := ⟨by linarith, by linarith [hφ.1]⟩
    have hpnew := reflectVertical_mem_swapped_section hq
    have hqnew := reflectVertical_mem_swapped_section hp
    have hanew : reflectVertical q 0 = reflectVertical p 0 := halign.symm
    have harcsnew := reflected_arc_placements harcs
    have hsep := aligned_separation_le_window hpφ hgc hfc hpnew hqnew hanew harcsnew
    have hW : (fun x => g x + f x) = (fun x => f x + g x) := by funext x; ring
    rw [hW] at hsep
    have hout := rational_arc_bound_of_aligned hd hdmax hpφ hgc hfc hg hf hgn hfn hanew
      hsep hT harcsnew
    rwa [hW] at hout

end TranslationCover.Alignment
