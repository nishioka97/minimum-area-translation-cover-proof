import TranslationCover.StrictFromEstimates

/-! # A lower bound for the middle sliding section -/

noncomputable section
open Set

namespace TranslationCover

theorem sliding_middle_ge_one_add_third {f g : ℝ → ℝ} {d : ℝ} (hd : 0 ≤ d)
    (hfc : ContinuousOn f (Icc 0 (1 + d)))
    (hgc : ContinuousOn g (Icc 0 (1 + d)))
    (hf : ConcaveOn ℝ (Icc 0 (1 + d)) f)
    (hg : ConcaveOn ℝ (Icc 0 (1 + d)) g)
    (hK : IsTranslationCover (sectionBody f g (1 + d)))
    (hheight : 1 + d ≤ sectionMaximum f g d) :
    1 + d / 3 ≤ Sliding.windowMaximum (fun x => f x + g x) d (1 / 2) := by
  let W := fun x => f x + g x
  let V := Sliding.windowMaximum W d
  obtain ⟨m, hm, hmax⟩ := Sliding.exists_maximizer W (1 + d) (by linarith) (hfc.add hgc)
  have hgreat : IsGreatest (W '' Icc 0 (1 + d)) (W m) :=
    ⟨⟨m, hm, rfl⟩, by rintro _ ⟨x, hx, rfl⟩; exact hmax x hx⟩
  have hM : 1 + d ≤ W m := by
    change 1 + d ≤ sSup (W '' Icc 0 (1 + d)) at hheight
    rwa [hgreat.csSup_eq] at hheight
  let ξ := min m 1
  have hξ : ξ ∈ Icc (0 : ℝ) 1 := ⟨le_min hm.1 (by norm_num), min_le_right _ _⟩
  have hξm : m ∈ Icc ξ (ξ + d) := by
    refine ⟨min_le_left _ _, ?_⟩
    dsimp [ξ]
    rcases le_total m 1 with hh | hh
    · rw [min_eq_left hh]
      linarith
    · rw [min_eq_right hh]
      exact hm.2
  have hVξ : W m ≤ V ξ := by
    have hsup := Sliding.windowValue_isGreatest W (1 + d) d m ξ (hf.add hg) hm hmax
      hd hξ.1 (by linarith [hξ.2])
    change W m ≤ sSup (W '' Icc ξ (ξ + d))
    rw [hsup.csSup_eq]
    exact hsup.2 ⟨m, hξm, rfl⟩
  have hVc : ConcaveOn ℝ (Icc 0 1) V :=
    Sliding.windowMaximum_concaveOn W d m hd (hf.add hg) hm hmax
  let y := 3 / 4 - ξ / 2
  have hy : y ∈ Icc (0 : ℝ) 1 := by
    dsimp [y]
    constructor <;> linarith [hξ.1, hξ.2]
  have hycentral : y ∈ Icc WidthOne.corner (Real.sqrt 3 / 2) := by
    have hs := Certificate.sqrt_three_bracket.1
    dsimp [y, WidthOne.corner]
    constructor <;> linarith [hξ.1, hξ.2]
  have hVy : 1 ≤ V y := WidthOne.central_bound_of_concave hVc
    (fun t ht => (sliding_cover_pairs hd hfc hgc hf hg hK t ht).1)
    (fun t ht => (sliding_cover_pairs hd hfc hgc hf hg hK t ht).2) y hycentral
  have hchord := hVc.2 hξ hy
    (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (0 : ℝ) ≤ 2 / 3)
    (by norm_num : (1 / 3 : ℝ) + 2 / 3 = 1)
  simp only [smul_eq_mul] at hchord
  rw [show (1 / 3 : ℝ) * ξ + 2 / 3 * y = 1 / 2 by dsimp [y]; ring] at hchord
  change 1 + d / 3 ≤ V (1 / 2)
  linarith

end TranslationCover
