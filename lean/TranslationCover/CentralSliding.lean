import TranslationCover.CentralSectionEstimates
import TranslationCover.SlidingPlateau

/-! # Unconditional central estimates for the actual sliding maximum

The only inputs are concavity, continuity, the paired-section inequalities,
and the elementary lower bound on the maximum section.  No central estimate,
weighted integral bound, plateau location, or surplus estimate is assumed.
-/

namespace TranslationCover.CentralAnalysis

open TranslationCover.WidthOne Set MeasureTheory

noncomputable section

theorem selected_uniform_central (W : ℝ → ℝ) (d δ M : ℝ)
    (S : SelectedProfile W d δ M) (hδ0 : 0 ≤ δ) (hδmax : δ ≤ (3 : ℝ) / 10)
    (hM : 1 < M) :
    (29 / 125 + 3 / 10 * δ) * (M - 1) ≤
      (∫ x in (0 : ℝ)..1, Sliding.windowMaximum W d x) - targetArea := by
  have hh := uniform_central_of_paired_plateau S.U S.m δ (M - 1)
    S.continuous S.concave hδ0 hδmax (by linarith) S.m_nonneg S.m_upper
    (by intro x hx; have hh := S.maximum_bound x hx; linarith)
    (by intro x hx; have hh := S.plateau x hx; linarith)
    S.left_pair S.right_pair
  simpa only [S.integral_eq] using hh

theorem selected_mixed_central (W : ℝ → ℝ) (d δ M : ℝ)
    (S : SelectedProfile W d δ M) (hδ0 : 0 ≤ δ) (hδmax : δ ≤ (1 : ℝ) / 6)
    (hM : 1 < M) :
    (29 / 250 + 3 / 5 * δ) * (M - 1) +
      29 / 250 * (Sliding.windowMaximum W d (1 / 2) - 1) ≤
      (∫ x in (0 : ℝ)..1, Sliding.windowMaximum W d x) - targetArea := by
  have hh := mixed_central_of_paired_plateau S.U S.m δ (M - 1)
    S.continuous S.concave hδ0 hδmax (by linarith) S.m_nonneg S.m_upper
    (by intro x hx; have hh := S.maximum_bound x hx; linarith)
    (by intro x hx; have hh := S.plateau x hx; linarith)
    S.left_pair S.right_pair
  simpa only [S.integral_eq, S.middle_eq] using hh

/-- The uniform estimate, with a plateau of length at most `3/10`, holds
for every positive sliding width. -/
theorem sliding_uniform_central (W : ℝ → ℝ) (d : ℝ) (hd : 0 < d)
    (hW : ContinuousOn W (Icc 0 (1 + d)))
    (hconc : ConcaveOn ℝ (Icc 0 (1 + d)) W)
    (hheight : 1 + d ≤ sSup (W '' Icc 0 (1 + d)))
    (hleft : ∀ t ∈ Icc 0 angle,
      2 * Real.cos t ≤ Sliding.windowMaximum W d (leftAbscissa t) +
        Sliding.windowMaximum W d (centerAbscissa t))
    (hright : ∀ t ∈ Icc 0 angle,
      2 * Real.cos t ≤ Sliding.windowMaximum W d (1 - leftAbscissa t) +
        Sliding.windowMaximum W d (1 - centerAbscissa t)) :
    (29 / 125 + 3 / 10 * min d (3 / 10)) * (sSup (W '' Icc 0 (1 + d)) - 1) ≤
      (∫ x in (0 : ℝ)..1, Sliding.windowMaximum W d x) - targetArea := by
  obtain ⟨ξ, hξ, hmax⟩ := Sliding.exists_maximizer W (1 + d) (by linarith) hW
  have hgreatest : IsGreatest (W '' Icc 0 (1 + d)) (W ξ) := by
    refine ⟨⟨ξ, hξ, rfl⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hmax x hx
  have hs := hgreatest.csSup_eq
  have hM : 1 < W ξ := by rw [hs] at hheight; linarith
  obtain ⟨S⟩ := exists_selectedProfile W d (min d (3 / 10)) ξ hd.le
    (le_min hd.le (by norm_num)) (min_le_left _ _)
    ((min_le_right d (3 / 10)).trans (by norm_num)) hW hconc hξ hmax hleft hright
  have hh := selected_uniform_central W d (min d (3 / 10)) (W ξ) S
    (le_min hd.le (by norm_num)) (min_le_right _ _) hM
  simpa only [hs] using hh

/-- The estimate retaining the middle section is obtained from the real
sliding profile.  Its proof in fact needs no upper bound on `d`. -/
theorem sliding_mixed_central (W : ℝ → ℝ) (d : ℝ) (hd : 0 < d)
    (hW : ContinuousOn W (Icc 0 (1 + d)))
    (hconc : ConcaveOn ℝ (Icc 0 (1 + d)) W)
    (hheight : 1 + d ≤ sSup (W '' Icc 0 (1 + d)))
    (hleft : ∀ t ∈ Icc 0 angle,
      2 * Real.cos t ≤ Sliding.windowMaximum W d (leftAbscissa t) +
        Sliding.windowMaximum W d (centerAbscissa t))
    (hright : ∀ t ∈ Icc 0 angle,
      2 * Real.cos t ≤ Sliding.windowMaximum W d (1 - leftAbscissa t) +
        Sliding.windowMaximum W d (1 - centerAbscissa t)) :
    (29 / 250 + 3 / 5 * min d (1 / 6)) * (sSup (W '' Icc 0 (1 + d)) - 1) +
      29 / 250 * (Sliding.windowMaximum W d (1 / 2) - 1) ≤
      (∫ x in (0 : ℝ)..1, Sliding.windowMaximum W d x) - targetArea := by
  obtain ⟨ξ, hξ, hmax⟩ := Sliding.exists_maximizer W (1 + d) (by linarith) hW
  have hgreatest : IsGreatest (W '' Icc 0 (1 + d)) (W ξ) := by
    refine ⟨⟨ξ, hξ, rfl⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hmax x hx
  have hs := hgreatest.csSup_eq
  have hM : 1 < W ξ := by rw [hs] at hheight; linarith
  obtain ⟨S⟩ := exists_selectedProfile W d (min d (1 / 6)) ξ hd.le
    (le_min hd.le (by norm_num)) (min_le_left _ _)
    ((min_le_right d (1 / 6)).trans (by norm_num)) hW hconc hξ hmax hleft hright
  have hh := selected_mixed_central W d (min d (1 / 6)) (W ξ) S
    (le_min hd.le (by norm_num)) (min_le_right _ _) hM
  simpa only [hs] using hh

end

end TranslationCover.CentralAnalysis
