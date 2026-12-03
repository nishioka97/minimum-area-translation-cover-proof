import TranslationCover.Sliding
import TranslationCover.WidthOne

/-! # Selecting the left-oriented plateau of an actual sliding maximum -/

noncomputable section
open Set Real

namespace TranslationCover.CentralAnalysis
open WidthOne

structure SelectedProfile (W : ℝ → ℝ) (d δ M : ℝ) where
  U : ℝ → ℝ
  m : ℝ
  continuous : ContinuousOn U (Icc 0 1)
  concave : ConcaveOn ℝ (Icc 0 1) U
  maximum_bound : ∀ x ∈ Icc 0 1, U x ≤ M
  left_pair : ∀ t ∈ Icc 0 angle,
    2 * Real.cos t ≤ U (leftAbscissa t) + U (centerAbscissa t)
  right_pair : ∀ t ∈ Icc 0 angle,
    2 * Real.cos t ≤ U (1 - leftAbscissa t) + U (1 - centerAbscissa t)
  integral_eq : (∫ x in (0 : ℝ)..1, U x) =
    ∫ x in (0 : ℝ)..1, Sliding.windowMaximum W d x
  middle_eq : U (1 / 2) = Sliding.windowMaximum W d (1 / 2)
  m_nonneg : 0 ≤ m
  m_upper : m ≤ (1 + δ) / 2
  plateau : ∀ x ∈ Icc (max 0 (m - δ)) m, U x = M

def selectedPlateauEnd (d δ ξ : ℝ) : ℝ := max 0 (ξ - (d - δ) / 2)

lemma selected_plateau_geometry (d δ ξ : ℝ) (hδ0 : 0 ≤ δ)
    (hδd : δ ≤ d) (hδmax : δ ≤ 1) (hξ0 : 0 ≤ ξ) (hξhalf : ξ ≤ (1 + d) / 2) :
    0 ≤ selectedPlateauEnd d δ ξ ∧ selectedPlateauEnd d δ ξ ≤ (1 + δ) / 2 ∧
      ∀ x ∈ Icc (max 0 (selectedPlateauEnd d δ ξ - δ)) (selectedPlateauEnd d δ ξ),
        x ∈ Icc (0 : ℝ) 1 ∧ x ≤ ξ ∧ ξ ≤ x + d := by
  have hm0 : 0 ≤ selectedPlateauEnd d δ ξ := le_max_left _ _
  have hmξ : selectedPlateauEnd d δ ξ ≤ ξ :=
    max_le hξ0 (by linarith)
  have hmhalf : selectedPlateauEnd d δ ξ ≤ (1 + δ) / 2 :=
    max_le (by linarith) (by linarith)
  have hmlower : ξ - (d - δ) / 2 ≤ selectedPlateauEnd d δ ξ := le_max_right _ _
  refine ⟨hm0, hmhalf, ?_⟩
  intro x hx
  have hx0 : 0 ≤ x := (le_max_left _ _).trans hx.1
  have hxm : selectedPlateauEnd d δ ξ - δ ≤ x := (le_max_right _ _).trans hx.1
  exact ⟨⟨hx0, by linarith [hx.2]⟩, hx.2.trans hmξ, by linarith⟩

lemma windowMaximum_le_maximum (W : ℝ → ℝ) (d ξ : ℝ)
    (hd : 0 ≤ d) (hconc : ConcaveOn ℝ (Icc 0 (1 + d)) W)
    (hξ : ξ ∈ Icc 0 (1 + d)) (hmax : ∀ y ∈ Icc 0 (1 + d), W y ≤ W ξ)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : Sliding.windowMaximum W d x ≤ W ξ := by
  have h := Sliding.windowValue_isGreatest W (1 + d) d ξ x hconc hξ hmax hd hx.1
    (by linarith [hx.2])
  rw [Sliding.windowMaximum, h.csSup_eq]
  obtain ⟨y, hy, he⟩ := h.1
  rw [← he]
  exact hmax y ⟨hx.1.trans hy.1, by linarith [hy.2, hx.2]⟩

lemma windowMaximum_eq_of_contains_maximizer (W : ℝ → ℝ) (d ξ : ℝ)
    (hd : 0 ≤ d) (hconc : ConcaveOn ℝ (Icc 0 (1 + d)) W)
    (hξ : ξ ∈ Icc 0 (1 + d)) (hmax : ∀ y ∈ Icc 0 (1 + d), W y ≤ W ξ)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hwin : ξ ∈ Icc x (x + d)) :
    Sliding.windowMaximum W d x = W ξ := by
  apply le_antisymm (windowMaximum_le_maximum W d ξ hd hconc hξ hmax hx)
  have h := Sliding.windowValue_isGreatest W (1 + d) d ξ x hconc hξ hmax hd hx.1
    (by linarith [hx.2])
  rw [Sliding.windowMaximum, h.csSup_eq]
  exact h.2 ⟨ξ, hwin, rfl⟩

lemma concave_reflect_unitInterval {V : ℝ → ℝ} (hV : ConcaveOn ℝ (Icc 0 1) V) :
    ConcaveOn ℝ (Icc 0 1) (fun x => V (1 - x)) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy a b ha hb hab
  have hx' : 1 - x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hy' : 1 - y ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have h := hV.2 hx' hy' ha hb hab
  simp only [smul_eq_mul] at h ⊢
  have he : a * (1 - x) + b * (1 - y) = 1 - (a * x + b * y) := by nlinarith
  simpa only [he] using h

theorem exists_selectedProfile (W : ℝ → ℝ) (d δ ξ : ℝ)
    (hd : 0 ≤ d) (hδ0 : 0 ≤ δ) (hδd : δ ≤ d) (hδmax : δ ≤ 1)
    (hW : ContinuousOn W (Icc 0 (1 + d))) (hconc : ConcaveOn ℝ (Icc 0 (1 + d)) W)
    (hξ : ξ ∈ Icc 0 (1 + d)) (hmax : ∀ y ∈ Icc 0 (1 + d), W y ≤ W ξ)
    (hleft : ∀ t ∈ Icc 0 angle,
      2 * Real.cos t ≤ Sliding.windowMaximum W d (leftAbscissa t) +
        Sliding.windowMaximum W d (centerAbscissa t))
    (hright : ∀ t ∈ Icc 0 angle,
      2 * Real.cos t ≤ Sliding.windowMaximum W d (1 - leftAbscissa t) +
        Sliding.windowMaximum W d (1 - centerAbscissa t)) :
    Nonempty (SelectedProfile W d δ (W ξ)) := by
  have hV := Sliding.windowMaximum_continuousOn W d ξ hd hW hconc hξ hmax
  have hVc := Sliding.windowMaximum_concaveOn W d ξ hd hconc hξ hmax
  by_cases hξhalf : ξ ≤ (1 + d) / 2
  · have hg := selected_plateau_geometry d δ ξ hδ0 hδd hδmax hξ.1 hξhalf
    refine ⟨{
      U := Sliding.windowMaximum W d
      m := selectedPlateauEnd d δ ξ
      continuous := hV
      concave := hVc
      maximum_bound := fun x hx => windowMaximum_le_maximum W d ξ hd hconc hξ hmax hx
      left_pair := hleft
      right_pair := hright
      integral_eq := rfl
      middle_eq := rfl
      m_nonneg := hg.1
      m_upper := hg.2.1
      plateau := ?_
    }⟩
    intro x hx
    have hb := hg.2.2 x hx
    exact windowMaximum_eq_of_contains_maximizer W d ξ hd hconc hξ hmax hb.1 hb.2
  · let η : ℝ := 1 + d - ξ
    have hη0 : 0 ≤ η := by dsimp [η]; linarith [hξ.2]
    have hηhalf : η ≤ (1 + d) / 2 := by dsimp [η]; linarith
    have hg := selected_plateau_geometry d δ η hδ0 hδd hδmax hη0 hηhalf
    have hreflect (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : 1 - x ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith [hx.2], by linarith [hx.1]⟩
    refine ⟨{
      U := fun x => Sliding.windowMaximum W d (1 - x)
      m := selectedPlateauEnd d δ η
      continuous := hV.comp (continuous_const.sub continuous_id).continuousOn hreflect
      concave := concave_reflect_unitInterval hVc
      maximum_bound := fun x hx => windowMaximum_le_maximum W d ξ hd hconc hξ hmax (hreflect x hx)
      left_pair := hright
      right_pair := ?_
      integral_eq := ?_
      middle_eq := ?_
      m_nonneg := hg.1
      m_upper := hg.2.1
      plateau := ?_
    }⟩
    · intro t ht
      simpa only [sub_sub_cancel] using hleft t ht
    · rw [intervalIntegral.integral_comp_sub_left]
      norm_num
    · norm_num
    · intro x hx
      have hb := hg.2.2 x hx
      apply windowMaximum_eq_of_contains_maximizer W d ξ hd hconc hξ hmax (hreflect x hb.1)
      dsimp [η] at hb
      constructor <;> linarith [hb.2.1, hb.2.2]

end TranslationCover.CentralAnalysis
