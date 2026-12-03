import TranslationCover.CandidateHull
import TranslationCover.WidthOneEquality

/-! # The equality case among covers with a width-one direction -/

noncomputable section
open Set Metric MeasureTheory

namespace TranslationCover

/-- A compact subset with the full area of a compact convex body with nonempty
interior is the whole body. -/
theorem compact_eq_of_subset_area_eq {A B : Set Plane}
    (hA : IsCompact A) (hB : IsCompact B) (hconv : Convex ℝ B)
    (hint : (interior B).Nonempty) (hAB : A ⊆ B) (heq : area A = area B) :
    A = B := by
  have hm : volume A = volume B :=
    (ENNReal.toReal_eq_toReal hA.measure_lt_top.ne hB.measure_lt_top.ne).mp heq
  have hdiff : volume (B \ A) = 0 := by
    rw [measure_diff hAB hA.isClosed.measurableSet.nullMeasurableSet hA.measure_lt_top.ne,
      hm, tsub_self]
  have hi : interior B ⊆ A := by
    intro x hx
    by_contra hxa
    have hop : IsOpen (interior B \ A) := isOpen_interior.sdiff hA.isClosed
    have hpos := hop.measure_pos volume ⟨x, hx, hxa⟩
    have hle : volume (interior B \ A) ≤ volume (B \ A) :=
      measure_mono (fun _ hx => ⟨interior_subset hx.1, hx.2⟩)
    rw [hdiff] at hle
    exact (not_lt_of_ge hle) hpos
  have hc : closure (interior B) ⊆ A := closure_minimal hi hA.isClosed
  rw [hconv.closure_interior_eq_closure_of_nonempty_interior hint,
    hB.isClosed.closure_eq] at hc
  exact subset_antisymm hAB hc

theorem translationCover_interior_nonempty {K : Set Plane}
    (hK : IsTranslationCover K) : (interior K).Nonempty := by
  obtain ⟨z, hz⟩ := cover_contains_halfBall hK
  have hb : ball z (1 / 2) ⊆ interior K := by
    rw [← isOpen_ball.interior_eq]
    exact interior_mono (ball_subset_closedBall.trans hz)
  exact ⟨z, hb (mem_ball_self (by norm_num))⟩

/-- The equality case in a fixed unit square is exactly the four-arc candidate. -/
theorem unitSquare_cover_equality {K : Set Plane}
    (hK : IsConvexTranslationCover K) (hs : InUnitSquare K)
    (heq : area K = optimalArea) : K = truncatedSquare := by
  apply Eq.symm
  exact compact_eq_of_subset_area_eq truncatedSquare_compact hK.1 hK.2.1
    (translationCover_interior_nonempty hK.2.2)
    (truncatedSquare_subset_of_unitSquare_cover hK.2.1 hK.2.2 hs)
    (truncatedSquare_area.trans heq.symm)

/-- Every width-one equality case is congruent to the coordinate candidate. -/
theorem widthOne_cover_equality_congruent {K : Set Plane}
    (hK : IsConvexTranslationCover K)
    (hs : ∃ u : Plane, ‖u‖ = 1 ∧ ∃ a : ℝ, InStrip K u a (a + 1))
    (heq : area K = optimalArea) : Congruent K truncatedSquare := by
  obtain ⟨e, a, b, hab⟩ := equality_contained_in_unitSquare hK hs heq
  let t : Plane := point (-a) (-b)
  let H : Set Plane := (fun p => e p + t) '' K
  have hHe : IsConvexTranslationCover (e '' K) :=
    ⟨hK.1.image e.continuous, hK.2.1.linear_image e.toLinearMap,
      cover_linearIsometryEquiv hK.2.2 e⟩
  have hHrep : H = (fun q => q + t) '' (e '' K) := by
    rw [image_image]
  have hH : IsConvexTranslationCover H := by
    rw [hHrep]
    refine ⟨hHe.1.image (continuous_id.add continuous_const), ?_,
      cover_translate hHe.2.2 t⟩
    simpa only [add_comm] using hHe.2.1.translate t
  have hHs : InUnitSquare H := by
    rintro p ⟨q, hq, rfl⟩
    obtain ⟨h0, h1, h2, h3⟩ := hab q hq
    change 0 ≤ (e q) 0 + -a ∧ (e q) 0 + -a ≤ 1 ∧
      0 ≤ (e q) 1 + -b ∧ (e q) 1 + -b ≤ 1
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hHa : area H = optimalArea := by
    rw [hHrep, area_translate, area_linearIsometryEquiv, heq]
  have hHC : H = truncatedSquare := unitSquare_cover_equality hH hHs hHa
  refine ⟨e.symm, -e.symm t, ?_⟩
  rw [← hHC]
  ext p
  constructor
  · intro hp
    refine ⟨e p + t, ⟨p, hp, rfl⟩, ?_⟩
    simp only [map_add, LinearIsometryEquiv.symm_apply_apply, add_neg_cancel_right]
  · rintro ⟨q, ⟨r, hr, rfl⟩, rfl⟩
    simpa only [map_add, LinearIsometryEquiv.symm_apply_apply, add_neg_cancel_right] using hr

theorem area_of_congruent {K H : Set Plane} (h : Congruent K H) : area K = area H := by
  obtain ⟨e, t, rfl⟩ := h
  have hr : (fun p => e p + t) '' H = (fun q => q + t) '' (e '' H) := by
    rw [image_image]
  rw [hr, area_translate, area_linearIsometryEquiv]

theorem widthOne_cover_equality_iff {K : Set Plane}
    (hK : IsConvexTranslationCover K)
    (hs : ∃ u : Plane, ‖u‖ = 1 ∧ ∃ a : ℝ, InStrip K u a (a + 1)) :
    area K = optimalArea ↔ Congruent K truncatedSquare := by
  constructor
  · exact widthOne_cover_equality_congruent hK hs
  · intro h
    exact (area_of_congruent h).trans truncatedSquare_area

end TranslationCover
