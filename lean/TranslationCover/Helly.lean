import TranslationCover.Basic

/-!
# Helly's finite-target reduction

This file proves the compactness/Helly step in Lemma 2.3 of the manuscript.
The separate geometric assertion that every three-point target fits in a unit
Reuleaux triangle is not asserted here.
-/

noncomputable section

open Set

namespace TranslationCover

/-- It suffices to test finite targets containing at most three points. -/
def CoversAtMostThree (K : Set Plane) : Prop :=
  ∀ S : Finset Plane, S.card ≤ 3 → UnitDiameter (S : Set Plane) →
    FitsByTranslation (S : Set Plane) K

theorem cover_implies_coversAtMostThree {K : Set Plane} (h : IsTranslationCover K) :
    CoversAtMostThree K := by
  intro S _ hS
  exact h S hS

/-- The infinite-target Helly argument; all hypotheses are geometric. -/
theorem cover_of_coversAtMostThree {K : Set Plane}
    (hc : IsCompact K) (hv : Convex ℝ K) (h3 : CoversAtMostThree K) :
    IsTranslationCover K := by
  classical
  intro Y hY
  let F : Y → Set Plane := fun y => (fun t : Plane => (y : Plane) + t) ⁻¹' K
  have hconv : ∀ y, Convex ℝ (F y) := by
    intro y
    exact hv.translate_preimage_right (y : Plane)
  have hcompact : ∀ y, IsCompact (F y) := by
    intro y
    exact (Homeomorph.addLeft (y : Plane)).isCompact_preimage.mpr hc
  have hinter : ∀ I : Finset Y,
      I.card ≤ Module.finrank ℝ Plane + 1 → (⋂ i ∈ I, F i).Nonempty := by
    intro I hI
    let S : Finset Plane := I.image Subtype.val
    have hcard : S.card ≤ 3 := by
      have hd : Module.finrank ℝ Plane = 2 := by simp [Plane]
      calc
        S.card ≤ I.card := Finset.card_image_le
        _ ≤ 3 := by simpa [hd] using hI
    have hdiam : UnitDiameter (S : Set Plane) := by
      apply unitDiameter_mono (Y := Y) _ hY
      intro y hy
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
      exact i.property
    obtain ⟨t, ht⟩ := h3 S hcard hdiam
    refine ⟨t, ?_⟩
    simp only [Set.mem_iInter]
    intro i hi
    exact ht i (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
  obtain ⟨t, ht⟩ := Convex.helly_theorem_compact' hconv hcompact hinter
  refine ⟨t, ?_⟩
  intro y hy
  exact Set.mem_iInter.mp ht ⟨y, hy⟩

theorem cover_iff_coversAtMostThree {K : Set Plane}
    (hc : IsCompact K) (hv : Convex ℝ K) :
    IsTranslationCover K ↔ CoversAtMostThree K :=
  ⟨cover_implies_coversAtMostThree, cover_of_coversAtMostThree hc hv⟩

end TranslationCover
