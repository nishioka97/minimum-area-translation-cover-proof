import TranslationCover.WidthOneCover

/-!
# The sharp area bound for a strip of width one in any direction

An orthogonal reflection sends the prescribed unit normal to the first
coordinate direction.  Invariance of Lebesgue area under linear isometries
then reduces the theorem to the proved horizontal-strip result.
-/

noncomputable section

open Set MeasureTheory
open scoped InnerProductSpace

namespace TranslationCover

/-- Lebesgue area is invariant under orthogonal linear changes of coordinates. -/
theorem area_linearIsometryEquiv (K : Set Plane) (e : Plane ≃ₗᵢ[ℝ] Plane) :
    area (e '' K) = area K := by
  have h := e.measurePreserving.measure_preimage_emb e.toHomeomorph.measurableEmbedding (e '' K)
  rw [Set.preimage_image_eq _ e.injective] at h
  exact congrArg ENNReal.toReal h.symm

/-- An orthogonal coordinate change whose first coordinate is the given unit normal. -/
theorem exists_coordinates_for_unit_normal (u : Plane) (hu : ‖u‖ = 1) :
    ∃ e : Plane ≃ₗᵢ[ℝ] Plane, ∀ p : Plane, (e p) 0 = ⟪u, p⟫_ℝ := by
  let e0 : Plane := EuclideanSpace.single 0 1
  have he0 : ‖e0‖ = 1 := by simp [e0]
  let e : Plane ≃ₗᵢ[ℝ] Plane := Submodule.reflection (ℝ ∙ (u - e0))ᗮ
  have heu : e u = e0 := Submodule.reflection_sub (hu.trans he0.symm)
  refine ⟨e, ?_⟩
  intro p
  have h := e.inner_map_map u p
  rw [heu] at h
  simpa [e0, EuclideanSpace.inner_single_left] using h

/-- A genuine convex translation cover contained in any strip of width one has
at least the candidate area. No coordinate-specific hypothesis is imposed. -/
theorem oriented_unitStrip_cover_lower_bound {K : Set Plane}
    (hK : IsConvexTranslationCover K) {u : Plane} (hu : ‖u‖ = 1) {a : ℝ}
    (hs : InStrip K u a (a + 1)) : optimalArea ≤ area K := by
  obtain ⟨e, he⟩ := exists_coordinates_for_unit_normal u hu
  have hKe : IsConvexTranslationCover (e '' K) := by
    exact ⟨hK.1.image e.continuous, hK.2.1.linear_image e.toLinearMap,
      cover_linearIsometryEquiv hK.2.2 e⟩
  have hse : ∀ p ∈ e '' K, a ≤ p 0 ∧ p 0 ≤ a + 1 := by
    rintro p ⟨q, hq, rfl⟩
    simpa only [he] using hs q hq
  exact (horizontal_unitStrip_cover_lower_bound hKe hse).trans_eq
    (area_linearIsometryEquiv K e)

/-- A coordinate-free statement of the width-one lower bound. -/
theorem cover_lower_bound_of_exists_unitStrip {K : Set Plane}
    (hK : IsConvexTranslationCover K)
    (hs : ∃ u : Plane, ‖u‖ = 1 ∧ ∃ a : ℝ, InStrip K u a (a + 1)) :
    optimalArea ≤ area K := by
  obtain ⟨u, hu, a, ha⟩ := hs
  exact oriented_unitStrip_cover_lower_bound hK hu ha

end TranslationCover
