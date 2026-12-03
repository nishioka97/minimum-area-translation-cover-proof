import TranslationCover.TripleEmbedding
import TranslationCover.Helly

/-!
# From Reuleaux placements to all diameter-one targets

The three-point inclusion is proved in `TripleEmbedding`; compact planar
Helly then handles arbitrary targets, including infinite ones.
-/

noncomputable section

open Set

namespace TranslationCover

theorem cover_of_orthogonal_Reuleaux_placements {K : Set Plane}
    (hc : IsCompact K) (hv : Convex ℝ K)
    (hR : ∀ e : Plane ≃ₗᵢ[ℝ] Plane, FitsByTranslation (e '' candidateReuleaux) K) :
    IsTranslationCover K := by
  apply cover_of_coversAtMostThree hc hv
  intro S hcard hdiam
  obtain ⟨e, t, hsub⟩ := finite_three_embedding_candidateReuleaux S hcard hdiam
  obtain ⟨v, hv⟩ := hR e
  refine ⟨v - t, ?_⟩
  intro p hp
  obtain ⟨q, hq, he⟩ := hsub hp
  have hqv := hv (e q) ⟨q, hq, rfl⟩
  rw [← he]
  convert hqv using 1
  change e q + t + (v - t) = e q + v
  abel

theorem truncatedSquare_isTranslationCover : IsTranslationCover truncatedSquare :=
  cover_of_orthogonal_Reuleaux_placements truncatedSquare_compact truncatedSquare_convex
    candidateReuleaux_fits_candidate

theorem truncatedSquare_isConvexTranslationCover : IsConvexTranslationCover truncatedSquare :=
  ⟨truncatedSquare_compact, truncatedSquare_convex, truncatedSquare_isTranslationCover⟩

end TranslationCover
