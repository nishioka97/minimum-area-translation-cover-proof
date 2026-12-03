import TranslationCover.StripNormalization
import TranslationCover.SectionRepresentation
import TranslationCover.NormalizedWidthOne

/-!
# Sharp area bound for genuine translation covers in a strip of width one

This is an unconditional geometric theorem for the stated class. Its hypotheses
are only compactness, convexity, the translation-cover property, and containment
in a strip. Section functions, their continuity and concavity, target placements,
and the relation to Lebesgue area are all constructed in the proof.

The classification of equality and the exclusion of wider covers remain separate
goals; they are not claimed by this file.
-/

noncomputable section
open Set

namespace TranslationCover

theorem unitStrip_cover_lower_bound {K : Set Plane}
    (hK : IsConvexTranslationCover K) (hs : InUnitStrip K) :
    optimalArea ≤ area K := by
  obtain ⟨H, hH, hstrip, hseg, harea⟩ := exists_unitStrip_normalization hK hs
  obtain ⟨f, g, hrep, hf, hg, hfc, hgc, hfn, hgn⟩ :=
    exists_continuous_concave_sections hH.1 hH.2.1 hstrip hseg
  have hc : IsCompact (sectionBody f g 1) := hrep ▸ hH.1
  have hcover : IsTranslationCover (sectionBody f g 1) := hrep ▸ hH.2.2
  have hlower := normalized_width_one_lower_bound hc hf hg hfc hgc
    (fun x hx => add_nonneg (hfn x hx) (hgn x hx)) hcover
  rw [← hrep] at hlower
  exact hlower.trans_eq harea

/-- The same geometric result for any horizontally translated unit strip. -/
theorem horizontal_unitStrip_cover_lower_bound {K : Set Plane}
    (hK : IsConvexTranslationCover K) {a : ℝ}
    (hs : ∀ p ∈ K, a ≤ p 0 ∧ p 0 ≤ a + 1) : optimalArea ≤ area K := by
  let t : Plane := point (-a) 0
  let H : Set Plane := (fun p => p + t) '' K
  have hH : IsConvexTranslationCover H := by
    refine ⟨hK.1.image (continuous_id.add continuous_const), ?_, cover_translate hK.2.2 t⟩
    simpa only [add_comm] using hK.2.1.translate t
  have hstrip : InUnitStrip H := by
    rintro p ⟨q, hq, rfl⟩
    change 0 ≤ q 0 + -a ∧ q 0 + -a ≤ 1
    obtain ⟨hq0, hq1⟩ := hs q hq
    constructor <;> linarith
  have hb := unitStrip_cover_lower_bound hH hstrip
  exact hb.trans_eq (area_translate K t)

end TranslationCover
