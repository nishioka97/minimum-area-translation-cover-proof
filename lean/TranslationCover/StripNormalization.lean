import TranslationCover.Basic

/-! # Normalization inside a strip of width one -/

noncomputable section
open Set Metric MeasureTheory

namespace TranslationCover

def InUnitStrip (K : Set Plane) : Prop :=
  ∀ p ∈ K, 0 ≤ p 0 ∧ p 0 ≤ 1

theorem area_translate (K : Set Plane) (t : Plane) :
    area ((fun p => p + t) '' K) = area K := by
  simp only [area, Set.image_add_right, measure_preimage_add_right]

theorem halfBall_center_of_unitStrip {K : Set Plane} (hs : InUnitStrip K)
    {z : Plane} (hz : closedBall z (1 / 2) ⊆ K) : z 0 = 1 / 2 := by
  let u : Plane := EuclideanSpace.single 0 1
  have hu : ‖u‖ = 1 := by simp [u]
  have hp : z + (1 / 2 : ℝ) • u ∈ closedBall z (1 / 2) := by
    simp [mem_closedBall, dist_eq_norm, norm_smul, hu]
  have hm : z - (1 / 2 : ℝ) • u ∈ closedBall z (1 / 2) := by
    simp [mem_closedBall, dist_eq_norm, norm_smul, hu]
  have hright := (hs _ (hz hp)).2
  have hleft := (hs _ (hz hm)).1
  change z 0 + (1 / 2 : ℝ) * u 0 ≤ 1 at hright
  change 0 ≤ z 0 - (1 / 2 : ℝ) * u 0 at hleft
  have hu0 : u 0 = 1 := by simp [u]
  rw [hu0] at hright hleft
  linarith

/-- A vertical translation puts a unit horizontal segment on the axis. -/
theorem exists_unitStrip_normalization {K : Set Plane}
    (hK : IsConvexTranslationCover K) (hs : InUnitStrip K) :
    ∃ H : Set Plane, IsConvexTranslationCover H ∧ InUnitStrip H ∧
      (∀ x ∈ Icc (0 : ℝ) 1, point x 0 ∈ H) ∧ area H = area K := by
  obtain ⟨z, hz⟩ := cover_contains_halfBall hK.2.2
  have hxcenter := halfBall_center_of_unitStrip hs hz
  let t : Plane := point 0 (-(z 1))
  let H : Set Plane := (fun p => p + t) '' K
  refine ⟨H, ?_, ?_, ?_, area_translate K t⟩
  · refine ⟨hK.1.image (continuous_id.add continuous_const), ?_, cover_translate hK.2.2 t⟩
    simpa only [add_comm] using hK.2.1.translate t
  · rintro p ⟨q, hq, rfl⟩
    have ht0 : t 0 = 0 := rfl
    change 0 ≤ q 0 + t 0 ∧ q 0 + t 0 ≤ 1
    simpa [ht0] using hs q hq
  · intro x hx
    have hmem : point x (z 1) ∈ closedBall z (1 / 2) := by
      rw [mem_closedBall, ← point_coordinates z, dist_point]
      simp [hxcenter, Real.sqrt_sq_eq_abs]
      apply abs_le.mpr
      constructor <;> norm_num at * <;> linarith [hx.1, hx.2]
    refine ⟨point x (z 1), hz hmem, ?_⟩
    ext i
    fin_cases i <;> simp [t, point]

end TranslationCover
