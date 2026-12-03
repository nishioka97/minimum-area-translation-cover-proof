import TranslationCover.OrientedWidthOne

/-!
# The minimum width and the difference body

The directional width is the difference of the actual extremal scalar
projections. Compactness gives an attaining direction. Convexity and Hilbert
space projection then identify the minimum width with the radius of the
largest origin-centred ball contained in the difference body.
-/

noncomputable section

open Set Metric
open scoped InnerProductSpace Pointwise

namespace TranslationCover

def directionalWidth (K : Set Plane) (u : Plane) : ℝ :=
  sSup ((fun p => ⟪u, p⟫_ℝ) '' K) - sInf ((fun p => ⟪u, p⟫_ℝ) '' K)

def minimumWidth (K : Set Plane) : ℝ :=
  sInf (directionalWidth K '' sphere (0 : Plane) 1)

theorem directionalWidth_continuous {K : Set Plane} (hK : IsCompact K) :
    Continuous (directionalWidth K) := by
  exact (hK.continuous_sSup (by fun_prop)).sub (hK.continuous_sInf (by fun_prop))

theorem unit_sphere_nonempty : (sphere (0 : Plane) 1).Nonempty := by
  refine ⟨EuclideanSpace.single 0 1, ?_⟩
  simp

theorem exists_minimumWidth_direction {K : Set Plane} (hK : IsCompact K) :
    ∃ u : Plane, ‖u‖ = 1 ∧ directionalWidth K u = minimumWidth K ∧
      ∀ v : Plane, ‖v‖ = 1 → minimumWidth K ≤ directionalWidth K v := by
  obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0 : Plane) 1).exists_isMinOn
    unit_sphere_nonempty (directionalWidth_continuous hK).continuousOn
  have hleast : IsLeast (directionalWidth K '' sphere (0 : Plane) 1)
      (directionalWidth K u) := by
    refine ⟨⟨u, hu, rfl⟩, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    exact hmin hv
  have heq : minimumWidth K = directionalWidth K u := hleast.csInf_eq
  refine ⟨u, by simpa using hu, heq.symm, ?_⟩
  intro v hv
  rw [heq]
  exact hmin (by simpa using hv)

theorem inStrip_extreme_projections {K : Set Plane} (hK : IsCompact K) (u : Plane) :
    InStrip K u (sInf ((fun p => ⟪u, p⟫_ℝ) '' K))
      (sSup ((fun p => ⟪u, p⟫_ℝ) '' K)) := by
  have hc := hK.image (by fun_prop : Continuous (fun p => ⟪u, p⟫_ℝ))
  intro p hp
  exact ⟨csInf_le hc.bddBelow ⟨p, hp, rfl⟩,
    le_csSup hc.bddAbove ⟨p, hp, rfl⟩⟩

theorem directionalWidth_ge_one {K : Set Plane} (hK : IsConvexTranslationCover K)
    {u : Plane} (hu : ‖u‖ = 1) : 1 ≤ directionalWidth K u :=
  strip_width_ge_one hK.2.2 hu (inStrip_extreme_projections hK.1 u)

theorem minimumWidth_ge_one {K : Set Plane} (hK : IsConvexTranslationCover K) :
    1 ≤ minimumWidth K := by
  obtain ⟨u, hu, he, _⟩ := exists_minimumWidth_direction hK.1
  rw [← he]
  exact directionalWidth_ge_one hK hu

theorem differenceBody_compact {K : Set Plane} (hK : IsCompact K) :
    IsCompact (K - K) := by
  have he : (fun p : Plane × Plane => p.1 - p.2) '' (K ×ˢ K) = K - K := by
    ext z
    simp only [mem_image, mem_prod, mem_sub]
    constructor
    · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, he⟩
      exact ⟨x, hx, y, hy, he⟩
    · rintro ⟨x, hx, y, hy, he⟩
      exact ⟨(x, y), ⟨hx, hy⟩, he⟩
  rw [← he]
  exact (hK.prod hK).image (continuous_fst.sub continuous_snd)

theorem differenceBody_nonempty {K : Set Plane} (hK : K.Nonempty) :
    (K - K).Nonempty := by
  obtain ⟨p, hp⟩ := hK
  exact ⟨0, Set.mem_sub.mpr ⟨p, hp, p, hp, sub_self p⟩⟩

theorem directionalWidth_eq_difference_support {K : Set Plane}
    (hK : IsCompact K) (hne : K.Nonempty) (u : Plane) :
    directionalWidth K u = sSup ((fun p => ⟪u, p⟫_ℝ) '' (K - K)) := by
  have hc := hK.image (by fun_prop : Continuous (fun p => ⟪u, p⟫_ℝ))
  have hn := hne.image (fun p => ⟪u, p⟫_ℝ)
  obtain ⟨p, hp, hpmax⟩ := hc.sSup_mem hn
  obtain ⟨q, hq, hqmin⟩ := hc.sInf_mem hn
  symm
  apply IsGreatest.csSup_eq
  refine ⟨?_, ?_⟩
  · refine ⟨p - q, Set.mem_sub.mpr ⟨p, hp, q, hq, rfl⟩, ?_⟩
    simp only [inner_sub_right, hpmax, hqmin, directionalWidth]
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_sub.mp hz
    have h := inStrip_extreme_projections hK u
    change ⟪u, a - b⟫_ℝ ≤ sSup ((fun p => ⟪u, p⟫_ℝ) '' K) -
      sInf ((fun p => ⟪u, p⟫_ℝ) '' K)
    rw [inner_sub_right]
    linarith [(h a ha).2, (h b hb).1]

/-- The separation needed here is obtained from the nearest point in the
compact convex set, so no dual-space representation is assumed. -/
theorem closedBall_subset_of_support_lower_bound {D : Set Plane}
    (hc : IsCompact D) (hne : D.Nonempty) (hconv : Convex ℝ D) {L : ℝ}
    (hwidth : ∀ u : Plane, ‖u‖ = 1 → L ≤ sSup ((fun p => ⟪u, p⟫_ℝ) '' D)) :
    closedBall (0 : Plane) L ⊆ D := by
  intro z hz
  by_contra hzD
  obtain ⟨p, hp, hnear⟩ := exists_norm_eq_iInf_of_complete_convex hne hc.isComplete hconv z
  have hw : z - p ≠ 0 := by
    intro he
    exact hzD ((sub_eq_zero.mp he).symm ▸ hp)
  have hwpos : 0 < ‖z - p‖ := norm_pos_iff.mpr hw
  let u : Plane := ‖z - p‖⁻¹ • (z - p)
  have hu : ‖u‖ = 1 := norm_smul_inv_norm hw
  have hsep := (norm_eq_iInf_iff_real_inner_le_zero hconv hp).mp hnear
  have hsupport : sSup ((fun q => ⟪u, q⟫_ℝ) '' D) ≤ ⟪u, p⟫_ℝ := by
    apply csSup_le (hne.image _)
    rintro _ ⟨q, hq, rfl⟩
    have h := mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hwpos.le) (hsep q hq)
    simp only [u, inner_sub_right, real_inner_smul_left] at *
    nlinarith
  have hgap : ⟪u, z⟫_ℝ - ⟪u, p⟫_ℝ = ‖z - p‖ := by
    rw [← inner_sub_right]
    change ⟪‖z - p‖⁻¹ • (z - p), z - p⟫_ℝ = ‖z - p‖
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp
    ring
  have hbound : ⟪u, z⟫_ℝ ≤ L := by
    have hnorm : ‖z‖ ≤ L := by simpa using hz
    calc
      ⟪u, z⟫_ℝ ≤ ‖u‖ * ‖z‖ := real_inner_le_norm u z
      _ ≤ L := by simpa [hu] using hnorm
  linarith [hwidth u hu]

/-- A genuine minimum-width hypothesis forces the full difference disk. -/
theorem minimumWidth_closedBall_subset_difference {K : Set Plane}
    (hK : IsCompact K) (hne : K.Nonempty) (hconv : Convex ℝ K) :
    closedBall (0 : Plane) (minimumWidth K) ⊆ K - K := by
  apply closedBall_subset_of_support_lower_bound (differenceBody_compact hK)
    (differenceBody_nonempty hne) (hconv.sub hconv)
  intro u hu
  rw [← directionalWidth_eq_difference_support hK hne]
  obtain ⟨_, _, _, hmin⟩ := exists_minimumWidth_direction hK
  exact hmin u hu

theorem cover_minimumWidth_difference_disk {K : Set Plane}
    (hK : IsConvexTranslationCover K) :
    closedBall (0 : Plane) (minimumWidth K) ⊆ K - K :=
  minimumWidth_closedBall_subset_difference hK.1 (cover_nonempty hK.2.2) hK.2.1

end TranslationCover
