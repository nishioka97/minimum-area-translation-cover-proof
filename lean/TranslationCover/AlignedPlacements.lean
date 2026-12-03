import TranslationCover.Basic
import TranslationCover.WidthOne

/-!
# Alignment of two continuously rotating targets

The targets used here are a circular arc of angular length `pi / 3`, together
with its centre.  Their diameter is at most one.  The full Reuleaux triangle
is not needed for the endpoint estimate.
-/

noncomputable section
open Set Metric
open scoped Pointwise

namespace TranslationCover.Alignment

/-- A compact graph with connected base and connected fibres is connected. -/
theorem compact_graph_preconnected {X Y : Type*}
    [TopologicalSpace X] [T2Space X] [TopologicalSpace Y]
    {S : Set (X × Y)} (hc : IsCompact S)
    (hb : IsPreconnected (Prod.fst '' S))
    (hf : ∀ x, IsPreconnected {y : Y | (x, y) ∈ S}) :
    IsPreconnected S := by
  apply isPreconnected_closed_iff.mpr
  intro U V hU hV hcover hSU hSV
  have hUc : IsCompact (S ∩ U) := hc.inter_right hU
  have hVc : IsCompact (S ∩ V) := hc.inter_right hV
  have hprojcover : Prod.fst '' S ⊆
      Prod.fst '' (S ∩ U) ∪ Prod.fst '' (S ∩ V) := by
    rintro x ⟨p, hp, rfl⟩
    rcases hcover hp with hu | hv
    · exact Or.inl ⟨p, ⟨hp, hu⟩, rfl⟩
    · exact Or.inr ⟨p, ⟨hp, hv⟩, rfl⟩
  have hleft : (Prod.fst '' S ∩ Prod.fst '' (S ∩ U)).Nonempty := by
    obtain ⟨p, hp, hu⟩ := hSU
    exact ⟨p.1, ⟨p, hp, rfl⟩, ⟨p, ⟨hp, hu⟩, rfl⟩⟩
  have hright : (Prod.fst '' S ∩ Prod.fst '' (S ∩ V)).Nonempty := by
    obtain ⟨p, hp, hv⟩ := hSV
    exact ⟨p.1, ⟨p, hp, rfl⟩, ⟨p, ⟨hp, hv⟩, rfl⟩⟩
  obtain ⟨x, _, hxU, hxV⟩ := isPreconnected_closed_iff.mp hb
    (Prod.fst '' (S ∩ U)) (Prod.fst '' (S ∩ V))
    (hUc.image continuous_fst).isClosed (hVc.image continuous_fst).isClosed
    hprojcover hleft hright
  obtain ⟨⟨x1, y⟩, ⟨hxy, hyU⟩, h1⟩ := hxU
  change x1 = x at h1
  subst x1
  obtain ⟨⟨x', z⟩, ⟨hxz, hzV⟩, he⟩ := hxV
  change x' = x at he
  subst x'
  have hcxy : Continuous (fun y : Y => (x, y)) := continuous_const.prodMk continuous_id
  obtain ⟨w, hwS, hwU, hwV⟩ := isPreconnected_closed_iff.mp (hf x)
    ((fun y : Y => (x, y)) ⁻¹' U) ((fun y : Y => (x, y)) ⁻¹' V)
    (hU.preimage hcxy) (hV.preimage hcxy)
    (fun _ h => hcover h) ⟨y, hxy, hyU⟩ ⟨z, hxz, hzV⟩
  exact ⟨(x, w), hwS, hwU, hwV⟩

def arcPoint (φ θ : ℝ) : Plane :=
  point (Real.sin (θ - φ)) (Real.cos (θ - φ))

def arcTarget (φ : ℝ) : Set Plane :=
  insert 0 (arcPoint φ '' Icc (-WidthOne.angle) WidthOne.angle)

theorem arcPoint_continuous (θ : ℝ) : Continuous (fun φ => arcPoint φ θ) := by
  apply continuous_pi
  intro i
  fin_cases i
  · change Continuous (fun φ : ℝ => Real.sin (θ - φ))
    fun_prop
  · change Continuous (fun φ : ℝ => Real.cos (θ - φ))
    fun_prop

theorem arcPoint_dist_zero (φ θ : ℝ) : dist (arcPoint φ θ) 0 = 1 := by
  have hz : (0 : Plane) = point 0 0 := by ext i; fin_cases i <;> rfl
  rw [hz, arcPoint, dist_point]
  simpa using congrArg Real.sqrt (Real.sin_sq_add_cos_sq (θ - φ))

theorem arcPoint_dist_le (φ θ ν : ℝ)
    (hθ : θ ∈ Icc (-WidthOne.angle) WidthOne.angle)
    (hν : ν ∈ Icc (-WidthOne.angle) WidthOne.angle) :
    dist (arcPoint φ θ) (arcPoint φ ν) ≤ 1 := by
  have hd : |(θ - φ) - (ν - φ)| ≤ Real.pi / 3 := by
    rw [abs_le]
    dsimp [WidthOne.angle] at hθ hν
    constructor <;> linarith [hθ.1, hθ.2, hν.1, hν.2]
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
    (by linarith [Real.pi_pos] : Real.pi / 3 ≤ Real.pi) hd
  rw [Real.cos_pi_div_three, Real.cos_abs, Real.cos_sub] at hcos
  rw [arcPoint, arcPoint, dist_point, Real.sqrt_le_iff]
  constructor
  · norm_num
  · nlinarith [Real.sin_sq_add_cos_sq (θ - φ), Real.sin_sq_add_cos_sq (ν - φ)]

theorem arcTarget_unitDiameter (φ : ℝ) : UnitDiameter (arcTarget φ) := by
  intro p hp q hq
  rcases hp with rfl | ⟨θ, hθ, rfl⟩
  · rcases hq with rfl | ⟨ν, hν, rfl⟩
    · simp
    · rw [dist_comm, arcPoint_dist_zero]
  · rcases hq with rfl | ⟨ν, hν, rfl⟩
    · rw [arcPoint_dist_zero]
    · exact arcPoint_dist_le φ θ ν hθ hν

def placementGraph (K : Set Plane) : Set (ℝ × (Plane × Plane)) :=
  {w | w.1 ∈ Icc (-WidthOne.angle) WidthOne.angle ∧
    w.2.1 ∈ K ∧ w.2.2 ∈ K ∧
    ∀ θ ∈ Icc (-WidthOne.angle) WidthOne.angle,
      arcPoint w.1 θ + w.2.1 ∈ K ∧ -arcPoint w.1 θ + w.2.2 ∈ K}

theorem placementGraph_compact {K : Set Plane} (hc : IsCompact K) :
    IsCompact (placementGraph K) := by
  have hclosed : IsClosed {w : ℝ × (Plane × Plane) |
      ∀ θ ∈ Icc (-WidthOne.angle) WidthOne.angle,
        arcPoint w.1 θ + w.2.1 ∈ K ∧ -arcPoint w.1 θ + w.2.2 ∈ K} := by
    simp only [setOf_forall]
    apply isClosed_biInter
    intro θ _
    apply IsClosed.inter
    · exact hc.isClosed.preimage
        (((arcPoint_continuous θ).comp continuous_fst).add
          (continuous_fst.comp continuous_snd))
    · exact hc.isClosed.preimage
        (((arcPoint_continuous θ).comp continuous_fst).neg.add
          (continuous_snd.comp continuous_snd))
  convert (isCompact_Icc (a := -WidthOne.angle) (b := WidthOne.angle)).prod
    (hc.prod hc) |>.inter_right hclosed using 1
  ext w
  simp [placementGraph, and_assoc]

theorem placementGraph_fibre_convex {K : Set Plane} (hconv : Convex ℝ K) (φ : ℝ) :
    Convex ℝ {z : Plane × Plane | (φ, z) ∈ placementGraph K} := by
  intro p hp q hq a b ha hb hab
  refine ⟨hp.1, hconv hp.2.1 hq.2.1 ha hb hab,
    hconv hp.2.2.1 hq.2.2.1 ha hb hab, ?_⟩
  intro θ hθ
  have hpθ := hp.2.2.2 θ hθ
  have hqθ := hq.2.2.2 θ hθ
  have he (v p q : Plane) : a • (v + p) + b • (v + q) = v + (a • p + b • q) := by
    simp only [smul_add]
    rw [show a • v + a • p + (b • v + b • q) =
      (a • v + b • v) + (a • p + b • q) by abel, ← add_smul, hab, one_smul]
  constructor
  · simpa only [Prod.smul_fst, Prod.fst_add, he] using
      hconv hpθ.1 hqθ.1 ha hb hab
  · simpa only [Prod.smul_snd, Prod.snd_add, he] using
      hconv hpθ.2 hqθ.2 ha hb hab

theorem placementGraph_fibre_nonempty {K : Set Plane} (hK : IsTranslationCover K)
    (φ : ℝ) (hφ : φ ∈ Icc (-WidthOne.angle) WidthOne.angle) :
    ∃ z : Plane × Plane, (φ, z) ∈ placementGraph K := by
  obtain ⟨p, hp⟩ := hK (arcTarget φ) (arcTarget_unitDiameter φ)
  have hneg : UnitDiameter ((fun p : Plane => -p) '' arcTarget φ) :=
    (arcTarget_unitDiameter φ).isometry_image (isometry_neg : Isometry (fun p : Plane => -p))
  obtain ⟨q, hq⟩ := hK _ hneg
  refine ⟨(p, q), hφ, ?_, ?_, ?_⟩
  · simpa using hp 0 (by simp [arcTarget])
  · simpa using hq 0 ⟨0, by simp [arcTarget], by simp⟩
  · intro θ hθ
    have hmem : arcPoint φ θ ∈ arcTarget φ := Or.inr ⟨θ, hθ, rfl⟩
    exact ⟨hp _ hmem, hq _ ⟨_, hmem, rfl⟩⟩

theorem placementGraph_projection {K : Set Plane} (hK : IsTranslationCover K) :
    Prod.fst '' placementGraph K = Icc (-WidthOne.angle) WidthOne.angle := by
  ext φ
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact hw.1
  · intro hφ
    obtain ⟨z, hz⟩ := placementGraph_fibre_nonempty hK φ hφ
    exact ⟨(φ, z), hz, rfl⟩

theorem placementGraph_preconnected {K : Set Plane}
    (hK : IsConvexTranslationCover K) : IsPreconnected (placementGraph K) := by
  apply compact_graph_preconnected (placementGraph_compact hK.1)
  · rw [placementGraph_projection hK.2.2]
    exact isPreconnected_Icc
  · intro φ
    exact (placementGraph_fibre_convex hK.2.1 φ).isPreconnected

/-- The arc centres can be placed at the same abscissa.  Only the diameter-one
cover condition, compactness, convexity and the horizontal strip are used. -/
theorem exists_aligned_arc_placements {K : Set Plane}
    (hK : IsConvexTranslationCover K) {L : ℝ}
    (hL : L ≤ Real.sqrt 3)
    (hs : ∀ p ∈ K, 0 ≤ p 0 ∧ p 0 ≤ L) :
    ∃ φ ∈ Icc (-WidthOne.angle) WidthOne.angle, ∃ p q : Plane,
      p ∈ K ∧ q ∈ K ∧ p 0 = q 0 ∧
      ∀ θ ∈ Icc (-WidthOne.angle) WidthOne.angle,
        arcPoint φ θ + p ∈ K ∧ -arcPoint φ θ + q ∈ K := by
  have ha := WidthOne.angle_nonneg
  obtain ⟨p, hp⟩ := placementGraph_fibre_nonempty hK.2.2 (-WidthOne.angle)
    ⟨le_rfl, by linarith⟩
  obtain ⟨q, hq⟩ := placementGraph_fibre_nonempty hK.2.2 WidthOne.angle
    ⟨by linarith, le_rfl⟩
  let score : ℝ × (Plane × Plane) → ℝ := fun w => w.2.1 0 - w.2.2 0
  have hscore : Continuous score := by
    dsimp [score]
    fun_prop
  have hsin : Real.sin (WidthOne.angle + WidthOne.angle) = Real.sqrt 3 / 2 := by
    rw [show WidthOne.angle + WidthOne.angle = Real.pi / 3 by
      unfold WidthOne.angle; ring, Real.sin_pi_div_three]
  have hlo : score (-WidthOne.angle, p) ≤ 0 := by
    have hm := hp.2.2.2 WidthOne.angle ⟨by linarith, le_rfl⟩
    have hu := (hs _ hm.1).2
    have hv := (hs _ hm.2).1
    change Real.sin (WidthOne.angle - -WidthOne.angle) + p.1 0 ≤ L at hu
    change 0 ≤ -Real.sin (WidthOne.angle - -WidthOne.angle) + p.2 0 at hv
    simp only [sub_neg_eq_add, hsin] at hu hv
    dsimp [score]
    linarith
  have hhi : 0 ≤ score (WidthOne.angle, q) := by
    have hm := hq.2.2.2 (-WidthOne.angle) ⟨le_rfl, by linarith⟩
    have hu := (hs _ hm.1).1
    have hv := (hs _ hm.2).2
    change 0 ≤ Real.sin (-WidthOne.angle - WidthOne.angle) + q.1 0 at hu
    change -Real.sin (-WidthOne.angle - WidthOne.angle) + q.2 0 ≤ L at hv
    rw [show -WidthOne.angle - WidthOne.angle =
      -(WidthOne.angle + WidthOne.angle) by ring, Real.sin_neg, hsin] at hu hv
    dsimp [score]
    linarith
  obtain ⟨w, hw, hw0⟩ := (placementGraph_preconnected hK).intermediate_value
    hp hq hscore.continuousOn ⟨hlo, hhi⟩
  refine ⟨w.1, hw.1, w.2.1, w.2.2, hw.2.1, hw.2.2.1, ?_, hw.2.2.2⟩
  exact sub_eq_zero.mp hw0

end TranslationCover.Alignment
