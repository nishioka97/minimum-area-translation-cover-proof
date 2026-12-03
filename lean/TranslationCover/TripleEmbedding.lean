import TranslationCover.GeneralNormalization
import TranslationCover.CandidateShape
import TranslationCover.ReuleauxWidth

/-!
# Embedding three points in an equilateral disk intersection

The longest pair is placed horizontally by an orthogonal transformation.
The third point belongs to the two longest-pair disks; the resulting
rectangle bound puts it in the disk about the equilateral apex as well.
-/

noncomputable section

open Set Metric
open scoped InnerProductSpace

namespace TranslationCover

def verticalReflectionIsometry : Plane ≃ₗᵢ[ℝ] Plane :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := reflectVerticalLinear
      norm_map' := by
        intro p
        have h := isometry_reflectVertical.dist_eq p 0
        simpa only [reflectVertical, PiLp.zero_apply, neg_zero, point_zero,
          point_one, show point 0 0 = (0 : Plane) by ext i; fin_cases i <;> rfl,
          dist_zero_right] using h }
    (Function.Involutive.surjective reflectVertical_involutive)

@[simp] theorem verticalReflectionIsometry_apply (p : Plane) :
    verticalReflectionIsometry p = reflectVertical p := rfl

theorem exists_orthogonal_pair_coordinates (a b : Plane) (hab : a ≠ b) :
    ∃ e : Plane ≃ₗᵢ[ℝ] Plane, e (b - a) = point (dist a b) 0 := by
  have hw : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hwpos : 0 < ‖b - a‖ := norm_pos_iff.mpr hw
  let u : Plane := ‖b - a‖⁻¹ • (b - a)
  let e0 : Plane := EuclideanSpace.single 0 1
  have hu : ‖u‖ = 1 := norm_smul_inv_norm hw
  have he0 : ‖e0‖ = 1 := by simp [e0]
  let e : Plane ≃ₗᵢ[ℝ] Plane := Submodule.reflection (ℝ ∙ (u - e0))ᗮ
  have heu : e u = e0 := Submodule.reflection_sub (hu.trans he0.symm)
  have hwscale : b - a = ‖b - a‖ • u := by
    simp [u, smul_smul, ne_of_gt hwpos]
  refine ⟨e, ?_⟩
  rw [hwscale, map_smul, heu]
  have hdist : dist a b = ‖b - a‖ := by rw [dist_comm, dist_eq_norm]
  rw [hdist]
  ext i
  fin_cases i <;> simp [point, e0]

theorem exists_upper_pair_coordinates (a b c : Plane) (hab : a ≠ b) :
    ∃ e : Plane ≃ₗᵢ[ℝ] Plane,
      e (b - a) = point (dist a b) 0 ∧ 0 ≤ (e (c - a)) 1 := by
  obtain ⟨e, he⟩ := exists_orthogonal_pair_coordinates a b hab
  by_cases hc : 0 ≤ (e (c - a)) 1
  · exact ⟨e, he, hc⟩
  · refine ⟨e.trans verticalReflectionIsometry, ?_, ?_⟩
    · simp [he, reflectVertical]
    · change 0 ≤ -((e (c - a)) 1)
      linarith

/-- In the longest-pair coordinates the third vertex is in the rectangle
`[0,t] × [0,sqrt(3)*t/2]`, and hence in the apex disk of radius `t`. -/
theorem longest_pair_apex_disk (t x y : ℝ) (ht : 0 < t) (hy : 0 ≤ y)
    (ha : x ^ 2 + y ^ 2 ≤ t ^ 2) (hb : (x - t) ^ 2 + y ^ 2 ≤ t ^ 2) :
    0 ≤ x ∧ x ≤ t ∧ y ≤ candidateB * t ∧
      (x - t / 2) ^ 2 + (y - candidateB * t) ^ 2 ≤ t ^ 2 := by
  have hx0 : 0 ≤ x := by
    by_contra hn
    have hx : x < 0 := lt_of_not_ge hn
    nlinarith [sq_nonneg x, sq_nonneg y]
  have hxt : x ≤ t := by nlinarith [sq_nonneg y]
  have hy2 : y ^ 2 ≤ 3 / 4 * t ^ 2 := by nlinarith [sq_nonneg (x - t / 2)]
  have hbpos : 0 < candidateB := lt_trans (by norm_num) candidateB_bounds.1
  have hbsq : candidateB ^ 2 = 3 / 4 := candidateB_sq
  have hbt : 0 < candidateB * t := mul_pos hbpos ht
  have hbt2 : (candidateB * t) ^ 2 = 3 / 4 * t ^ 2 := by rw [mul_pow, hbsq]
  have hyt : y ≤ candidateB * t := by nlinarith
  have hxprod := mul_nonneg hx0 (sub_nonneg.mpr hxt)
  have hyprod := mul_nonneg hy (show 0 ≤ 2 * (candidateB * t) - y by linarith)
  refine ⟨hx0, hxt, hyt, ?_⟩
  nlinarith only [hxprod, hyprod, hbt2]

theorem scaled_lens_point_mem_candidateReuleaux (t x y : ℝ)
    (ht : 0 < t) (ht1 : t ≤ 1) (hy : 0 ≤ y)
    (ha : x ^ 2 + y ^ 2 ≤ t ^ 2) (hb : (x - t) ^ 2 + y ^ 2 ≤ t ^ 2) :
    point x y ∈ candidateReuleaux := by
  have hc := (longest_pair_apex_disk t x y ht hy ha hb).2.2.2
  have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht
  have hz : point (x / t) (y / t) ∈ candidateReuleaux := by
    change ((dist (point (x / t) (y / t)) (point 0 0) ≤ 1) ∧
      dist (point (x / t) (y / t)) (point 1 0) ≤ 1) ∧
      dist (point (x / t) (y / t)) (point (1 / 2) candidateB) ≤ 1
    simp only [dist_point, Real.sqrt_le_iff, zero_le_one, true_and, one_pow,
      sub_zero]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · have he : (x / t) ^ 2 + (y / t) ^ 2 = (x ^ 2 + y ^ 2) / t ^ 2 := by ring
      rw [he]
      exact (div_le_one ht2).mpr ha
    · have he : (x / t - 1) ^ 2 + (y / t) ^ 2 =
          ((x - t) ^ 2 + y ^ 2) / t ^ 2 := by
        field_simp [ne_of_gt ht] <;> ring
      rw [he]
      exact (div_le_one ht2).mpr hb
    · have he : (x / t - 1 / 2) ^ 2 + (y / t - candidateB) ^ 2 =
          ((x - t / 2) ^ 2 + (y - candidateB * t) ^ 2) / t ^ 2 := by
        field_simp [ne_of_gt ht] <;> ring
      rw [he]
      exact (div_le_one ht2).mpr hc
  have hconv := candidateReuleaux_convex hz zero_mem_candidateReuleaux
    ht.le (sub_nonneg.mpr ht1) (by ring : t + (1 - t) = 1)
  convert hconv using 1
  ext i
  fin_cases i <;> simp [point] <;> field_simp

theorem triple_embedding_of_longest_pair (a b c : Plane)
    (hab : dist a b ≤ 1) (hca : dist c a ≤ dist a b) (hcb : dist c b ≤ dist a b) :
    ∃ e : Plane ≃ₗᵢ[ℝ] Plane, ∃ t : Plane,
      ({a, b, c} : Set Plane) ⊆ (fun p => e p + t) '' candidateReuleaux := by
  by_cases heq : a = b
  · subst b
    have hceq : c = a := dist_eq_zero.mp (le_antisymm (by simpa using hca) dist_nonneg)
    subst c
    refine ⟨LinearIsometryEquiv.refl ℝ Plane, a, ?_⟩
    intro z hz
    have hza : z = a := by simpa using hz
    subst z
    exact ⟨0, zero_mem_candidateReuleaux, by simp⟩
  obtain ⟨e, he, hcy⟩ := exists_upper_pair_coordinates a b c heq
  let t : ℝ := dist a b
  have ht : 0 < t := dist_pos.mpr heq
  have hzero : point 0 0 = (0 : Plane) := by ext i; fin_cases i <;> rfl
  have hda : dist (e (c - a)) (point 0 0) ≤ t := by
    rw [hzero, dist_zero_right, e.norm_map]
    simpa only [dist_eq_norm] using hca
  have hdb : dist (e (c - a)) (point t 0) ≤ t := by
    rw [← he, e.isometry.dist_eq]
    simpa only [dist_eq_norm, sub_sub_sub_cancel_right] using hcb
  have hcaSq : (e (c - a) 0) ^ 2 + (e (c - a) 1) ^ 2 ≤ t ^ 2 := by
    rw [← point_coordinates (e (c - a)), dist_point] at hda
    simpa only [point_zero, point_one, sub_zero] using (Real.sqrt_le_iff.mp hda).2
  have hcbSq : (e (c - a) 0 - t) ^ 2 + (e (c - a) 1) ^ 2 ≤ t ^ 2 := by
    rw [← point_coordinates (e (c - a)), dist_point] at hdb
    simpa only [point_zero, point_one, sub_zero] using (Real.sqrt_le_iff.mp hdb).2
  have hcR : e (c - a) ∈ candidateReuleaux := by
    have h := scaled_lens_point_mem_candidateReuleaux t (e (c - a) 0) (e (c - a) 1)
      ht hab hcy hcaSq hcbSq
    simpa only [point_coordinates] using h
  have hbR : e (b - a) ∈ candidateReuleaux := by
    rw [he]
    exact scaled_lens_point_mem_candidateReuleaux t t 0 ht hab (by norm_num)
      (by simp) (by simp; positivity)
  refine ⟨e.symm, a, ?_⟩
  intro z hz
  refine ⟨e (z - a), ?_, by simp⟩
  simp only [mem_insert_iff, mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl
  · simpa using zero_mem_candidateReuleaux
  · exact hbR
  · exact hcR

/-- Every diameter-one triple is contained in an actual rigid motion of the
canonical unit Reuleaux triangle. Repeated points are allowed. -/
theorem triple_embedding_candidateReuleaux (a b c : Plane)
    (hdiam : UnitDiameter ({a, b, c} : Set Plane)) :
    ∃ e : Plane ≃ₗᵢ[ℝ] Plane, ∃ t : Plane,
      ({a, b, c} : Set Plane) ⊆ (fun p => e p + t) '' candidateReuleaux := by
  have hab : dist a b ≤ 1 := hdiam a (by simp) b (by simp)
  have hac : dist a c ≤ 1 := hdiam a (by simp) c (by simp)
  have hbc : dist b c ≤ 1 := hdiam b (by simp) c (by simp)
  by_cases hca : dist a c ≤ dist a b
  · by_cases hcb : dist b c ≤ dist a b
    · exact triple_embedding_of_longest_pair a b c hab
        (by simpa only [dist_comm] using hca) (by simpa only [dist_comm] using hcb)
    · obtain ⟨e, t, ht⟩ := triple_embedding_of_longest_pair b c a hbc
        (by linarith) (by linarith)
      refine ⟨e, t, ?_⟩
      intro p hp
      apply ht
      simp only [mem_insert_iff, mem_singleton_iff] at hp ⊢
      tauto
  · by_cases hcb : dist b c ≤ dist a c
    · obtain ⟨e, t, ht⟩ := triple_embedding_of_longest_pair a c b hac
        (by rw [dist_comm b a]; linarith) hcb
      refine ⟨e, t, ?_⟩
      intro p hp
      apply ht
      simp only [mem_insert_iff, mem_singleton_iff] at hp ⊢
      tauto
    · obtain ⟨e, t, ht⟩ := triple_embedding_of_longest_pair b c a hbc
        (by linarith) (by linarith)
      refine ⟨e, t, ?_⟩
      intro p hp
      apply ht
      simp only [mem_insert_iff, mem_singleton_iff] at hp ⊢
      tauto

theorem finite_three_embedding_candidateReuleaux (S : Finset Plane)
    (hcard : S.card ≤ 3) (hdiam : UnitDiameter (S : Set Plane)) :
    ∃ e : Plane ≃ₗᵢ[ℝ] Plane, ∃ t : Plane,
      (S : Set Plane) ⊆ (fun p => e p + t) '' candidateReuleaux := by
  classical
  have hc : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 ∨ S.card = 3 := by omega
  rcases hc with hc | hc | hc | hc
  · have hs : S = ∅ := Finset.card_eq_zero.mp hc
    subst S
    exact ⟨LinearIsometryEquiv.refl ℝ Plane, 0, by simp⟩
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hc
    simpa using triple_embedding_candidateReuleaux a a a (by simpa using hdiam)
  · obtain ⟨a, b, _, rfl⟩ := Finset.card_eq_two.mp hc
    simpa using triple_embedding_candidateReuleaux a b b (by simpa using hdiam)
  · obtain ⟨a, b, c, _, _, _, rfl⟩ := Finset.card_eq_three.mp hc
    simpa using triple_embedding_candidateReuleaux a b c (by simpa using hdiam)

end TranslationCover
