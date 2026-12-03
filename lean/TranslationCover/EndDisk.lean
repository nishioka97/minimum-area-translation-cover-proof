import TranslationCover.Sections
import TranslationCover.Sliding
import TranslationCover.DiskIntegral

/-!
# The end correction forced by a difference disk

For a section body, containment of the radius-`L` closed disk in `K - K`
forces the disk-integral lower bound for the end correction. The difference
disk containment is an explicit geometric hypothesis, not a new axiom.
-/

namespace TranslationCover.EndDisk

open Set Metric MeasureTheory
open scoped Pointwise

/-- Two interior points with the same sum as the endpoints give the
two-point rearrangement inequality for a concave function. -/
theorem concave_rearrangement {f : ℝ → ℝ} {s : Set ℝ}
    (hf : ConcaveOn ℝ s f) {a b c e : ℝ} (ha : a ∈ s) (hb : b ∈ s)
    (hac : a ≤ c) (hcb : c ≤ b) (hae : a ≤ e) (heb : e ≤ b)
    (hsum : c + e = a + b) :
    f a + f b ≤ f c + f e := by
  by_cases hab : a = b
  · have hc : c = a := by linarith
    have he : e = a := by linarith
    simp [hab, hc, he]
  · have hablt : a < b := lt_of_le_of_ne (hac.trans hcb) hab
    let t : ℝ := (c - a) / (b - a)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hac) (le_of_lt (sub_pos.mpr hablt))
    have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr hablt)).mpr (by linarith)
    have hc : (1 - t) * a + t * b = c := by
      dsimp [t]
      field_simp [ne_of_gt (sub_pos.mpr hablt)]
      <;> ring
    have he : t * a + (1 - t) * b = e := by
      have h : ((1 - t) * a + t * b) + (t * a + (1 - t) * b) = a + b := by ring
      linarith
    have h₁ := hf.2 ha hb (sub_nonneg.mpr ht1) ht0 (by ring : (1 - t) + t = 1)
    have h₂ := hf.2 ha hb ht0 (sub_nonneg.mpr ht1) (by ring : t + (1 - t) = 1)
    simp only [smul_eq_mul] at h₁ h₂
    rw [hc] at h₁
    rw [he] at h₂
    linarith

/-- Extract both cross-section inequalities from one realized difference. -/
theorem cross_bounds_of_difference {f g : ℝ → ℝ} {L y t : ℝ}
    (hv : point (L - y) t ∈ sectionBody f g L - sectionBody f g L) :
    ∃ u ∈ Icc 0 y,
      t ≤ f (L - y + u) + g u ∧ -t ≤ f u + g (L - y + u) := by
  obtain ⟨p, hp, q, hq, hpq⟩ := Set.mem_sub.mp hv
  have hx : p 0 - q 0 = L - y := congrArg (fun v : Plane => v 0) hpq
  have ht : p 1 - q 1 = t := congrArg (fun v : Plane => v 1) hpq
  have hpx : p 0 = L - y + q 0 := by linarith
  change 0 ≤ p 0 ∧ p 0 ≤ L ∧ -g (p 0) ≤ p 1 ∧ p 1 ≤ f (p 0) at hp
  change 0 ≤ q 0 ∧ q 0 ≤ L ∧ -g (q 0) ≤ q 1 ∧ q 1 ≤ f (q 0) at hq
  refine ⟨q 0, ⟨hq.1, by linarith [hp.2.1]⟩, ?_, ?_⟩
  · rw [← hpx]
    linarith [hp.2.2.2, hq.2.2.1]
  · rw [← hpx]
    linarith [hq.2.2.2, hp.2.2.1]

theorem circle_point_mem_closedBall (L y t : ℝ) (hL : 0 ≤ L)
    (ht : t ^ 2 = y * (2 * L - y)) :
    point (L - y) t ∈ closedBall (0 : Plane) L := by
  have hzero : point 0 0 = (0 : Plane) := by ext i; fin_cases i <;> rfl
  change dist (point (L - y) t) 0 ≤ L
  rw [← hzero, dist_point]
  simp only [sub_zero]
  rw [show (L - y) ^ 2 + t ^ 2 = L ^ 2 by nlinarith [ht], Real.sqrt_sq hL]

theorem end_profiles_ge_disk_pointwise
    (f g : ℝ → ℝ) (d m y : ℝ) (hd : 0 ≤ d)
    (hf : ConcaveOn ℝ (Icc 0 (1 + d)) f)
    (hg : ConcaveOn ℝ (Icc 0 (1 + d)) g)
    (hm : m ∈ Icc 0 (1 + d))
    (hmax : ∀ z ∈ Icc 0 (1 + d), f z + g z ≤ f m + g m)
    (hdiff : closedBall (0 : Plane) (1 + d) ⊆
      sectionBody f g (1 + d) - sectionBody f g (1 + d))
    (hy : y ∈ Icc 0 d) :
    2 * Real.sqrt (y * (2 * (1 + d) - y)) ≤
      Sliding.leftProfile (fun z => f z + g z) m y +
      Sliding.rightProfile (fun z => f z + g z) m (1 + d - y) := by
  let W : ℝ → ℝ := fun z => f z + g z
  let t := Real.sqrt (y * (2 * (1 + d) - y))
  have hL : 0 ≤ 1 + d := by linarith
  have ht : t ^ 2 = y * (2 * (1 + d) - y) :=
    Real.sq_sqrt (mul_nonneg hy.1 (by linarith [hy.2]))
  have hpos := hdiff (circle_point_mem_closedBall (1 + d) y t hL ht)
  have hneg := hdiff (circle_point_mem_closedBall (1 + d) y (-t) hL (by simpa using ht))
  obtain ⟨u, hu, hfu, _⟩ := cross_bounds_of_difference hpos
  obtain ⟨v, hv, _, hgv⟩ := cross_bounds_of_difference hneg
  simp only [neg_neg] at hgv
  have hW : ConcaveOn ℝ (Icc 0 (1 + d)) W := hf.add hg
  have hyL : y ∈ Icc 0 (1 + d) := ⟨hy.1, by linarith [hy.2]⟩
  have hLy : 1 + d - y ∈ Icc 0 (1 + d) := by
    constructor <;> linarith [hy.1, hy.2]
  have hleft := Sliding.leftProfile_isGreatest W (1 + d) m y hW hm hmax hyL
  have hright := Sliding.rightProfile_isGreatest W (1 + d) m (1 + d - y) hW hm hmax hLy
  change 2 * t ≤ Sliding.leftProfile W m y + Sliding.rightProfile W m (1 + d - y)
  rcases le_total u v with huv | hvu
  · have huL : u ∈ Icc 0 (1 + d) := ⟨hu.1, by linarith [hu.2, hy.2]⟩
    have hLvL : 1 + d - y + v ∈ Icc 0 (1 + d) := by
      constructor <;> linarith [hv.1, hv.2, hy.2]
    have hswap := concave_rearrangement hg huL hLvL
      (c := v) (e := 1 + d - y + u) huv (by linarith [hy.2])
      (by linarith [hy.2]) (by linarith) (by ring)
    have hl := hleft.2 (show W v ∈ W '' Icc 0 y from ⟨v, hv, rfl⟩)
    have hr := hright.2 (show W (1 + d - y + u) ∈ W '' Icc (1 + d - y) (1 + d) from
      ⟨_, ⟨by linarith [hu.1], by linarith [hu.2]⟩, rfl⟩)
    dsimp [W] at hl hr
    linarith
  · have hvL : v ∈ Icc 0 (1 + d) := ⟨hv.1, by linarith [hv.2, hy.2]⟩
    have hLuL : 1 + d - y + u ∈ Icc 0 (1 + d) := by
      constructor <;> linarith [hu.1, hu.2, hy.2]
    have hswap := concave_rearrangement hf hvL hLuL
      (c := u) (e := 1 + d - y + v) hvu (by linarith [hy.2])
      (by linarith [hy.2]) (by linarith) (by ring)
    have hl := hleft.2 (show W u ∈ W '' Icc 0 y from ⟨u, hu, rfl⟩)
    have hr := hright.2 (show W (1 + d - y + v) ∈ W '' Icc (1 + d - y) (1 + d) from
      ⟨_, ⟨by linarith [hv.1], by linarith [hv.2]⟩, rfl⟩)
    dsimp [W] at hl hr
    linarith

/-- The geometric disk estimate, with both sides given by actual integrals. -/
theorem diskIntegral_le_endCorrection
    (f g : ℝ → ℝ) (d m : ℝ) (hd : 0 ≤ d)
    (hfc : ContinuousOn f (Icc 0 (1 + d)))
    (hgc : ContinuousOn g (Icc 0 (1 + d)))
    (hf : ConcaveOn ℝ (Icc 0 (1 + d)) f)
    (hg : ConcaveOn ℝ (Icc 0 (1 + d)) g)
    (hm : m ∈ Icc 0 (1 + d))
    (hmax : ∀ z ∈ Icc 0 (1 + d), f z + g z ≤ f m + g m)
    (hdiff : closedBall (0 : Plane) (1 + d) ⊆
      sectionBody f g (1 + d) - sectionBody f g (1 + d)) :
    DiskIntegral.diskIntegral d ≤ Sliding.endCorrection (fun z => f z + g z) d m := by
  let W : ℝ → ℝ := fun z => f z + g z
  have hWc : ContinuousOn W (Icc 0 (1 + d)) := hfc.add hgc
  have hleft := Sliding.leftProfile_continuousOn W (1 + d) m hWc hm
  have hright := Sliding.rightProfile_continuousOn W (1 + d) m hWc hm
  have hleftD : ContinuousOn (Sliding.leftProfile W m) (Icc 0 d) := by
    apply hleft.mono
    intro y hy
    exact ⟨hy.1, by linarith [hy.2]⟩
  have hrightD : ContinuousOn (fun y => Sliding.rightProfile W m (1 + d - y)) (Icc 0 d) := by
    apply hright.comp ((continuous_const.sub continuous_id).continuousOn)
    intro y hy
    dsimp
    constructor <;> linarith [hy.1, hy.2]
  have hEnd : IntervalIntegrable
      (fun y => Sliding.leftProfile W m y + Sliding.rightProfile W m (1 + d - y)) volume 0 d :=
    (hleftD.add hrightD).intervalIntegrable_of_Icc hd
  have hDisk : IntervalIntegrable
      (fun y : ℝ => 2 * Real.sqrt (y * (2 * (1 + d) - y))) volume 0 d :=
    (by fun_prop : Continuous
      (fun y : ℝ => 2 * Real.sqrt (y * (2 * (1 + d) - y)))).intervalIntegrable 0 d
  have hint := intervalIntegral.integral_mono_on hd hDisk hEnd
    (fun y hy => end_profiles_ge_disk_pointwise f g d m y hd hf hg hm hmax hdiff hy)
  rw [intervalIntegral.integral_const_mul, ← DiskIntegral.diskIntegral_eq_end_integral] at hint
  exact hint

/-- A maximizer-free form of the end-correction estimate. -/
theorem diskIntegral_le_endMaximumCorrection
    (f g : ℝ → ℝ) (d : ℝ) (hd : 0 ≤ d)
    (hfc : ContinuousOn f (Icc 0 (1 + d)))
    (hgc : ContinuousOn g (Icc 0 (1 + d)))
    (hf : ConcaveOn ℝ (Icc 0 (1 + d)) f)
    (hg : ConcaveOn ℝ (Icc 0 (1 + d)) g)
    (hdiff : closedBall (0 : Plane) (1 + d) ⊆
      sectionBody f g (1 + d) - sectionBody f g (1 + d)) :
    DiskIntegral.diskIntegral d ≤ Sliding.endMaximumCorrection (fun z => f z + g z) d := by
  let W : ℝ → ℝ := fun z => f z + g z
  have hWc : ContinuousOn W (Icc 0 (1 + d)) := hfc.add hgc
  have hWconc : ConcaveOn ℝ (Icc 0 (1 + d)) W := hf.add hg
  obtain ⟨m, hm, hmax⟩ := Sliding.exists_maximizer W (1 + d) (by linarith) hWc
  rw [Sliding.endMaximumCorrection_eq W d m hd hWconc hm hmax]
  exact diskIntegral_le_endCorrection f g d m hd hfc hgc hf hg hm hmax hdiff

#print axioms diskIntegral_le_endCorrection
#print axioms diskIntegral_le_endMaximumCorrection

end TranslationCover.EndDisk
