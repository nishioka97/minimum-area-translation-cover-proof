import Mathlib

/-!
# Sliding maxima and the area identity

For a concave profile `W` on `[0,L]`, any point `m` at which the maximum is
attained determines a prefix profile and a suffix profile. Their decomposition
gives an elementary proof of the sliding-area identity using only interval
splitting and affine changes of variables. No uniqueness of `m` is assumed.
-/

namespace TranslationCover.Sliding

open Set MeasureTheory

noncomputable def leftProfile (W : ℝ → ℝ) (m x : ℝ) : ℝ := W (min x m)

noncomputable def rightProfile (W : ℝ → ℝ) (m x : ℝ) : ℝ := W (max x m)

noncomputable def windowValue (W : ℝ → ℝ) (d m x : ℝ) : ℝ :=
  leftProfile W m (x + d) + rightProfile W m x - W m

noncomputable def windowMaximum (W : ℝ → ℝ) (d x : ℝ) : ℝ :=
  sSup (W '' Icc x (x + d))

noncomputable def endCorrection (W : ℝ → ℝ) (d m : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..d, leftProfile W m y + rightProfile W m (1 + d - y)

noncomputable def endMaximumCorrection (W : ℝ → ℝ) (d : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..d,
    sSup (W '' Icc 0 y) + sSup (W '' Icc (1 + d - y) (1 + d))

theorem profile_decomposition (W : ℝ → ℝ) (m x : ℝ) :
    W x = leftProfile W m x + rightProfile W m x - W m := by
  unfold leftProfile rightProfile
  rcases le_total x m with h | h
  · rw [min_eq_left h, max_eq_right h]
    ring
  · rw [min_eq_right h, max_eq_left h]
    ring

theorem monotoneOn_before_maximum (W : ℝ → ℝ) (L m : ℝ)
    (hconc : ConcaveOn ℝ (Icc 0 L) W) (hm : m ∈ Icc 0 L)
    (hmax : ∀ y ∈ Icc 0 L, W y ≤ W m) :
    MonotoneOn W (Icc 0 m) := by
  intro x hx y hy hxy
  have hxL : x ∈ Icc 0 L := ⟨hx.1, hx.2.trans hm.2⟩
  have h := hconc.min_le_of_mem_Icc hxL hm (show y ∈ Icc x m from ⟨hxy, hy.2⟩)
  rwa [min_eq_left (hmax x hxL)] at h

theorem antitoneOn_after_maximum (W : ℝ → ℝ) (L m : ℝ)
    (hconc : ConcaveOn ℝ (Icc 0 L) W) (hm : m ∈ Icc 0 L)
    (hmax : ∀ y ∈ Icc 0 L, W y ≤ W m) :
    AntitoneOn W (Icc m L) := by
  intro x hx y hy hxy
  have hyL : y ∈ Icc 0 L := ⟨hm.1.trans hy.1, hy.2⟩
  have h := hconc.min_le_of_mem_Icc hm hyL (show x ∈ Icc m y from ⟨hx.1, hxy⟩)
  rwa [min_eq_right (hmax y hyL)] at h

theorem leftProfile_isGreatest (W : ℝ → ℝ) (L m x : ℝ)
    (hconc : ConcaveOn ℝ (Icc 0 L) W) (hm : m ∈ Icc 0 L)
    (hmax : ∀ y ∈ Icc 0 L, W y ≤ W m) (hx : x ∈ Icc 0 L) :
    IsGreatest (W '' Icc 0 x) (leftProfile W m x) := by
  rcases le_total x m with hxm | hmx
  · rw [leftProfile, min_eq_left hxm]
    refine ⟨⟨x, ⟨hx.1, le_rfl⟩, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact monotoneOn_before_maximum W L m hconc hm hmax
      ⟨hy.1, hy.2.trans hxm⟩ ⟨hx.1, hxm⟩ hy.2
  · rw [leftProfile, min_eq_right hmx]
    refine ⟨⟨m, ⟨hm.1, hmx⟩, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hmax y ⟨hy.1, hy.2.trans hx.2⟩

theorem rightProfile_isGreatest (W : ℝ → ℝ) (L m x : ℝ)
    (hconc : ConcaveOn ℝ (Icc 0 L) W) (hm : m ∈ Icc 0 L)
    (hmax : ∀ y ∈ Icc 0 L, W y ≤ W m) (hx : x ∈ Icc 0 L) :
    IsGreatest (W '' Icc x L) (rightProfile W m x) := by
  rcases le_total x m with hxm | hmx
  · rw [rightProfile, max_eq_right hxm]
    refine ⟨⟨m, ⟨hxm, hm.2⟩, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hmax y ⟨hx.1.trans hy.1, hy.2⟩
  · rw [rightProfile, max_eq_left hmx]
    refine ⟨⟨x, ⟨le_rfl, hx.2⟩, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact antitoneOn_after_maximum W L m hconc hm hmax
      ⟨hmx, hx.2⟩ ⟨hmx.trans hy.1, hy.2⟩ hy.1

/-- The explicit profile formula is the actual attained maximum on the window. -/
theorem windowValue_isGreatest (W : ℝ → ℝ) (L d m x : ℝ)
    (hconc : ConcaveOn ℝ (Icc 0 L) W) (hm : m ∈ Icc 0 L)
    (hmax : ∀ y ∈ Icc 0 L, W y ≤ W m)
    (hd : 0 ≤ d) (hx0 : 0 ≤ x) (hxL : x + d ≤ L) :
    IsGreatest (W '' Icc x (x + d)) (windowValue W d m x) := by
  by_cases hleft : x + d ≤ m
  · have hxm : x ≤ m := by linarith
    simp only [windowValue, leftProfile, rightProfile,
      min_eq_left hleft, max_eq_right hxm, add_sub_cancel_right]
    refine ⟨⟨x + d, ⟨by linarith, le_rfl⟩, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact monotoneOn_before_maximum W L m hconc hm hmax
      ⟨hx0.trans hy.1, hy.2.trans hleft⟩ ⟨by linarith, hleft⟩ hy.2
  · by_cases hright : m ≤ x
    · have hmxd : m ≤ x + d := by linarith
      simp only [windowValue, leftProfile, rightProfile,
        min_eq_right hmxd, max_eq_left hright, add_sub_cancel_left]
      refine ⟨⟨x, ⟨le_rfl, by linarith⟩, rfl⟩, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      exact antitoneOn_after_maximum W L m hconc hm hmax
        ⟨hright, by linarith⟩ ⟨hright.trans hy.1, hy.2.trans hxL⟩ hy.1
    · have hxm : x ≤ m := le_of_not_ge hright
      have hmxd : m ≤ x + d := le_of_not_ge hleft
      simp only [windowValue, leftProfile, rightProfile,
        min_eq_right hmxd, max_eq_right hxm, add_sub_cancel_right]
      refine ⟨⟨m, ⟨hxm, hmxd⟩, rfl⟩, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      exact hmax y ⟨hx0.trans hy.1, hy.2.trans hxL⟩

theorem windowMaximum_eq_windowValue (W : ℝ → ℝ) (L d m x : ℝ)
    (hconc : ConcaveOn ℝ (Icc 0 L) W) (hm : m ∈ Icc 0 L)
    (hmax : ∀ y ∈ Icc 0 L, W y ≤ W m)
    (hd : 0 ≤ d) (hx0 : 0 ≤ x) (hxL : x + d ≤ L) :
    windowMaximum W d x = windowValue W d m x :=
  (windowValue_isGreatest W L d m x hconc hm hmax hd hx0 hxL).csSup_eq

theorem leftProfile_continuousOn (W : ℝ → ℝ) (L m : ℝ)
    (hW : ContinuousOn W (Icc 0 L)) (hm : m ∈ Icc 0 L) :
    ContinuousOn (leftProfile W m) (Icc 0 L) := by
  apply hW.comp ((continuous_id.min continuous_const).continuousOn)
  intro x hx
  exact ⟨le_min hx.1 hm.1, (min_le_right x m).trans hm.2⟩

theorem rightProfile_continuousOn (W : ℝ → ℝ) (L m : ℝ)
    (hW : ContinuousOn W (Icc 0 L)) (hm : m ∈ Icc 0 L) :
    ContinuousOn (rightProfile W m) (Icc 0 L) := by
  apply hW.comp ((continuous_id.max continuous_const).continuousOn)
  intro x hx
  exact ⟨hx.1.trans (le_max_left x m), max_le hx.2 hm.2⟩

theorem intervalIntegrable_of_continuousOn (f : ℝ → ℝ) (L a b : ℝ)
    (hf : ContinuousOn f (Icc 0 L))
    (ha : a ∈ Icc 0 L) (hb : b ∈ Icc 0 L) :
    IntervalIntegrable f volume a b := by
  apply ContinuousOn.intervalIntegrable
  apply hf.mono
  intro x hx
  exact ⟨(le_min ha.1 hb.1).trans hx.1, hx.2.trans (max_le ha.2 hb.2)⟩

theorem windowValue_continuousOn (W : ℝ → ℝ) (d m : ℝ)
    (hd : 0 ≤ d) (hW : ContinuousOn W (Icc 0 (1 + d)))
    (hm : m ∈ Icc 0 (1 + d)) :
    ContinuousOn (windowValue W d m) (Icc 0 1) := by
  have hleft := leftProfile_continuousOn W (1 + d) m hW hm
  have hright := rightProfile_continuousOn W (1 + d) m hW hm
  have hshift : ContinuousOn (fun x => leftProfile W m (x + d)) (Icc 0 1) := by
    apply hleft.comp ((continuous_id.add continuous_const).continuousOn)
    intro x hx
    dsimp
    constructor <;> linarith [hx.1, hx.2]
  have hright1 : ContinuousOn (rightProfile W m) (Icc 0 1) := by
    apply hright.mono
    intro x hx
    exact ⟨hx.1, by linarith [hx.2]⟩
  exact (hshift.add hright1).sub continuousOn_const

/-- An integral identity for the explicit clamped profiles. Concavity and
maximality are not needed for the identity itself. -/
theorem profile_area_identity (W : ℝ → ℝ) (d m : ℝ)
    (hd : 0 ≤ d) (hW : ContinuousOn W (Icc 0 (1 + d)))
    (hm : m ∈ Icc 0 (1 + d)) :
    (∫ x in (0 : ℝ)..1, windowValue W d m x) + endCorrection W d m =
      (∫ y in (0 : ℝ)..(1 + d), W y) + d * W m := by
  have h0 : (0 : ℝ) ∈ Icc 0 (1 + d) := ⟨le_rfl, by linarith⟩
  have h1 : (1 : ℝ) ∈ Icc 0 (1 + d) := ⟨by norm_num, by linarith⟩
  have hdI : d ∈ Icc 0 (1 + d) := ⟨hd, by linarith⟩
  have hL : 1 + d ∈ Icc 0 (1 + d) := ⟨by linarith, le_rfl⟩
  have hleft := leftProfile_continuousOn W (1 + d) m hW hm
  have hright := rightProfile_continuousOn W (1 + d) m hW hm
  have hleft0d := intervalIntegrable_of_continuousOn _ _ _ _ hleft h0 hdI
  have hleftdL := intervalIntegrable_of_continuousOn _ _ _ _ hleft hdI hL
  have hleft0L := intervalIntegrable_of_continuousOn _ _ _ _ hleft h0 hL
  have hright01 := intervalIntegrable_of_continuousOn _ _ _ _ hright h0 h1
  have hright1L := intervalIntegrable_of_continuousOn _ _ _ _ hright h1 hL
  have hright0L := intervalIntegrable_of_continuousOn _ _ _ _ hright h0 hL
  have hshiftC : ContinuousOn (fun x => leftProfile W m (x + d)) (Icc 0 1) := by
    apply hleft.comp ((continuous_id.add continuous_const).continuousOn)
    intro x hx
    dsimp
    constructor <;> linarith [hx.1, hx.2]
  have hreflectC : ContinuousOn (fun y => rightProfile W m (1 + d - y)) (Icc 0 d) := by
    apply hright.comp ((continuous_const.sub continuous_id).continuousOn)
    intro y hy
    dsimp
    constructor <;> linarith [hy.1, hy.2]
  have hshift : IntervalIntegrable (fun x => leftProfile W m (x + d)) volume 0 1 :=
    hshiftC.intervalIntegrable_of_Icc (by norm_num : (0 : ℝ) ≤ 1)
  have hreflect : IntervalIntegrable (fun y => rightProfile W m (1 + d - y)) volume 0 d :=
    hreflectC.intervalIntegrable_of_Icc hd
  have hV : (∫ x in (0 : ℝ)..1, windowValue W d m x) =
      (∫ y in d..(1 + d), leftProfile W m y) +
      (∫ y in (0 : ℝ)..1, rightProfile W m y) - W m := by
    unfold windowValue
    rw [intervalIntegral.integral_sub (hshift.add hright01) intervalIntegrable_const,
      intervalIntegral.integral_add hshift hright01,
      intervalIntegral.integral_comp_add_right, intervalIntegral.integral_const]
    simp
  have hEnd : endCorrection W d m =
      (∫ y in (0 : ℝ)..d, leftProfile W m y) +
      (∫ y in (1 : ℝ)..(1 + d), rightProfile W m y) := by
    unfold endCorrection
    rw [intervalIntegral.integral_add hleft0d hreflect,
      intervalIntegral.integral_comp_sub_left]
    simp
  have hWIntegral : (∫ y in (0 : ℝ)..(1 + d), W y) =
      (∫ y in (0 : ℝ)..(1 + d), leftProfile W m y) +
      (∫ y in (0 : ℝ)..(1 + d), rightProfile W m y) - (1 + d) * W m := by
    calc
      (∫ y in (0 : ℝ)..(1 + d), W y) =
          ∫ y in (0 : ℝ)..(1 + d), leftProfile W m y + rightProfile W m y - W m := by
        apply intervalIntegral.integral_congr
        intro y _
        exact profile_decomposition W m y
      _ = _ := by
        rw [intervalIntegral.integral_sub (hleft0L.add hright0L) intervalIntegrable_const,
          intervalIntegral.integral_add hleft0L hright0L, intervalIntegral.integral_const]
        simp [smul_eq_mul]
  have hsplitLeft := intervalIntegral.integral_add_adjacent_intervals hleft0d hleftdL
  have hsplitRight := intervalIntegral.integral_add_adjacent_intervals hright01 hright1L
  linarith only [hV, hEnd, hWIntegral, hsplitLeft, hsplitRight]

theorem windowMaximum_continuousOn (W : ℝ → ℝ) (d m : ℝ)
    (hd : 0 ≤ d) (hW : ContinuousOn W (Icc 0 (1 + d)))
    (hconc : ConcaveOn ℝ (Icc 0 (1 + d)) W)
    (hm : m ∈ Icc 0 (1 + d))
    (hmax : ∀ y ∈ Icc 0 (1 + d), W y ≤ W m) :
    ContinuousOn (windowMaximum W d) (Icc 0 1) := by
  apply (windowValue_continuousOn W d m hd hW hm).congr
  intro x hx
  exact windowMaximum_eq_windowValue W (1 + d) d m x hconc hm hmax
    hd hx.1 (by linarith [hx.2])

/-- The sliding-area identity with the actual supremum over each sliding
window. Any maximizer can be used; no uniqueness is required. -/
theorem sliding_area_identity (W : ℝ → ℝ) (d m : ℝ)
    (hd : 0 ≤ d) (hW : ContinuousOn W (Icc 0 (1 + d)))
    (hconc : ConcaveOn ℝ (Icc 0 (1 + d)) W)
    (hm : m ∈ Icc 0 (1 + d))
    (hmax : ∀ y ∈ Icc 0 (1 + d), W y ≤ W m) :
    (∫ x in (0 : ℝ)..1, windowMaximum W d x) + endCorrection W d m =
      (∫ y in (0 : ℝ)..(1 + d), W y) + d * W m := by
  have heq : (∫ x in (0 : ℝ)..1, windowMaximum W d x) =
      ∫ x in (0 : ℝ)..1, windowValue W d m x := by
    apply intervalIntegral.integral_congr
    intro x hx
    have hxI : x ∈ Icc (0 : ℝ) 1 := by simpa using hx
    exact windowMaximum_eq_windowValue W (1 + d) d m x hconc hm hmax
      hd hxI.1 (by linarith [hxI.2])
  rw [heq]
  exact profile_area_identity W d m hd hW hm

/-- A maximizer needed by the construction exists for every continuous
profile on the compact interval. -/
theorem exists_maximizer (W : ℝ → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hW : ContinuousOn W (Icc 0 L)) :
    ∃ m ∈ Icc 0 L, ∀ y ∈ Icc 0 L, W y ≤ W m := by
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hL) hW
  exact ⟨m, hm, isMaxOn_iff.mp hmax⟩

theorem endMaximumCorrection_eq (W : ℝ → ℝ) (d m : ℝ) (hd : 0 ≤ d)
    (hconc : ConcaveOn ℝ (Icc 0 (1 + d)) W)
    (hm : m ∈ Icc 0 (1 + d))
    (hmax : ∀ y ∈ Icc 0 (1 + d), W y ≤ W m) :
    endMaximumCorrection W d = endCorrection W d m := by
  unfold endMaximumCorrection endCorrection
  apply intervalIntegral.integral_congr
  intro y hy
  have hyI : y ∈ Icc (0 : ℝ) d := by simpa [uIcc_of_le hd] using hy
  have hyL : y ∈ Icc 0 (1 + d) := ⟨hyI.1, by linarith [hyI.2]⟩
  have hreflect : 1 + d - y ∈ Icc 0 (1 + d) := by
    constructor <;> linarith [hyI.1, hyI.2]
  dsimp only
  rw [(leftProfile_isGreatest W (1 + d) m y hconc hm hmax hyL).csSup_eq,
    (rightProfile_isGreatest W (1 + d) m (1 + d - y) hconc hm hmax hreflect).csSup_eq]

/-- The manuscript's identity expressed entirely using actual suprema,
without selecting or assuming a maximizing point in the statement. -/
theorem sliding_area_identity_intrinsic (W : ℝ → ℝ) (d : ℝ)
    (hd : 0 ≤ d) (hW : ContinuousOn W (Icc 0 (1 + d)))
    (hconc : ConcaveOn ℝ (Icc 0 (1 + d)) W) :
    (∫ x in (0 : ℝ)..1, windowMaximum W d x) + endMaximumCorrection W d =
      (∫ y in (0 : ℝ)..(1 + d), W y) + d * sSup (W '' Icc 0 (1 + d)) := by
  obtain ⟨m, hm, hmax⟩ := exists_maximizer W (1 + d) (by linarith) hW
  have hgreatest : IsGreatest (W '' Icc 0 (1 + d)) (W m) := by
    refine ⟨⟨m, hm, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hmax y hy
  rw [hgreatest.csSup_eq, endMaximumCorrection_eq W d m hd hconc hm hmax]
  exact sliding_area_identity W d m hd hW hconc hm hmax

/-- Concavity is preserved by taking the sliding maximum. -/
theorem windowMaximum_concaveOn (W : ℝ → ℝ) (d m : ℝ) (hd : 0 ≤ d)
    (hconc : ConcaveOn ℝ (Icc 0 (1 + d)) W)
    (hm : m ∈ Icc 0 (1 + d))
    (hmax : ∀ y ∈ Icc 0 (1 + d), W y ≤ W m) :
    ConcaveOn ℝ (Icc 0 1) (windowMaximum W d) := by
  refine ⟨convex_Icc 0 1, ?_⟩
  intro x hx y hy a b ha hb hab
  have hgreatX := windowValue_isGreatest W (1 + d) d m x hconc hm hmax
    hd hx.1 (by linarith [hx.2])
  have hgreatY := windowValue_isGreatest W (1 + d) d m y hconc hm hmax
    hd hy.1 (by linarith [hy.2])
  obtain ⟨p, hp, hpvalue⟩ := hgreatX.1
  obtain ⟨q, hq, hqvalue⟩ := hgreatY.1
  have hpL : p ∈ Icc 0 (1 + d) := ⟨hx.1.trans hp.1, by linarith [hp.2, hx.2]⟩
  have hqL : q ∈ Icc 0 (1 + d) := ⟨hy.1.trans hq.1, by linarith [hq.2, hy.2]⟩
  have hz : a * x + b * y ∈ Icc (0 : ℝ) 1 := by
    simpa [smul_eq_mul] using (convex_Icc (0 : ℝ) 1) hx hy ha hb hab
  have hpq : a * p + b * q ∈ Icc (a * x + b * y) (a * x + b * y + d) := by
    constructor
    · exact add_le_add (mul_le_mul_of_nonneg_left hp.1 ha)
        (mul_le_mul_of_nonneg_left hq.1 hb)
    · have hp' := mul_le_mul_of_nonneg_left hp.2 ha
      have hq' := mul_le_mul_of_nonneg_left hq.2 hb
      nlinarith [hab]
  have hgreatZ := windowValue_isGreatest W (1 + d) d m (a * x + b * y)
    hconc hm hmax hd hz.1 (by linarith [hz.2])
  have hupper := hgreatZ.2 (show W (a * p + b * q) ∈
      W '' Icc (a * x + b * y) (a * x + b * y + d) from ⟨_, hpq, rfl⟩)
  have hconcave := hconc.2 hpL hqL ha hb hab
  simp only [smul_eq_mul] at hconcave ⊢
  unfold windowMaximum
  rw [hgreatX.csSup_eq, hgreatY.csSup_eq, hgreatZ.csSup_eq]
  rw [hpvalue, hqvalue] at hconcave
  exact hconcave.trans hupper

#print axioms sliding_area_identity
#print axioms sliding_area_identity_intrinsic

end TranslationCover.Sliding
