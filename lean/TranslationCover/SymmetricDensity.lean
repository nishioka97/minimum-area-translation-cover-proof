import TranslationCover.CentralCertificate

/-!
# The symmetric density and the second chord test

This file defines the actual density on the whole central interval, computes
its mass and first moment, proves the reflection identity for the weighted
loss, and verifies the second endpoint comparison.
-/

namespace TranslationCover.Certificate

noncomputable section

def centralB : ℝ := Real.sqrt 3 / 2
def centralC : ℝ := 1 - centralB
def centralMass : ℝ := 4 * centralB - 3
def centralDensity (x : ℝ) : ℝ := rhoLeft centralB (min x (1 - x))
def chordLoss (v : ℝ) : ℝ :=
  (∫ x in centralC..v, (v - x) * centralDensity x) / (v - centralC)

theorem centralB_bracket : bLower < centralB ∧ centralB < bUpper := by
  have hlo := sqrt_three_bracket.1
  have hhi := sqrt_three_bracket.2
  constructor <;> norm_num [centralB, bLower, bUpper] <;> linarith

theorem centralB_sq : centralB ^ 2 = (3 : ℝ) / 4 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  unfold centralB
  nlinarith

theorem centralC_bracket : cLower < centralC ∧ centralC < cUpper := by
  have hlo := centralB_bracket.1
  have hhi := centralB_bracket.2
  constructor <;> simp only [centralC, cLower, cUpper] <;> linarith

theorem centralC_pos : 0 < centralC := by
  have h := centralC_bracket.1
  norm_num [cLower, bUpper] at h
  linarith

theorem centralC_lt_half : centralC < (1 : ℝ) / 2 := by
  have h := centralC_bracket.2
  norm_num [cUpper, bLower] at h
  linarith

theorem half_lt_centralB : (1 : ℝ) / 2 < centralB := by
  have h := centralB_bracket.1
  norm_num [bLower] at h
  linarith

@[simp] theorem one_sub_centralB : 1 - centralB = centralC := rfl
@[simp] theorem one_sub_centralC : 1 - centralC = centralB := by
  unfold centralC
  ring

@[simp] theorem centralDensity_reflection (x : ℝ) :
    centralDensity (1 - x) = centralDensity x := by
  unfold centralDensity
  rw [show 1 - (1 - x) = x by ring, min_comm]

theorem centralDensity_left (x : ℝ) (hx : x ≤ (1 : ℝ) / 2) :
    centralDensity x = rhoLeft centralB x := by
  unfold centralDensity
  rw [min_eq_left (by linarith)]

theorem centralDensity_right (x : ℝ) (hx : (1 : ℝ) / 2 ≤ x) :
    centralDensity x = rhoLeft centralB (1 - x) := by
  unfold centralDensity
  rw [min_eq_right (by linarith)]

theorem centralDensity_continuousOn :
    ContinuousOn centralDensity (Set.Icc centralC centralB) := by
  unfold centralDensity rhoLeft
  apply ContinuousOn.sub continuousOn_const
  apply ContinuousOn.div
  · fun_prop
  · fun_prop
  · intro x hx
    have hmin : 0 < min x (1 - x) := by
      apply lt_min
      · exact centralC_pos.trans_le hx.1
      · have hc := centralC_pos
        unfold centralC at hc
        linarith [hx.2]
    have hmin2 : min x (1 - x) < 2 := by
      have hb := centralB_bracket.2
      norm_num [bUpper] at hb
      exact (min_le_left x (1 - x)).trans_lt (by linarith [hx.2])
    exact (Real.sqrt_pos.mpr (mul_pos hmin (by linarith))).ne'

theorem centralDensity_intervalIntegrable (l r : ℝ)
    (hl : centralC ≤ l) (hr : r ≤ centralB) (hlr : l ≤ r) :
    IntervalIntegrable centralDensity MeasureTheory.volume l r :=
  (centralDensity_continuousOn.mono (Set.Icc_subset_Icc hl hr)).intervalIntegrable_of_Icc hlr

def rhoPrimitive (b x : ℝ) : ℝ := (3 / 2) * x - b * Real.sqrt (x * (2 - x))

theorem rhoPrimitive_hasDerivAt (b x : ℝ) (hx : 0 < x) (hu : x < 2) :
    HasDerivAt (rhoPrimitive b) (rhoLeft b x) x := by
  have hrad : 0 < x * (2 - x) := mul_pos hx (by linarith)
  have hs : Real.sqrt (x * (2 - x)) ≠ 0 := (Real.sqrt_pos.mpr hrad).ne'
  have hquad : HasDerivAt (fun y : ℝ => y * (2 - y)) (2 - 2 * x) x := by
    convert (hasDerivAt_id x).mul ((hasDerivAt_const x 2).sub (hasDerivAt_id x)) using 1 <;>
      simp only [id_eq] <;> ring
  unfold rhoPrimitive
  convert ((hasDerivAt_id x).const_mul ((3 : ℝ) / 2)).sub
    ((hquad.sqrt hrad.ne').const_mul b) using 1
  unfold rhoLeft
  field_simp
  <;> ring

theorem rhoLeft_half_mass :
    (∫ x in centralC..((1 : ℝ) / 2), rhoLeft centralB x) = centralMass / 2 := by
  have hcv := centralC_lt_half.le
  have hderiv : ∀ x ∈ Set.uIcc centralC ((1 : ℝ) / 2),
      HasDerivAt (rhoPrimitive centralB) (rhoLeft centralB x) x := by
    intro x hx
    rw [Set.uIcc_of_le hcv] at hx
    exact rhoPrimitive_hasDerivAt centralB x (centralC_pos.trans_le hx.1)
      (by linarith [hx.2])
  have hint : IntervalIntegrable (rhoLeft centralB) MeasureTheory.volume centralC ((1 : ℝ) / 2) :=
    (rhoLeft_continuousOn centralB centralC ((1 : ℝ) / 2)
    centralC_pos le_rfl).intervalIntegrable_of_Icc hcv
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hrootC : Real.sqrt (centralC * (2 - centralC)) = (1 : ℝ) / 2 := by
    have hrad : centralC * (2 - centralC) = ((1 : ℝ) / 2) ^ 2 := by
      unfold centralC
      nlinarith [centralB_sq]
    rw [hrad, Real.sqrt_sq (by norm_num)]
  have hrootB : Real.sqrt (((1 : ℝ) / 2) * (2 - 1 / 2)) = centralB := by
    have hrad : ((1 : ℝ) / 2) * (2 - 1 / 2) = centralB ^ 2 := by
      rw [centralB_sq]
      norm_num
    rw [hrad, Real.sqrt_sq (by linarith [half_lt_centralB])]
  unfold rhoPrimitive
  rw [hrootC, hrootB]
  unfold centralC centralMass
  nlinarith [centralB_sq]

theorem centralDensity_mass :
    (∫ x in centralC..centralB, centralDensity x) = centralMass := by
  have hleft : (∫ x in centralC..((1 : ℝ) / 2), centralDensity x) =
      ∫ x in centralC..((1 : ℝ) / 2), rhoLeft centralB x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le centralC_lt_half.le] at hx
    exact centralDensity_left x hx.2
  have hreflect := intervalIntegral.integral_comp_sub_left
    (a := (1 : ℝ) / 2) (b := centralB) centralDensity 1
  simp only [centralDensity_reflection, one_sub_centralB] at hreflect
  norm_num at hreflect
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (centralDensity_intervalIntegrable centralC ((1 : ℝ) / 2) le_rfl
      half_lt_centralB.le centralC_lt_half.le)
    (centralDensity_intervalIntegrable ((1 : ℝ) / 2) centralB
      centralC_lt_half.le le_rfl half_lt_centralB.le)
  rw [hreflect, hleft, rhoLeft_half_mass] at hsplit
  linarith

theorem centralDensity_first_moment :
    (∫ x in centralC..centralB, x * centralDensity x) = centralMass / 2 := by
  have hcb := centralC_lt_half.le.trans half_lt_centralB.le
  have hi := centralDensity_intervalIntegrable centralC centralB le_rfl le_rfl hcb
  have hxi : IntervalIntegrable (fun x => x * centralDensity x)
      MeasureTheory.volume centralC centralB :=
    (continuousOn_id.mul centralDensity_continuousOn).intervalIntegrable_of_Icc hcb
  have hreflect := intervalIntegral.integral_comp_sub_left
    (a := centralC) (b := centralB) (fun x => x * centralDensity x) 1
  simp only [centralDensity_reflection, one_sub_centralB, one_sub_centralC] at hreflect
  simp_rw [sub_mul, one_mul] at hreflect
  rw [intervalIntegral.integral_sub hi hxi, centralDensity_mass] at hreflect
  linarith

theorem centralDensity_weighted_integral (v : ℝ) :
    (∫ x in centralC..centralB, (v - x) * centralDensity x) =
      centralMass * (v - 1 / 2) := by
  have hcb := centralC_lt_half.le.trans half_lt_centralB.le
  have hi := centralDensity_intervalIntegrable centralC centralB le_rfl le_rfl hcb
  have hxi : IntervalIntegrable (fun x => x * centralDensity x)
      MeasureTheory.volume centralC centralB :=
    (continuousOn_id.mul centralDensity_continuousOn).intervalIntegrable_of_Icc hcb
  simp_rw [sub_mul]
  rw [intervalIntegral.integral_sub (hi.const_mul v) hxi,
    intervalIntegral.integral_const_mul, centralDensity_mass, centralDensity_first_moment]
  ring

theorem weighted_tail_reflection (v : ℝ) :
    (∫ x in v..centralB, (v - x) * centralDensity x) =
      -(∫ x in centralC..(1 - v), (1 - v - x) * centralDensity x) := by
  calc
    (∫ x in v..centralB, (v - x) * centralDensity x) =
        -(∫ x in v..centralB, (1 - v - (1 - x)) * centralDensity (1 - x)) := by
      rw [← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_congr
      intro x _
      dsimp only
      rw [centralDensity_reflection]
      ring
    _ = -(∫ x in centralC..(1 - v), (1 - v - x) * centralDensity x) := by
      have h := intervalIntegral.integral_comp_sub_left
        (a := v) (b := centralB) (fun y : ℝ => (1 - v - y) * centralDensity y) 1
      exact congrArg (fun z : ℝ => -z) h

theorem chordLoss_mul (v : ℝ) (hv : v ≠ centralC) :
    (v - centralC) * chordLoss v = ∫ x in centralC..v, (v - x) * centralDensity x := by
  unfold chordLoss
  field_simp [sub_ne_zero.mpr hv]

theorem chordLoss_reflection (v : ℝ) (hcv : centralC < v) (hvb : v < centralB) :
    (v - centralC) * chordLoss v = centralMass * (v - 1 / 2) +
      (centralB - v) * chordLoss (1 - v) := by
  have hcsmall : centralC < 1 - v := by unfold centralC; linarith
  have hleft : IntervalIntegrable (fun x => (v - x) * centralDensity x)
      MeasureTheory.volume centralC v :=
    ((continuousOn_const.sub continuousOn_id).mul
      (centralDensity_continuousOn.mono (Set.Icc_subset_Icc le_rfl hvb.le))).intervalIntegrable_of_Icc hcv.le
  have hright : IntervalIntegrable (fun x => (v - x) * centralDensity x)
      MeasureTheory.volume v centralB :=
    ((continuousOn_const.sub continuousOn_id).mul
      (centralDensity_continuousOn.mono (Set.Icc_subset_Icc hcv.le le_rfl))).intervalIntegrable_of_Icc hvb.le
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hleft hright
  rw [centralDensity_weighted_integral, weighted_tail_reflection] at hsplit
  have hfirst := chordLoss_mul v hcv.ne'
  have hsecond := chordLoss_mul (1 - v) hcsmall.ne'
  have hden : 1 - v - centralC = centralB - v := by unfold centralC; ring
  rw [hden] at hsecond
  linarith

theorem chordLoss_eq_leftChordLoss (v : ℝ) (hcv : centralC ≤ v) (hv : v ≤ (1 : ℝ) / 2) :
    chordLoss v = leftChordLoss centralB centralC v := by
  unfold chordLoss leftChordLoss
  congr 1
  apply intervalIntegral.integral_congr
  intro x hx
  rw [Set.uIcc_of_le hcv] at hx
  dsimp only
  rw [centralDensity_left x (hx.2.trans hv)]

theorem chordLoss_small_bound : chordLoss (centralC + (1 : ℝ) / 6) < (1 : ℝ) / 32 := by
  rw [chordLoss_eq_leftChordLoss _ (by linarith)
    (by have h := centralC_bracket.2; norm_num [cUpper, bLower] at h; linarith)]
  exact actual_three_chord_loss_bounds.2.2

/-- The first endpoint test, expressed with the same symmetric density. -/
theorem first_chord_test :
    centralMass - chordLoss ((1 : ℝ) / 3) - chordLoss ((1 : ℝ) / 2) >
      centralMass / 2 + (1 : ℝ) / 10 := by
  have hc : centralC ≤ (1 : ℝ) / 3 := by
    have h := centralC_bracket.2
    norm_num [cUpper, bLower] at h
    linarith
  rw [chordLoss_eq_leftChordLoss _ hc (by norm_num),
    chordLoss_eq_leftChordLoss _ centralC_lt_half.le le_rfl]
  exact central_chord_test

/-- The second scalar chord test, with the actual symmetric density and integrals. -/
theorem second_chord_test :
    centralMass - chordLoss (centralB - (1 : ℝ) / 6) >
      centralMass / 4 *
        (1 + (centralB - 1 / 2) / (centralB - centralC - 1 / 6)) + 1 / 10 := by
  let B := centralB - centralC - (1 : ℝ) / 6
  have hB : 0 < B := by
    have hb := centralB_bracket.1
    norm_num [bLower] at hb
    dsimp [B]
    unfold centralC
    linarith
  have hcv : centralC < centralB - (1 : ℝ) / 6 := by dsimp [B] at hB; linarith
  have hvb : centralB - (1 : ℝ) / 6 < centralB := by linarith
  have hr := chordLoss_reflection (centralB - (1 : ℝ) / 6) hcv hvb
  have hflip : 1 - (centralB - (1 : ℝ) / 6) = centralC + (1 : ℝ) / 6 := by
    unfold centralC
    ring
  rw [hflip] at hr
  have hr' : B * chordLoss (centralB - (1 : ℝ) / 6) =
      centralMass * (centralB - 2 / 3) +
        (1 : ℝ) / 6 * chordLoss (centralC + (1 : ℝ) / 6) := by
    convert hr using 1 <;> dsimp [B] <;> ring
  have hlimit : chordLoss (centralC + (1 : ℝ) / 6) < (67 - 77 * centralB) / 10 := by
    have hb := centralB_bracket.2
    norm_num [bUpper] at hb
    linarith [chordLoss_small_bound]
  let gap := centralMass - chordLoss (centralB - (1 : ℝ) / 6) -
    centralMass / 4 * (1 + (centralB - 1 / 2) / B) - 1 / 10
  have hid : B * gap =
      ((67 - 77 * centralB) / 10 - chordLoss (centralC + (1 : ℝ) / 6)) / 6 := by
    dsimp only [gap]
    calc
      B * (centralMass - chordLoss (centralB - (1 : ℝ) / 6) -
          centralMass / 4 * (1 + (centralB - 1 / 2) / B) - 1 / 10) =
        B * centralMass - B * chordLoss (centralB - (1 : ℝ) / 6) -
          centralMass / 4 * (B + (centralB - 1 / 2)) - B / 10 := by
            field_simp [hB.ne']
            <;> ring
      _ = ((67 - 77 * centralB) / 10 - chordLoss (centralC + (1 : ℝ) / 6)) / 6 := by
        rw [hr']
        dsimp [B]
        unfold centralC centralMass
        nlinarith [centralB_sq]
  have hprod : 0 < B * gap := by rw [hid]; linarith
  have hgap : 0 < gap := (mul_pos_iff_of_pos_left hB).mp hprod
  dsimp [gap, B] at hgap
  linarith

end

end TranslationCover.Certificate
