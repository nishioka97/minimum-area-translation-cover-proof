import Mathlib

/-!
# Exact arithmetic certificates for the translation-cover proof

This file proves the rational inequalities used in Appendix A of
`translation_cover_revised.tex` (3 December 2026).  The polynomial bounds
are proved on entire half-lines.  The certificates are algebraic identities
checked by `ring`, followed by order reasoning; they do not rely on a numerical
program or on numerical sampling.

The statements in this file do not assert that a convex body satisfies the
analytic estimates in the manuscript.  Those are separate geometric lemmas.
-/

namespace TranslationCover.Certificate

noncomputable section

def Q0 (x : ℝ) : ℝ :=
  5307 / 62500 - 196 / 225 * x ^ 2 - 2 / 5 * x ^ 4 +
    x * (x ^ 2 - 29 / 375) * (164 / 87 + 28 / 45 * x ^ 2)

def Q1 (x : ℝ) : ℝ := Q0 x + x ^ 2 / 10 - 3 / 5 * x ^ 4

/-- A direct certificate replacing the Taylor argument in Appendix A. -/
theorem Q0_square_certificate (x : ℝ) :
    Q0 x =
      (9 / 20 : ℝ) * (x - 2 / 5 + (10 / 9) * (66508 / 4078125)) ^ 2 +
      92322648119 / 119743945312500 +
      (x - 2 / 5) ^ 2 *
        ((28 / 45 : ℝ) * (x - 1 / 4) ^ 3 +
         127 / 225 * (x - 1 / 4) ^ 2 +
         3878123 / 1957500 * (x - 1 / 4) + 2546767 / 4350000) := by
  unfold Q0
  ring

/-- A second direct certificate, valid without any calculus. -/
theorem Q1_square_certificate (x : ℝ) :
    Q1 x =
      (3 / 4 : ℝ) * (x - 2 / 5 - (2 / 3) * (233642 / 4078125)) ^ 2 +
      92732378969 / 199573242187500 +
      (x - 2 / 5) ^ 2 *
        ((28 / 45 : ℝ) * (x - 2 / 5) ^ 3 +
         11 / 45 * (x - 2 / 5) ^ 2 +
         603152 / 489375 * (x - 2 / 5) + 396191 / 3262500) := by
  unfold Q1 Q0
  ring

/-- The first polynomial is strictly positive on a whole half-line. -/
theorem Q0_lower_bound (x : ℝ) (hx : (1 : ℝ) / 4 ≤ x) :
    (1 : ℝ) / 2250 < Q0 x := by
  rw [Q0_square_certificate]
  have hy : 0 ≤ x - (1 : ℝ) / 4 := sub_nonneg.mpr hx
  have hsq : 0 ≤ (9 / 20 : ℝ) *
      (x - 2 / 5 + (10 / 9) * (66508 / 4078125)) ^ 2 := by positivity
  have hrem : 0 ≤ (x - (2 : ℝ) / 5) ^ 2 *
      ((28 / 45 : ℝ) * (x - 1 / 4) ^ 3 +
       127 / 225 * (x - 1 / 4) ^ 2 +
       3878123 / 1957500 * (x - 1 / 4) + 2546767 / 4350000) := by positivity
  have hc : (1 : ℝ) / 2250 < 92322648119 / 119743945312500 := by norm_num
  linarith

/-- The second polynomial is strictly positive on a whole half-line. -/
theorem Q1_lower_bound (x : ℝ) (hx : (2 : ℝ) / 5 ≤ x) :
    (1 : ℝ) / 7500 < Q1 x := by
  rw [Q1_square_certificate]
  have hy : 0 ≤ x - (2 : ℝ) / 5 := sub_nonneg.mpr hx
  have hsq : 0 ≤ (3 / 4 : ℝ) *
      (x - 2 / 5 - (2 / 3) * (233642 / 4078125)) ^ 2 := by positivity
  have hrem : 0 ≤ (x - (2 : ℝ) / 5) ^ 2 *
      ((28 / 45 : ℝ) * (x - 2 / 5) ^ 3 +
       11 / 45 * (x - 2 / 5) ^ 2 +
       603152 / 489375 * (x - 2 / 5) + 396191 / 3262500) := by positivity
  have hc : (1 : ℝ) / 7500 < 92732378969 / 199573242187500 := by norm_num
  linarith

/-- Exact rational bracketing of the geometric constant `sqrt 3 / 2`. -/
theorem sqrt_three_bracket :
    (433 : ℝ) / 250 < Real.sqrt 3 ∧ Real.sqrt 3 < (97 : ℝ) / 56 := by
  have hsq : Real.sqrt (3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hn : 0 ≤ Real.sqrt (3 : ℝ) := Real.sqrt_nonneg _
  constructor <;> nlinarith

theorem sqrt_two_bracket :
    (41 : ℝ) / 29 < Real.sqrt 2 ∧ Real.sqrt 2 < (10 : ℝ) / 7 := by
  have hsq : Real.sqrt (2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hn : 0 ≤ Real.sqrt (2 : ℝ) := Real.sqrt_nonneg _
  constructor <;> nlinarith

theorem sqrt_disk_bracket : Real.sqrt ((29 : ℝ) / 12) < (11 : ℝ) / 7 := by
  have hsq : Real.sqrt ((29 : ℝ) / 12) ^ 2 = (29 : ℝ) / 12 :=
    Real.sq_sqrt (by norm_num)
  have hn := Real.sqrt_nonneg ((29 : ℝ) / 12)
  nlinarith

def bLower : ℝ := 433 / 500
def bUpper : ℝ := 97 / 112
def cLower : ℝ := 1 - bUpper
def cUpper : ℝ := 1 - bLower

theorem central_constants :
    (1 : ℝ) / 10 < cLower ∧
    (3 - 2 * bLower) / 4 < (1 : ℝ) / 3 ∧
    (3 : ℝ) / 10 < (3 - 2 * bUpper) / 4 ∧
    2 * bUpper < (7 : ℝ) / 4 := by
  norm_num [bLower, bUpper, cLower]

def tangentSlope1 : ℝ := bLower / ((3 : ℝ) / 5) ^ 3
def tangentSlope2 : ℝ := bLower / ((4 : ℝ) / 5) ^ 3
def tangentIntercept1 : ℝ :=
  3 / 2 - bLower * (1 - 1 / 5) / (3 / 5) - tangentSlope1 * (1 / 5)
def tangentIntercept2 : ℝ :=
  3 / 2 - bLower * (1 - 2 / 5) / (4 / 5) - tangentSlope2 * (2 / 5)
def tangentBreakpoint : ℝ := 34 / 125

theorem tangent_coefficients :
    tangentSlope1 = (433 : ℝ) / 108 ∧
    tangentSlope2 = (433 : ℝ) / 256 ∧
    tangentIntercept1 = -(6163 : ℝ) / 13500 ∧
    tangentIntercept2 = (2783 : ℝ) / 16000 := by
  norm_num [tangentSlope1, tangentSlope2, tangentIntercept1,
    tangentIntercept2, bLower]

theorem tangent_intersection :
    (tangentIntercept2 - tangentIntercept1) /
      (tangentSlope1 - tangentSlope2) = tangentBreakpoint := by
  norm_num [tangentSlope1, tangentSlope2, tangentIntercept1,
    tangentIntercept2, tangentBreakpoint, bLower]

theorem tangent_signs :
    0 < tangentSlope2 ∧ tangentSlope2 < tangentSlope1 ∧
    cLower < tangentBreakpoint ∧
    0 < tangentSlope1 * cLower + tangentIntercept1 := by
  norm_num [tangentSlope1, tangentSlope2, tangentIntercept1,
    tangentBreakpoint, bLower, bUpper, cLower]

def affinePrimitive (v A B x : ℝ) : ℝ :=
  -A / 3 * x ^ 3 + (v * A - B) / 2 * x ^ 2 + v * B * x

def affineIntegral (v l r A B : ℝ) : ℝ :=
  affinePrimitive v A B r - affinePrimitive v A B l

/-- The polynomial primitive is verified in the calculus library. -/
theorem affinePrimitive_hasDerivAt (v A B x : ℝ) :
    HasDerivAt (affinePrimitive v A B) ((v - x) * (A * x + B)) x := by
  unfold affinePrimitive
  convert (((hasDerivAt_pow 3 x).const_mul (-A / 3)).add
    ((hasDerivAt_pow 2 x).const_mul ((v * A - B) / 2))).add
    ((hasDerivAt_id x).const_mul (v * B)) using 1 <;> ring

/-- The evaluated primitive equals the actual Lebesgue interval integral. -/
theorem affineIntegral_eq_intervalIntegral (v l r A B : ℝ) :
    affineIntegral v l r A B = ∫ x in l..r, (v - x) * (A * x + B) := by
  unfold affineIntegral
  symm
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro x _
    exact affinePrimitive_hasDerivAt v A B x
  · exact (by fun_prop : Continuous (fun x : ℝ => (v - x) * (A * x + B))).intervalIntegrable l r

/-- The rational expression called `H` in Appendix A. -/
def H (v : ℝ) : ℝ :=
  affineIntegral v cLower tangentBreakpoint tangentSlope1 tangentIntercept1 +
  affineIntegral v tangentBreakpoint v tangentSlope2 tangentIntercept2

theorem H_eq_integrals (v : ℝ) :
    H v =
      (∫ x in cLower..tangentBreakpoint, (v - x) *
        (tangentSlope1 * x + tangentIntercept1)) +
      (∫ x in tangentBreakpoint..v, (v - x) *
        (tangentSlope2 * x + tangentIntercept2)) := by
  unfold H
  rw [affineIntegral_eq_intervalIntegral, affineIntegral_eq_intervalIntegral]

theorem chord_loss_bounds :
    H ((1 : ℝ) / 3) / (1 / 3 - cUpper) < (3 : ℝ) / 80 ∧
    H ((1 : ℝ) / 2) / (1 / 2 - cUpper) < (3 : ℝ) / 32 ∧
    6 * H (cUpper + (1 : ℝ) / 6) < (1 : ℝ) / 32 := by
  norm_num [H, affineIntegral, affinePrimitive, tangentSlope1, tangentSlope2,
    tangentIntercept1, tangentIntercept2, tangentBreakpoint, bLower, bUpper,
    cLower, cUpper]

theorem central_test_margin :
    (0 : ℝ) < 2 * bLower - 8 / 5 - 3 / 80 - 3 / 32 := by
  norm_num [bLower]

theorem left_test_arithmetic :
    (67 - 77 * bUpper) / 10 = (1 : ℝ) / 32 ∧
    0 < 2 * bLower - (7 : ℝ) / 6 := by
  norm_num [bLower, bUpper]

theorem left_reduction (b : ℝ) (hb : b ^ 2 = (3 : ℝ) / 4) :
    (4 * b - 3) * (b / 4 - 1 / 12) - (2 * b - 7 / 6) / 10 =
      (67 - 77 * b) / 60 := by
  nlinarith [hb]

def arcFactor (d : ℝ) : ℝ := 5 / 22 - 49 / 99 * d - 4 / 121 * d ^ 2
def arcLower (d : ℝ) : ℝ := 17 / 77 - 25 / 99 * d - 16 / 847 * d ^ 2

theorem arc_coefficient_identity (d : ℝ) :
    (4 : ℝ) / 7 * arcFactor d + 1 / 11 + d / 33 = arcLower d := by
  unfold arcFactor arcLower
  ring

theorem arcFactor_pos (d : ℝ) (hd : 0 ≤ d) (hu : d ≤ (5 : ℝ) / 24) :
    0 < arcFactor d := by
  have hsq : d ^ 2 ≤ ((5 : ℝ) / 24) ^ 2 := by nlinarith
  unfold arcFactor
  nlinarith

theorem arcLower_gt_sixth (d : ℝ) (hd : 0 ≤ d) (hu : d ≤ (5 : ℝ) / 24) :
    (1 : ℝ) / 6 < arcLower d := by
  have hsq : d ^ 2 ≤ ((5 : ℝ) / 24) ^ 2 := by nlinarith
  unfold arcLower
  nlinarith

theorem rotation_arithmetic :
    (41 : ℝ) / 24 < 2 * bLower ∧
    0 < 6 - 2 * ((5 : ℝ) / 24) - 4 * (((5 : ℝ) / 24) ^ 2 / 5) - 11 / 2 ∧
    0 < 1 - 2 * ((5 : ℝ) / 24) / 11 ∧
    0 < (1 - ((5 : ℝ) / 24)) / 2 - (((5 : ℝ) / 24) ^ 2 / 5) - 5 / 24 := by
  norm_num [bLower]

theorem interval_arithmetic :
    bLower - (3 : ℝ) / 4 = 29 / 250 ∧
    2 * ((29 : ℝ) / 250) / 3 = 29 / 375 ∧
    0 < (29 : ℝ) / 250 - 13 / 120 ∧
    0 < (3 : ℝ) * (433 / 250) / 2 - 5 / 2 ∧
    (1 : ℝ) / 16 < 29 / 375 ∧
    ((2 : ℝ) / 5) ^ 2 < 1 / 6 ∧
    (29 : ℝ) / 375 < 1 / 6 ∧
    (1 : ℝ) / 6 < 5 / 24 := by
  norm_num [bLower]

theorem large_width_arithmetic :
    0 < (29 : ℝ) / 125 - 7 / 10 * (3 / 10) ∧
    0 < (29 : ℝ) / 125 + 3 / 10 * (5 / 24) - 7 / 24 ∧
    0 < (3 : ℝ) / 10 - 1 + 4 / 3 ∧
    (17 : ℝ) ^ 2 < 290 ∧ (81 : ℝ) ^ 2 < 25 * 265 ∧
    (11 : ℝ) / 12 < 8 / 15 * (17 / 24) + 4 / 5 * (81 / 120) ∧
    (7 : ℝ) / 24 + 11 / 12 = 1 + 5 / 24 ∧
    0 < (29 : ℝ) / 125 - 1 - 7 / 10 * (5 / 24) +
      8 / 15 * (17 / 24) + 4 / 5 * (81 / 120) ∧
    2 * bUpper < (26 : ℝ) / 15 ∧
    0 < (19 : ℝ) / 40 + 3 - 52 / 15 := by
  norm_num [bUpper]

end

end TranslationCover.Certificate
