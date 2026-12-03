import TranslationCover.Sections

/-!
# The exact target statement

`MinimumAreaTranslationCoverClaim` specifies the entire theorem, independently
of its proof.  `MainProof.lean` proves this proposition as
`minimumAreaTranslationCover`, including feasibility and the equality case.

The candidate below is defined explicitly in coordinates, independently of the
property of being a translation cover.
-/

noncomputable section

namespace TranslationCover

def candidateB : ℝ := Real.sqrt 3 / 2
def candidateC : ℝ := 1 - candidateB

/-- The upper boundary of the truncated square in `[0,1] × [0,1]`. -/
def candidateUpper (x : ℝ) : ℝ :=
  if x ≤ candidateC then
    candidateB * (1 - x) + Real.sqrt (1 - (1 - x) ^ 2) / 2
  else if x ≤ candidateB then
    1
  else
    candidateB * x + Real.sqrt (1 - x ^ 2) / 2

def truncatedSquare : Set Plane :=
  sectionBody candidateUpper (fun x => candidateUpper x - 1) 1

/-- Congruence allows translations and both orthogonal orientations. -/
def Congruent (K H : Set Plane) : Prop :=
  ∃ e : Plane ≃ₗᵢ[ℝ] Plane, ∃ t : Plane, K = (fun p => e p + t) '' H

/-- The full theorem, proved by `minimumAreaTranslationCover` in `MainProof.lean`. -/
def MinimumAreaTranslationCoverClaim : Prop :=
  IsConvexTranslationCover truncatedSquare ∧
  area truncatedSquare = optimalArea ∧
  ∀ K : Set Plane, IsConvexTranslationCover K →
    optimalArea ≤ area K ∧ (area K = optimalArea ↔ Congruent K truncatedSquare)

end TranslationCover
