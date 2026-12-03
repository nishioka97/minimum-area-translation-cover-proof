import TranslationCover
import Lean.Util.CollectAxioms

/-!
Reject every project theorem that depends on an axiom outside Lean's three
standard mathematical axioms. This includes transitive dependencies: putting
an unfinished proof in a helper does not evade the check.

This audit includes `minimumAreaTranslationCover`, the proof of the complete
`MinimumAreaTranslationCoverClaim`, as well as every imported project theorem.
-/

open Lean in
run_cmd do
  let env ← getEnv
  let names ← env.constants.foldM (init := (#[] : Array Name)) fun acc name info => do
    if (`TranslationCover).isPrefixOf name then
      match info with
      | .axiomInfo _ => throwError "Project declares an axiom: {name}"
      | .thmInfo _ => return acc.push name
      | _ => return acc
    else
      return acc
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  -- Share the dependency traversal between theorems. This is the same
  -- collector used by `#print axioms`, with a shared visited set.
  let (_, state) := ((names.forM CollectAxioms.collect).run env).run {}
  for dependency in state.axioms do
    unless allowed.contains dependency do
      throwError "Unexpected axiom in a project theorem: {dependency}"
  logInfo m!"AXIOM AUDIT PASSED: {names.size} project theorems; only propext, Classical.choice, Quot.sound allowed."

#print axioms TranslationCover.unitStrip_cover_lower_bound
#print axioms TranslationCover.oriented_unitStrip_cover_lower_bound
#print axioms TranslationCover.equality_contained_in_unitSquare
#print axioms TranslationCover.WidthOne.cornerArcHull_subset_of_unitSquare_cover
#print axioms TranslationCover.cover_iff_coversAtMostThree
#print axioms TranslationCover.Certificate.first_chord_test
#print axioms TranslationCover.Certificate.second_chord_test
#print axioms TranslationCover.DiskIntegral.scalar_positive_of_geometric_estimates
#print axioms TranslationCover.Sliding.sliding_area_identity_intrinsic
#print axioms TranslationCover.EndDisk.diskIntegral_le_endMaximumCorrection
#print axioms TranslationCover.sliding_cover_integral_lower_bound
#print axioms TranslationCover.Profile.uniform_central_from_profile
#print axioms TranslationCover.ArcAnalytic.rational_arc_bound_of_integrated_bound
#print axioms TranslationCover.strict_small_width_of_central_and_arc

#print axioms TranslationCover.truncatedSquare_isConvexTranslationCover
#print axioms TranslationCover.truncatedSquare_area
#print axioms TranslationCover.CentralAnalysis.sliding_uniform_central
#print axioms TranslationCover.CentralAnalysis.sliding_mixed_central
#print axioms TranslationCover.Alignment.geometric_arc_bound
#print axioms TranslationCover.strict_of_minimumWidth_gt_one
#print axioms TranslationCover.area_lower_bound
#print axioms TranslationCover.area_eq_iff_congruent_truncatedSquare
#print axioms TranslationCover.minimumAreaTranslationCover
#check TranslationCover.minimumAreaTranslationCover
