import TranslationCover.Sections

/-!
# Area under continuous sections

The coordinate map below is explicitly proved measure-preserving. This
connects the one-dimensional integral to the actual Euclidean Lebesgue area,
not to a separately postulated notion of area.
-/

noncomputable section

open Set Metric MeasureTheory

namespace TranslationCover

def coordinates : Plane ≃ᵐ (ℝ × ℝ) :=
  (EuclideanSpace.measurableEquiv (Fin 2)).trans MeasurableEquiv.finTwoArrow

@[simp] theorem coordinates_apply (p : Plane) : coordinates p = (p 0, p 1) := rfl

theorem coordinates_measurePreserving : MeasurePreserving coordinates :=
  (volume_preserving_finTwoArrow ℝ).comp
    (EuclideanSpace.volume_preserving_measurableEquiv (Fin 2))

/-- The integral of the section lengths is a lower bound for the body's area. -/
theorem section_integral_le_area {f g : ℝ → ℝ} {L : ℝ}
    (hL : 0 ≤ L) (hf : ContinuousOn f (Icc 0 L)) (hg : ContinuousOn g (Icc 0 L))
    (hfg : ∀ x ∈ Icc 0 L, 0 ≤ f x + g x)
    (hc : IsCompact (sectionBody f g L)) :
    (∫ x in (0 : ℝ)..L, f x + g x) ≤ area (sectionBody f g L) := by
  let R : Set (ℝ × ℝ) := regionBetween (fun x => -g x) f (Icc 0 L)
  have hsubset : coordinates ⁻¹' R ⊆ sectionBody f g L := by
    intro p hp
    change p 0 ∈ Icc 0 L ∧ p 1 ∈ Ioo (-g (p 0)) (f (p 0)) at hp
    exact ⟨hp.1.1, hp.1.2, hp.2.1.le, hp.2.2.le⟩
  have hi : (volume.prod volume) R =
      ENNReal.ofReal (∫ x in Icc (0 : ℝ) L, f x + g x) := by
    have h := volume_regionBetween_eq_integral
      (μ := (volume : Measure ℝ)) (f := fun x => -g x) (g := f)
      (hg.neg.integrableOn_Icc) hf.integrableOn_Icc measurableSet_Icc
      (fun x hx => by dsimp; linarith [hfg x hx])
    simpa only [R, Pi.sub_apply, sub_neg_eq_add] using h
  have hiv : volume (coordinates ⁻¹' R) =
      ENNReal.ofReal (∫ x in (0 : ℝ)..L, f x + g x) := by
    rw [coordinates_measurePreserving.measure_preimage_equiv]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hL] at hi
    exact hi
  have hm : volume (coordinates ⁻¹' R) ≤ volume (sectionBody f g L) := measure_mono hsubset
  rw [hiv] at hm
  have hnonneg : 0 ≤ ∫ x in (0 : ℝ)..L, f x + g x :=
    intervalIntegral.integral_nonneg hL hfg
  have hreal := ENNReal.toReal_mono hc.measure_ne_top hm
  simpa only [ENNReal.toReal_ofReal hnonneg, area] using hreal

end TranslationCover
