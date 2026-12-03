import TranslationCover.Sections

/-!
# Continuous concave section functions of a compact convex planar body

This module derives section functions from the compact convex set itself.
In particular, endpoint continuity is proved rather than assumed.
-/

open Set Filter Topology

noncomputable section

namespace TranslationCover

def verticalFiber (K : Set Plane) (x : ℝ) : Set ℝ := {y | point x y ∈ K}

def upperSection (K : Set Plane) (x : ℝ) : ℝ := sSup (verticalFiber K x)

lemma verticalFiber_compact {K : Set Plane} (hK : IsCompact K) (x : ℝ) :
    IsCompact (verticalFiber K x) := by
  have hs : IsCompact (K ∩ {p : Plane | p 0 = x}) :=
    hK.inter_right (isClosed_eq (by fun_prop) continuous_const)
  have hp : Continuous (fun p : Plane => p 1) := by fun_prop
  have he : (fun p : Plane => p 1) '' (K ∩ {p : Plane | p 0 = x}) =
      verticalFiber K x := by
    ext y
    constructor
    · rintro ⟨p, ⟨hpK, hpx⟩, hpy⟩
      change p 0 = x at hpx
      change point x y ∈ K
      have hpoint : point x y = p := by rw [← hpx, ← hpy, point_coordinates]
      rw [hpoint]
      exact hpK
    · intro hy
      exact ⟨point x y, ⟨hy, rfl⟩, rfl⟩
  rw [← he]
  exact hs.image hp

lemma upperSection_mem {K : Set Plane} (hK : IsCompact K) {x : ℝ}
    (hx : (verticalFiber K x).Nonempty) : point x (upperSection K x) ∈ K :=
  (verticalFiber_compact hK x).sSup_mem hx

lemma le_upperSection {K : Set Plane} (hK : IsCompact K) {x y : ℝ}
    (hy : point x y ∈ K) : y ≤ upperSection K x :=
  le_csSup (verticalFiber_compact hK x).bddAbove hy

lemma upperSection_nonneg {K : Set Plane} (hK : IsCompact K) {x : ℝ}
    (hx : point x 0 ∈ K) : 0 ≤ upperSection K x := le_upperSection hK hx

lemma upperSection_concave {K : Set Plane} (hK : IsCompact K) (hconv : Convex ℝ K)
    (hseg : ∀ x ∈ Icc (0 : ℝ) 1, point x 0 ∈ K) :
    ConcaveOn ℝ (Icc (0 : ℝ) 1) (upperSection K) := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy a b ha hb hab
  change a * upperSection K x + b * upperSection K y ≤
    upperSection K (a * x + b * y)
  apply le_upperSection hK
  have hpx := upperSection_mem hK ⟨0, hseg x hx⟩
  have hpy := upperSection_mem hK ⟨0, hseg y hy⟩
  have hmem := hconv hpx hpy ha hb hab
  convert hmem using 1
  ext i
  fin_cases i <;> simp [point]

lemma verticalFiber_convex {K : Set Plane} (hconv : Convex ℝ K) (x : ℝ) :
    Convex ℝ (verticalFiber K x) := by
  intro y hy z hz a b ha hb hab
  change point x (a * y + b * z) ∈ K
  have hmem := hconv hy hz ha hb hab
  convert hmem using 1
  ext i
  fin_cases i
  · simp [point]
    nlinarith [congrArg (fun r : ℝ => r * x) hab]
  · simp [point]

lemma upperSection_upperSemicontinuousOn {K : Set Plane} (hK : IsCompact K)
    (hseg : ∀ x ∈ Icc (0 : ℝ) 1, point x 0 ∈ K) :
    UpperSemicontinuousOn (upperSection K) (Icc (0 : ℝ) 1) := by
  intro x hx r hr
  let F : Set ℝ := (fun p : Plane => p 0) '' (K ∩ {p : Plane | r ≤ p 1})
  have hFc : IsClosed F :=
    ((hK.inter_right (isClosed_le continuous_const (by fun_prop))).image
      (by fun_prop : Continuous (fun p : Plane => p 0))).isClosed
  have hxn : x ∉ F := by
    rintro ⟨p, ⟨hp, hpr⟩, hpx⟩
    have htop : p 1 ≤ upperSection K x := by
      apply le_upperSection hK
      rw [← hpx, point_coordinates]
      exact hp
    change r ≤ p 1 at hpr
    linarith
  have hnb : Fᶜ ∈ 𝓝 x := hFc.isOpen_compl.mem_nhds hxn
  have hnb' : Fᶜ ∈ 𝓝[Icc (0 : ℝ) 1] x := nhdsWithin_le_nhds hnb
  filter_upwards [hnb', self_mem_nhdsWithin] with y hy hyI
  by_contra hn
  have hyr : r ≤ upperSection K y := le_of_not_gt hn
  apply hy
  exact ⟨point y (upperSection K y),
    ⟨upperSection_mem hK ⟨0, hseg y hyI⟩, hyr⟩, rfl⟩

lemma concave_lowerSemicontinuousOn_Icc {f : ℝ → ℝ}
    (hf : ConcaveOn ℝ (Icc (0 : ℝ) 1) f) :
    LowerSemicontinuousOn f (Icc (0 : ℝ) 1) := by
  let chord : ℝ → ℝ := fun x => (1 - x) * f 0 + x * f 1
  have hchord : Continuous chord := by dsimp [chord]; fun_prop
  have hbelow : ∀ x ∈ Icc (0 : ℝ) 1, chord x ≤ f x := by
    intro x hx
    have h := hf.2 (by norm_num : (0 : ℝ) ∈ Icc (0 : ℝ) 1)
      (by norm_num : (1 : ℝ) ∈ Icc (0 : ℝ) 1)
      (by linarith [hx.2] : 0 ≤ 1 - x) hx.1 (by ring : 1 - x + x = 1)
    simpa [chord, smul_eq_mul] using h
  intro x hx
  by_cases hx0 : x = 0
  · subst x
    intro r hr
    have h0 : chord 0 = f 0 := by simp [chord]
    have hnb : ∀ᶠ y in 𝓝[Icc (0 : ℝ) 1] (0 : ℝ), r < chord y :=
      hchord.continuousAt.continuousWithinAt.lowerSemicontinuousWithinAt r (h0.symm ▸ hr)
    filter_upwards [hnb, self_mem_nhdsWithin] with y hy hyI
    exact hy.trans_le (hbelow y hyI)
  by_cases hx1 : x = 1
  · subst x
    intro r hr
    have h1 : chord 1 = f 1 := by simp [chord]
    have hnb : ∀ᶠ y in 𝓝[Icc (0 : ℝ) 1] (1 : ℝ), r < chord y :=
      hchord.continuousAt.continuousWithinAt.lowerSemicontinuousWithinAt r (h1.symm ▸ hr)
    filter_upwards [hnb, self_mem_nhdsWithin] with y hy hyI
    exact hy.trans_le (hbelow y hyI)
  have hxi : x ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hx.1 (Ne.symm hx0),
    lt_of_le_of_ne hx.2 hx1⟩
  have hci : ContinuousOn f (Ioo (0 : ℝ) 1) := by
    simpa using hf.continuousOn_interior
  exact ((hci x hxi).continuousAt (isOpen_Ioo.mem_nhds hxi)).continuousWithinAt.lowerSemicontinuousWithinAt

/-- Compactness supplies upper semicontinuity, and concavity supplies lower semicontinuity. -/
theorem upperSection_continuousOn {K : Set Plane} (hK : IsCompact K) (hconv : Convex ℝ K)
    (hseg : ∀ x ∈ Icc (0 : ℝ) 1, point x 0 ∈ K) :
    ContinuousOn (upperSection K) (Icc (0 : ℝ) 1) := by
  apply continuousOn_iff_lower_upperSemicontinuousOn.mpr
  exact ⟨concave_lowerSemicontinuousOn_Icc (upperSection_concave hK hconv hseg),
    upperSection_upperSemicontinuousOn hK hseg⟩

def reflectVerticalLinear : Plane →ₗ[ℝ] Plane where
  toFun := reflectVertical
  map_add' p q := by
    ext i
    fin_cases i <;> simp [reflectVertical, point, add_comm]
  map_smul' r p := by
    ext i
    fin_cases i <;> simp [reflectVertical, point, add_comm]

@[simp] lemma reflectVertical_involutive (p : Plane) :
    reflectVertical (reflectVertical p) = p := by
  simp [reflectVertical, point_coordinates]

lemma mem_reflectVertical_image_iff {K : Set Plane} {p : Plane} :
    reflectVertical p ∈ reflectVertical '' K ↔ p ∈ K := by
  constructor
  · rintro ⟨q, hq, he⟩
    have hqp : q = p := Function.Involutive.injective reflectVertical_involutive he
    rwa [← hqp]
  · exact fun hp => ⟨p, hp, rfl⟩

lemma reflected_segment {K : Set Plane}
    (hseg : ∀ x ∈ Icc (0 : ℝ) 1, point x 0 ∈ K) :
    ∀ x ∈ Icc (0 : ℝ) 1, point x 0 ∈ reflectVertical '' K := by
  intro x hx
  refine ⟨point x 0, hseg x hx, ?_⟩
  simp [reflectVertical]

lemma lowerSection_mem {K : Set Plane} (hK : IsCompact K)
    (hseg : ∀ x ∈ Icc (0 : ℝ) 1, point x 0 ∈ K)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    point x (-upperSection (reflectVertical '' K) x) ∈ K := by
  have hKr : IsCompact (reflectVertical '' K) := hK.image isometry_reflectVertical.continuous
  have htop := upperSection_mem hKr ⟨0, reflected_segment hseg x hx⟩
  apply mem_reflectVertical_image_iff.mp
  simpa [reflectVertical] using htop

/-- Every compact convex body containing the horizontal base segment has the
continuous concave upper/lower section representation used in the paper. -/
theorem exists_continuous_concave_sections {K : Set Plane}
    (hK : IsCompact K) (hconv : Convex ℝ K)
    (hstrip : ∀ p ∈ K, 0 ≤ p 0 ∧ p 0 ≤ 1)
    (hseg : ∀ x ∈ Icc (0 : ℝ) 1, point x 0 ∈ K) :
    ∃ f g : ℝ → ℝ,
      K = sectionBody f g 1 ∧
      ContinuousOn f (Icc (0 : ℝ) 1) ∧
      ContinuousOn g (Icc (0 : ℝ) 1) ∧
      ConcaveOn ℝ (Icc (0 : ℝ) 1) f ∧
      ConcaveOn ℝ (Icc (0 : ℝ) 1) g ∧
      (∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f x) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ g x) := by
  let f : ℝ → ℝ := upperSection K
  let g : ℝ → ℝ := upperSection (reflectVertical '' K)
  have hKr : IsCompact (reflectVertical '' K) := hK.image isometry_reflectVertical.continuous
  have hcr : Convex ℝ (reflectVertical '' K) := hconv.linear_image reflectVerticalLinear
  have hsr := reflected_segment hseg
  refine ⟨f, g, ?_, upperSection_continuousOn hK hconv hseg,
    upperSection_continuousOn hKr hcr hsr, upperSection_concave hK hconv hseg,
    upperSection_concave hKr hcr hsr, ?_, ?_⟩
  · ext p
    constructor
    · intro hp
      have hupper : p 1 ≤ f (p 0) := by
        apply le_upperSection hK
        simpa only [point_coordinates] using hp
      have hlower : -p 1 ≤ g (p 0) := by
        apply le_upperSection hKr
        exact ⟨p, hp, rfl⟩
      exact ⟨(hstrip p hp).1, (hstrip p hp).2, by linarith, hupper⟩
    · rintro ⟨hp0, hp1, hlo, hhi⟩
      have hx : p 0 ∈ Icc (0 : ℝ) 1 := ⟨hp0, hp1⟩
      have htop : f (p 0) ∈ verticalFiber K (p 0) :=
        upperSection_mem hK ⟨0, hseg (p 0) hx⟩
      have hbottom : -g (p 0) ∈ verticalFiber K (p 0) := lowerSection_mem hK hseg hx
      have hm := (verticalFiber_convex hconv (p 0)).ordConnected.out hbottom htop ⟨hlo, hhi⟩
      change point (p 0) (p 1) ∈ K at hm
      simpa only [point_coordinates] using hm
  · intro x hx
    exact upperSection_nonneg hK (hseg x hx)
  · intro x hx
    exact upperSection_nonneg hKr (hsr x hx)

end TranslationCover
