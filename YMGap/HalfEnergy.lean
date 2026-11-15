import YMGap.ReflectionSplit

/-!
# The half energy, and reflection positivity of the submission's lattice law (2026-11-14)

Last piece of the reflection splitting. On a lattice of side `2 L` the plaquettes are sorted like the links: a
plaquette is shared, positive or negative according to the class of the link at its base site in its second
direction. A shared or positive plaquette reads only shared and positive links. The half energy is the energy of
the positive plaquettes plus half the energy of the shared ones, and the Wilson energy is the half energy of a
configuration plus the half energy of its reflection.

## What is here

* `plaqTerm`, `plaqLink`, and the sorting of plaquettes through `IsFixedLink` and `IsPosLink`.
* `links_of_pos_or_fixed`: a shared or positive plaquette reads only shared and positive links.
* `halfEnergy`, `measurable_halfEnergy`.
* `wilsonEnergy_eq_halfEnergy_add`: `wilsonEnergy U = halfEnergy (U) + halfEnergy (reflected U)`.
* `wilsonReflection`: the resulting `WilsonReflection`, for a lattice of even side and a probability `haar`
  invariant under inversion.
* `reflection_positive_wilsonLaw`: **reflection positivity of `wilsonLaw`**, at every real `β`, with no remaining
  hypothesis beyond those two.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills

open MeasureTheory
open scoped BigOperators ComplexConjugate

variable {g : GaugeGroup} {l : ℕ+} {L : ℕ}

/-! ## Plaquette terms -/

/-- The energy of one plaquette. -/
def plaqTerm (U : Configuration g l) (p : Site l × Directions) : ℝ :=
  1 - ((plaquette U p.1 p.2.val.1 p.2.val.2).val.val.trace).re / ((g.n + 1 : ℕ) : ℝ)

lemma wilsonEnergy_eq_sum_plaqTerm (U : Configuration g l) : wilsonEnergy U = ∑ p, plaqTerm U p := rfl

lemma plaqTerm_eq_wilsonLoop (U : Configuration g l) (p : Site l × Directions) :
    plaqTerm U p = 1 - (wilsonLoop U (square p.1 p.2.val.1 p.2.val.2)).re := by
  unfold plaqTerm
  rw [re_wilsonLoop_square]

lemma continuous_plaqTerm (p : Site l × Directions) :
    Continuous fun U : Configuration g l => plaqTerm U p := by
  have h : (fun U : Configuration g l => plaqTerm U p)
      = fun U => 1 - (wilsonLoop U (square p.1 p.2.val.1 p.2.val.2)).re :=
    funext fun U => plaqTerm_eq_wilsonLoop U p
  rw [h]
  exact continuous_const.sub (Complex.continuous_re.comp (continuous_wilsonLoop _))

lemma plaqTerm_reflectConfig (U : Configuration g l) (p : Site l × Directions) :
    plaqTerm (reflectConfig U) p = plaqTerm U (reflectPlaquette p) := by
  unfold plaqTerm
  rw [re_trace_plaquette_reflect]

/-- A plaquette term reads only the four links of the plaquette. -/
lemma plaqTerm_congr {U V : Configuration g l} (p : Site l × Directions)
    (h1 : U (p.1, p.2.val.1) = V (p.1, p.2.val.1))
    (h2 : U (p.1 + Pi.single p.2.val.1 1, p.2.val.2) = V (p.1 + Pi.single p.2.val.1 1, p.2.val.2))
    (h3 : U (p.1 + Pi.single p.2.val.2 1, p.2.val.1) = V (p.1 + Pi.single p.2.val.2 1, p.2.val.1))
    (h4 : U (p.1, p.2.val.2) = V (p.1, p.2.val.2)) : plaqTerm U p = plaqTerm V p := by
  unfold plaqTerm plaquette
  rw [h1, h2, h3, h4]

/-! ## Sorting the plaquettes -/

/-- The link that decides the class of a plaquette: its base site, in its second direction. -/
def plaqLink (p : Site l × Directions) : Site l × Axis := (p.1, p.2.val.2)

lemma plaqLink_reflectPlaquette (p : Site l × Directions) :
    plaqLink (reflectPlaquette p) = reflectLink (plaqLink p) := by
  unfold plaqLink reflectPlaquette reflectLink
  by_cases h : p.2.val.2 = timeAxis
  · simp [h]
  · simp [h]

lemma reflectPlaquette_of_fixed (hL : l.val = 2 * L) {p : Site l × Directions}
    (h : IsFixedLink L (plaqLink p)) : reflectPlaquette p = p := by
  obtain ⟨x, d⟩ := p
  have hj : d.val.2 ≠ timeAxis := h.1
  have hx : reflectSite x = x := reflectSite_eq_self hL x h.2
  simp [reflectPlaquette, hj, hx]

/-! ## Time coordinates of neighbouring sites -/

lemma timeVal_add_single_of_ne (x : Site l) {i : Axis} (h : i ≠ timeAxis) :
    timeVal (x + Pi.single i 1) = timeVal x := by
  unfold timeVal
  simp [Pi.single_eq_of_ne (Ne.symm h)]

lemma timeVal_add_timeStep (x : Site l) (h : timeVal x + 1 < l.val) :
    timeVal (x + timeStep l) = timeVal x + 1 := by
  unfold timeVal at h ⊢
  have hcoord : (x + timeStep l) timeAxis = x timeAxis + 1 := by simp [timeStep]
  have hone : (1 : ZMod l.val).val = 1 := by
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]
  rw [hcoord, ZMod.val_add, hone, Nat.mod_eq_of_lt h]

lemma isPosLink_time (y : Site l) : IsPosLink L (y, timeAxis) ↔ timeVal y < L := by
  simp [IsPosLink]

lemma isPosLink_spatial (y : Site l) {k : Axis} (hk : k ≠ timeAxis) :
    IsPosLink L (y, k) ↔ 0 < timeVal y ∧ timeVal y < L := by
  simp [IsPosLink, hk]

lemma isFixedLink_spatial (y : Site l) {k : Axis} (hk : k ≠ timeAxis) :
    IsFixedLink L (y, k) ↔ timeVal y = 0 ∨ timeVal y = L := by
  simp [IsFixedLink, hk]

/-- A spatial link at time at most `L` is shared or positive. -/
lemma fixed_or_pos_spatial (y : Site l) {k : Axis} (hk : k ≠ timeAxis) (h : timeVal y ≤ L) :
    IsFixedLink L (y, k) ∨ IsPosLink L (y, k) := by
  rw [isFixedLink_spatial y hk, isPosLink_spatial y hk]
  omega

/-- **A shared or positive plaquette reads only shared and positive links.** -/
lemma links_of_pos_or_fixed (hL : l.val = 2 * L) (p : Site l × Directions)
    (hp : IsPosLink L (plaqLink p) ∨ IsFixedLink L (plaqLink p)) :
    (IsFixedLink L (p.1, p.2.val.1) ∨ IsPosLink L (p.1, p.2.val.1)) ∧
    (IsFixedLink L (p.1 + Pi.single p.2.val.1 1, p.2.val.2)
      ∨ IsPosLink L (p.1 + Pi.single p.2.val.1 1, p.2.val.2)) ∧
    (IsFixedLink L (p.1 + Pi.single p.2.val.2 1, p.2.val.1)
      ∨ IsPosLink L (p.1 + Pi.single p.2.val.2 1, p.2.val.1)) ∧
    (IsFixedLink L (p.1, p.2.val.2) ∨ IsPosLink L (p.1, p.2.val.2)) := by
  obtain ⟨x, d⟩ := p
  have hi : d.val.1 ≠ timeAxis := Directions.fst_ne_time d
  have hlt : timeVal x < 2 * L := hL ▸ timeVal_lt x
  show (IsFixedLink L (x, d.val.1) ∨ IsPosLink L (x, d.val.1)) ∧
    (IsFixedLink L (x + Pi.single d.val.1 1, d.val.2) ∨ IsPosLink L (x + Pi.single d.val.1 1, d.val.2)) ∧
    (IsFixedLink L (x + Pi.single d.val.2 1, d.val.1) ∨ IsPosLink L (x + Pi.single d.val.2 1, d.val.1)) ∧
    (IsFixedLink L (x, d.val.2) ∨ IsPosLink L (x, d.val.2))
  have hp' : IsPosLink L (x, d.val.2) ∨ IsFixedLink L (x, d.val.2) := hp
  by_cases hj : d.val.2 = timeAxis
  · -- a plaquette with a time direction: it is positive, so `t < L`
    have ht : timeVal x < L := by
      rcases hp' with h | h
      · rw [hj] at h
        exact (isPosLink_time x).mp h
      · exact absurd hj h.1
    have hstep : timeVal (x + timeStep l) = timeVal x + 1 :=
      timeVal_add_timeStep x (by rw [hL]; omega)
    refine ⟨fixed_or_pos_spatial x hi (by omega), ?_, ?_, hp'.symm⟩
    · right
      rw [hj]
      exact (isPosLink_time _).mpr (by rw [timeVal_add_single_of_ne x hi]; exact ht)
    · rw [hj]
      exact fixed_or_pos_spatial _ hi (by
        show timeVal (x + timeStep l) ≤ L
        rw [hstep]; omega)
  · -- a spatial plaquette: all four links are spatial at the same time
    have ht : timeVal x ≤ L := by
      rcases hp' with h | h
      · exact ((isPosLink_spatial x hj).mp h).2.le
      · rcases (isFixedLink_spatial x hj).mp h with h0 | h0 <;> omega
    refine ⟨fixed_or_pos_spatial x hi ht, ?_, ?_, hp'.symm⟩
    · exact fixed_or_pos_spatial _ hj (by rw [timeVal_add_single_of_ne x hi]; exact ht)
    · exact fixed_or_pos_spatial _ hi (by rw [timeVal_add_single_of_ne x hj]; exact ht)

/-! ## Gluing the shared and positive links into a configuration -/

/-- A configuration from values on the shared and positive links, the identity elsewhere. -/
def glueHalf (z : (FixedIdx l L → g.image) × (PosIdx l L → g.image)) : Configuration g l := fun e =>
  if hf : IsFixedLink L e then z.1 ⟨e, hf⟩ else if hp : IsPosLink L e then z.2 ⟨e, hp⟩ else 1

lemma glueHalf_fixed (z : (FixedIdx l L → g.image) × (PosIdx l L → g.image)) {e : Site l × Axis}
    (h : IsFixedLink L e) : glueHalf z e = z.1 ⟨e, h⟩ := by
  simp [glueHalf, h]

lemma glueHalf_pos (z : (FixedIdx l L → g.image) × (PosIdx l L → g.image)) {e : Site l × Axis}
    (h : IsPosLink L e) : glueHalf z e = z.2 ⟨e, h⟩ := by
  have hf : ¬ IsFixedLink L e := fun hf => not_fixed_and_pos e ⟨hf, h⟩
  simp [glueHalf, hf, h]

lemma measurable_glueHalf : Measurable (glueHalf (g := g) (l := l) (L := L)) := by
  refine measurable_pi_iff.mpr fun e => ?_
  by_cases hf : IsFixedLink L e
  · have h : (fun z => glueHalf (g := g) z e) = fun z => z.1 ⟨e, hf⟩ :=
      funext fun z => glueHalf_fixed z hf
    rw [h]
    exact (measurable_pi_apply _).comp measurable_fst
  · by_cases hp : IsPosLink L e
    · have h : (fun z => glueHalf (g := g) z e) = fun z => z.2 ⟨e, hp⟩ :=
        funext fun z => glueHalf_pos z hp
      rw [h]
      exact (measurable_pi_apply _).comp measurable_snd
    · have h : (fun z => glueHalf (g := g) (l := l) (L := L) z e) = fun _ => 1 := by
        funext z
        simp [glueHalf, hf, hp]
      rw [h]
      exact measurable_const

/-- On a shared or positive plaquette, the glued configuration may be replaced by any configuration that agrees
with it on the shared and positive links. -/
lemma plaqTerm_glueHalf (hL : l.val = 2 * L) (z : (FixedIdx l L → g.image) × (PosIdx l L → g.image))
    (V : Configuration g l)
    (hV : ∀ e : Site l × Axis, IsFixedLink L e ∨ IsPosLink L e → glueHalf z e = V e)
    (p : Site l × Directions) (hp : IsPosLink L (plaqLink p) ∨ IsFixedLink L (plaqLink p)) :
    plaqTerm (glueHalf z) p = plaqTerm V p := by
  obtain ⟨h1, h2, h3, h4⟩ := links_of_pos_or_fixed hL p hp
  exact plaqTerm_congr p (hV _ h1) (hV _ h2) (hV _ h3) (hV _ h4)

/-! ## The half energy -/

/-- **The half energy**: the energy of the positive plaquettes plus half the energy of the shared ones. -/
def halfEnergy (z : (FixedIdx l L → g.image) × (PosIdx l L → g.image)) : ℝ :=
  ∑ p : Site l × Directions,
    if IsPosLink L (plaqLink p) then plaqTerm (glueHalf z) p
    else if IsFixedLink L (plaqLink p) then plaqTerm (glueHalf z) p / 2 else 0

lemma measurable_halfEnergy : Measurable (halfEnergy (g := g) (l := l) (L := L)) := by
  unfold halfEnergy
  refine Finset.measurable_sum _ fun p _ => ?_
  have hm : Measurable fun z : (FixedIdx l L → g.image) × (PosIdx l L → g.image) =>
      plaqTerm (glueHalf z) p := (continuous_plaqTerm p).measurable.comp measurable_glueHalf
  by_cases h1 : IsPosLink L (plaqLink p)
  · simp only [h1, if_true]
    exact hm
  · by_cases h2 : IsFixedLink L (plaqLink p)
    · simp only [h1, h2, if_false, if_true]
      exact hm.div_const 2
    · simp only [h1, h2, if_false]
      exact measurable_const

/-- The half energy of a configuration's own shared and positive links. -/
lemma halfEnergy_self (hL : l.val = 2 * L) (U : Configuration g l) :
    halfEnergy (L := L) (fun f => U f.1, fun p => U p.1)
      = ∑ p : Site l × Directions,
          if IsPosLink L (plaqLink p) then plaqTerm U p
          else if IsFixedLink L (plaqLink p) then plaqTerm U p / 2 else 0 := by
  unfold halfEnergy
  refine Finset.sum_congr rfl fun p _ => ?_
  have hV : ∀ e : Site l × Axis, IsFixedLink L e ∨ IsPosLink L e →
      glueHalf (L := L) (fun f => U f.1, fun p => U p.1) e = U e := by
    rintro e (h | h)
    · rw [glueHalf_fixed _ h]
    · rw [glueHalf_pos _ h]
  by_cases h1 : IsPosLink L (plaqLink p)
  · simp only [h1, if_true]
    exact plaqTerm_glueHalf hL _ U hV p (Or.inl h1)
  · by_cases h2 : IsFixedLink L (plaqLink p)
    · simp only [h1, h2, if_false, if_true]
      rw [plaqTerm_glueHalf hL _ U hV p (Or.inr h2)]
    · simp only [h1, h2, if_false]

/-- The half energy of the reflected configuration, written in the original configuration. -/
lemma halfEnergy_reflected (hL : l.val = 2 * L) (U : Configuration g l) :
    halfEnergy (L := L) (fun f => U f.1, fun p => reflectConfig U p.1)
      = ∑ p : Site l × Directions,
          if IsPosLink L (reflectLink (plaqLink p)) then plaqTerm U p
          else if IsFixedLink L (plaqLink p) then plaqTerm U p / 2 else 0 := by
  -- first: it is the same sum with `reflectConfig U` on the plaquette `p`
  have hV : ∀ e : Site l × Axis, IsFixedLink L e ∨ IsPosLink L e →
      glueHalf (L := L) (fun f => U f.1, fun p => reflectConfig U p.1) e = reflectConfig U e := by
    rintro e (h | h)
    · rw [glueHalf_fixed _ h, reflectConfig_apply, if_neg h.1, reflectLink_of_fixed hL h]
    · rw [glueHalf_pos _ h]
  have hstep : halfEnergy (L := L) (fun f => U f.1, fun p => reflectConfig U p.1)
      = ∑ p : Site l × Directions,
          (fun q : Site l × Directions =>
            if IsPosLink L (reflectLink (plaqLink q)) then plaqTerm U q
            else if IsFixedLink L (plaqLink q) then plaqTerm U q / 2 else 0) (reflectPlaquette p) := by
    unfold halfEnergy
    refine Finset.sum_congr rfl fun p _ => ?_
    show _ = if IsPosLink L (reflectLink (plaqLink (reflectPlaquette p)))
        then plaqTerm U (reflectPlaquette p)
        else if IsFixedLink L (plaqLink (reflectPlaquette p)) then plaqTerm U (reflectPlaquette p) / 2
        else 0
    rw [plaqLink_reflectPlaquette, reflectLink_involutive]
    by_cases h1 : IsPosLink L (plaqLink p)
    · simp only [h1, if_true]
      rw [plaqTerm_glueHalf hL _ _ hV p (Or.inl h1), plaqTerm_reflectConfig]
    · by_cases h2 : IsFixedLink L (plaqLink p)
      · have hfix : reflectLink (plaqLink p) = plaqLink p := reflectLink_of_fixed hL h2
        simp only [h1, h2, hfix, if_false, if_true]
        rw [plaqTerm_glueHalf hL _ _ hV p (Or.inr h2), plaqTerm_reflectConfig]
      · have h3 : ¬ IsFixedLink L (reflectLink (plaqLink p)) := by
          intro h
          have := reflectLink_of_fixed hL h
          rw [reflectLink_involutive] at this
          exact h2 (this ▸ h)
        simp only [h1, h2, h3, if_false]
  rw [hstep]
  exact Equiv.sum_comp (reflectPlaquette_involutive (l := l)).toPerm
    (fun q : Site l × Directions =>
      if IsPosLink L (reflectLink (plaqLink q)) then plaqTerm U q
      else if IsFixedLink L (plaqLink q) then plaqTerm U q / 2 else 0)

/-- **The Wilson energy is the half energy plus the reflected half energy.** -/
theorem wilsonEnergy_eq_halfEnergy_add (hL : l.val = 2 * L) (U : Configuration g l) :
    wilsonEnergy U = halfEnergy (L := L) (fun f => U f.1, fun p => U p.1)
      + halfEnergy (L := L) (fun f => U f.1, fun p => reflectConfig U p.1) := by
  rw [halfEnergy_self hL, halfEnergy_reflected hL, ← Finset.sum_add_distrib, wilsonEnergy_eq_sum_plaqTerm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rcases link_trichotomy hL (plaqLink p) with h | h | h
  · have h1 : ¬ IsPosLink L (plaqLink p) := fun hp => not_fixed_and_pos _ ⟨h, hp⟩
    have h2 : ¬ IsPosLink L (reflectLink (plaqLink p)) := by
      rw [reflectLink_of_fixed hL h]
      exact h1
    simp only [h, h1, h2, if_false, if_true]
    ring
  · have h1 : ¬ IsFixedLink L (plaqLink p) := fun hf => not_fixed_and_pos _ ⟨hf, h⟩
    have h2 : ¬ IsPosLink L (reflectLink (plaqLink p)) := fun hq => not_pos_and_reflect_pos hL _ ⟨h, hq⟩
    simp only [h, h1, h2, if_false, if_true]
    ring
  · have h1 : ¬ IsPosLink L (plaqLink p) := fun hp => not_pos_and_reflect_pos hL _ ⟨hp, h⟩
    have h2 : ¬ IsFixedLink L (plaqLink p) := by
      intro hf
      rw [reflectLink_of_fixed hL hf] at h
      exact h1 h
    simp only [h, h1, h2, if_false, if_true]
    ring

/-! ## The reflection splitting, and reflection positivity -/

/-- **The reflection splitting of the Wilson lattice**, for a lattice of side `2 L` and a probability `haar`
invariant under inversion. -/
def wilsonReflection (hL : l.val = 2 * L) (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsInvInvariant] : WilsonReflection g l haar where
  Shared := FixedIdx l L → g.image
  Half := PosIdx l L → g.image
  νShared := Measure.pi fun _ => haar
  νHalf := Measure.pi fun _ => haar
  split := reflectionSplit
  measurePreserving := measurePreserving_reflectionSplit hL haar
  halfEnergy := halfEnergy
  measurable_halfEnergy := measurable_halfEnergy
  energy_eq := wilsonEnergy_eq_halfEnergy_add hL

/-- **Reflection positivity of the submission's lattice law.** On a lattice of even side, for a probability
`haar` invariant under inversion and every real `β`: if `φ` is a bounded measurable function of the shared and
positive links, the expectation of `φ` times the complex conjugate of its time reflection is a nonnegative real
number. -/
theorem reflection_positive_wilsonLaw (hL : l.val = 2 * L) (haar : Measure g.image)
    [IsProbabilityMeasure haar] [haar.IsInvInvariant] (β : ℝ)
    (φ : (FixedIdx l L → g.image) × (PosIdx l L → g.image) → ℂ) (hφ : Measurable φ)
    (C : ℝ) (hC : ∀ z, ‖φ z‖ ≤ C) :
    ∃ r : ℝ, 0 ≤ r ∧
      ∫ U : Configuration g l,
          φ (fun f => U f.1, fun p => U p.1) * conj (φ (fun f => U f.1, fun p => reflectConfig U p.1))
        ∂wilsonLaw g l β haar = (r : ℂ) :=
  (wilsonReflection hL haar).reflection_positive β φ hφ C hC

end YangMills
