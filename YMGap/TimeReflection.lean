import YMGap.WilsonLaw

/-!
# The time reflection on the submission's lattice (2026-11-14)

First piece of the reflection splitting that `YMGap/ReflectionPositivity.lean` asks for. The reflection is in the
hyperplane of sites `t = 0`: a site's time coordinate changes sign. A spatial link goes to the spatial link at the
reflected site. A time link from `x` to `x + e_t` goes to the time link from `ρ x − e_t` to `ρ x`, traversed
backwards, so its variable is inverted.

## What is here

* `reflectSite`, `reflectConfig`: the reflection of sites and of configurations.
* `reflectSite_involutive`.
* `plaquette_reflect_spatial`: a spatial plaquette of the reflected configuration is the plaquette at the
  reflected site.
* `plaquette_reflect_time`: a plaquette with a time direction is a conjugate of the inverse of the plaquette one
  step below the reflected site.
* `wilsonEnergy_reflectConfig`: **the Wilson energy is invariant under the time reflection.**

## What is not here

The classification of links into shared, positive and negative, the measure-preserving splitting, and the half
energy. Those complete a `WilsonReflection` and need the lattice side to be even.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills

open scoped BigOperators ComplexConjugate

variable {g : GaugeGroup} {l : ℕ+}

/-! ## Sites -/

/-- The unit step in the time direction. -/
abbrev timeStep (l : ℕ+) : Site l := Pi.single timeAxis 1

/-- Reflection of a site in the hyperplane `t = 0`. -/
def reflectSite (x : Site l) : Site l := Function.update x timeAxis (-(x timeAxis))

lemma reflectSite_time (x : Site l) : reflectSite x timeAxis = -(x timeAxis) := by
  simp [reflectSite]

lemma reflectSite_of_ne (x : Site l) {i : Axis} (h : i ≠ timeAxis) : reflectSite x i = x i := by
  simp [reflectSite, h]

lemma reflectSite_involutive : Function.Involutive (reflectSite (l := l)) := by
  intro x
  funext i
  by_cases h : i = timeAxis
  · subst h
    simp [reflectSite]
  · simp [reflectSite, h]

lemma reflectSite_add_single_of_ne (x : Site l) {i : Axis} (h : i ≠ timeAxis) :
    reflectSite (x + Pi.single i 1) = reflectSite x + Pi.single i 1 := by
  funext k
  by_cases hk : k = timeAxis
  · subst hk
    simp [reflectSite, Pi.single_eq_of_ne (Ne.symm h)]
  · simp [reflectSite, hk]

lemma reflectSite_add_timeStep (x : Site l) :
    reflectSite (x + timeStep l) = reflectSite x - timeStep l := by
  funext k
  by_cases hk : k = timeAxis
  · subst hk
    simp [reflectSite]
    ring
  · simp [reflectSite, hk]

lemma reflectSite_sub_timeStep (x : Site l) :
    reflectSite (x - timeStep l) = reflectSite x + timeStep l := by
  funext k
  by_cases hk : k = timeAxis
  · subst hk
    simp [reflectSite]
    ring
  · simp [reflectSite, hk]

/-! ## Configurations -/

/-- The reflected configuration: spatial links are read at the reflected site, time links are read one step below
the reflected site and inverted. -/
def reflectConfig (U : Configuration g l) : Configuration g l := fun e =>
  if e.2 = timeAxis then (U (reflectSite e.1 - timeStep l, timeAxis))⁻¹ else U (reflectSite e.1, e.2)

lemma reflectConfig_spatial (U : Configuration g l) (x : Site l) {i : Axis} (h : i ≠ timeAxis) :
    reflectConfig U (x, i) = U (reflectSite x, i) := by
  simp [reflectConfig, h]

lemma reflectConfig_time (U : Configuration g l) (x : Site l) :
    reflectConfig U (x, timeAxis) = (U (reflectSite x - timeStep l, timeAxis))⁻¹ := by
  simp [reflectConfig]

/-! ## Plaquettes -/

/-- A spatial plaquette of the reflected configuration is the plaquette at the reflected site. -/
lemma plaquette_reflect_spatial (U : Configuration g l) (x : Site l) {i j : Axis}
    (hi : i ≠ timeAxis) (hj : j ≠ timeAxis) :
    plaquette (reflectConfig U) x i j = plaquette U (reflectSite x) i j := by
  unfold plaquette
  rw [reflectConfig_spatial U x hi, reflectConfig_spatial U _ hj, reflectConfig_spatial U _ hi,
    reflectConfig_spatial U x hj, reflectSite_add_single_of_ne x hi, reflectSite_add_single_of_ne x hj]

/-- A plaquette with a time direction, in the reflected configuration, is a conjugate of the inverse of the
plaquette one step below the reflected site. -/
lemma plaquette_reflect_time (U : Configuration g l) (x : Site l) {i : Axis} (hi : i ≠ timeAxis) :
    plaquette (reflectConfig U) x i timeAxis
      = (U (reflectSite x - timeStep l, timeAxis))⁻¹
          * (plaquette U (reflectSite x - timeStep l) i timeAxis)⁻¹
          * U (reflectSite x - timeStep l, timeAxis) := by
  set y : Site l := reflectSite x - timeStep l with hy
  have h1 : reflectSite x = y + timeStep l := by rw [hy, sub_add_cancel]
  have h2 : reflectSite (x + Pi.single i 1) - timeStep l = y + Pi.single i 1 := by
    rw [reflectSite_add_single_of_ne x hi, hy]
    abel
  have h3 : reflectSite (x + timeStep l) = y := by rw [reflectSite_add_timeStep]
  unfold plaquette
  rw [reflectConfig_spatial U x hi, reflectConfig_time U (x + Pi.single i 1),
    reflectConfig_spatial U (x + timeStep l) hi, reflectConfig_time U x, h2, h3, h1]
  simp only [timeStep]
  group

/-! ## Traces -/

lemma trace_inv (h : g.image) : (h⁻¹).val.val.trace = conj (h.val.val.trace) := by
  have : (h⁻¹).val.val = (h.val.val).conjTranspose := rfl
  rw [this, Matrix.trace_conjTranspose]
  rfl

lemma re_trace_conj_inv (a h : g.image) :
    ((a⁻¹ * h⁻¹ * a).val.val.trace).re = (h.val.val.trace).re := by
  have h1 : a⁻¹ * h⁻¹ * a = a⁻¹ * h⁻¹ * (a⁻¹)⁻¹ := by rw [inv_inv]
  rw [h1, trace_conj, trace_inv, Complex.conj_re]

/-! ## The energy -/

/-- The plaquette that the reflection carries a given plaquette to. -/
def reflectPlaquette (p : Site l × Directions) : Site l × Directions :=
  if p.2.val.2 = timeAxis then (reflectSite p.1 - timeStep l, p.2) else (reflectSite p.1, p.2)

lemma reflectPlaquette_involutive : Function.Involutive (reflectPlaquette (l := l)) := by
  rintro ⟨x, d⟩
  by_cases h : d.val.2 = timeAxis
  · simp [reflectPlaquette, h, reflectSite_sub_timeStep, reflectSite_involutive x]
  · simp [reflectPlaquette, h, reflectSite_involutive x]

/-- The first direction of a plaquette is never the time direction, which is the last axis. -/
lemma Directions.fst_ne_time (d : Directions) : d.val.1 ≠ timeAxis :=
  ne_of_lt (lt_of_lt_of_le d.2 (Fin.le_last _))

/-- Term by term: the energy of a plaquette in the reflected configuration is the energy of the reflected
plaquette. -/
lemma re_trace_plaquette_reflect (U : Configuration g l) (p : Site l × Directions) :
    ((plaquette (reflectConfig U) p.1 p.2.val.1 p.2.val.2).val.val.trace).re
      = ((plaquette U (reflectPlaquette p).1 (reflectPlaquette p).2.val.1
          (reflectPlaquette p).2.val.2).val.val.trace).re := by
  obtain ⟨x, d⟩ := p
  have hi := Directions.fst_ne_time d
  by_cases h : d.val.2 = timeAxis
  · have hp : reflectPlaquette (x, d) = (reflectSite x - timeStep l, d) := by simp [reflectPlaquette, h]
    rw [hp]
    show ((plaquette (reflectConfig U) x d.val.1 d.val.2).val.val.trace).re
      = ((plaquette U (reflectSite x - timeStep l) d.val.1 d.val.2).val.val.trace).re
    rw [h, plaquette_reflect_time U x hi, re_trace_conj_inv]
  · have hp : reflectPlaquette (x, d) = (reflectSite x, d) := by simp [reflectPlaquette, h]
    rw [hp]
    show ((plaquette (reflectConfig U) x d.val.1 d.val.2).val.val.trace).re
      = ((plaquette U (reflectSite x) d.val.1 d.val.2).val.val.trace).re
    rw [plaquette_reflect_spatial U x hi h]

/-- **The Wilson energy is invariant under the time reflection.** -/
theorem wilsonEnergy_reflectConfig (U : Configuration g l) :
    wilsonEnergy (reflectConfig U) = wilsonEnergy U := by
  unfold wilsonEnergy
  have hterm : ∀ p : Site l × Directions,
      (1 - ((plaquette (reflectConfig U) p.1 p.2.val.1 p.2.val.2).val.val.trace).re
          / ((g.n + 1 : ℕ) : ℝ))
        = (fun q : Site l × Directions =>
            1 - ((plaquette U q.1 q.2.val.1 q.2.val.2).val.val.trace).re / ((g.n + 1 : ℕ) : ℝ))
          (reflectPlaquette p) := by
    intro p
    show _ = 1 - ((plaquette U (reflectPlaquette p).1 (reflectPlaquette p).2.val.1
      (reflectPlaquette p).2.val.2).val.val.trace).re / ((g.n + 1 : ℕ) : ℝ)
    rw [re_trace_plaquette_reflect U p]
  simp_rw [hterm]
  exact Equiv.sum_comp (reflectPlaquette_involutive (l := l)).toPerm
    (fun q : Site l × Directions =>
      1 - ((plaquette U q.1 q.2.val.1 q.2.val.2).val.val.trace).re / ((g.n + 1 : ℕ) : ℝ))

end YangMills
