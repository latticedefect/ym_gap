import Mathlib
import YMGap.SpecialUnitary

/-!
# The plaquette over `t` time steps: `t` flips of weight `letter⁴` (2026-11-16)

`YMGap/PlaquetteLetter.lean` proves that under one kinetic step (the temporal plaquettes of the Wilson weight, the
temporal gauge field integrated, no spatial plaquettes) the trace of a spatial plaquette is an eigenfunction with
eigenvalue `linkZ^{#links} · letter⁴`. This file applies the step `t` times.

Tom, 2026-11-16: "isn't it a flip, it's ħ". In the thesis (Chapter 11 §11.4.1, Chapter 10) one flip carries one
quantum of action, with amplitude `1/√q` and Born weight `1/q`. Here one time step of the plaquette is one such
step: its weight relative to the vacuum is `letter⁴`, and `t` steps give `letter^{4t}`.

## What is here

* `kinStep β F`: the kinetic step on functions of a slice, `(K F)(X) = ∫ kin(X, Y) F(Y) dY`.
  `kinStep_smul`, `kinStep_const`: it is linear and sends constants to constants.
* `plaq f`: the trace of the holonomy of the spatial plaquette `f`. `vacuumWeight`: `linkZ^{#links}`.
* `kin_vacuum`, `kinStep_one`: the constants are multiplied by the vacuum weight.
  `kinStep_plaq`: the plaquette by the vacuum weight times `letter⁴`.
* **`kinStep_iterate_plaq`**, `kinStep_iterate_one`, **`plaquette_decay`**: after `t` steps the plaquette is
  `letter^{4t}` times what the vacuum is, times itself:
  `(Kᵗ plaq)(X) = (Kᵗ 1)(X) · letter^{4t} · plaq(X)`. The rate does not depend on the size of the slice.
* **`plaquette_decay_flip`**: if `letter β ^ 4 = 1/q`, `t` steps give `q^{−t}`: the Born weight `1/q` per flip.
* `plaquette_decay_su`: the same for `SU(d)`, with no hypothesis on the representation.

## What is not here

* The spatial plaquettes. With a spatial coupling the plaquette is not an eigenfunction and `letter⁴` is the
  leading term of its decay; no bound on the correction is proved, and the volume-uniform clustering of
  `YMGap/TimeClustering.lean` keeps its own cruder rate.
* A coupling `β` with `letter β ^ 4 = 1/q`: `plaquette_decay_flip` is conditional on it. Nothing here shows that
  one exists or what it is (`letter` is not shown to be continuous or monotone).
* That one time step of the lattice *is* the thesis's flip. The statement is that both multiply by a fixed weight
  per step; the equation `letter⁴ = 1/q` is what would identify them.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.PlaquetteDecay

open MeasureTheory YM YM.Lattice YM.Slice
open YangMills.LatticeLetter YangMills.PlaquetteLetter YangMills.UnitaryCommutant YangMills.SpecialUnitary

variable (G : Gauge) {n : Side} (a : Axis)

/-- The kinetic step on functions of a slice. -/
def kinStep (β : ℝ) (F : Leaf G a n → ℂ) (X : Leaf G a n) : ℂ :=
  ∫ Y, kin G a β X Y * F Y ∂(trans n G a)

/-- The trace of the holonomy of a spatial plaquette. -/
def plaq (f : SmallFace a n) (X : Leaf G a n) : ℂ := (G.mat (smallLoop a X f)).trace

/-- The weight of the vacuum under one kinetic step: `linkZ` for every link of the slice. -/
def vacuumWeight (n : Side) (β : ℝ) : ℂ := (linkZ G β : ℂ) ^ Fintype.card (Tile a n)

/-- The kinetic step is linear. -/
lemma kinStep_smul (β : ℝ) (c : ℂ) (F : Leaf G a n → ℂ) :
    kinStep G a β (fun X => c * F X) = fun X => c * kinStep G a β F X := by
  funext X
  unfold kinStep
  have h : ∀ Y : Leaf G a n, kin G a β X Y * (c * F Y) = c * (kin G a β X Y * F Y) := fun Y => by ring
  simp_rw [h]
  exact integral_const_mul _ _

/-- The vacuum of the kinetic kernel: `∫ kin(X, Y) dY = linkZ^{#links}`. -/
theorem kin_vacuum (β : ℝ) (X : Leaf G a n) :
    ∫ Y, kin G a β X Y ∂(trans n G a) = vacuumWeight G a n β := by
  have hT : Continuous fun p : Leaf G a n × Thread G a n => transition a X p.1 p.2 := by
    unfold transition connect
    fun_prop
  have hc : Continuous fun p : Leaf G a n × Thread G a n =>
      (Real.exp (-β * transition a X p.1 p.2) : ℂ) :=
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul hT))
  have hi : Integrable (Function.uncurry fun (Y : Leaf G a n) (u : Thread G a n) =>
      (Real.exp (-β * transition a X Y u) : ℂ)) ((trans n G a).prod (threads n G a)) := by
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    exact hc
  unfold kin vacuumWeight
  rw [integral_integral_swap hi]
  simp_rw [kinetic_vacuum G a β X]
  simp

/-- The kinetic step sends a constant to a constant. -/
lemma kinStep_const (β : ℝ) (c : ℂ) :
    kinStep G a β (fun _ : Leaf G a n => c) = fun _ => vacuumWeight G a n β * c := by
  funext X
  unfold kinStep
  rw [integral_mul_const, kin_vacuum]

lemma kinStep_one (β : ℝ) :
    kinStep G a β (fun _ : Leaf G a n => (1 : ℂ)) = fun _ => vacuumWeight G a n β := by
  rw [kinStep_const]
  simp

/-- **One step**: the plaquette is multiplied by the vacuum weight times `letter⁴`. -/
theorem kinStep_plaq (hirr : ScalarCommutant G) {β : ℝ} (hβ : 0 ≤ β) (hn : 1 < n.val) (f : SmallFace a n) :
    kinStep G a β (plaq G a f) =
      fun X => (vacuumWeight G a n β * (letter G β : ℂ) ^ 4) * plaq G a f X := by
  funext X
  exact kin_plaquette G a hirr hβ hn X f

/-- **`t` steps**: the plaquette is multiplied by `(vacuum weight · letter⁴)ᵗ`. -/
theorem kinStep_iterate_plaq (hirr : ScalarCommutant G) {β : ℝ} (hβ : 0 ≤ β) (hn : 1 < n.val)
    (f : SmallFace a n) (t : ℕ) :
    (kinStep G a β)^[t] (plaq G a f) =
      fun X => (vacuumWeight G a n β * (letter G β : ℂ) ^ 4) ^ t * plaq G a f X := by
  induction t with
  | zero =>
    funext X
    simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, kinStep_smul, kinStep_plaq G a hirr hβ hn f]
    funext X
    ring

/-- `t` steps on the constants: the vacuum weight to the power `t`. -/
theorem kinStep_iterate_one (β : ℝ) (t : ℕ) :
    (kinStep G a β)^[t] (fun _ : Leaf G a n => (1 : ℂ)) = fun _ => vacuumWeight G a n β ^ t := by
  induction t with
  | zero =>
    funext X
    simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, kinStep_const]
    funext X
    ring

/-- **The plaquette over `t` time steps decays by exactly `letter^{4t}` relative to the vacuum**, in any volume:
`t` flips of weight `letter⁴` each. -/
theorem plaquette_decay (hirr : ScalarCommutant G) {β : ℝ} (hβ : 0 ≤ β) (hn : 1 < n.val)
    (f : SmallFace a n) (t : ℕ) (X : Leaf G a n) :
    (kinStep G a β)^[t] (plaq G a f) X =
      (kinStep G a β)^[t] (fun _ => (1 : ℂ)) X * (letter G β : ℂ) ^ (4 * t) * plaq G a f X := by
  rw [kinStep_iterate_plaq G a hirr hβ hn f t, kinStep_iterate_one G a β t, mul_pow, pow_mul]

/-- **At a coupling where `letter⁴ = 1/q`, `t` steps give `q^{−t}`**: the Born weight `1/q` per flip. -/
theorem plaquette_decay_flip (hirr : ScalarCommutant G) {β : ℝ} (hβ : 0 ≤ β) (hn : 1 < n.val)
    (f : SmallFace a n) (t : ℕ) (X : Leaf G a n) {q : ℝ} (hq : letter G β ^ 4 = q⁻¹) :
    (kinStep G a β)^[t] (plaq G a f) X =
      (kinStep G a β)^[t] (fun _ => (1 : ℂ)) X * ((q⁻¹ : ℝ) : ℂ) ^ t * plaq G a f X := by
  rw [plaquette_decay G a hirr hβ hn f t X, pow_mul]
  have h : (letter G β : ℂ) ^ 4 = ((q⁻¹ : ℝ) : ℂ) := by exact_mod_cast hq
  rw [h]

/-- **For `SU(d)`**, with no hypothesis on the representation. -/
theorem plaquette_decay_su (d : ℕ) {β : ℝ} (hβ : 0 ≤ β) (hn : 1 < n.val) (f : SmallFace a n) (t : ℕ)
    (X : Leaf (suGauge d) a n) :
    (kinStep (suGauge d) a β)^[t] (plaq (suGauge d) a f) X =
      (kinStep (suGauge d) a β)^[t] (fun _ => (1 : ℂ)) X * (letter (suGauge d) β : ℂ) ^ (4 * t) *
        plaq (suGauge d) a f X :=
  plaquette_decay (suGauge d) a (scalarCommutant_suGauge d) hβ hn f t X

end YangMills.PlaquetteDecay
