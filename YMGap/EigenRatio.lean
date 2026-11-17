import Mathlib
import YMGap.FirstEigenvalue

/-!
# The second eigenvalue against the first, relative to a positive eigenfunction (2026-11-17)

`YMGap/FirstEigenvalue.lean` compares the first two eigenvalues of the submission's kernel `heat` in units of the
kinetic vacuum, and the comparison fails at large volume because the first eigenvalue is far below that unit. This
file measures the second eigenvalue against the first directly.

For `β ≥ 0` every link weight lies in `[e^{−2β}, 1]`, so the kernel lies between `c · D⊗D` and `D⊗D`, with
`D = e^{−βV/2}` and `c = e^{−2β·#links}`. Let `Ω` be a positive continuous eigenfunction, `T Ω = λ Ω`. The remainder
`R = T − c · D⊗D` is a nonnegative symmetric kernel, and `R Ω ≤ (1 − c) λ Ω` pointwise, because
`λ Ω ≤ D ⟪D, Ω⟫`. The Schur test with the test function `Ω` then bounds the form of `R` by `(1 − c) λ`, and on the
functions orthogonal to `D` the forms of `T` and `R` agree.

## What is here

* `schur_form_le`: the Schur test on a compact space, for a continuous nonnegative kernel and a positive continuous
  test function with row and column bounds.
* `transition_le`, `kinR_le_one`, `kinR_ge`: `e^{−2β·#links} ≤ kin ≤ 1` for `β ≥ 0`.
* `heatR`, `heat_eq_ofReal`, `heatR_symm`, `heatR_le`, `remR`, `remR_nonneg`: the kernel as a real function, between
  `c · D⊗D` and `D⊗D`.
* **`heat_form_le_of_eigenfunction`**: for `β ≥ 0`, a positive continuous `Ω` with `transfer Ω = λ Ω`, and continuous
  `f` orthogonal to `D`: `Re ∬ f heat f ≤ (1 − e^{−2β·#links}) λ ∫ f²`.
* `eigenfunction_rayleigh`: `Re ∬ Ω heat Ω = λ ∫ Ω²`.
* **`heat_second_le_of_eigenfunction`** (min–max): any two continuous functions have a combination, with
  coefficients not both zero, on which the form is at most `(1 − e^{−2β·#links}) λ` times the square norm.

## What is not here

* The eigenfunction. The existence of a positive continuous `Ω` with `T Ω = λ Ω` is a hypothesis in this file. It
  is proved in `YMGap/PositiveEigenfunction.lean` (for any kernel with a Doeblin floor) and applied to the slice in
  `YMGap/FiniteVolumeGap.lean`, where the statements of this file appear with no hypothesis.
* A bound uniform in the volume. The constant `1 − e^{−2β·#links}` tends to 1 as the volume grows at fixed `β`.
  It is a gap at every `β ≥ 0` in every finite volume, relative to the true first eigenvalue.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.EigenRatio

open MeasureTheory YM YM.Lattice YM.Slice Function
open YangMills.LatticeLetter YangMills.PlaquetteLetter YangMills.PlaquetteDecay YangMills.LetterFlip
open YangMills.SliceTensor YangMills.SliceGaussLaw YangMills.KineticSlice YangMills.FirstEigenvalue

/-! ## The Schur test with a positive test function -/

section Schur

variable {S : Type*} [TopologicalSpace S] [CompactSpace S] [MeasurableSpace S] [OpensMeasurableSpace S]
  [OpensMeasurableSpace (S × S)] (ν : Measure S) [IsFiniteMeasure ν]

lemma continuous_pair_right {Φ : S × S → ℝ} (hΦ : Continuous Φ) (x : S) :
    Continuous fun y : S => Φ (x, y) :=
  Continuous.comp (g := Φ) (f := fun y : S => (x, y)) hΦ (by fun_prop)

lemma continuous_pair_left {Φ : S × S → ℝ} (hΦ : Continuous Φ) (y : S) :
    Continuous fun x : S => Φ (x, y) :=
  Continuous.comp (g := Φ) (f := fun x : S => (x, y)) hΦ (by fun_prop)

/-- **The Schur test.** A continuous nonnegative kernel `r` with a positive continuous test function `Ω` such that
`∫ r(x, y) Ω(y) dy ≤ μ Ω(x)` and `∫ r(x, y) Ω(x) dx ≤ μ Ω(y)` has form at most `μ ∫ f²`. -/
theorem schur_form_le {r : S × S → ℝ} (hr : Continuous r) (hr0 : ∀ p, 0 ≤ r p) {Ω : S → ℝ}
    (hΩ : Continuous Ω) (hpos : ∀ x, 0 < Ω x) {μ : ℝ}
    (hrow : ∀ x, ∫ y, r (x, y) * Ω y ∂ν ≤ μ * Ω x)
    (hcol : ∀ y, ∫ x, r (x, y) * Ω x ∂ν ≤ μ * Ω y) {f : S → ℝ} (hf : Continuous f) :
    ∫ p, f p.1 * r p * f p.2 ∂(ν.prod ν) ≤ μ * ∫ x, f x ^ 2 ∂ν := by
  have cf1 : Continuous fun p : S × S => f p.1 := hf.comp continuous_fst
  have cf2 : Continuous fun p : S × S => f p.2 := hf.comp continuous_snd
  have cΩ1 : Continuous fun p : S × S => Ω p.1 := hΩ.comp continuous_fst
  have cΩ2 : Continuous fun p : S × S => Ω p.2 := hΩ.comp continuous_snd
  have cq1 : Continuous fun p : S × S => f p.1 ^ 2 / Ω p.1 :=
    (cf1.pow 2).div cΩ1 fun p => (hpos p.1).ne'
  have cq2 : Continuous fun p : S × S => f p.2 ^ 2 / Ω p.2 :=
    (cf2.pow 2).div cΩ2 fun p => (hpos p.2).ne'
  have cA : Continuous fun p : S × S => 1 / 2 * (r p * Ω p.2) * (f p.1 ^ 2 / Ω p.1) :=
    (continuous_const.mul (hr.mul cΩ2)).mul cq1
  have cB : Continuous fun p : S × S => 1 / 2 * (r p * Ω p.1) * (f p.2 ^ 2 / Ω p.2) :=
    (continuous_const.mul (hr.mul cΩ1)).mul cq2
  have cF : Continuous fun p : S × S => f p.1 * r p * f p.2 := (cf1.mul hr).mul cf2
  have cf2' : Continuous fun x : S => 1 / 2 * μ * f x ^ 2 := continuous_const.mul (hf.pow 2)
  have iA := integrable_compact (ν.prod ν) cA
  have iB := integrable_compact (ν.prod ν) cB
  -- the pointwise inequality
  have hpt : ∀ p : S × S, f p.1 * r p * f p.2 ≤
      1 / 2 * (r p * Ω p.2) * (f p.1 ^ 2 / Ω p.1) + 1 / 2 * (r p * Ω p.1) * (f p.2 ^ 2 / Ω p.2) := by
    intro p
    have hs := hpos p.1
    have ht := hpos p.2
    have key : 2 * f p.1 * f p.2 ≤ f p.1 ^ 2 * Ω p.2 / Ω p.1 + f p.2 ^ 2 * Ω p.1 / Ω p.2 := by
      rw [div_add_div _ _ hs.ne' ht.ne', le_div_iff₀ (mul_pos hs ht)]
      nlinarith [sq_nonneg (f p.1 * Ω p.2 - f p.2 * Ω p.1)]
    have h1 := mul_le_mul_of_nonneg_left key (hr0 p)
    calc f p.1 * r p * f p.2 = r p * (2 * f p.1 * f p.2) / 2 := by ring
      _ ≤ r p * (f p.1 ^ 2 * Ω p.2 / Ω p.1 + f p.2 ^ 2 * Ω p.1 / Ω p.2) / 2 := by linarith
      _ = _ := by ring
  -- the first half, by the row bound
  have hA : ∫ p, 1 / 2 * (r p * Ω p.2) * (f p.1 ^ 2 / Ω p.1) ∂(ν.prod ν) ≤
      1 / 2 * (μ * ∫ x, f x ^ 2 ∂ν) := by
    have e : ∫ p, 1 / 2 * (r p * Ω p.2) * (f p.1 ^ 2 / Ω p.1) ∂(ν.prod ν) =
        ∫ x, ∫ y, 1 / 2 * (r (x, y) * Ω y) * (f x ^ 2 / Ω x) ∂ν ∂ν := integral_prod _ iA
    have i1 : Integrable (fun x => ∫ y, 1 / 2 * (r (x, y) * Ω y) * (f x ^ 2 / Ω x) ∂ν) ν :=
      iA.integral_prod_left
    have hx : ∀ x, ∫ y, 1 / 2 * (r (x, y) * Ω y) * (f x ^ 2 / Ω x) ∂ν ≤ 1 / 2 * μ * f x ^ 2 := by
      intro x
      have e1 : (fun y => 1 / 2 * (r (x, y) * Ω y) * (f x ^ 2 / Ω x)) =
          fun y => (1 / 2 * (f x ^ 2 / Ω x)) * (r (x, y) * Ω y) := by
        funext y
        ring
      rw [e1, integral_const_mul]
      have h0 : 0 ≤ 1 / 2 * (f x ^ 2 / Ω x) := by
        have := div_nonneg (sq_nonneg (f x)) (hpos x).le
        linarith
      have h2 := mul_le_mul_of_nonneg_left (hrow x) h0
      have e2 : 1 / 2 * (f x ^ 2 / Ω x) * (μ * Ω x) = 1 / 2 * μ * f x ^ 2 := by
        field_simp [(hpos x).ne']
      linarith
    rw [e]
    calc ∫ x, ∫ y, 1 / 2 * (r (x, y) * Ω y) * (f x ^ 2 / Ω x) ∂ν ∂ν
        ≤ ∫ x, 1 / 2 * μ * f x ^ 2 ∂ν := integral_mono i1 (integrable_compact ν cf2') hx
      _ = 1 / 2 * (μ * ∫ x, f x ^ 2 ∂ν) := by
          rw [integral_const_mul]
          ring
  -- the second half, by the column bound
  have hB : ∫ p, 1 / 2 * (r p * Ω p.1) * (f p.2 ^ 2 / Ω p.2) ∂(ν.prod ν) ≤
      1 / 2 * (μ * ∫ x, f x ^ 2 ∂ν) := by
    have e : ∫ p, 1 / 2 * (r p * Ω p.1) * (f p.2 ^ 2 / Ω p.2) ∂(ν.prod ν) =
        ∫ y, ∫ x, 1 / 2 * (r (x, y) * Ω x) * (f y ^ 2 / Ω y) ∂ν ∂ν := integral_prod_symm _ iB
    have i1 : Integrable (fun y => ∫ x, 1 / 2 * (r (x, y) * Ω x) * (f y ^ 2 / Ω y) ∂ν) ν :=
      iB.integral_prod_right
    have hy : ∀ y, ∫ x, 1 / 2 * (r (x, y) * Ω x) * (f y ^ 2 / Ω y) ∂ν ≤ 1 / 2 * μ * f y ^ 2 := by
      intro y
      have e1 : (fun x => 1 / 2 * (r (x, y) * Ω x) * (f y ^ 2 / Ω y)) =
          fun x => (1 / 2 * (f y ^ 2 / Ω y)) * (r (x, y) * Ω x) := by
        funext x
        ring
      rw [e1, integral_const_mul]
      have h0 : 0 ≤ 1 / 2 * (f y ^ 2 / Ω y) := by
        have := div_nonneg (sq_nonneg (f y)) (hpos y).le
        linarith
      have h2 := mul_le_mul_of_nonneg_left (hcol y) h0
      have e2 : 1 / 2 * (f y ^ 2 / Ω y) * (μ * Ω y) = 1 / 2 * μ * f y ^ 2 := by
        field_simp [(hpos y).ne']
      linarith
    rw [e]
    calc ∫ y, ∫ x, 1 / 2 * (r (x, y) * Ω x) * (f y ^ 2 / Ω y) ∂ν ∂ν
        ≤ ∫ y, 1 / 2 * μ * f y ^ 2 ∂ν := integral_mono i1 (integrable_compact ν cf2') hy
      _ = 1 / 2 * (μ * ∫ x, f x ^ 2 ∂ν) := by
          rw [integral_const_mul]
          ring
  have hsum := integral_mono (integrable_compact (ν.prod ν) cF) (iA.add iB) hpt
  rw [integral_add' iA iB] at hsum
  linarith

end Schur

variable (G : Gauge) {n : Side} (a : Axis)

/-! ## The kernel between `c · D⊗D` and `D⊗D` -/

lemma transition_nonneg (X Y : Leaf G a n) (u : Thread G a n) : 0 ≤ transition a X Y u :=
  Finset.sum_nonneg fun _ _ => (G.price_range _).1

lemma transition_le (X Y : Leaf G a n) (u : Thread G a n) :
    transition a X Y u ≤ 2 * Fintype.card (Tile a n) := by
  unfold transition
  have h := Finset.sum_le_card_nsmul (Finset.univ : Finset (Tile a n))
    (fun v => G.price (connect a X Y u v)) 2 fun v _ => (G.price_range _).2
  rw [Finset.card_univ, nsmul_eq_mul] at h
  linarith

lemma integrable_exp_transition (β : ℝ) (X Y : Leaf G a n) :
    Integrable (fun u : Thread G a n => Real.exp (-β * transition a X Y u)) (threads n G a) := by
  have h1 : Continuous fun u : Thread G a n => transition a X Y u :=
    Continuous.comp (g := fun q : (Leaf G a n × Leaf G a n) × Thread G a n =>
        transition a q.1.1 q.1.2 q.2)
      (f := fun u : Thread G a n => ((X, Y), u)) (continuous_transition G a) (by fun_prop)
  exact integrable_compact _ (Real.continuous_exp.comp (continuous_const.mul h1))

/-- The kinetic kernel is at most one. -/
lemma kinR_le_one {β : ℝ} (hβ : 0 ≤ β) (X Y : Leaf G a n) : kinR G a β X Y ≤ 1 := by
  unfold kinR
  have h := integral_mono (integrable_exp_transition G a β X Y) (integrable_const (1 : ℝ)) fun u => by
    show Real.exp (-β * transition a X Y u) ≤ 1
    rw [Real.exp_le_one_iff]
    nlinarith [mul_nonneg hβ (transition_nonneg G a X Y u)]
  rw [integral_const] at h
  simpa [probReal_univ] using h

/-- **The floor of the kinetic kernel**: `e^{−2β·#links}`. -/
lemma kinR_ge {β : ℝ} (hβ : 0 ≤ β) (X Y : Leaf G a n) :
    Real.exp (-(2 * β * Fintype.card (Tile a n))) ≤ kinR G a β X Y := by
  unfold kinR
  have h := integral_mono (integrable_const (Real.exp (-(2 * β * Fintype.card (Tile a n)))))
    (integrable_exp_transition G a β X Y) fun u => by
      show Real.exp (-(2 * β * Fintype.card (Tile a n))) ≤ Real.exp (-β * transition a X Y u)
      rw [Real.exp_le_exp]
      nlinarith [mul_le_mul_of_nonneg_left (transition_le G a X Y u) hβ]
  rw [integral_const] at h
  simpa [probReal_univ] using h

/-- The submission's kernel as a real number: `D · kin · D`. -/
def heatR (β : ℝ) (X Y : Leaf G a n) : ℝ := evenPart a β X * kinR G a β X Y * evenPart a β Y

lemma heat_eq_ofReal (β : ℝ) (X Y : Leaf G a n) : heat a β X Y = ((heatR G a β X Y : ℝ) : ℂ) := by
  rw [heat_eq_evenPart_mul_kin, kin_eq_ofReal]
  unfold heatR
  push_cast
  ring

lemma heatR_symm (β : ℝ) (X Y : Leaf G a n) : heatR G a β Y X = heatR G a β X Y := by
  have h := heat_symm (G := G) a β X Y
  rw [heat_eq_ofReal, heat_eq_ofReal] at h
  exact Complex.ofReal_injective h

lemma continuous_heatR (β : ℝ) :
    Continuous fun p : Leaf G a n × Leaf G a n => heatR G a β p.1 p.2 := by
  unfold heatR
  exact (((continuous_evenPart G a β).comp continuous_fst).mul (continuous_kinR G a β)).mul
    ((continuous_evenPart G a β).comp continuous_snd)

lemma heatR_le {β : ℝ} (hβ : 0 ≤ β) (X Y : Leaf G a n) :
    heatR G a β X Y ≤ evenPart a β X * evenPart a β Y := by
  unfold heatR
  have h1 := kinR_le_one G a hβ X Y
  have hX := (evenPart_pos G a β X).le
  have hY := (evenPart_pos G a β Y).le
  nlinarith [mul_nonneg hX hY]

/-- The remainder of the kernel above its floor. -/
def remR (β : ℝ) (X Y : Leaf G a n) : ℝ :=
  heatR G a β X Y - Real.exp (-(2 * β * Fintype.card (Tile a n))) * (evenPart a β X * evenPart a β Y)

lemma remR_nonneg {β : ℝ} (hβ : 0 ≤ β) (X Y : Leaf G a n) : 0 ≤ remR G a β X Y := by
  unfold remR heatR
  have h1 := kinR_ge G a hβ X Y
  have hX := (evenPart_pos G a β X).le
  have hY := (evenPart_pos G a β Y).le
  nlinarith [mul_nonneg (mul_nonneg hX hY) (sub_nonneg.mpr h1)]

lemma remR_symm (β : ℝ) (X Y : Leaf G a n) : remR G a β Y X = remR G a β X Y := by
  unfold remR
  rw [heatR_symm, mul_comm (evenPart a β Y)]

lemma continuous_remR (β : ℝ) :
    Continuous fun p : Leaf G a n × Leaf G a n => remR G a β p.1 p.2 := by
  unfold remR
  exact (continuous_heatR G a β).sub (continuous_const.mul
    (((continuous_evenPart G a β).comp continuous_fst).mul
      ((continuous_evenPart G a β).comp continuous_snd)))

/-! ## The form and the transfer operator in real terms -/

lemma re_form_eq (β : ℝ) {f : Leaf G a n → ℝ} (hf : Continuous f) :
    (∫ X, ∫ Y, (f X : ℂ) * heat a β X Y * (f Y : ℂ) ∂(trans n G a) ∂(trans n G a)).re =
      ∫ p, f p.1 * heatR G a β p.1 p.2 * f p.2 ∂((trans n G a).prod (trans n G a)) := by
  have e : ∀ X Y : Leaf G a n, (f X : ℂ) * heat a β X Y * (f Y : ℂ) =
      ((f X * heatR G a β X Y * f Y : ℝ) : ℂ) := by
    intro X Y
    rw [heat_eq_ofReal]
    push_cast
    ring
  have e3 : ∀ X : Leaf G a n, ∫ Y, (f X : ℂ) * heat a β X Y * (f Y : ℂ) ∂(trans n G a) =
      ((∫ Y, f X * heatR G a β X Y * f Y ∂(trans n G a) : ℝ) : ℂ) := by
    intro X
    simp_rw [e]
    exact integral_ofReal
  simp_rw [e3]
  have e4 : ∫ X, ((∫ Y, f X * heatR G a β X Y * f Y ∂(trans n G a) : ℝ) : ℂ) ∂(trans n G a) =
      ((∫ X, ∫ Y, f X * heatR G a β X Y * f Y ∂(trans n G a) ∂(trans n G a) : ℝ) : ℂ) :=
    integral_ofReal
  rw [e4, Complex.ofReal_re]
  have hc : Continuous fun p : Leaf G a n × Leaf G a n => f p.1 * heatR G a β p.1 p.2 * f p.2 :=
    ((hf.comp continuous_fst).mul (continuous_heatR G a β)).mul (hf.comp continuous_snd)
  exact (integral_prod _ (integrable_compact _ hc)).symm

lemma transfer_ofReal (β : ℝ) (g : Leaf G a n → ℝ) (X : Leaf G a n) :
    transfer a β (fun Y => (g Y : ℂ)) X = ((∫ Y, heatR G a β X Y * g Y ∂(trans n G a) : ℝ) : ℂ) := by
  unfold transfer
  have e : ∀ Y : Leaf G a n, heat a β X Y * (g Y : ℂ) = ((heatR G a β X Y * g Y : ℝ) : ℂ) := by
    intro Y
    rw [heat_eq_ofReal]
    push_cast
    ring
  simp_rw [e]
  exact integral_ofReal

/-! ## The ratio -/

/-- **The second eigenvalue against the first.** Let `β ≥ 0` and let `Ω` be a positive continuous eigenfunction of
the transfer operator, `transfer Ω = λ Ω`. Then on every continuous `f` orthogonal to the half weight the form of the
kernel is at most `(1 − e^{−2β·#links}) λ ∫ f²`. -/
theorem heat_form_le_of_eigenfunction {β : ℝ} (hβ : 0 ≤ β) {Ω : Leaf G a n → ℝ} (hΩc : Continuous Ω)
    (hΩpos : ∀ X, 0 < Ω X) {lam : ℝ}
    (hΩ : ∀ X, transfer a β (fun Y => (Ω Y : ℂ)) X = ((lam * Ω X : ℝ) : ℂ))
    (f : Leaf G a n → ℝ) (hf : Continuous f)
    (h0 : ∫ X, evenPart a β X * f X ∂(trans n G a) = 0) :
    (∫ X, ∫ Y, (f X : ℂ) * heat a β X Y * (f Y : ℂ) ∂(trans n G a) ∂(trans n G a)).re ≤
      (1 - Real.exp (-(2 * β * Fintype.card (Tile a n)))) * lam * ∫ X, f X ^ 2 ∂(trans n G a) := by
  set c : ℝ := Real.exp (-(2 * β * Fintype.card (Tile a n))) with hc
  have hc0 : 0 ≤ c := (Real.exp_pos _).le
  have hD := continuous_evenPart G (n := n) a β
  have cH := continuous_heatR G (n := n) a β
  have cR := continuous_remR G (n := n) a β
  -- the eigenfunction equation in real terms
  have hrow : ∀ X : Leaf G a n, ∫ Y, heatR G a β X Y * Ω Y ∂(trans n G a) = lam * Ω X := by
    intro X
    have h := hΩ X
    rw [transfer_ofReal] at h
    exact Complex.ofReal_injective h
  have iDΩ : Integrable (fun Y : Leaf G a n => evenPart a β Y * Ω Y) (trans n G a) :=
    integrable_compact _ (hD.mul hΩc)
  -- the remainder applied to the eigenfunction
  have hRrow : ∀ X : Leaf G a n, ∫ Y, remR G a β X Y * Ω Y ∂(trans n G a) ≤ (1 - c) * lam * Ω X := by
    intro X
    have cHX : Continuous fun Y : Leaf G a n => heatR G a β X Y * Ω Y :=
      (continuous_pair_right cH X).mul hΩc
    have iH : Integrable (fun Y : Leaf G a n => heatR G a β X Y * Ω Y) (trans n G a) :=
      integrable_compact _ cHX
    have e1 : (fun Y : Leaf G a n => remR G a β X Y * Ω Y) =
        fun Y => heatR G a β X Y * Ω Y - (c * evenPart a β X) * (evenPart a β Y * Ω Y) := by
      funext Y
      unfold remR
      ring
    rw [e1, integral_sub iH (iDΩ.const_mul _), integral_const_mul, hrow X]
    -- `λ Ω ≤ D ⟪D, Ω⟫`
    have hup : lam * Ω X ≤ evenPart a β X * ∫ Y, evenPart a β Y * Ω Y ∂(trans n G a) := by
      rw [← hrow X, ← integral_const_mul]
      refine integral_mono iH (iDΩ.const_mul _) fun Y => ?_
      show heatR G a β X Y * Ω Y ≤ evenPart a β X * (evenPart a β Y * Ω Y)
      have h1 := mul_le_mul_of_nonneg_right (heatR_le G a hβ X Y) (hΩpos Y).le
      linarith
    have h2 := mul_le_mul_of_nonneg_left hup hc0
    linarith
  have hRcol : ∀ Y : Leaf G a n, ∫ X, remR G a β X Y * Ω X ∂(trans n G a) ≤ (1 - c) * lam * Ω Y := by
    intro Y
    have e : (fun X : Leaf G a n => remR G a β X Y * Ω X) = fun X => remR G a β Y X * Ω X := by
      funext X
      rw [← remR_symm G a β X Y]
    rw [e]
    exact hRrow Y
  -- the form of the kernel is the form of the remainder on functions orthogonal to the half weight
  have cF : Continuous fun p : Leaf G a n × Leaf G a n => f p.1 * remR G a β p.1 p.2 * f p.2 :=
    ((hf.comp continuous_fst).mul cR).mul (hf.comp continuous_snd)
  have cZ : Continuous fun p : Leaf G a n × Leaf G a n =>
      f p.1 * (c * (evenPart a β p.1 * evenPart a β p.2)) * f p.2 :=
    ((hf.comp continuous_fst).mul (continuous_const.mul
      ((hD.comp continuous_fst).mul (hD.comp continuous_snd)))).mul (hf.comp continuous_snd)
  have hZ : ∫ p, f p.1 * (c * (evenPart a β p.1 * evenPart a β p.2)) * f p.2
      ∂((trans n G a).prod (trans n G a)) = 0 := by
    have e : ∫ p, f p.1 * (c * (evenPart a β p.1 * evenPart a β p.2)) * f p.2
        ∂((trans n G a).prod (trans n G a)) =
        ∫ X, ∫ Y, f X * (c * (evenPart a β X * evenPart a β Y)) * f Y ∂(trans n G a) ∂(trans n G a) :=
      integral_prod _ (integrable_compact _ cZ)
    have hz : ∀ X : Leaf G a n,
        ∫ Y, f X * (c * (evenPart a β X * evenPart a β Y)) * f Y ∂(trans n G a) = 0 := by
      intro X
      have e1 : (fun Y : Leaf G a n => f X * (c * (evenPart a β X * evenPart a β Y)) * f Y) =
          fun Y => (c * (f X * evenPart a β X)) * (evenPart a β Y * f Y) := by
        funext Y
        ring
      rw [e1, integral_const_mul, h0, mul_zero]
    rw [e]
    simp_rw [hz]
    simp
  have hsplit : ∫ p, f p.1 * heatR G a β p.1 p.2 * f p.2 ∂((trans n G a).prod (trans n G a)) =
      ∫ p, f p.1 * remR G a β p.1 p.2 * f p.2 ∂((trans n G a).prod (trans n G a)) := by
    have e : (fun p : Leaf G a n × Leaf G a n => f p.1 * heatR G a β p.1 p.2 * f p.2) =
        fun p => f p.1 * remR G a β p.1 p.2 * f p.2 +
          f p.1 * (c * (evenPart a β p.1 * evenPart a β p.2)) * f p.2 := by
      funext p
      unfold remR
      ring
    rw [e, integral_add (integrable_compact _ cF) (integrable_compact _ cZ), hZ, add_zero]
  rw [re_form_eq G a β hf, hsplit]
  exact schur_form_le (trans n G a) (r := fun p => remR G a β p.1 p.2) cR
    (fun p => remR_nonneg G a hβ p.1 p.2) hΩc hΩpos hRrow hRcol hf

/-- The form at the eigenfunction is `λ` times its square norm. -/
theorem eigenfunction_rayleigh (β : ℝ) {Ω : Leaf G a n → ℝ} (hΩc : Continuous Ω) {lam : ℝ}
    (hΩ : ∀ X, transfer a β (fun Y => (Ω Y : ℂ)) X = ((lam * Ω X : ℝ) : ℂ)) :
    (∫ X, ∫ Y, (Ω X : ℂ) * heat a β X Y * (Ω Y : ℂ) ∂(trans n G a) ∂(trans n G a)).re =
      lam * ∫ X, Ω X ^ 2 ∂(trans n G a) := by
  have hrow : ∀ X : Leaf G a n, ∫ Y, heatR G a β X Y * Ω Y ∂(trans n G a) = lam * Ω X := by
    intro X
    have h := hΩ X
    rw [transfer_ofReal] at h
    exact Complex.ofReal_injective h
  have cH := continuous_heatR G (n := n) a β
  have hc : Continuous fun p : Leaf G a n × Leaf G a n => Ω p.1 * heatR G a β p.1 p.2 * Ω p.2 :=
    ((hΩc.comp continuous_fst).mul cH).mul (hΩc.comp continuous_snd)
  have e : ∫ p, Ω p.1 * heatR G a β p.1 p.2 * Ω p.2 ∂((trans n G a).prod (trans n G a)) =
      ∫ X, ∫ Y, Ω X * heatR G a β X Y * Ω Y ∂(trans n G a) ∂(trans n G a) :=
    integral_prod _ (integrable_compact _ hc)
  have hx : ∀ X : Leaf G a n, ∫ Y, Ω X * heatR G a β X Y * Ω Y ∂(trans n G a) = lam * Ω X ^ 2 := by
    intro X
    have e1 : (fun Y : Leaf G a n => Ω X * heatR G a β X Y * Ω Y) =
        fun Y => Ω X * (heatR G a β X Y * Ω Y) := by
      funext Y
      ring
    rw [e1, integral_const_mul, hrow X]
    ring
  rw [re_form_eq G a β hΩc, e]
  simp_rw [hx]
  rw [integral_const_mul]

/-- **The second eigenvalue against the first, in min–max form.** Any two continuous functions have a combination,
with coefficients not both zero, on which the form of the kernel is at most `(1 − e^{−2β·#links}) λ` times the
square norm, while at `Ω` the form is `λ` times the square norm (`eigenfunction_rayleigh`). -/
theorem heat_second_le_of_eigenfunction {β : ℝ} (hβ : 0 ≤ β) {Ω : Leaf G a n → ℝ} (hΩc : Continuous Ω)
    (hΩpos : ∀ X, 0 < Ω X) {lam : ℝ}
    (hΩ : ∀ X, transfer a β (fun Y => (Ω Y : ℂ)) X = ((lam * Ω X : ℝ) : ℂ))
    (f₁ f₂ : Leaf G a n → ℝ) (h₁ : Continuous f₁) (h₂ : Continuous f₂) :
    ∃ c₁ c₂ : ℝ, (c₁ ≠ 0 ∨ c₂ ≠ 0) ∧
      (∫ X, ∫ Y, ((c₁ * f₁ X + c₂ * f₂ X : ℝ) : ℂ) * heat a β X Y * ((c₁ * f₁ Y + c₂ * f₂ Y : ℝ) : ℂ)
          ∂(trans n G a) ∂(trans n G a)).re ≤
        (1 - Real.exp (-(2 * β * Fintype.card (Tile a n)))) * lam *
          ∫ X, (c₁ * f₁ X + c₂ * f₂ X) ^ 2 ∂(trans n G a) := by
  have hD := continuous_evenPart G (n := n) a β
  have i1 : Integrable (fun X : Leaf G a n => evenPart a β X * f₁ X) (trans n G a) :=
    integrable_compact _ (hD.mul h₁)
  have i2 : Integrable (fun X : Leaf G a n => evenPart a β X * f₂ X) (trans n G a) :=
    integrable_compact _ (hD.mul h₂)
  have key : ∀ c₁ c₂ : ℝ, ∫ X, evenPart a β X * (c₁ * f₁ X + c₂ * f₂ X) ∂(trans n G a) =
      c₁ * ∫ X, evenPart a β X * f₁ X ∂(trans n G a) +
        c₂ * ∫ X, evenPart a β X * f₂ X ∂(trans n G a) := by
    intro c₁ c₂
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (i1.const_mul c₁) (i2.const_mul c₂)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun X => ?_)
    show evenPart a β X * (c₁ * f₁ X + c₂ * f₂ X) =
      c₁ * (evenPart a β X * f₁ X) + c₂ * (evenPart a β X * f₂ X)
    ring
  have hcont : ∀ c₁ c₂ : ℝ, Continuous fun X : Leaf G a n => c₁ * f₁ X + c₂ * f₂ X := fun c₁ c₂ =>
    (continuous_const.mul h₁).add (continuous_const.mul h₂)
  by_cases h : ∫ X, evenPart a β X * f₁ X ∂(trans n G a) = 0 ∧
      ∫ X, evenPart a β X * f₂ X ∂(trans n G a) = 0
  · refine ⟨1, 0, Or.inl one_ne_zero,
      heat_form_le_of_eigenfunction G a hβ hΩc hΩpos hΩ (fun X => 1 * f₁ X + 0 * f₂ X) (hcont 1 0) ?_⟩
    rw [key, h.1, h.2]
    ring
  · refine ⟨∫ X, evenPart a β X * f₂ X ∂(trans n G a), -∫ X, evenPart a β X * f₁ X ∂(trans n G a), ?_,
      heat_form_le_of_eigenfunction G a hβ hΩc hΩpos hΩ _ (hcont _ _) ?_⟩
    · by_contra hh
      push Not at hh
      exact h ⟨neg_eq_zero.mp hh.2, hh.1⟩
    · rw [key]
      ring

end YangMills.EigenRatio
