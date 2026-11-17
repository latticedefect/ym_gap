import Mathlib
import YMGap.HorizonFlip
import YMGap.PlaquetteDecay
import YMGap.LetterCoupling
import YMGap.TraceDoubling
import YM.Slice.Positive

/-!
# The letter as a flip, the letter through the potential, and the defect of a scale-invariant theory (2026-11-16)

Carried from the thesis (Chapter 14 §14.4.3, addenda of 2026-11-16; Chapter 4 §4.6.2 part 7; thesis Lean
`thesis_final/lean/Framework/Substrate/SpinlessBootstrap.lean`; receipt
`thesis_final/05_brandt_hamiltonian/sage/spinless_bootstrap_btz_2026_11_16.sage`, block (14)). Three things, each
attached to an object this project already has.

## What is here

* **The letter is a flip fraction.** `flipFraction G β = (1 − letter G β)/2`, half the mean price of a link. It lies
  in `[0, 1]` (`flipFraction_mem`), the letter is `1 − 2·flipFraction` (`letter_eq_flip`), and the letter is the
  scale of `HorizonFlip.flipAt` about the mass (`letter_scales_flipAt`): the one-link eigenvalue of the kinetic step
  is the partial flip of the horizon, a fraction `⟨price⟩/2` of the way. The half flip is `letter = 0`
  (`letter_eq_zero_iff_half`), which for `SU(d)` is the coupling `β = 0` (`flipFraction_zero_su`); the flip fraction
  does not increase with the coupling (`flipFraction_anti`); and the letter decays exactly when the flip is partial
  (`abs_letter_lt_one_iff`).
  **`plaquette_decay_flip_fraction`**: `PlaquetteDecay.plaquette_decay` written with the flip fraction, a plaquette
  over `t` steps is `(1 − 2 t₀)^{4t}` relative to the vacuum. `plaquette_weight_lt_one`: the weight per step is
  below one when the flip is partial.
* **The letter through the potential** (`letter_through_potential`). For `T = D K D` with `K` between the projection
  on a vector `e` and that projection plus `ℓ` times the rest, and `D` a symmetric contraction (the multiplication by
  `e^{−V/2}`, `V ≥ 0`): on every `f` with `D f ⟂ e` the form of `T` is at most `ℓ ‖f‖²`, and on `e` it is at least
  `⟪D e, e⟫²`. The second eigenvalue of the transfer step is bounded by the letter for every potential and volume.
* **The doubling defect of a scale-invariant theory** (`delta_scale_invariant`, `delta_not_small`). If
  `L (2n) (2w) = L n w` then `TraceDoubling.Δ L n w = 3 L n w`; so where `L n w ≥ c > 0` the defect is at least
  `3c`, and the input `Δ ≤ 2⁻¹⁰` of the doubling criterion fails as soon as `L n w > 2⁻¹⁰/3`.
* **The gap as a distance from extremality** (`gap_is_extremality`): for the Kerr black hole of the rung of `q`,
  `M = (q+1)/4`, `a = √q/2`, the gap `(√q − 1)²` is `4(M − a)`.

* **The submission's kernel is `D K D`** (`heat_eq_evenPart_mul_kin`): `YM.Slice.heat β X Y` is the half weight
  `e^{−βV(X)/2}`, the kinetic kernel `PlaquetteLetter.kin`, and the half weight at `Y`; the half weight is positive and
  at most one (`evenPart_pos`, `evenPart_le_one`). **`heat_dressed_plaquette`**: the real kernel sends the dressed
  plaquette `e^{βV/2}·tr` to `letter⁴` times the vacuum's weight times `e^{−βV/2}·tr`, at equal couplings, in any
  volume: `T (D⁻¹ p) = letter⁴ Z · D p`.
  `heat_form_eq_kin_form`: the form of the real kernel on `f`, `g` is the kinetic form on the dressed `D f`, `D g`.
  `KineticContraction β ℓ` (a hypothesis: the kinetic kernel contracts mean-zero functions by `ℓ`) and
  **`heat_form_le_of_kineticContraction`**: then the real kernel's form on every `f` with `D f` of mean zero is at
  most `ℓ` times the vacuum's weight times `‖D f‖²`.
* **Real and imaginary angles** (`flip_fraction_real_angle`, `letter_imaginary_angle`): a letter `cos θ` has flip
  fraction `sin²(θ/2)`, a real angle of the link; over `t` time steps `letter^{4t} = e^{−4ty}` with the rapidity
  `y = −log letter`, an imaginary angle of the time step.

## What is not here

* `KineticContraction` is not proved. It is the kinetic step's contraction on the whole complement of the constants
  (the letters of every representation, tensorised over the links); this project has the letters of matrix entries
  of one link and of a plaquette only. With it, `heat_form_le_of_kineticContraction` is the concrete form of
  `letter_through_potential` for `YM.Slice.heat`.
* The bound controls the second eigenvalue and not its ratio to the first. The first eigenvalue is bounded below
  only by `⟪D e, e⟫²`, which is the square of a partition function of the slice and falls exponentially with the
  volume. So this is not a gap and not `WordLossContraction`.
* `delta_scale_invariant` is an identity about a function `L`; no theory in this project is scale invariant. It
  records why the doubling criterion's input can only hold past the scaling regime.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.LetterFlip

open MeasureTheory YM YM.Lattice YM.Slice
open YangMills.LatticeLetter YangMills.PlaquetteLetter YangMills.UnitaryCommutant YangMills.PlaquetteDecay
open YangMills.HorizonFlip

/-! ## The letter is a flip fraction -/

section Letter

variable (G : Gauge)

/-- **The flip fraction of a link**: half the mean price, `(1 − letter β)/2`. -/
def flipFraction (β : ℝ) : ℝ := (1 - letter G β) / 2

/-- The flip fraction lies in `[0, 1]`. -/
theorem flipFraction_mem {β : ℝ} (hβ : 0 ≤ β) : 0 ≤ flipFraction G β ∧ flipFraction G β ≤ 1 := by
  have h := letter_mem G hβ
  unfold flipFraction
  constructor <;> linarith [h.1, h.2]

/-- **The letter is the partial flip**: `letter = 1 − 2·(flip fraction)`. -/
theorem letter_eq_flip (β : ℝ) : letter G β = 1 - 2 * flipFraction G β := by
  unfold flipFraction
  ring

/-- **The letter is the scale of the partial flip of the horizon**: moving a radius the flip fraction of the way
towards its flipped image scales its distance from the mass by the letter. -/
theorem letter_scales_flipAt (β r : ℝ) :
    flipAt (flipFraction G β) r - mass = letter G β * (r - mass) := by
  rw [flipAt_sub_mass, ← letter_eq_flip]

/-- The half flip is the vanishing letter: the mode is gone in one step. -/
theorem letter_eq_zero_iff_half (β : ℝ) : letter G β = 0 ↔ flipFraction G β = 1 / 2 := by
  unfold flipFraction
  constructor <;> intro h <;> linarith

/-- The letter is below one in size exactly when the flip is partial. -/
theorem abs_letter_lt_one_iff (β : ℝ) :
    |letter G β| < 1 ↔ 0 < flipFraction G β ∧ flipFraction G β < 1 := by
  unfold flipFraction
  rw [abs_lt]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

/-- A partial flip gives a weight below one per time step for a plaquette. -/
theorem plaquette_weight_lt_one {β : ℝ} (h : 0 < flipFraction G β ∧ flipFraction G β < 1) {t : ℕ} (ht : 1 ≤ t) :
    |letter G β| ^ (4 * t) < 1 :=
  pow_lt_one₀ (abs_nonneg _) ((abs_letter_lt_one_iff G β).mpr h) (by omega)

/-- The flip fraction does not increase with the coupling: a stiffer link flips less
(`LetterCoupling.letter_mono`). -/
theorem flipFraction_anti {β₁ β₂ : ℝ} (h0 : 0 ≤ β₁) (h : β₁ ≤ β₂) :
    flipFraction G β₂ ≤ flipFraction G β₁ := by
  have := YangMills.LetterCoupling.letter_mono G h0 h
  unfold flipFraction
  linarith

/-- **At zero coupling the flip of `SU(d)` is the half flip** (`LetterCoupling.letter_zero_su`): the letter
vanishes and a plaquette is gone in one step. -/
theorem flipFraction_zero_su (d : ℕ) (hd : 1 ≤ d) :
    flipFraction (YangMills.SpecialUnitary.suGauge d) 0 = 1 / 2 :=
  (letter_eq_zero_iff_half _ 0).mp (YangMills.LetterCoupling.letter_zero_su d hd)

variable {n : Side} (a : Axis)

/-- **The plaquette over `t` time steps, in the flip fraction**: `(1 − 2 t₀)^{4t}` relative to the vacuum, in any
volume (zero spatial coupling). -/
theorem plaquette_decay_flip_fraction (hirr : ScalarCommutant G) {β : ℝ} (hβ : 0 ≤ β) (hn : 1 < n.val)
    (f : SmallFace a n) (t : ℕ) (X : Leaf G a n) :
    (kinStep G a β)^[t] (plaq G a f) X =
      (kinStep G a β)^[t] (fun _ => (1 : ℂ)) X * ((1 - 2 * flipFraction G β : ℝ) : ℂ) ^ (4 * t) * plaq G a f X := by
  rw [plaquette_decay G a hirr hβ hn f t X, ← letter_eq_flip]

end Letter

/-! ## The submission's kernel is `D K D`, and what it does to a dressed plaquette -/

section Kernel

variable (G : Gauge) {n : Side} (a : Axis)

/-- The potential of a slice is nonnegative. -/
theorem potential_nonneg (X : Leaf G a n) : 0 ≤ potential a X :=
  Finset.sum_nonneg fun _ _ => (G.price_range _).1

/-- The half weight `e^{−β V/2}` is positive. -/
theorem evenPart_pos (β : ℝ) (X : Leaf G a n) : 0 < evenPart a β X := by
  unfold evenPart
  exact Real.exp_pos _

/-- The half weight is a contraction: `e^{−β V/2} ≤ 1` for `β ≥ 0`. -/
theorem evenPart_le_one {β : ℝ} (hβ : 0 ≤ β) (X : Leaf G a n) : evenPart a β X ≤ 1 := by
  unfold evenPart
  rw [Real.exp_le_one_iff]
  have h := mul_nonneg hβ (potential_nonneg G a X)
  linarith

/-- **The submission's transfer kernel is `D K D`**: the half weight of the potential on each side of the kinetic
kernel `PlaquetteLetter.kin`. -/
theorem heat_eq_evenPart_mul_kin (β : ℝ) (X Y : Leaf G a n) :
    heat a β X Y = (evenPart a β X : ℂ) * kin G a β X Y * (evenPart a β Y : ℂ) := by
  unfold heat kin Slice.weight
  simp only [Complex.ofReal_mul]
  rw [MeasureTheory.integral_mul_const, MeasureTheory.integral_const_mul]

/-- **The real kernel on a dressed plaquette.** The plaquette divided by the half weight, `e^{βV/2}·tr`, is carried
by the submission's kernel to the half weight times the vacuum's weight times `letter⁴` times the plaquette:
`T (D⁻¹ p) = letter⁴ · Z · D p`, at equal spatial and temporal couplings and in any volume. -/
theorem heat_dressed_plaquette (hirr : ScalarCommutant G) {β : ℝ} (hβ : 0 ≤ β) (hn : 1 < n.val)
    (X : Leaf G a n) (f : SmallFace a n) :
    ∫ Y, heat a β X Y * ((G.mat (smallLoop a Y f)).trace / (evenPart a β Y : ℂ)) ∂(trans n G a) =
      (evenPart a β X : ℂ) * ((linkZ G β : ℂ) ^ Fintype.card (Tile a n) * (letter G β : ℂ) ^ 4 *
        (G.mat (smallLoop a X f)).trace) := by
  have h : ∀ Y : Leaf G a n, heat a β X Y * ((G.mat (smallLoop a Y f)).trace / (evenPart a β Y : ℂ)) =
      (evenPart a β X : ℂ) * (kin G a β X Y * (G.mat (smallLoop a Y f)).trace) := by
    intro Y
    have hne : (evenPart a β Y : ℂ) ≠ 0 := by exact_mod_cast (evenPart_pos G a β Y).ne'
    rw [heat_eq_evenPart_mul_kin]
    field_simp
  simp_rw [h]
  rw [MeasureTheory.integral_const_mul, kin_plaquette G a hirr hβ hn X f]

/-- The half weight is continuous on the slice. -/
theorem continuous_evenPart (β : ℝ) : Continuous fun X : Leaf G a n => evenPart a β X := by
  unfold evenPart potential
  fun_prop

/-- **The form of the real kernel is the kinetic form on dressed functions**: for any `f`, `g`,
`∬ f(X) heat(X, Y) g(Y) = ∬ (D f)(X) kin(X, Y) (D g)(Y)` with `D` the half weight. This is `T = D K D` for the
submission's kernel, as an identity of iterated integrals. -/
theorem heat_form_eq_kin_form (β : ℝ) (f g : Leaf G a n → ℝ) :
    ∫ X, ∫ Y, (f X : ℂ) * heat a β X Y * (g Y : ℂ) ∂(trans n G a) ∂(trans n G a) =
      ∫ X, ∫ Y, ((evenPart a β X * f X : ℝ) : ℂ) * kin G a β X Y * ((evenPart a β Y * g Y : ℝ) : ℂ)
        ∂(trans n G a) ∂(trans n G a) := by
  have h : ∀ X Y : Leaf G a n, (f X : ℂ) * heat a β X Y * (g Y : ℂ) =
      ((evenPart a β X * f X : ℝ) : ℂ) * kin G a β X Y * ((evenPart a β Y * g Y : ℝ) : ℂ) := by
    intro X Y
    rw [heat_eq_evenPart_mul_kin]
    push_cast
    ring
  simp_rw [h]

/-- **The kinetic contraction** with constant `ℓ`: on continuous real functions with mean zero the form of the
kinetic kernel is at most `ℓ` times the vacuum's weight times the square norm. For a single link this is the
statement that every nontrivial letter is at most `ℓ`; for the slice it is the same statement for the product over
links. It is a hypothesis in this file. It is proved in `YMGap/KineticSlice.lean` (`kineticContraction`) with the
Doeblin constant `ℓ = 1 − e^{−2β}/linkZ β`, for `β ≥ 0` and in every volume; the sharp constant, the largest
nontrivial letter, is not proved (the project has the letters of the matrix entries of one link,
`LatticeLetter.kinetic_entry`, and of a plaquette, `PlaquetteLetter.kin_plaquette`, not the whole complement of the
constants). -/
def KineticContraction (β ℓ : ℝ) : Prop :=
  ∀ h : Leaf G a n → ℝ, Continuous h → ∫ X, h X ∂(trans n G a) = 0 →
    (∫ X, ∫ Y, (h X : ℂ) * kin G a β X Y * (h Y : ℂ) ∂(trans n G a) ∂(trans n G a)).re ≤
      linkZ G β ^ Fintype.card (Tile a n) * ℓ * ∫ X, h X ^ 2 ∂(trans n G a)

/-- **The letter bound for the submission's kernel, from the kinetic contraction.** If the kinetic kernel contracts
mean-zero functions by `ℓ`, then for every continuous `f` whose dressed function `e^{−βV/2} f` has mean zero, the
form of the real transfer kernel on `f` is at most `ℓ` times the vacuum's weight times the square norm of the
dressed function, at equal couplings and in every volume. -/
theorem heat_form_le_of_kineticContraction {β ℓ : ℝ} (hK : KineticContraction G (n := n) a β ℓ)
    (f : Leaf G a n → ℝ) (hf : Continuous f) (h0 : ∫ X, evenPart a β X * f X ∂(trans n G a) = 0) :
    (∫ X, ∫ Y, (f X : ℂ) * heat a β X Y * (f Y : ℂ) ∂(trans n G a) ∂(trans n G a)).re ≤
      linkZ G β ^ Fintype.card (Tile a n) * ℓ * ∫ X, (evenPart a β X * f X) ^ 2 ∂(trans n G a) := by
  rw [heat_form_eq_kin_form]
  exact hK (fun X => evenPart a β X * f X) ((continuous_evenPart G a β).mul hf) h0

end Kernel

/-! ## Real and imaginary angles -/

/-- **The real angle of a link.** If the letter is the cosine of an angle, the flip fraction is `sin²(θ/2)`. -/
theorem flip_fraction_real_angle (θ : ℝ) : (1 - Real.cos θ) / 2 = Real.sin (θ / 2) ^ 2 := by
  have h1 := Real.cos_two_mul (θ / 2)
  rw [show 2 * (θ / 2) = θ by ring] at h1
  have h2 := Real.sin_sq_add_cos_sq (θ / 2)
  linarith

/-- **The imaginary angle of a time step.** For a positive letter, `letter^{4t} = e^{−4 t y}` with `y = −log letter`:
the decay of a plaquette over `t` steps is a rapidity `y` per link. -/
theorem letter_imaginary_angle {ℓ : ℝ} (hℓ : 0 < ℓ) (t : ℕ) :
    ℓ ^ (4 * t) = Real.exp (-(4 * (t : ℝ)) * (-Real.log ℓ)) := by
  have h : -(4 * (t : ℝ)) * (-Real.log ℓ) = ((4 * t : ℕ) : ℝ) * Real.log ℓ := by push_cast; ring
  rw [h, Real.exp_nat_mul, Real.exp_log hℓ]

/-! ## The letter through the potential -/

/-- **The letter survives the potential as an absolute bound.** Let `K` lie between the projection on a vector `e`
and that projection plus `ℓ` times the rest, and let `D` be a symmetric contraction. Then on every `f` with
`D f ⟂ e` the form of `T = D K D` is at most `ℓ ‖f‖²`; and on `e` itself it is at least `⟪D e, e⟫²`. -/
theorem letter_through_potential {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K D : E →L[ℝ] E) (e : E) (ℓ : ℝ) (hℓ : 0 ≤ ℓ)
    (hD_sa : ∀ u v, inner ℝ (D u) v = inner ℝ u (D v))
    (hD_le : ∀ v, ‖D v‖ ≤ ‖v‖)
    (hK_up : ∀ v, inner ℝ v (K v) ≤ (inner ℝ v e) ^ 2 + ℓ * (‖v‖ ^ 2 - (inner ℝ v e) ^ 2))
    (hK_lo : ∀ v, (inner ℝ v e) ^ 2 ≤ inner ℝ v (K v)) :
    (∀ f, inner ℝ (D f) e = 0 → inner ℝ f (D (K (D f))) ≤ ℓ * ‖f‖ ^ 2)
      ∧ (inner ℝ (D e) e) ^ 2 ≤ inner ℝ e (D (K (D e))) := by
  constructor
  · intro f hf
    have h1 : inner ℝ f (D (K (D f))) = inner ℝ (D f) (K (D f)) := (hD_sa f (K (D f))).symm
    have h2 := hK_up (D f)
    rw [hf] at h2
    have h3 : ‖D f‖ ^ 2 ≤ ‖f‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hD_le f) 2
    rw [h1]
    nlinarith [mul_le_mul_of_nonneg_left h3 hℓ]
  · have h1 : inner ℝ e (D (K (D e))) = inner ℝ (D e) (K (D e)) := (hD_sa e (K (D e))).symm
    rw [h1]
    exact hK_lo (D e)

/-! ## The doubling defect of a scale-invariant theory -/

section Scale

open YangMills.TraceDoubling

variable (L : ℕ → ℕ → ℝ)

/-- **If doubling both periods changes nothing, the defect is three times the logarithm of the partition
function.** -/
theorem delta_scale_invariant (h : ∀ n w, L (2 * n) (2 * w) = L n w) (n w : ℕ) :
    Δ L n w = 3 * L n w := by
  unfold Δ
  rw [h n w]
  ring

/-- Then the defect is at least `3c` wherever `L n w ≥ c`. -/
theorem delta_ge_of_scale_invariant (h : ∀ n w, L (2 * n) (2 * w) = L n w) {n w : ℕ} {c : ℝ}
    (hc : c ≤ L n w) : 3 * c ≤ Δ L n w := by
  rw [delta_scale_invariant L h n w]
  linarith

/-- **The input of the doubling criterion fails in a scale-invariant theory** as soon as `L n w > 2⁻¹⁰/3`. -/
theorem delta_not_small (h : ∀ n w, L (2 * n) (2 * w) = L n w) {n w : ℕ}
    (hL : (2 : ℝ)⁻¹ ^ 10 / 3 < L n w) : ¬ Δ L n w ≤ (2 : ℝ)⁻¹ ^ 10 := by
  rw [delta_scale_invariant L h n w]
  intro hle
  linarith

end Scale

/-! ## The gap as a distance from extremality -/

/-- **Deligne's gap is the distance from extremality.** For the Kerr black hole of the rung of `q`, `M = (q+1)/4`
and `a = √q/2`: the gap `(√q − 1)²` is `4(M − a)`, the other edge `(√q + 1)²` is `4(M + a)`, and
`M² − a² = ((q−1)/4)²`, so the horizons are `q/2` and `1/2`. For `q = 2` this is the hole of `HorizonFlip`. -/
theorem gap_is_extremality (q : ℝ) (hq : 0 ≤ q) :
    (√q - 1) ^ 2 = 4 * ((q + 1) / 4 - √q / 2) ∧ (√q + 1) ^ 2 = 4 * ((q + 1) / 4 + √q / 2)
      ∧ ((q + 1) / 4) ^ 2 - (√q / 2) ^ 2 = ((q - 1) / 4) ^ 2 := by
  have h2 : √q ^ 2 = q := Real.sq_sqrt hq
  refine ⟨?_, ?_, ?_⟩
  · linear_combination h2
  · linear_combination h2
  · linear_combination (-1 / 4 : ℝ) * h2

/-- At `q = 2` the rung's hole is the one of `HorizonFlip`: mass `3/4`, horizons `1` and `1/2`, `a² = 1/2`. -/
theorem rung_two_is_horizonFlip :
    ((2 : ℝ) + 1) / 4 = mass ∧ (2 : ℝ) / 2 = rPlus ∧ (1 : ℝ) / 2 = rMinus ∧ (√2 / 2) ^ 2 = aSq := by
  have h2 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  unfold mass rPlus rMinus aSq
  refine ⟨by norm_num, by norm_num, rfl, ?_⟩
  rw [div_pow, h2]
  norm_num

end YangMills.LetterFlip
