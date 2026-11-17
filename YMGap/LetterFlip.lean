import Mathlib
import YMGap.HorizonFlip
import YMGap.PlaquetteDecay
import YMGap.LetterCoupling
import YMGap.TraceDoubling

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

## What is not here

* No abstract-to-concrete step for `letter_through_potential`: it is not applied to the submission's kernel
  `YM.Slice.heat`. That needs the kinetic step's contraction on the whole complement of the constants (the letters
  of every representation), which this project has for matrix entries of one link only (`LatticeLetter.kinetic_entry`).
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
