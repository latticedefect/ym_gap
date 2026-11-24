import YMGap.DualCyclesQ
import YMGap.GoldenArithmetic
import YMGap.SurfaceGravity

/-!
# The Wilson and the Villain weights: one duality on `ℤ₂`, one self-dual channel on `ℤ₅`, and `L(s, χ₅)` (2026-11-24)

## Where this comes from

Tom, 2026-11-24: "the villian and wilson weight same things with the 111.. look for the connection is there L / F
funcations it shoul dbe in the repo". The repo has the L-function: `GoldenArithmetic` (from rh-lean's
`GoldenResidue`) proves `L(1, χ₅) = 2 log φ/√5`, the golden tree kernel's amplitude times its gap, with `χ₅` the
repository's `RH.Golden.chi5`, the character of `ℚ(√5)`. The Fourier map `F` is `ZNDuality.F`; the Villain weights
`ZNDuality.villain`, the Wilson weights `ZNDuality.wilson`.

## What is here

1. **`ℤ₂`: the two dualities are one map.** `F_two`; **`dual_ratio_two`**: for every weight on `ℤ₂` the dual
   ratio is `(w₀ − w₁)/(w₀ + w₁)`, the map `y ↦ (1 − y)/(1 + y)` that exchanges the ratio and the velocity
   (`SurfaceGravity.velocity_cayley`; `DualStart`'s `r = (1 − y)/(1 + y)`). **`wilson_two_dual`**: Wilson's duality
   is Kramers–Wannier's, `e^{−2K̃} = tanh K = velocity(e^K, e^{−K})` (`SurfaceGravity.velocity_two_state`).
   **`villain_two_dual`**: Villain's `τ ↦ 1/τ` is the same map on `y(τ) = v_τ(1)/v_τ(0)`. On `ℤ₂` every even weight
   is `(1, y)` up to scale, so the two families are one, and their dualities agree.
2. **`ℤ₅`: the character of `ℚ(√5)` is self-dual.** `c0`–`c4` (the values of `χ₅`); **`gauss_chi5`**:
   `Σ_a χ₅(a) e^{2πiab/5} = χ₅(b) √5`, from the golden letters of `DualCyclesQ` (`√5 = φ⁻¹ − ψ⁻¹ = φ − ψ`);
   **`gauss_galois`**: `σ₂` multiplies the Gauss sum by `χ₅(2) = −1`, the golden conjugation; **`root_number`**:
   `τ(χ₅)/√5 = 1`; **`chi5_selfDual`**: for every weight `w` on `ℤ₅`, Wilson's or Villain's,
   `Σ_b χ₅(b)(F₁w)(b) = Σ_a χ₅(a)w(a)`: the `χ₅` channel is an eigenvector of the duality with eigenvalue the root
   number.
3. **Villain's duality on that channel is the theta functional equation of `L(s, χ₅)`.** `thetaChi5`
   (`Σ_a χ₅(a) v_τ(a) = Σ_n χ₅(n) e^{−πτn²/5}`); **`theta_functional`**: `θ_χ(1/τ) = √τ θ_χ(τ)`; **`golden_L`**: with
   the root number `1` and `L(1, χ₅) = (1/√5)(−log goldenWeight)` (`GoldenTree.golden_residue_eq_LFunction`).

## What it does not

* The Mellin transform that takes `theta_functional` to the functional equation of `L(s, χ₅)` is not built.
* On `ℤ₅` the Wilson and Villain families are different curves of even weights (a weight has two parameters up to
  scale); they agree in the `χ₅` channel, which every weight's duality fixes, not as weights.
* What "the 111" refers to is not settled here: the record's `[111]` time axis (`HagedornGibbsBias.gibbs_odds_111`,
  odds `2 + √3`) and `su(1,1|1)` (`letter_poly_su111`, Hagedorn root `1/φ`, `tanh(β/2) = 1/√5`) are the candidates;
  the `su(1,1|1)` root `1/φ` is the real letter `χ(1) + χ(4)` of `ℤ₅` (`DualCyclesQ.letter_one`), a coincidence of
  values that is not a theorem about a common mechanism.
* On no route: identities between the weights, their dualities and the L-function; no door takes them.

Standard axioms (checked 2026-11-24).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.WilsonVillain

open Finset ZMod
open scoped goldenRatio

/-! ## 1. `ℤ₂`: the Wilson and the Villain dualities are one Cayley map -/

lemma std_two_one : (stdAddChar (1 : ZMod 2) : ℂ) = -1 := SectorCycles.chi_two_one

lemma sum_two (f : ZMod 2 → ℂ) : ∑ r, f r = f 0 + f 1 := by
  rw [show (univ : Finset (ZMod 2)) = {0, 1} from by decide, sum_pair (by decide)]

/-- **The Fourier transform on `ℤ₂`**: `(F₁w)(0) = (w₀ + w₁)/√2`, `(F₁w)(1) = (w₀ − w₁)/√2`. -/
theorem F_two (w : ZMod 2 → ℂ) :
    ZNDuality.F 1 w 0 = (Real.sqrt (2 : ℕ) : ℂ)⁻¹ * (w 0 + w 1) ∧
      ZNDuality.F 1 w 1 = (Real.sqrt (2 : ℕ) : ℂ)⁻¹ * (w 0 - w 1) := by
  unfold ZNDuality.F ZNDuality.χ
  rw [sum_two, sum_two]
  constructor
  · simp only [mul_zero, zero_mul, AddChar.map_zero_eq_one, one_mul]
  · simp only [mul_zero, mul_one, AddChar.map_zero_eq_one, one_mul, std_two_one]; ring

/-- **On `ℤ₂` the dual ratio is the velocity of the pair**: `F₁w(1)/F₁w(0) = (w₀ − w₁)/(w₀ + w₁)`, the map
`y ↦ (1 − y)/(1 + y)` of `SurfaceGravity.velocity_cayley`, cross-multiplied. -/
theorem dual_ratio_two (w : ZMod 2 → ℂ) :
    ZNDuality.F 1 w 1 * (w 0 + w 1) = ZNDuality.F 1 w 0 * (w 0 - w 1) := by
  obtain ⟨h0, h1⟩ := F_two w
  rw [h0, h1]; ring

/-- **The Wilson duality is Kramers–Wannier's**: `F₁w_K(1) = tanh K · F₁w_K(0)`, so the dual coupling has
`e^{−2K̃} = tanh K = SurfaceGravity.velocity (e^K) (e^{−K})`. -/
theorem wilson_two_dual (K : ℝ) :
    ZNDuality.F 1 (ZNDuality.wilson 2 K) 1 = (Real.tanh K : ℂ) * ZNDuality.F 1 (ZNDuality.wilson 2 K) 0 := by
  obtain ⟨h0, h1⟩ := F_two (ZNDuality.wilson 2 K)
  have w0 : ZNDuality.wilson 2 K 0 = (Real.exp K : ℂ) := by
    simp [ZNDuality.wilson]
  have w1 : ZNDuality.wilson 2 K 1 = (Real.exp (-K) : ℂ) := by
    simp only [ZNDuality.wilson]
    rw [show (1 : ZMod 2).val = 1 from rfl]
    congr 2
    rw [show 2 * Real.pi * ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) = Real.pi by push_cast; ring, Real.cos_pi]; ring
  have ht := (SurfaceGravity.velocity_two_state K).1
  have hp : (Real.exp K + Real.exp (-K)) ≠ 0 := by positivity
  rw [h0, h1, w0, w1, ← ht, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_add]
  have hp' : ((Real.exp K : ℝ) : ℂ) + ((Real.exp (-K) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hp
  field_simp

/-- **The Villain duality is the same map**: `τ ↦ 1/τ` sends the ratio `y(τ) = v_τ(1)/v_τ(0)` to
`(1 − y)/(1 + y)`, cross-multiplied. -/
theorem villain_two_dual {τ : ℝ} (hτ : 0 < τ) :
    ZNDuality.villain 2 τ⁻¹ 1 * (ZNDuality.villain 2 τ 0 + ZNDuality.villain 2 τ 1)
      = ZNDuality.villain 2 τ⁻¹ 0 * (ZNDuality.villain 2 τ 0 - ZNDuality.villain 2 τ 1) := by
  have hs : ((Real.sqrt τ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hτ).ne'
  have e : ∀ b : ZMod 2, ZNDuality.villain 2 τ⁻¹ b = (Real.sqrt τ : ℂ) * ZNDuality.F 1 (ZNDuality.villain 2 τ) b := by
    intro b
    rw [ZNDuality.villain_dual hτ, one_mul, ← mul_assoc, mul_inv_cancel₀ hs, one_mul]
  rw [e 0, e 1, mul_assoc, mul_assoc, dual_ratio_two]

/-! ## 2. `ℤ₅`: the character of `ℚ(√5)` is self-dual, and Villain's duality is its theta functional equation -/

open RH.Golden

lemma sum_five (f : ZMod 5 → ℂ) : ∑ r, f r = f 0 + f 1 + f 2 + f 3 + f 4 := DualCyclesQ.sum_five f

lemma c0 : chi5 0 = 0 := by
  have := (RH.GoldenResidue.chi5_eq_zero_iff 0).2 (dvd_zero 5)
  simpa using this
lemma c1 : chi5 1 = 1 := MulChar.map_one chi5
lemma c4 : chi5 4 = 1 := by
  have := RH.GoldenResidue.chi5_of_isSquare (n := 4) (by norm_num) ⟨2, by decide⟩
  simpa using this
lemma c2 : chi5 2 = -1 := by
  have := RH.GoldenResidue.chi5_of_not_isSquare (n := 2) (by rintro ⟨r, hr⟩; revert r hr; decide)
  simpa using this
lemma c3 : chi5 3 = -1 := by
  have := RH.GoldenResidue.chi5_of_not_isSquare (n := 3) (by rintro ⟨r, hr⟩; revert r hr; decide)
  simpa using this

/-- **The Gauss sum of `χ₅`**: `Σ_a χ₅(a) e^{2πiab/5} = χ₅(b) √5`, and `√5 = φ − ψ`. -/
theorem gauss_chi5 (b : ZMod 5) : ∑ a, chi5 a * stdAddChar (a * b) = chi5 b * (Real.sqrt 5 : ℂ) := by
  have h1 := DualCyclesQ.letter_one
  have h2 := DualCyclesQ.letter_two
  have h5 : ((φ⁻¹ : ℝ) : ℂ) - ((ψ⁻¹ : ℝ) : ℂ) = (Real.sqrt 5 : ℂ) := by
    rw [Real.inv_goldenRatio, Real.inv_goldenConj, ← Real.goldenRatio_sub_goldenConj]; push_cast; ring
  have hb : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 := by revert b; decide
  rcases hb with rfl | rfl | rfl | rfl | rfl
  · rw [sum_five, show (0 : ZMod 5) * 0 = 0 by decide, show (1 : ZMod 5) * 0 = 0 by decide, show (2 : ZMod 5) * 0 = 0 by decide, show (3 : ZMod 5) * 0 = 0 by decide, show (4 : ZMod 5) * 0 = 0 by decide]
    simp only [c0, c1, c2, c3, c4, AddChar.map_zero_eq_one]
    linear_combination (0:ℂ)
  · rw [sum_five, show (0 : ZMod 5) * 1 = 0 by decide, show (1 : ZMod 5) * 1 = 1 by decide, show (2 : ZMod 5) * 1 = 2 by decide, show (3 : ZMod 5) * 1 = 3 by decide, show (4 : ZMod 5) * 1 = 4 by decide]
    simp only [c0, c1, c2, c3, c4, AddChar.map_zero_eq_one]
    linear_combination h1 - h2 + h5
  · rw [sum_five, show (0 : ZMod 5) * 2 = 0 by decide, show (1 : ZMod 5) * 2 = 2 by decide, show (2 : ZMod 5) * 2 = 4 by decide, show (3 : ZMod 5) * 2 = 1 by decide, show (4 : ZMod 5) * 2 = 3 by decide]
    simp only [c0, c1, c2, c3, c4, AddChar.map_zero_eq_one]
    linear_combination h2 - h1 - h5
  · rw [sum_five, show (0 : ZMod 5) * 3 = 0 by decide, show (1 : ZMod 5) * 3 = 3 by decide, show (2 : ZMod 5) * 3 = 1 by decide, show (3 : ZMod 5) * 3 = 4 by decide, show (4 : ZMod 5) * 3 = 2 by decide]
    simp only [c0, c1, c2, c3, c4, AddChar.map_zero_eq_one]
    linear_combination h2 - h1 - h5
  · rw [sum_five, show (0 : ZMod 5) * 4 = 0 by decide, show (1 : ZMod 5) * 4 = 4 by decide, show (2 : ZMod 5) * 4 = 3 by decide, show (3 : ZMod 5) * 4 = 2 by decide, show (4 : ZMod 5) * 4 = 1 by decide]
    simp only [c0, c1, c2, c3, c4, AddChar.map_zero_eq_one]
    linear_combination h1 - h2 + h5

/-- **`σ₂` multiplies the Gauss sum by `χ₅(2) = −1`**: the golden conjugation `√5 = φ − ψ ↦ ψ − φ`. -/
theorem gauss_galois : ∑ a, chi5 a * stdAddChar (a * 2) = chi5 2 * ∑ a, chi5 a * stdAddChar (a * 1) := by
  rw [gauss_chi5, gauss_chi5, c1, one_mul]

/-- **The root number of `L(s, χ₅)` is `1`**: `τ(χ₅)/√5 = (φ − ψ)/√5 = 1`, the trace of `F₁` on `ℤ₅`. -/
theorem root_number : (Real.sqrt 5 : ℂ)⁻¹ * ∑ a, chi5 a * stdAddChar (a * 1) = 1 := by
  rw [gauss_chi5, c1, one_mul]
  exact inv_mul_cancel₀ (by exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 5)).ne')

/-- **`χ₅` is self-dual under the Fourier duality**: for every weight `w` on `ℤ₅`, Wilson's or Villain's,
`Σ_b χ₅(b) (F₁w)(b) = Σ_a χ₅(a) w(a)`. -/
theorem chi5_selfDual (w : ZMod 5 → ℂ) : ∑ b, chi5 b * ZNDuality.F 1 w b = ∑ a, chi5 a * w a := by
  have hs : ((Real.sqrt (5 : ℕ) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < ((5 : ℕ) : ℝ))).ne'
  unfold ZNDuality.F ZNDuality.χ
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  have hg := gauss_chi5 a
  have e : ∀ b : ZMod 5, chi5 b * ((Real.sqrt (5 : ℕ) : ℂ)⁻¹ * (stdAddChar (1 * b * a) * w a))
      = (Real.sqrt (5 : ℕ) : ℂ)⁻¹ * w a * (chi5 b * stdAddChar (b * a)) := fun b => by
    rw [one_mul]; ring
  simp_rw [e, ← mul_sum, hg]
  push_cast
  field_simp

/-- The theta function of `χ₅` from Villain's weights: `θ_χ(τ) = Σ_a χ₅(a) v_τ(a) = Σ_n χ₅(n) e^{−πτn²/5}`. -/
def thetaChi5 (τ : ℝ) : ℂ := ∑ a, chi5 a * ZNDuality.villain 5 τ a

/-- **Villain's `τ ↔ 1/τ` on the `χ₅` channel is the theta functional equation of `L(s, χ₅)`**:
`θ_χ(1/τ) = √τ θ_χ(τ)`, with root number `1`. -/
theorem theta_functional {τ : ℝ} (hτ : 0 < τ) : thetaChi5 τ⁻¹ = (Real.sqrt τ : ℂ) * thetaChi5 τ := by
  have hs : ((Real.sqrt τ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hτ).ne'
  have h := chi5_selfDual (ZNDuality.villain 5 τ)
  simp only [ZNDuality.villain_dual hτ, one_mul] at h
  unfold thetaChi5
  rw [← h, mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [← mul_assoc, mul_comm (Real.sqrt τ : ℂ), mul_assoc, ← mul_assoc (Real.sqrt τ : ℂ), mul_inv_cancel₀ hs,
    one_mul]

/-- **The `χ₅` channel and the golden tree**: the theta functional equation, root number `1`, and
`L(1, χ₅) = 2 log φ/√5`, the golden tree kernel's amplitude times its gap (`GoldenTree.golden_residue_eq_LFunction`). -/
theorem golden_L (τ : ℝ) (hτ : 0 < τ) :
    thetaChi5 τ⁻¹ = (Real.sqrt τ : ℂ) * thetaChi5 τ ∧
      (Real.sqrt 5 : ℂ)⁻¹ * ∑ a, chi5 a * stdAddChar (a * 1) = 1 ∧
      DirichletCharacter.LFunction chi5 1 = ((1 / √5 * (-Real.log GoldenTree.goldenWeight) : ℝ) : ℂ) :=
  ⟨theta_functional hτ, root_number, (GoldenTree.golden_residue_eq_LFunction).symm⟩

end YangMills.WilsonVillain
