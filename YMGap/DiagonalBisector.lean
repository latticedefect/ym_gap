import YMGap.WilsonVillain
import YMGap.HagedornGibbsBias
import YMGap.LadderBridge

/-!
# The self-dual weight is the bisector of the diagonal and the axis: `[111]` and `su(1,1|1)` are one construction
(2026-11-24)

## Where this comes from

Tom, 2026-11-24, on the two readings of "the 111" (the `[111]` time axis and `su(1,1|1)`): "might be the same thing
what fits?"; to the bisector picture, "Yes, build it".

## The construction

On `ℤ_N` the Fourier duality `F_k` exchanges two unit vectors: the diagonal `[1, …, 1]/√N` and the axis `δ₀`. The
angle between them has cosine `1/√N` (for `N = 3` the angle between the cube's `[111]` and `[100]`). The self-dual
weight `w_P = 1 + √N δ₀` is `√N` times their sum: the bisector, fixed because `F_k` exchanges its two halves. Its
half-angle is `x_N = tan²(θ_N/2) = (√N − 1)/(√N + 1)`, with `tanh(β/2) = 1/√N` at `e^{−β} = x_N`. The record's
numbers are this at `N = 2, 3, 5`.

## What is here

1. **The duality swaps the diagonal and the axis.** `diag`, `axis`; **`F_diag`**, **`F_axis`**; `diag_dot_axis`
   (`1/√N`), `diag_dot_diag`, `axis_dot_axis`; **`wP_eq_bisector`**.
2. **The half-angle.** `xN`; `xN_eq`; **`tan_half_sq`**: `tan²(arccos(1/√N)/2) = x_N`; **`tanh_rel`**:
   `(1 − x_N)√N = 1 + x_N`; **`xN_rotEnergy`**: `x_N (N − 1) = (√N − 1)² = LadderGap.rotEnergy N 0`.
3. **The record's three cases.** **`xN_two`**: `x₂ = 3 − 2√2 = rotEnergy 2 0`, the cusp of "`2` against `2√2`"
   (`LadderBridge.rotEnergy_two_cusp`). **`xN_three`**: `x₃ = 2 − √3`, the gauge field's Hagedorn root
   (`HagedornGibbsBias.hagedorn_root_sqrt3`), `tanh(β/2) = 1/√3` (`tanh_at_sqrt3`), and the `[111]` odds `2 + √3`
   (`gibbs_odds_111`). **`xN_five`**: `x₅ = φ⁻²`, so `√x₅ = 1/φ` is the Hagedorn root of the golden letters of
   `su(1,1|1)` (`hagedorn_root_golden`), `tanh(β/2) = 1/√5` (`tanh_at_golden`), and `1/φ` is the real letter
   `χ(1) + χ(4)` of `ℤ₅` (`DualCyclesQ.letter_one`).
4. **`ℤ₃`: Villain and Wilson coincide.** `sum_three`, `std_three`; **`selfDual_three`**: a self-dual weight on `ℤ₃`
   is even (`F₁² = C`) and a multiple of `w_P`; **`villain_three_eq_wilson`**: Villain's weight at `τ = 1` is Wilson's
   at `K = (2/3) log(1 + √3)`, up to scale. On `ℤ₅` the self-dual weights form a one-parameter family, and the two
   need not coincide (they agree on the `χ₅` channel, `WilsonVillain.chi5_selfDual`).

## What it does not

* Why the free gauge field on `S³` sits at `N = 3` and `su(1,1|1)` at `N = 5` is not explained: the matches of §3 are
  exact identities between the bisector's half-angle and the record's numbers, not a common mechanism.
* On no route: identities between weights and the record's numbers; no door takes them.

Standard axioms (checked 2026-11-24).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.DiagonalBisector

open Finset ZMod
open scoped goldenRatio

/-! ## 1. The duality swaps the diagonal and the axis; `w_P` is their bisector -/

section general

variable {N : ℕ} [NeZero N]

/-- **The diagonal** `[1, …, 1]/√N`, a unit vector. -/
def diag (N : ℕ) (_ : ZMod N) : ℂ := ((Real.sqrt N : ℝ) : ℂ)⁻¹

/-- **The axis** `δ₀`, a unit vector. -/
def axis (N : ℕ) (a : ZMod N) : ℂ := if a = 0 then 1 else 0

/-- **`F_k` sends the diagonal to the axis.** -/
theorem F_diag {k : ZMod N} (hk : IsUnit k) : ZNDuality.F k (diag N) = axis N := by
  funext a
  have hs := ZNDuality.sqrtN_ne (N := N)
  unfold ZNDuality.F diag axis
  rw [← sum_mul, show ∑ b, ZNDuality.χ k a b = ∑ b, ZNDuality.χ k b a from
    sum_congr rfl fun b _ => ZNDuality.χ_comm _ _ _, ZNDuality.sum_χ hk]
  split_ifs
  · rw [← ZNDuality.sqrtN_sq]; field_simp
  · simp

/-- **`F_k` sends the axis to the diagonal.** -/
theorem F_axis (k : ZMod N) : ZNDuality.F k (axis N) = diag N := by
  funext a
  unfold ZNDuality.F diag axis
  simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true, ZNDuality.χ_zero_right]

theorem diag_dot_axis : ∑ a, diag N a * axis N a = ((Real.sqrt N : ℝ) : ℂ)⁻¹ := by
  simp [diag, axis]

theorem diag_dot_diag : ∑ a, diag N a * diag N a = 1 := by
  simp only [diag, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  have hs := ZNDuality.sqrtN_ne (N := N)
  rw [← ZNDuality.sqrtN_sq]; field_simp

theorem axis_dot_axis : ∑ a, axis N a * axis N a = 1 := by simp [axis]

/-- **The self-dual weight is the bisector**: `w_P = √N (diag + axis)`. -/
theorem wP_eq_bisector : ZNDuality.wP N = ((Real.sqrt N : ℝ) : ℂ) • (diag N + axis N) := by
  funext a
  have hs := ZNDuality.sqrtN_ne (N := N)
  simp only [ZNDuality.wP, diag, axis, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  split_ifs
  · field_simp
  · simp [mul_inv_cancel₀ hs]

end general

/-! ## 2. The half-angle -/

/-- **The half-angle of the bisector**: `x_N = (√N − 1)/(√N + 1)`. -/
def xN (N : ℕ) : ℝ := (Real.sqrt N - 1) / (Real.sqrt N + 1)

lemma sqrt_pos' {N : ℕ} (hN : 1 ≤ N) : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast hN)

/-- `x_N = (1 − c)/(1 + c)` with `c = 1/√N`, the cosine of the angle between the diagonal and the axis. -/
theorem xN_eq {N : ℕ} (hN : 1 ≤ N) : xN N = (1 - 1 / Real.sqrt N) / (1 + 1 / Real.sqrt N) := by
  have hs := (sqrt_pos' hN).ne'
  unfold xN
  field_simp

/-- **`x_N = tan²(θ_N/2)`**, `θ_N = arccos(1/√N)` the angle between the diagonal and the axis. -/
theorem tan_half_sq {N : ℕ} (hN : 1 ≤ N) : Real.tan (Real.arccos (1 / Real.sqrt N) / 2) ^ 2 = xN N := by
  have hs := sqrt_pos' hN
  have hc1 : 1 / Real.sqrt N ≤ 1 := by
    rw [div_le_one hs]; exact Real.one_le_sqrt.2 (by exact_mod_cast hN)
  have hc0 : 0 ≤ 1 / Real.sqrt N := by positivity
  set θ := Real.arccos (1 / Real.sqrt N)
  have hcos : Real.cos θ = 1 / Real.sqrt N := Real.cos_arccos (by linarith) hc1
  have hc2 : Real.cos (θ / 2) ^ 2 = 1 / 2 + Real.cos θ / 2 := by
    rw [Real.cos_sq]; congr 2; ring_nf
  have hs2 : Real.sin (θ / 2) ^ 2 = 1 / 2 - Real.cos θ / 2 := by
    rw [Real.sin_sq, hc2]; ring
  have hpos : 0 < Real.cos (θ / 2) ^ 2 := by rw [hc2, hcos]; positivity
  rw [Real.tan_eq_sin_div_cos, div_pow, hs2, hc2, hcos, xN_eq hN]
  field_simp

/-- **`tanh(β/2) = 1/√N` at `e^{−β} = x_N`**: `(1 − x_N)√N = 1 + x_N`. -/
theorem tanh_rel {N : ℕ} (hN : 1 ≤ N) : (1 - xN N) * Real.sqrt N = 1 + xN N := by
  have hs := sqrt_pos' hN
  have h2 : Real.sqrt N ^ 2 = N := Real.sq_sqrt (by positivity)
  unfold xN
  field_simp
  ring

/-- **`x_N (N − 1) = (√N − 1)² = rotEnergy N 0`**, the record's energy of the rotation at the cusp. -/
theorem xN_rotEnergy {N : ℕ} (hN : 1 ≤ N) : xN N * ((N : ℝ) - 1) = LadderGap.rotEnergy N 0 := by
  have hs := sqrt_pos' hN
  have h2 : Real.sqrt N ^ 2 = N := Real.sq_sqrt (by positivity)
  unfold xN LadderGap.rotEnergy
  rw [Real.cos_zero]
  field_simp
  nlinarith [h2]

/-! ## 3. The record's three cases -/

/-- **`N = 2`: the cusp**, `x₂ = 3 − 2√2 = rotEnergy 2 0` ("`2` against `2√2`"). -/
theorem xN_two : xN 2 = 3 - 2 * Real.sqrt 2 ∧ xN 2 = LadderGap.rotEnergy 2 0 := by
  have h := xN_rotEnergy (N := 2) (by norm_num)
  push_cast at h
  rw [show (2 : ℝ) - 1 = 1 by norm_num, mul_one] at h
  exact ⟨h.trans LadderBridge.rotEnergy_two_cusp, h⟩

/-- **`N = 3`: the `[111]` axis**: `x₃ = 2 − √3`, the gauge field's Hagedorn point
(`HagedornGibbsBias.hagedorn_root_sqrt3`: a root of `1 − 4x + x²`), with `tanh(β/2) = 1/√3`
(`tanh_at_sqrt3`) and the `[111]` odds `2 + √3` (`gibbs_odds_111`). -/
theorem xN_three : xN 3 = 2 - Real.sqrt 3 ∧ 1 - 4 * xN 3 + xN 3 ^ 2 = 0 ∧
    (1 - xN 3) * Real.sqrt 3 = 1 + xN 3 ∧ Real.sqrt 3 + 1 = (2 + Real.sqrt 3) * (Real.sqrt 3 - 1) := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hx : xN 3 = 2 - Real.sqrt 3 := by
    unfold xN; push_cast
    rw [div_eq_iff (by positivity)]
    nlinarith [h3]
  refine ⟨hx, ?_, ?_, Framework.Substrate.HagedornGibbsBias.gibbs_odds_111 _ h3⟩
  · rw [hx]; exact Framework.Substrate.HagedornGibbsBias.hagedorn_root_sqrt3 _ h3
  · rw [hx]; exact Framework.Substrate.HagedornGibbsBias.tanh_at_sqrt3 _ h3

/-- **`N = 5`: `su(1,1|1)`**: `x₅ = φ⁻²`, so `√x₅ = 1/φ` is the Hagedorn root of the golden letters
(`hagedorn_root_golden`: `2p² + p³ = 1`), with `tanh(β/2) = 1/√5` (`tanh_at_golden`), and `1/φ` is the real letter
`χ(1) + χ(4)` of `ℤ₅` (`DualCyclesQ.letter_one`). -/
theorem xN_five : xN 5 = φ⁻¹ ^ 2 ∧ 2 * φ⁻¹ ^ 2 + φ⁻¹ ^ 3 = 1 ∧
    (1 - φ⁻¹ ^ 2) * (2 * φ⁻¹ + 1) = 1 + φ⁻¹ ^ 2 ∧
    ZMod.stdAddChar (1 : ZMod 5) + ZMod.stdAddChar (4 : ZMod 5) = ((φ⁻¹ : ℝ) : ℂ) := by
  have hp : φ⁻¹ ^ 2 + φ⁻¹ = 1 := by
    rw [Real.inv_goldenRatio, Real.goldenConj]
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    nlinarith [h5]
  have hx : xN 5 = φ⁻¹ ^ 2 := by
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hs : 0 < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)
    unfold xN; push_cast
    rw [Real.inv_goldenRatio, Real.goldenConj, div_eq_iff (by positivity)]
    nlinarith [h5]
  exact ⟨hx, Framework.Substrate.HagedornGibbsBias.hagedorn_root_golden _ hp,
    Framework.Substrate.HagedornGibbsBias.tanh_at_golden _ hp, DualCyclesQ.letter_one⟩

/-! ## 4. `ℤ₃`: the self-dual weight is unique, so Villain's and Wilson's coincide -/

lemma sum_three (f : ZMod 3 → ℂ) : ∑ r, f r = f 0 + f 1 + f 2 := by
  rw [show (univ : Finset (ZMod 3)) = {0, 1, 2} from by decide, sum_insert (by decide), sum_insert (by decide),
    sum_singleton]
  ring

lemma std_three : ZMod.stdAddChar (1 : ZMod 3) + ZMod.stdAddChar (2 : ZMod 3) = -1 := by
  have h := ZNDuality.sum_χ (N := 3) isUnit_one 1
  rw [if_neg (by decide), sum_three] at h
  unfold ZNDuality.χ at h
  simp only [one_mul, mul_one, AddChar.map_zero_eq_one] at h
  linear_combination h

/-- **On `ℤ₃` a self-dual weight is a multiple of `w_P`**: `F₁w = w` forces `w` even (`F₁² = C`), and then
`w(0) = (1 + √3) w(1)`. -/
theorem selfDual_three {w : ZMod 3 → ℂ} (h : ZNDuality.F 1 w = w) : ∀ a, w a = w 1 * ZNDuality.wP 3 a := by
  have hC : ZNDuality.C w = w := by rw [← ZNDuality.F_F isUnit_one, h, h]
  have h2 : w 2 = w 1 := by
    have := congrFun hC 1
    simp only [ZNDuality.C] at this
    rw [show (-1 : ZMod 3) = 2 by decide] at this
    exact this
  have h1 := congrFun h 1
  unfold ZNDuality.F ZNDuality.χ at h1
  rw [sum_three] at h1
  simp only [mul_zero, mul_one, one_mul, AddChar.map_zero_eq_one, h2] at h1
  have hsum : ZMod.stdAddChar (1 : ZMod 3) * w 1 + ZMod.stdAddChar (2 : ZMod 3) * w 1 = -w 1 := by
    rw [← add_mul, std_three]; ring
  have hs := ZNDuality.sqrtN_ne (N := 3)
  have h0 : w 0 = w 1 * (1 + ((Real.sqrt (3 : ℕ) : ℝ) : ℂ)) := by
    have e : w 0 + ZMod.stdAddChar (1 : ZMod 3) * w 1 + ZMod.stdAddChar (2 : ZMod 3) * w 1 = w 0 - w 1 := by
      rw [add_assoc, hsum]; ring
    rw [e] at h1
    field_simp at h1
    linear_combination h1
  intro a
  have ha : a = 0 ∨ a = 1 ∨ a = 2 := by revert a; decide
  rcases ha with rfl | rfl | rfl
  · rw [h0]; simp [ZNDuality.wP]
  · simp [ZNDuality.wP]
  · rw [h2]; simp [ZNDuality.wP, show (2 : ZMod 3) ≠ 0 by decide]

/-- **On `ℤ₃` the Villain weight at `τ = 1` is the Wilson weight at its self-dual point, up to scale.** -/
theorem villain_three_eq_wilson {K : ℝ} (hK : K = 2 / 3 * Real.log (1 + Real.sqrt 3)) :
    ZNDuality.villain 3 1 = (ZNDuality.villain 3 1 1 * ((Real.exp (K / 2) : ℝ) : ℂ)) • ZNDuality.wilson 3 K := by
  have hsd : ZNDuality.F 1 (ZNDuality.villain 3 1) = ZNDuality.villain 3 1 := funext ZNDuality.villain_selfDual
  have hv := selfDual_three hsd
  have hw := ZNDuality.wilson_three_eq hK
  funext a
  rw [hv a, hw]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← mul_assoc, mul_assoc (ZNDuality.villain 3 1 1), ← Complex.ofReal_mul, ← Real.exp_add,
    show K / 2 + -K / 2 = 0 by ring, Real.exp_zero]
  simp

end YangMills.DiagonalBisector
