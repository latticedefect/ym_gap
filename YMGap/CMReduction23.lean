import YMGap.Level23

/-!
# CM reduction at 23: the class group of `ℚ(√−23)` lands on the three supersingular classes (2026-11-19)

## Where this comes from

Tom, 2026-11-19, the theta chain at 23 (`scratch_theta23/README.md`, "The theta chain at 23, from LMFDB"):
Golay → Leech → `Δ ≡ η(z)η(23z) mod 23` (`Wilton23`) → the three supersingular curves → the six lattices
(`ThetaBrandt23`). His ask: "CM reduction", the link `ℚ(√−23)` → the three curves. Receipts:
`scratch_cm23/cm23.sage`, `cm23.out`, `cm23_gz.sage`, `cm23_gz.out`.

## What is here

* **The reduction, exactly.** `H23` is the Hilbert class polynomial of discriminant `−23`, the monic cubic whose roots
  are the `j`-invariants of the three elliptic curves with CM by `ℤ[(1+√−23)/2]`, one per ideal class. It is data:
  Sage's `hilbert_class_polynomial(-23)`, not proved here to be that polynomial. **`H23_eq`**:
  `H₋₂₃ = (X − 3)(X − 19)² + 23·R` over `ℤ`, with `R = R23` explicit. So **`H23_mod23`**:
  `H₋₂₃ ≡ (X − 3)(X − 19)² mod 23`, and **`H23_mod23_ssJ23`**: `H₋₂₃ mod 23 = ∏ᵢ (X − ssJ23 i)^(cmMult i)`, with
  `ssJ23 = (0, 1728, 19)` of `Level23` and `cmMult = (0, 1, 2)`. The three classes reduce onto the supersingular
  classes of `Level23`: none at `j = 0`, one at `j = 1728`, two at `j = 19` (`cmMult_sum`: `0 + 1 + 2 = 3 = h(−23)`).
* **Gross–Zagier at the two special points.** **`H23_eval_zero`**: `H₋₂₃(0) = (5³·11·17)³`, so `23 ∤ H₋₂₃(0)`
  (`not_dvd_H23_eval_zero`). That is why `j = 0` gets nothing: by Gross–Zagier the primes of
  `N(j((1+√−23)/2))` are at most `3·23/4 < 23`. **`H23_eval_1728`**: `H₋₂₃(1728) = 7⁶·11⁴·19²·23`, with `23` exactly
  once (`not_sq_dvd_H23_eval_1728`), the simple root at `1728`; here the bound is `4·23/4 = 23` and it is reached.
* **The CM divisor on the walk (Gross's form).** `cmDiv = (0, 1, 2)` as a divisor on the three classes. Its part off
  the Eisenstein divisor (the masses `m = (2, 3, 6)`, `B₂ᵀ m = 3m` by Eichler) is **`cmCusp = 11·cmDiv − 3m =
  (−6, 2, 4)`**, of degree zero (`cmCusp_deg`). The Hecke correspondence acts on divisors by `B₂ᵀ`:
  `B₂ᵀ cmCusp = (4, 6, −10)` (`brandtT_cmCusp`), and **`cmCusp_golden`**: `(B₂ᵀ)² c + B₂ᵀ c = c`.
  **`cmCusp_cyclic`**: `c` and `B₂ᵀ c` are independent (the minor `−44 ≠ 0`), so `c` spans the golden plane under
  the Hecke operator: the CM divisor has a nonzero part on each of the two conjugate eigenvectors, eigenvalues
  `(−1 ± √5)/2`, which are `a₂` of the two conjugates of `23.2.a.a`. **`cmCusp_height`**: with Gross's weights
  `w = |Aut|/2 = (3, 2, 1)`, `⟨c, c⟩ = 132 = 11·12`.

## What it does not do

* `cmCusp_golden` is no extra fact: at 23 the degree-zero divisors are the whole golden plane (it has dimension
  `3 − 1 = 2`, and `brandt23_golden` transposed is `(B₂ᵀ)² + B₂ᵀ = 1 + m 𝟙ᵀ`). The content is the reduction vector
  `(0, 1, 2)`, its Gross–Zagier values, and that it is cyclic.
* `H23` is not proved to be the class polynomial, and the reduction `j ↦ j mod 𝔓` is not formalised: the theorems are
  identities of integer polynomials and integer vectors. The L-value reading (Gross's formula,
  `⟨c_f, c_f⟩ ∝ L(f, 1) L(f ⊗ χ₋₂₃, 1)`) is not checked here; at `p = 23 ∣ D` its hypotheses are not verified.
* Nothing here touches `wordLossContraction`. This is the class side at 23; the join from their transfer step to the
  class side is still open.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.CMReduction23

open Polynomial YangMills.Level23

/-- **The Hilbert class polynomial of discriminant `−23`** (data: Sage's `hilbert_class_polynomial(-23)`). -/
def H23 : ℤ[X] := X ^ 3 + 3491750 * X ^ 2 - 5151296875 * X + 12771880859375

/-- The quotient: `H₋₂₃ − (X − 3)(X − 19)² = 23·R`. -/
def R23 : ℤ[X] := 151817 * X ^ 2 - 223969450 * X + 555299167846

/-- **`H₋₂₃ = (X − 3)(X − 19)² + 23·R` over `ℤ`.** -/
theorem H23_eq : H23 = (X - 3) * (X - 19) ^ 2 + 23 * R23 := by
  unfold H23 R23; ring

theorem twentythree_eq_zero : (23 : (ZMod 23)[X]) = 0 := by
  have h : ((23 : ℕ) : (ZMod 23)[X]) = 0 := CharP.cast_eq_zero _ 23
  exact_mod_cast h

/-- **CM reduction at 23**: `H₋₂₃ ≡ (X − 3)(X − 19)² mod 23`. -/
theorem H23_mod23 : H23.map (Int.castRingHom (ZMod 23)) = (X - 3) * (X - 19) ^ 2 := by
  rw [H23_eq]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_ofNat, twentythree_eq_zero, zero_mul, add_zero]

/-- How many of the three classes reduce to `ssJ23 i`. -/
def cmMult : Fin 3 → ℕ := ![0, 1, 2]

/-- The three classes, counted: `0 + 1 + 2 = 3 = h(−23)`. -/
theorem cmMult_sum : ∑ i, cmMult i = 3 := by decide

/-- **The class group lands on the supersingular classes of `Level23`**:
`H₋₂₃ mod 23 = ∏ᵢ (X − ssJ23 i)^(cmMult i)`: none at `j = 0`, one at `1728`, two at `19`. -/
theorem H23_mod23_ssJ23 :
    H23.map (Int.castRingHom (ZMod 23)) = ∏ i, (X - C (ssJ23 i)) ^ cmMult i := by
  rw [H23_mod23, Fin.prod_univ_three]
  simp [ssJ23, cmMult]
  simp [← C_ofNat]

/-- **Gross–Zagier at `j = 0`**: `H₋₂₃(0) = (5³·11·17)³`. -/
theorem H23_eval_zero : H23.eval 0 = (5 ^ 3 * 11 * 17) ^ 3 := by
  simp [H23]

/-- `j = 0` gets none of the classes: `23 ∤ H₋₂₃(0)`. -/
theorem not_dvd_H23_eval_zero : ¬ (23 : ℤ) ∣ H23.eval 0 := by
  rw [H23_eval_zero]; decide

/-- **Gross–Zagier at `j = 1728`**: `H₋₂₃(1728) = 7⁶·11⁴·19²·23`. -/
theorem H23_eval_1728 : H23.eval 1728 = 7 ^ 6 * 11 ^ 4 * 19 ^ 2 * 23 := by
  simp [H23]

/-- `23` divides `H₋₂₃(1728)` exactly once: the simple root at `1728`. -/
theorem not_sq_dvd_H23_eval_1728 : ¬ (23 ^ 2 : ℤ) ∣ H23.eval 1728 := by
  rw [H23_eval_1728]; decide

/-- The CM divisor on the three classes, as integers. -/
def cmDiv : Fin 3 → ℤ := ![0, 1, 2]

/-- **The CM divisor off the Eisenstein divisor**: `11·cmDiv − 3·m = (−6, 2, 4)`. -/
def cmCusp : Fin 3 → ℤ := fun i => 11 * cmDiv i - 3 * (mass23 i : ℤ)

theorem cmCusp_eq : cmCusp = ![-6, 2, 4] := by
  funext i; fin_cases i <;> decide

theorem cmCusp_deg : ∑ i, cmCusp i = 0 := by
  rw [cmCusp_eq]; decide

/-- The Hecke correspondence on divisors: `(B₂ᵀ c)ᵢ = ∑ⱼ B₂(23) j i · cⱼ`. -/
def brandtT (c : Fin 3 → ℤ) : Fin 3 → ℤ := fun i => ∑ j, (brandt23 j i : ℤ) * c j

theorem brandtT_cmCusp : brandtT cmCusp = ![4, 6, -10] := by
  rw [cmCusp_eq]; funext i; fin_cases i <;> decide

/-- **The CM divisor is on the golden plane**: `(B₂ᵀ)² c + B₂ᵀ c = c`. -/
theorem cmCusp_golden : ∀ i, brandtT (brandtT cmCusp) i + brandtT cmCusp i = cmCusp i := by
  rw [brandtT_cmCusp, cmCusp_eq]; decide

/-- **The CM divisor is cyclic for the Hecke operator**: `c` and `B₂ᵀ c` are independent (minor `−44`). -/
theorem cmCusp_cyclic : cmCusp 0 * brandtT cmCusp 1 - cmCusp 1 * brandtT cmCusp 0 = -44 := by
  rw [brandtT_cmCusp, cmCusp_eq]; decide

/-- Gross's weights `|Aut E|/2`: `3` at `j = 0`, `2` at `1728`, `1` at `19`. -/
def grossWeight : Fin 3 → ℤ := ![3, 2, 1]

theorem grossWeight_mass : ∀ i, grossWeight i * (mass23 i : ℤ) = 6 := by decide

/-- **The height of the CM divisor**: `⟨c, c⟩ = ∑ wᵢ cᵢ² = 132 = 11·12`. -/
theorem cmCusp_height : ∑ i, grossWeight i * cmCusp i ^ 2 = 132 := by
  rw [cmCusp_eq]; decide

end YangMills.CMReduction23

end
