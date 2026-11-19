import Mathlib

/-!
# Wilton's congruence: `Δ ≡ η(z) η(23z)` mod 23 (2026-11-19)

## Where this comes from

Tom, 2026-11-19: "Through the theta series"; "Wilton mod 23 in Lean". The theta chain at 23
(`scratch_theta23/map23.out`, README "The theta chain at 23") runs Golay → Leech → Δ (sealed in rh-lean:
`TwoSheets.golay_theta_eq_leech`, `Θ_Λ = E₁₂ − (65520/691) Δ`) → the weight-one form `η(z) η(23z)` of the class group
of ℚ(√−23) → the three supersingular curves → the walk (`ThetaBrandt23`). The step from Δ to 23 is Wilton's
congruence, checked on LMFDB's data for `n ≤ 40` and not in Lean. Here it is.

## What is here

* **Exact, for every `n`.** `P N`, `P23 N`, `delta N = X · P N ²⁴`, `etaEta N = X · P N · P23 N` (the products cut at
  `N`). `one_sub_pow_23`: over `𝔽₂₃`, `(1 − Xᵏ)²³ = 1 − X^{23k}` (Frobenius, `sub_pow_char`). **`wilton`**: so
  `q ∏ (1 − qᵐ)²⁴ = q ∏ (1 − qᵐ) · ∏ (1 − qᵐ)²³ = q ∏ (1 − qᵐ)(1 − q^{23m})` over `𝔽₂₃`, at every `N`.
  `tau n`, `etaCoeff n`: the coefficients of `qⁿ`; **`tau_mod_23`**: `τ(n) ≡ a_n(η(z) η(23z))` mod 23 for every `n`.
* **On the numbers, by the kernel.** Truncated products as coefficient lists (`mulT`, `prodT`, `deltaT`, `etaEtaT`).
  **`tau_lmfdb`**: `τ(1) … τ(30)` are LMFDB's `1.12.a.a`; **`etaEta_lmfdb`**: the coefficients of `η(z) η(23z)` are
  LMFDB's `23.1.b.a`; `wilton_numbers`.
* **The class group.** `Q1 = x² + xy + 6y²`, `Q2 = 2x² + xy + 3y²`, the two classes of forms of discriminant −23 up to
  inverse; `Q1_box`, `Q2_box` (the boxes hold every representation of `n ≤ 30`); **`etaEta_classGroup`**:
  `2 a_n = r_{Q₁}(n) − r_{Q₂}(n)` for `1 ≤ n ≤ 30`.

So, in Lean: Δ is the theta series of the class group of ℚ(√−23) mod 23 (exactly, for every `n`, against the
product `η(z) η(23z)`; and on the numbers, the product is the forms' theta difference to `n = 30`).

## What is not here

* `η(z) η(23z) = ½ (θ_{Q₁} − θ_{Q₂})` for every `n` (Hecke's theorem on weight-one theta series); here to `n = 30`.
* The equality of the two layers' coefficients: `tau`, `etaCoeff` are polynomial coefficients, `deltaT`, `etaEtaT`
  lists; both compute the same products, and no lemma here joins them.
* The reduction of the CM curves of ℚ(√−23) onto the supersingular ones (`map23.out`: `H₋₂₃ ≡ (x − 3)(x − 19)²`).
* Anything about the transfer step of their theory.
-/

set_option autoImplicit false

namespace YangMills.Wilton23

open Polynomial

/-! ## Exact, at every truncation -/

section Exact

noncomputable section

/-- `∏_{m=1}^{N} (1 − X^m)`, the Euler product cut at `N`. -/
def P (N : ℕ) : ℤ[X] := ∏ m ∈ Finset.range N, (1 - X ^ (m + 1))

/-- `∏_{m=1}^{N} (1 − X^{23m})`. -/
def P23 (N : ℕ) : ℤ[X] := ∏ m ∈ Finset.range N, (1 - X ^ (23 * (m + 1)))

/-- `Δ = q ∏ (1 − qᵐ)²⁴`, cut at `N`. -/
def delta (N : ℕ) : ℤ[X] := X * P N ^ 24

/-- `η(z) η(23z) = q ∏ (1 − qᵐ)(1 − q^{23m})`, cut at `N`. -/
def etaEta (N : ℕ) : ℤ[X] := X * P N * P23 N

instance : Fact (Nat.Prime 23) := ⟨by norm_num⟩

/-- Frobenius over `𝔽₂₃`: `(1 − Xᵏ)²³ = 1 − X^{23k}`. -/
theorem one_sub_pow_23 (k : ℕ) : ((1 : (ZMod 23)[X]) - X ^ k) ^ 23 = 1 - X ^ (23 * k) := by
  rw [sub_pow_char, one_pow, ← pow_mul, mul_comm]

/-- **Wilton's congruence, at every truncation**: `q ∏ (1 − qᵐ)²⁴ = q ∏ (1 − qᵐ)(1 − q^{23m})` over `𝔽₂₃`. -/
theorem wilton (N : ℕ) :
    (delta N).map (Int.castRingHom (ZMod 23)) = (etaEta N).map (Int.castRingHom (ZMod 23)) := by
  simp only [delta, etaEta, P, P23, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_prod,
    Polynomial.map_sub, Polynomial.map_one, Polynomial.map_X]
  rw [show (24 : ℕ) = 1 + 23 from rfl, pow_add, pow_one, ← Finset.prod_pow]
  simp only [one_sub_pow_23]
  ring

/-- `τ(n)`, the coefficient of `qⁿ` in `Δ` (the product cut at `n` already holds every factor that reaches it). -/
def tau (n : ℕ) : ℤ := (delta n).coeff n

/-- The coefficient of `qⁿ` in `η(z) η(23z)`. -/
def etaCoeff (n : ℕ) : ℤ := (etaEta n).coeff n

/-- **`τ(n) ≡ a_n(η(z) η(23z))` mod 23, for every `n`.** -/
theorem tau_mod_23 (n : ℕ) : ((tau n : ℤ) : ZMod 23) = ((etaCoeff n : ℤ) : ZMod 23) := by
  have h := congrArg (fun p : (ZMod 23)[X] => p.coeff n) (wilton n)
  simpa only [Polynomial.coeff_map, eq_intCast, tau, etaCoeff] using h

end

end Exact

/-! ## On the numbers, `n ≤ 30` (computable truncated products, by the kernel) -/

section Numbers

/-- The product of two power series cut at `L` terms, as coefficient lists. -/
def mulT (L : ℕ) (a b : List ℤ) : List ℤ :=
  (List.range L).map fun k => ((List.range (k + 1)).map fun i => a.getD i 0 * b.getD (k - i) 0).sum

/-- The series `1`, cut at `L`. -/
def unitT (L : ℕ) : List ℤ := (List.range L).map fun i => if i = 0 then 1 else 0

/-- The series `1 − Xᵏ`, cut at `L`. -/
def oneSubT (L k : ℕ) : List ℤ := (List.range L).map fun i => if i = 0 then 1 else if i = k then -1 else 0

/-- `∏_{m < N} (1 − X^{f m})`, cut at `L`. -/
def prodT (L : ℕ) (f : ℕ → ℕ) (N : ℕ) : List ℤ :=
  (List.range N).foldl (fun acc m => mulT L acc (oneSubT L (f m))) (unitT L)

/-- `∏ (1 − Xᵐ)`, cut at 31 terms. -/
def eulerT : List ℤ := prodT 31 (· + 1) 30

/-- `∏ (1 − X^{23m})`, cut at 31 terms. -/
def euler23T : List ℤ := prodT 31 (fun m => 23 * (m + 1)) 30

/-- `Δ = q ∏ (1 − qᵐ)²⁴`, its first 31 coefficients (the 24th power by squarings). -/
def deltaT : List ℤ :=
  let p2 := mulT 31 eulerT eulerT
  let p4 := mulT 31 p2 p2
  let p8 := mulT 31 p4 p4
  let p16 := mulT 31 p8 p8
  0 :: mulT 31 p16 p8

/-- `η(z) η(23z) = q ∏ (1 − qᵐ)(1 − q^{23m})`, its first 31 coefficients. -/
def etaEtaT : List ℤ := 0 :: mulT 31 eulerT euler23T

/-- **`τ(1) … τ(30)` are LMFDB's `1.12.a.a`** (`scratch_theta23/pull_2026-11-19.json`). -/
theorem tau_lmfdb : (List.range 30).map (fun n => deltaT.getD (n + 1) 0) =
    [1, -24, 252, -1472, 4830, -6048, -16744, 84480, -113643, -115920, 534612, -370944, -577738, 401856, 1217160, 987136, -6905934, 2727432, 10661420, -7109760, -4219488, -12830688, 18643272, 21288960, -25499225, 13865712, -73279080, 24647168, 128406630, -29211840] := by
  decide +kernel

/-- **The coefficients of `η(z) η(23z)`, `n ≤ 30`, are LMFDB's `23.1.b.a`.** -/
theorem etaEta_lmfdb : (List.range 30).map (fun n => etaEtaT.getD (n + 1) 0) =
    [1, -1, -1, 0, 0, 1, 0, 1, 0, 0, 0, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1, -1, 1, 1, 1, 0, -1, 0] := by
  decide +kernel

/-- **Wilton on the numbers**: `τ(n) − a_n` is divisible by 23 for `n ≤ 30`. -/
theorem wilton_numbers : ∀ n ∈ List.range 31, (deltaT.getD n 0 - etaEtaT.getD n 0) % 23 = 0 := by
  decide +kernel

/-! ### The class group of ℚ(√−23): `η(z) η(23z) = ½ (θ_{Q₁} − θ_{Q₂})` -/

/-- The principal form of discriminant −23. -/
def Q1 (x y : ℤ) : ℤ := x ^ 2 + x * y + 6 * y ^ 2

/-- The other class (with its inverse `2x² − xy + 3y²`, which has the same theta series). -/
def Q2 (x y : ℤ) : ℤ := 2 * x ^ 2 + x * y + 3 * y ^ 2

/-- The integers `−r … r`. -/
def boxZ (r : ℕ) : List ℤ := (List.range (2 * r + 1)).map fun i => (i : ℤ) - r

/-- The number of `(x, y)` in the box `[−rx, rx] × [−ry, ry]` with `Q(x, y) = n`. -/
def repCount (Q : ℤ → ℤ → ℤ) (rx ry : ℕ) (n : ℤ) : ℕ :=
  ((boxZ rx).flatMap fun x => (boxZ ry).map fun y => Q x y).count n

/-- Every representation of `n ≤ 30` by `Q₁` has `|x| ≤ 6`, `|y| ≤ 2` (`4Q₁ = (2x + y)² + 23y²`). -/
theorem Q1_box (x y : ℤ) (h : Q1 x y ≤ 30) : (-6 ≤ x ∧ x ≤ 6) ∧ (-2 ≤ y ∧ y ≤ 2) := by
  unfold Q1 at h
  have hy : y ^ 2 ≤ 5 := by nlinarith [sq_nonneg (2 * x + y)]
  have hy' : -2 ≤ y ∧ y ≤ 2 := by constructor <;> nlinarith [sq_nonneg (y + 2), sq_nonneg (y - 2)]
  have hxy : (2 * x + y) ^ 2 ≤ 120 := by nlinarith [sq_nonneg y]
  refine ⟨⟨?_, ?_⟩, hy'⟩ <;> nlinarith [sq_nonneg (2 * x + y + 11), sq_nonneg (2 * x + y - 11)]

/-- Every representation of `n ≤ 30` by `Q₂` has `|x| ≤ 4`, `|y| ≤ 3` (`8Q₂ = (4x + y)² + 23y²`). -/
theorem Q2_box (x y : ℤ) (h : Q2 x y ≤ 30) : (-4 ≤ x ∧ x ≤ 4) ∧ (-3 ≤ y ∧ y ≤ 3) := by
  unfold Q2 at h
  have hy : y ^ 2 ≤ 10 := by nlinarith [sq_nonneg (4 * x + y)]
  have hy' : -3 ≤ y ∧ y ≤ 3 := by constructor <;> nlinarith [sq_nonneg (y + 4), sq_nonneg (y - 4)]
  have hxy : (4 * x + y) ^ 2 ≤ 240 := by nlinarith [sq_nonneg y]
  refine ⟨⟨?_, ?_⟩, hy'⟩ <;> nlinarith [sq_nonneg (4 * x + y + 16), sq_nonneg (4 * x + y - 16)]

/-- **`2 a_n(η(z) η(23z)) = r_{Q₁}(n) − r_{Q₂}(n)` for `1 ≤ n ≤ 30`**: the weight-one form is the theta series of
the class group of ℚ(√−23) (the boxes hold every representation, `Q1_box`, `Q2_box`). -/
theorem etaEta_classGroup : ∀ n ∈ List.range 30,
    2 * etaEtaT.getD (n + 1) 0 = (repCount Q1 6 2 (n + 1) : ℤ) - (repCount Q2 4 3 (n + 1) : ℤ) := by
  decide +kernel

end Numbers

end YangMills.Wilton23
