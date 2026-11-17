import Mathlib
import YMGap.EvenOddTrace

/-!
# The horizons and the orbits on the trace route: doubling and tripling (2026-11-17)

## Where this comes from

Tom, 2026-11-17, on the two inputs of the time-defect route (`OpeningTrace`, `OpeningGrowth`, `OpeningSize`): "its
cubic and hexagonal that are both there the real and the imaginary and they swap"; asked which swap: "the horizons
and the orbits of the kerr"; "Yes, write it".

The record under those words. `YMGap/HorizonFlip.lean`: the radius is an eigenvalue of the transfer step, the outer
horizon is the vacuum and the inner one the edge of the excited spectrum, the spin `a/M` is the contraction factor;
its "What is not here" says the orbits are not stated. rh-lean `intake/raw/plans_2026-11-16/shell_ladder/` (`hecke_forms`:
on the two roots of a Hecke factor the square form `x² + y²` is the winding-two trace and the hexagonal form
`x² + xy + y²` is the value at `p²`; the ladder values `4cos²(π/n)` are `2` at order 4 and `3` at order 6) and
`modular_bootstrap/Midpoint.lean` (`cubic_hexagonal_hole`). `YMGap/EvenOddTrace.lean`: the even and the odd trace of
two copies. This file states the orbits, and the tripling that goes with them, next to the doubling.

## What is here

**1. Two eigenvalues are two horizons.** For `x, y > 0` (the two eigenvalues of a transfer step to the power of
the time period) put `2M = x + y`, `a² = xy`.

* `horizon_factor`: `r² − 2Mr + a² = (r − x)(r − y)`: the horizons are the eigenvalues.
* `ladder x y = (x + y)²/(xy) = 4M²/a²`; `ladder_ge_four`, `ladder_eq_four_iff`: it is at least `4`, the edge of
  the ladder, with equality exactly when the eigenvalues coincide (the extremal hole, `a = M`).
* **`even_form`**, **`square_form`**, **`cubic_form`**: in units of the odd trace `xy`, the even trace
  `x² + xy + y²` is `s − 1`, the doubled trace `x² + y²` is `s − 2`, and the tripled trace `x³ + y³` is `(s − 3)`
  times the trace `x + y`. The subtractions `1, 2, 3` are the ladder values of the orders `3, 4, 6`.
* **`double_ratio`**, **`triple_ratio`**: `Z(2N)/Z(N)² = 1 − ½(a/M)²` and `Z(3N)/Z(N)³ = 1 − ¾(a/M)²`.
* `exists_param`, `sum_param`, `pow_sum_param`, **`spin_param`**: `x = g e^τ`, `y = g e^{−τ}`, the `k`-th power sum
  is `g^k · 2cosh(kτ)`, and `a²/M² = 1/cosh² τ`. With `x/y = e^{Nm}` (`m` the gap of the step) `τ = Nm/2`.

**2. The cubic at a real and at an imaginary angle: the orbits.**

* `cheb3 u = u³ − 3u`; **`cheb3_cos`**: `cheb3 (2cos φ) = 2cos 3φ`; **`cheb3_cosh`**: `cheb3 (2cosh τ) = 2cosh 3τ`.
* `kerrHorizon M a² r = r² − 2Mr + a²`; `PhotonOrbit M a² r`: `r (r − 3M)² = 4a²M`, the square of
  `r^{3/2} − 3M r^{1/2} ± 2a M^{1/2} = 0`, the condition for a circular photon orbit in the equatorial plane of a
  Kerr hole (both senses of rotation). This is the formula with these symbols; no metric is in this file.
* **`photonOrbit_of_angle`**: if `cos² 3φ = a²/M²` then `r = 4M cos² φ` is a photon orbit: the orbit solves the
  cubic at a real angle. **`triple_param`**: the tripled trace is `g³ · cheb3 (2cosh τ)`: the same cubic at the
  imaginary angle. **`orbit_param`**: for the hole of two eigenvalues the two angles are tied by
  `cos² 3φ · cosh² τ = 1`.
* `schwarzschild_horizon`, `schwarzschild_orbit`, `ladder_two`, `ladder_three`: at zero spin the horizon is at
  `2M` and the orbit at `3M`, the ladder values of the orders 4 and 6 (inner cubic, outer hexagonal).
* **`extremal_meet`**, `extremal_retrograde`: at `a = M` the horizon and one orbit are both at `M`; the other
  orbit is at `4M`, the edge of the ladder.

**3. Any finite spectrum: the tripling defect against the doubling defect.**

* `power_sums`: for nonnegative numbers, `Σx³ ≤ (Σx)(Σx²)` and `3(Σx)(Σx²) ≤ (Σx)³ + 2Σx³`.
* `p3 S n = 3 log Z(n) − log Z(3n)`; `Z_three_mul_le`, `Z_three_mul_le_cube`, `p3_nonneg`.
* **`triple_ge`**, **`triple_le`**: `2 Z O ≤ Z(n)³ − Z(3n) ≤ 3 Z O`, with `O` the odd trace of
  `EvenOddTrace`. For two eigenvalues the upper bound is an equality (`cubic_form`).
* `exp_neg_p`, `exp_neg_p3`; **`defect_between`**: `1 − e^{−p} ≤ 1 − e^{−p₃} ≤ (3/2)(1 − e^{−p})`; `p_le_p3`.
  With `s = Z(n)²/O(n)` this reads: the doubling loses exactly `2/s` and the tripling between `2/s` and `3/s`.

## What this gives and what it does not

The doubling (the square form, the horizon equation, order 4) and the tripling (the hexagonal form, the orbit
equation, order 6) measure the same quantity, the odd trace over the squared trace, within the factor `3/2`. So a
recursion on triplings has an input of the same size as the recursion on doublings; the submission's blocking step
is odd and at least 3, and the trace route so far uses doublings only.

It does not give input (a) (`OpeningTrace.DiagonalGrowth`) or `OpeningGrowth.DiagonalSquare`: nothing here says how
the defect at a larger spatial side compares with the defect at a smaller one. No recursion for the tripling defect
is proved here (the counterpart of `Spectrum.p_double_le`). The Kerr reading is exact for two eigenvalues; for a
longer spectrum the statements of part 3 hold and the horizon and the orbit are not defined.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.KerrOrbits

open Finset YangMills.TraceConcentration YangMills.EvenOddTrace

/-! ## 1. Two eigenvalues are two horizons -/

section Two

variable {x y : ℝ}

/-- The mass: half the trace. -/
def mass (x y : ℝ) : ℝ := (x + y) / 2

/-- The spin squared: the odd trace of two copies. -/
def spinSq (x y : ℝ) : ℝ := x * y

/-- The horizon function `r² − 2Mr + a²`. -/
def kerrHorizon (M aSq r : ℝ) : ℝ := r ^ 2 - 2 * M * r + aSq

/-- The horizons are the two eigenvalues. -/
theorem horizon_factor (r : ℝ) : kerrHorizon (mass x y) (spinSq x y) r = (r - x) * (r - y) := by
  unfold kerrHorizon mass spinSq; ring

/-- The ladder value `s = 4M²/a²` of the pair. -/
def ladder (x y : ℝ) : ℝ := (x + y) ^ 2 / (x * y)

/-- The ladder value is at least `4`, the edge of the ladder. -/
theorem ladder_ge_four (hx : 0 < x) (hy : 0 < y) : 4 ≤ ladder x y := by
  unfold ladder
  rw [le_div_iff₀ (mul_pos hx hy)]
  nlinarith [sq_nonneg (x - y)]

/-- It is `4` exactly when the eigenvalues coincide: the extremal hole. -/
theorem ladder_eq_four_iff (hx : 0 < x) (hy : 0 < y) : ladder x y = 4 ↔ x = y := by
  unfold ladder
  rw [div_eq_iff (mul_pos hx hy).ne']
  constructor
  · intro h
    have h2 : (x - y) ^ 2 = 0 := by nlinarith
    have h3 : x - y = 0 := by simpa using h2
    linarith
  · rintro rfl; ring

/-- The even trace of two copies is `s − 1` in units of the odd trace: the hexagonal form. -/
theorem even_form (hxy : x * y ≠ 0) : x ^ 2 + x * y + y ^ 2 = (ladder x y - 1) * (x * y) := by
  unfold ladder; rw [sub_mul, div_mul_cancel₀ _ hxy]; ring

/-- The doubled trace is `s − 2` in units of the odd trace: the square form. -/
theorem square_form (hxy : x * y ≠ 0) : x ^ 2 + y ^ 2 = (ladder x y - 2) * (x * y) := by
  unfold ladder; rw [sub_mul, div_mul_cancel₀ _ hxy]; ring

/-- The tripled trace is `s − 3` in units of the odd trace, times the trace. -/
theorem cubic_form (hxy : x * y ≠ 0) : x ^ 3 + y ^ 3 = (ladder x y - 3) * (x * y) * (x + y) := by
  unfold ladder; rw [sub_mul, div_mul_cancel₀ _ hxy]; ring

/-- **The doubling**: `Z(2N)/Z(N)² = 1 − ½ (a/M)²`. -/
theorem double_ratio (hx : 0 < x) (hy : 0 < y) :
    (x ^ 2 + y ^ 2) / (x + y) ^ 2 = 1 - spinSq x y / (2 * mass x y ^ 2) := by
  unfold spinSq mass
  have h : x + y ≠ 0 := (add_pos hx hy).ne'
  field_simp
  ring

/-- **The tripling**: `Z(3N)/Z(N)³ = 1 − ¾ (a/M)²`. -/
theorem triple_ratio (hx : 0 < x) (hy : 0 < y) :
    (x ^ 3 + y ^ 3) / (x + y) ^ 3 = 1 - 3 * spinSq x y / (4 * mass x y ^ 2) := by
  unfold spinSq mass
  have h : x + y ≠ 0 := (add_pos hx hy).ne'
  field_simp
  ring

/-- Two positive numbers are `g e^τ` and `g e^{−τ}`. -/
theorem exists_param (hx : 0 < x) (hy : 0 < y) :
    ∃ g τ : ℝ, 0 < g ∧ x = g * Real.exp τ ∧ y = g * Real.exp (-τ) := by
  refine ⟨Real.exp ((Real.log x + Real.log y) / 2), (Real.log x - Real.log y) / 2, Real.exp_pos _, ?_, ?_⟩
  · have h : (Real.log x + Real.log y) / 2 + (Real.log x - Real.log y) / 2 = Real.log x := by ring
    rw [← Real.exp_add, h, Real.exp_log hx]
  · have h : (Real.log x + Real.log y) / 2 + -((Real.log x - Real.log y) / 2) = Real.log y := by ring
    rw [← Real.exp_add, h, Real.exp_log hy]

/-- The `k`-th power sum of the pair is `g^k · 2cosh(kτ)`. -/
theorem pow_sum_param (g τ : ℝ) (k : ℕ) :
    (g * Real.exp τ) ^ k + (g * Real.exp (-τ)) ^ k = g ^ k * (2 * Real.cosh (k * τ)) := by
  have h : (k : ℝ) * -τ = -(k * τ) := by ring
  rw [Real.cosh_eq, mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul, h]
  ring

/-- The trace of the pair is `g · 2cosh τ`. -/
theorem sum_param (g τ : ℝ) : g * Real.exp τ + g * Real.exp (-τ) = g * (2 * Real.cosh τ) := by
  rw [Real.cosh_eq]; ring

/-- The odd trace of the pair is `g²`. -/
theorem prod_param (g τ : ℝ) : g * Real.exp τ * (g * Real.exp (-τ)) = g ^ 2 := by
  have h : Real.exp τ * Real.exp (-τ) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc g * Real.exp τ * (g * Real.exp (-τ)) = g ^ 2 * (Real.exp τ * Real.exp (-τ)) := by ring
    _ = g ^ 2 := by rw [h, mul_one]

/-- **The spin is `1/cosh τ`**: `a²/M² = 1/cosh² τ`. -/
theorem spin_param {g : ℝ} (hg : 0 < g) (τ : ℝ) :
    spinSq (g * Real.exp τ) (g * Real.exp (-τ)) / mass (g * Real.exp τ) (g * Real.exp (-τ)) ^ 2 =
      1 / Real.cosh τ ^ 2 := by
  unfold spinSq mass
  rw [prod_param, sum_param]
  have hc : Real.cosh τ ≠ 0 := (Real.cosh_pos τ).ne'
  have hg' : g ≠ 0 := hg.ne'
  field_simp

end Two

/-! ## 2. The cubic at a real and at an imaginary angle: the orbits -/

section Orbits

/-- The cubic `u³ − 3u`. -/
def cheb3 (u : ℝ) : ℝ := u ^ 3 - 3 * u

/-- At a real angle: `cheb3 (2cos φ) = 2cos 3φ`. -/
theorem cheb3_cos (φ : ℝ) : cheb3 (2 * Real.cos φ) = 2 * Real.cos (3 * φ) := by
  rw [Real.cos_three_mul]; unfold cheb3; ring

/-- At an imaginary angle: `cheb3 (2cosh τ) = 2cosh 3τ`. -/
theorem cheb3_cosh (τ : ℝ) : cheb3 (2 * Real.cosh τ) = 2 * Real.cosh (3 * τ) := by
  rw [Real.cosh_three_mul]; unfold cheb3; ring

/-- A circular photon orbit in the equatorial plane of a Kerr hole of mass `M` and spin squared `a²`, in either
sense: `r (r − 3M)² = 4a²M`, the square of `r^{3/2} − 3M r^{1/2} ± 2a M^{1/2} = 0`. -/
def PhotonOrbit (M aSq r : ℝ) : Prop := r * (r - 3 * M) ^ 2 = 4 * aSq * M

/-- **The orbit solves the cubic at a real angle**: if `cos² 3φ = a²/M²` then `r = 4M cos² φ` is a photon
orbit. -/
theorem photonOrbit_of_angle {M aSq φ : ℝ} (hM : M ≠ 0) (h : Real.cos (3 * φ) ^ 2 = aSq / M ^ 2) :
    PhotonOrbit M aSq (4 * M * Real.cos φ ^ 2) := by
  unfold PhotonOrbit
  have h1 : 4 * M * Real.cos φ ^ 2 * (4 * M * Real.cos φ ^ 2 - 3 * M) ^ 2 =
      M ^ 3 * cheb3 (2 * Real.cos φ) ^ 2 := by
    unfold cheb3; ring
  rw [h1, cheb3_cos, mul_pow, h]
  field_simp
  ring

/-- **The tripled trace is the same cubic at the imaginary angle**: `x³ + y³ = g³ · cheb3 (2cosh τ)`. -/
theorem triple_param (g τ : ℝ) :
    (g * Real.exp τ) ^ 3 + (g * Real.exp (-τ)) ^ 3 = g ^ 3 * cheb3 (2 * Real.cosh τ) := by
  rw [cheb3_cosh]
  have h := pow_sum_param g τ 3
  simpa using h

/-- **The two angles of the hole of two eigenvalues**: with `x = g e^τ`, `y = g e^{−τ}`, a real angle `φ` with
`cos² 3φ · cosh² τ = 1` gives a photon orbit at `r = 4M cos² φ`. -/
theorem orbit_param {g : ℝ} (hg : 0 < g) (τ φ : ℝ) (h : Real.cos (3 * φ) ^ 2 * Real.cosh τ ^ 2 = 1) :
    PhotonOrbit (mass (g * Real.exp τ) (g * Real.exp (-τ))) (spinSq (g * Real.exp τ) (g * Real.exp (-τ)))
      (4 * mass (g * Real.exp τ) (g * Real.exp (-τ)) * Real.cos φ ^ 2) := by
  have hc : Real.cosh τ ≠ 0 := (Real.cosh_pos τ).ne'
  have hM : mass (g * Real.exp τ) (g * Real.exp (-τ)) ≠ 0 := by
    unfold mass
    rw [sum_param]
    have := Real.cosh_pos τ
    positivity
  refine photonOrbit_of_angle hM ?_
  rw [spin_param hg τ, eq_div_iff (pow_ne_zero 2 hc)]
  exact h

/-- At zero spin the horizon is at `2M`. -/
theorem schwarzschild_horizon (M : ℝ) : kerrHorizon M 0 (2 * M) = 0 := by
  unfold kerrHorizon; ring

/-- At zero spin the photon orbit is at `3M`. -/
theorem schwarzschild_orbit (M : ℝ) : PhotonOrbit M 0 (3 * M) := by
  unfold PhotonOrbit; ring

/-- The ladder value of the order 4 is `2`. -/
theorem ladder_two : 4 * Real.cos (Real.pi / 4) ^ 2 = 2 := by
  rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-- The ladder value of the order 6 is `3`. -/
theorem ladder_three : 4 * Real.cos (Real.pi / 6) ^ 2 = 3 := by
  rw [Real.cos_pi_div_six, div_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-- **At the extremal spin the horizon and an orbit meet at `M`.** -/
theorem extremal_meet (M : ℝ) : kerrHorizon M (M ^ 2) M = 0 ∧ PhotonOrbit M (M ^ 2) M := by
  refine ⟨?_, ?_⟩
  · unfold kerrHorizon; ring
  · unfold PhotonOrbit; ring

/-- At the extremal spin the other orbit is at `4M`. -/
theorem extremal_retrograde (M : ℝ) : PhotonOrbit M (M ^ 2) (4 * M) := by
  unfold PhotonOrbit; ring

end Orbits

/-! ## 3. Any finite spectrum: the tripling defect against the doubling defect -/

section Spectrum

/-- Power sums of nonnegative numbers: `Σx² ≤ (Σx)²`, `Σx³ ≤ (Σx)(Σx²)`, and
`3(Σx)(Σx²) ≤ (Σx)³ + 2Σx³`. -/
lemma power_sums {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    0 ≤ ∑ i ∈ s, f i ∧ 0 ≤ ∑ i ∈ s, f i ^ 2 ∧
      ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 ∧
      ∑ i ∈ s, f i ^ 3 ≤ (∑ i ∈ s, f i) * ∑ i ∈ s, f i ^ 2 ∧
      3 * ((∑ i ∈ s, f i) * ∑ i ∈ s, f i ^ 2) ≤ (∑ i ∈ s, f i) ^ 3 + 2 * ∑ i ∈ s, f i ^ 3 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    have e1 : 0 ≤ f a * ∑ i ∈ s, f i := mul_nonneg ha0 h1
    have e2 : 0 ≤ f a * ∑ i ∈ s, f i ^ 2 := mul_nonneg ha0 h2
    have e3 : 0 ≤ f a ^ 2 * ∑ i ∈ s, f i := mul_nonneg (sq_nonneg _) h1
    have e4 : 0 ≤ f a * ((∑ i ∈ s, f i) ^ 2 - ∑ i ∈ s, f i ^ 2) := mul_nonneg ha0 (sub_nonneg.mpr h3)
    refine ⟨add_nonneg ha0 h1, add_nonneg (sq_nonneg _) h2, ?_, ?_, ?_⟩
    · nlinarith
    · nlinarith
    · nlinarith

variable {ι : Type*} [Fintype ι] (S : Spectrum ι)

lemma Z_three_mul (n : ℕ) : S.Z (3 * n) = ∑ i, (S.lam i ^ n) ^ 3 := by
  unfold Spectrum.Z
  exact Finset.sum_congr rfl fun i _ => by rw [mul_comm, pow_mul]

/-- The tripling defect `3 log Z(n) − log Z(3n)`. -/
def p3 (n : ℕ) : ℝ := 3 * Real.log (S.Z n) - Real.log (S.Z (3 * n))

/-- `Z(3n) ≤ Z(n) Z(2n)`. -/
theorem Z_three_mul_le (n : ℕ) : S.Z (3 * n) ≤ S.Z n * S.Z (2 * n) := by
  have h := (power_sums Finset.univ (fun i => S.lam i ^ n) fun i _ => pow_nonneg (S.nonneg i) n).2.2.2.1
  rw [Z_three_mul S n, S.Z_two_mul]
  exact h

/-- `Z(3n) ≤ Z(n)³`. -/
theorem Z_three_mul_le_cube (n : ℕ) : S.Z (3 * n) ≤ S.Z n ^ 3 := by
  have h1 := Z_three_mul_le S n
  have h2 := S.Z_two_mul_le_sq n
  have hZ := S.Z_pos n
  nlinarith [mul_le_mul_of_nonneg_left h2 hZ.le]

/-- The tripling defect is nonnegative. -/
theorem p3_nonneg (n : ℕ) : 0 ≤ p3 S n := by
  unfold p3
  have hZ := S.Z_pos n
  have h : Real.log (S.Z (3 * n)) ≤ Real.log (S.Z n ^ 3) :=
    Real.log_le_log (S.Z_pos _) (Z_three_mul_le_cube S n)
  rw [Real.log_pow] at h
  push_cast at h
  linarith

/-- **The tripling from below**: `2 Z O ≤ Z(n)³ − Z(3n)`. -/
theorem triple_ge (n : ℕ) : 2 * S.Z n * oddTr S n ≤ S.Z n ^ 3 - S.Z (3 * n) := by
  have h := Z_three_mul_le S n
  unfold oddTr
  nlinarith

/-- **The tripling from above**: `Z(n)³ − Z(3n) ≤ 3 Z O`. For two eigenvalues it is an equality
(`cubic_form`). -/
theorem triple_le (n : ℕ) : S.Z n ^ 3 - S.Z (3 * n) ≤ 3 * S.Z n * oddTr S n := by
  have h := (power_sums Finset.univ (fun i => S.lam i ^ n) fun i _ => pow_nonneg (S.nonneg i) n).2.2.2.2
  rw [← Z_three_mul S n, ← S.Z_two_mul] at h
  have hZ : S.Z n = ∑ i, S.lam i ^ n := rfl
  rw [← hZ] at h
  unfold oddTr
  nlinarith

/-- `e^{−p} = Z(2n)/Z(n)²`. -/
theorem exp_neg_p (n : ℕ) : Real.exp (-(S.p n)) = S.Z (2 * n) / S.Z n ^ 2 := by
  have hZ := S.Z_pos n
  have h : 2 * Real.log (S.Z n) = Real.log (S.Z n ^ 2) := by rw [Real.log_pow]; norm_num
  unfold Spectrum.p
  rw [neg_sub, Real.exp_sub, Real.exp_log (S.Z_pos _), h, Real.exp_log (pow_pos hZ 2)]

/-- `e^{−p₃} = Z(3n)/Z(n)³`. -/
theorem exp_neg_p3 (n : ℕ) : Real.exp (-(p3 S n)) = S.Z (3 * n) / S.Z n ^ 3 := by
  have hZ := S.Z_pos n
  have h : 3 * Real.log (S.Z n) = Real.log (S.Z n ^ 3) := by rw [Real.log_pow]; norm_num
  unfold p3
  rw [neg_sub, Real.exp_sub, Real.exp_log (S.Z_pos _), h, Real.exp_log (pow_pos hZ 3)]

/-- **The tripling defect lies between the doubling defect and `3/2` of it**:
`1 − e^{−p} ≤ 1 − e^{−p₃} ≤ (3/2)(1 − e^{−p})`. -/
theorem defect_between (n : ℕ) :
    1 - Real.exp (-(S.p n)) ≤ 1 - Real.exp (-(p3 S n)) ∧
      1 - Real.exp (-(p3 S n)) ≤ 3 / 2 * (1 - Real.exp (-(S.p n))) := by
  have hZ := S.Z_pos n
  have hc : 0 < S.Z n ^ 3 := pow_pos hZ 3
  have h2 : 1 - Real.exp (-(S.p n)) = 2 * S.Z n * oddTr S n / S.Z n ^ 3 := by
    rw [exp_neg_p]; unfold oddTr; field_simp
  have h3 : 1 - Real.exp (-(p3 S n)) = (S.Z n ^ 3 - S.Z (3 * n)) / S.Z n ^ 3 := by
    rw [exp_neg_p3]; field_simp
  rw [h2, h3]
  refine ⟨?_, ?_⟩
  · exact div_le_div_of_nonneg_right (triple_ge S n) hc.le
  · rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hc.le
    have := triple_le S n
    linarith

/-- The doubling defect is at most the tripling defect. -/
theorem p_le_p3 (n : ℕ) : S.p n ≤ p3 S n := by
  have h := (defect_between S n).1
  have h' : Real.exp (-(p3 S n)) ≤ Real.exp (-(S.p n)) := by linarith
  have := Real.exp_le_exp.mp h'
  linarith

end Spectrum

end YangMills.KerrOrbits

#print axioms YangMills.KerrOrbits.cubic_form
#print axioms YangMills.KerrOrbits.triple_ratio
#print axioms YangMills.KerrOrbits.spin_param
#print axioms YangMills.KerrOrbits.photonOrbit_of_angle
#print axioms YangMills.KerrOrbits.triple_param
#print axioms YangMills.KerrOrbits.orbit_param
#print axioms YangMills.KerrOrbits.extremal_meet
#print axioms YangMills.KerrOrbits.triple_ge
#print axioms YangMills.KerrOrbits.triple_le
#print axioms YangMills.KerrOrbits.defect_between
#print axioms YangMills.KerrOrbits.p_le_p3
