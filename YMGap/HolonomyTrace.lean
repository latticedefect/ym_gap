import Mathlib
import YMGap.TraceConcentration

/-!
# The holonomy trace: a confined partition function gives a gap (2026-11-16)

## Where this comes from

*The Hawking–Page transition at weak coupling* (hexagon:2611.00175v1, §2; read in full for the thesis's
Chapter 5 §5.5.5 items (xxix), (xxx)) starts from one fact. On a compact space Gauss's law admits only gauge
singlets, and the projection onto singlets is an integral over the holonomy `U` of the gauge field around the
thermal circle: `Z(x) = ∫ dU Tr(x^H Û)`. For letters (single-particle modes) with weights `x_a = x^{E_a}` the
trace at fixed holonomy is `exp Σ_n z_n |tr Uⁿ|²/n` with the **letter function** `z_n = Σ_a x_aⁿ`, the Haar
measure is `exp(−N² Σ_n |u_n|²/n)`, and at large `N` the integral over the moments `u_n` is Gaussian:

  `Z = ∏_n (1 − z_n)⁻¹`     while every `z_n < 1` (the confined phase).

The first factor diverges at `z_1 = 1`, the Hagedorn point. Below it the partition function is of order one: the
trace sits on the vacuum.

`YMGap/TraceConcentration.lean` proves the hypotheses of the doubling criterion for any finite spectrum, in terms
of the defect `p n = 2 log Z n − log Z (2n)`. This file joins the two: a trace that is dominated by a confined
holonomy integral has a small defect, concentrates on its largest eigenvalue, and has a gap equal to the lowest
letter energy.

## What is here

* `mode_factor`: the factor of one winding mode. With the Haar term `1` and the matter term `z < 1`,
  `∫ e^{−(1−z)(x² + y²)} / ∫ e^{−(x² + y²)} = 1/(1 − z)`, written with two real Gaussian integrals.
* `Letters`, `Letters.z`: finitely many letters with weights `x_a ≥ 0`; `z n = Σ_a x_aⁿ` is the letter function at
  time period `n` (the weight `x_a` raised to the period).
* `Letters.z_mul_le`: `z (k n) ≤ (z n)^k`: a letter that winds `k` times costs at least `k` single windings.
  `z_le_pow`: `z n ≤ (z 1)ⁿ`.
* `Letters.confined K n = ∏_{k=1}^{K} (1 − z (k n))⁻¹`: the confined partition function at time period `n`, with
  the first `K` windings. **`confined_le_exp`**: for `z n < 1` it is at most `exp(z n/(1 − z n)²)`, for every `K`.
* `Dominated L S n K`: the trace `S.Z n` of a spectrum is at most its largest term times `confined K n`.
* **`s_le_of_dominated`**, **`p_le_of_dominated`**: then the excited trace is at most `exp(B) − 1` and the
  doubling defect at most `2B`, with `B = z n/(1 − z n)²`. `p_le_quarter_of_dominated`: for `z n ≤ 1/32` the defect
  is at most `1/4`, the hypothesis of `Spectrum.ratio_pow_le` and `Spectrum.p_double_le`.
* **`ratio_pow_le_of_dominated`**: for `z n ≤ 1/16`, every other eigenvalue has `(λ_j/λ₁)ⁿ ≤ 8 z n`.
* **`ratio_le_of_dominated`**: if the letter function is at most `C rⁿ` with `r < 1` and the trace is dominated at
  every large period, then `λ_j/λ₁ ≤ r` for every other eigenvalue: **the gap is at least `−log r`, the lowest
  letter energy**. `ratio_le_max_letter` (with `r` a bound on the letter weights) and `ratio_le_z_one` (with
  `r = z 1 < 1`: anywhere below the Hagedorn point) are the two instances.

## What is not here

* **The hypothesis.** `Dominated` is not proved for any transfer operator of the Wilson theory. For the
  submission's construction it would be: the torus partition functions are traces of a positive transfer operator
  (PLAN.md, T6), and that trace over the gauge-invariant states is dominated by a confined holonomy integral with
  a letter function below one, uniformly along the continuum family (T8). Neither is shown. The paper's own
  statement is at zero coupling on a small sphere.
* The spectrum is finite, as in `TraceConcentration.lean`.
* The large-`N` Gaussian integral over all the moments, and the statistics sign `(−1)^{n+1}` of fermionic letters
  (a fermionic letter lowers the even windings, so the bound here, with every letter counted as bosonic, is the
  larger one).
* This is not a proof of `WordLossContraction`, the open statement of `YMGap/LossContraction.lean`.
-/

set_option autoImplicit false

namespace YangMills.HolonomyTrace

open Finset MeasureTheory

/-! ### One winding mode -/

/-- **The factor of one winding mode.** The mode `u = x + iy` has the Haar weight `e^{−|u|²}` and the matter
weight `e^{z|u|²}`; relative to the measure alone the integral is `1/(1 − z)`. It diverges at `z = 1`. -/
theorem mode_factor {z : ℝ} (hz : z < 1) :
    (∫ x : ℝ, Real.exp (-(1 - z) * x ^ 2)) ^ 2 / (∫ x : ℝ, Real.exp (-1 * x ^ 2)) ^ 2 = 1 / (1 - z) := by
  have h1 : (0 : ℝ) < 1 - z := by linarith
  rw [integral_gaussian, integral_gaussian, Real.sq_sqrt (div_nonneg Real.pi_pos.le h1.le),
    Real.sq_sqrt (div_nonneg Real.pi_pos.le (by norm_num))]
  have hpi := Real.pi_pos.ne'
  field_simp

/-! ### Letters and the confined partition function -/

/-- **Letters**: finitely many single-particle modes with weights `x_a ≥ 0` (for a thermal trace,
`x_a = e^{−E_a}` per unit of time). -/
structure Letters (α : Type*) [Fintype α] where
  x : α → ℝ
  nonneg : ∀ a, 0 ≤ x a

namespace Letters

variable {α : Type*} [Fintype α] (L : Letters α)

/-- **The letter function** at time period `n`: `z n = Σ_a x_aⁿ`. -/
def z (n : ℕ) : ℝ := ∑ a, L.x a ^ n

lemma z_nonneg (n : ℕ) : 0 ≤ L.z n := Finset.sum_nonneg fun a _ => pow_nonneg (L.nonneg a) n

/-- A sum of powers of nonnegative numbers is at most the power of the sum. -/
lemma sum_pow_le {ι : Type*} (T : Finset ι) (b : ι → ℝ) (hb : ∀ i ∈ T, 0 ≤ b i) (k : ℕ) (hk : 1 ≤ k) :
    ∑ i ∈ T, b i ^ k ≤ (∑ i ∈ T, b i) ^ k := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k _ ih =>
    have hS : 0 ≤ ∑ i ∈ T, b i := Finset.sum_nonneg hb
    calc ∑ i ∈ T, b i ^ (k + 1) = ∑ i ∈ T, b i ^ k * b i := by
          exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ ∑ i ∈ T, b i ^ k * ∑ j ∈ T, b j := by
          refine Finset.sum_le_sum fun i hi => ?_
          exact mul_le_mul_of_nonneg_left (Finset.single_le_sum hb hi) (pow_nonneg (hb i hi) k)
      _ = (∑ i ∈ T, b i ^ k) * ∑ j ∈ T, b j := by rw [Finset.sum_mul]
      _ ≤ (∑ i ∈ T, b i) ^ k * ∑ j ∈ T, b j := mul_le_mul_of_nonneg_right ih hS
      _ = (∑ i ∈ T, b i) ^ (k + 1) := by ring

/-- **A letter that winds `k` times costs at least `k` single windings**: `z (k n) ≤ (z n)^k`. -/
theorem z_mul_le (k n : ℕ) (hk : 1 ≤ k) : L.z (k * n) ≤ L.z n ^ k := by
  unfold z
  have e : ∑ a, L.x a ^ (k * n) = ∑ a, (L.x a ^ n) ^ k :=
    Finset.sum_congr rfl fun a _ => by rw [← pow_mul, mul_comm]
  rw [e]
  exact sum_pow_le univ _ (fun a _ => pow_nonneg (L.nonneg a) n) k hk

/-- `z n ≤ (z 1)ⁿ` for `n ≥ 1`: below the Hagedorn point the letter function decays geometrically in the period. -/
theorem z_le_pow (n : ℕ) (hn : 1 ≤ n) : L.z n ≤ L.z 1 ^ n := by
  have h := L.z_mul_le n 1 hn
  rwa [mul_one] at h

/-- **The confined partition function** at time period `n`, with the windings `1, …, K`:
`∏_{k=1}^{K} (1 − z (k n))⁻¹`. -/
noncomputable def confined (K n : ℕ) : ℝ := ∏ k ∈ range K, (1 - L.z ((k + 1) * n))⁻¹

/-- The bound of the confined partition function: `B n = z n/(1 − z n)²`. -/
noncomputable def B (n : ℕ) : ℝ := L.z n / (1 - L.z n) ^ 2

lemma B_nonneg (n : ℕ) : 0 ≤ L.B n := div_nonneg (L.z_nonneg n) (sq_nonneg _)

lemma z_winding_le (n k : ℕ) (hz : L.z n < 1) : L.z ((k + 1) * n) ≤ L.z n ^ (k + 1) ∧ L.z ((k + 1) * n) < 1 := by
  have h := L.z_mul_le (k + 1) n (Nat.succ_le_succ (Nat.zero_le k))
  refine ⟨h, lt_of_le_of_lt h ?_⟩
  exact pow_lt_one₀ (L.z_nonneg n) hz (Nat.succ_ne_zero k)

lemma confined_nonneg (K n : ℕ) (hz : L.z n < 1) : 0 ≤ L.confined K n :=
  Finset.prod_nonneg fun k _ => inv_nonneg.mpr (by linarith [(L.z_winding_le n k hz).2])

/-- A geometric partial sum: `Σ_{k<K} z^{k+1} ≤ z/(1 − z)` for `0 ≤ z < 1`. -/
lemma geom_le {z : ℝ} (h0 : 0 ≤ z) (h1 : z < 1) (K : ℕ) : ∑ k ∈ range K, z ^ (k + 1) ≤ z / (1 - z) := by
  have hne : z ≠ 1 := ne_of_lt h1
  have e : ∑ k ∈ range K, z ^ (k + 1) = z * ∑ k ∈ range K, z ^ k := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [e, geom_sum_eq hne K]
  have hd : (0 : ℝ) < 1 - z := by linarith
  have hK : 0 ≤ z ^ K := pow_nonneg h0 K
  have e2 : (z ^ K - 1) / (z - 1) = (1 - z ^ K) / (1 - z) := by
    rw [← neg_sub 1 (z ^ K), ← neg_sub 1 z, neg_div_neg_eq]
  rw [e2]
  calc z * ((1 - z ^ K) / (1 - z)) ≤ z * (1 / (1 - z)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) hd.le) h0
    _ = z / (1 - z) := by ring

/-- **The confined partition function is of order one below the Hagedorn point**:
`∏_{k=1}^{K} (1 − z (k n))⁻¹ ≤ exp(z n/(1 − z n)²)` for every `K`, when `z n < 1`. -/
theorem confined_le_exp (K n : ℕ) (hz : L.z n < 1) : L.confined K n ≤ Real.exp (L.B n) := by
  have h0 := L.z_nonneg n
  have hd : (0 : ℝ) < 1 - L.z n := by linarith
  have hfac : ∀ k ∈ range K,
      (1 - L.z ((k + 1) * n))⁻¹ ≤ Real.exp (L.z n ^ (k + 1) / (1 - L.z n)) := by
    intro k _
    obtain ⟨hle, hlt⟩ := L.z_winding_le n k hz
    have ha0 := L.z_nonneg ((k + 1) * n)
    have hda : (0 : ℝ) < 1 - L.z ((k + 1) * n) := by linarith
    have hpow1 : L.z n ^ (k + 1) ≤ L.z n := by
      calc L.z n ^ (k + 1) = L.z n ^ k * L.z n := by ring
        _ ≤ 1 * L.z n := mul_le_mul_of_nonneg_right (pow_le_one₀ h0 hz.le) h0
        _ = L.z n := one_mul _
    -- (1 − a)⁻¹ = 1 + a/(1 − a) ≤ 1 + zᵏ⁺¹/(1 − z) ≤ exp(zᵏ⁺¹/(1 − z))
    have e1 : (1 - L.z ((k + 1) * n))⁻¹ = L.z ((k + 1) * n) / (1 - L.z ((k + 1) * n)) + 1 := by
      field_simp
      ring
    have e2 : L.z ((k + 1) * n) / (1 - L.z ((k + 1) * n)) ≤ L.z n ^ (k + 1) / (1 - L.z n) := by
      rw [div_le_div_iff₀ hda hd]
      nlinarith [pow_nonneg h0 (k + 1)]
    calc (1 - L.z ((k + 1) * n))⁻¹ = L.z ((k + 1) * n) / (1 - L.z ((k + 1) * n)) + 1 := e1
      _ ≤ L.z n ^ (k + 1) / (1 - L.z n) + 1 := by linarith
      _ ≤ Real.exp (L.z n ^ (k + 1) / (1 - L.z n)) := Real.add_one_le_exp _
  have hprod : L.confined K n ≤ ∏ k ∈ range K, Real.exp (L.z n ^ (k + 1) / (1 - L.z n)) :=
    Finset.prod_le_prod (fun k _ => inv_nonneg.mpr (by linarith [(L.z_winding_le n k hz).2])) hfac
  rw [← Real.exp_sum] at hprod
  refine hprod.trans (Real.exp_le_exp.mpr ?_)
  rw [← Finset.sum_div, B, sq, ← div_div]
  exact div_le_div_of_nonneg_right (geom_le h0 hz K) hd.le

end Letters

/-! ### A spectrum whose trace is dominated by a confined holonomy integral -/

open TraceConcentration

variable {α : Type*} [Fintype α] (L : Letters α) {ι : Type*} [Fintype ι] (S : Spectrum ι)

/-- **The trace is dominated by the confined holonomy integral** at time period `n` with `K` windings:
`Z n ≤ λ₁ⁿ · ∏_{k=1}^{K} (1 − z (k n))⁻¹`. -/
def Dominated (n K : ℕ) : Prop := S.Z n ≤ S.lam S.top ^ n * L.confined K n

/-- Then the excited trace is at most `exp(B n) − 1`. -/
theorem s_le_of_dominated {n K : ℕ} (hz : L.z n < 1) (h : Dominated L S n K) :
    S.s n ≤ Real.exp (L.B n) - 1 := by
  have ha := pow_pos S.top_pos n
  have h1 : S.Z n / S.lam S.top ^ n ≤ L.confined K n := by
    rw [div_le_iff₀ ha, mul_comm]
    exact h
  have h2 := L.confined_le_exp K n hz
  unfold Spectrum.s
  linarith

/-- **The doubling defect is at most `2 B n`.** -/
theorem p_le_of_dominated {n K : ℕ} (hz : L.z n < 1) (h : Dominated L S n K) : S.p n ≤ 2 * L.B n := by
  have ha := pow_pos S.top_pos n
  have hZ := S.Z_pos n
  have hZ2 := S.Z_pos (2 * n)
  have hs := s_le_of_dominated L S hz h
  have hs0 := S.s_nonneg n
  -- exp(p) = Z n²/Z(2n) ≤ (Z n/λ₁ⁿ)² = (1 + s)² ≤ exp(B)² = exp(2B)
  have htop2 : S.lam S.top ^ n * S.lam S.top ^ n ≤ S.Z (2 * n) := by
    have h' := S.top_pow_le_Z (2 * n)
    have e : S.lam S.top ^ (2 * n) = S.lam S.top ^ n * S.lam S.top ^ n := by rw [two_mul, pow_add]
    rw [e] at h'
    exact h'
  have hexp : Real.exp (S.p n) ≤ Real.exp (2 * L.B n) := by
    rw [S.exp_p, div_le_iff₀ hZ2]
    have hZeq := S.Z_eq n
    have hB : 1 + S.s n ≤ Real.exp (L.B n) := by linarith
    have hB0 : 0 ≤ 1 + S.s n := by linarith
    have hsq : (1 + S.s n) ^ 2 ≤ Real.exp (2 * L.B n) := by
      have : Real.exp (2 * L.B n) = Real.exp (L.B n) ^ 2 := by rw [two_mul, Real.exp_add, sq]
      rw [this]
      exact pow_le_pow_left₀ hB0 hB 2
    calc S.Z n ^ 2 = (S.lam S.top ^ n * S.lam S.top ^ n) * (1 + S.s n) ^ 2 := by rw [hZeq]; ring
      _ ≤ S.Z (2 * n) * (1 + S.s n) ^ 2 := mul_le_mul_of_nonneg_right htop2 (sq_nonneg _)
      _ ≤ S.Z (2 * n) * Real.exp (2 * L.B n) := mul_le_mul_of_nonneg_left hsq hZ2.le
      _ = Real.exp (2 * L.B n) * S.Z (2 * n) := mul_comm _ _
  exact Real.exp_le_exp.mp hexp

/-- For `z ≤ 1/16`, `z/(1 − z)² ≤ 4z`. -/
lemma B_le_four_mul {n : ℕ} (hz : L.z n ≤ 1 / 16) : L.B n ≤ 4 * L.z n := by
  have h0 := L.z_nonneg n
  have hsq : (1 : ℝ) / 4 ≤ (1 - L.z n) ^ 2 := by nlinarith
  have hd : (0 : ℝ) < (1 - L.z n) ^ 2 := by linarith
  rw [Letters.B, div_le_iff₀ hd]
  nlinarith [mul_le_mul_of_nonneg_left hsq h0]

/-- **Below `z n = 1/32` the defect meets the hypothesis of the doubling criterion**: `p n ≤ 1/4`. -/
theorem p_le_quarter_of_dominated {n K : ℕ} (hz : L.z n ≤ 1 / 32) (h : Dominated L S n K) :
    S.p n ≤ 1 / 4 := by
  have h1 := p_le_of_dominated L S (lt_of_le_of_lt hz (by norm_num)) h
  have h2 := B_le_four_mul L (hz.trans (by norm_num))
  linarith

/-- **Every other eigenvalue is small**: `(λ_j/λ₁)ⁿ ≤ 8 z n` for `z n ≤ 1/16`. -/
theorem ratio_pow_le_of_dominated {n K : ℕ} (hz : L.z n ≤ 1 / 16) (h : Dominated L S n K) (j : ι)
    (hj : j ≠ S.top) : (S.lam j / S.lam S.top) ^ n ≤ 8 * L.z n := by
  classical
  have ha := pow_pos S.top_pos n
  have hpair : S.lam S.top ^ n + S.lam j ^ n ≤ S.Z n := by
    have hsub : ({S.top, j} : Finset ι) ⊆ univ := subset_univ _
    have h' := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => S.lam i ^ n) hsub
      (fun i _ _ => pow_nonneg (S.nonneg i) n)
    rw [Finset.sum_pair (Ne.symm hj)] at h'
    exact h'
  have h1 : (S.lam j / S.lam S.top) ^ n ≤ S.s n := by
    unfold Spectrum.s
    rw [div_pow, le_sub_iff_add_le, div_add_one ha.ne', div_le_div_iff_of_pos_right ha]
    linarith
  have hs := s_le_of_dominated L S (lt_of_le_of_lt hz (by norm_num)) h
  have hB := B_le_four_mul L hz
  have hB0 := L.B_nonneg n
  have h3 : Real.exp (L.B n) - 1 ≤ 2 * L.B n := by
    have := exp_sub_one_le (L.B n)
    have h4 := Spectrum.mul_exp_le_two_mul hB0 (by linarith : L.B n ≤ 1 / 4)
    linarith
  linarith

/-- If `ρⁿ ≤ C rⁿ` at every large `n`, then `ρ ≤ r`. -/
lemma le_of_pow_le {ρ r C : ℝ} (hr : 0 < r) (n₀ : ℕ) (h : ∀ n, n₀ ≤ n → ρ ^ n ≤ C * r ^ n) : ρ ≤ r := by
  by_contra hlt
  rw [not_le] at hlt
  have hq : 1 < ρ / r := by rw [lt_div_iff₀ hr, one_mul]; exact hlt
  have ht := tendsto_pow_atTop_atTop_of_one_lt hq
  obtain ⟨n, hn1, hn2⟩ := ((Filter.eventually_ge_atTop n₀).and (ht.eventually_gt_atTop C)).exists
  have h1 := h n hn1
  rw [div_pow, lt_div_iff₀ (pow_pos hr n)] at hn2
  linarith

/-- **A trace dominated by a confined holonomy integral has a gap equal to the lowest letter energy.** If the
letter function is at most `C rⁿ` with `0 < r < 1`, and at every large time period the trace of the spectrum is
dominated by the confined partition function (with some number of windings), then every eigenvalue other than
the largest is at most `r` times it. -/
theorem ratio_le_of_dominated {r C : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hzb : ∀ n, 1 ≤ n → L.z n ≤ C * r ^ n) (n₀ : ℕ) (hdom : ∀ n, n₀ ≤ n → ∃ K, Dominated L S n K)
    (j : ι) (hj : j ≠ S.top) : S.lam j / S.lam S.top ≤ r := by
  -- eventually C rⁿ ≤ 1/16
  have hsmall : ∀ᶠ n : ℕ in Filter.atTop, C * r ^ n ≤ 1 / 16 := by
    have ht : Filter.Tendsto (fun n : ℕ => C * r ^ n) Filter.atTop (nhds (C * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).const_mul C
    rw [mul_zero] at ht
    exact ht.eventually_le_const (by norm_num)
  obtain ⟨n₁, hn₁⟩ := Filter.eventually_atTop.mp hsmall
  refine le_of_pow_le hr0 (max (max n₀ n₁) 1) (C := 8 * C) fun n hn => ?_
  have hn0 : n₀ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn1 : n₁ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn2 : 1 ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨K, hK⟩ := hdom n hn0
  have hz : L.z n ≤ 1 / 16 := (hzb n hn2).trans (hn₁ n hn1)
  have h1 := ratio_pow_le_of_dominated L S hz hK j hj
  have h2 := hzb n hn2
  linarith

/-- **The gap is the lowest letter energy.** If every letter weight is at most `r < 1`, a spectrum whose trace is
dominated at every large period has `λ_j/λ₁ ≤ r` off the top. -/
theorem ratio_le_max_letter {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hx : ∀ a, L.x a ≤ r) (n₀ : ℕ)
    (hdom : ∀ n, n₀ ≤ n → ∃ K, Dominated L S n K) (j : ι) (hj : j ≠ S.top) :
    S.lam j / S.lam S.top ≤ r := by
  refine ratio_le_of_dominated L S hr0 hr1 (C := (Fintype.card α : ℝ)) (fun n _ => ?_) n₀ hdom j hj
  unfold Letters.z
  calc ∑ a, L.x a ^ n ≤ ∑ _a : α, r ^ n :=
        Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (L.nonneg a) (hx a) n
    _ = (Fintype.card α : ℝ) * r ^ n := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **Anywhere below the Hagedorn point there is a gap.** If `0 < z 1 < 1`, a spectrum whose trace is dominated
at every large period has `λ_j/λ₁ ≤ z 1` off the top. -/
theorem ratio_le_z_one (hz0 : 0 < L.z 1) (hz1 : L.z 1 < 1) (n₀ : ℕ)
    (hdom : ∀ n, n₀ ≤ n → ∃ K, Dominated L S n K) (j : ι) (hj : j ≠ S.top) :
    S.lam j / S.lam S.top ≤ L.z 1 :=
  ratio_le_of_dominated L S hz0 hz1 (C := 1)
    (fun n hn => by rw [one_mul]; exact L.z_le_pow n hn) n₀ hdom j hj

end YangMills.HolonomyTrace
