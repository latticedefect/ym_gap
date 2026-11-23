import YMGap.HolonomyTrace
import YMGap.ThermalPurity

/-!
# The thermal holonomy near Haar is the excited weight: `Dominated` has no other content (2026-11-22)

Tom, 2026-11-22: "check the RHlean repo on the haar", then "Yes, the thermal holonomy" (the coarse variable of P3's
lift aimed at the holonomy round the time circle, and work on `HolonomyTrace.Dominated`).

**The holonomy picture** (rh-lean `RH.HawkingPage`, `RH.HawkingRungs`; the paper hexagon:2611.00175). On a compact space
Gauss's law makes the trace over gauge-invariant states an exact Haar integral over the holonomy `U` round the time
circle, `Z = ∫ dU Tr(Tⁿ Û)`. With letters of weights `x_a` the integrand is `exp Σ_k z_k |tr Uᵏ|²/k`, so the holonomy's
density against Haar is that exponential: Haar exactly at `z = 0` (rh-lean `zRung_cold`: the rest rung), near Haar
below the Hagedorn point `z₁ < 1`. In their Lean the temporal link is that integral (`heat_eq_gauge_average`), and
`HolonomyTrace` turns a trace `Dominated` by the confined integral into a small doubling defect and a gap.

**What is proved here.** For a finite spectrum, `Dominated` is the excited-weight bound, nothing more.
* `levels S`: the excited levels as letters, `x_i = λᵢ/λ_top`. **`z_levels`**: their letter function at period `n` is
  the excited weight `s(n) = Σ_{i ≠ top} (λᵢ/λ_top)ⁿ`.
* **`dominated_levels`**: if `s(n) < 1`, the trace is `Dominated` by the levels at period `n`, with every number `K ≥ 1`
  of windings. Conversely `HolonomyTrace.s_le_of_dominated`: `Dominated` by any letters with `z(n) < 1` gives
  `s(n) ≤ e^{z/(1 − z)²} − 1`, and **`s_lt_one_of_dominated`**: letters with `z(n) ≤ 1/4` dominating the trace give
  `s(n) < 1`. So letters below one dominate the trace at period `n` exactly when the excited weight is below one, up
  to the constants.
* **`excited_le_impurity`**: `s/(1 + s) ≤ 1 − Tr ρ²` for the thermal state `ρ = Tⁿ/Tr Tⁿ`; with
  `ThermalPurity.one_sub_purity_le_s` (`1 − Tr ρ² ≤ 2s`), the impurity and the excited weight are equivalent:
  `s/(1 + s) ≤ 1 − Tr ρ² ≤ 2s`. Through `ThermalPurity` the impurity is the spin of the holes and bounds the Wilson
  loops (`wilson_le_timeDefect`).

**What it says.** The four forms of the coarse variable are one quantity at one period: the thermal holonomy near
Haar (`Dominated`), the excited weight `s(n)`, the impurity of the thermal state (the time defect, `p(n) = −log Tr ρ²`),
and the spin of the holes of the Kerr dictionary. P3's lift, aimed at the thermal holonomy, is therefore R8ᵗ's
thermal input (`FamilyBelowHagedorn`, or R8ᵃ's `FamilyBelowHagedornLog` with the period growing like the logarithm of
the volume, since on a large torus the excited weight grows with the number of places a particle can sit). The letter
picture adds content only when the letters are fewer than the levels: a free gas of single particles generating the
multi-particle states. That is a statement about the Wilson spectrum, not proved for it.

**What is not here.** Any bound on `s(n)` for the Wilson transfer operator. At strong coupling it would come from a
cluster expansion of their heat-kernel trace `SliceGaussLaw.periodZ` (the time defect at the torus's own period, the
time-doubling analogue of `StrongDefect`). Along the family it is open.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.HolonomyLevels

open Finset
open YangMills.TraceConcentration YangMills.HolonomyTrace

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Spectrum ι)

/-- **The excited levels as letters**: `x_i = λᵢ/λ_top` for `i ≠ top`. -/
def levels : Letters {i : ι // i ≠ S.top} where
  x i := S.lam i.val / S.lam S.top
  nonneg _ := div_nonneg (S.nonneg _) S.top_pos.le

/-- **The letter function of the levels is the excited weight**: `Σ_{i ≠ top} (λᵢ/λ_top)ⁿ = s(n)`. -/
theorem z_levels (n : ℕ) : (levels S).z n = S.s n := by
  have ht : 0 < S.lam S.top ^ n := pow_pos S.top_pos n
  have hsplit : S.Z n = S.lam S.top ^ n + ∑ i : {i : ι // i ≠ S.top}, S.lam i.val ^ n := by
    unfold Spectrum.Z
    exact Fintype.sum_eq_add_sum_subtype_ne (fun i => S.lam i ^ n) S.top
  unfold Letters.z levels Spectrum.s
  simp only [div_pow]
  rw [← Finset.sum_div, hsplit, add_div, div_self ht.ne']
  ring

omit [DecidableEq ι] in
lemma one_add_le_inv {z : ℝ} (h0 : 0 ≤ z) (h1 : z < 1) : 1 + z ≤ (1 - z)⁻¹ := by
  rw [← one_div, le_div_iff₀ (by linarith)]
  nlinarith

/-- **The trace is dominated by its own levels** whenever the excited weight is below one, with any `K ≥ 1` windings. -/
theorem dominated_levels {n K : ℕ} (hK : 1 ≤ K) (hs : S.s n < 1) : Dominated (levels S) S n K := by
  have hz : (levels S).z n < 1 := by rw [z_levels]; exact hs
  have hz0 : 0 ≤ (levels S).z n := (levels S).z_nonneg n
  unfold Dominated Letters.confined
  -- each winding factor is at least one, the first at least 1 + z
  have hfac : ∀ k ∈ range K, 1 ≤ (1 - (levels S).z ((k + 1) * n))⁻¹ := by
    intro k _
    have hw := ((levels S).z_winding_le n k hz).2
    have hw0 := (levels S).z_nonneg ((k + 1) * n)
    rw [le_inv_comm₀ one_pos (by linarith), inv_one]
    linarith
  have hfirst : 1 + (levels S).z n ≤ ∏ k ∈ range K, (1 - (levels S).z ((k + 1) * n))⁻¹ := by
    obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
    rw [Finset.prod_range_succ']
    simp only [zero_add, one_mul]
    have hrest : 1 ≤ ∏ k ∈ range K', (1 - (levels S).z ((k + 1 + 1) * n))⁻¹ := by
      calc (1 : ℝ) = ∏ _k ∈ range K', (1 : ℝ) := by simp
        _ ≤ _ := Finset.prod_le_prod (fun _ _ => zero_le_one)
            fun k hk => hfac (k + 1) (by simp at hk ⊢; omega)
    calc 1 + (levels S).z n ≤ (1 - (levels S).z n)⁻¹ := one_add_le_inv hz0 hz
      _ ≤ (∏ k ∈ range K', (1 - (levels S).z ((k + 1 + 1) * n))⁻¹) * (1 - (levels S).z n)⁻¹ :=
          le_mul_of_one_le_left (by positivity) hrest
  rw [z_levels] at hfirst
  rw [S.Z_eq n]
  exact mul_le_mul_of_nonneg_left hfirst (pow_pos S.top_pos n).le

omit [DecidableEq ι] in
/-- **The converse**: letters with `z(n) ≤ 1/4` dominating the trace at period `n` give `s(n) < 1`, through
`HolonomyTrace.s_le_of_dominated` (`s ≤ e^{z/(1 − z)²} − 1 ≤ e^{4/9} − 1`). -/
theorem s_lt_one_of_dominated {α : Type*} [Fintype α] (L : Letters α) {n K : ℕ} (hz : L.z n ≤ 1 / 4)
    (hd : Dominated L S n K) : S.s n < 1 := by
  have hz0 := L.z_nonneg n
  have h1 := s_le_of_dominated L S (by linarith) hd
  have hB : L.B n ≤ 4 / 9 := by
    unfold Letters.B
    rw [div_le_iff₀ (by nlinarith)]
    nlinarith
  have he : Real.exp (L.B n) ≤ Real.exp (4 / 9) := Real.exp_le_exp.mpr hB
  have h49 : Real.exp (4 / 9) < 2 := by
    have h1' := Real.exp_one_lt_d9
    have h3 : Real.exp (4 / 9) ^ 2 = Real.exp (8 / 9) := by rw [← Real.exp_nat_mul]; norm_num
    have h4 : Real.exp (8 / 9) < Real.exp 1 := Real.exp_lt_exp.mpr (by norm_num)
    nlinarith [Real.exp_pos (4 / 9)]
  linarith

omit [DecidableEq ι] in
/-- **The impurity of the thermal state is at least `s/(1 + s)`**: `Tr ρ² ≤ p_top = 1/(1 + s)`. -/
theorem excited_le_impurity (n : ℕ) : S.s n / (1 + S.s n) ≤ 1 - S.Z (2 * n) / S.Z n ^ 2 := by
  have hs := ThermalPurity.s_nonneg S n
  rw [ThermalPurity.purity_eq]
  have hmax : ∑ i, ThermalPurity.weight S n i ^ 2 ≤ ThermalPurity.weight S n S.top := by
    calc ∑ i, ThermalPurity.weight S n i ^ 2
        ≤ ∑ i, ThermalPurity.weight S n i * ThermalPurity.weight S n S.top := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [sq]
          refine mul_le_mul_of_nonneg_left ?_ (ThermalPurity.weight_nonneg S n i)
          unfold ThermalPurity.weight
          exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (S.nonneg i) (S.le_top i) n) (S.Z_pos n).le
      _ = ThermalPurity.weight S n S.top := by
          rw [← Finset.sum_mul, ThermalPurity.sum_weight, one_mul]
  rw [ThermalPurity.weight_top] at hmax
  have h1 : S.s n / (1 + S.s n) = 1 - 1 / (1 + S.s n) := by field_simp; ring
  rw [h1]
  linarith

omit [DecidableEq ι] in
/-- **The impurity and the excited weight are equivalent**: `s/(1 + s) ≤ 1 − Tr ρ² ≤ 2s`. -/
theorem impurity_bounds (n : ℕ) :
    S.s n / (1 + S.s n) ≤ 1 - S.Z (2 * n) / S.Z n ^ 2 ∧ 1 - S.Z (2 * n) / S.Z n ^ 2 ≤ 2 * S.s n :=
  ⟨excited_le_impurity S n, ThermalPurity.one_sub_purity_le_s S n⟩

end YangMills.HolonomyLevels
