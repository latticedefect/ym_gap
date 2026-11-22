import YMGap.SpinWilson
import YMGap.TraceConcentration
import YMGap.SliceDoubling

/-!
# The spin of the holes is the impurity of the thermal state (2026-11-22)

Tom, 2026-11-22: "try it or translate it to the more formal math methods" (after the dictionary of the photon, the
gluon and the touch, README).

**The translation.** For the transfer matrix `T` of the time direction, `ρ_N = T^N / Tr T^N` is the density operator of
the Euclidean-time Gibbs state at inverse temperature `N` (in lattice units), and `Z(2N)/Z(N)² = Tr ρ_N²` is its
**purity**. So the dictionary's entries are standard objects:

* the spin of the holes, `(a/M)² = 2 (1 − Z(2N)/Z(N)²)` (`SpinWilson.spinSqAt`), is twice the **linear entropy**
  `1 − Tr ρ²` of the thermal state;
* the time doubling defect `2 log Z(N) − log Z(2N)` (`SliceDoubling.defect`) is its **Rényi-2 entropy** `−log Tr ρ²`;
* compression spinning the holes down is the thermal state **purifying** to the vacuum (ground-state dominance), and
  the excited weight `Σ_{i ≠ top} (λᵢ/λ_top)^N` of `ProofPath.SliceEntropy` (the Hagedorn count) bounds the impurity.

**What is proved.**
* On finite spectra (`TraceConcentration.Spectrum`, the form in which the record approximates their transfer):
  `weight` (the Gibbs weights `pᵢ = λᵢ^N/Z(N)`), `sum_weight`; **`purity_eq`**: `Z(2N)/Z(N)² = Σ pᵢ²`;
  **`p_eq_neg_log_purity`** (the doubling defect is the Rényi-2 entropy); `one_sub_purity_le_p` (linear entropy at most
  Rényi-2); `s_eq_excited` (the record's `s` is the excited weight); `weight_top` (`p_top = 1/(1 + s)`);
  **`one_sub_purity_le_s`**: the linear entropy is at most twice the excited weight.
* On their lattice: **`spinSqAt_half_eq`**: `(a/M)²/2 = 1 − e^{−D(n)}` with `D(n)` the time defect at the torus's own
  period, exactly; `spinSqAt_half_nonneg`, `spinSqAt_half_le_defect`.
* On the public lattice: **`wilson_le_timeDefect`**: `|⟨W(R × T)⟩| ≤ ((d²)^{RT/n²} + 1) (1 − e^{−D(n)})^{RT/n²}`, and
  `wilson_le_of_defect_le`: `≤ ((d²)^{RT/n²} + 1) ε^{RT/n²}` when `D(n) ≤ ε`. No open hypothesis.

`ProofPath` (imported by nothing) joins this to the thermal inputs of R8ᵗ (`wilson_le_thermal`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.ThermalPurity

/-! ## 1. Finite spectra: the purity of the thermal state -/

section Finite

open YangMills.TraceConcentration

variable {ι : Type*} [Fintype ι] (S : Spectrum ι)

/-- **The Gibbs weight** of a level at period `n`: `pᵢ = λᵢⁿ / Z(n)`. -/
def weight (n : ℕ) (i : ι) : ℝ := S.lam i ^ n / S.Z n

theorem weight_nonneg (n : ℕ) (i : ι) : 0 ≤ weight S n i :=
  div_nonneg (pow_nonneg (S.nonneg i) n) (S.Z_pos n).le

/-- The Gibbs weights sum to one. -/
theorem sum_weight (n : ℕ) : ∑ i, weight S n i = 1 := by
  unfold weight
  rw [← Finset.sum_div]
  exact div_self (S.Z_pos n).ne'

/-- **The doubling ratio is the purity of the thermal state**: `Z(2n)/Z(n)² = Σ pᵢ²`. -/
theorem purity_eq (n : ℕ) : S.Z (2 * n) / S.Z n ^ 2 = ∑ i, weight S n i ^ 2 := by
  rw [S.Z_two_mul]
  unfold weight
  simp_rw [div_pow]
  rw [← Finset.sum_div]

/-- **The doubling defect is the Rényi-2 entropy**: `p(n) = −log (Z(2n)/Z(n)²)`. -/
theorem p_eq_neg_log_purity (n : ℕ) : S.p n = -Real.log (S.Z (2 * n) / S.Z n ^ 2) := by
  unfold Spectrum.p
  rw [Real.log_div (S.Z_pos _).ne' (pow_pos (S.Z_pos n) 2).ne', Real.log_pow]
  push_cast
  ring

/-- The linear entropy is at most the Rényi-2 entropy. -/
theorem one_sub_purity_le_p (n : ℕ) : 1 - S.Z (2 * n) / S.Z n ^ 2 ≤ S.p n := by
  rw [p_eq_neg_log_purity]
  have hy : 0 < S.Z (2 * n) / S.Z n ^ 2 := div_pos (S.Z_pos _) (pow_pos (S.Z_pos n) 2)
  have := Real.log_le_sub_one_of_pos hy
  linarith

/-- **The record's `s` is the excited weight**: `s(n) = Σ_{i ≠ top} (λᵢ/λ_top)ⁿ`. -/
theorem s_eq_excited [DecidableEq ι] (n : ℕ) :
    S.s n = ∑ i ∈ Finset.univ.erase S.top, (S.lam i / S.lam S.top) ^ n := by
  have ht : 0 < S.lam S.top ^ n := pow_pos S.top_pos n
  unfold Spectrum.s Spectrum.Z
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ S.top)]
  simp_rw [div_pow]
  rw [← Finset.sum_div, add_div, div_self ht.ne']
  ring

/-- The excited weight is nonnegative. -/
theorem s_nonneg (n : ℕ) : 0 ≤ S.s n := by
  classical
  rw [s_eq_excited]
  exact Finset.sum_nonneg fun i _ => pow_nonneg (div_nonneg (S.nonneg i) S.top_pos.le) n

/-- **The weight of the top level**: `p_top = 1/(1 + s)`. -/
theorem weight_top (n : ℕ) : weight S n S.top = 1 / (1 + S.s n) := by
  have ht : 0 < S.lam S.top ^ n := pow_pos S.top_pos n
  have hZ := S.Z_pos n
  unfold weight Spectrum.s
  rw [add_sub_cancel, one_div_div]

/-- **The linear entropy is at most twice the excited weight**: `1 − Σ pᵢ² ≤ 2 s`. -/
theorem one_sub_purity_le_s (n : ℕ) : 1 - S.Z (2 * n) / S.Z n ^ 2 ≤ 2 * S.s n := by
  rw [purity_eq]
  have hs := s_nonneg S n
  have hpt : weight S n S.top ^ 2 ≤ ∑ i, weight S n i ^ 2 :=
    Finset.single_le_sum (f := fun i => weight S n i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ S.top)
  rw [weight_top] at hpt
  have h1 : 0 < 1 + S.s n := by linarith
  have key : 1 - (1 / (1 + S.s n)) ^ 2 ≤ 2 * S.s n := by
    rw [div_pow, one_pow, sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (S.s n), mul_nonneg hs hs, mul_nonneg (mul_nonneg hs hs) hs]
  linarith

end Finite

/-! ## 2. On their lattice: the spin is `1 − e^{−D}` -/

section Lattice

open MeasureTheory
open YM YM.Lattice YM.Wilson YM.Slice YangMills.SliceGaussLaw

variable {G : Gauge} {n : Side}

/-- **The spin of the holes in the time defect, exactly**: `(a/M)²/2 = 1 − e^{−D(n)}`, `D(n)` the time doubling
defect at the torus's own period. -/
theorem spinSqAt_half_eq {β : ℝ} (hβ : 0 ≤ β) :
    SpinWilson.spinSqAt (G := G) (n := n) β / 2
      = 1 - Real.exp (-(SliceDoubling.defect (G := G) (n := n) YM.timeAxis β (n : ℕ))) := by
  have hZ := partition_pos (G := G) (n := n) β
  have hside : (periodZ (G := G) (n := n) YM.timeAxis β (n : ℕ)).re = partition G n β := by
    rw [show ((n : ℕ)) = n.val from rfl, periodZ_side, Complex.ofReal_re]
  have h2 : 0 < (periodZ (G := G) (n := n) YM.timeAxis β (2 * (n : ℕ))).re :=
    SliceDoubling.periodZ_pos YM.timeAxis β hβ (by have := n.pos; omega)
  unfold SpinWilson.spinSqAt SliceDoubling.defect
  rw [hside, show -(2 * Real.log (partition G n β)
      - Real.log (periodZ (G := G) (n := n) YM.timeAxis β (2 * (n : ℕ))).re)
      = Real.log (periodZ (G := G) (n := n) YM.timeAxis β (2 * (n : ℕ))).re
        - ((2 : ℕ) : ℝ) * Real.log (partition G n β) by push_cast; ring,
    Real.exp_sub, Real.exp_nat_mul, Real.exp_log h2, Real.exp_log hZ]
  ring

/-- The spin is nonnegative: the time defect is. -/
theorem spinSqAt_half_nonneg {β : ℝ} (hβ : 0 ≤ β) : 0 ≤ SpinWilson.spinSqAt (G := G) (n := n) β / 2 := by
  rw [spinSqAt_half_eq hβ]
  have hD := SliceDoubling.defect_nonneg (G := G) (n := n) YM.timeAxis β hβ (n.pos)
  have : Real.exp (-(SliceDoubling.defect (G := G) (n := n) YM.timeAxis β (n : ℕ))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith)
  linarith

/-- **The spin is at most the time defect**: `(a/M)²/2 ≤ D(n)`. -/
theorem spinSqAt_half_le_defect {β : ℝ} (hβ : 0 ≤ β) :
    SpinWilson.spinSqAt (G := G) (n := n) β / 2 ≤ SliceDoubling.defect (G := G) (n := n) YM.timeAxis β (n : ℕ) := by
  rw [spinSqAt_half_eq hβ]
  have := Real.add_one_le_exp (-(SliceDoubling.defect (G := G) (n := n) YM.timeAxis β (n : ℕ)))
  linarith

end Lattice

/-! ## 3. On the public lattice: the Wilson loops bounded by the time defect -/

section Public

open MeasureTheory Filter
open YangMills.FluxSectors YangMills.VortexMerge YangMills.WilsonDoubling YangMills.VortexChain
  YangMills.KanazawaTheorem2 YangMills.KanazawaEndgame YangMills.WilsonAreaLaw
open scoped BigOperators ComplexConjugate

variable {g : GaugeGroup} {l : ℕ+}

/-- **The Wilson loops are bounded by the impurity of the thermal state at the torus's own period**:
`|⟨W(R × T)⟩| ≤ ((d²)^{RT/n²} + 1) (1 − e^{−D(n)})^{RT/n²}`, `D(n)` the time doubling defect (the Rényi-2 entropy). -/
theorem wilson_le_timeDefect {L : ℕ} (hL : l.val = 2 * L) {β : ℝ} (hβ : 0 ≤ β) {z : g.image} {ω : ℂ}
    (hz : IsScalar z ω) {q : ℕ} [NeZero q] (hq : 1 < q) (hωχ : ω = chi q 1) {i : Axis} (hi : i ≠ timeAxis)
    (y : Site l) (p q' R T : ℕ) (hR : 2 ^ p * R = l.val) (hT : 2 ^ q' * T = l.val) (hpq : 1 ≤ p + q') :
    ‖∫ U, rect U y i timeAxis R T ∂wilsonLaw g l β (coreHaar g)‖
      ≤ (((g.core.repDim : ℝ) ^ 2) ^ ((R * T : ℝ) / ((l.val : ℝ) * l.val)) + 1)
        * (1 - Real.exp (-(SliceDoubling.defect (G := g.core) (n := l) YM.timeAxis β (l : ℕ))))
          ^ ((R * T : ℝ) / ((l.val : ℝ) * l.val)) := by
  have h := SpinWilson.wilson_le_spinSq hL hβ hz hq hωχ hi y p q' R T hR hT hpq
  rwa [spinSqAt_half_eq hβ] at h

/-- With the time defect at most `ε`: `|⟨W(R × T)⟩| ≤ ((d²)^{RT/n²} + 1) ε^{RT/n²}`. -/
theorem wilson_le_of_defect_le {L : ℕ} (hL : l.val = 2 * L) {β : ℝ} (hβ : 0 ≤ β) {z : g.image} {ω : ℂ}
    (hz : IsScalar z ω) {q : ℕ} [NeZero q] (hq : 1 < q) (hωχ : ω = chi q 1) {i : Axis} (hi : i ≠ timeAxis)
    (y : Site l) (p q' R T : ℕ) (hR : 2 ^ p * R = l.val) (hT : 2 ^ q' * T = l.val) (hpq : 1 ≤ p + q')
    {ε : ℝ} (hε : SliceDoubling.defect (G := g.core) (n := l) YM.timeAxis β (l : ℕ) ≤ ε) :
    ‖∫ U, rect U y i timeAxis R T ∂wilsonLaw g l β (coreHaar g)‖
      ≤ (((g.core.repDim : ℝ) ^ 2) ^ ((R * T : ℝ) / ((l.val : ℝ) * l.val)) + 1)
        * ε ^ ((R * T : ℝ) / ((l.val : ℝ) * l.val)) := by
  have h := SpinWilson.wilson_le_spinSq hL hβ hz hq hωχ hi y p q' R T hR hT hpq
  have h0 := spinSqAt_half_nonneg (G := g.core) (n := l) hβ
  have h1 := (spinSqAt_half_le_defect (G := g.core) (n := l) hβ).trans hε
  exact h.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h0 h1 (by positivity)) (by positivity))

end Public

end YangMills.ThermalPurity
