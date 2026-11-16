import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# RHClose.BesselGamma — the Bessel-type integral `J(ν)` relative to `Γ(ν)`, uniformly in `Im ν`

Stage (B) of the analytic half of de Bruijn's Lemma 3 (`RHClose/BUDGET-INITIAL-STRIP.md`). The budget
transforms are finite sums of `J(ν) = ∫₀^∞ t^{ν−1} e^{−a(t+1/t)} dt` (`= 2K_ν(2a)`) at half-integer shifts.
To compare them one needs `J(ν)` relative to `a^{−ν}Γ(ν)` with an error that does **not** lose the
exponential decay of `Γ(ν)` in `Im ν` (a bound through absolute values divided by `|Γ(ν)|` fails; the
audit's uniformity caveat).

The device is the Laplace representation `1 − e^{−a/t} = a ∫₀^∞ e^{−tu} G(au) du` with the entire function
`G(y) = Σ (−y)^k/(k!(k+1)!) = J₁(2√y)/√y`, which is **bounded** on the half-line. Inserting it and exchanging
the integrals turns every `t`-integral into an exact Gamma integral, and the remainder carries only
`|(1+v)^{−ν}| = (1+v)^{−Re ν}`:

* `integral_cos_mul_cos_sq` — `∫₀^π cos(2√y sin θ) cos²θ dθ = (π/2) G(y)` (Wallis with a `cos²` weight,
  termwise), hence `abs_G_le : |G(y)| ≤ 1` for `y ≥ 0`;
* `laplace_G` — `a ∫₀^∞ e^{−tu} G(au) du = 1 − e^{−a/t}` (termwise against `∫ u^n e^{−tu} = n!/t^{n+1}`);
* `J_eq` — **`J(ν) = a^{−ν} Γ(ν) (1 − a² E(ν))`** for `a > 0`, `Re ν > 1`, with
  `E(ν) = ∫₀^∞ G(a²v)(1+v)^{−ν} dv` (Fubini on `(0,∞)²`, the Gamma integral, `u = av`);
* `norm_E_le` — **`|E(ν)| ≤ 1/(Re ν − 1)`**, independent of `Im ν`.

Corpus (the rebuild rule): the sweep in `RHClose/BUDGET-INITIAL-STRIP.md` (`Bessel`, `Gamma`, `asymptotic`,
`cosh`/`integral`; all five trees) found no modified-Bessel estimate; repeated here for `besselJ`, `BesselJ`,
`J₀` (hits only `RiemannHypothesis/BandKernel.lean`'s block size `J₀ = 45`, unrelated). Stands on Mathlib
`Analysis/SpecialFunctions/Integrals/Basic.lean` (`integral_sin_pow_even`, `integral_cos_sq`),
`Trigonometric/Series.lean` (`Real.hasSum_cos`, `Real.hasSum_cosh`), `Gamma/Basic.lean`
(`Complex.integral_cpow_mul_exp_neg_mul_Ioi`, `Real.integral_rpow_mul_exp_neg_mul_Ioi`,
`Real.Gamma_nat_eq_factorial`), `Normed/Algebra/Exponential.lean` (`expSeries_div_hasSum_exp`),
`MeasureTheory/Integral/DominatedConvergence.lean` (`intervalIntegral.hasSum_integral_of_dominated_convergence`,
`integral_tsum_of_summable_integral_norm`), `Integral/Prod.lean` (`integrable_prod_iff'`,
`integral_integral_swap`), `IntegralEqImproper.lean` (`integral_comp_mul_left_Ioi`,
`integral_Ioi_of_hasDerivAt_of_nonneg`, `integrableOn_Ioi_deriv_of_nonneg`).
-/

namespace RHClose.BesselGamma

open Real MeasureTheory Set intervalIntegral Filter Finset
open scoped Nat

noncomputable section

/-- The coefficients of `G(y) = Σ (−y)^k/(k!(k+1)!)`, i.e. `J₁(2√y)/√y`. -/
def Gterm (y : ℝ) (k : ℕ) : ℝ := (-y) ^ k / ((k ! : ℝ) * ((k + 1)! : ℝ))

/-- `G(y) = Σ (−y)^k/(k!(k+1)!)`. -/
def G (y : ℝ) : ℝ := ∑' k, Gterm y k

theorem abs_Gterm_le (y : ℝ) (k : ℕ) : |Gterm y k| ≤ |y| ^ k / k ! := by
  unfold Gterm
  rw [abs_div, abs_pow, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < k ! * (k + 1)!)]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  have h1 : (1 : ℝ) ≤ ((k + 1)! : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
  exact le_mul_of_one_le_right (by positivity) h1

theorem summable_Gterm (y : ℝ) : Summable (Gterm y) :=
  Summable.of_norm_bounded (Real.summable_pow_div_factorial |y|)
    (fun k => by rw [Real.norm_eq_abs]; exact abs_Gterm_le y k)

theorem continuous_G : Continuous G := by
  rw [continuous_iff_continuousAt]; intro x
  have hc : ContinuousOn (fun y => ∑' n, (fun n y => Gterm y n) n y) (Ioo (x - 1) (x + 1)) := by
    refine continuousOn_tsum (u := fun n => (|x| + 1) ^ n / n !)
      (fun n => (by unfold Gterm; fun_prop : Continuous fun y => Gterm y n).continuousOn)
      (Real.summable_pow_div_factorial (|x| + 1)) (fun n y hy => ?_)
    rw [Real.norm_eq_abs]
    refine (abs_Gterm_le y n).trans ?_
    have hy' : |y| ≤ |x| + 1 := abs_le.mpr ⟨by linarith [neg_abs_le x, hy.1], by linarith [le_abs_self x, hy.2]⟩
    show |y| ^ n / (n ! : ℝ) ≤ (|x| + 1) ^ n / (n ! : ℝ)
    gcongr
  exact hc.continuousAt (Ioo_mem_nhds (by linarith) (by linarith))

/-! ## Wallis with a `cos²` weight, and the integral representation -/

theorem wallis_prod (n : ℕ) :
    ∏ i ∈ range n, (2 * (i : ℝ) + 1) / (2 * i + 2) = ((2 * n)! : ℝ) / (4 ^ n * (n ! : ℝ) ^ 2) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ, ih]
    have h1 : (2 * (k + 1))! = (2 * k + 2) * ((2 * k + 1) * (2 * k)!) := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
    rw [h1, Nat.factorial_succ k]
    push_cast
    field_simp
    ring

theorem integral_sin_pow_mul_cos_sq (k : ℕ) :
    ∫ θ in (0 : ℝ)..π, sin θ ^ (2 * k) * cos θ ^ 2 =
      π / 2 * (((2 * k)! : ℝ) / (4 ^ k * (k ! : ℝ) * ((k + 1)! : ℝ))) := by
  have h : ∀ θ, sin θ ^ (2 * k) * cos θ ^ 2 = sin θ ^ (2 * k) - sin θ ^ (2 * (k + 1)) := fun θ => by
    rw [cos_sq', mul_sub, mul_one, show 2 * (k + 1) = 2 * k + 2 by ring, pow_add]
  simp_rw [h]
  rw [intervalIntegral.integral_sub (f := fun θ : ℝ => sin θ ^ (2 * k)) (g := fun θ : ℝ => sin θ ^ (2 * (k + 1)))
    ((continuous_sin.pow _).intervalIntegrable _ _)
    ((continuous_sin.pow _).intervalIntegrable _ _), integral_sin_pow_even, integral_sin_pow_even,
    prod_range_succ, wallis_prod, Nat.factorial_succ k]
  push_cast
  field_simp
  ring

/-- **The integral representation.** `∫₀^π cos(2√y sin θ) cos²θ dθ = (π/2) G(y)` for `y ≥ 0`. -/
theorem integral_cos_mul_cos_sq {y : ℝ} (hy : 0 ≤ y) :
    ∫ θ in (0 : ℝ)..π, cos (2 * √y * sin θ) * cos θ ^ 2 = π / 2 * G y := by
  set c := 2 * √y with hcdef
  have hc0 : 0 ≤ c := by positivity
  have hc2 : c ^ 2 = 4 * y := by rw [hcdef, mul_pow, sq_sqrt hy]; ring
  have key : HasSum (fun n : ℕ => ∫ θ in (0 : ℝ)..π,
      (-1) ^ n * (c * sin θ) ^ (2 * n) / ((2 * n)! : ℝ) * cos θ ^ 2)
      (∫ θ in (0 : ℝ)..π, cos (c * sin θ) * cos θ ^ 2) := by
    apply intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun n _ => c ^ (2 * n) / ((2 * n)! : ℝ))
    · intro n; exact (by fun_prop : Continuous _).aestronglyMeasurable
    · intro n; refine Eventually.of_forall (fun θ _ => ?_)
      rw [Real.norm_eq_abs, show (-1 : ℝ) ^ n * (c * sin θ) ^ (2 * n) / ((2 * n)! : ℝ) * cos θ ^ 2 =
        (-1) ^ n * ((c ^ (2 * n) / ((2 * n)! : ℝ)) * ((sin θ ^ 2) ^ n * cos θ ^ 2)) by ring]
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_mul,
        abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      apply mul_le_of_le_one_right (by positivity)
      exact mul_le_one₀ (pow_le_one₀ (by positivity) (sin_sq_le_one θ)) (by positivity)
        (cos_sq_le_one θ)
    · exact Eventually.of_forall (fun θ _ => (Real.hasSum_cosh c).summable)
    · exact intervalIntegrable_const
    · refine Eventually.of_forall (fun θ _ => ?_)
      exact (Real.hasSum_cos (c * sin θ)).mul_right (cos θ ^ 2)
  have hterm : ∀ n : ℕ, ∫ θ in (0 : ℝ)..π,
      (-1) ^ n * (c * sin θ) ^ (2 * n) / ((2 * n)! : ℝ) * cos θ ^ 2 = π / 2 * Gterm y n := by
    intro n
    have : ∀ θ, (-1) ^ n * (c * sin θ) ^ (2 * n) / ((2 * n)! : ℝ) * cos θ ^ 2 =
        ((-1) ^ n * c ^ (2 * n) / ((2 * n)! : ℝ)) * (sin θ ^ (2 * n) * cos θ ^ 2) := fun θ => by ring
    simp_rw [this]
    rw [intervalIntegral.integral_const_mul, integral_sin_pow_mul_cos_sq, pow_mul, hc2]
    unfold Gterm
    rw [mul_pow, neg_pow y]
    field_simp
  simp_rw [hterm] at key
  exact key.unique ((summable_Gterm y).hasSum.mul_left (π / 2))

/-- **`|G| ≤ 1` on the half-line.** -/
theorem abs_G_le {y : ℝ} (hy : 0 ≤ y) : |G y| ≤ 1 := by
  have h := integral_cos_mul_cos_sq hy
  have hb : |∫ θ in (0 : ℝ)..π, cos (2 * √y * sin θ) * cos θ ^ 2| ≤
      ∫ θ in (0 : ℝ)..π, cos θ ^ 2 := by
    calc _ ≤ ∫ θ in (0 : ℝ)..π, |cos (2 * √y * sin θ) * cos θ ^ 2| :=
          intervalIntegral.abs_integral_le_integral_abs pi_pos.le
      _ ≤ ∫ θ in (0 : ℝ)..π, cos θ ^ 2 := by
          apply intervalIntegral.integral_mono_on pi_pos.le
          · exact (by fun_prop : Continuous _).intervalIntegrable _ _
          · exact (by fun_prop : Continuous _).intervalIntegrable _ _
          · intro θ _
            rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ cos θ ^ 2)]
            exact mul_le_of_le_one_left (by positivity) (abs_cos_le_one _)
  rw [integral_cos_sq, h, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < π / 2)] at hb
  simp at hb
  nlinarith [pi_pos]

/-! ## The Laplace transform of `G` -/

theorem integral_pow_mul_exp (n : ℕ) {t : ℝ} (ht : 0 < t) :
    ∫ u in Ioi (0 : ℝ), u ^ n * Real.exp (-(t * u)) = n ! / t ^ (n + 1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (n : ℝ) + 1) (r := t) (by positivity) ht
  rw [show (n : ℝ) + 1 - 1 = (n : ℝ) by ring, Real.Gamma_nat_eq_factorial] at h
  simp_rw [Real.rpow_natCast] at h
  rw [h, show ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast, div_pow,
    one_pow]
  field_simp

theorem integrableOn_pow_mul_exp (n : ℕ) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun u : ℝ => u ^ n * Real.exp (-(t * u))) (Ioi 0) := by
  apply Integrable.of_integral_ne_zero
  rw [integral_pow_mul_exp n ht]; positivity

/-- **The Laplace transform of `G`.** `a ∫₀^∞ e^{−tu} G(au) du = 1 − e^{−a/t}` for `t > 0`. -/
theorem laplace_G {t : ℝ} (ht : 0 < t) (a : ℝ) :
    a * ∫ u in Ioi (0 : ℝ), Real.exp (-(t * u)) * G (a * u) = 1 - Real.exp (-(a / t)) := by
  set Fn : ℕ → ℝ → ℝ := fun n u =>
    ((-a) ^ n / ((n ! : ℝ) * ((n + 1)! : ℝ))) * (u ^ n * Real.exp (-(t * u))) with hFn
  have hpt : ∀ u, Real.exp (-(t * u)) * G (a * u) = ∑' n, Fn n u := by
    intro u
    rw [G, ← tsum_mul_left]
    congr 1; ext n; simp only [hFn, Gterm]; ring
  have hint : ∀ n, Integrable (Fn n) (volume.restrict (Ioi 0)) := fun n =>
    (integrableOn_pow_mul_exp n ht).const_mul _
  have hInt : ∀ n, ∫ u in Ioi (0 : ℝ), Fn n u = (-a) ^ n / (((n + 1)! : ℝ) * t ^ (n + 1)) := by
    intro n
    simp only [hFn]
    rw [MeasureTheory.integral_const_mul, integral_pow_mul_exp n ht]
    field_simp
  have hIntNorm : ∀ n, ∫ u in Ioi (0 : ℝ), ‖Fn n u‖ = |a| ^ n / (((n + 1)! : ℝ) * t ^ (n + 1)) := by
    intro n
    have : ∀ u ∈ Ioi (0 : ℝ), ‖Fn n u‖ =
        (|a| ^ n / ((n ! : ℝ) * ((n + 1)! : ℝ))) * (u ^ n * Real.exp (-(t * u))) := by
      intro u hu
      have hu0 : 0 ≤ u := le_of_lt hu
      simp only [hFn]
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg,
        abs_of_pos (by positivity : (0 : ℝ) < n ! * (n + 1)!),
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ u ^ n * Real.exp (-(t * u)))]
    rw [setIntegral_congr_fun measurableSet_Ioi this, MeasureTheory.integral_const_mul,
      integral_pow_mul_exp n ht]
    field_simp
  have hsummable : Summable fun n => ∫ u in Ioi (0 : ℝ), ‖Fn n u‖ := by
    simp_rw [hIntNorm]
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      ((Real.summable_pow_div_factorial (|a| / t)).mul_left (1 / t))
    rw [show 1 / t * ((|a| / t) ^ n / (n ! : ℝ)) = |a| ^ n / ((n ! : ℝ) * t ^ (n + 1)) by
      rw [div_pow, pow_succ]; field_simp]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    gcongr
    omega
  have hswap := integral_tsum_of_summable_integral_norm hint hsummable
  have heq : ∫ u in Ioi (0 : ℝ), Real.exp (-(t * u)) * G (a * u) =
      ∑' n, (-a) ^ n / (((n + 1)! : ℝ) * t ^ (n + 1)) := by
    simp_rw [hpt]
    rw [← hswap]
    simp_rw [hInt]
  rw [heq, ← tsum_mul_left]
  have hexp := NormedSpace.expSeries_div_hasSum_exp (-(a / t))
  rw [← Real.exp_eq_exp_ℝ] at hexp
  have h1 := (hasSum_nat_add_iff' 1).mpr hexp
  rw [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at h1
  have h3 : HasSum (fun n : ℕ => a * ((-a) ^ n / (((n + 1)! : ℝ) * t ^ (n + 1))))
      (1 - Real.exp (-(a / t))) := by
    have hfun : (fun n : ℕ => a * ((-a) ^ n / (((n + 1)! : ℝ) * t ^ (n + 1)))) =
        fun n : ℕ => -((-(a / t)) ^ (n + 1) / ((n + 1)! : ℝ)) := by
      funext n
      have ht' : t ≠ 0 := ht.ne'
      rw [show (-(a / t)) ^ (n + 1) = (-a) ^ n * (-a) / t ^ (n + 1) by
        rw [← pow_succ, ← div_pow, neg_div]]
      first | (field_simp; ring) | field_simp
    rw [hfun, show (1 - Real.exp (-(a / t))) = -(Real.exp (-(a / t)) - 1) by ring]
    exact h1.neg
  exact h3.tsum_eq

/-! ## The Bessel-type integral relative to Gamma -/

theorem hasDerivAt_add_rpow {σ c : ℝ} (hσ : 1 < σ) (hc : 0 < c) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (fun v : ℝ => -(c + v) ^ (1 - σ) / (σ - 1)) ((c + x) ^ (-σ)) x := by
  have hx1 : 0 < c + x := by linarith
  have h := ((hasDerivAt_id x).const_add c).rpow_const (p := 1 - σ) (Or.inl hx1.ne')
  refine (h.neg.div_const (σ - 1)).congr_deriv ?_
  have : σ - 1 ≠ 0 := by linarith
  simp only [id]
  rw [show 1 - σ - 1 = -σ by ring]
  first | (field_simp; ring) | field_simp

theorem tendsto_add_rpow {σ : ℝ} (hσ : 1 < σ) (c : ℝ) :
    Tendsto (fun v : ℝ => -(c + v) ^ (1 - σ) / (σ - 1)) atTop (nhds 0) := by
  have h := (tendsto_rpow_neg_atTop (by linarith : 0 < σ - 1)).comp
    (tendsto_atTop_add_const_left atTop c tendsto_id)
  have h2 := (h.neg.div_const (σ - 1))
  simp only [neg_zero, zero_div] at h2
  refine h2.congr (fun v => ?_)
  simp only [Function.comp, id, neg_sub]

theorem continuousWithinAt_add_rpow (σ : ℝ) {c : ℝ} (hc : 0 < c) :
    ContinuousWithinAt (fun v : ℝ => -(c + v) ^ (1 - σ) / (σ - 1)) (Ici 0) 0 := by
  apply ContinuousAt.continuousWithinAt
  exact (((continuousAt_const.add continuousAt_id).rpow_const
    (Or.inl (by simp; exact hc.ne' : c + (0 : ℝ) ≠ 0))).neg).div_const _

theorem integrableOn_add_rpow {σ c : ℝ} (hσ : 1 < σ) (hc : 0 < c) :
    IntegrableOn (fun v : ℝ => (c + v) ^ (-σ)) (Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg (continuousWithinAt_add_rpow σ hc)
    (fun x hx => hasDerivAt_add_rpow hσ hc (le_of_lt hx))
    (fun x hx => Real.rpow_nonneg (by linarith [hx.out]) _) (tendsto_add_rpow hσ c)

theorem integral_add_rpow {σ c : ℝ} (hσ : 1 < σ) (hc : 0 < c) :
    ∫ v in Ioi (0 : ℝ), (c + v) ^ (-σ) = c ^ (1 - σ) / (σ - 1) := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg (continuousWithinAt_add_rpow σ hc)
    (fun x hx => hasDerivAt_add_rpow hσ hc (le_of_lt hx))
    (fun x hx => Real.rpow_nonneg (by linarith [hx.out]) _) (tendsto_add_rpow hσ c)]
  simp only [add_zero]
  ring

theorem integrableOn_one_add_rpow {σ : ℝ} (hσ : 1 < σ) :
    IntegrableOn (fun v : ℝ => (1 + v) ^ (-σ)) (Ioi 0) :=
  integrableOn_add_rpow hσ one_pos

theorem integral_one_add_rpow {σ : ℝ} (hσ : 1 < σ) :
    ∫ v in Ioi (0 : ℝ), (1 + v) ^ (-σ) = 1 / (σ - 1) := by
  rw [integral_add_rpow hσ one_pos, Real.one_rpow]

/-- `J(ν) = ∫₀^∞ t^{ν−1} e^{−a(t+1/t)} dt` (`= 2 K_ν(2a)`). -/
def J (a : ℝ) (ν : ℂ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (ν - 1) * (Real.exp (-(a * (t + t⁻¹))) : ℂ)

/-- The remainder `E(ν) = ∫₀^∞ G(a²v) (1+v)^{−ν} dv`. -/
def E (a : ℝ) (ν : ℂ) : ℂ :=
  ∫ v in Ioi (0 : ℝ), (G (a ^ 2 * v) : ℂ) * (((1 + v)⁻¹ : ℝ) : ℂ) ^ ν

theorem norm_inv_cpow {v : ℝ} (hv : 0 ≤ v) (ν : ℂ) :
    ‖(((1 + v)⁻¹ : ℝ) : ℂ) ^ ν‖ = (1 + v) ^ (-ν.re) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), Real.inv_rpow (by linarith),
    Real.rpow_neg (by linarith)]

/-- **The remainder is uniformly small.** `|E(ν)| ≤ 1/(Re ν − 1)`, whatever `Im ν`. -/
theorem norm_E_le (a : ℝ) {ν : ℂ} (hν : 1 < ν.re) : ‖E a ν‖ ≤ 1 / (ν.re - 1) := by
  rw [← integral_one_add_rpow hν]
  apply MeasureTheory.norm_integral_le_of_norm_le (integrableOn_one_add_rpow hν)
  rw [ae_restrict_iff' measurableSet_Ioi]
  refine Eventually.of_forall (fun v hv => ?_)
  have hv0 : 0 ≤ v := le_of_lt hv
  rw [norm_mul, norm_inv_cpow hv0, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (Real.rpow_nonneg (by linarith) _)
    (abs_G_le (by positivity))

/-- The Gamma integral with a real rate. -/
theorem integral_cpow_mul_exp {r : ℝ} (hr : 0 < r) {ν : ℂ} (hν : 0 < ν.re) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (ν - 1) * (Real.exp (-(r * t)) : ℂ) =
      ((r⁻¹ : ℝ) : ℂ) ^ ν * Complex.Gamma ν := by
  have h := Complex.integral_cpow_mul_exp_neg_mul_Ioi hν hr
  rw [show ((r⁻¹ : ℝ) : ℂ) = 1 / (r : ℂ) by push_cast; ring, ← h]
  congr 1; ext t; push_cast; rfl

theorem integrableOn_cpow_mul_exp {r : ℝ} (hr : 0 < r) {ν : ℂ} (hν : 0 < ν.re) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (ν - 1) * (Real.exp (-(r * t)) : ℂ)) (Ioi 0) := by
  apply Integrable.of_integral_ne_zero
  rw [integral_cpow_mul_exp hr hν]
  refine mul_ne_zero ?_ (Complex.Gamma_ne_zero_of_re_pos hν)
  rw [Ne, Complex.cpow_eq_zero_iff]
  exact fun h => (Complex.ofReal_ne_zero.mpr (inv_ne_zero hr.ne')) h.1

theorem norm_cpow_mul_exp {t : ℝ} (ht : 0 < t) (ν : ℂ) (x : ℝ) :
    ‖(t : ℂ) ^ (ν - 1) * (Real.exp x : ℂ)‖ = t ^ (ν.re - 1) * Real.exp x := by
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  simp

/-- **`J` relative to Gamma.** `J(ν) = a^{−ν} Γ(ν) (1 − a² E(ν))` for `a > 0`, `Re ν > 1`. -/
theorem J_eq {a : ℝ} (ha : 0 < a) {ν : ℂ} (hν : 1 < ν.re) :
    J a ν = ((a⁻¹ : ℝ) : ℂ) ^ ν * Complex.Gamma ν * (1 - (a : ℂ) ^ 2 * E a ν) := by
  have hσ : 0 < ν.re := by linarith
  have hGm : Measurable G := continuous_G.measurable
  set μ : Measure ℝ := volume.restrict (Ioi 0) with hμ
  set K : ℝ → ℝ → ℂ := fun t u => ((a * G (a * u) : ℝ) : ℂ) *
    ((t : ℂ) ^ (ν - 1) * (Real.exp (-((a + u) * t)) : ℂ)) with hK
  -- (1) integrability of the `J` integrand
  have hJint : IntegrableOn
      (fun t : ℝ => (t : ℂ) ^ (ν - 1) * (Real.exp (-(a * (t + t⁻¹))) : ℂ)) (Ioi 0) := by
    refine MeasureTheory.Integrable.mono (integrableOn_cpow_mul_exp ha hσ) ?_ ?_
    · exact (by fun_prop : Measurable fun t : ℝ =>
        (t : ℂ) ^ (ν - 1) * (Real.exp (-(a * (t + t⁻¹))) : ℂ)).aestronglyMeasurable
    · rw [ae_restrict_iff' measurableSet_Ioi]
      refine Eventually.of_forall (fun t ht => ?_)
      have ht0 : 0 < t := ht
      rw [norm_cpow_mul_exp ht0, norm_cpow_mul_exp ht0]
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg ht0.le _)
      apply Real.exp_le_exp.mpr
      have : 0 ≤ a * t⁻¹ := by positivity
      nlinarith
  -- (2) the difference as an iterated integral
  have hdiff : ((a⁻¹ : ℝ) : ℂ) ^ ν * Complex.Gamma ν - J a ν =
      ∫ t in Ioi (0 : ℝ), ∫ u in Ioi (0 : ℝ), K t u := by
    rw [← integral_cpow_mul_exp ha hσ, J, ← integral_sub (integrableOn_cpow_mul_exp ha hσ) hJint]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    have ht0 : 0 < t := ht
    have hl := laplace_G ht0 a
    have hK' : ∫ u in Ioi (0 : ℝ), K t u = (t : ℂ) ^ (ν - 1) * (Real.exp (-(a * t)) : ℂ) *
        ((a * ∫ u in Ioi (0 : ℝ), Real.exp (-(t * u)) * G (a * u) : ℝ) : ℂ) := by
      rw [← MeasureTheory.integral_const_mul, ← integral_complex_ofReal, ← MeasureTheory.integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi (fun u _ => ?_)
      simp only [hK]
      rw [show -((a + u) * t) = -(a * t) + -(t * u) by ring, Real.exp_add]
      push_cast; ring
    rw [hK', hl, show -(a * (t + t⁻¹)) = -(a * t) + -(a / t) by rw [div_eq_mul_inv]; ring,
      Real.exp_add]
    push_cast; ring
  -- (3) Fubini
  have hmeasK : AEStronglyMeasurable (Function.uncurry K) (μ.prod μ) := by
    have : Measurable (fun p : ℝ × ℝ => ((a * G (a * p.2) : ℝ) : ℂ) *
        ((p.1 : ℂ) ^ (ν - 1) * (Real.exp (-((a + p.2) * p.1)) : ℂ))) := by fun_prop
    exact this.aestronglyMeasurable
  have hnormK : ∀ u ∈ Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ), ‖K t u‖ =
      |a * G (a * u)| * (((a + u)⁻¹) ^ ν.re * Real.Gamma ν.re) := by
    intro u hu
    have hau : 0 < a + u := by linarith [hu.out]
    have : ∀ t ∈ Ioi (0 : ℝ), ‖K t u‖ = |a * G (a * u)| * (t ^ (ν.re - 1) * Real.exp (-((a + u) * t))) := by
      intro t ht
      simp only [hK]
      rw [norm_mul, norm_cpow_mul_exp ht, Complex.norm_real, Real.norm_eq_abs]
    rw [setIntegral_congr_fun measurableSet_Ioi this, MeasureTheory.integral_const_mul,
      Real.integral_rpow_mul_exp_neg_mul_Ioi hσ hau, one_div]
  have hprod : Integrable (Function.uncurry K) (μ.prod μ) := by
    rw [integrable_prod_iff' hmeasK]
    constructor
    · rw [hμ, ae_restrict_iff' measurableSet_Ioi]
      refine Eventually.of_forall (fun u hu => ?_)
      have hau : 0 < a + u := by linarith [hu.out]
      show Integrable (fun t : ℝ => ((a * G (a * u) : ℝ) : ℂ) *
        ((t : ℂ) ^ (ν - 1) * (Real.exp (-((a + u) * t)) : ℂ))) _
      exact (integrableOn_cpow_mul_exp hau hσ).const_mul _
    · have hbound : IntegrableOn (fun u : ℝ => a * Real.Gamma ν.re * (a + u) ^ (-ν.re)) (Ioi 0) :=
        (integrableOn_add_rpow hν ha).const_mul _
      refine Integrable.congr (f := fun u => |a * G (a * u)| * (((a + u)⁻¹) ^ ν.re *
        Real.Gamma ν.re)) ?_ ?_
      · refine hbound.mono' (by fun_prop : Measurable fun u : ℝ => |a * G (a * u)| *
          (((a + u)⁻¹) ^ ν.re * Real.Gamma ν.re)).aestronglyMeasurable ?_
        rw [ae_restrict_iff' measurableSet_Ioi]
        refine Eventually.of_forall (fun u hu => ?_)
        have hu0 : 0 ≤ u := le_of_lt hu
        have hau : 0 < a + u := by linarith
        have hGam : 0 < Real.Gamma ν.re := Real.Gamma_pos_of_pos hσ
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.inv_rpow hau.le,
          ← Real.rpow_neg hau.le, abs_mul, abs_of_pos ha]
        have hG1 := abs_G_le (by positivity : 0 ≤ a * u)
        have hp : 0 ≤ (a + u) ^ (-ν.re) := Real.rpow_nonneg hau.le _
        calc a * |G (a * u)| * ((a + u) ^ (-ν.re) * Real.Gamma ν.re)
            ≤ a * 1 * ((a + u) ^ (-ν.re) * Real.Gamma ν.re) := by gcongr
          _ = a * Real.Gamma ν.re * (a + u) ^ (-ν.re) := by ring
      · rw [hμ, EventuallyEq, ae_restrict_iff' measurableSet_Ioi]
        exact Eventually.of_forall (fun u hu => (hnormK u hu).symm)
  rw [integral_integral_swap hprod] at hdiff
  have hinner : ∀ u ∈ Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ), K t u =
      ((a * G (a * u) : ℝ) : ℂ) * ((((a + u)⁻¹ : ℝ) : ℂ) ^ ν * Complex.Gamma ν) := by
    intro u hu
    have hau : 0 < a + u := by linarith [hu.out]
    simp only [hK]
    rw [MeasureTheory.integral_const_mul, integral_cpow_mul_exp hau hσ]
  rw [setIntegral_congr_fun measurableSet_Ioi hinner] at hdiff
  -- (4) the substitution `u = a v`
  set g : ℝ → ℂ := fun u => ((a * G (a * u) : ℝ) : ℂ) * ((((a + u)⁻¹ : ℝ) : ℂ) ^ ν *
    Complex.Gamma ν) with hg
  have h := integral_comp_mul_left_Ioi g 0 ha
  rw [mul_zero] at h
  have h' : ∫ u in Ioi (0 : ℝ), g u = (a : ℂ) * ∫ v in Ioi (0 : ℝ), g (a * v) := by
    rw [h, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ ha.ne',
      Complex.ofReal_one, one_mul]
  have hsub : ∫ u in Ioi (0 : ℝ), g u =
      (a : ℂ) ^ 2 * (((a⁻¹ : ℝ) : ℂ) ^ ν * Complex.Gamma ν) * E a ν := by
    rw [h', E, ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun v hv => ?_)
    have hv0 : 0 ≤ v := le_of_lt hv
    simp only [hg]
    have hinv : (a + a * v)⁻¹ = a⁻¹ * (1 + v)⁻¹ := by
      rw [show a + a * v = a * (1 + v) by ring, mul_inv]
    rw [hinv, Complex.ofReal_mul a⁻¹ (1 + v)⁻¹, Complex.mul_cpow_ofReal_nonneg (by positivity) (by positivity),
      show a * (a * v) = a ^ 2 * v by ring]
    push_cast; ring
  rw [show (∫ u in Ioi (0 : ℝ), ((a * G (a * u) : ℝ) : ℂ) * ((((a + u)⁻¹ : ℝ) : ℂ) ^ ν *
    Complex.Gamma ν)) = ∫ u in Ioi (0 : ℝ), g u from rfl, hsub] at hdiff
  linear_combination -hdiff

end

end RHClose.BesselGamma
