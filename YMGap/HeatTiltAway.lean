import YMGap.HeatImages

/-!
# The tilt's slope away from `π`: the images move it by at most `800 e^{−π²/c_s}` (2026-11-24)

Tom, 2026-11-23: "please in order". The first open item of the `SO(3) × ℤ/2` line, step three: `HeatJacobi.ImageSlope`
on `(0, π/2]`.

## The statement

For `c ∈ (0, c_s]`, `c_s ≤ 1`, and `0 < y ≤ x ≤ π/2`,
`Ψ(x) − Ψ(y) ≥ (1 − 800σ)((1 − cos x) − (1 − cos y))`, `Ψ = 4 log H_c − log H_{c/4} − 3 log sin θ`,
`σ = e^{−π²/c_s} < 1/1000` (**`imageSlope_away`**). So the tilt's log rises at least `0.2` per unit of `1 − cos θ`
there, and at least `1 − 800σ → 1` as `c_s → 0`.

## The proof

* **The pairs.** `H_ε(θ) = θ(1 + Q_ε(θ))`, `Q_ε = Σ_{K≥1} q_K`, `q_K(θ) = 2A_K(cosh(aθ) − b sinh(aθ)/θ)`, with
  `A_K = e^{−4π²K²/ε}`, `a = 4πK/ε`, `b = 2πK`: the images `K` and `−K` together (`pair_eq`, `imgSum_eq_Q`).
* **Each pair is small and Lipschitz in `θ²`** on `(0, π/2]`, for `ε ≤ 1`: `|q_K| ≤ 18 s^K` and
  `|q_K(x) − q_K(y)| ≤ 30 s^K (x² − y²)`, `s = e^{−π²/ε}` (`q_abs_le`, `q_lip`). The derivative is explicit,
  `|f'(θ)| ≤ θ cosh(aθ)(a² + ba³/3)`, from `sinh v ≤ v cosh v` and `v cosh v − sinh v ≤ (v³/3) cosh v`; then
  `Tⁿe^{−T} ≤ n!` with `T = π²K²/ε`.
* **Summed**: `|Q| ≤ 18s/(1 − s)`, `|Q(x) − Q(y)| ≤ 30s/(1 − s)(x² − y²)` (`Q_abs_le`, `Q_lip`); `log(1 + Q)` moves by
  at most `|ΔQ|/(1 − |Q|)` (`log_one_add_lip`).
* **In `1 − cos θ`**: `x² − y² ≤ (π²/2)((1 − cos x) − (1 − cos y))` on `(0, π/2]` (`sq_sub_le_h`, Jordan).
* With `HeatSlope.curvature_slope` (the image `K = 0`: `λ = 1`), the images take at most
  `5 · 30σ(π²/2)/((1 − σ)(1 − 18σ/(1−σ))) ≤ 800σ`.

## Near `π`, and the wiring

* `ImageSlopeNearPi c_s λ` (open): the same on `[π/2, π)`. **`imageSlope_of_parts`**: with `λ ≤ 1 − 800σ` the two halves
  give `HeatJacobi.ImageSlope` (glued at `π/2`). **`jointExistenceWithGapAt₂_of_nearPi`**: the terminal at
  `SO(3) × ℤ/2` through `HeatSlope`'s door needs only `ImageSlopeNearPi` on the slope's side.

Standard axioms (checked 2026-11-24).
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.HeatTiltAway

open Real Set YangMills.HeatJacobi YangMills.HeatImages YangMills.HeatSlope

/-! ## Two inequalities for `sinh` and `cosh` -/

theorem sinh_le_mul_cosh {v : ℝ} (hv : 0 ≤ v) : Real.sinh v ≤ v * Real.cosh v := by
  let k : ℝ → ℝ := fun v => v * Real.cosh v - Real.sinh v
  have hk : ∀ x, HasDerivAt k (x * Real.sinh x) x := by
    intro x
    exact (((hasDerivAt_id' x).mul (Real.hasDerivAt_cosh x)).sub (Real.hasDerivAt_sinh x)).congr_deriv (by ring)
  have hmono : MonotoneOn k (Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun x _ => (hk x).continuousAt.continuousWithinAt) (fun x _ => (hk x).hasDerivWithinAt)
    intro x hx
    rw [interior_Ici] at hx
    exact mul_nonneg (le_of_lt hx) (Real.sinh_nonneg_iff.mpr (le_of_lt hx))
  have := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hv) hv
  simp only [k, zero_mul, Real.sinh_zero, sub_zero] at this
  linarith

theorem vcosh_sub_sinh_le {v : ℝ} (hv : 0 ≤ v) : v * Real.cosh v - Real.sinh v ≤ v ^ 3 / 3 * Real.cosh v := by
  let k : ℝ → ℝ := fun v => v ^ 3 / 3 * Real.cosh v - (v * Real.cosh v - Real.sinh v)
  have hk : ∀ x, HasDerivAt k (x ^ 2 * Real.cosh x - x * Real.sinh x + x ^ 3 / 3 * Real.sinh x) x := by
    intro x
    have h1 := ((hasDerivAt_pow 3 x).div_const 3).mul (Real.hasDerivAt_cosh x)
    have h2 := ((hasDerivAt_id' x).mul (Real.hasDerivAt_cosh x)).sub (Real.hasDerivAt_sinh x)
    exact (h1.sub h2).congr_deriv (by norm_num; ring)
  have hmono : MonotoneOn k (Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun x _ => (hk x).continuousAt.continuousWithinAt) (fun x _ => (hk x).hasDerivWithinAt)
    intro x hx
    rw [interior_Ici] at hx
    have hx0 : 0 < x := hx
    have hs : 0 ≤ Real.sinh x := Real.sinh_nonneg_iff.mpr hx0.le
    have hc := sinh_le_mul_cosh hx0.le
    have : 0 ≤ x ^ 3 / 3 * Real.sinh x := by positivity
    nlinarith
  have := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hv) hv
  simp only [k] at this
  norm_num at this
  linarith

lemma cosh_le_exp {v : ℝ} (hv : 0 ≤ v) : Real.cosh v ≤ Real.exp v := by
  rw [Real.cosh_eq]
  have : Real.exp (-v) ≤ Real.exp v := Real.exp_le_exp.mpr (by linarith)
  linarith

/-! ## The pair function -/

/-- `f(θ) = cosh(aθ) − b sinh(aθ)/θ`. -/
def pairF (a b θ : ℝ) : ℝ := Real.cosh (a * θ) - b * (Real.sinh (a * θ) / θ)

theorem pairF_hasDerivAt (a b : ℝ) {θ : ℝ} (hθ : θ ≠ 0) :
    HasDerivAt (pairF a b)
      (a * Real.sinh (a * θ) - b * ((a * θ * Real.cosh (a * θ) - Real.sinh (a * θ)) / θ ^ 2)) θ := by
  have h1 : HasDerivAt (fun t => a * t) a θ := by simpa using (hasDerivAt_id' θ).const_mul a
  have hc := (Real.hasDerivAt_cosh (a * θ)).comp θ h1
  have hs := (Real.hasDerivAt_sinh (a * θ)).comp θ h1
  have hq := hs.div (hasDerivAt_id' θ) hθ
  have := hc.sub (hq.const_mul b)
  unfold pairF
  refine this.congr_deriv ?_
  simp only [Function.comp_apply]
  field_simp

theorem pairF_deriv_le {a b θ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hθ : 0 < θ) :
    |a * Real.sinh (a * θ) - b * ((a * θ * Real.cosh (a * θ) - Real.sinh (a * θ)) / θ ^ 2)|
      ≤ θ * Real.cosh (a * θ) * (a ^ 2 + b * a ^ 3 / 3) := by
  have hv : 0 ≤ a * θ := mul_nonneg ha hθ.le
  have h1 := sinh_le_mul_cosh hv
  have h2 := vcosh_sub_sinh_le hv
  have h3 : 0 ≤ a * θ * Real.cosh (a * θ) - Real.sinh (a * θ) := by linarith
  have hs0 : 0 ≤ Real.sinh (a * θ) := Real.sinh_nonneg_iff.mpr hv
  have hc0 : 0 < Real.cosh (a * θ) := Real.cosh_pos _
  have hθ2 : 0 < θ ^ 2 := by positivity
  have t1 : a * Real.sinh (a * θ) ≤ a * (a * θ * Real.cosh (a * θ)) := mul_le_mul_of_nonneg_left h1 ha
  have t2 : (a * θ * Real.cosh (a * θ) - Real.sinh (a * θ)) / θ ^ 2 ≤ a ^ 3 * θ / 3 * Real.cosh (a * θ) := by
    rw [div_le_iff₀ hθ2]
    have : (a * θ) ^ 3 / 3 * Real.cosh (a * θ) = a ^ 3 * θ / 3 * Real.cosh (a * θ) * θ ^ 2 := by ring
    linarith
  have t3 : 0 ≤ (a * θ * Real.cosh (a * θ) - Real.sinh (a * θ)) / θ ^ 2 := div_nonneg h3 hθ2.le
  rw [abs_le]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left t2 hb, mul_nonneg ha hs0]
  · nlinarith [mul_nonneg hb t3]

theorem pairF_abs_le {a b θ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hθ : 0 < θ) :
    |pairF a b θ| ≤ Real.cosh (a * θ) * (1 + a * b) := by
  unfold pairF
  have hv : 0 ≤ a * θ := mul_nonneg ha hθ.le
  have h1 := sinh_le_mul_cosh hv
  have hs0 : 0 ≤ Real.sinh (a * θ) := Real.sinh_nonneg_iff.mpr hv
  have hc0 : 0 < Real.cosh (a * θ) := Real.cosh_pos _
  have hq : Real.sinh (a * θ) / θ ≤ a * Real.cosh (a * θ) := by
    rw [div_le_iff₀ hθ]; linarith
  have hq0 : 0 ≤ Real.sinh (a * θ) / θ := div_nonneg hs0 hθ.le
  rw [abs_le]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hq hb]

/-- **The pair function is Lipschitz in `θ²`**: `|f(x) − f(y)| ≤ (C/2)(x² − y²)` on `(0, π/2]` when `|f'(t)| ≤ C t`. -/
theorem pairF_lip {a b C : ℝ} (hC : ∀ t ∈ Ioo 0 (π / 2),
      |a * Real.sinh (a * t) - b * ((a * t * Real.cosh (a * t) - Real.sinh (a * t)) / t ^ 2)| ≤ C * t)
    {x y : ℝ} (hy : 0 < y) (hyx : y ≤ x) (hx : x ≤ π / 2) :
    |pairF a b x - pairF a b y| ≤ C / 2 * (x ^ 2 - y ^ 2) := by
  have hD : ∀ t ∈ Ioc 0 (π / 2), HasDerivAt (pairF a b)
      (a * Real.sinh (a * t) - b * ((a * t * Real.cosh (a * t) - Real.sinh (a * t)) / t ^ 2)) t :=
    fun t ht => pairF_hasDerivAt a b ht.1.ne'
  have hsq : ∀ t, HasDerivAt (fun t : ℝ => C / 2 * t ^ 2) (C * t) t := fun t =>
    ((hasDerivAt_pow 2 t).const_mul (C / 2)).congr_deriv (by norm_num; ring)
  have hup : MonotoneOn (fun t => C / 2 * t ^ 2 - pairF a b t) (Ioc 0 (π / 2)) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioc 0 (π / 2))
      (fun t ht => ((hsq t).sub (hD t ht)).continuousAt.continuousWithinAt)
      (fun t ht => ((hsq t).sub (hD t (Ioo_subset_Ioc_self (by rwa [interior_Ioc] at ht)))).hasDerivWithinAt)
    intro t ht
    rw [interior_Ioc] at ht
    have := (abs_le.mp (hC t ht)).2
    linarith
  have hlo : MonotoneOn (fun t => C / 2 * t ^ 2 + pairF a b t) (Ioc 0 (π / 2)) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioc 0 (π / 2))
      (fun t ht => ((hsq t).add (hD t ht)).continuousAt.continuousWithinAt)
      (fun t ht => ((hsq t).add (hD t (Ioo_subset_Ioc_self (by rwa [interior_Ioc] at ht)))).hasDerivWithinAt)
    intro t ht
    rw [interior_Ioc] at ht
    have := (abs_le.mp (hC t ht)).1
    linarith
  have hyI : y ∈ Ioc 0 (π / 2) := ⟨hy, hyx.trans hx⟩
  have hxI : x ∈ Ioc 0 (π / 2) := ⟨hy.trans_le hyx, hx⟩
  have h1 := hup hyI hxI hyx
  have h2 := hlo hyI hxI hyx
  simp only at h1 h2
  rw [abs_le]
  constructor <;> linarith

/-! ## The pairs of images -/

/-- The pair `K = m + 1`: `q_K(θ) = 2A (cosh(aθ) − b sinh(aθ)/θ)`. -/
def qPair (ε : ℝ) (m : ℕ) (θ : ℝ) : ℝ :=
  2 * Real.exp (-(4 * π ^ 2 * ((m : ℝ) + 1) ^ 2 / ε)) * pairF (4 * π * ((m : ℝ) + 1) / ε) (2 * π * ((m : ℝ) + 1)) θ

/-- **The images `K` and `−K` together are `θ q_K(θ)`.** -/
theorem pair_eq {ε θ : ℝ} (hε : ε ≠ 0) (hθ : θ ≠ 0) (m : ℕ) :
    imgTerm ε θ ((m : ℤ) + 1) + imgTerm ε θ (-((m : ℤ) + 1)) = θ * qPair ε m θ := by
  unfold imgTerm qPair pairF
  push_cast
  set K : ℝ := (m : ℝ) + 1
  rw [Real.cosh_eq, Real.sinh_eq]
  have e1 : Real.exp (-(4 * π * K * (θ + π * K) / ε))
      = Real.exp (-(4 * π ^ 2 * K ^ 2 / ε)) * Real.exp (-(4 * π * K / ε * θ)) := by
    rw [← Real.exp_add]; congr 1; field_simp; ring
  have e2 : Real.exp (-(4 * π * -K * (θ + π * -K) / ε))
      = Real.exp (-(4 * π ^ 2 * K ^ 2 / ε)) * Real.exp (4 * π * K / ε * θ) := by
    rw [← Real.exp_add]; congr 1; field_simp; ring
  rw [e1, e2]
  field_simp
  ring

/-- `Q_ε(θ) = Σ_m q_{m+1}(θ)`. -/
def Qsum (ε θ : ℝ) : ℝ := ∑' m : ℕ, qPair ε m θ

lemma T_bound {T : ℝ} (hT : 0 ≤ T) (n : ℕ) : T ^ n * Real.exp (-T) ≤ n.factorial := by
  have h := Real.pow_div_factorial_le_exp T hT n
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have e : Real.exp T * Real.exp (-T) = 1 := by rw [← Real.exp_add]; simp
  rw [div_le_iff₀ hf] at h
  nlinarith [Real.exp_pos (-T)]

/-- `A e^{aπ/2} ≤ e^{−2T}`, `T = π²K²/ε`, `K ≥ 1`. -/
lemma A_exp_le {ε K : ℝ} (hε : 0 < ε) (hK : 1 ≤ K) :
    Real.exp (-(4 * π ^ 2 * K ^ 2 / ε)) * Real.exp (4 * π * K / ε * (π / 2))
      ≤ Real.exp (-(2 * (π ^ 2 * K ^ 2 / ε))) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hπ := Real.pi_pos
  have hKK : K ≤ K ^ 2 := by nlinarith
  have e : -(4 * π ^ 2 * K ^ 2 / ε) + 4 * π * K / ε * (π / 2) = -(4 * π ^ 2 * K ^ 2 - 2 * π ^ 2 * K) / ε := by ring
  have e2 : -(2 * (π ^ 2 * K ^ 2 / ε)) = -(2 * π ^ 2 * K ^ 2) / ε := by ring
  rw [e, e2]
  apply div_le_div_of_nonneg_right _ hε.le
  nlinarith

lemma expT_le_s {ε K : ℝ} (hε : 0 < ε) (hK : 1 ≤ K) {m : ℕ} (hm : K = (m : ℝ) + 1) :
    Real.exp (-(π ^ 2 * K ^ 2 / ε)) ≤ sNear ε ^ (m + 1) := by
  unfold sNear
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  push_cast
  rw [← hm]
  have hπ := Real.pi_pos
  have hKK : K ≤ K ^ 2 := by nlinarith
  have e : K * -(π ^ 2 / ε) = -(π ^ 2 * K / ε) := by ring
  rw [e, neg_le_neg_iff]
  exact div_le_div_of_nonneg_right (by nlinarith) hε.le

/-- The constants of the pair `K`: `ab = 8T`, `A e^{aπ/2} ≤ e^{−2T}`, `a² ≤ (16/π²)T²`, `ba³/3 ≤ (128/(3π²))T³`,
`e^{−T} ≤ s^K`, with `T = π²K²/ε ≥ π²`, for `ε ≤ 1`. -/
lemma pair_consts {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (m : ℕ) :
    ∃ T : ℝ, π ^ 2 ≤ T ∧
      (4 * π * ((m : ℝ) + 1) / ε) * (2 * π * ((m : ℝ) + 1)) = 8 * T ∧
      Real.exp (-(4 * π ^ 2 * ((m : ℝ) + 1) ^ 2 / ε)) * Real.exp (4 * π * ((m : ℝ) + 1) / ε * (π / 2))
        ≤ Real.exp (-(2 * T)) ∧
      (4 * π * ((m : ℝ) + 1) / ε) ^ 2 ≤ 16 / π ^ 2 * T ^ 2 ∧
      (2 * π * ((m : ℝ) + 1)) * (4 * π * ((m : ℝ) + 1) / ε) ^ 3 / 3 ≤ 128 / (3 * π ^ 2) * T ^ 3 ∧
      Real.exp (-T) ≤ sNear ε ^ (m + 1) := by
  set K : ℝ := (m : ℝ) + 1 with hK
  have hK1 : 1 ≤ K := by rw [hK]; have := Nat.cast_nonneg (α := ℝ) m; linarith
  have hK2 : 1 ≤ K ^ 2 := by nlinarith
  have hπ := Real.pi_pos
  refine ⟨π ^ 2 * K ^ 2 / ε, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ hε]; nlinarith [sq_nonneg π]
  · field_simp; ring
  · exact A_exp_le hε hK1
  · have e : 16 / π ^ 2 * (π ^ 2 * K ^ 2 / ε) ^ 2 = (4 * π * K / ε) ^ 2 * K ^ 2 := by field_simp; ring
    rw [e]
    have : 0 ≤ (4 * π * K / ε) ^ 2 := sq_nonneg _
    nlinarith
  · have e : 128 / (3 * π ^ 2) * (π ^ 2 * K ^ 2 / ε) ^ 3
        = 2 * π * K * (4 * π * K / ε) ^ 3 / 3 * K ^ 2 := by field_simp; ring
    rw [e]
    have h0 : 0 ≤ 2 * π * K * (4 * π * K / ε) ^ 3 / 3 := by positivity
    nlinarith
  · have := expT_le_s hε hK1 hK; exact this

/-- **Each pair is small**: `|q_K(θ)| ≤ 18 s^K` on `(0, π/2]`, `ε ≤ 1`. -/
theorem q_abs_le {ε θ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hθ : 0 < θ) (hθ2 : θ ≤ π / 2) (m : ℕ) :
    |qPair ε m θ| ≤ 18 * sNear ε ^ (m + 1) := by
  obtain ⟨T, hT1, hab, hA, -, -, hs⟩ := pair_consts hε hε1 m
  have hπ := Real.pi_pos
  have hT0 : 0 ≤ T := le_trans (sq_nonneg π) hT1
  have ha0 : 0 ≤ 4 * π * ((m : ℝ) + 1) / ε := by positivity
  have hb0 : 0 ≤ 2 * π * ((m : ℝ) + 1) := by positivity
  have hA0 : 0 < Real.exp (-(4 * π ^ 2 * ((m : ℝ) + 1) ^ 2 / ε)) := Real.exp_pos _
  unfold qPair
  generalize 4 * π * ((m : ℝ) + 1) / ε = a at ha0 hab hA ⊢
  generalize 2 * π * ((m : ℝ) + 1) = b at hb0 hab ⊢
  generalize Real.exp (-(4 * π ^ 2 * ((m : ℝ) + 1) ^ 2 / ε)) = A at hA0 hA ⊢
  have hf := pairF_abs_le ha0 hb0 hθ
  have hcosh : Real.cosh (a * θ) ≤ Real.exp (a * (π / 2)) :=
    (cosh_le_exp (mul_nonneg ha0 hθ.le)).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hθ2 ha0))
  have hTe := T_bound hT0 1
  simp only [pow_one, Nat.factorial_one, Nat.cast_one] at hTe
  have e2 : Real.exp (-(2 * T)) = Real.exp (-T) * Real.exp (-T) := by rw [← Real.exp_add]; ring_nf
  have hET := Real.exp_pos (-T)
  have hET1 : Real.exp (-T) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hE := Real.exp_pos (a * (π / 2))
  have hab0 : 0 ≤ 1 + a * b := by have := mul_nonneg ha0 hb0; linarith
  rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 2 * A)]
  calc 2 * A * |pairF a b θ| ≤ 2 * A * (Real.exp (a * (π / 2)) * (1 + a * b)) :=
        mul_le_mul_of_nonneg_left (hf.trans (mul_le_mul_of_nonneg_right hcosh hab0)) (by linarith)
    _ = 2 * (A * Real.exp (a * (π / 2))) * (1 + 8 * T) := by rw [hab]; ring
    _ ≤ 2 * Real.exp (-(2 * T)) * (1 + 8 * T) := by
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        linarith
    _ = 2 * Real.exp (-T) * (Real.exp (-T) + 8 * (T * Real.exp (-T))) := by rw [e2]; ring
    _ ≤ 2 * Real.exp (-T) * (1 + 8 * 1) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        linarith
    _ = 18 * Real.exp (-T) := by ring
    _ ≤ 18 * sNear ε ^ (m + 1) := by linarith

/-- **Each pair is Lipschitz in `θ²`**: `|q_K(x) − q_K(y)| ≤ 30 s^K (x² − y²)` on `(0, π/2]`, `ε ≤ 1`. -/
theorem q_lip {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (m : ℕ) {x y : ℝ} (hy : 0 < y) (hyx : y ≤ x) (hx : x ≤ π / 2) :
    |qPair ε m x - qPair ε m y| ≤ 30 * sNear ε ^ (m + 1) * (x ^ 2 - y ^ 2) := by
  obtain ⟨T, hT1, -, hA, ha2, hba3, hs⟩ := pair_consts hε hε1 m
  have hπ := Real.pi_pos
  have hT0 : 0 ≤ T := le_trans (sq_nonneg π) hT1
  have ha0 : 0 ≤ 4 * π * ((m : ℝ) + 1) / ε := by positivity
  have hb0 : 0 ≤ 2 * π * ((m : ℝ) + 1) := by positivity
  have hA0 : 0 < Real.exp (-(4 * π ^ 2 * ((m : ℝ) + 1) ^ 2 / ε)) := Real.exp_pos _
  unfold qPair
  generalize 4 * π * ((m : ℝ) + 1) / ε = a at ha0 hA ha2 hba3 ⊢
  generalize 2 * π * ((m : ℝ) + 1) = b at hb0 hba3 ⊢
  generalize Real.exp (-(4 * π ^ 2 * ((m : ℝ) + 1) ^ 2 / ε)) = A at hA0 hA ⊢
  have hp0 : 0 ≤ a ^ 2 + b * a ^ 3 / 3 := by
    have := mul_nonneg hb0 (pow_nonneg ha0 3); nlinarith [sq_nonneg a]
  have hE := Real.exp_pos (a * (π / 2))
  have hderiv : ∀ t ∈ Ioo 0 (π / 2),
      |a * Real.sinh (a * t) - b * ((a * t * Real.cosh (a * t) - Real.sinh (a * t)) / t ^ 2)|
        ≤ (Real.exp (a * (π / 2)) * (a ^ 2 + b * a ^ 3 / 3)) * t := by
    intro t ht
    have h := pairF_deriv_le ha0 hb0 ht.1
    have hcosh : Real.cosh (a * t) ≤ Real.exp (a * (π / 2)) :=
      (cosh_le_exp (mul_nonneg ha0 ht.1.le)).trans
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2.le ha0))
    calc _ ≤ t * Real.cosh (a * t) * (a ^ 2 + b * a ^ 3 / 3) := h
      _ ≤ t * Real.exp (a * (π / 2)) * (a ^ 2 + b * a ^ 3 / 3) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcosh ht.1.le) hp0
      _ = (Real.exp (a * (π / 2)) * (a ^ 2 + b * a ^ 3 / 3)) * t := by ring
  have hlip := pairF_lip hderiv hy hyx hx
  have hT2 := T_bound hT0 2
  have hT3 := T_bound hT0 3
  norm_num [Nat.factorial] at hT2 hT3
  have e2 : Real.exp (-(2 * T)) = Real.exp (-T) * Real.exp (-T) := by rw [← Real.exp_add]; ring_nf
  have hET := Real.exp_pos (-T)
  have hπ2 : 9.8 < π ^ 2 := by have := Real.pi_gt_d2; nlinarith
  have hAC : A * (Real.exp (a * (π / 2)) * (a ^ 2 + b * a ^ 3 / 3)) ≤ 30 * Real.exp (-T) := by
    have hpoly : a ^ 2 + b * a ^ 3 / 3 ≤ 16 / π ^ 2 * T ^ 2 + 128 / (3 * π ^ 2) * T ^ 3 := by linarith
    have h1 : 0 ≤ 16 / π ^ 2 := by positivity
    have h2 : 0 ≤ 128 / (3 * π ^ 2) := by positivity
    calc A * (Real.exp (a * (π / 2)) * (a ^ 2 + b * a ^ 3 / 3))
        = (A * Real.exp (a * (π / 2))) * (a ^ 2 + b * a ^ 3 / 3) := by ring
      _ ≤ Real.exp (-(2 * T)) * (16 / π ^ 2 * T ^ 2 + 128 / (3 * π ^ 2) * T ^ 3) :=
          mul_le_mul hA hpoly hp0 (Real.exp_pos _).le
      _ = Real.exp (-T) * (16 / π ^ 2 * (T ^ 2 * Real.exp (-T))
            + 128 / (3 * π ^ 2) * (T ^ 3 * Real.exp (-T))) := by rw [e2]; ring
      _ ≤ Real.exp (-T) * (16 / π ^ 2 * 2 + 128 / (3 * π ^ 2) * 6) := by
          apply mul_le_mul_of_nonneg_left _ hET.le
          nlinarith [mul_le_mul_of_nonneg_left hT2 h1, mul_le_mul_of_nonneg_left hT3 h2]
      _ = Real.exp (-T) * (288 / π ^ 2) := by field_simp; ring
      _ ≤ Real.exp (-T) * 30 := by
          apply mul_le_mul_of_nonneg_left _ hET.le
          rw [div_le_iff₀ (by positivity)]
          nlinarith
      _ = 30 * Real.exp (-T) := by ring
  have hxy : 0 ≤ x ^ 2 - y ^ 2 := by nlinarith
  rw [← mul_sub, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 2 * A)]
  calc 2 * A * |pairF a b x - pairF a b y|
      ≤ 2 * A * ((Real.exp (a * (π / 2)) * (a ^ 2 + b * a ^ 3 / 3)) / 2 * (x ^ 2 - y ^ 2)) :=
        mul_le_mul_of_nonneg_left hlip (by linarith)
    _ = A * (Real.exp (a * (π / 2)) * (a ^ 2 + b * a ^ 3 / 3)) * (x ^ 2 - y ^ 2) := by ring
    _ ≤ 30 * Real.exp (-T) * (x ^ 2 - y ^ 2) := mul_le_mul_of_nonneg_right hAC hxy
    _ ≤ 30 * sNear ε ^ (m + 1) * (x ^ 2 - y ^ 2) := by nlinarith

/-! ## Summed -/

lemma sNear_lt_thousandth {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) : sNear ε < 1 / 1000 := by
  unfold sNear
  have hπ : 3 < π := Real.pi_gt_three
  have h9 : 9 ≤ π ^ 2 / ε := by rw [le_div_iff₀ hε]; nlinarith
  have hexp : (1000 : ℝ) < Real.exp 9 := by
    have := Real.pow_div_factorial_le_exp 9 (by norm_num) 8
    norm_num [Nat.factorial] at this
    linarith
  have h1 : Real.exp (-(π ^ 2 / ε)) ≤ Real.exp (-9) := Real.exp_le_exp.mpr (by linarith)
  have h2 : Real.exp (-9) = 1 / Real.exp 9 := by rw [Real.exp_neg, one_div]
  rw [h2] at h1
  have : 1 / Real.exp 9 < 1 / 1000 := by
    rw [div_lt_div_iff₀ (Real.exp_pos 9) (by norm_num)]
    linarith
  linarith

lemma sNear_mono {ε ε' : ℝ} (hε : 0 < ε) (h : ε ≤ ε') : sNear ε ≤ sNear ε' := by
  unfold sNear
  apply Real.exp_le_exp.mpr
  rw [neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (sq_nonneg π) hε h

lemma hasSum_geom_succ {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (C : ℝ) :
    HasSum (fun m : ℕ => C * s ^ (m + 1)) (C * s / (1 - s)) := by
  have h := (hasSum_geometric_of_lt_one hs0 hs1).mul_left (C * s)
  have e : (fun m : ℕ => C * s * s ^ m) = fun m : ℕ => C * s ^ (m + 1) := by funext m; ring
  rw [← e, div_eq_mul_inv]
  exact h

lemma q_summable {ε θ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hθ : 0 < θ) (hθ2 : θ ≤ π / 2) :
    Summable fun m => qPair ε m θ := by
  have hs0 : 0 ≤ sNear ε := (Real.exp_pos _).le
  have hs1 : sNear ε < 1 := by have := sNear_lt_thousandth hε hε1; linarith
  exact Summable.of_norm_bounded (hasSum_geom_succ hs0 hs1 18).summable
    (fun m => by rw [Real.norm_eq_abs]; exact q_abs_le hε hε1 hθ hθ2 m)

/-- **`H_ε(θ) = θ (1 + Q_ε(θ))`.** -/
theorem imgSum_eq_Q {ε θ : ℝ} (hε : 0 < ε) (_hε1 : ε ≤ 1) (hθ : 0 < θ) (hθ2 : θ ≤ π / 2) :
    imgSum ε θ = θ * (1 + Qsum ε θ) := by
  have hπ := Real.pi_pos
  have hθπ : θ ≤ π := by linarith
  have hs1 := summable_pos hε hθ.le hθπ
  have hs2 := summable_neg (θ := θ) hε hθ.le hθπ
  have hs1' : Summable fun m : ℕ => imgTerm ε θ ((m : ℤ) + 1) := by
    have := (summable_nat_add_iff 1).mpr hs1
    refine this.congr fun m => ?_
    push_cast
    ring_nf
  have h0 : imgTerm ε θ 0 = θ := by unfold imgTerm; simp
  have hsplit : imgSum ε θ
      = θ + ∑' m : ℕ, (imgTerm ε θ ((m : ℤ) + 1) + imgTerm ε θ (-((m : ℤ) + 1))) := by
    rw [imgSum_eq_tsum, tsum_of_nat_of_neg_add_one hs1 hs2, hs1.tsum_eq_zero_add, hs1'.tsum_add hs2]
    push_cast
    rw [h0]
    ring_nf
  rw [hsplit]
  have e : (fun m : ℕ => imgTerm ε θ ((m : ℤ) + 1) + imgTerm ε θ (-((m : ℤ) + 1)))
      = fun m => θ * qPair ε m θ := by
    funext m
    exact pair_eq hε.ne' hθ.ne' m
  rw [e, tsum_mul_left]
  unfold Qsum
  ring

theorem Q_abs_le {ε θ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hθ : 0 < θ) (hθ2 : θ ≤ π / 2) :
    |Qsum ε θ| ≤ 18 * sNear ε / (1 - sNear ε) := by
  have hs0 : 0 ≤ sNear ε := (Real.exp_pos _).le
  have hs1 : sNear ε < 1 := by have := sNear_lt_thousandth hε hε1; linarith
  have h := tsum_of_norm_bounded (hasSum_geom_succ hs0 hs1 18)
    (fun m => by rw [Real.norm_eq_abs]; exact q_abs_le hε hε1 hθ hθ2 m)
  rw [Real.norm_eq_abs] at h
  exact h

theorem Q_lip {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {x y : ℝ} (hy : 0 < y) (hyx : y ≤ x) (hx : x ≤ π / 2) :
    |Qsum ε x - Qsum ε y| ≤ 30 * sNear ε / (1 - sNear ε) * (x ^ 2 - y ^ 2) := by
  have hs0 : 0 ≤ sNear ε := (Real.exp_pos _).le
  have hs1 : sNear ε < 1 := by have := sNear_lt_thousandth hε hε1; linarith
  have hx0 : 0 < x := hy.trans_le hyx
  have hsx := q_summable hε hε1 hx0 hx
  have hsy := q_summable hε hε1 hy (hyx.trans hx)
  have hD : HasSum (fun m : ℕ => 30 * sNear ε ^ (m + 1) * (x ^ 2 - y ^ 2))
      (30 * sNear ε / (1 - sNear ε) * (x ^ 2 - y ^ 2)) :=
    (hasSum_geom_succ hs0 hs1 30).mul_right (x ^ 2 - y ^ 2)
  have h := tsum_of_norm_bounded hD (fun m => by rw [Real.norm_eq_abs]; exact q_lip hε hε1 m hy hyx hx)
  rw [Real.norm_eq_abs] at h
  unfold Qsum
  rw [← hsx.tsum_sub hsy]
  exact h

/-! ## Two lemmas -/

lemma log_one_add_lip {u v δ : ℝ} (hδ : δ < 1) (hu : |u| ≤ δ) (hv : |v| ≤ δ) :
    |Real.log (1 + u) - Real.log (1 + v)| ≤ |u - v| / (1 - δ) := by
  have hu' := abs_le.mp hu
  have hv' := abs_le.mp hv
  have hu1 : 0 < 1 + u := by linarith
  have hv1 : 0 < 1 + v := by linarith
  have hd : 0 < 1 - δ := by linarith
  have hab : 0 ≤ |u - v| := abs_nonneg _
  rw [abs_le]
  constructor
  · have h := Real.log_le_sub_one_of_pos (div_pos hv1 hu1)
    rw [Real.log_div hv1.ne' hu1.ne'] at h
    have e : (1 + v) / (1 + u) - 1 = (v - u) / (1 + u) := by field_simp; ring
    rw [e] at h
    have a1 : v - u ≤ |u - v| := by rw [abs_sub_comm]; exact le_abs_self _
    have a2 : 1 - δ ≤ 1 + u := by linarith
    have h2 : (v - u) / (1 + u) ≤ |u - v| / (1 - δ) := by
      rw [div_le_div_iff₀ hu1 hd]
      nlinarith [mul_le_mul_of_nonneg_left a2 hab, mul_le_mul_of_nonneg_right a1 hd.le]
    have : -(|u - v| / (1 - δ)) ≤ -(Real.log (1 + v) - Real.log (1 + u)) := by linarith
    linarith
  · have h := Real.log_le_sub_one_of_pos (div_pos hu1 hv1)
    rw [Real.log_div hu1.ne' hv1.ne'] at h
    have e : (1 + u) / (1 + v) - 1 = (u - v) / (1 + v) := by field_simp; ring
    rw [e] at h
    have a1 : u - v ≤ |u - v| := le_abs_self _
    have a2 : 1 - δ ≤ 1 + v := by linarith
    have h2 : (u - v) / (1 + v) ≤ |u - v| / (1 - δ) := by
      rw [div_le_div_iff₀ hv1 hd]
      nlinarith [mul_le_mul_of_nonneg_left a2 hab, mul_le_mul_of_nonneg_right a1 hd.le]
    linarith

/-- **Jordan in `1 − cos`**: `x² − y² ≤ (π²/2)((1 − cos x) − (1 − cos y))` on `[0, π/2]`. -/
lemma sq_sub_le_h {x y : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) (hx : x ≤ π / 2) :
    x ^ 2 - y ^ 2 ≤ π ^ 2 / 2 * ((1 - Real.cos x) - (1 - Real.cos y)) := by
  have hπ := Real.pi_pos
  have hd : ∀ t, HasDerivAt (fun t => (1 - Real.cos t) - 2 / π ^ 2 * t ^ 2)
      (Real.sin t - 4 / π ^ 2 * t) t := by
    intro t
    exact (((hasDerivAt_const t (1 : ℝ)).sub (Real.hasDerivAt_cos t)).sub
      ((hasDerivAt_pow 2 t).const_mul (2 / π ^ 2))).congr_deriv (by norm_num; ring)
  have hmono : MonotoneOn (fun t => (1 - Real.cos t) - 2 / π ^ 2 * t ^ 2) (Icc 0 (π / 2)) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 (π / 2))
      (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => (hd t).hasDerivWithinAt)
    intro t ht
    rw [interior_Icc] at ht
    have hj := Real.mul_le_sin ht.1.le ht.2.le
    have h3 := Real.pi_gt_three
    have : 4 / π ^ 2 * t ≤ 2 / π * t := by
      apply mul_le_mul_of_nonneg_right _ ht.1.le
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  have := hmono ⟨hy, hyx.trans hx⟩ ⟨hy.trans hyx, hx⟩ hyx
  simp only at this
  have e : x ^ 2 - y ^ 2 = π ^ 2 / 2 * (2 / π ^ 2 * x ^ 2 - 2 / π ^ 2 * y ^ 2) := by field_simp
  rw [e]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith

/-! ## The slope away from `π` -/

/-- `Ψ = 4 log H_c − log H_{c/4} − 3 log sin θ`, the tilt's log up to a constant (`HeatJacobi.log_tilt_eq`). -/
def Psi (c θ : ℝ) : ℝ :=
  4 * Real.log (imgSum c θ) - Real.log (imgSum (c / 4) θ) - 3 * Real.log (Real.sin θ)

lemma Psi_eq {ε c θ : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hθ : 0 < θ) (hθ2 : θ ≤ π / 2) (hε : ε = c / 4)
    (h1 : 0 < 1 + Qsum c θ) (h2 : 0 < 1 + Qsum ε θ) :
    Psi c θ = 3 * Real.log (jac θ) + 4 * Real.log (1 + Qsum c θ) - Real.log (1 + Qsum ε θ) := by
  have hπ := Real.pi_pos
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ (by linarith)
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hε1 : ε ≤ 1 := by rw [hε]; linarith
  unfold Psi
  rw [imgSum_eq_Q hc hc1 hθ hθ2, ← hε, imgSum_eq_Q hε0 hε1 hθ hθ2, Real.log_mul hθ.ne' h1.ne',
    Real.log_mul hθ.ne' h2.ne']
  unfold jac
  rw [Real.log_div hθ.ne' hs.ne']
  ring

set_option maxHeartbeats 800000 in
/-- **The tilt's slope away from `π`**: for `c ∈ (0, c_s]`, `c_s ≤ 1`, on `(0, π/2]` the log of the tilt rises at least
`1 − 800 e^{−π²/c_s}` per unit of `1 − cos θ`. -/
theorem imageSlope_away {cs c : ℝ} (hcs1 : cs ≤ 1) (hc : 0 < c) (hccs : c ≤ cs) {x y : ℝ} (hy : 0 < y)
    (hyx : y ≤ x) (hx : x ≤ π / 2) :
    (1 - 800 * sNear cs) * ((1 - Real.cos x) - (1 - Real.cos y)) ≤ Psi c x - Psi c y := by
  have hπ := Real.pi_pos
  have hc1 : c ≤ 1 := hccs.trans hcs1
  have hc4 : 0 < c / 4 := by positivity
  have hc41 : c / 4 ≤ 1 := by linarith
  have hx0 : 0 < x := hy.trans_le hyx
  have hcs0 : 0 < cs := hc.trans_le hccs
  have hσ0' : 0 ≤ sNear cs := (Real.exp_pos _).le
  have hσ1' : sNear cs < 1 / 1000 := sNear_lt_thousandth hcs0 hcs1
  have hs1' : sNear c ≤ sNear cs := sNear_mono hc hccs
  have hs2' : sNear (c / 4) ≤ sNear cs := sNear_mono hc4 (by linarith)
  generalize sNear cs = σ at hσ0' hσ1' hs1' hs2' ⊢
  have hσ0 := hσ0'
  have hσ1 := hσ1'
  have hs1 := hs1'
  have hs2 := hs2'
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 18 * σ / (1 - σ) := ⟨_, rfl⟩
  have hδ1 : δ < 1 / 50 := by
    rw [hδ, div_lt_iff₀ (by linarith)]; linarith
  have hδ0 : 0 ≤ δ := by rw [hδ]; apply div_nonneg (by linarith) (by linarith)
  -- `|Q| ≤ δ` and `|ΔQ| ≤ L (x² − y²)` at `c` and `c/4`
  have hQb : ∀ ε, 0 < ε → ε ≤ 1 → sNear ε ≤ σ → ∀ θ, 0 < θ → θ ≤ π / 2 → |Qsum ε θ| ≤ δ := by
    intro ε hε hε1 hsε θ hθ hθ2
    have h := Q_abs_le hε hε1 hθ hθ2
    have hs0 : 0 ≤ sNear ε := (Real.exp_pos _).le
    refine h.trans ?_
    rw [hδ, div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = 30 * σ / (1 - σ) := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := by rw [hL]; apply div_nonneg (by linarith) (by linarith)
  have hQl : ∀ ε, 0 < ε → ε ≤ 1 → sNear ε ≤ σ → |Qsum ε x - Qsum ε y| ≤ L * (x ^ 2 - y ^ 2) := by
    intro ε hε hε1 hsε
    have h := Q_lip hε hε1 hy hyx hx
    have hs0 : 0 ≤ sNear ε := (Real.exp_pos _).le
    have hxy : 0 ≤ x ^ 2 - y ^ 2 := by nlinarith
    refine h.trans (mul_le_mul_of_nonneg_right ?_ hxy)
    rw [hL, div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  have hqx1 := hQb c hc hc1 hs1 x hx0 hx
  have hqy1 := hQb c hc hc1 hs1 y hy (hyx.trans hx)
  have hqx2 := hQb (c / 4) hc4 hc41 hs2 x hx0 hx
  have hqy2 := hQb (c / 4) hc4 hc41 hs2 y hy (hyx.trans hx)
  have pos : ∀ q : ℝ, |q| ≤ δ → 0 < 1 + q := fun q hq => by linarith [(abs_le.mp hq).1]
  rw [Psi_eq hc hc1 hx0 hx rfl (pos _ hqx1) (pos _ hqx2), Psi_eq hc hc1 hy (hyx.trans hx) rfl (pos _ hqy1) (pos _ hqy2)]
  have hcurv := curvature_slope x ⟨hx0, by linarith⟩ y ⟨hy, by linarith⟩ hyx
  have hl1 := log_one_add_lip (by linarith) hqx1 hqy1
  have hl2 := log_one_add_lip (by linarith) hqx2 hqy2
  have hd1 := hQl c hc hc1 hs1
  have hd2 := hQl (c / 4) hc4 hc41 hs2
  have hJ := sq_sub_le_h hy.le hyx hx
  have hh : 0 ≤ (1 - Real.cos x) - (1 - Real.cos y) := by
    have := Real.cos_le_cos_of_nonneg_of_le_pi hy.le (by linarith) hyx; linarith
  have hxy : 0 ≤ x ^ 2 - y ^ 2 := by nlinarith
  have hdpos : 0 < 1 - δ := by linarith
  -- each log moves by at most `L (x² − y²)/(1 − δ) ≤ L (π²/2) Δh / (1 − δ)`
  have hm1 : |Real.log (1 + Qsum c x) - Real.log (1 + Qsum c y)| ≤ L * (π ^ 2 / 2) / (1 - δ) *
      ((1 - Real.cos x) - (1 - Real.cos y)) := by
    refine hl1.trans ?_
    rw [div_le_iff₀ hdpos]
    have : L * (π ^ 2 / 2) / (1 - δ) * ((1 - Real.cos x) - (1 - Real.cos y)) * (1 - δ)
        = L * (π ^ 2 / 2 * ((1 - Real.cos x) - (1 - Real.cos y))) := by field_simp
    rw [this]
    exact hd1.trans (mul_le_mul_of_nonneg_left hJ hL0)
  have hm2 : |Real.log (1 + Qsum (c / 4) x) - Real.log (1 + Qsum (c / 4) y)| ≤ L * (π ^ 2 / 2) / (1 - δ) *
      ((1 - Real.cos x) - (1 - Real.cos y)) := by
    refine hl2.trans ?_
    rw [div_le_iff₀ hdpos]
    have : L * (π ^ 2 / 2) / (1 - δ) * ((1 - Real.cos x) - (1 - Real.cos y)) * (1 - δ)
        = L * (π ^ 2 / 2 * ((1 - Real.cos x) - (1 - Real.cos y))) := by field_simp
    rw [this]
    exact hd2.trans (mul_le_mul_of_nonneg_left hJ hL0)
  -- `5 L (π²/2)/(1 − δ) ≤ 800 σ`
  have hπ2 : π ^ 2 < 9.93 := by have := Real.pi_lt_d2; nlinarith
  have hσδ : (979 : ℝ) / 1000 ≤ (1 - σ) * (1 - δ) := by nlinarith
  have hK : 5 * (L * (π ^ 2 / 2) / (1 - δ)) ≤ 800 * σ := by
    have e : 5 * (L * (π ^ 2 / 2) / (1 - δ)) = 75 * π ^ 2 * σ / ((1 - σ) * (1 - δ)) := by
      rw [hL]; field_simp; ring
    rw [e, div_le_iff₀ (by linarith)]
    have h1 : 75 * π ^ 2 ≤ 800 * ((1 - σ) * (1 - δ)) := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 hσ0
    linarith
  have a1 := (abs_le.mp hm1).1
  have a2 := (abs_le.mp hm2).2
  have a3 := mul_le_mul_of_nonneg_right hK hh
  have e5 : 5 * (L * (π ^ 2 / 2) / (1 - δ)) * ((1 - Real.cos x) - (1 - Real.cos y))
      = 5 * (L * (π ^ 2 / 2) / (1 - δ) * ((1 - Real.cos x) - (1 - Real.cos y))) := by ring
  rw [e5] at a3
  linarith

/-! ## Near `π`, and the whole slope -/

/-- **The slope near `π`** (open): on `[π/2, π)`, for `c ∈ (0, c_s]`, `Ψ` rises at least `λ` per unit of `1 − cos θ`.
There the two nearest images cancel and the tilt is governed by `sinh⁴ψ/(ψ³ sinh 4ψ)`, `ψ = 2π(π − θ)/c`; the
laboratory (`scratch_so3/tilt_edge.py`) puts the slope there at `10¹¹`–`10¹⁷` for `c = 0.005`. -/
def ImageSlopeNearPi (cs lam : ℝ) : Prop :=
  ∀ c, 0 < c → c ≤ cs → ∀ x ∈ Ico (π / 2) π, ∀ y ∈ Ico (π / 2) π, y ≤ x →
    lam * ((1 - Real.cos x) - (1 - Real.cos y)) ≤ Psi c x - Psi c y

lemma h_mono {x y : ℝ} (hy : 0 ≤ y) (hx : x ≤ π) (hyx : y ≤ x) : 0 ≤ (1 - Real.cos x) - (1 - Real.cos y) := by
  have := Real.cos_le_cos_of_nonneg_of_le_pi hy hx hyx
  linarith

/-- **The two halves give `ImageSlope`**, at the smaller slope: away from `π` it is proved (`imageSlope_away`). -/
theorem imageSlope_of_parts {cs lam : ℝ} (hcs1 : cs ≤ 1) (hlam1 : lam ≤ 1 - 800 * sNear cs)
    (hN : ImageSlopeNearPi cs lam) : ImageSlope cs lam := by
  intro c hc hccs x hx y hy hyx
  show lam * ((1 - Real.cos x) - (1 - Real.cos y)) ≤ Psi c x - Psi c y
  have hπ := Real.pi_pos
  have away : ∀ a b, 0 < b → b ≤ a → a ≤ π / 2 →
      lam * ((1 - Real.cos a) - (1 - Real.cos b)) ≤ Psi c a - Psi c b := by
    intro a b hb hba ha
    have h1 := imageSlope_away hcs1 hc hccs hb hba ha
    have h2 := h_mono hb.le (by linarith) hba
    nlinarith [mul_le_mul_of_nonneg_right hlam1 h2]
  rcases le_or_gt x (π / 2) with hx2 | hx2
  · exact away x y hy.1 hyx hx2
  · rcases le_or_gt (π / 2) y with hy2 | hy2
    · exact hN c hc hccs x ⟨hx2.le, hx.2⟩ y ⟨hy2, hy.2⟩ hyx
    · have h1 := away (π / 2) y hy.1 hy2.le le_rfl
      have h2 := hN c hc hccs x ⟨hx2.le, hx.2⟩ (π / 2) ⟨le_rfl, by linarith⟩ hx2.le
      linarith

open YangMills.HeatSlope in
/-- **The terminal at `SO(3) × ℤ/2` from the slope near `π`**: positivity and the slope away from `π` are proved, so
`HeatImages.jointExistenceWithGapAt₂_of_imageSlope` needs only `ImageSlopeNearPi`, the heat measure's facts, their
defect against the stopped model, and the mixing length. -/
theorem jointExistenceWithGapAt₂_of_nearPi {cs lam : ℝ} (hcs1 : cs ≤ 1) (hlam : 0 < lam)
    (hlam1 : lam ≤ 1 - 800 * sNear cs) (hF : ∀ c, 0 < c → c ≤ cs → HeatMeasureFacts c)
    (hN : ImageSlopeNearPi cs lam) (hcs : 0 < cs) {c d C₁ : ℝ} {w : ℝ → YangMills.TorusTwoD.Weights}
    (hw : ∀ β, 0 ≤ β → 0 < YangMills.HeatDescent.cOf (w β) ∧ YangMills.HeatDescent.HeatShaped (w β))
    (hcd : ∀ β, 0 ≤ β → (1 + kappa cs lam * cs) / (kappa cs lam * YangMills.HeatDescent.cOf (w β)) ≤ c * β + d)
    (hC₁ : 0 ≤ C₁)
    (hB : YangMills.HierarchicalDoor.ModelBound
      (YangMills.HeatDescent.heatFlow (Rcap (ofHeat hF (tiltLogSlope_of_image (imagePos_of_le hcs1)
        (imageSlope_of_parts hcs1 hlam1 hN))))) w c d C₁)
    (hL : YangMills.MixingExponent.MixingLengthAt YangMills.TwoComponent.gauge₂
      (YangMills.HierarchicalDoor.mixScale c d (Real.exp (-(cs / 4 * 3))))) :
    YangMills.ConnectedStart.JointExistenceWithGapAt YangMills.TwoComponent.gauge₂ :=
  jointExistenceWithGapAt₂_of_imageSlope hcs1 hF (imageSlope_of_parts hcs1 hlam1 hN) hlam hcs hw hcd hC₁ hB hL

end YangMills.HeatTiltAway
