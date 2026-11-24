import YMGap.HeatSlope

/-!
# The gain with an exceptional set near `π` (2026-11-24)

Tom, 2026-11-23: "please in order". The first open item of the `SO(3) × ℤ/2` line, step five: the gain of the
bond-moving step from a slope on `(0, π/2]` only, the tilt bounded elsewhere and the measure small there. It replaces
`HeatSlope.TiltLogSlope` (a slope on all of `(0, π)`) on the route.

## The statement

`HeatLogTiltEx c λ`: a probability measure on `(0, π)` with the heat measure's two moments; a positive tilt `r` whose
logarithm rises at least `λ` per unit of `1 − cos θ` on `(0, π/2]`, with `r₀ ≤ r` there and `r ≤ M` on `(0, π)`; the
measure of `(π/2, π)` at most `τ ≤ 1/2`. **`HeatLogTiltEx.bmMean_le`**: the bond-moved mean is at most
`e^{−3c/16} − (λ/Z_b) varC(c) + 2M e^{4λ} τ/(r₀(1 − τ))`.

## The proof

`r = u s` with `u = e^{λ(1 − cos θ)}` and `s` rising on `(0, π/2]`. In Chebyshev's double integral
`∫∫ (s(x) − s(y))(cos x − cos y) u(x)u(y)`, the pairs in `(0, π/2]²` give at most `0`, and the others at most
`2M e^{4λ}` on a set of product measure at most `2τ` (`dbl_le`). So `(∫ r cos)(∫ u) ≤ (∫ r)(∫ u cos) + 2Me^{4λ}τ`, and
`∫ r ≥ r₀(1 − τ)`. The exponential tilt is `HeatGain`'s, with slope `λ/Z`, `Z ≤ Z_b` (`expTilt_le`).

## The family and the terminal

`HeatLogTiltExBelow c_s λ`: a tilt at every `c ∈ (0, c_s]` whose error is at most half the gain,
`2Me^{4λ}τ/(r₀(1−τ)) ≤ (3λ/(256 Z_b)) c² e^{−c/2}`. **`RcapEx_gain`**: the stopped step gains at least
`κ c²`, `κ = λ e^{−5c_s/16}/(16 Z_b(c_s, λ))`. **`jointExistenceWithGapAt₂_of_logTiltsEx`**: the terminal at
`SO(3) × ℤ/2` (`HeatDescent.jointExistenceWithGapAt₂_of_heatGain`).

Standard axioms (checked 2026-11-24).
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.HeatGainEx

open MeasureTheory Set
open YangMills.HeatGain YangMills.HeatSlope

/-! ## The exponential tilt -/

/-- **The exponential tilt lowers the mean**: for a probability measure on `(0, π)` with the heat measure's two
moments, `⟨e^{λh} cos⟩/⟨e^{λh}⟩ ≤ e^{−3c/16} − (λ/Z_b) varC(c)`, `h = 1 − cos θ`. -/
theorem expTilt_le {c lam : ℝ} (hlam : 0 ≤ lam) (hc : 0 ≤ c) {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (supp : ∀ᵐ x ∂ρ, x ∈ Ioo 0 Real.pi)
    (cos_mean : ∫ x, Real.cos x ∂ρ = Real.exp (-(3 * c / 16)))
    (cos2_mean : ∫ x, Real.cos x ^ 2 ∂ρ = (1 + 3 * Real.exp (-(c / 2))) / 4) :
    (∫ x, Real.exp (lam * (1 - Real.cos x)) * Real.cos x ∂ρ) / (∫ x, Real.exp (lam * (1 - Real.cos x)) ∂ρ)
      ≤ Real.exp (-(3 * c / 16)) - lam / Zb c lam * varC c := by
  have hcosI : Integrable (fun x => Real.cos x) ρ :=
    Integrable.of_bound Real.continuous_cos.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one x)
  have hcos2 : Integrable (fun x => Real.cos x ^ 2) ρ :=
    Integrable.of_bound (Real.continuous_cos.pow 2).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one x))
  have hh0 : ∀ x, 0 ≤ 1 - Real.cos x := fun x => by linarith [Real.cos_le_one x]
  have hh2 : ∀ x, 1 - Real.cos x ≤ 2 := fun x => by linarith [Real.neg_one_le_cos x]
  have hucont : Continuous fun x => Real.exp (lam * (1 - Real.cos x)) :=
    (continuous_const.mul (continuous_const.sub Real.continuous_cos)).rexp
  have hu1 : ∀ x, 1 ≤ Real.exp (lam * (1 - Real.cos x)) := fun x => Real.one_le_exp (mul_nonneg hlam (hh0 x))
  have hub : ∀ x, Real.exp (lam * (1 - Real.cos x)) ≤ Real.exp (2 * lam) := fun x =>
    Real.exp_le_exp.mpr (by nlinarith [hh2 x])
  have huI : Integrable (fun x => Real.exp (lam * (1 - Real.cos x))) ρ :=
    Integrable.of_bound hucont.aestronglyMeasurable (Real.exp (2 * lam))
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hub x)
  have hucI : Integrable (fun x => Real.exp (lam * (1 - Real.cos x)) * Real.cos x) ρ :=
    Integrable.of_bound (hucont.mul Real.continuous_cos).aestronglyMeasurable (Real.exp (2 * lam))
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        calc Real.exp (lam * (1 - Real.cos x)) * |Real.cos x| ≤ Real.exp (lam * (1 - Real.cos x)) * 1 :=
              mul_le_mul_of_nonneg_left (Real.abs_cos_le_one x) (Real.exp_pos _).le
          _ ≤ Real.exp (2 * lam) := by rw [mul_one]; exact hub x)
  set Z := ∫ x, Real.exp (lam * (1 - Real.cos x)) ∂ρ with hZ
  have hZ1 : 1 ≤ Z := by
    have := integral_mono (integrable_const (1 : ℝ)) huI hu1
    simpa using this
  have hZ0 : 0 < Z := lt_of_lt_of_le one_pos hZ1
  -- quantitative Chebyshev for `f = u/Z`, slope `λ/Z`
  have hmono : MonotoneOn (fun x => 1 - Real.cos x) (Icc 0 Real.pi) := by
    intro x hx y hy hxy
    have := Real.cos_le_cos_of_nonneg_of_le_pi hx.1 hy.2 hxy
    simp only
    linarith
  have hrisesU : ∀ x ∈ Icc 0 Real.pi, ∀ y ∈ Icc 0 Real.pi, y ≤ x →
      lam / Z * ((1 - Real.cos x) - (1 - Real.cos y))
        ≤ Real.exp (lam * (1 - Real.cos x)) / Z - Real.exp (lam * (1 - Real.cos y)) / Z := by
    intro x hx y hy hyx
    have hcy : Real.cos x ≤ Real.cos y := Real.cos_le_cos_of_nonneg_of_le_pi hy.1 hx.2 hyx
    have hab : 0 ≤ lam * (1 - Real.cos x) - lam * (1 - Real.cos y) := by nlinarith
    have hb1 := hu1 y
    have hexp : Real.exp (lam * (1 - Real.cos y)) * (lam * (1 - Real.cos x) - lam * (1 - Real.cos y))
        + Real.exp (lam * (1 - Real.cos y)) ≤ Real.exp (lam * (1 - Real.cos x)) := by
      have := Real.add_one_le_exp (lam * (1 - Real.cos x) - lam * (1 - Real.cos y))
      have e : Real.exp (lam * (1 - Real.cos y)) * Real.exp (lam * (1 - Real.cos x) - lam * (1 - Real.cos y))
          = Real.exp (lam * (1 - Real.cos x)) := by rw [← Real.exp_add]; ring_nf
      nlinarith [Real.exp_pos (lam * (1 - Real.cos y))]
    have key : lam * (1 - Real.cos x) - lam * (1 - Real.cos y)
        ≤ Real.exp (lam * (1 - Real.cos x)) - Real.exp (lam * (1 - Real.cos y)) := by nlinarith
    have : lam / Z * ((1 - Real.cos x) - (1 - Real.cos y))
        = (lam * (1 - Real.cos x) - lam * (1 - Real.cos y)) / Z := by ring
    rw [this, ← sub_div]
    exact div_le_div_of_nonneg_right key hZ0.le
  have hpair := HeatGain.pair_of_slope (f := fun x => Real.exp (lam * (1 - Real.cos x)) / Z) hmono hrisesU
  have suppI : ∀ᵐ x ∂ρ, x ∈ Icc 0 Real.pi := by
    filter_upwards [supp] with x hx using Ioo_subset_Icc_self hx
  have hh : Integrable (fun x => 1 - Real.cos x) ρ := (integrable_const 1).sub hcosI
  have hh2I : Integrable (fun x => (1 - Real.cos x) ^ 2) ρ := by
    have e : (fun x => (1 - Real.cos x) ^ 2) = fun x => 1 - 2 * Real.cos x + Real.cos x ^ 2 := by
      funext x; ring
    rw [e]
    exact ((integrable_const 1).sub (hcosI.const_mul 2)).add hcos2
  have hg : Integrable (fun x => 1 - (1 - Real.cos x)) ρ := (integrable_const 1).sub hh
  have hfI : Integrable (fun x => Real.exp (lam * (1 - Real.cos x)) / Z) ρ := huI.div_const Z
  have hfg : Integrable (fun x => Real.exp (lam * (1 - Real.cos x)) / Z * (1 - (1 - Real.cos x))) ρ := by
    have e : (fun x => Real.exp (lam * (1 - Real.cos x)) / Z * (1 - (1 - Real.cos x)))
        = fun x => Real.exp (lam * (1 - Real.cos x)) * Real.cos x / Z := by funext x; ring
    rw [e]; exact hucI.div_const Z
  have hq := chebyshev_quant suppI hpair hfI hg hfg hh hh2I
  have e1 : ∫ x, Real.exp (lam * (1 - Real.cos x)) / Z * (1 - (1 - Real.cos x)) ∂ρ
      = (∫ x, Real.exp (lam * (1 - Real.cos x)) * Real.cos x ∂ρ) / Z := by
    rw [← integral_div]; congr 1; funext x; ring
  have e1' : ∫ x, Real.exp (lam * (1 - Real.cos x)) / Z ∂ρ = 1 := by
    rw [integral_div, ← hZ, div_self hZ0.ne']
  have e2 : ∫ x, (1 - (1 - Real.cos x)) ∂ρ = Real.exp (-(3 * c / 16)) := by
    rw [← cos_mean]; congr 1; funext x; ring
  have e3 : ∫ x, (1 - Real.cos x) ∂ρ = 1 - Real.exp (-(3 * c / 16)) := by
    rw [integral_sub (integrable_const 1) hcosI, cos_mean]; simp
  have e4 : ∫ x, (1 - Real.cos x) ^ 2 ∂ρ
      = 1 - 2 * Real.exp (-(3 * c / 16)) + (1 + 3 * Real.exp (-(c / 2))) / 4 := by
    have e : (fun x => (1 - Real.cos x) ^ 2) = fun x => (1 - 2 * Real.cos x) + Real.cos x ^ 2 := by
      funext x; ring
    have i1 : Integrable (fun x => 1 - 2 * Real.cos x) ρ := (integrable_const 1).sub (hcosI.const_mul 2)
    rw [e, integral_add i1 hcos2, integral_sub (integrable_const 1) (hcosI.const_mul 2), integral_const_mul,
      cos_mean, cos2_mean]
    simp
  rw [e1, e1', e2, e3, e4] at hq
  have hv : (1 - 2 * Real.exp (-(3 * c / 16)) + (1 + 3 * Real.exp (-(c / 2))) / 4)
      - (1 - Real.exp (-(3 * c / 16))) ^ 2 = varC c := by
    unfold varC
    have : Real.exp (-(3 * c / 16)) ^ 2 = Real.exp (-(3 * c / 8)) := by
      rw [← Real.exp_nat_mul]; ring_nf
    rw [← this]
    ring
  rw [hv] at hq
  -- `Z ≤ Z_b` by convexity of `exp`
  have hconv : ∀ x, Real.exp (lam * (1 - Real.cos x))
      ≤ (1 + (Real.exp (2 * lam) - 1) / 2) - (Real.exp (2 * lam) - 1) / 2 * Real.cos x := by
    intro x
    have ht0 : 0 ≤ (1 - Real.cos x) / 2 := by linarith [hh0 x]
    have ht1 : 0 ≤ 1 - (1 - Real.cos x) / 2 := by linarith [hh2 x]
    have := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (2 * lam)) ht1 ht0 (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at this
    have e : (1 - Real.cos x) / 2 * (2 * lam) = lam * (1 - Real.cos x) := by ring
    rw [e] at this
    nlinarith [this]
  have hZb : Z ≤ Zb c lam := by
    have hbI : Integrable (fun x => (1 + (Real.exp (2 * lam) - 1) / 2) - (Real.exp (2 * lam) - 1) / 2 * Real.cos x)
        ρ := (integrable_const _).sub (hcosI.const_mul _)
    have hi := integral_mono huI hbI hconv
    rw [integral_sub (integrable_const _) (hcosI.const_mul _), integral_const_mul, cos_mean] at hi
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hi
    have hE : 1 - Real.exp (-(3 * c / 16)) ≤ 3 * c / 16 := by
      have := Real.add_one_le_exp (-(3 * c / 16)); linarith
    have hE2 := exp_two_ge hlam
    have hm := mul_le_mul_of_nonneg_left hE (by linarith : 0 ≤ (Real.exp (2 * lam) - 1) / 2)
    unfold Zb
    nlinarith
  have hvC := varC_nonneg hc
  have hslope : lam / Zb c lam ≤ lam / Z := div_le_div_of_nonneg_left hlam hZ0 hZb
  nlinarith [mul_le_mul_of_nonneg_right hslope hvC]

/-! ## The tilt with an exceptional set -/

/-- **A tilt with an exceptional set near `π`.** -/
structure HeatLogTiltEx (c lam : ℝ) where
  ρ : Measure ℝ
  prob : IsProbabilityMeasure ρ
  supp : ∀ᵐ x ∂ρ, x ∈ Ioo 0 Real.pi
  r : ℝ → ℝ
  r_pos : ∀ x ∈ Ioo 0 Real.pi, 0 < r x
  rises : ∀ x ∈ Ioc 0 (Real.pi / 2), ∀ y ∈ Ioc 0 (Real.pi / 2), y ≤ x →
    lam * ((1 - Real.cos x) - (1 - Real.cos y)) ≤ Real.log (r x) - Real.log (r y)
  M : ℝ
  r_le : ∀ x ∈ Ioo 0 Real.pi, r x ≤ M
  r₀ : ℝ
  r₀_pos : 0 < r₀
  r_ge : ∀ x ∈ Ioc 0 (Real.pi / 2), r₀ ≤ r x
  τ : ℝ
  τ_nonneg : 0 ≤ τ
  τ_le : τ ≤ 1 / 2
  tail : ρ (Ioo (Real.pi / 2) Real.pi) ≤ ENNReal.ofReal τ
  r_int : Integrable r ρ
  rcos_int : Integrable (fun x => r x * Real.cos x) ρ
  cos_mean : ∫ x, Real.cos x ∂ρ = Real.exp (-(3 * c / 16))
  cos2_mean : ∫ x, Real.cos x ^ 2 ∂ρ = (1 + 3 * Real.exp (-(c / 2))) / 4
  bm_pos : 0 < ∫ x, r x * Real.cos x ∂ρ

namespace HeatLogTiltEx

variable {c lam : ℝ} (T : HeatLogTiltEx c lam)

/-- The bond-moved mean `⟨r cos θ⟩/⟨r⟩`. -/
def bmMean : ℝ := (∫ x, T.r x * Real.cos x ∂T.ρ) / ∫ x, T.r x ∂T.ρ

/-- The step's value. -/
def Rval : ℝ := -(16 / 3) * Real.log T.bmMean

/-- The error of the exceptional set: `2M e^{4λ} τ/(r₀(1 − τ))`. -/
def err : ℝ := 2 * T.M * Real.exp (4 * lam) * T.τ / (T.r₀ * (1 - T.τ))

/-- **The bond-moved mean with an exceptional set**: positive, and at most
`e^{−3c/16} − (λ/Z_b) varC(c) + err`. -/
theorem bmMean_le (hlam : 0 ≤ lam) (hc : 0 ≤ c) :
    0 < T.bmMean ∧ T.bmMean ≤ Real.exp (-(3 * c / 16)) - lam / Zb c lam * varC c + T.err := by
  haveI := T.prob
  have hπ := Real.pi_pos
  have hcosI : Integrable (fun x => Real.cos x) T.ρ :=
    Integrable.of_bound Real.continuous_cos.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one x)
  have hh0 : ∀ x, 0 ≤ 1 - Real.cos x := fun x => by linarith [Real.cos_le_one x]
  have hh2 : ∀ x, 1 - Real.cos x ≤ 2 := fun x => by linarith [Real.neg_one_le_cos x]
  set U : ℝ → ℝ := fun x => Real.exp (lam * (1 - Real.cos x)) with hUdef
  have hucont : Continuous U := (continuous_const.mul (continuous_const.sub Real.continuous_cos)).rexp
  have hu1 : ∀ x, 1 ≤ U x := fun x => Real.one_le_exp (mul_nonneg hlam (hh0 x))
  have hub : ∀ x, U x ≤ Real.exp (2 * lam) := fun x => Real.exp_le_exp.mpr (by nlinarith [hh2 x])
  have huI : Integrable U T.ρ :=
    Integrable.of_bound hucont.aestronglyMeasurable (Real.exp (2 * lam))
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le one_pos (hu1 x))]; exact hub x)
  have hucI : Integrable (fun x => U x * Real.cos x) T.ρ :=
    Integrable.of_bound (hucont.mul Real.continuous_cos).aestronglyMeasurable (Real.exp (2 * lam))
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (lt_of_lt_of_le one_pos (hu1 x))]
        calc U x * |Real.cos x| ≤ U x * 1 :=
              mul_le_mul_of_nonneg_left (Real.abs_cos_le_one x) (le_trans zero_le_one (hu1 x))
          _ ≤ Real.exp (2 * lam) := by rw [mul_one]; exact hub x)
  set S : ℝ → ℝ := fun x => T.r x * Real.exp (-(lam * (1 - Real.cos x))) with hSdef
  have hus : ∀ x, U x * S x = T.r x := by
    intro x
    simp only [hUdef, hSdef]
    rw [Real.exp_neg]
    field_simp
  have hSpos : ∀ x ∈ Ioo 0 Real.pi, 0 < S x := fun x hx => mul_pos (T.r_pos x hx) (Real.exp_pos _)
  have hSle : ∀ x ∈ Ioo 0 Real.pi, S x ≤ T.M := by
    intro x hx
    have h1 : Real.exp (-(lam * (1 - Real.cos x))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by have := mul_nonneg hlam (hh0 x); linarith)
    calc S x = T.r x * Real.exp (-(lam * (1 - Real.cos x))) := rfl
      _ ≤ T.r x * 1 := mul_le_mul_of_nonneg_left h1 (T.r_pos x hx).le
      _ = T.r x := mul_one _
      _ ≤ T.M := T.r_le x hx
  set S₁ := Ioc 0 (Real.pi / 2) with hS₁
  have hS₁m : MeasurableSet S₁ := measurableSet_Ioc
  have hsmono : MonotoneOn S S₁ := by
    intro y hy x hx hyx
    have hy' : y ∈ Ioo 0 Real.pi := ⟨hy.1, by linarith [hy.2]⟩
    have hx' : x ∈ Ioo 0 Real.pi := ⟨hx.1, by linarith [hx.2]⟩
    have hr := T.rises x hx y hy hyx
    have ex : S x = Real.exp (Real.log (T.r x) - lam * (1 - Real.cos x)) := by
      simp only [hSdef]
      rw [Real.exp_sub, Real.exp_log (T.r_pos x hx'), Real.exp_neg, div_eq_mul_inv]
    have ey : S y = Real.exp (Real.log (T.r y) - lam * (1 - Real.cos y)) := by
      simp only [hSdef]
      rw [Real.exp_sub, Real.exp_log (T.r_pos y hy'), Real.exp_neg, div_eq_mul_inv]
    rw [ex, ey]
    exact Real.exp_le_exp.mpr (by linarith)
  have hcosanti : AntitoneOn Real.cos S₁ :=
    Real.strictAntiOn_cos.antitoneOn.mono (fun x hx => ⟨hx.1.le, by linarith [hx.2]⟩)
  -- the four products
  have eUS : (fun x => U x * S x) = T.r := funext hus
  have eUSG : (fun x => U x * S x * Real.cos x) = fun x => T.r x * Real.cos x := by funext x; rw [hus]
  have husI : Integrable (fun x => U x * S x) T.ρ := by rw [eUS]; exact T.r_int
  have husgI : Integrable (fun x => U x * S x * Real.cos x) T.ρ := by rw [eUSG]; exact T.rcos_int
  have i1 : Integrable (fun p : ℝ × ℝ => (U p.1 * S p.1 * Real.cos p.1) * U p.2) (T.ρ.prod T.ρ) :=
    husgI.mul_prod huI
  have i2 : Integrable (fun p : ℝ × ℝ => (U p.1 * S p.1) * (U p.2 * Real.cos p.2)) (T.ρ.prod T.ρ) :=
    husI.mul_prod hucI
  have i3 : Integrable (fun p : ℝ × ℝ => (U p.1 * Real.cos p.1) * (U p.2 * S p.2)) (T.ρ.prod T.ρ) :=
    hucI.mul_prod husI
  have i4 : Integrable (fun p : ℝ × ℝ => U p.1 * (U p.2 * S p.2 * Real.cos p.2)) (T.ρ.prod T.ρ) :=
    huI.mul_prod husgI
  have j1 : Integrable (fun p : ℝ × ℝ => (U p.1 * S p.1 * Real.cos p.1) * U p.2
      - (U p.1 * S p.1) * (U p.2 * Real.cos p.2)) (T.ρ.prod T.ρ) := i1.sub i2
  have j2 : Integrable (fun p : ℝ × ℝ => ((U p.1 * S p.1 * Real.cos p.1) * U p.2
      - (U p.1 * S p.1) * (U p.2 * Real.cos p.2)) - (U p.1 * Real.cos p.1) * (U p.2 * S p.2)) (T.ρ.prod T.ρ) :=
    j1.sub i3
  have jF : Integrable (fun p : ℝ × ℝ => (((U p.1 * S p.1 * Real.cos p.1) * U p.2
      - (U p.1 * S p.1) * (U p.2 * Real.cos p.2)) - (U p.1 * Real.cos p.1) * (U p.2 * S p.2))
      + U p.1 * (U p.2 * S p.2 * Real.cos p.2)) (T.ρ.prod T.ρ) := j2.add i4
  -- the pointwise bound: `≤ 0` on `S₁ × S₁`, `≤ B` elsewhere
  set B := 2 * T.M * Real.exp (4 * lam) with hB
  have hM0 : 0 ≤ T.M := by
    have hx : Real.pi / 2 ∈ Ioo 0 Real.pi := ⟨by positivity, by linarith⟩
    exact le_trans (T.r_pos _ hx).le (T.r_le _ hx)
  have hS2 : ∀ᵐ p ∂(T.ρ.prod T.ρ), p.1 ∈ Ioo 0 Real.pi ∧ p.2 ∈ Ioo 0 Real.pi := by
    have a := Measure.QuasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_fst (μ := T.ρ) (ν := T.ρ)) T.supp
    have b := Measure.QuasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_snd (μ := T.ρ) (ν := T.ρ)) T.supp
    filter_upwards [a, b] with p ha hb using ⟨ha, hb⟩
  have hTm : MeasurableSet (S₁ ×ˢ S₁)ᶜ := (hS₁m.prod hS₁m).compl
  have hpt : ∀ᵐ p ∂(T.ρ.prod T.ρ), (((U p.1 * S p.1 * Real.cos p.1) * U p.2
      - (U p.1 * S p.1) * (U p.2 * Real.cos p.2)) - (U p.1 * Real.cos p.1) * (U p.2 * S p.2))
      + U p.1 * (U p.2 * S p.2 * Real.cos p.2) ≤ (S₁ ×ˢ S₁)ᶜ.indicator (fun _ => B) p := by
    filter_upwards [hS2] with p hp
    have eq : (((U p.1 * S p.1 * Real.cos p.1) * U p.2 - (U p.1 * S p.1) * (U p.2 * Real.cos p.2))
        - (U p.1 * Real.cos p.1) * (U p.2 * S p.2)) + U p.1 * (U p.2 * S p.2 * Real.cos p.2)
        = (S p.1 - S p.2) * (Real.cos p.1 - Real.cos p.2) * (U p.1 * U p.2) := by ring
    rw [eq]
    have huu : 0 ≤ U p.1 * U p.2 :=
      mul_nonneg (le_trans zero_le_one (hu1 _)) (le_trans zero_le_one (hu1 _))
    by_cases hin : p ∈ S₁ ×ˢ S₁
    · rw [Set.indicator_of_notMem (fun h => (Set.mem_compl_iff _ _).mp h hin)]
      have key : (S p.1 - S p.2) * (Real.cos p.1 - Real.cos p.2) ≤ 0 := by
        rcases le_total p.1 p.2 with h | h
        · have := hsmono hin.1 hin.2 h; have := hcosanti hin.1 hin.2 h; nlinarith
        · have := hsmono hin.2 hin.1 h; have := hcosanti hin.2 hin.1 h; nlinarith
      exact mul_nonpos_of_nonpos_of_nonneg key huu
    · rw [Set.indicator_of_mem hin]
      have hSd : |S p.1 - S p.2| ≤ T.M :=
        abs_sub_le_of_nonneg_of_le (hSpos _ hp.1).le (hSle _ hp.1) (hSpos _ hp.2).le (hSle _ hp.2)
      have hGd : |Real.cos p.1 - Real.cos p.2| ≤ 2 := by
        have := abs_sub (Real.cos p.1) (Real.cos p.2)
        have := Real.abs_cos_le_one p.1
        have := Real.abs_cos_le_one p.2
        linarith
      have h1 : (S p.1 - S p.2) * (Real.cos p.1 - Real.cos p.2) ≤ 2 * T.M := by
        calc (S p.1 - S p.2) * (Real.cos p.1 - Real.cos p.2)
            ≤ |(S p.1 - S p.2) * (Real.cos p.1 - Real.cos p.2)| := le_abs_self _
          _ = |S p.1 - S p.2| * |Real.cos p.1 - Real.cos p.2| := abs_mul _ _
          _ ≤ T.M * 2 := mul_le_mul hSd hGd (abs_nonneg _) hM0
          _ = 2 * T.M := by ring
      have hUU : U p.1 * U p.2 ≤ Real.exp (4 * lam) := by
        have e : Real.exp (4 * lam) = Real.exp (2 * lam) * Real.exp (2 * lam) := by
          rw [← Real.exp_add]; ring_nf
        rw [e]
        exact mul_le_mul (hub _) (hub _) (le_trans zero_le_one (hu1 _)) (Real.exp_pos _).le
      calc (S p.1 - S p.2) * (Real.cos p.1 - Real.cos p.2) * (U p.1 * U p.2)
          ≤ 2 * T.M * (U p.1 * U p.2) := mul_le_mul_of_nonneg_right h1 huu
        _ ≤ 2 * T.M * Real.exp (4 * lam) := mul_le_mul_of_nonneg_left hUU (by linarith)
  have hint := integral_mono_ae jF ((integrable_const B).indicator hTm) hpt
  rw [integral_indicator_const B hTm, integral_add j2 i4, integral_sub j1 i3, integral_sub i1 i2,
    integral_prod_mul (fun x => U x * S x * Real.cos x) U, integral_prod_mul (fun x => U x * S x)
      (fun x => U x * Real.cos x), integral_prod_mul (fun x => U x * Real.cos x) (fun x => U x * S x),
    integral_prod_mul U (fun x => U x * S x * Real.cos x)] at hint
  rw [eUS, eUSG] at hint
  -- the exceptional set is small
  have hS₁c : T.ρ S₁ᶜ ≤ ENNReal.ofReal T.τ := by
    refine le_trans (measure_mono_ae ?_) T.tail
    filter_upwards [T.supp] with x hx hxc
    have hxc' : ¬ (0 < x ∧ x ≤ Real.pi / 2) := hxc
    exact ⟨not_le.mp (fun h => hxc' ⟨hx.1, h⟩), hx.2⟩
  have hprod : (T.ρ.prod T.ρ) (S₁ ×ˢ S₁)ᶜ ≤ ENNReal.ofReal (2 * T.τ) := by
    rw [Set.compl_prod_eq_union]
    refine (measure_union_le _ _).trans ?_
    rw [Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one, one_mul]
    rw [show 2 * T.τ = T.τ + T.τ by ring, ENNReal.ofReal_add T.τ_nonneg T.τ_nonneg]
    exact add_le_add hS₁c hS₁c
  have hprodR : (T.ρ.prod T.ρ).real (S₁ ×ˢ S₁)ᶜ ≤ 2 * T.τ :=
    ENNReal.toReal_le_of_le_ofReal (by linarith [T.τ_nonneg]) hprod
  -- the masses
  set Z := ∫ x, U x ∂T.ρ with hZ
  have hZ1 : 1 ≤ Z := by
    have := integral_mono (integrable_const (1 : ℝ)) huI hu1
    simpa using this
  have hZ0 : 0 < Z := lt_of_lt_of_le one_pos hZ1
  have hrI : T.r₀ * (1 - T.τ) ≤ ∫ x, T.r x ∂T.ρ := by
    have hmono : ∀ᵐ x ∂T.ρ, S₁.indicator (fun _ => T.r₀) x ≤ T.r x := by
      filter_upwards [T.supp] with x hx
      by_cases h : x ∈ S₁
      · rw [Set.indicator_of_mem h]; exact T.r_ge x h
      · rw [Set.indicator_of_notMem h]; exact (T.r_pos x hx).le
    have hi := integral_mono_ae ((integrable_const T.r₀).indicator hS₁m) T.r_int hmono
    rw [integral_indicator_const T.r₀ hS₁m] at hi
    have hc1 : T.ρ.real S₁ᶜ ≤ T.τ := ENNReal.toReal_le_of_le_ofReal T.τ_nonneg hS₁c
    have hsum : T.ρ.real S₁ + T.ρ.real S₁ᶜ = 1 := by
      rw [measureReal_add_measureReal_compl hS₁m, probReal_univ]
    have : 1 - T.τ ≤ T.ρ.real S₁ := by linarith
    have h0 := T.r₀_pos
    calc T.r₀ * (1 - T.τ) ≤ T.r₀ * T.ρ.real S₁ := mul_le_mul_of_nonneg_left this h0.le
      _ = T.ρ.real S₁ • T.r₀ := by rw [smul_eq_mul, mul_comm]
      _ ≤ ∫ x, T.r x ∂T.ρ := hi
  have hτ1 : 0 < 1 - T.τ := by linarith [T.τ_le]
  have hr0 : 0 < T.r₀ * (1 - T.τ) := mul_pos T.r₀_pos hτ1
  have hrpos : 0 < ∫ x, T.r x ∂T.ρ := lt_of_lt_of_le hr0 hrI
  refine ⟨div_pos T.bm_pos hrpos, ?_⟩
  -- `(∫ r cos) Z ≤ (∫ r)(∫ U cos) + B τ`
  have hmain : (∫ x, T.r x * Real.cos x ∂T.ρ) * Z ≤ (∫ x, T.r x ∂T.ρ) * (∫ x, U x * Real.cos x ∂T.ρ)
      + B * T.τ := by
    have hB0 : 0 ≤ B := by rw [hB]; positivity
    have : (T.ρ.prod T.ρ).real (S₁ ×ˢ S₁)ᶜ • B ≤ 2 * T.τ * B := by
      rw [smul_eq_mul]; exact mul_le_mul_of_nonneg_right hprodR hB0
    nlinarith
  have hexp := expTilt_le hlam hc T.supp T.cos_mean T.cos2_mean
  -- assemble
  have hB0 : 0 ≤ B * T.τ := mul_nonneg (by rw [hB]; positivity) T.τ_nonneg
  have step1 : T.bmMean ≤ (∫ x, U x * Real.cos x ∂T.ρ) / Z + B * T.τ / (∫ x, T.r x ∂T.ρ) := by
    unfold bmMean
    rw [div_le_iff₀ hrpos]
    have e : ((∫ x, U x * Real.cos x ∂T.ρ) / Z + B * T.τ / (∫ x, T.r x ∂T.ρ)) * (∫ x, T.r x ∂T.ρ)
        = (∫ x, U x * Real.cos x ∂T.ρ) * (∫ x, T.r x ∂T.ρ) / Z + B * T.τ := by
      field_simp
    rw [e]
    have h3 : (∫ x, T.r x * Real.cos x ∂T.ρ)
        ≤ ((∫ x, T.r x ∂T.ρ) * (∫ x, U x * Real.cos x ∂T.ρ) + B * T.τ) / Z := by
      rw [le_div_iff₀ hZ0]; linarith [hmain]
    have h4 : ((∫ x, T.r x ∂T.ρ) * (∫ x, U x * Real.cos x ∂T.ρ) + B * T.τ) / Z
        = (∫ x, U x * Real.cos x ∂T.ρ) * (∫ x, T.r x ∂T.ρ) / Z + B * T.τ / Z := by ring
    have h5 : B * T.τ / Z ≤ B * T.τ := div_le_self hB0 hZ1
    linarith
  have step2 : B * T.τ / (∫ x, T.r x ∂T.ρ) ≤ T.err := by
    unfold err
    rw [← hB]
    exact div_le_div_of_nonneg_left hB0 hr0 hrI
  have hU : (∫ x, U x * Real.cos x ∂T.ρ) / Z ≤ Real.exp (-(3 * c / 16)) - lam / Zb c lam * varC c := hexp
  linarith

/-- **The gain with an exceptional set**: if the error is at most `(3λ/(256 Z_b)) c² e^{−c/2}`, then
`R ≥ c + (λ/(16 Z_b)) c² e^{−5c/16}`. -/
theorem Rval_gain (hlam : 0 ≤ lam) (hc : 0 < c)
    (herr : T.err ≤ 3 * lam / (256 * Zb c lam) * c ^ 2 * Real.exp (-(c / 2))) :
    c + lam / Zb c lam / 16 * c ^ 2 * Real.exp (-(5 * c / 16)) ≤ T.Rval := by
  obtain ⟨hpos, hle⟩ := T.bmMean_le hlam hc.le
  have hZb := Zb_pos hc.le hlam
  have hv := varC_ge hc.le
  have hv0 : 0 < 3 / 128 * c ^ 2 * Real.exp (-(c / 2)) := by positivity
  have hvp : 0 < varC c := lt_of_lt_of_le hv0 hv
  set s := lam / Zb c lam with hs
  have hs0 : 0 ≤ s := div_nonneg hlam hZb.le
  -- `err/varC ≤ s/2`
  have hev : T.err / varC c ≤ s / 2 := by
    rw [div_le_iff₀ hvp]
    have : 3 * lam / (256 * Zb c lam) * c ^ 2 * Real.exp (-(c / 2))
        = s / 2 * (3 / 128 * c ^ 2 * Real.exp (-(c / 2))) := by rw [hs]; field_simp; ring
    rw [this] at herr
    exact herr.trans (mul_le_mul_of_nonneg_left hv (by positivity))
  set s' := s - T.err / varC c with hs'
  have hs'0 : 0 ≤ s' := by rw [hs']; linarith
  have hle' : T.bmMean ≤ Real.exp (-(3 * c / 16)) - s' * varC c := by
    have : s' * varC c = s * varC c - T.err := by rw [hs']; field_simp
    rw [this]; linarith
  have hg := gain_sq_of_mean_le hc.le hs'0 hpos hle'
  have : s / 16 * c ^ 2 * Real.exp (-(5 * c / 16)) ≤ s' / 8 * c ^ 2 * Real.exp (-(5 * c / 16)) := by
    have h0 : 0 ≤ c ^ 2 * Real.exp (-(5 * c / 16)) := by positivity
    have : s / 16 ≤ s' / 8 := by rw [hs']; linarith
    nlinarith
  unfold Rval
  have e : lam / Zb c lam / 16 = s / 16 := by rw [hs]
  rw [e]
  linarith

end HeatLogTiltEx

/-! ## The family and the terminal -/

/-- **Tilts with an exceptional set for every `c ∈ (0, c_s]`**, each with its error at most half the gain. -/
def HeatLogTiltExBelow (cs lam : ℝ) : Type :=
  ∀ c : ℝ, 0 < c → c ≤ cs →
    {T : HeatLogTiltEx c lam // T.err ≤ 3 * lam / (256 * Zb c lam) * c ^ 2 * Real.exp (-(c / 2))}

/-- The step: bond moving at `c ≤ c_s`; above `c_s` the flow stops. -/
def RcapEx {cs lam : ℝ} (D : HeatLogTiltExBelow cs lam) (c : ℝ) : ℝ :=
  if h : 0 < c ∧ c ≤ cs then (D c h.1 h.2).1.Rval else c

/-- `κ = λ e^{−5c_s/16}/(16 Z_b(c_s, λ))`. -/
def kappaEx (cs lam : ℝ) : ℝ := lam / Zb cs lam / 16 * Real.exp (-(5 * cs / 16))

theorem kappaEx_pos {cs lam : ℝ} (hcs : 0 ≤ cs) (hlam : 0 < lam) : 0 < kappaEx cs lam :=
  mul_pos (div_pos (div_pos hlam (Zb_pos hcs hlam.le)) (by norm_num)) (Real.exp_pos _)

variable {cs lam : ℝ}

theorem RcapEx_mono (D : HeatLogTiltExBelow cs lam) (hlam : 0 ≤ lam) : ∀ c, 0 < c → c ≤ RcapEx D c := by
  intro c hc
  unfold RcapEx
  split_ifs with h
  · have hg := (D c h.1 h.2).1.Rval_gain hlam hc (D c h.1 h.2).2
    have : 0 ≤ lam / Zb c lam / 16 * c ^ 2 * Real.exp (-(5 * c / 16)) :=
      mul_nonneg (mul_nonneg (div_nonneg (div_nonneg hlam (Zb_pos hc.le hlam).le) (by norm_num)) (sq_nonneg c))
        (Real.exp_pos _).le
    linarith
  · exact le_rfl

theorem RcapEx_pos (D : HeatLogTiltExBelow cs lam) (hlam : 0 ≤ lam) : ∀ c, 0 < c → 0 < RcapEx D c :=
  fun c hc => lt_of_lt_of_le hc (RcapEx_mono D hlam c hc)

theorem RcapEx_gain (D : HeatLogTiltExBelow cs lam) (hlam : 0 ≤ lam) :
    ∀ c, 0 < c → c ≤ cs → c + kappaEx cs lam * c ^ 2 ≤ RcapEx D c := by
  intro c hc hcs
  unfold RcapEx
  rw [dif_pos ⟨hc, hcs⟩]
  have hg := (D c hc hcs).1.Rval_gain hlam hc (D c hc hcs).2
  have hZ := Zb_mono (c := c) (c' := cs) hlam hcs
  have hZ0 := Zb_pos hc.le hlam
  have h1 : lam / Zb cs lam / 16 ≤ lam / Zb c lam / 16 := by
    have := div_le_div_of_nonneg_left hlam hZ0 hZ
    linarith
  have h2 : Real.exp (-(5 * cs / 16)) ≤ Real.exp (-(5 * c / 16)) := Real.exp_le_exp.mpr (by linarith)
  have h3 : kappaEx cs lam ≤ lam / Zb c lam / 16 * Real.exp (-(5 * c / 16)) := by
    unfold kappaEx
    exact mul_le_mul h1 h2 (Real.exp_pos _).le (div_nonneg (div_nonneg hlam hZ0.le) (by norm_num))
  have h4 : kappaEx cs lam * c ^ 2 ≤ lam / Zb c lam / 16 * c ^ 2 * Real.exp (-(5 * c / 16)) :=
    calc kappaEx cs lam * c ^ 2 ≤ (lam / Zb c lam / 16 * Real.exp (-(5 * c / 16))) * c ^ 2 :=
          mul_le_mul_of_nonneg_right h3 (sq_nonneg c)
      _ = lam / Zb c lam / 16 * c ^ 2 * Real.exp (-(5 * c / 16)) := by ring
  linarith

open YangMills.HeatDescent YangMills.TorusTwoD YangMills.MixingExponent YangMills.TwoComponent in
/-- **The terminal at `SO(3) × ℤ/2` from tilts with an exceptional set near `π`**, their defect bounded by the
stopped model's, and the mixing length. -/
theorem jointExistenceWithGapAt₂_of_logTiltsEx (D : HeatLogTiltExBelow cs lam) (hlam : 0 < lam) (hcs : 0 < cs)
    {c d C₁ : ℝ} {w : ℝ → Weights}
    (hw : ∀ β, 0 ≤ β → 0 < cOf (w β) ∧ HeatShaped (w β))
    (hcd : ∀ β, 0 ≤ β → (1 + kappaEx cs lam * cs) / (kappaEx cs lam * cOf (w β)) ≤ c * β + d) (hC₁ : 0 ≤ C₁)
    (hB : HierarchicalDoor.ModelBound (heatFlow (RcapEx D)) w c d C₁)
    (hL : MixingLengthAt gauge₂ (HierarchicalDoor.mixScale c d (Real.exp (-(cs / 4 * 3))))) :
    ConnectedStart.JointExistenceWithGapAt gauge₂ :=
  jointExistenceWithGapAt₂_of_heatGain (kappaEx_pos hcs.le hlam) hcs (RcapEx_gain D hlam.le)
    (RcapEx_mono D hlam.le) (RcapEx_pos D hlam.le) hw hcd hC₁ hB hL

end YangMills.HeatGainEx
