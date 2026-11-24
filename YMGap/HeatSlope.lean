import YMGap.HeatGain
import YMGap.PlaquetteCell

/-!
# The slope of the bond-moving tilt: one curvature factor per Myers–Perry plane (2026-11-23)

Tom, 2026-11-23: "Yes, the slope"; "we changed to myers perry"; "are we not using it now or what".

## Where it stood

`HeatGain` proves the gain `R ≥ c + (m/8)c²e^{−5c/16}` for a tilt of bond moving that rises with slope `m` in
`1 − cos θ`, normalised to mean `1` under the heat measure. Open: that slope for the actual SU(2) heat kernel, at every
`c`.

## The mechanism, per plane

The heat kernel of a compact group is a Gaussian in the class angle times one curvature factor `(α/2)/sin(α/2)` per
rotation plane of the adjoint action, plus its images. For SU(2) the class angle is `θ` and there is one plane
(`(3 − 1)/2`, Myers–Perry's count at `D = 3`, `PlaquetteCell.mpSpinCount 3 = 1`). For SU(3) there are three
(`(8 − 2)/2`, and `mpSpinCount 8 = 3`). Bond moving raises the kernel to the fourth power; the heat kernel at `c/4` has
the fourth power of the Gaussian. So **the Gaussians cancel exactly** (`gaussian_cancels`), and the leading tilt is the
curvature factor cubed, `(θ/sin θ)³` for SU(2). **`curvature_slope`**: `3 log(θ/sin θ)` rises at least `1` per unit of
`1 − cos θ` on `(0, π)`. That is the gain's `κ = 1/8`, from the geometry of one plane. **`curvature_slope_planes`**: the
same for any number of planes, plane by plane.

## What is here

1. **One plane's curvature.** `kcurv θ = 3 sin θ − 3θ cos θ − θ sin²θ ≥ 0` on `[0, π]` (`kcurv_nonneg`: its derivative is
   `sin θ ((θ − sin θ) + 2θ(1 − cos θ))`); so `3 log(θ/sin θ) − (1 − cos θ)` is monotone (`phiC_mono`),
   **`curvature_slope`**, **`curvature_slope_planes`**, **`gaussian_cancels`**, `su2_one_plane`, `su3_three_planes`.
2. **Chebyshev with a weight.** **`chebyshev_weighted`**: `∫usg · ∫u ≤ ∫us · ∫ug` for `u ≥ 0`, `s` rising, `g` falling.
3. **The tilt in log form.** `HeatLogTilt c λ`: the heat measure's two moments and a positive tilt `r` whose logarithm
   rises at least `λ` per unit of `1 − cos θ`. No normalisation is needed. **`HeatLogTilt.bmMean_le`**: the bond-moved
   mean is at most `e^{−3c/16} − (λ/Z_b) varC(c)`, `Z_b = 1 + (3c/32)(e^{2λ} − 1)`. The tilt is the exponential tilt
   `e^{λ(1 − cos θ)}` times a rising factor (weighted Chebyshev), and the exponential tilt is `HeatGain`'s, with slope
   `λ/Z`. **`HeatLogTilt.Rval_gain`**: `R ≥ c + (λ/(8Z_b)) c² e^{−5c/16}`.
4. **Only small `c`.** `HeatLogTiltBelow c_s λ`: tilts for `c ∈ (0, c_s]`. `Rcap`: the step at `c ≤ c_s`, and above
   `c_s` the flow stops (`R c = c`). **`Rcap_mono`**, **`Rcap_pos`**, **`Rcap_gain`** (`κ = λ e^{−5c_s/16}/(8 Z_b(c_s, λ))`),
   **`jointExistenceWithGapAt₂_of_logTilts`**: the terminal at `SO(3) × ℤ/2`. The stopped flow's parameter stays at least
   `c_s`, the strong-coupling side, where the descent is already done. The model above `c_s` no longer follows bond
   moving; `ModelBound` is asked of this flow.
5. **The actual kernel.** `heatClass c θ = Σ (n+1) e^{−(c/4)n(n+2)} sin((n+1)θ)/sin θ`, `tilt c = w_c⁴/w_{c/4}`,
   `heatMeasure c = (2/π) sin²θ w_{c/4}(θ) dθ` on `(0, π)`. `HeatMeasureFacts c`: that it is a probability measure, the
   two moments, positivity and integrability (classical: character orthogonality and the heat kernel's positivity; not
   formalized here). **`TiltLogSlope c_s λ`** (open): the actual tilt's logarithm rises at least `λ`.
   **`ofHeat`**: the two give `HeatLogTiltBelow c_s λ`. **`jointExistenceWithGapAt₂_of_tiltSlope`**: the terminal at
   `SO(3) × ℤ/2` from them, `ModelBound` and the mixing length.

## The laboratory (`scratch_so3/tilt_edge.py`, `tilt_logslope.py`)

From the image sum in 80 digits: the actual log-slope `(d log r/dθ)/sin θ` has its minimum `1` at `θ → 0`, the
curvature factor's. For `c ≤ 0.4` the images move it by less than `10⁻¹⁹` on `(0, π/2]`, and near `π` it is large
(the slope of the normalised tilt reaches `10¹¹`–`10¹⁷` at `c = 0.005`). So `TiltLogSlope c_s λ` holds with any
`λ < 1` in the laboratory, and `κ → 1/8` as `c_s → 0`.

## What is open, named

* `TiltLogSlope c_s λ`: the image correction to the curvature factor. Away from `π` it is exponentially small; near `π`
  the two nearest images cancel and the tilt is governed by `sinh⁴ψ/(ψ³ sinh 4ψ)`, `ψ = 2π(π − θ)/c`.
* `HeatMeasureFacts`: classical, not formalized.
* `ModelBound` (for the stopped flow) and `MixingLengthAt`, as in `HierarchicalDoor`.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.HeatSlope

open MeasureTheory Set
open YM YM.Lattice
open YangMills.TwoComponent YangMills.MixingExponent
open YangMills.HierarchicalMK YangMills.TorusTwoD YangMills.HeatDescent YangMills.HeatGain

/-! ## 1. One plane's curvature -/

/-- `k θ = 3 sin θ − 3θ cos θ − θ sin² θ`, the numerator of the curvature factor's log-slope. -/
def kcurv (θ : ℝ) : ℝ := 3 * Real.sin θ - 3 * (θ * Real.cos θ) - θ * Real.sin θ ^ 2

theorem kcurv_hasDerivAt (θ : ℝ) :
    HasDerivAt kcurv (Real.sin θ * (3 * θ - Real.sin θ - 2 * θ * Real.cos θ)) θ := by
  have h1 := (Real.hasDerivAt_sin θ).const_mul 3
  have h2 := ((hasDerivAt_id' θ).mul (Real.hasDerivAt_cos θ)).const_mul 3
  have h3 := (hasDerivAt_id' θ).mul ((Real.hasDerivAt_sin θ).pow 2)
  unfold kcurv
  exact ((h1.sub h2).sub h3).congr_deriv (by norm_num; ring)

/-- **`k ≥ 0` on `[0, π]`**: `k(0) = 0` and `k' = sin θ ((θ − sin θ) + 2θ(1 − cos θ)) ≥ 0`. -/
theorem kcurv_nonneg {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ Real.pi) : 0 ≤ kcurv θ := by
  have hmono : MonotoneOn kcurv (Icc 0 Real.pi) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 Real.pi)
      (fun x _ => (kcurv_hasDerivAt x).continuousAt.continuousWithinAt)
      (fun x _ => (kcurv_hasDerivAt x).hasDerivWithinAt)
    intro x hx
    rw [interior_Icc] at hx
    have hs : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2
    have hsl : Real.sin x ≤ x := Real.sin_le hx.1.le
    have hc : Real.cos x ≤ 1 := Real.cos_le_one x
    have : 0 ≤ 3 * x - Real.sin x - 2 * x * Real.cos x := by nlinarith
    positivity
  have := hmono ⟨le_rfl, Real.pi_pos.le⟩ ⟨h0, hπ⟩ h0
  simpa [kcurv] using this

/-- `φ θ = 3 (log θ − log sin θ) − (1 − cos θ)`. -/
def phiC (θ : ℝ) : ℝ := 3 * (Real.log θ - Real.log (Real.sin θ)) - (1 - Real.cos θ)

theorem phiC_hasDerivAt {θ : ℝ} (h0 : 0 < θ) (hπ : θ < Real.pi) :
    HasDerivAt phiC (3 * (θ⁻¹ - Real.cos θ / Real.sin θ) - Real.sin θ) θ := by
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 hπ
  have h1 := Real.hasDerivAt_log h0.ne'
  have h2 := (Real.hasDerivAt_sin θ).log hs.ne'
  have h3 := ((h1.sub h2).const_mul 3).sub ((hasDerivAt_const θ (1 : ℝ)).sub (Real.hasDerivAt_cos θ))
  unfold phiC
  exact h3.congr_deriv (by ring)

/-- **`3 log(θ/sin θ) − (1 − cos θ)` is monotone on `(0, π)`**: its derivative is `k θ/(θ sin θ)`. -/
theorem phiC_mono : MonotoneOn phiC (Ioo 0 Real.pi) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo 0 Real.pi)
    (fun x hx => (phiC_hasDerivAt hx.1 hx.2).continuousAt.continuousWithinAt)
    (fun x hx => by rw [interior_Ioo] at hx; exact (phiC_hasDerivAt hx.1 hx.2).hasDerivWithinAt)
  intro x hx
  rw [interior_Ioo] at hx
  have hs : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2
  have hx0 : x ≠ 0 := hx.1.ne'
  have hk := kcurv_nonneg hx.1.le hx.2.le
  have e : 3 * (x⁻¹ - Real.cos x / Real.sin x) - Real.sin x = kcurv x / (x * Real.sin x) := by
    unfold kcurv
    field_simp
  rw [e]
  exact div_nonneg hk (mul_pos hx.1 hs).le

/-- One plane's curvature factor, `θ/sin θ`. -/
def jac (θ : ℝ) : ℝ := θ / Real.sin θ

theorem jac_pos {θ : ℝ} (h : θ ∈ Ioo 0 Real.pi) : 0 < jac θ :=
  div_pos h.1 (Real.sin_pos_of_pos_of_lt_pi h.1 h.2)

/-- **The curvature slope**: `3 log(θ/sin θ)` rises at least `1` per unit of `1 − cos θ` on `(0, π)`. -/
theorem curvature_slope : ∀ x ∈ Ioo 0 Real.pi, ∀ y ∈ Ioo 0 Real.pi, y ≤ x →
    (1 - Real.cos x) - (1 - Real.cos y) ≤ 3 * Real.log (jac x) - 3 * Real.log (jac y) := by
  intro x hx y hy hxy
  have h := phiC_mono hy hx hxy
  have lx : Real.log (jac x) = Real.log x - Real.log (Real.sin x) :=
    Real.log_div hx.1.ne' (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2).ne'
  have ly : Real.log (jac y) = Real.log y - Real.log (Real.sin y) :=
    Real.log_div hy.1.ne' (Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2).ne'
  unfold phiC at h
  rw [lx, ly]
  linarith

/-- **Plane by plane**: for `n` planes the curvature factors rise at least `1` per unit of each plane's `1 − cos`. -/
theorem curvature_slope_planes {n : ℕ} (x y : Fin n → ℝ) (hx : ∀ i, x i ∈ Ioo 0 Real.pi)
    (hy : ∀ i, y i ∈ Ioo 0 Real.pi) (hxy : ∀ i, y i ≤ x i) :
    ∑ i, ((1 - Real.cos (x i)) - (1 - Real.cos (y i)))
      ≤ ∑ i, (3 * Real.log (jac (x i)) - 3 * Real.log (jac (y i))) :=
  Finset.sum_le_sum fun i _ => curvature_slope (x i) (hx i) (y i) (hy i) (hxy i)

/-- **The Gaussians cancel**: for a kernel `J e^{−Q/c}` (any curvature factor `J`, any quadratic `Q`), the bond-moved
fourth power over the kernel at `c/4` is `J³`. -/
theorem gaussian_cancels {J Q c : ℝ} (hJ : J ≠ 0) :
    (J * Real.exp (-(Q / c))) ^ 4 / (J * Real.exp (-(Q / (c / 4)))) = J ^ 3 := by
  have h4 : Real.exp (-(Q / (c / 4))) = Real.exp (-(Q / c)) ^ 4 := by
    rw [← Real.exp_nat_mul]
    congr 1
    rw [div_div_eq_mul_div]
    ring
  rw [h4]
  have hE : Real.exp (-(Q / c)) ≠ 0 := (Real.exp_pos _).ne'
  field_simp

/-- SU(2): one rotation plane, Myers–Perry's count at `D = 3` (`(3 − 1)/2`, the record's `mpSpinCount`). -/
theorem su2_one_plane : YangMills.PlaquetteCell.mpSpinCount 3 = 1 := rfl

/-- SU(3): three rotation planes, `(8 − 2)/2`; Myers–Perry's count at `D = 8` agrees (`3 + ½`, the half left over). -/
theorem su3_three_planes : YangMills.PlaquetteCell.mpSpinCount 8 = 3 := rfl

/-! ## 2. Chebyshev with a weight -/

/-- **Chebyshev's correlation inequality with a weight `u ≥ 0`**: `∫usg · ∫u ≤ ∫us · ∫ug` for `s` rising and `g`
falling on the support. -/
theorem chebyshev_weighted {μ : Measure ℝ} [IsProbabilityMeasure μ] {S : Set ℝ} {u s g : ℝ → ℝ}
    (hS : ∀ᵐ x ∂μ, x ∈ S) (hu : ∀ x ∈ S, 0 ≤ u x) (hs : MonotoneOn s S) (hg : AntitoneOn g S)
    (hui : Integrable u μ) (husi : Integrable (fun x => u x * s x) μ) (hugi : Integrable (fun x => u x * g x) μ)
    (husgi : Integrable (fun x => u x * s x * g x) μ) :
    (∫ x, u x * s x * g x ∂μ) * (∫ x, u x ∂μ) ≤ (∫ x, u x * s x ∂μ) * (∫ x, u x * g x ∂μ) := by
  have hS2 : ∀ᵐ p ∂(μ.prod μ), p.1 ∈ S ∧ p.2 ∈ S := by
    have a := Measure.QuasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)) hS
    have b := Measure.QuasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)) hS
    filter_upwards [a, b] with p ha hb using ⟨ha, hb⟩
  have i1 : Integrable (fun p : ℝ × ℝ => (u p.1 * s p.1 * g p.1) * u p.2) (μ.prod μ) := husgi.mul_prod hui
  have i2 : Integrable (fun p : ℝ × ℝ => (u p.1 * s p.1) * (u p.2 * g p.2)) (μ.prod μ) := husi.mul_prod hugi
  have i3 : Integrable (fun p : ℝ × ℝ => (u p.1 * g p.1) * (u p.2 * s p.2)) (μ.prod μ) := hugi.mul_prod husi
  have i4 : Integrable (fun p : ℝ × ℝ => u p.1 * (u p.2 * s p.2 * g p.2)) (μ.prod μ) := hui.mul_prod husgi
  have j1 : Integrable (fun p : ℝ × ℝ => (u p.1 * s p.1 * g p.1) * u p.2 - (u p.1 * s p.1) * (u p.2 * g p.2))
      (μ.prod μ) := i1.sub i2
  have j2 : Integrable (fun p : ℝ × ℝ => ((u p.1 * s p.1 * g p.1) * u p.2 - (u p.1 * s p.1) * (u p.2 * g p.2))
      - (u p.1 * g p.1) * (u p.2 * s p.2)) (μ.prod μ) := j1.sub i3
  have hpt : ∀ᵐ p ∂(μ.prod μ), (((u p.1 * s p.1 * g p.1) * u p.2 - (u p.1 * s p.1) * (u p.2 * g p.2))
      - (u p.1 * g p.1) * (u p.2 * s p.2)) + u p.1 * (u p.2 * s p.2 * g p.2) ≤ 0 := by
    filter_upwards [hS2] with p hp
    have key : (s p.1 - s p.2) * (g p.1 - g p.2) ≤ 0 := by
      rcases le_total p.1 p.2 with h | h
      · have := hs hp.1 hp.2 h; have := hg hp.1 hp.2 h; nlinarith
      · have := hs hp.2 hp.1 h; have := hg hp.2 hp.1 h; nlinarith
    have huu : 0 ≤ u p.1 * u p.2 := mul_nonneg (hu _ hp.1) (hu _ hp.2)
    have := mul_le_mul_of_nonneg_right key huu
    nlinarith
  have hint := integral_nonpos_of_ae hpt
  rw [integral_add j2 i4, integral_sub j1 i3, integral_sub i1 i2,
    integral_prod_mul (fun x => u x * s x * g x) u, integral_prod_mul (fun x => u x * s x) (fun x => u x * g x),
    integral_prod_mul (fun x => u x * g x) (fun x => u x * s x), integral_prod_mul u (fun x => u x * s x * g x)]
    at hint
  linarith

/-! ## 3. The tilt in log form -/

/-- The bound on the exponential tilt's mass: `Z_b = 1 + (3c/32)(e^{2λ} − 1)`. -/
def Zb (c lam : ℝ) : ℝ := 1 + 3 * c / 32 * (Real.exp (2 * lam) - 1)

lemma exp_two_ge {lam : ℝ} (hlam : 0 ≤ lam) : 1 ≤ Real.exp (2 * lam) := Real.one_le_exp (by linarith)

lemma Zb_ge_one {c lam : ℝ} (hc : 0 ≤ c) (hlam : 0 ≤ lam) : 1 ≤ Zb c lam := by
  unfold Zb
  have := exp_two_ge hlam
  have : 0 ≤ 3 * c / 32 * (Real.exp (2 * lam) - 1) := mul_nonneg (by positivity) (by linarith)
  linarith

lemma Zb_pos {c lam : ℝ} (hc : 0 ≤ c) (hlam : 0 ≤ lam) : 0 < Zb c lam :=
  lt_of_lt_of_le one_pos (Zb_ge_one hc hlam)

lemma Zb_mono {c c' lam : ℝ} (hlam : 0 ≤ lam) (h : c ≤ c') : Zb c lam ≤ Zb c' lam := by
  unfold Zb
  have := exp_two_ge hlam
  nlinarith

/-- **A tilt of the heat measure in log form**: the measure (on `(0, π)`, with the heat measure's two moments) and a
positive tilt `r` whose logarithm rises at least `λ` per unit of `1 − cos θ`. -/
structure HeatLogTilt (c lam : ℝ) where
  ρ : Measure ℝ
  prob : IsProbabilityMeasure ρ
  supp : ∀ᵐ x ∂ρ, x ∈ Ioo 0 Real.pi
  r : ℝ → ℝ
  r_pos : ∀ x ∈ Ioo 0 Real.pi, 0 < r x
  rises : ∀ x ∈ Ioo 0 Real.pi, ∀ y ∈ Ioo 0 Real.pi, y ≤ x →
    lam * ((1 - Real.cos x) - (1 - Real.cos y)) ≤ Real.log (r x) - Real.log (r y)
  r_int : Integrable r ρ
  rcos_int : Integrable (fun x => r x * Real.cos x) ρ
  cos_mean : ∫ x, Real.cos x ∂ρ = Real.exp (-(3 * c / 16))
  cos2_mean : ∫ x, Real.cos x ^ 2 ∂ρ = (1 + 3 * Real.exp (-(c / 2))) / 4
  bm_pos : 0 < ∫ x, r x * Real.cos x ∂ρ

namespace HeatLogTilt

variable {c lam : ℝ} (T : HeatLogTilt c lam)

/-- The bond-moved mean `⟨r cos θ⟩/⟨r⟩`. -/
def bmMean : ℝ := (∫ x, T.r x * Real.cos x ∂T.ρ) / ∫ x, T.r x ∂T.ρ

/-- The step's value `R = −(16/3) log ⟨cos θ⟩_{rρ}`. -/
def Rval : ℝ := -(16 / 3) * Real.log T.bmMean

/-- **The bond-moved mean is positive and at most `e^{−3c/16} − (λ/Z_b) varC(c)`.** -/
theorem bmMean_le (hlam : 0 ≤ lam) (hc : 0 ≤ c) :
    0 < T.bmMean ∧ T.bmMean ≤ Real.exp (-(3 * c / 16)) - lam / Zb c lam * varC c := by
  haveI := T.prob
  have hcosI : Integrable (fun x => Real.cos x) T.ρ :=
    Integrable.of_bound Real.continuous_cos.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one x)
  have hh0 : ∀ x, 0 ≤ 1 - Real.cos x := fun x => by linarith [Real.cos_le_one x]
  have hh2 : ∀ x, 1 - Real.cos x ≤ 2 := fun x => by linarith [Real.neg_one_le_cos x]
  -- the exponential tilt `u = e^{λ(1 − cos θ)}`
  have hucont : Continuous fun x => Real.exp (lam * (1 - Real.cos x)) :=
    (continuous_const.mul (continuous_const.sub Real.continuous_cos)).rexp
  have hu1 : ∀ x, 1 ≤ Real.exp (lam * (1 - Real.cos x)) := fun x => Real.one_le_exp (mul_nonneg hlam (hh0 x))
  have hub : ∀ x, Real.exp (lam * (1 - Real.cos x)) ≤ Real.exp (2 * lam) := fun x =>
    Real.exp_le_exp.mpr (by nlinarith [hh2 x])
  have huI : Integrable (fun x => Real.exp (lam * (1 - Real.cos x))) T.ρ :=
    Integrable.of_bound hucont.aestronglyMeasurable (Real.exp (2 * lam))
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hub x)
  have hucI : Integrable (fun x => Real.exp (lam * (1 - Real.cos x)) * Real.cos x) T.ρ :=
    Integrable.of_bound (hucont.mul Real.continuous_cos).aestronglyMeasurable (Real.exp (2 * lam))
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        calc Real.exp (lam * (1 - Real.cos x)) * |Real.cos x| ≤ Real.exp (lam * (1 - Real.cos x)) * 1 :=
              mul_le_mul_of_nonneg_left (Real.abs_cos_le_one x) (Real.exp_pos _).le
          _ ≤ Real.exp (2 * lam) := by rw [mul_one]; exact hub x)
  -- `r = u · s` with `s` rising
  set sfun : ℝ → ℝ := fun x => T.r x * Real.exp (-(lam * (1 - Real.cos x))) with hsfun
  have hus : ∀ x, Real.exp (lam * (1 - Real.cos x)) * sfun x = T.r x := by
    intro x
    simp only [hsfun]
    rw [Real.exp_neg]
    field_simp
  have hsmono : MonotoneOn sfun (Ioo 0 Real.pi) := by
    intro y hy x hx hyx
    simp only [hsfun]
    have hr := T.rises x hx y hy hyx
    have ex : T.r x * Real.exp (-(lam * (1 - Real.cos x))) = Real.exp (Real.log (T.r x) - lam * (1 - Real.cos x)) := by
      rw [Real.exp_sub, Real.exp_log (T.r_pos x hx), Real.exp_neg, div_eq_mul_inv]
    have ey : T.r y * Real.exp (-(lam * (1 - Real.cos y))) = Real.exp (Real.log (T.r y) - lam * (1 - Real.cos y)) := by
      rw [Real.exp_sub, Real.exp_log (T.r_pos y hy), Real.exp_neg, div_eq_mul_inv]
    rw [ex, ey]
    exact Real.exp_le_exp.mpr (by linarith)
  have hcosanti : AntitoneOn Real.cos (Ioo 0 Real.pi) :=
    Real.strictAntiOn_cos.antitoneOn.mono Ioo_subset_Icc_self
  have e1 : (fun x => Real.exp (lam * (1 - Real.cos x)) * sfun x) = T.r := funext hus
  have e2 : (fun x => Real.exp (lam * (1 - Real.cos x)) * sfun x * Real.cos x) = fun x => T.r x * Real.cos x := by
    funext x; rw [hus]
  have hcheb := chebyshev_weighted (μ := T.ρ) (S := Ioo 0 Real.pi)
    (u := fun x => Real.exp (lam * (1 - Real.cos x))) (s := sfun) (g := Real.cos) T.supp
    (fun x _ => (Real.exp_pos _).le) hsmono hcosanti huI (by rw [e1]; exact T.r_int) hucI
    (by rw [e2]; exact T.rcos_int)
  rw [e1, e2] at hcheb
  -- the masses
  have hrI_pos : 0 < ∫ x, T.r x ∂T.ρ := by
    have hle : ∫ x, T.r x * Real.cos x ∂T.ρ ≤ ∫ x, T.r x ∂T.ρ := by
      apply integral_mono_ae T.rcos_int T.r_int
      filter_upwards [T.supp] with x hx
      have := T.r_pos x hx
      nlinarith [Real.cos_le_one x]
    linarith [T.bm_pos]
  set Z := ∫ x, Real.exp (lam * (1 - Real.cos x)) ∂T.ρ with hZ
  have hZ1 : 1 ≤ Z := by
    have := integral_mono (integrable_const (1 : ℝ)) huI hu1
    simpa using this
  have hZ0 : 0 < Z := lt_of_lt_of_le one_pos hZ1
  have hbm_pos : 0 < T.bmMean := div_pos T.bm_pos hrI_pos
  -- the bond-moved mean is at most the exponential tilt's
  have hbm_le : T.bmMean ≤ (∫ x, Real.exp (lam * (1 - Real.cos x)) * Real.cos x ∂T.ρ) / Z := by
    unfold bmMean
    rw [div_le_div_iff₀ hrI_pos hZ0]
    linarith
  -- the exponential tilt as a `HeatTilt`, slope `λ/Z`
  have hrisesU : ∀ x ∈ Icc 0 Real.pi, ∀ y ∈ Icc 0 Real.pi, y ≤ x →
      lam / Z * ((1 - Real.cos x) - (1 - Real.cos y))
        ≤ Real.exp (lam * (1 - Real.cos x)) / Z - Real.exp (lam * (1 - Real.cos y)) / Z := by
    intro x hx y hy hyx
    have hcy : Real.cos x ≤ Real.cos y := Real.cos_le_cos_of_nonneg_of_le_pi hy.1 hx.2 hyx
    set a := lam * (1 - Real.cos x)
    set b := lam * (1 - Real.cos y)
    have hab : 0 ≤ a - b := by simp only [a, b]; nlinarith
    have hb1 : 1 ≤ Real.exp b := hu1 y
    have hexp : Real.exp b * (a - b) + Real.exp b ≤ Real.exp a := by
      have := Real.add_one_le_exp (a - b)
      have e : Real.exp b * Real.exp (a - b) = Real.exp a := by rw [← Real.exp_add]; ring_nf
      nlinarith [Real.exp_pos b]
    have key : a - b ≤ Real.exp a - Real.exp b := by nlinarith
    have : lam / Z * ((1 - Real.cos x) - (1 - Real.cos y)) = (a - b) / Z := by
      simp only [a, b]; ring
    rw [this, ← sub_div]
    exact div_le_div_of_nonneg_right key hZ0.le
  have hTmean : ∫ x, Real.exp (lam * (1 - Real.cos x)) / Z ∂T.ρ = 1 := by
    rw [integral_div, ← hZ, div_self hZ0.ne']
  have hTcos : ∫ x, Real.exp (lam * (1 - Real.cos x)) / Z * Real.cos x ∂T.ρ
      = (∫ x, Real.exp (lam * (1 - Real.cos x)) * Real.cos x ∂T.ρ) / Z := by
    rw [← integral_div]
    congr 1; funext x; ring
  let T' : HeatTilt c :=
    { ρ := T.ρ
      prob := T.prob
      supp := by filter_upwards [T.supp] with x hx using Ioo_subset_Icc_self hx
      f := fun x => Real.exp (lam * (1 - Real.cos x)) / Z
      slope := lam / Z
      slope_nonneg := div_nonneg hlam hZ0.le
      rises := hrisesU
      f_int := huI.div_const Z
      fcos_int := by
        have : (fun x => Real.exp (lam * (1 - Real.cos x)) / Z * Real.cos x)
            = fun x => Real.exp (lam * (1 - Real.cos x)) * Real.cos x / Z := by funext x; ring
        rw [this]; exact hucI.div_const Z
      f_mean := hTmean
      cos_mean := T.cos_mean
      cos2_mean := T.cos2_mean
      bm_pos := by
        show 0 < ∫ x, Real.exp (lam * (1 - Real.cos x)) / Z * Real.cos x ∂T.ρ
        rw [hTcos]; linarith }
  have hT2 : (∫ x, Real.exp (lam * (1 - Real.cos x)) / Z * Real.cos x ∂T.ρ)
      ≤ Real.exp (-(3 * c / 16)) - lam / Z * varC c := T'.bmMean_le
  rw [hTcos] at hT2
  -- `Z ≤ Z_b`, by convexity of `exp` on `[0, 2λ]`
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
        T.ρ := (integrable_const _).sub (hcosI.const_mul _)
    have hi := integral_mono huI hbI hconv
    rw [integral_sub (integrable_const _) (hcosI.const_mul _), integral_const_mul, T.cos_mean] at hi
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hi
    have hE : 1 - Real.exp (-(3 * c / 16)) ≤ 3 * c / 16 := by
      have := Real.add_one_le_exp (-(3 * c / 16)); linarith
    have hE2 := exp_two_ge hlam
    have hm := mul_le_mul_of_nonneg_left hE (by linarith : 0 ≤ (Real.exp (2 * lam) - 1) / 2)
    unfold Zb
    nlinarith
  refine ⟨hbm_pos, ?_⟩
  have hv := varC_nonneg hc
  have hslope : lam / Zb c lam ≤ lam / Z := div_le_div_of_nonneg_left hlam hZ0 hZb
  calc T.bmMean ≤ (∫ x, Real.exp (lam * (1 - Real.cos x)) * Real.cos x ∂T.ρ) / Z := hbm_le
    _ ≤ Real.exp (-(3 * c / 16)) - lam / Z * varC c := hT2
    _ ≤ Real.exp (-(3 * c / 16)) - lam / Zb c lam * varC c := by
        nlinarith [mul_le_mul_of_nonneg_right hslope hv]

/-- **The gain from a tilt in log form**: `R ≥ c + (λ/(8 Z_b)) c² e^{−5c/16}`. -/
theorem Rval_gain (hlam : 0 ≤ lam) (hc : 0 ≤ c) :
    c + lam / Zb c lam / 8 * c ^ 2 * Real.exp (-(5 * c / 16)) ≤ T.Rval :=
  gain_sq_of_mean_le hc (div_nonneg hlam (Zb_pos hc hlam).le) (T.bmMean_le hlam hc).1 (T.bmMean_le hlam hc).2

end HeatLogTilt

/-! ## 4. Only small `c`: the stopped flow and the terminal -/

/-- **Tilts in log form for every `c ∈ (0, c_s]`.** -/
def HeatLogTiltBelow (cs lam : ℝ) : Type := ∀ c : ℝ, 0 < c → c ≤ cs → HeatLogTilt c lam

/-- The step: bond moving at `c ≤ c_s`; above `c_s` the flow stops. -/
def Rcap {cs lam : ℝ} (D : HeatLogTiltBelow cs lam) (c : ℝ) : ℝ :=
  if h : 0 < c ∧ c ≤ cs then (D c h.1 h.2).Rval else c

/-- The gain's coefficient on `(0, c_s]`: `κ = λ e^{−5c_s/16}/(8 Z_b(c_s, λ))`. -/
def kappa (cs lam : ℝ) : ℝ := lam / Zb cs lam / 8 * Real.exp (-(5 * cs / 16))

theorem kappa_pos {cs lam : ℝ} (hcs : 0 ≤ cs) (hlam : 0 < lam) : 0 < kappa cs lam :=
  mul_pos (div_pos (div_pos hlam (Zb_pos hcs hlam.le)) (by norm_num)) (Real.exp_pos _)

variable {cs lam : ℝ}

theorem Rcap_mono (D : HeatLogTiltBelow cs lam) (hlam : 0 ≤ lam) : ∀ c, 0 < c → c ≤ Rcap D c := by
  intro c hc
  unfold Rcap
  split_ifs with h
  · have hg := (D c h.1 h.2).Rval_gain hlam hc.le
    have : 0 ≤ lam / Zb c lam / 8 * c ^ 2 * Real.exp (-(5 * c / 16)) :=
      mul_nonneg (mul_nonneg (div_nonneg (div_nonneg hlam (Zb_pos hc.le hlam).le) (by norm_num)) (sq_nonneg c))
        (Real.exp_pos _).le
    linarith
  · exact le_rfl

theorem Rcap_pos (D : HeatLogTiltBelow cs lam) (hlam : 0 ≤ lam) : ∀ c, 0 < c → 0 < Rcap D c :=
  fun c hc => lt_of_lt_of_le hc (Rcap_mono D hlam c hc)

/-- **The gain on `(0, c_s]`** with `κ = λ e^{−5c_s/16}/(8 Z_b(c_s, λ))`. -/
theorem Rcap_gain (D : HeatLogTiltBelow cs lam) (hlam : 0 ≤ lam) :
    ∀ c, 0 < c → c ≤ cs → c + kappa cs lam * c ^ 2 ≤ Rcap D c := by
  intro c hc hcs
  unfold Rcap
  rw [dif_pos ⟨hc, hcs⟩]
  have hg := (D c hc hcs).Rval_gain hlam hc.le
  have hZ := Zb_mono (c := c) (c' := cs) hlam hcs
  have hZ0 := Zb_pos hc.le hlam
  have h1 : lam / Zb cs lam / 8 ≤ lam / Zb c lam / 8 := by
    have := div_le_div_of_nonneg_left hlam hZ0 hZ
    linarith
  have h2 : Real.exp (-(5 * cs / 16)) ≤ Real.exp (-(5 * c / 16)) := Real.exp_le_exp.mpr (by linarith)
  have h3 : kappa cs lam ≤ lam / Zb c lam / 8 * Real.exp (-(5 * c / 16)) := by
    unfold kappa
    exact mul_le_mul h1 h2 (Real.exp_pos _).le (div_nonneg (div_nonneg hlam hZ0.le) (by norm_num))
  have h4 : kappa cs lam * c ^ 2 ≤ lam / Zb c lam / 8 * c ^ 2 * Real.exp (-(5 * c / 16)) :=
    calc kappa cs lam * c ^ 2 ≤ (lam / Zb c lam / 8 * Real.exp (-(5 * c / 16))) * c ^ 2 :=
          mul_le_mul_of_nonneg_right h3 (sq_nonneg c)
      _ = lam / Zb c lam / 8 * c ^ 2 * Real.exp (-(5 * c / 16)) := by ring
  linarith

/-- **The terminal at `SO(3) × ℤ/2` from tilts in log form on `(0, c_s]`**, their defect bounded by the stopped
heat-kernel model's, and the mixing length. -/
theorem jointExistenceWithGapAt₂_of_logTilts (D : HeatLogTiltBelow cs lam) (hlam : 0 < lam) (hcs : 0 < cs)
    {c d C₁ : ℝ} {w : ℝ → Weights}
    (hw : ∀ β, 0 ≤ β → 0 < cOf (w β) ∧ HeatShaped (w β))
    (hcd : ∀ β, 0 ≤ β → (1 + kappa cs lam * cs) / (kappa cs lam * cOf (w β)) ≤ c * β + d) (hC₁ : 0 ≤ C₁)
    (hB : HierarchicalDoor.ModelBound (heatFlow (Rcap D)) w c d C₁)
    (hL : MixingLengthAt gauge₂ (HierarchicalDoor.mixScale c d (Real.exp (-(cs / 4 * 3))))) :
    ConnectedStart.JointExistenceWithGapAt gauge₂ :=
  jointExistenceWithGapAt₂_of_heatGain (kappa_pos hcs.le hlam) hcs (Rcap_gain D hlam.le) (Rcap_mono D hlam.le)
    (Rcap_pos D hlam.le) hw hcd hC₁ hB hL

/-! ## 5. The actual kernel -/

/-- **The SU(2) heat kernel on the class angle**: `w_c(θ) = Σ (n+1) e^{−(c/4)n(n+2)} sin((n+1)θ)/sin θ`
(`TorusTwoD.heat c`'s coefficients). -/
def heatClass (c θ : ℝ) : ℝ :=
  ∑' n : ℕ, ((n : ℝ) + 1) * Real.exp (-(c / 4 * ((n : ℝ) * ((n : ℝ) + 2))))
    * (Real.sin (((n : ℝ) + 1) * θ) / Real.sin θ)

/-- **The tilt of bond moving**: `w_c⁴ / w_{c/4}`. -/
def tilt (c θ : ℝ) : ℝ := heatClass c θ ^ 4 / heatClass (c / 4) θ

/-- **The heat measure at `c/4`**: `(2/π) sin²θ w_{c/4}(θ) dθ` on `(0, π)`. -/
def heatMeasure (c : ℝ) : Measure ℝ :=
  (volume.restrict (Ioo 0 Real.pi)).withDensity
    fun θ => ENNReal.ofReal (2 / Real.pi * Real.sin θ ^ 2 * heatClass (c / 4) θ)

lemma heatMeasure_supp (c : ℝ) : ∀ᵐ x ∂heatMeasure c, x ∈ Ioo 0 Real.pi :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioo)

/-- **The heat measure's classical facts** (character orthogonality and the heat kernel's positivity; not formalized
here): a probability measure, the two moments, positivity, integrability, and a positive bond-moved mean. -/
structure HeatMeasureFacts (c : ℝ) : Prop where
  prob : IsProbabilityMeasure (heatMeasure c)
  pos : ∀ θ ∈ Ioo 0 Real.pi, 0 < heatClass c θ ∧ 0 < heatClass (c / 4) θ
  tilt_int : Integrable (tilt c) (heatMeasure c)
  tiltcos_int : Integrable (fun θ => tilt c θ * Real.cos θ) (heatMeasure c)
  cos_mean : ∫ θ, Real.cos θ ∂heatMeasure c = Real.exp (-(3 * c / 16))
  cos2_mean : ∫ θ, Real.cos θ ^ 2 ∂heatMeasure c = (1 + 3 * Real.exp (-(c / 2))) / 4
  bm_pos : 0 < ∫ θ, tilt c θ * Real.cos θ ∂heatMeasure c

/-- **The slope of the tilt** (open): for `c ≤ c_s`, `log(w_c⁴/w_{c/4})` rises at least `λ` per unit of
`1 − cos θ` on `(0, π)`. The laboratory: any `λ < 1` for `c_s ≤ 0.4`. -/
def TiltLogSlope (cs lam : ℝ) : Prop :=
  ∀ c, 0 < c → c ≤ cs → ∀ x ∈ Ioo 0 Real.pi, ∀ y ∈ Ioo 0 Real.pi, y ≤ x →
    lam * ((1 - Real.cos x) - (1 - Real.cos y)) ≤ Real.log (tilt c x) - Real.log (tilt c y)

/-- **The actual kernel's tilts**, from the classical facts and the slope. -/
def ofHeat (hF : ∀ c, 0 < c → c ≤ cs → HeatMeasureFacts c) (hS : TiltLogSlope cs lam) :
    HeatLogTiltBelow cs lam :=
  fun c hc hcs =>
    { ρ := heatMeasure c
      prob := (hF c hc hcs).prob
      supp := heatMeasure_supp c
      r := tilt c
      r_pos := fun θ hθ => div_pos (pow_pos ((hF c hc hcs).pos θ hθ).1 4) ((hF c hc hcs).pos θ hθ).2
      rises := hS c hc hcs
      r_int := (hF c hc hcs).tilt_int
      rcos_int := (hF c hc hcs).tiltcos_int
      cos_mean := (hF c hc hcs).cos_mean
      cos2_mean := (hF c hc hcs).cos2_mean
      bm_pos := (hF c hc hcs).bm_pos }

/-- **The terminal at `SO(3) × ℤ/2` from the slope of the actual tilt**, the heat measure's classical facts, their
defect bounded by the stopped model's, and the mixing length. -/
theorem jointExistenceWithGapAt₂_of_tiltSlope (hF : ∀ c, 0 < c → c ≤ cs → HeatMeasureFacts c)
    (hS : TiltLogSlope cs lam) (hlam : 0 < lam) (hcs : 0 < cs) {c d C₁ : ℝ} {w : ℝ → Weights}
    (hw : ∀ β, 0 ≤ β → 0 < cOf (w β) ∧ HeatShaped (w β))
    (hcd : ∀ β, 0 ≤ β → (1 + kappa cs lam * cs) / (kappa cs lam * cOf (w β)) ≤ c * β + d) (hC₁ : 0 ≤ C₁)
    (hB : HierarchicalDoor.ModelBound (heatFlow (Rcap (ofHeat hF hS))) w c d C₁)
    (hL : MixingLengthAt gauge₂ (HierarchicalDoor.mixScale c d (Real.exp (-(cs / 4 * 3))))) :
    ConnectedStart.JointExistenceWithGapAt gauge₂ :=
  jointExistenceWithGapAt₂_of_logTilts (ofHeat hF hS) hlam hcs hw hcd hC₁ hB hL

/-! ## 6. The leading term: the kernel without its images -/

/-- The one-image kernel `(θ/sin θ) e^{−θ²/c}`: the heat kernel of `S³` without its images. -/
def oneImage (c θ : ℝ) : ℝ := jac θ * Real.exp (-(θ ^ 2 / c))

/-- Its tilt is the curvature factor cubed. -/
theorem oneImage_tilt (c : ℝ) {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) :
    oneImage c θ ^ 4 / oneImage (c / 4) θ = jac θ ^ 3 :=
  gaussian_cancels (jac_pos hθ).ne'

/-- **The leading term has `TiltLogSlope` with `λ = 1`, at every `c`.** -/
theorem oneImage_logSlope (c : ℝ) : ∀ x ∈ Ioo 0 Real.pi, ∀ y ∈ Ioo 0 Real.pi, y ≤ x →
    1 * ((1 - Real.cos x) - (1 - Real.cos y))
      ≤ Real.log (oneImage c x ^ 4 / oneImage (c / 4) x) - Real.log (oneImage c y ^ 4 / oneImage (c / 4) y) := by
  intro x hx y hy hxy
  rw [oneImage_tilt c hx, oneImage_tilt c hy, Real.log_pow, Real.log_pow, one_mul]
  have := curvature_slope x hx y hy hxy
  push_cast
  linarith

end YangMills.HeatSlope
