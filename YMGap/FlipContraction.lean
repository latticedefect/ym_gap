import Mathlib

/-!
# The flip contracts: one link's influence is `tanh β`, and the sweeps leak only a small mass (2026-11-22)

Tom, 2026-11-22: "Widen the strong end", then "yeah strong should be the flip and the weak the half step rotation".
In the record the flip is the letter of one link: its flip fraction `t₀` and letter `1 − 2t₀` (`LetterFlip`); at
`β = 0` the flip is half (`t₀ = 1/2`, the link is Haar), and as `β → ∞` the flip fraction goes to zero. This file
is the abstract core of the strong end read through the flip, the classical argument of Dobrushin: resample one link
from its law given the others (a heat-bath flip), and measure how much of the dependence on a neighbour survives.

## What is here

**1. The influence of one flip** (`tilt_sub_le`, `tilt_sub_le_tanh`). Let `ν` be a probability measure and tilt it
by a density `h` with `m ≤ h ≤ M`. For every `g` with values in `[c, c + ω]`,

  `|∫ g h dν / ∫ h dν − ∫ g dν| ≤ ω (√M − √m)/(√M + √m)`.

For the flip of a link `e`, the law given the other links has density `∏_{p ∋ e} e^{−β price(p)}`; changing a
neighbouring link `e'` changes the one plaquette they share, so the tilt between the two laws lies in
`[e^{−2β}, e^{2β}]` (the price is in `[0, 2]`) and the bound is **`ω tanh β`**. That is `1 − 2t₀` for the link of the
`ℤ/2` theory at coupling `β`, the letter itself.

**2. The sweeps** (finite products `∀ i, X i`, no measure). `OscBound f d`: changing coordinate `i` alone moves `f` by
at most `d i`; `osc_le_sum`: then any two points differ by at most `∑ d`. A flip at `i` (`IsFlip`) kills the
oscillation at `i` and passes `C i j · d i` of it to each `j` (`upd`). With weights `w` and weighted row sums
`∑_j C i j w j ≤ α w i`, `α < 1`:
* `mass_upd`: one flip lowers the weighted mass `∑ w d` by `(1 − α) w_i d_i`;
* **`sweep_inv`**: after one sweep over a list of sites, the mass left on the swept sites is at most `α` times the mass
  that was flipped, and the total has dropped by `(1 − α)` times it;
* **`leak`**: sweeping a finite set `J` of sites often enough, the oscillation left on `J` is below any `ε > 0`, and the
  total oscillation is at most `ε + (∑ w d)/W`, where `W` bounds the weights off `J` from below.

With the weight `λ^{distance}` the mass that reaches the unflipped sites at distance `R` is `λ^{−R}` of the start:
the local expectations of two tori that agree on a ball of radius `R` differ by `O(λ^{−R})`, whatever lies outside.

## What is not here

The Wilson flips themselves (the heat-bath kernel of a link of their lattice, its invariance for `wilsonLaw`, the
count of 18 links sharing a plaquette with a link in four dimensions) and the defect bound they give: Dobrushin's
condition `18 tanh β < 1`, that is `β < atanh(1/18) ≈ 0.0556`, against `log(64/63)/4 ≈ 0.0039` for the cluster
induction (`StrongRange`). That is the next module.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory

namespace YangMills.FlipContraction

/-! ## 1. The influence of one flip -/

section Influence

variable {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]

/-- A measurable function with values in `[a, b]` is integrable. -/
lemma integrable_of_mem {f : Ω → ℝ} (hf : Measurable f) {a b : ℝ} (h : ∀ x, a ≤ f x ∧ f x ≤ b) :
    Integrable f ν :=
  Integrable.of_bound hf.aestronglyMeasurable (|a| + |b|) (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [(h x).1, (h x).2, neg_abs_le a, le_abs_self b, abs_nonneg a, abs_nonneg b])

lemma integral_mul_sub_const {h : Ω → ℝ} (hh : Integrable h ν) (K m : ℝ) :
    ∫ x, K * (h x - m) ∂ν = K * ((∫ x, h x ∂ν) - m) := by
  have i1 : Integrable (fun x => h x - m) ν := hh.sub (integrable_const m)
  rw [integral_const_mul, integral_sub hh (integrable_const m), integral_const]
  simp

lemma integral_mul_const_sub {h : Ω → ℝ} (hh : Integrable h ν) (K M : ℝ) :
    ∫ x, K * (M - h x) ∂ν = K * (M - ∫ x, h x ∂ν) := by
  rw [integral_const_mul, integral_sub (integrable_const M) hh, integral_const]
  simp

/-- The covariance identity: `∫ (g − c)(h − H) = ∫ g h − H ∫ g` when `∫ h = H`. -/
lemma integral_cov {g h : Ω → ℝ} (hg : Integrable g ν) (hh : Integrable h ν)
    (hgh : Integrable (fun x => g x * h x) ν) (c : ℝ) :
    ∫ x, (g x - c) * (h x - ∫ y, h y ∂ν) ∂ν = ∫ x, g x * h x ∂ν - (∫ y, h y ∂ν) * ∫ x, g x ∂ν := by
  set H := ∫ y, h y ∂ν with hH
  have e : (fun x => (g x - c) * (h x - H)) = fun x => (g x * h x - H * g x) - (c * h x - c * H) := by
    funext x; ring
  have i1 : Integrable (fun x => g x * h x - H * g x) ν := hgh.sub (hg.const_mul H)
  have i2 : Integrable (fun x => c * h x - c * H) ν := (hh.const_mul c).sub (integrable_const _)
  have i3 : Integrable (fun x => H * g x) ν := hg.const_mul H
  have i4 : Integrable (fun x => c * h x) ν := hh.const_mul c
  rw [e, integral_sub i1 i2, integral_sub hgh i3, integral_sub i4 (integrable_const _),
    integral_const_mul, integral_const_mul, integral_const]
  simp [hH]

/-- **The flip's influence, without the square roots**: `|∫ g h − H ∫ g| ≤ ω (H − m)(M − H)/(M − m)`. -/
theorem cov_le {g h : Ω → ℝ} (hgm : Measurable g) (hhm : Measurable h) {c ω m M : ℝ} (hω : 0 ≤ ω)
    (hmM : m < M) (hg : ∀ x, c ≤ g x ∧ g x ≤ c + ω) (hh : ∀ x, m ≤ h x ∧ h x ≤ M) :
    |∫ x, g x * h x ∂ν - (∫ y, h y ∂ν) * ∫ x, g x ∂ν|
      ≤ ω * ((∫ y, h y ∂ν) - m) * (M - ∫ y, h y ∂ν) / (M - m) := by
  have igI : Integrable g ν := integrable_of_mem ν hgm hg
  have ihI : Integrable h ν := integrable_of_mem ν hhm hh
  set H := ∫ y, h y ∂ν with hH
  have hHm : m ≤ H := by
    have := integral_mono (integrable_const m) ihI (fun x => (hh x).1)
    simpa using this
  have hHM : H ≤ M := by
    have := integral_mono ihI (integrable_const M) (fun x => (hh x).2)
    simpa using this
  have hMm : 0 < M - m := by linarith
  have ighI : Integrable (fun x => g x * h x) ν := by
    refine Integrable.of_bound (hgm.mul hhm).aestronglyMeasurable ((|c| + |c + ω|) * (|m| + |M|))
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hg1 : |g x| ≤ |c| + |c + ω| := by
      rw [abs_le]
      constructor <;> linarith [(hg x).1, (hg x).2, neg_abs_le c, le_abs_self (c + ω), abs_nonneg c,
        abs_nonneg (c + ω)]
    have hh1 : |h x| ≤ |m| + |M| := by
      rw [abs_le]
      constructor <;> linarith [(hh x).1, (hh x).2, neg_abs_le m, le_abs_self M, abs_nonneg m, abs_nonneg M]
    exact mul_le_mul hg1 hh1 (abs_nonneg _) (by positivity)
  have hcovI : Integrable (fun x => (g x - c) * (h x - H)) ν := by
    refine integrable_of_mem ν ((hgm.sub measurable_const).mul (hhm.sub measurable_const))
      (a := -(ω * (M - m))) (b := ω * (M - m)) (fun x => ?_)
    have h1 := (hg x).1; have h2 := (hg x).2; have h3 := (hh x).1; have h4 := (hh x).2
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr h1) (by linarith : (0 : ℝ) ≤ h x - H + (M - m)),
        mul_nonneg (by linarith : (0 : ℝ) ≤ c + ω - g x) hMm.le]
    · nlinarith [mul_nonneg (sub_nonneg.mpr h1) (by linarith : (0 : ℝ) ≤ (M - m) - (h x - H)),
        mul_nonneg (by linarith : (0 : ℝ) ≤ c + ω - g x) hMm.le]
  rw [← integral_cov ν igI ihI ighI c, abs_le]
  constructor
  · -- the lower bound
    have hpt : ∀ x, -((g x - c) * (h x - H)) ≤ ω * (H - m) / (M - m) * (M - h x) := by
      intro x
      have h1 := (hg x).1; have h2 := (hg x).2; have h3 := (hh x).1; have h4 := (hh x).2
      rw [div_mul_eq_mul_div, le_div_iff₀ hMm]
      rcases le_total (h x) H with hx | hx
      · nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ c + ω - g x) (sub_nonneg.mpr hx)) hMm.le,
          mul_nonneg (mul_nonneg hω (sub_nonneg.mpr h3)) (sub_nonneg.mpr hHM)]
      · nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hx)) hMm.le,
          mul_nonneg (mul_nonneg hω (sub_nonneg.mpr hHm)) (sub_nonneg.mpr h4)]
    have i5 : Integrable (fun x => -((g x - c) * (h x - H))) ν := hcovI.neg
    have i6 : Integrable (fun x => ω * (H - m) / (M - m) * (M - h x)) ν :=
      ((integrable_const M).sub ihI).const_mul _
    have hint := integral_mono i5 i6 hpt
    rw [integral_neg, integral_mul_const_sub ν ihI] at hint
    rw [← hH] at hint
    have e : ω * (H - m) / (M - m) * (M - H) = ω * (H - m) * (M - H) / (M - m) := by ring
    linarith
  · -- the upper bound
    have hpt : ∀ x, (g x - c) * (h x - H) ≤ ω * (M - H) / (M - m) * (h x - m) := by
      intro x
      have h1 := (hg x).1; have h2 := (hg x).2; have h3 := (hh x).1; have h4 := (hh x).2
      rw [div_mul_eq_mul_div, le_div_iff₀ hMm]
      rcases le_total (h x) H with hx | hx
      · nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hx)) hMm.le,
          mul_nonneg (mul_nonneg hω (sub_nonneg.mpr hHM)) (sub_nonneg.mpr h3)]
      · nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ c + ω - g x) (sub_nonneg.mpr hx)) hMm.le,
          mul_nonneg (mul_nonneg hω (sub_nonneg.mpr hHm)) (sub_nonneg.mpr h4)]
    have i7 : Integrable (fun x => ω * (M - H) / (M - m) * (h x - m)) ν :=
      (ihI.sub (integrable_const m)).const_mul _
    have hint := integral_mono hcovI i7 hpt
    rw [integral_mul_sub_const ν ihI] at hint
    rw [← hH] at hint
    have e : ω * (M - H) / (M - m) * (H - m) = ω * (H - m) * (M - H) / (M - m) := by ring
    linarith

/-- The square-root form: `(H − m)(M − H)/((M − m) H) ≤ (√M − √m)/(√M + √m)` for `0 < m ≤ H ≤ M`, `m < M`. -/
lemma amgm_le {m M H : ℝ} (hm : 0 < m) (hmM : m < M) (hHm : m ≤ H) (_hHM : H ≤ M) :
    (H - m) * (M - H) / ((M - m) * H) ≤ (Real.sqrt M - Real.sqrt m) / (Real.sqrt M + Real.sqrt m) := by
  have hH : 0 < H := lt_of_lt_of_le hm hHm
  have sm := Real.sq_sqrt hm.le
  have sM := Real.sq_sqrt (hm.le.trans hmM.le)
  have psm := Real.sqrt_pos.mpr hm
  have psM := Real.sqrt_pos.mpr (hm.trans hmM)
  have hlt : Real.sqrt m < Real.sqrt M := Real.sqrt_lt_sqrt hm.le hmM
  rw [div_le_div_iff₀ (mul_pos (by linarith) hH) (by linarith)]
  -- `(H − m)(M − H)(√M + √m) ≤ (√M − √m)(M − m) H`, from `(H − √m√M)² ≥ 0`
  have hfac : M - m = (Real.sqrt M - Real.sqrt m) * (Real.sqrt M + Real.sqrt m) := by nlinarith
  rw [hfac]
  have key : (H - m) * (M - H) ≤ (Real.sqrt M - Real.sqrt m) ^ 2 * H := by
    nlinarith [sq_nonneg (H - Real.sqrt m * Real.sqrt M)]
  have hs : 0 < Real.sqrt M + Real.sqrt m := by linarith
  nlinarith [mul_le_mul_of_nonneg_right key hs.le]

/-- **The influence of one flip**: tilting a probability measure by a density in `[m, M]` moves the mean of a
function with values in `[c, c + ω]` by at most `ω (√M − √m)/(√M + √m)`. -/
theorem tilt_sub_le {g h : Ω → ℝ} (hgm : Measurable g) (hhm : Measurable h) {c ω m M : ℝ} (hω : 0 ≤ ω)
    (hm : 0 < m) (hmM : m < M) (hg : ∀ x, c ≤ g x ∧ g x ≤ c + ω) (hh : ∀ x, m ≤ h x ∧ h x ≤ M) :
    |(∫ x, g x * h x ∂ν) / (∫ y, h y ∂ν) - ∫ x, g x ∂ν|
      ≤ ω * ((Real.sqrt M - Real.sqrt m) / (Real.sqrt M + Real.sqrt m)) := by
  have ihI : Integrable h ν := integrable_of_mem ν hhm hh
  set H := ∫ y, h y ∂ν with hHdef
  have hHm : m ≤ H := by
    have := integral_mono (integrable_const m) ihI (fun x => (hh x).1)
    simpa using this
  have hHM : H ≤ M := by
    have := integral_mono ihI (integrable_const M) (fun x => (hh x).2)
    simpa using this
  have hH : 0 < H := lt_of_lt_of_le hm hHm
  have hc := cov_le ν hgm hhm hω hmM hg hh
  rw [← hHdef] at hc
  have e : (∫ x, g x * h x ∂ν) / H - ∫ x, g x ∂ν = ((∫ x, g x * h x ∂ν) - H * ∫ x, g x ∂ν) / H := by
    field_simp
  rw [e, abs_div, abs_of_pos hH, div_le_iff₀ hH]
  have ham := amgm_le hm hmM hHm hHM
  have hMm : 0 < M - m := by linarith
  calc |(∫ x, g x * h x ∂ν) - H * ∫ x, g x ∂ν| ≤ ω * (H - m) * (M - H) / (M - m) := hc
    _ = ω * ((H - m) * (M - H) / ((M - m) * H)) * H := by field_simp
    _ ≤ ω * ((Real.sqrt M - Real.sqrt m) / (Real.sqrt M + Real.sqrt m)) * H :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ham hω) hH.le

/-- **The flip's influence is `tanh b`** for a tilt in `[e^{−2b}, e^{2b}]`, `b > 0`. -/
theorem tilt_sub_le_tanh {g h : Ω → ℝ} (hgm : Measurable g) (hhm : Measurable h) {c ω b : ℝ} (hω : 0 ≤ ω)
    (hb : 0 < b)
    (hg : ∀ x, c ≤ g x ∧ g x ≤ c + ω) (hh : ∀ x, Real.exp (-(2 * b)) ≤ h x ∧ h x ≤ Real.exp (2 * b)) :
    |(∫ x, g x * h x ∂ν) / (∫ y, h y ∂ν) - ∫ x, g x ∂ν| ≤ ω * Real.tanh b := by
  have hlt : Real.exp (-(2 * b)) < Real.exp (2 * b) := Real.exp_lt_exp.mpr (by linarith)
  have h1 := tilt_sub_le ν hgm hhm hω (Real.exp_pos _) hlt hg hh
  have sM : Real.sqrt (Real.exp (2 * b)) = Real.exp b := by
    rw [show 2 * b = b + b by ring, Real.exp_add, Real.sqrt_mul_self (Real.exp_pos b).le]
  have sm : Real.sqrt (Real.exp (-(2 * b))) = Real.exp (-b) := by
    rw [show -(2 * b) = -b + -b by ring, Real.exp_add, Real.sqrt_mul_self (Real.exp_pos _).le]
  rw [sM, sm] at h1
  have ht : Real.tanh b = (Real.exp b - Real.exp (-b)) / (Real.exp b + Real.exp (-b)) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have : Real.exp b + Real.exp (-b) ≠ 0 := by positivity
    field_simp
  rw [ht]
  exact h1

/-- **Two tilts of one measure**: tilting a probability measure first by a weight `W` and then also by `h ∈ [m, M]`
moves the mean of `g ∈ [c, c + ω]` by at most `ω (√M − √m)/(√M + √m)`. -/
theorem tilt_two {g W h : Ω → ℝ} (hgm : Measurable g) (hWm : Measurable W) (hhm : Measurable h)
    {c ω m M a b : ℝ} (hω : 0 ≤ ω) (hm : 0 < m) (hmM : m < M) (ha : 0 < a)
    (hg : ∀ x, c ≤ g x ∧ g x ≤ c + ω) (hW : ∀ x, a ≤ W x ∧ W x ≤ b) (hh : ∀ x, m ≤ h x ∧ h x ≤ M) :
    |(∫ x, g x * (h x * W x) ∂ν) / (∫ x, h x * W x ∂ν) - (∫ x, g x * W x ∂ν) / (∫ x, W x ∂ν)|
      ≤ ω * ((Real.sqrt M - Real.sqrt m) / (Real.sqrt M + Real.sqrt m)) := by
  have iW : Integrable W ν := integrable_of_mem ν hWm hW
  set A := ∫ x, W x ∂ν with hA
  have hA0 : a ≤ A := by
    have := integral_mono (integrable_const a) iW (fun x => (hW x).1)
    simpa using this
  have hApos : 0 < A := lt_of_lt_of_le ha hA0
  have hWA : ∀ x, 0 ≤ W x / A := fun x => div_nonneg (ha.le.trans (hW x).1) hApos.le
  set ρ : Ω → NNReal := fun x => Real.toNNReal (W x / A) with hρ
  have hρm : Measurable ρ := (hWm.div_const A).real_toNNReal
  have hρv : ∀ x, (ρ x : ℝ) = W x / A := fun x => Real.coe_toNNReal _ (hWA x)
  set ν₁ := ν.withDensity (fun x => (ρ x : ENNReal)) with hν₁
  have hint : ∀ f : Ω → ℝ, ∫ x, f x ∂ν₁ = (∫ x, W x * f x ∂ν) / A := by
    intro f
    rw [hν₁, integral_withDensity_eq_integral_smul hρm]
    simp_rw [NNReal.smul_def, smul_eq_mul, hρv]
    rw [← integral_div]
    congr 1
    funext x
    ring
  haveI : IsProbabilityMeasure ν₁ := by
    constructor
    rw [hν₁, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have h1 : ∫⁻ x, (ρ x : ENNReal) ∂ν = ENNReal.ofReal (∫ x, W x / A ∂ν) := by
      rw [ofReal_integral_eq_lintegral_ofReal (iW.div_const A) (ae_of_all _ hWA)]
      rfl
    rw [h1, integral_div, ← hA, div_self hApos.ne', ENNReal.ofReal_one]
  have h1 := tilt_sub_le ν₁ hgm hhm hω hm hmM hg hh
  rw [hint, hint, hint] at h1
  have e1 : (∫ x, W x * (g x * h x) ∂ν) = ∫ x, g x * (h x * W x) ∂ν := by
    congr 1; funext x; ring
  have e2 : (∫ x, W x * h x ∂ν) = ∫ x, h x * W x ∂ν := by
    congr 1; funext x; ring
  have e3 : (∫ x, W x * g x ∂ν) = ∫ x, g x * W x ∂ν := by
    congr 1; funext x; ring
  rw [e1, e2, e3, div_div_div_cancel_right₀ hApos.ne'] at h1
  exact h1

/-- **Two tilts, the `tanh` form**: for `h ∈ [K e^{−2b}, K e^{2b}]`, `K > 0`, `b ≥ 0`, the move is at most `ω tanh b`. -/
theorem tilt_two_tanh {g W h : Ω → ℝ} (hgm : Measurable g) (hWm : Measurable W) (hhm : Measurable h)
    {c ω a b' K b : ℝ} (hω : 0 ≤ ω) (ha : 0 < a) (hK : 0 < K) (hb : 0 ≤ b)
    (hg : ∀ x, c ≤ g x ∧ g x ≤ c + ω) (hW : ∀ x, a ≤ W x ∧ W x ≤ b')
    (hh : ∀ x, K * Real.exp (-(2 * b)) ≤ h x ∧ h x ≤ K * Real.exp (2 * b)) :
    |(∫ x, g x * (h x * W x) ∂ν) / (∫ x, h x * W x ∂ν) - (∫ x, g x * W x ∂ν) / (∫ x, W x ∂ν)|
      ≤ ω * Real.tanh b := by
  rcases hb.eq_or_lt with h0 | hpos
  · -- `b = 0`: the tilt is the constant `K`
    subst h0
    have hK' : ∀ x, h x = K := fun x => by
      have := hh x
      simp only [mul_zero, neg_zero, Real.exp_zero, mul_one] at this
      linarith [this.1, this.2]
    simp_rw [hK']
    have e1 : (∫ x, g x * (K * W x) ∂ν) = K * ∫ x, g x * W x ∂ν := by
      rw [← integral_const_mul]; congr 1; funext x; ring
    rw [e1, integral_const_mul, mul_div_mul_left _ _ hK.ne', sub_self, abs_zero, Real.tanh_zero, mul_zero]
  · have hlt : K * Real.exp (-(2 * b)) < K * Real.exp (2 * b) :=
      mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith)) hK
    have h1 := tilt_two ν hgm hWm hhm hω (by positivity) hlt ha hg hW hh
    have sM : Real.sqrt (K * Real.exp (2 * b)) = Real.sqrt K * Real.exp b := by
      rw [Real.sqrt_mul hK.le, show 2 * b = b + b by ring, Real.exp_add, Real.sqrt_mul_self (Real.exp_pos b).le]
    have sm : Real.sqrt (K * Real.exp (-(2 * b))) = Real.sqrt K * Real.exp (-b) := by
      rw [Real.sqrt_mul hK.le, show -(2 * b) = -b + -b by ring, Real.exp_add,
        Real.sqrt_mul_self (Real.exp_pos _).le]
    rw [sM, sm] at h1
    have hsK : 0 < Real.sqrt K := Real.sqrt_pos.mpr hK
    have ht : Real.tanh b = (Real.sqrt K * Real.exp b - Real.sqrt K * Real.exp (-b))
        / (Real.sqrt K * Real.exp b + Real.sqrt K * Real.exp (-b)) := by
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
      have : Real.exp b + Real.exp (-b) ≠ 0 := by positivity
      field_simp
    rw [ht]
    exact h1

/-- `tanh` is subadditive on `[0, ∞)`. -/
lemma tanh_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : Real.tanh (a + b) ≤ Real.tanh a + Real.tanh b := by
  have sa : 0 ≤ Real.sinh a := Real.sinh_nonneg_iff.mpr ha
  have sb : 0 ≤ Real.sinh b := Real.sinh_nonneg_iff.mpr hb
  have ca := Real.cosh_pos a
  have cb := Real.cosh_pos b
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.sinh_add,
    Real.cosh_add, div_add_div _ _ ca.ne' cb.ne']
  exact div_le_div_of_nonneg_left (add_nonneg (mul_nonneg sa cb.le) (mul_nonneg ca.le sb)) (mul_pos ca cb)
    (le_add_of_nonneg_right (mul_nonneg sa sb))

/-- `tanh (k b) ≤ k tanh b` for `b ≥ 0`. -/
lemma tanh_nat_mul_le {b : ℝ} (hb : 0 ≤ b) (k : ℕ) : Real.tanh (k * b) ≤ k * Real.tanh b := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    rw [add_mul, one_mul, add_mul, one_mul]
    exact (tanh_add_le (by positivity) hb).trans (by linarith)

end Influence

/-! ## 2. The sweeps -/

section Sweep

variable {I : Type*} [Fintype I] [DecidableEq I] {X : I → Type*}

/-- `d` bounds the oscillation of `f` at every coordinate. -/
def OscBound (f : (∀ i, X i) → ℝ) (d : I → ℝ) : Prop :=
  ∀ i (x y : ∀ i, X i), (∀ j, j ≠ i → x j = y j) → |f x - f y| ≤ d i

/-- **Any two points differ by at most the sum of the oscillations.** -/
theorem osc_le_sum {f : (∀ i, X i) → ℝ} {d : I → ℝ} (h : OscBound f d) (x y : ∀ i, X i) :
    |f x - f y| ≤ ∑ i, d i := by
  have key : ∀ s : Finset I, |f x - f (s.piecewise y x)| ≤ ∑ i ∈ s, d i := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.piecewise_insert, Finset.sum_insert ha]
      have h1 : |f (s.piecewise y x) - f (Function.update (s.piecewise y x) a (y a))| ≤ d a :=
        h a _ _ (fun j hj => (Function.update_of_ne hj _ _).symm)
      calc |f x - f (Function.update (s.piecewise y x) a (y a))|
          ≤ |f x - f (s.piecewise y x)|
            + |f (s.piecewise y x) - f (Function.update (s.piecewise y x) a (y a))| := abs_sub_le _ _ _
        _ ≤ ∑ i ∈ s, d i + d a := add_le_add ih h1
        _ = d a + ∑ i ∈ s, d i := add_comm _ _
  have := key Finset.univ
  rwa [Finset.piecewise_univ] at this

/-- The oscillation vector after a flip at `i`: zero at `i`, `d j + C i j · d i` elsewhere. -/
def upd (C : I → I → ℝ) (i : I) (d : I → ℝ) : I → ℝ := fun j => if j = i then 0 else d j + C i j * d i

/-- **The flips**: for each site of `J`, an operator on the admissible functions that kills the oscillation at its
site and passes `C i j` of it to `j`. -/
def IsFlip (A : ((∀ i, X i) → ℝ) → Prop) (P : I → ((∀ i, X i) → ℝ) → ((∀ i, X i) → ℝ)) (C : I → I → ℝ)
    (J : Finset I) : Prop :=
  ∀ i ∈ J, ∀ (f : (∀ i, X i) → ℝ) (d : I → ℝ), A f → OscBound f d → (∀ k, 0 ≤ d k) →
    A (P i f) ∧ OscBound (P i f) (upd C i d)

/-- The sweep along a list of sites. -/
def sweep (P : I → ((∀ i, X i) → ℝ) → ((∀ i, X i) → ℝ)) : List I → ((∀ i, X i) → ℝ) → ((∀ i, X i) → ℝ)
  | [] => fun f => f
  | i :: L => fun f => sweep P L (P i f)

/-- The oscillation vector along a sweep. -/
def sweepVec (C : I → I → ℝ) : List I → (I → ℝ) → (I → ℝ)
  | [] => fun d => d
  | i :: L => fun d => sweepVec C L (upd C i d)

/-- The weighted mass `∑ w d`. -/
def mass (w d : I → ℝ) : ℝ := ∑ j, w j * d j

variable {C : I → I → ℝ} {w : I → ℝ} {α : ℝ} {J : Finset I}

omit [Fintype I] in
lemma upd_nonneg (hC : ∀ i j, 0 ≤ C i j) {i : I} {d : I → ℝ} (hd : ∀ k, 0 ≤ d k) (k : I) : 0 ≤ upd C i d k := by
  unfold upd
  split_ifs
  · exact le_rfl
  · exact add_nonneg (hd k) (mul_nonneg (hC i k) (hd i))

omit [Fintype I] in
lemma sweepVec_nonneg (hC : ∀ i j, 0 ≤ C i j) (L : List I) :
    ∀ {d : I → ℝ}, (∀ k, 0 ≤ d k) → ∀ k, 0 ≤ sweepVec C L d k := by
  induction L with
  | nil => intro d hd k; exact hd k
  | cons i L ih => intro d hd k; exact ih (upd_nonneg hC hd) k

omit [Fintype I] in
/-- **A sweep keeps the bound.** -/
theorem sweep_bound {A : ((∀ i, X i) → ℝ) → Prop} {P : I → ((∀ i, X i) → ℝ) → ((∀ i, X i) → ℝ)}
    (hP : IsFlip A P C J) (hC : ∀ i j, 0 ≤ C i j) (L : List I) (hLJ : ∀ i ∈ L, i ∈ J) :
    ∀ {f : (∀ i, X i) → ℝ} {d : I → ℝ}, A f → OscBound f d → (∀ k, 0 ≤ d k) →
      A (sweep P L f) ∧ OscBound (sweep P L f) (sweepVec C L d) := by
  induction L with
  | nil => intro f d hA hf _; exact ⟨hA, hf⟩
  | cons i L ih =>
    intro f d hA hf hd
    obtain ⟨hA', hf'⟩ := hP i (hLJ i (List.mem_cons_self ..)) f d hA hf hd
    exact ih (fun k hk => hLJ k (List.mem_cons_of_mem _ hk)) hA' hf' (upd_nonneg hC hd)

/-- **One flip lowers the weighted mass** by `(1 − α) w_i d_i`. -/
lemma mass_upd (hC : ∀ i j, 0 ≤ C i j) (hw : ∀ j, 0 ≤ w j) {i : I} (hrow : ∑ j, C i j * w j ≤ α * w i)
    {d : I → ℝ} (hd : ∀ k, 0 ≤ d k) :
    mass w (upd C i d) ≤ mass w d - (1 - α) * (w i * d i) := by
  unfold mass upd
  set F : I → ℝ := fun j => w j * d j + C i j * w j * d i with hF
  have hG : ∀ j, w j * (if j = i then 0 else d j + C i j * d i) = F j - if j = i then F i else 0 := by
    intro j
    split_ifs with h
    · subst h; simp
    · simp only [F]; ring
  simp_rw [hG]
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hsum : ∑ x, F x = ∑ j, w j * d j + d i * ∑ j, C i j * w j := by
    simp only [F]
    rw [Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  have hFi : w i * d i ≤ F i := by
    simp only [F]
    have := mul_nonneg (mul_nonneg (hC i i) (hw i)) (hd i)
    linarith
  have hrow' : d i * ∑ j, C i j * w j ≤ d i * (α * w i) := mul_le_mul_of_nonneg_left hrow (hd i)
  nlinarith [hsum, hFi, hrow']

/-- **A sweep never raises the weighted mass.** -/
lemma mass_sweepVec_le (hC : ∀ i j, 0 ≤ C i j) (hw : ∀ j, 0 ≤ w j)
    (hrow : ∀ i ∈ J, ∑ j, C i j * w j ≤ α * w i) (hα1 : α ≤ 1) (L : List I) (hLJ : ∀ i ∈ L, i ∈ J) :
    ∀ {d : I → ℝ}, (∀ k, 0 ≤ d k) → mass w (sweepVec C L d) ≤ mass w d := by
  induction L with
  | nil => intro d _; exact le_rfl
  | cons i L ih =>
    intro d hd
    have h1 := mass_upd hC hw (hrow i (hLJ i (List.mem_cons_self ..))) hd
    have h2 := ih (fun k hk => hLJ k (List.mem_cons_of_mem _ hk)) (d := upd C i d) (upd_nonneg (i := i) hC hd)
    have : 0 ≤ (1 - α) * (w i * d i) := mul_nonneg (by linarith) (mul_nonneg (hw i) (hd i))
    show mass w (sweepVec C L (upd C i d)) ≤ mass w d
    linarith

/-- **One sweep**: after flipping the sites of `L` in order (each once, none in `S`), the weighted mass on `S` and the
sites of `L` is at most `α` times the flipped mass, and the total plus `(1 − α)` times the flipped mass has not grown. -/
theorem sweep_inv (hC : ∀ i j, 0 ≤ C i j) (hw : ∀ j, 0 ≤ w j)
    (hrow : ∀ i ∈ J, ∑ j, C i j * w j ≤ α * w i) (m0 : ℝ) (L : List I) (hL : L.Nodup)
    (hLJ : ∀ i ∈ L, i ∈ J) :
    ∀ (S : Finset I) (d : I → ℝ) (acc : ℝ), (∀ i ∈ L, i ∉ S) → (∀ k, 0 ≤ d k) →
      ∑ j ∈ S, w j * d j ≤ α * acc → mass w d + (1 - α) * acc ≤ m0 →
      ∃ acc', ∑ j ∈ S ∪ L.toFinset, w j * sweepVec C L d j ≤ α * acc' ∧
        mass w (sweepVec C L d) + (1 - α) * acc' ≤ m0 := by
  induction L with
  | nil =>
    intro S d acc _ _ h1 h2
    exact ⟨acc, by simpa [sweepVec] using h1, by simpa [sweepVec] using h2⟩
  | cons i L ih =>
    intro S d acc hS hd h1 h2
    have hiJ : i ∈ J := hLJ i (List.mem_cons_self ..)
    have hiS : i ∉ S := hS i (List.mem_cons_self ..)
    have hnd := List.nodup_cons.mp hL
    have hrowi := hrow i hiJ
    -- the mass on `S ∪ {i}` after the flip
    have hS' : ∑ j ∈ insert i S, w j * upd C i d j ≤ α * (acc + w i * d i) := by
      rw [Finset.sum_insert hiS]
      have hz : w i * upd C i d i = 0 := by simp [upd]
      rw [hz, zero_add]
      have e : ∑ j ∈ S, w j * upd C i d j = ∑ j ∈ S, w j * d j + d i * ∑ j ∈ S, C i j * w j := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hji : j ≠ i := fun h => hiS (h ▸ hj)
        simp only [upd, if_neg hji]
        ring
      rw [e]
      have hsub : ∑ j ∈ S, C i j * w j ≤ ∑ j, C i j * w j :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun j _ _ => mul_nonneg (hC i j) (hw j))
      have := mul_le_mul_of_nonneg_left (hsub.trans hrowi) (hd i)
      nlinarith
    have hm' : mass w (upd C i d) + (1 - α) * (acc + w i * d i) ≤ m0 := by
      have := mass_upd hC hw hrowi hd
      nlinarith
    obtain ⟨acc', hacc1, hacc2⟩ := ih hnd.2 (fun k hk => hLJ k (List.mem_cons_of_mem _ hk)) (insert i S)
      (upd C i d) (acc + w i * d i)
      (fun k hk hkS => by
        rcases Finset.mem_insert.mp hkS with h | h
        · exact hnd.1 (h ▸ hk)
        · exact hS k (List.mem_cons_of_mem _ hk) h)
      (upd_nonneg hC hd) hS' hm'
    refine ⟨acc', ?_, hacc2⟩
    have hset : S ∪ (i :: L).toFinset = insert i S ∪ L.toFinset := by
      ext k
      simp only [Finset.mem_union, List.mem_toFinset, List.mem_cons, Finset.mem_insert]
      tauto
    rw [hset]
    exact hacc1

/-- **The leak**: sweeping the sites of `J` often enough (a list `L` enumerating `J`), the oscillation left on `J` is
below any `ε > 0`, and the whole oscillation is at most `ε + (∑ w d)/W`, `W` a lower bound for the weights off `J`. -/
theorem leak {A : ((∀ i, X i) → ℝ) → Prop} {P : I → ((∀ i, X i) → ℝ) → ((∀ i, X i) → ℝ)}
    (hP : IsFlip A P C J) (hC : ∀ i j, 0 ≤ C i j) (hw1 : ∀ j ∈ J, 1 ≤ w j) {W : ℝ} (hW : 0 < W)
    (hwW : ∀ j, j ∉ J → W ≤ w j) (hα0 : 0 ≤ α) (hα : α < 1)
    (hrow : ∀ i ∈ J, ∑ j, C i j * w j ≤ α * w i) (L : List I) (hL : L.Nodup) (hLJ : L.toFinset = J)
    {f : (∀ i, X i) → ℝ} {d : I → ℝ} (hA : A f) (hf : OscBound f d) (hd : ∀ k, 0 ≤ d k) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, A ((sweep P L)^[K] f) ∧ OscBound ((sweep P L)^[K] f) ((sweepVec C L)^[K] d) ∧
      ∑ j, (sweepVec C L)^[K] d j ≤ ε + mass w d / W := by
  have hw : ∀ j, 0 ≤ w j := fun j => by
    by_cases hj : j ∈ J
    · linarith [hw1 j hj]
    · linarith [hwW j hj]
  have hLmem : ∀ i ∈ L, i ∈ J := fun i hi => hLJ ▸ List.mem_toFinset.mpr hi
  -- the iterates
  set D : ℕ → I → ℝ := fun k => (sweepVec C L)^[k] d with hD
  have hDnn : ∀ k j, 0 ≤ D k j := by
    intro k
    induction k with
    | zero => exact hd
    | succ k ih =>
      intro j
      simp only [hD, Function.iterate_succ_apply']
      exact sweepVec_nonneg hC L ih j
  have hDsucc : ∀ k, D (k + 1) = sweepVec C L (D k) := fun k => by
    simp only [hD, Function.iterate_succ_apply']
  have hbound : ∀ k, A ((sweep P L)^[k] f) ∧ OscBound ((sweep P L)^[k] f) (D k) := by
    intro k
    induction k with
    | zero => exact ⟨hA, hf⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply', hDsucc]
      exact sweep_bound hP hC L hLmem ih.1 ih.2 (hDnn k)
  -- one sweep, for each `k`
  have hone : ∀ k, ∃ a, ∑ j ∈ J, w j * D (k + 1) j ≤ α * a ∧ mass w (D (k + 1)) + (1 - α) * a ≤ mass w (D k) := by
    intro k
    obtain ⟨a, h1, h2⟩ := sweep_inv hC hw hrow (mass w (D k)) L hL hLmem ∅ (D k) 0 (by simp) (hDnn k)
      (by simp) (by simp)
    refine ⟨a, ?_, ?_⟩
    · rw [hDsucc]; simpa [hLJ] using h1
    · rw [hDsucc]; exact h2
  choose a ha using hone
  have hmass_nn : ∀ k, 0 ≤ mass w (D k) := fun k =>
    Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (hDnn k j)
  -- the masses do not grow
  have hmono : ∀ k, mass w (D k) ≤ mass w d := by
    intro k
    induction k with
    | zero => simp [hD]
    | succ k ih =>
      rw [hDsucc]
      exact (mass_sweepVec_le hC hw hrow hα.le L hLmem (hDnn k)).trans ih
  -- the telescoped sum of the flipped masses
  have htel : ∀ K, mass w (D K) + (1 - α) * ∑ k ∈ Finset.range K, a k ≤ mass w d := by
    intro K
    induction K with
    | zero => simp [hD]
    | succ K ih =>
      rw [Finset.sum_range_succ, mul_add]
      have := (ha K).2
      linarith
  -- some sweep leaves less than `ε` on `J`
  have hex : ∃ k, ∑ j ∈ J, w j * D (k + 1) j ≤ ε := by
    by_contra hc
    push Not at hc
    have hlt : ∀ k, ε < α * a k := fun k => (hc k).trans_le (ha k).1
    have hαpos : 0 < α := by
      rcases hα0.eq_or_lt with h0 | h0
      · have := hlt 0; rw [← h0, zero_mul] at this; linarith
      · exact h0
    obtain ⟨K, hK⟩ := exists_nat_gt (α * mass w d / ((1 - α) * ε))
    have hK0 : 0 < K := by
      have : 0 ≤ α * mass w d / ((1 - α) * ε) :=
        div_nonneg (mul_nonneg hα0 ((hmass_nn 0).trans_eq (by simp [hD]))) (mul_nonneg (by linarith) hε.le)
      exact_mod_cast (this.trans_lt hK)
    have hsum : (K : ℝ) * ε < α * ∑ k ∈ Finset.range K, a k := by
      rw [Finset.mul_sum]
      have := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hK0.ne') (fun k _ => hlt k)
      simpa using this
    have h1 := htel K
    have h2 : α * ((1 - α) * ∑ k ∈ Finset.range K, a k) ≤ α * mass w d := by
      have := hmass_nn K
      exact mul_le_mul_of_nonneg_left (by linarith) hα0
    have h3 : (K : ℝ) * ε * (1 - α) < α * mass w d := by nlinarith
    rw [div_lt_iff₀ (mul_pos (by linarith) hε)] at hK
    nlinarith
  obtain ⟨k, hk⟩ := hex
  refine ⟨k + 1, (hbound (k + 1)).1, (hbound (k + 1)).2, ?_⟩
  -- split the oscillation over `J` and its complement
  have hsplit : ∑ j, D (k + 1) j = ∑ j ∈ J, D (k + 1) j + ∑ j ∈ Finset.univ \ J, D (k + 1) j := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
  have hJpart : ∑ j ∈ J, D (k + 1) j ≤ ε :=
    (Finset.sum_le_sum fun j hj => le_mul_of_one_le_left (hDnn _ j) (hw1 j hj)).trans hk
  have hout : ∑ j ∈ Finset.univ \ J, D (k + 1) j ≤ mass w d / W := by
    rw [le_div_iff₀ hW, Finset.sum_mul]
    calc ∑ j ∈ Finset.univ \ J, D (k + 1) j * W ≤ ∑ j ∈ Finset.univ \ J, w j * D (k + 1) j :=
          Finset.sum_le_sum fun j hj => by
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_right (hwW j (Finset.mem_sdiff.mp hj).2) (hDnn _ j)
      _ ≤ mass w (D (k + 1)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => mul_nonneg (hw j) (hDnn _ j)
      _ ≤ mass w d := hmono (k + 1)
  show ∑ j, D (k + 1) j ≤ ε + mass w d / W
  rw [hsplit]
  linarith

end Sweep

end YangMills.FlipContraction
