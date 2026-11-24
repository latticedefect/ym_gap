import YMGap.HeatDescent

/-!
# The gain of the heat-kernel Migdal–Kadanoff step, from the tilt of bond moving (2026-11-23)

Tom, 2026-11-23: "Yes, the gain".

## Where it stood

`HeatDescent` reduces the descent of the heat-kernel flow to the one-step gain of its map, `R(c) ≥ c + κc²` below `c_s`,
`R(c) ≥ c` and `R(c) > 0`. With `HierarchicalDoor` and `CycleDoor` that reaches the terminal at `SO(3) × ℤ/2`.

## The mechanism (laboratories `scratch_so3/gain_mechanism.py`, `tilt_mp.py`, `tilt_slope.py`)

On the class angle `θ ∈ [0, π]`, the heat weight at parameter `c/4` is a probability measure `ρ_c` with
`⟨cos θ⟩ = e^{−3c/16}` and `⟨cos² θ⟩ = (1 + 3e^{−c/2})/4` (its character coefficients). Bond moving `w_c ↦ w_c⁴` is
`ρ_c` tilted by `f_c = w_c⁴/(Z w_{c/4})`, normalised to mean `1`. The step is `R(c) = −(16/3) log ⟨cos θ⟩_{f_c ρ_c}`.
The tilt rises with `h = 1 − cos θ`. The high-precision laboratory, from the heat kernel's closed form, finds the least
slope `a(c) = inf df/dh` at 0.996, 0.981, 0.927, 0.517 for `c = 0.02, 0.1, 0.4, 3`. A rising tilt lowers `⟨cos θ⟩` by at
least the slope times the variance: Chebyshev's correlation inequality, in quantitative form.

## What is here

1. **The quantitative Chebyshev inequality.** **`chebyshev_quant`**: on a probability measure carried by `S`, if
   `(f x − f y)(g x − g y) ≤ −m (h x − h y)²` on `S × S`, then `∫ f g − ∫ f ∫ g ≤ −m (∫ h² − (∫ h)²)`. `pair_of_slope`: a
   tilt rising with slope `m` in a monotone `h` gives that pair condition with `g = 1 − h`.
2. **The variance in closed form.** `varC c = (1 + 3e^{−c/2})/4 − e^{−3c/8}`. **`varC_eq`**:
   `4 varC = (1 − y)²(1 + 2y + 3y²)`, `y = e^{−c/8}`. **`varC_ge`**: `varC c ≥ (3/128) c² e^{−c/2}` for `c ≥ 0`, with no
   calculus: `1 − y ≥ (c/8) y` and `1 + 2y + 3y² ≥ 6y²`.
3. **A tilt at one parameter.** `HeatTilt c`: the heat measure (a probability measure on `[0, π]` with the two moments), a
   tilt of mean `1` rising with slope `m ≥ 0` in `1 − cos θ`, and the bond-moved mean `⟨cos θ⟩_{fρ} > 0`.
   **`bmMean_le`**: `⟨cos θ⟩_{fρ} ≤ e^{−3c/16} − m varC c`. **`Rval_ge`**:
   `R ≥ c + (16/3) m varC(c) e^{3c/16}`. **`Rval_gain`**: `R ≥ c + (m/8) c² e^{−5c/16}`. At `m = 1` that is the
   laboratory's `c²/8`.
4. **The family and the terminal.** `HeatTiltFamily`: a tilt at every `c > 0`. `Rfam`: its map. **`Rfam_mono`**,
   **`Rfam_pos`**, **`Rfam_gain`**: `R c ≥ c`, `R c > 0`, and `R c ≥ c + κc²` on `(0, c_s]` with
   `κ = (m₀/8) e^{−5c_s/16}` once the slopes are at least `m₀ > 0` there. **`jointExistenceWithGapAt₂_of_tilts`**: the
   terminal at `SO(3) × ℤ/2` from the family, `ModelBound` and the mixing length.

## The open inputs, named

* **The family for the actual heat kernel.** `ρ_c` the heat measure, its two moments (character orthogonality,
  classical), the bond-moved mean positive, and **the slope of the tilt** at least `m(c) ≥ 0`, and at least `m₀ > 0` on
  `(0, c_s]`. The laboratory gives `m₀ = 0.926` on `(0, 0.4]`. That slope is the one analytic statement left on this
  route below the model; it is a property of the three-sphere's heat kernel, from its image sum.
* `ModelBound` and `MixingLengthAt`, as in `HierarchicalDoor`.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.HeatGain

open MeasureTheory Set
open YM YM.Lattice
open YangMills.TwoComponent YangMills.MixingExponent
open YangMills.HierarchicalMK YangMills.TorusTwoD YangMills.HeatDescent

/-! ## 1. The quantitative Chebyshev inequality -/

/-- **Chebyshev's correlation inequality, quantitative.** -/
theorem chebyshev_quant {μ : Measure ℝ} [IsProbabilityMeasure μ] {S : Set ℝ} {f g h : ℝ → ℝ} {m : ℝ}
    (hS : ∀ᵐ x ∂μ, x ∈ S)
    (hpair : ∀ x ∈ S, ∀ y ∈ S, (f x - f y) * (g x - g y) ≤ -m * (h x - h y) ^ 2)
    (hfi : Integrable f μ) (hgi : Integrable g μ) (hfgi : Integrable (fun x => f x * g x) μ)
    (hhi : Integrable h μ) (hh2i : Integrable (fun x => h x ^ 2) μ) :
    ∫ x, f x * g x ∂μ - (∫ x, f x ∂μ) * (∫ x, g x ∂μ) ≤ -m * ((∫ x, h x ^ 2 ∂μ) - (∫ x, h x ∂μ) ^ 2) := by
  have h1 : Integrable (fun _ : ℝ => (1 : ℝ)) μ := integrable_const 1
  have hS2 : ∀ᵐ p ∂(μ.prod μ), p.1 ∈ S ∧ p.2 ∈ S := by
    have a := Measure.QuasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)) hS
    have b := Measure.QuasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)) hS
    filter_upwards [a, b] with p ha hb using ⟨ha, hb⟩
  -- the pieces on the product
  have i11 : Integrable (fun p : ℝ × ℝ => (f p.1 * g p.1) * (1 : ℝ)) (μ.prod μ) := hfgi.mul_prod h1
  have i22 : Integrable (fun p : ℝ × ℝ => (1 : ℝ) * (f p.2 * g p.2)) (μ.prod μ) := h1.mul_prod hfgi
  have i12 : Integrable (fun p : ℝ × ℝ => f p.1 * g p.2) (μ.prod μ) := hfi.mul_prod hgi
  have i21 : Integrable (fun p : ℝ × ℝ => g p.1 * f p.2) (μ.prod μ) := hgi.mul_prod hfi
  have k11 : Integrable (fun p : ℝ × ℝ => (h p.1 ^ 2) * (1 : ℝ)) (μ.prod μ) := hh2i.mul_prod h1
  have k22 : Integrable (fun p : ℝ × ℝ => (1 : ℝ) * (h p.2 ^ 2)) (μ.prod μ) := h1.mul_prod hh2i
  have k12 : Integrable (fun p : ℝ × ℝ => h p.1 * h p.2) (μ.prod μ) := hhi.mul_prod hhi
  have j1 : Integrable (fun p : ℝ × ℝ => (f p.1 * g p.1) * 1 - f p.1 * g p.2) (μ.prod μ) := i11.sub i12
  have j2 : Integrable (fun p : ℝ × ℝ => ((f p.1 * g p.1) * 1 - f p.1 * g p.2) - g p.1 * f p.2) (μ.prod μ) :=
    j1.sub i21
  have jL : Integrable (fun p : ℝ × ℝ => (((f p.1 * g p.1) * 1 - f p.1 * g p.2) - g p.1 * f p.2)
      + 1 * (f p.2 * g p.2)) (μ.prod μ) := j2.add i22
  have l1 : Integrable (fun p : ℝ × ℝ => (h p.1 ^ 2) * 1 - 2 * (h p.1 * h p.2)) (μ.prod μ) :=
    k11.sub (k12.const_mul 2)
  have lR : Integrable (fun p : ℝ × ℝ => ((h p.1 ^ 2) * 1 - 2 * (h p.1 * h p.2)) + 1 * (h p.2 ^ 2)) (μ.prod μ) :=
    l1.add k22
  have hpt : ∀ᵐ p ∂(μ.prod μ), (((f p.1 * g p.1) * 1 - f p.1 * g p.2) - g p.1 * f p.2) + 1 * (f p.2 * g p.2)
      ≤ -m * (((h p.1 ^ 2) * 1 - 2 * (h p.1 * h p.2)) + 1 * (h p.2 ^ 2)) := by
    filter_upwards [hS2] with p hp
    have := hpair p.1 hp.1 p.2 hp.2
    nlinarith
  have hint := integral_mono_ae jL (lR.const_mul (-m)) hpt
  rw [integral_add j2 i22, integral_sub j1 i21, integral_sub i11 i12,
    integral_prod_mul (fun x => f x * g x) (fun _ => (1 : ℝ)), integral_prod_mul f g, integral_prod_mul g f,
    integral_prod_mul (fun _ => (1 : ℝ)) (fun x => f x * g x), integral_const_mul,
    integral_add l1 k22, integral_sub k11 (k12.const_mul 2), integral_const_mul,
    integral_prod_mul (fun x => h x ^ 2) (fun _ => (1 : ℝ)), integral_prod_mul h h,
    integral_prod_mul (fun _ => (1 : ℝ)) (fun x => h x ^ 2)] at hint
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one, one_mul] at hint
  nlinarith

/-- **A tilt rising with slope `m` in a monotone `h` gives the pair condition** with `g = 1 − h`. -/
theorem pair_of_slope {S : Set ℝ} {f h : ℝ → ℝ} {m : ℝ} (hh : MonotoneOn h S)
    (hslope : ∀ x ∈ S, ∀ y ∈ S, y ≤ x → m * (h x - h y) ≤ f x - f y) :
    ∀ x ∈ S, ∀ y ∈ S, (f x - f y) * ((1 - h x) - (1 - h y)) ≤ -m * (h x - h y) ^ 2 := by
  intro x hx y hy
  rcases le_total y x with hxy | hxy
  · have h1 := hh hy hx hxy
    have h2 := hslope x hx y hy hxy
    have : 0 ≤ h x - h y := by linarith
    nlinarith
  · have h1 := hh hx hy hxy
    have h2 := hslope y hy x hx hxy
    have : 0 ≤ h y - h x := by linarith
    nlinarith

/-! ## 2. The variance in closed form -/

/-- `Var(cos θ)` under the heat measure at `c/4`: `(1 + 3e^{−c/2})/4 − e^{−3c/8}`. -/
def varC (c : ℝ) : ℝ := (1 + 3 * Real.exp (-(c / 2))) / 4 - Real.exp (-(3 * c / 8))

theorem varC_eq (c : ℝ) : 4 * varC c
    = (1 - Real.exp (-(c / 8))) ^ 2 * (1 + 2 * Real.exp (-(c / 8)) + 3 * Real.exp (-(c / 8)) ^ 2) := by
  unfold varC
  have h4 : Real.exp (-(c / 2)) = Real.exp (-(c / 8)) ^ 4 := by rw [← Real.exp_nat_mul]; ring_nf
  have h3 : Real.exp (-(3 * c / 8)) = Real.exp (-(c / 8)) ^ 3 := by rw [← Real.exp_nat_mul]; ring_nf
  rw [h4, h3]
  ring

/-- **`varC c ≥ (3/128) c² e^{−c/2}`** for `c ≥ 0`. -/
theorem varC_ge {c : ℝ} (hc : 0 ≤ c) : 3 / 128 * c ^ 2 * Real.exp (-(c / 2)) ≤ varC c := by
  set y := Real.exp (-(c / 8)) with hy
  have hy0 : 0 < y := Real.exp_pos _
  have hy1 : y ≤ 1 := by rw [hy, Real.exp_le_one_iff]; linarith
  have hlin : c / 8 * y ≤ 1 - y := by
    have := Real.add_one_le_exp (c / 8)
    have e : Real.exp (c / 8) * y = 1 := by rw [hy, ← Real.exp_add]; simp
    nlinarith
  have hquad : 6 * y ^ 2 ≤ 1 + 2 * y + 3 * y ^ 2 := by nlinarith
  have h4 : Real.exp (-(c / 2)) = y ^ 4 := by rw [hy, ← Real.exp_nat_mul]; ring_nf
  have hsq : (c / 8 * y) ^ 2 ≤ (1 - y) ^ 2 := by
    have : 0 ≤ c / 8 * y := by positivity
    exact pow_le_pow_left₀ this hlin 2
  have := varC_eq c
  rw [← hy] at this
  rw [h4]
  have hp : 0 ≤ (c / 8 * y) ^ 2 := sq_nonneg _
  nlinarith [mul_le_mul hsq hquad (by positivity) (sq_nonneg (1 - y))]

theorem varC_nonneg {c : ℝ} (hc : 0 ≤ c) : 0 ≤ varC c :=
  le_trans (by positivity) (varC_ge hc)

/-! ## 3. A mean below the heat mean gains -/

/-- **A mean below `e^{−3c/16} − s varC(c)` gains at least `(16/3) s varC(c) e^{3c/16}`**:
`−(16/3) log M ≥ c + (16/3) s varC(c) e^{3c/16}`. -/
theorem gain_of_mean_le {c s M : ℝ} (hpos : 0 < M) (hle : M ≤ Real.exp (-(3 * c / 16)) - s * varC c) :
    c + 16 / 3 * s * varC c * Real.exp (3 * c / 16) ≤ -(16 / 3) * Real.log M := by
  set E := Real.exp (-(3 * c / 16)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hEinv : E * Real.exp (3 * c / 16) = 1 := by rw [hE, ← Real.exp_add]; simp
  set x := s * varC c * Real.exp (3 * c / 16) with hx
  have hfac : E - s * varC c = E * (1 - x) := by
    rw [hx]
    have : s * varC c = s * varC c * (E * Real.exp (3 * c / 16)) := by rw [hEinv, mul_one]
    nlinarith
  have h1x : 0 < 1 - x := by
    have : 0 < E * (1 - x) := by rw [← hfac]; linarith
    exact pos_of_mul_pos_right this hE0.le
  have hlog : Real.log M ≤ Real.log (E * (1 - x)) := Real.log_le_log hpos (by rw [← hfac]; exact hle)
  rw [Real.log_mul hE0.ne' h1x.ne', hE, Real.log_exp] at hlog
  have hl := Real.log_le_sub_one_of_pos h1x
  nlinarith

/-- **The same in powers of `c`**: `−(16/3) log M ≥ c + (s/8) c² e^{−5c/16}` for `c ≥ 0`, `s ≥ 0`. -/
theorem gain_sq_of_mean_le {c s M : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s) (hpos : 0 < M)
    (hle : M ≤ Real.exp (-(3 * c / 16)) - s * varC c) :
    c + s / 8 * c ^ 2 * Real.exp (-(5 * c / 16)) ≤ -(16 / 3) * Real.log M := by
  have h := gain_of_mean_le hpos hle
  have hv := varC_ge hc
  have hexp : Real.exp (-(c / 2)) * Real.exp (3 * c / 16) = Real.exp (-(5 * c / 16)) := by
    rw [← Real.exp_add]; ring_nf
  have e3 : 0 ≤ Real.exp (3 * c / 16) := (Real.exp_pos _).le
  have hs' : 0 ≤ 16 / 3 * s := by positivity
  have : s / 8 * c ^ 2 * Real.exp (-(5 * c / 16)) ≤ 16 / 3 * s * varC c * Real.exp (3 * c / 16) := by
    calc s / 8 * c ^ 2 * Real.exp (-(5 * c / 16))
        = 16 / 3 * s * (3 / 128 * c ^ 2 * Real.exp (-(c / 2))) * Real.exp (3 * c / 16) := by
          rw [← hexp]; ring
      _ ≤ 16 / 3 * s * varC c * Real.exp (3 * c / 16) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv hs') e3
  linarith

/-! ## 4. A tilt at one parameter -/

/-- **The heat measure at `c/4`, tilted by bond moving.** -/
structure HeatTilt (c : ℝ) where
  ρ : Measure ℝ
  prob : IsProbabilityMeasure ρ
  supp : ∀ᵐ x ∂ρ, x ∈ Icc 0 Real.pi
  f : ℝ → ℝ
  slope : ℝ
  slope_nonneg : 0 ≤ slope
  rises : ∀ x ∈ Icc 0 Real.pi, ∀ y ∈ Icc 0 Real.pi, y ≤ x →
    slope * ((1 - Real.cos x) - (1 - Real.cos y)) ≤ f x - f y
  f_int : Integrable f ρ
  fcos_int : Integrable (fun x => f x * Real.cos x) ρ
  f_mean : ∫ x, f x ∂ρ = 1
  cos_mean : ∫ x, Real.cos x ∂ρ = Real.exp (-(3 * c / 16))
  cos2_mean : ∫ x, Real.cos x ^ 2 ∂ρ = (1 + 3 * Real.exp (-(c / 2))) / 4
  bm_pos : 0 < ∫ x, f x * Real.cos x ∂ρ

namespace HeatTilt

variable {c : ℝ} (T : HeatTilt c)

/-- The bond-moved mean `⟨cos θ⟩_{fρ}`. -/
def bmMean : ℝ := ∫ x, T.f x * Real.cos x ∂T.ρ

/-- The step's value `R = −(16/3) log ⟨cos θ⟩_{fρ}`. -/
def Rval : ℝ := -(16 / 3) * Real.log T.bmMean

/-- **The tilt lowers the mean by the slope times the variance.** -/
theorem bmMean_le : T.bmMean ≤ Real.exp (-(3 * c / 16)) - T.slope * varC c := by
  haveI := T.prob
  have hmono : MonotoneOn (fun x => 1 - Real.cos x) (Icc 0 Real.pi) := by
    intro x hx y hy hxy
    have := Real.cos_le_cos_of_nonneg_of_le_pi hx.1 hy.2 hxy
    simp only
    linarith
  have hpair := pair_of_slope (f := T.f) hmono T.rises
  have hcos : Integrable (fun x => Real.cos x) T.ρ :=
    Integrable.of_bound Real.continuous_cos.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one x)
  have hcos2 : Integrable (fun x => Real.cos x ^ 2) T.ρ :=
    Integrable.of_bound (Real.continuous_cos.pow 2).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one x))
  have hh : Integrable (fun x => 1 - Real.cos x) T.ρ := (integrable_const 1).sub hcos
  have hh2 : Integrable (fun x => (1 - Real.cos x) ^ 2) T.ρ := by
    have e : (fun x => (1 - Real.cos x) ^ 2) = fun x => 1 - 2 * Real.cos x + Real.cos x ^ 2 := by
      funext x; ring
    rw [e]
    exact ((integrable_const 1).sub (hcos.const_mul 2)).add hcos2
  have hg : Integrable (fun x => 1 - (1 - Real.cos x)) T.ρ := (integrable_const 1).sub hh
  have hfg : Integrable (fun x => T.f x * (1 - (1 - Real.cos x))) T.ρ := by
    have e : (fun x => T.f x * (1 - (1 - Real.cos x))) = fun x => T.f x * Real.cos x := by
      funext x; ring
    rw [e]; exact T.fcos_int
  have hq := chebyshev_quant T.supp hpair T.f_int hg hfg hh hh2
  have e1 : ∫ x, T.f x * (1 - (1 - Real.cos x)) ∂T.ρ = T.bmMean := by
    unfold bmMean; congr 1; funext x; ring
  have e2 : ∫ x, (1 - (1 - Real.cos x)) ∂T.ρ = Real.exp (-(3 * c / 16)) := by
    rw [← T.cos_mean]; congr 1; funext x; ring
  have e3 : ∫ x, (1 - Real.cos x) ∂T.ρ = 1 - Real.exp (-(3 * c / 16)) := by
    rw [integral_sub (integrable_const 1) hcos, T.cos_mean]; simp
  have e4 : ∫ x, (1 - Real.cos x) ^ 2 ∂T.ρ = 1 - 2 * Real.exp (-(3 * c / 16)) + (1 + 3 * Real.exp (-(c / 2))) / 4 := by
    have e : (fun x => (1 - Real.cos x) ^ 2) = fun x => (1 - 2 * Real.cos x) + Real.cos x ^ 2 := by
      funext x; ring
    have i1 : Integrable (fun x => 1 - 2 * Real.cos x) T.ρ := (integrable_const 1).sub (hcos.const_mul 2)
    rw [e, integral_add i1 hcos2,
      integral_sub (integrable_const 1) (hcos.const_mul 2), integral_const_mul, T.cos_mean, T.cos2_mean]
    simp
  rw [e1, e2, e3, e4, T.f_mean] at hq
  have hv : (1 - 2 * Real.exp (-(3 * c / 16)) + (1 + 3 * Real.exp (-(c / 2))) / 4)
      - (1 - Real.exp (-(3 * c / 16))) ^ 2 = varC c := by
    unfold varC
    have : Real.exp (-(3 * c / 16)) ^ 2 = Real.exp (-(3 * c / 8)) := by
      rw [← Real.exp_nat_mul]; ring_nf
    rw [← this]
    ring
  rw [hv] at hq
  linarith

/-- **The step gains at least `(16/3) m varC(c) e^{3c/16}`.** -/
theorem Rval_ge : c + 16 / 3 * T.slope * varC c * Real.exp (3 * c / 16) ≤ T.Rval :=
  gain_of_mean_le T.bm_pos T.bmMean_le

/-- **The gain in powers of `c`**: `R ≥ c + (m/8) c² e^{−5c/16}` for `c ≥ 0`. -/
theorem Rval_gain (hc : 0 ≤ c) : c + T.slope / 8 * c ^ 2 * Real.exp (-(5 * c / 16)) ≤ T.Rval :=
  gain_sq_of_mean_le hc T.slope_nonneg T.bm_pos T.bmMean_le

end HeatTilt

/-! ## 5. The family and the terminal -/

/-- **A tilt at every parameter `c > 0`.** -/
def HeatTiltFamily : Type := ∀ c : ℝ, 0 < c → HeatTilt c

/-- The family's map `c ↦ R(c)`. -/
def Rfam (D : HeatTiltFamily) (c : ℝ) : ℝ := if h : 0 < c then (D c h).Rval else 0

theorem Rfam_mono (D : HeatTiltFamily) : ∀ c, 0 < c → c ≤ Rfam D c := by
  intro c hc
  unfold Rfam
  rw [dif_pos hc]
  have h := (D c hc).Rval_ge
  have : 0 ≤ 16 / 3 * (D c hc).slope * varC c * Real.exp (3 * c / 16) := by
    have := (D c hc).slope_nonneg
    have := varC_nonneg hc.le
    positivity
  linarith

theorem Rfam_pos (D : HeatTiltFamily) : ∀ c, 0 < c → 0 < Rfam D c :=
  fun c hc => lt_of_lt_of_le hc (Rfam_mono D c hc)

/-- **The gain on `(0, c_s]`**: with slopes at least `m₀`, `R c ≥ c + κc²`, `κ = (m₀/8) e^{−5c_s/16}`. -/
theorem Rfam_gain (D : HeatTiltFamily) {m₀ cs : ℝ} (hm₀ : 0 ≤ m₀)
    (hslope : ∀ c (hc : 0 < c), c ≤ cs → m₀ ≤ (D c hc).slope) :
    ∀ c, 0 < c → c ≤ cs → c + m₀ / 8 * Real.exp (-(5 * cs / 16)) * c ^ 2 ≤ Rfam D c := by
  intro c hc hcs
  unfold Rfam
  rw [dif_pos hc]
  have h := (D c hc).Rval_gain hc.le
  have hm := hslope c hc hcs
  have he : Real.exp (-(5 * cs / 16)) ≤ Real.exp (-(5 * c / 16)) := Real.exp_le_exp.mpr (by linarith)
  have : m₀ / 8 * Real.exp (-(5 * cs / 16)) * c ^ 2 ≤ (D c hc).slope / 8 * c ^ 2 * Real.exp (-(5 * c / 16)) := by
    have : m₀ / 8 * Real.exp (-(5 * cs / 16)) ≤ (D c hc).slope / 8 * Real.exp (-(5 * c / 16)) := by
      have h0 : 0 ≤ Real.exp (-(5 * cs / 16)) := (Real.exp_pos _).le
      have hs0 : 0 ≤ (D c hc).slope / 8 := by linarith [(D c hc).slope_nonneg]
      exact mul_le_mul (by linarith) he h0 hs0
    nlinarith [sq_nonneg c]
  linarith

/-- **The terminal at `SO(3) × ℤ/2` from the tilts of bond moving**, their defect bounded by the heat-kernel model's,
and the mixing length. -/
theorem jointExistenceWithGapAt₂_of_tilts (D : HeatTiltFamily) {m₀ cs c d C₁ : ℝ} (hm₀ : 0 < m₀) (hcs : 0 < cs)
    (hslope : ∀ c (hc : 0 < c), c ≤ cs → m₀ ≤ (D c hc).slope) {w : ℝ → Weights}
    (hw : ∀ β, 0 ≤ β → 0 < cOf (w β) ∧ HeatShaped (w β))
    (hcd : ∀ β, 0 ≤ β → (1 + m₀ / 8 * Real.exp (-(5 * cs / 16)) * cs)
      / (m₀ / 8 * Real.exp (-(5 * cs / 16)) * cOf (w β)) ≤ c * β + d) (hC₁ : 0 ≤ C₁)
    (hB : HierarchicalDoor.ModelBound (heatFlow (Rfam D)) w c d C₁)
    (hL : MixingLengthAt gauge₂ (HierarchicalDoor.mixScale c d (Real.exp (-(cs / 4 * 3))))) :
    ConnectedStart.JointExistenceWithGapAt gauge₂ := by
  have hκ : 0 < m₀ / 8 * Real.exp (-(5 * cs / 16)) := by positivity
  exact jointExistenceWithGapAt₂_of_heatGain hκ hcs (Rfam_gain D hm₀.le hslope) (Rfam_mono D) (Rfam_pos D)
    hw hcd hC₁ hB hL

end YangMills.HeatGain
