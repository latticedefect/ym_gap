import YMGap.HeatSlope

/-!
# The heat kernel as its images: the Jacobi bridge, and the slope in image form (2026-11-23)

Tom, 2026-11-23: "Yes, the slope"; "can you make tasks and go do this please"; "you do it"; "please in order". The
first of the three open items of the `SO(3) × ℤ/2` line, the slope of the bond-moving tilt (`HeatSlope.TiltLogSlope`).
The Jacobi bridge (§1–2) was drafted by a session started from this one and stopped; it is checked here.

## What is here

1. **The character sum and the image sum.** `sSum t θ = Σ_{m≥1} m e^{−tm²} sin mθ`;
   `imgSum ε θ = Σ_{k∈ℤ} (θ + 2πk) e^{−4πk(θ+πk)/ε}`, the images of the Gaussian with its own Gaussian factored out.
2. **The Jacobi bridge.** `jacobiTheta₂'_eq_sSum`: on the imaginary axis the theta derivative is the character sum.
   **`sSum_eq`**: `S_t(θ) = (1/(4t√(t/π))) e^{−θ²/(4t)} H_{4t}(θ)`, from Mathlib's `jacobiTheta₂'_functional_equation`.
3. **The heat kernel and its tilt as images.** **`heatClass_eq_img`**: `w_c(θ) = e^{c/4} K(c/4) e^{−θ²/c} H_c(θ)/sin θ`.
   **`tilt_eq_img`**: the tilt is a constant times `H_c⁴/(sin³θ H_{c/4})`; the Gaussians cancel exactly. **`log_tilt_eq`**.
4. **The slope in image form.** `ImagePos c_s` (open): `H_c`, `H_{c/4}` positive on `(0, π)`. `ImageSlope c_s λ` (open):
   `4 log H_c − log H_{c/4} − 3 log sin θ` rises at least `λ` per unit of `1 − cos θ`. **`heat_pos_of_image`**,
   **`tiltLogSlope_of_image`**: they give `HeatSlope.TiltLogSlope` and the positivity in `HeatMeasureFacts`.
   With only the image `k = 0`, `H = θ` and the statement is `HeatSlope.curvature_slope` (`λ = 1`).
   **`jointExistenceWithGapAt₂_of_images`**: the terminal at `SO(3) × ℤ/2` through `HeatSlope`'s door.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.HeatJacobi

open Real Complex Set

/-! ## 1. The character sum and the image sum -/

/-- The character sum `S_t(θ) = Σ_{m≥1} m e^{−tm²} sin mθ`. -/
def sSum (t θ : ℝ) : ℝ :=
  ∑' n : ℕ, ((n : ℝ) + 1) * Real.exp (-(t * ((n : ℝ) + 1) ^ 2)) * Real.sin (((n : ℝ) + 1) * θ)

/-- The image sum `H_ε(θ) = Σ_{k ∈ ℤ} (θ + 2πk) e^{−4πk(θ + πk)/ε}`: the images of the Gaussian with its own Gaussian
factored out, `Σ_k (θ + 2πk) e^{−(θ+2πk)²/ε} = e^{−θ²/ε} H_ε(θ)`. -/
def imgSum (ε θ : ℝ) : ℝ :=
  ∑' k : ℤ, (θ + 2 * π * k) * Real.exp (-(4 * π * k * (θ + π * k) / ε))

/-- The Jacobi constant `1/(4t √(t/π))`. -/
def jacK (t : ℝ) : ℝ := 1 / (4 * t * (t / π) ^ (1 / 2 : ℝ))

lemma jacK_pos {t : ℝ} (ht : 0 < t) : 0 < jacK t := by
  unfold jacK
  have : 0 < (t / π) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (div_pos ht pi_pos) _
  positivity

/-! ## 2. The Jacobi bridge -/

lemma tau_im {t : ℝ} (ht : 0 < t) : 0 < (I * t / π : ℂ).im := by
  have : (I * t / π : ℂ) = ((t / π : ℝ) : ℂ) * I := by push_cast; ring
  rw [this, Complex.mul_I_im, Complex.ofReal_re]
  exact div_pos ht pi_pos

lemma term_pair (t θ : ℝ) (n : ℤ) :
    jacobiTheta₂'_term n (θ / (2 * π)) (I * t / π) + jacobiTheta₂'_term (-n) (θ / (2 * π)) (I * t / π)
      = ((-4 * π * (n * Real.exp (-(t * n ^ 2)) * Real.sin (n * θ)) : ℝ) : ℂ) := by
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
  have e : ∀ m : ℤ, 2 * π * I * m * (θ / (2 * π)) + π * I * m ^ 2 * (I * t / π)
      = ((-(t * m ^ 2) : ℝ) : ℂ) + ((m * θ : ℝ) : ℂ) * I := by
    intro m
    field_simp
    push_cast
    ring_nf
    rw [I_sq]
    ring
  unfold jacobiTheta₂'_term jacobiTheta₂_term
  rw [e n, e (-n), Complex.exp_add, Complex.exp_add, Complex.exp_mul_I, Complex.exp_mul_I]
  rw [← Complex.ofReal_exp, ← Complex.ofReal_exp, ← Complex.ofReal_cos, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, ← Complex.ofReal_sin]
  push_cast
  ring_nf
  simp only [Complex.cos_neg, Complex.sin_neg, I_sq]
  ring

/-- **The theta derivative on the imaginary axis is the character sum**: `θ'(θ/2π, it/π) = −4π S_t(θ)`. -/
theorem jacobiTheta₂'_eq_sSum {t : ℝ} (ht : 0 < t) (θ : ℝ) :
    jacobiTheta₂' (θ / (2 * π)) (I * t / π) = ((-4 * π * sSum t θ : ℝ) : ℂ) := by
  have h := (hasSum_jacobiTheta₂'_term (θ / (2 * π)) (tau_im ht)).nat_add_neg
  have h0 : jacobiTheta₂'_term 0 (θ / (2 * π)) (I * t / π) = 0 := by simp [jacobiTheta₂'_term]
  rw [h0, add_zero] at h
  simp_rw [term_pair, Int.cast_natCast] at h
  have h1 := (hasSum_nat_add_iff' 1).mpr h
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul,
    Real.sin_zero, mul_zero, Complex.ofReal_zero, sub_zero] at h1
  rw [← h1.tsum_eq, ← Complex.ofReal_tsum]
  congr 1
  unfold sSum
  rw [← tsum_mul_left]
  congr 1
  funext n
  push_cast
  ring

lemma dual_term {t : ℝ} (ht : 0 < t) (θ : ℝ) (k : ℤ) :
    jacobiTheta₂'_term k (θ / (2 * π) / (I * t / π)) (-1 / (I * t / π))
      - 2 * π * I * (θ / (2 * π)) * jacobiTheta₂_term k (θ / (2 * π) / (I * t / π)) (-1 / (I * t / π))
      = (((2 * π * k - θ) * Real.exp ((π * k * θ - π ^ 2 * k ^ 2) / t) : ℝ) : ℂ) * I := by
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
  have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have e : 2 * π * I * k * (θ / (2 * π) / (I * t / π)) + π * I * k ^ 2 * (-1 / (I * t / π))
      = (((π * k * θ - π ^ 2 * k ^ 2) / t : ℝ) : ℂ) := by
    push_cast
    field_simp
    ring_nf
  unfold jacobiTheta₂'_term jacobiTheta₂_term
  rw [e, ← Complex.ofReal_exp]
  push_cast
  field_simp

lemma dual_sum {t : ℝ} (ht : 0 < t) (θ : ℝ) :
    jacobiTheta₂' (θ / (2 * π) / (I * t / π)) (-1 / (I * t / π))
      - 2 * π * I * (θ / (2 * π)) * jacobiTheta₂ (θ / (2 * π) / (I * t / π)) (-1 / (I * t / π))
      = ((-imgSum (4 * t) θ : ℝ) : ℂ) * I := by
  have hτ' : 0 < (-1 / (I * t / π) : ℂ).im := by
    have : (-1 / (I * t / π) : ℂ) = ((π / t : ℝ) : ℂ) * I := by
      have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
      push_cast
      field_simp
      ring_nf
      (try simp only [I_sq])
    rw [this, Complex.mul_I_im, Complex.ofReal_re]
    exact div_pos pi_pos ht
  have s1 := (summable_jacobiTheta₂'_term_iff (θ / (2 * π) / (I * t / π)) _).mpr hτ'
  have s2 := ((summable_jacobiTheta₂_term_iff (θ / (2 * π) / (I * t / π)) _).mpr hτ').mul_left
    (2 * π * I * (θ / (2 * π)))
  unfold jacobiTheta₂' jacobiTheta₂
  rw [← tsum_mul_left, ← s1.tsum_sub s2]
  simp_rw [dual_term ht θ]
  rw [tsum_mul_right, ← Complex.ofReal_tsum]
  congr 2
  unfold imgSum
  rw [← (Equiv.neg ℤ).tsum_eq, ← tsum_neg]
  congr 1
  funext k
  simp only [Equiv.neg_apply, Int.cast_neg]
  have e : (π * -(k : ℝ) * θ - π ^ 2 * (-(k : ℝ)) ^ 2) / t = -(4 * π * k * (θ + π * k) / (4 * t)) := by
    field_simp
    ring
  rw [e]
  ring

/-- **The Jacobi bridge**: `S_t(θ) = (1/(4t√(t/π))) e^{−θ²/(4t)} H_{4t}(θ)`, the character sum as its images. -/
theorem sSum_eq {t : ℝ} (ht : 0 < t) (θ : ℝ) :
    sSum t θ = jacK t * Real.exp (-(θ ^ 2 / (4 * t))) * imgSum (4 * t) θ := by
  have hF := jacobiTheta₂'_functional_equation (θ / (2 * π)) (I * t / π)
  rw [jacobiTheta₂'_eq_sSum ht, dual_sum ht] at hF
  have hP : -I * (I * t / π) = ((t / π : ℝ) : ℂ) := by
    push_cast
    ring_nf
    rw [I_sq]
    ring
  have hE : -π * I * (θ / (2 * π)) ^ 2 / (I * t / π) = ((-(θ ^ 2 / (4 * t)) : ℝ) : ℂ) := by
    have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
    have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    push_cast
    field_simp
    ring_nf
  rw [hP, hE, ← Complex.ofReal_exp] at hF
  have hc : ((t / π : ℝ) : ℂ) ^ (1 / 2 : ℂ) = (((t / π) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow (div_pos ht pi_pos).le]
    push_cast
    ring_nf
  rw [hc] at hF
  set P := (t / π) ^ (1 / 2 : ℝ) with hPdef
  have hP0 : 0 < P := Real.rpow_pos_of_pos (div_pos ht pi_pos) _
  have hPc : (P : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hP0.ne'
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
  have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have key : ((-4 * π * sSum t θ : ℝ) : ℂ)
      = ((-(4 * π) * (jacK t * Real.exp (-(θ ^ 2 / (4 * t))) * imgSum (4 * t) θ)) : ℝ) := by
    rw [hF]
    unfold jacK
    rw [← hPdef]
    push_cast
    field_simp
  have h4 : (-4 * π : ℝ) ≠ 0 := by have := pi_pos; intro h; linarith
  exact mul_left_cancel₀ h4 (by rw [Complex.ofReal_injective key]; ring)

/-! ## 3. The heat kernel and its tilt as images -/

open YangMills.HeatSlope

/-- `heatClass` in terms of the character sum: `w_c(θ) = (e^{c/4}/sin θ) S_{c/4}(θ)`. -/
theorem heatClass_eq_sSum (c θ : ℝ) : heatClass c θ = Real.exp (c / 4) / Real.sin θ * sSum (c / 4) θ := by
  unfold heatClass sSum
  rw [← tsum_mul_left]
  congr 1
  funext n
  have h : Real.exp (-(c / 4 * ((n : ℝ) * ((n : ℝ) + 2))))
      = Real.exp (c / 4) * Real.exp (-(c / 4 * ((n : ℝ) + 1) ^ 2)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [h]
  ring

/-- **The heat kernel as its images**: `w_c(θ) = e^{c/4} K(c/4) e^{−θ²/c} H_c(θ)/sin θ`. -/
theorem heatClass_eq_img {c : ℝ} (hc : 0 < c) (θ : ℝ) :
    heatClass c θ = Real.exp (c / 4) * jacK (c / 4) * Real.exp (-(θ ^ 2 / c)) * imgSum c θ / Real.sin θ := by
  rw [heatClass_eq_sSum, sSum_eq (by positivity : 0 < c / 4)]
  have h4 : 4 * (c / 4) = c := by ring
  rw [h4]
  ring

/-- The tilt's constant. -/
def tiltConst (c : ℝ) : ℝ := (Real.exp (c / 4) * jacK (c / 4)) ^ 4 / (Real.exp (c / 16) * jacK (c / 16))

lemma tiltConst_pos {c : ℝ} (hc : 0 < c) : 0 < tiltConst c := by
  unfold tiltConst
  have h1 := jacK_pos (by positivity : 0 < c / 4)
  have h2 := jacK_pos (by positivity : 0 < c / 16)
  have h3 := Real.exp_pos (c / 4)
  have h4 := Real.exp_pos (c / 16)
  positivity

/-- **The tilt as images: the Gaussians cancel**, `w_c⁴/w_{c/4} = const · H_c⁴/(sin³θ H_{c/4})`. -/
theorem tilt_eq_img {c : ℝ} (hc : 0 < c) {θ : ℝ} (hθ : θ ∈ Ioo 0 π) (hq : imgSum (c / 4) θ ≠ 0) :
    tilt c θ = tiltConst c * (imgSum c θ ^ 4 / (Real.sin θ ^ 3 * imgSum (c / 4) θ)) := by
  unfold tilt
  rw [heatClass_eq_img hc, heatClass_eq_img (by positivity : 0 < c / 4)]
  have hs : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
  have hG : Real.exp (-(θ ^ 2 / (c / 4))) = Real.exp (-(θ ^ 2 / c)) ^ 4 := by
    rw [← Real.exp_nat_mul]
    congr 1
    field_simp
    ring
  have e1 : c / 4 / 4 = c / 16 := by ring
  rw [hG, e1]
  unfold tiltConst
  have hE : Real.exp (-(θ ^ 2 / c)) ≠ 0 := (Real.exp_pos _).ne'
  have hK1 : jacK (c / 16) ≠ 0 := (jacK_pos (by positivity)).ne'
  have hK2 : jacK (c / 4) ≠ 0 := (jacK_pos (by positivity)).ne'
  have hE1 : Real.exp (c / 16) ≠ 0 := (Real.exp_pos _).ne'
  field_simp

/-- **The log of the tilt**: a constant plus `4 log H_c − log H_{c/4} − 3 log sin θ`. -/
theorem log_tilt_eq {c : ℝ} (hc : 0 < c) {θ : ℝ} (hθ : θ ∈ Ioo 0 π) (h1 : 0 < imgSum c θ)
    (h2 : 0 < imgSum (c / 4) θ) :
    Real.log (tilt c θ) = Real.log (tiltConst c)
      + (4 * Real.log (imgSum c θ) - Real.log (imgSum (c / 4) θ) - 3 * Real.log (Real.sin θ)) := by
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  rw [tilt_eq_img hc hθ h2.ne', Real.log_mul (tiltConst_pos hc).ne' (by positivity),
    Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_mul (by positivity) h2.ne', Real.log_pow]
  push_cast
  ring

/-! ## 4. The slope in image form -/

/-- **The images are positive** on `(0, π)`, at `c` and `c/4`, for `c ∈ (0, c_s]` (open). -/
def ImagePos (cs : ℝ) : Prop :=
  ∀ c, 0 < c → c ≤ cs → ∀ θ ∈ Ioo 0 π, 0 < imgSum c θ ∧ 0 < imgSum (c / 4) θ

/-- **The slope in image form** (open): `4 log H_c − log H_{c/4} − 3 log sin θ` rises at least `λ` per unit of
`1 − cos θ` on `(0, π)`, for `c ∈ (0, c_s]`. With `H = θ` (the image `k = 0` alone) it is
`HeatSlope.curvature_slope`, `λ = 1`. -/
def ImageSlope (cs lam : ℝ) : Prop :=
  ∀ c, 0 < c → c ≤ cs → ∀ x ∈ Ioo 0 π, ∀ y ∈ Ioo 0 π, y ≤ x →
    lam * ((1 - Real.cos x) - (1 - Real.cos y))
      ≤ (4 * Real.log (imgSum c x) - Real.log (imgSum (c / 4) x) - 3 * Real.log (Real.sin x))
        - (4 * Real.log (imgSum c y) - Real.log (imgSum (c / 4) y) - 3 * Real.log (Real.sin y))

/-- The heat kernel is positive where its images are. -/
theorem heat_pos_of_image {cs : ℝ} (hP : ImagePos cs) :
    ∀ c, 0 < c → c ≤ cs → ∀ θ ∈ Ioo 0 π, 0 < heatClass c θ ∧ 0 < heatClass (c / 4) θ := by
  intro c hc hcs θ hθ
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  obtain ⟨h1, h2⟩ := hP c hc hcs θ hθ
  have k1 := jacK_pos (by positivity : 0 < c / 4)
  have k2 := jacK_pos (by positivity : 0 < c / 4 / 4)
  rw [heatClass_eq_img hc, heatClass_eq_img (by positivity : 0 < c / 4)]
  exact ⟨by positivity, by positivity⟩

/-- **The slope of the tilt from the images.** -/
theorem tiltLogSlope_of_image {cs lam : ℝ} (hP : ImagePos cs) (hS : ImageSlope cs lam) : TiltLogSlope cs lam := by
  intro c hc hcs x hx y hy hxy
  obtain ⟨hx1, hx2⟩ := hP c hc hcs x hx
  obtain ⟨hy1, hy2⟩ := hP c hc hcs y hy
  rw [log_tilt_eq hc hx hx1 hx2, log_tilt_eq hc hy hy1 hy2]
  have := hS c hc hcs x hx y hy hxy
  linarith

/-- **The terminal at `SO(3) × ℤ/2` from the images**: positivity and the slope in image form, the rest of the heat
measure's facts, their defect bounded by the stopped model's, and the mixing length (`HeatSlope`'s door). -/
theorem jointExistenceWithGapAt₂_of_images {cs lam : ℝ} (hF : ∀ c, 0 < c → c ≤ cs → HeatMeasureFacts c)
    (hP : ImagePos cs) (hS : ImageSlope cs lam) (hlam : 0 < lam) (hcs : 0 < cs) {c d C₁ : ℝ}
    {w : ℝ → YangMills.TorusTwoD.Weights}
    (hw : ∀ β, 0 ≤ β → 0 < YangMills.HeatDescent.cOf (w β) ∧ YangMills.HeatDescent.HeatShaped (w β))
    (hcd : ∀ β, 0 ≤ β → (1 + kappa cs lam * cs) / (kappa cs lam * YangMills.HeatDescent.cOf (w β)) ≤ c * β + d)
    (hC₁ : 0 ≤ C₁)
    (hB : YangMills.HierarchicalDoor.ModelBound
      (YangMills.HeatDescent.heatFlow (Rcap (ofHeat hF (tiltLogSlope_of_image hP hS)))) w c d C₁)
    (hL : YangMills.MixingExponent.MixingLengthAt YangMills.TwoComponent.gauge₂
      (YangMills.HierarchicalDoor.mixScale c d (Real.exp (-(cs / 4 * 3))))) :
    YangMills.ConnectedStart.JointExistenceWithGapAt YangMills.TwoComponent.gauge₂ :=
  jointExistenceWithGapAt₂_of_tiltSlope hF (tiltLogSlope_of_image hP hS) hlam hcs hw hcd hC₁ hB hL

end YangMills.HeatJacobi
