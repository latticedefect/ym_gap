import YMGap.EuclideanGap

/-!
# The mass gap in complex time (2026-11-15)

Tom: "complex time"; "Yes, promote it".

rh-lean's `kerr_complex_time` (`intake/raw/plans_2026-11-07/kerr_complex_time/`) records: the boost
`(u, v) ↦ (e^{−κt}u, e^{κt}v)` fixes two points and, at `t = iτ`, is a rotation; the blueshift becomes a phase.
This file states the mass gap of the public specification in the same variable. It imports only
`YMGap/EuclideanGap.lean`, which is stated on the public objects.

## The function of complex time

For a state `ψ` with energy–momentum measure `μ_ψ` (their `EnergyMomentumMeasure.diagonal`), put

  `F_ψ(τ) = ∫ e^{−τ·E} dμ_ψ`,  `Re τ ≥ 0`,  `E` the energy `time p`.

On the real axis it is the Euclidean heat kernel `⟪ψ, e^{−tH}ψ⟫`; on the imaginary axis it is the real-time
evolution `⟪ψ, U(−s e₀)ψ⟫` (`W0.complexTime_imaginary`, from their `spectralRepresentation`).

## What is here

* `norm_complexLaplace_sub_le`: a finite measure with nothing at nonzero energies below `Δ` has
  `‖∫ e^{−τE} dμ − μ{0}‖ ≤ μ(univ) e^{−Δ·Re τ}` for `Re τ ≥ 0`.
* **`WightmanTheory.HasMassGap.complexTime`**: with the spectrum condition, a mass gap `Δ` gives, for every state
  and every complex time with `Re τ ≥ 0`, `‖F_ψ(τ) − μ_ψ{0}‖ ≤ μ_ψ(univ) e^{−Δ·Re τ}`. The bound does not depend on
  `Im τ`: the real part of the time contracts, the imaginary part turns a phase.
* **`WightmanTheory.W0.complexTime_imaginary`**: `F_ψ(is) = ⟪ψ, U(−s e₀)ψ⟫`.
* **`Hierarchy.diagonalDecay_of_hasMassGap`**: a mass gap gives `DiagonalDecay` of the selected phase, with
  constant `μ_ψ(univ)`, limit the vacuum weight, starting time zero. This is the converse of
  `hasMassGap_of_diagonalDecay` (`YMGap/EuclideanGap.lean`).
* **`Hierarchy.hasMassGap_iff_diagonalDecay`**: for a hierarchy with Euclidean vectors (the hierarchies of the
  submission's construction have them, `hierarchy_euclideanVectorsWith`), the mass gap `Δ` is exactly diagonal
  decay of words in the selected phase at the rate `Δ`.

## What is not here

* A proof of any decay. This file restates the gap and supplies a converse.
* Anything about the mixed state. The open statement `MixedWordDecay` (`YMGap/WordDecay.lean`,
  `YMGap/Challenge.lean`) is about the mixed correlations; the equivalence here is for the selected phase.
* The two fixed points and the sheet swap of the Kerr notes. The nearest objects in this project are the two roots
  `1` and `κ` of the gap inequality `(1 − T)(κ − T) ≥ 0` (`YMGap/SecondDifference.lean`); nothing is built on a
  swap of them here.
* The complex-time bound as a hypothesis. Decay on the real axis already gives the gap; no statement is made that a
  bound on another ray or line would.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills

open MeasureTheory Set Complex
open scoped InnerProductSpace

/-! ### The measure statement -/

lemma time_zero : time (0 : Spacetime) = 0 := by simp [time]

lemma norm_cexp_neg_mul_time (τ : ℂ) (p : Spacetime) :
    ‖Complex.exp (-τ * (time p : ℂ))‖ = Real.exp (-τ.re * time p) := by
  rw [Complex.norm_exp]
  congr 1
  simp

/-- **A measure with nothing at nonzero energies below `Δ`, in complex time.** For `Re τ ≥ 0`, its complex Laplace
transform in the energy differs from the weight at the origin by at most `μ(univ) e^{−Δ·Re τ}`. -/
theorem norm_complexLaplace_sub_le (μ : Measure Spacetime) [IsFiniteMeasure μ] {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (h : μ (energyBelow Δ) = 0) (τ : ℂ) (hτ : 0 ≤ τ.re) :
    ‖(∫ p, Complex.exp (-τ * (time p : ℂ)) ∂μ) - (μ.real {0} : ℂ)‖
      ≤ μ.real univ * Real.exp (-Δ * τ.re) := by
  -- almost every point is the origin or has energy at least `Δ`
  have hae : ∀ᵐ p ∂μ, p = 0 ∨ Δ ≤ time p := by
    have h0 : ∀ᵐ p ∂μ, p ∉ energyBelow Δ := measure_eq_zero_iff_ae_notMem.mp h
    filter_upwards [h0] with p hp
    by_cases hp0 : p = 0
    · exact Or.inl hp0
    · exact Or.inr (not_lt.mp fun hlt => hp ⟨hp0, hlt⟩)
  have hcont : Continuous fun p : Spacetime => Complex.exp (-τ * (time p : ℂ)) :=
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp continuous_time))
  have hbound : ∀ᵐ p ∂μ, ‖Complex.exp (-τ * (time p : ℂ))‖ ≤ 1 := by
    filter_upwards [hae] with p hp
    rw [norm_cexp_neg_mul_time, Real.exp_le_one_iff]
    rcases hp with rfl | hp
    · simp [time_zero]
    · nlinarith [mul_nonneg hτ (hΔ.trans hp)]
  have hint : Integrable (fun p : Spacetime => Complex.exp (-τ * (time p : ℂ))) μ :=
    Integrable.of_bound hcont.aestronglyMeasurable 1 hbound
  have hsplit : (∫ p, Complex.exp (-τ * (time p : ℂ)) ∂μ)
      = (∫ p in ({0} : Set Spacetime), Complex.exp (-τ * (time p : ℂ)) ∂μ)
        + ∫ p in ({0} : Set Spacetime)ᶜ, Complex.exp (-τ * (time p : ℂ)) ∂μ :=
    (integral_add_compl (measurableSet_singleton 0) hint).symm
  have hsing : (∫ p in ({0} : Set Spacetime), Complex.exp (-τ * (time p : ℂ)) ∂μ) = (μ.real {0} : ℂ) := by
    rw [integral_singleton]
    simp [time_zero]
  rw [hsplit, hsing, add_sub_cancel_left]
  have hC : ∀ᵐ p ∂μ.restrict ({0} : Set Spacetime)ᶜ,
      ‖Complex.exp (-τ * (time p : ℂ))‖ ≤ Real.exp (-Δ * τ.re) := by
    rw [ae_restrict_iff' (measurableSet_singleton (0 : Spacetime)).compl]
    filter_upwards [hae] with p hp hp0
    rw [norm_cexp_neg_mul_time, Real.exp_le_exp]
    rcases hp with rfl | hp
    · exact absurd rfl hp0
    · nlinarith [mul_le_mul_of_nonneg_left hp hτ]
  calc ‖∫ p in ({0} : Set Spacetime)ᶜ, Complex.exp (-τ * (time p : ℂ)) ∂μ‖
      ≤ Real.exp (-Δ * τ.re) * μ.real ({0} : Set Spacetime)ᶜ :=
        norm_setIntegral_le_of_norm_le_const_ae (measure_lt_top μ _) hC
    _ ≤ Real.exp (-Δ * τ.re) * μ.real univ :=
        mul_le_mul_of_nonneg_left (measureReal_mono (subset_univ _)) (Real.exp_pos _).le
    _ = μ.real univ * Real.exp (-Δ * τ.re) := mul_comm _ _

/-! ### The theory -/

namespace WightmanTheory

variable {H : HilbertSpace} {Labels : FieldLabels} {theory : WightmanTheory H Labels} {Δ : ℝ}

/-- **The mass gap in complex time.** With the spectrum condition, for every state `ψ` and every complex time `τ`
with `Re τ ≥ 0`, `∫ e^{−τE} dμ_ψ` is within `μ_ψ(univ) e^{−Δ·Re τ}` of the vacuum weight `μ_ψ{0}`. On the real
axis this is the Euclidean decay; the bound does not depend on `Im τ`. -/
theorem HasMassGap.complexTime (h : theory.HasMassGap Δ) (w0 : theory.W0) (ψ : H.carrier) (τ : ℂ)
    (hτ : 0 ≤ τ.re) :
    ‖(∫ p, Complex.exp (-τ * (time p : ℂ)) ∂theory.energyMomentum.diagonal ψ)
        - ((theory.energyMomentum.diagonal ψ).real {0} : ℂ)‖
      ≤ (theory.energyMomentum.diagonal ψ).real univ * Real.exp (-Δ * τ.re) :=
  norm_complexLaplace_sub_le _ h.1.le
    (theory.energyMomentum.diagonal_eq_zero (measurableSet_energyBelow Δ) (h.energy w0) ψ) τ hτ

/-- **On the imaginary axis the same function is the real-time evolution**: `∫ e^{−isE} dμ_ψ = ⟪ψ, U(−s e₀)ψ⟫`, by
the spectral representation of `W0`. Complex time `τ = t + is` joins the Euclidean heat kernel (`s = 0`) to the
unitary time translations (`t = 0`). -/
theorem W0.complexTime_imaginary (w0 : theory.W0) (ψ : H.carrier) (s : ℝ) :
    (∫ p, Complex.exp (-((s : ℂ) * Complex.I) * (time p : ℂ)) ∂theory.energyMomentum.diagonal ψ)
      = inner ℂ ψ (theory.translations.operator (EuclideanSpace.single timeAxis (-s)) ψ) := by
  rw [← w0.spectralRepresentation ψ (EuclideanSpace.single timeAxis (-s)), charFun_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  show Complex.exp (-((s : ℂ) * Complex.I) * (time p : ℂ))
    = Complex.exp (((inner ℝ p (EuclideanSpace.single timeAxis (-s)) : ℝ) : ℂ) * Complex.I)
  congr 1
  rw [EuclideanSpace.inner_single_right]
  simp only [time, conj_trivial]
  push_cast
  ring

end WightmanTheory

/-! ### Words: the gap is diagonal decay of the selected phase, in both directions -/

namespace Hierarchy

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

/-- **A mass gap gives diagonal decay of the selected phase**, the converse of `hasMassGap_of_diagonalDecay`:
the constant is the squared norm of the word's vector, the limit its vacuum weight, the starting time zero. -/
theorem diagonalDecay_of_hasMassGap {order : ℕ → ℕ} (hT : T.Properties order) {star : T.Tag → T.Tag}
    (hE : T.EuclideanVectorsWith star) {Δ : ℝ} (h : T.theory.HasMassGap Δ) : T.DiagonalDecay star Δ := by
  obtain ⟨Ψ, -, hlap, -⟩ := hE
  intro n a x hx
  refine ⟨(T.theory.energyMomentum.diagonal (Ψ n a x)).real univ, 0,
    ((T.theory.energyMomentum.diagonal (Ψ n a x)).real {0} : ℂ), fun t _ ht0 => ?_⟩
  have hc := h.complexTime hT.reconstruction.axioms.w0 (Ψ n a x) (t : ℂ) (by simpa using ht0)
  rw [← hlap n a x hx t ht0]
  have hcast : (((∫ p, Real.exp (-t * time p) ∂T.theory.energyMomentum.diagonal (Ψ n a x) : ℝ)) : ℂ)
      = ∫ p, Complex.exp (-(t : ℂ) * (time p : ℂ)) ∂T.theory.energyMomentum.diagonal (Ψ n a x) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    show ((Real.exp (-t * time p) : ℝ) : ℂ) = Complex.exp (-(t : ℂ) * (time p : ℂ))
    push_cast
    rfl
  rw [hcast]
  simpa using hc

/-- **For a hierarchy with Euclidean vectors, the mass gap is diagonal decay of the selected phase.** -/
theorem hasMassGap_iff_diagonalDecay {order : ℕ → ℕ} (hT : T.Properties order) {star : T.Tag → T.Tag}
    (hE : T.EuclideanVectorsWith star) {Δ : ℝ} (hΔ : 0 < Δ) :
    T.theory.HasMassGap Δ ↔ T.DiagonalDecay star Δ :=
  ⟨diagonalDecay_of_hasMassGap hT hE, hasMassGap_of_diagonalDecay hT hE hΔ⟩

end Hierarchy

end YangMills
