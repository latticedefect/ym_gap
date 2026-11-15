import YM.Paley.Half

/-!
# The support lemma of the submission, with a gap (2026-11-15)

The submission's `YM.Paley.supports` (`YM/Paley/Half.lean`, copied unchanged) is the Paley–Wiener step behind its
spectrum condition: if `F(p) = ∫ e^{i x(y) p} dμ(y)` on the real line and `F` is bounded and holomorphic on the upper
half-plane, then `μ` lives on `{x ≥ 0}`.

Applied to `e^{−iΔz} F(z)` and `x − Δ` it gives the statement with a gap: if in addition `F` decays like
`e^{−Δ · Im z}` on the upper half-plane, then `μ` lives on `{x ≥ Δ}`. With `x` the energy, `μ` the spectral measure
of a vector and `F` its matrix element of the time evolution continued to imaginary time, this is: exponential decay
at rate `Δ` in Euclidean time puts the spectrum above `Δ`.

This is the analytic core of `SpectralInput` (`YMGap/Reduction.lean`). It does not prove that input: what remains is
to produce, for the vectors of the reconstructed theory, the bounded holomorphic function with this decay from
`Hierarchy.TimeClustersAt` and the public fields `analytic`, `root` and `boundary`.

## What is here

* `YM.Paley.supports_above`: the support lemma with a gap.
-/

set_option autoImplicit false

noncomputable section

namespace YM.Paley

open MeasureTheory Complex

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
variable (μ : Measure X) [IsFiniteMeasure μ] (x : X → ℝ) {F : ℂ → ℂ} {C : ℝ}

/-- **The support lemma with a gap.** If `F(p) = ∫ e^{i x(y) p} dμ(y)` on the real line, `F` is continuous on the
closed upper half-plane, holomorphic inside, and `‖F z‖ ≤ C e^{−Δ · Im z}` there, then `μ` lives on `{x ≥ Δ}`. -/
theorem supports_above (Δ : ℝ) (hx : Continuous x) (hc : ContinuousOn F high)
    (hd : DifferentiableOn ℂ F loft) (hb : ∀ z ∈ high, ‖F z‖ ≤ C * Real.exp (-Δ * z.im))
    (H : ∀ p : ℝ, F p = ∫ y, Complex.exp (↑(x y * p) * I) ∂μ) :
    μ.support ⊆ {y : X | Δ ≤ x y} := by
  have hnorm : ∀ z : ℂ, ‖Complex.exp (-(Δ : ℂ) * z * I)‖ = Real.exp (Δ * z.im) := by
    intro z
    rw [Complex.norm_exp]
    congr 1
    simp
  have hair : Air (fun z => Complex.exp (-(Δ : ℂ) * z * I) * F z) C :=
    { connects := (by fun_prop : Continuous fun z : ℂ => Complex.exp (-(Δ : ℂ) * z * I)).continuousOn.mul hc
      straight :=
        (by fun_prop : Differentiable ℂ fun z : ℂ => Complex.exp (-(Δ : ℂ) * z * I)).differentiableOn.mul hd
      bounded := fun z hz => by
        rw [norm_mul, hnorm]
        calc Real.exp (Δ * z.im) * ‖F z‖
            ≤ Real.exp (Δ * z.im) * (C * Real.exp (-Δ * z.im)) :=
              mul_le_mul_of_nonneg_left (hb z hz) (Real.exp_pos _).le
          _ = C := by
              rw [mul_left_comm, ← Real.exp_add]
              simp }
  have hH : ∀ p : ℝ, Complex.exp (-(Δ : ℂ) * (p : ℂ) * I) * F p
      = ∫ y, Complex.exp (↑((x y - Δ) * p) * I) ∂μ := by
    intro p
    rw [H p, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    show Complex.exp (-(Δ : ℂ) * (p : ℂ) * I) * Complex.exp (↑(x y * p) * I)
      = Complex.exp (↑((x y - Δ) * p) * I)
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have h := supports μ (fun y => x y - Δ) (hx.sub continuous_const) hair hH
  intro y hy
  have h0 : 0 ≤ x y - Δ := h hy
  show Δ ≤ x y
  linarith

end YM.Paley
