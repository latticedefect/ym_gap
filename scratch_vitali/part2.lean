import YMGap.CompressionDoor
import YMGap.TorusExtension
import YMGap.VortexBlock
import YM.EveryPhase.Vitali

set_option autoImplicit false

noncomputable section

namespace YangMills.VitaliTest

open MeasureTheory Filter Complex Set
open YM YM.Lattice YangMills.TorusLattice

variable {G : Gauge} {x : YangMills.Axis → Side}

lemma continuous_xenergy : Continuous (xenergy (G := G) (x := x)) := by
  unfold xenergy xface; fun_prop

lemma abs_xenergy_le (U : XConfig G x) :
    |xenergy U| ≤ 2 * (Fintype.card (XSite x × AxPair) : ℝ) := by
  have h0 : 0 ≤ xenergy U := Finset.sum_nonneg fun f _ => (G.price_range (xface U f)).1
  rw [abs_of_nonneg h0]
  unfold xenergy
  calc ∑ f : XSite x × AxPair, G.price (xface U f) ≤ ∑ _f : XSite x × AxPair, (2 : ℝ) :=
        Finset.sum_le_sum fun f _ => (G.price_range (xface U f)).2
    _ = 2 * (Fintype.card (XSite x × AxPair) : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- **The partition function at a complex coupling**: `Z(z) = ∫ e^{−z E}` over the Haar product. -/
def Zc (G : Gauge) (x : YangMills.Axis → Side) (z : ℂ) : ℂ :=
  ∫ U, Complex.exp (-(z * (xenergy U : ℂ))) ∂(xprior G x)

lemma Zc_ofReal (β : ℝ) : Zc G x β = (boxZ G x β : ℂ) := by
  unfold Zc boxZ xbare
  rw [← integral_complex_ofReal]
  congr 1
  funext U
  rw [Complex.ofReal_exp]
  push_cast
  ring_nf

/-- **The complex partition function is entire.** -/
theorem differentiable_Zc : Differentiable ℂ (Zc G x) := by
  set E : XConfig G x → ℝ := xenergy with hE
  set B := 2 * (Fintype.card (XSite x × AxPair) : ℝ) with hB
  have hEc : Continuous E := continuous_xenergy
  have hEB : ∀ U, |E U| ≤ B := abs_xenergy_le
  have hB0 : 0 ≤ B := by positivity
  have hcont : ∀ z : ℂ, Continuous fun U : XConfig G x => Complex.exp (-(z * (E U : ℂ))) := fun z => by
    fun_prop
  have hnorm : ∀ (w : ℂ) (U : XConfig G x), ‖Complex.exp (-(w * (E U : ℂ)))‖ ≤ Real.exp (‖w‖ * B) := by
    intro w U
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.mpr ?_
    have h1 : (-(w * (E U : ℂ))).re = -(w.re * E U) := by simp
    rw [h1]
    calc -(w.re * E U) ≤ |w.re * E U| := neg_le_abs _
      _ = |w.re| * |E U| := abs_mul _ _
      _ ≤ ‖w‖ * B := mul_le_mul (Complex.abs_re_le_norm w) (hEB U) (abs_nonneg _) (norm_nonneg _)
  intro z₀
  have hint : ∀ z : ℂ, Integrable (fun U : XConfig G x => Complex.exp (-(z * (E U : ℂ)))) (xprior G x) :=
    fun z => Integrable.of_bound (hcont z).aestronglyMeasurable (Real.exp (‖z‖ * B))
      (ae_of_all _ fun U => hnorm z U)
  have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := xprior G x)
    (F := fun z U => Complex.exp (-(z * (E U : ℂ))))
    (F' := fun z U => -(E U : ℂ) * Complex.exp (-(z * (E U : ℂ))))
    (x₀ := z₀) (s := Metric.ball z₀ 1) (bound := fun _ => B * Real.exp ((‖z₀‖ + 1) * B))
    (Metric.ball_mem_nhds z₀ one_pos)
    (Filter.Eventually.of_forall fun z => (hcont z).aestronglyMeasurable)
    (hint z₀) (by fun_prop : Continuous fun U : XConfig G x => -(E U : ℂ) * Complex.exp (-(z₀ * (E U : ℂ)))).aestronglyMeasurable
    ?_ (integrable_const _) ?_
  · exact hderiv.2.differentiableAt
  · refine ae_of_all _ fun U z hz => ?_
    have hz' : ‖z‖ ≤ ‖z₀‖ + 1 := by
      have h1 := Metric.mem_ball.mp hz
      rw [dist_eq_norm] at h1
      have := norm_le_norm_add_norm_sub' z z₀
      have h2 : ‖z - z₀‖ = ‖z₀ - z‖ := norm_sub_rev _ _
      linarith [norm_sub_norm_le z z₀]
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul (hEB U) ((hnorm z U).trans (Real.exp_le_exp.mpr ?_)) (norm_nonneg _) hB0
    exact mul_le_mul_of_nonneg_right hz' hB0
  · refine ae_of_all _ fun U z _ => ?_
    have h := ((hasDerivAt_id z).mul_const (E U : ℂ)).neg.cexp
    convert h using 1
    simp; ring

end YangMills.VitaliTest
