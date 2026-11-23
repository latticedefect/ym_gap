import YMGap.LogConvexGap
import YMGap.PhaseGap

set_option autoImplicit false
noncomputable section
open YM Filter Set
open scoped NNReal

namespace YangMills.WindowGapTest

variable {H : YM.Hilbert} {a : YM.Axis} (S : YM.OS.Semigroup H a)

/-- The semigroup on the real structure, extended by `t ↦ E (max t 0)`. -/
def realT (t : ℝ) : H →L[ℝ] H := (S.E (Real.toNNReal t)).restrictScalars ℝ

lemma realT_zero : realT S 0 = ContinuousLinearMap.id ℝ H := by
  ext v; simp [realT, S.eZero]

lemma realT_add (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) : realT S (s + t) = (realT S s).comp (realT S t) := by
  ext v
  simp [realT, Real.toNNReal_add hs ht, S.time]

lemma realT_self (t : ℝ) (x y : H) (_ht : 0 ≤ t) :
    @inner ℝ H (InnerProductSpace.complexToReal.toInner) (realT S t x) y =
      @inner ℝ H (InnerProductSpace.complexToReal.toInner) x (realT S t y) := by
  letI : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
  rw [real_inner_eq_re_inner ℂ, real_inner_eq_re_inner ℂ]
  simp only [realT, ContinuousLinearMap.coe_restrictScalars']
  rw [S.swing]

end YangMills.WindowGapTest
