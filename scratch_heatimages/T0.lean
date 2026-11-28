import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.SmoothSeries

open Real

example : (1:ℝ) + 1 = 2 := by norm_num
#check @hasDerivAt_tsum_of_isPreconnected
#check @tsum_of_nat_of_neg_add_one
#check @Real.pow_div_factorial_le_exp
#check @integral_tsum
#check @Complex.ofReal_tsum
#check @MonotoneOn.union_right
