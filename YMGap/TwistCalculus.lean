import YMGap.CornerTwist

/-!
# The derivatives of the partition function in the corner twists (2026-11-17)

Tom, 2026-11-17: "Yes, the derivatives" (after `CornerTwist.lean`: the exact identity is there; their mixed Ward
identity is a derivative of it).

## Where this stands against theirs

In `openai-math/lean/OAI/Probability/ClassicalON/` the energy is linear in the operator on each bond, so along
`exp(t A)` it is a power series with coefficients `energy (A^k)`, and the derivatives of the partition function are
averages of polynomials in them (`firstWeight`, `fourthWeight`, `fourthResponse_integral`). With the exact
identity, every derivative vanishes along the gradient about one axis (`Z_gradient_line`,
`fourthResponse_axisGradient`). Here the same is written for the lattice law, to second order.

## What is here

**1. A family of partition functions that does not change** (`ward_of_const`). For energies `E_t` on any finite
measure space with two derivatives in `t`, bounded and measurable: if `∫ exp(−β E_t)` does not depend on `t`, then

* `∫ E′ · exp(−β E) = 0`: the first Ward identity (the mean of the first derivative of the energy vanishes);
* `∫ (E″ − β E′²) · exp(−β E) = 0`: the second (the mean second derivative of the energy is `β` times the mean
  square of the first).

**2. A plaquette with exponential twists at its corners** (`Pf`, `plaqM`, `plaqT`, `plaqm`, `iter`). For a matrix
`X` and real speeds `u₀, …, u₃`, the matrix `X^a e^{z u₀ X} U₁ X^b e^{z u₁ X} U₂ X^c e^{z u₂ X} U₃ X^d e^{z u₃ X} U₄`
has derivative `Σ_i u_i ·` (the same with one more `X` at the corner `i`) (`hasDerivAt_plaqM`); so has the real
part of its trace at a real parameter (`hasDerivAt_plaqm`). `iter k` is the `k`-th derivative, by recursion, and
**`hasDerivAt_iter`**: the derivative of `iter k` is `iter (k + 1)`, for every `k`. **`abs_iter_le`**,
`abs_plaqm_le`: with the exponentials and the `U_i` of norm at most one,
`|iter k| ≤ (Σ|u_i|)^k · ‖tr‖ · ‖X‖^{a+b+c+d+k}`, uniformly in the parameter.

**3. The exponential of the Lie algebra in the group, and the one-axis corner twist.** `expAt X hX s`: the element
of the group with matrix `exp(s X)`, for `X` in the Lie algebra (`GaugeGroup.generates`); `expAt_zero`,
`expAt_add`, `expAt_neg`. `axisCorners`: `exp(t u_i X)` at the corner `i`. `speeds f`: the speeds at the corners
of a plaquette that a function `f` on the links gives, `(f₁ − f₄, f₂, 0, −f₃)`, the counterpart of the gradient of
a function on the sites. **`move_axis`**: twisting the links on the left by `exp(t f X)` moves the trivial corner
twist to `axisCorners` with the speeds of `f`. `rtr_axis`: its plaquette is the twisted plaquette of part 2.

**4. The energy of the one-axis twist of a pinned cell and the two Ward identities.** `axisE0`, `axisE k`: the
energy and its `k`-th derivative in `t` (`hasDerivAt_axisE0`, `hasDerivAt_axisE`, every order), bounded
(`abs_axisE0_le`, `abs_axisE_le`) and continuous in the configuration. **`ward_axis`**: for `X` in the Lie algebra,
`f` vanishing off the free links, `β ≠ 0` and a measure on the group invariant on both sides, under the law of the
pinned cell with weight `exp(−β · energy)` (the Wilson weight, `axisE0_zero`): the mean of the first derivative
of the energy along the twist vanishes, and the mean of the second derivative is `β` times the mean square of the
first. The partition function
does not change along the twist because the twist is exact (`CornerTwist.cornerZ_exact`). This is the counterpart,
to second order, of their `Z_gradient_line` and `fourthResponse_axisGradient`.

## What is not here

* The third and fourth derivatives of the partition function. The derivatives of the energy are here to every
  order (`axisE k`); `ward_of_const` stops at the second derivative of the partition function.
* Two axes. Their mixed Ward identity is the fourth derivative, in two parameters, of the exact twist
  `exp(s f A)·exp(t g B)` of the links; the corner twists of that family are products of two exponentials, and
  part 2 treats one exponential at each corner.
* The inequality on commutator forms. So the gain is not derived, and `FamilyBlockStart` is not reduced. No door
  uses this file (since: by `dag/graph.jsonl` four of its lemmas, `continuous_iter`, `norm_image`, `norm_mats_le` and
  `real_smul_eq`, are used by the door `StiffnessIteration.jointExistenceWithGap_of_iterationByGroup`).
-/

set_option autoImplicit false

noncomputable section

namespace YangMills

namespace TwistCalculus

open MeasureTheory

/-! ### 1. A family of partition functions that does not change -/

section abstract

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]

/-- **The first two Ward identities of a family of partition functions that does not change.** -/
theorem ward_of_const {β : ℝ} (hβ : β ≠ 0) (E0 E1 E2 : ℝ → Ω → ℝ)
    (hd0 : ∀ ω t, HasDerivAt (fun s => E0 s ω) (E1 t ω) t)
    (hd1 : ∀ ω t, HasDerivAt (fun s => E1 s ω) (E2 t ω) t)
    {B : ℝ} (hb0 : ∀ t ω, |E0 t ω| ≤ B) (hb1 : ∀ t ω, |E1 t ω| ≤ B) (hb2 : ∀ t ω, |E2 t ω| ≤ B)
    (hm0 : ∀ t, Measurable (E0 t)) (hm1 : ∀ t, Measurable (E1 t)) (hm2 : ∀ t, Measurable (E2 t))
    (hZ : ∀ t, ∫ ω, Real.exp (-β * E0 t ω) ∂μ = ∫ ω, Real.exp (-β * E0 0 ω) ∂μ) :
    (∫ ω, E1 0 ω * Real.exp (-β * E0 0 ω) ∂μ = 0) ∧
      (∫ ω, (E2 0 ω - β * E1 0 ω ^ 2) * Real.exp (-β * E0 0 ω) ∂μ = 0) := by
  have hB0 : ∀ t ω, |E0 t ω| ≤ |B| := fun t ω => (hb0 t ω).trans (le_abs_self B)
  have hB1 : ∀ t ω, |E1 t ω| ≤ |B| := fun t ω => (hb1 t ω).trans (le_abs_self B)
  have hB2 : ∀ t ω, |E2 t ω| ≤ |B| := fun t ω => (hb2 t ω).trans (le_abs_self B)
  -- the weight and its bound
  have hexp : ∀ t ω, Real.exp (-β * E0 t ω) ≤ Real.exp (|β| * |B|) := by
    intro t ω
    apply Real.exp_le_exp.mpr
    calc -β * E0 t ω ≤ |-β * E0 t ω| := le_abs_self _
      _ = |β| * |E0 t ω| := by rw [abs_mul, abs_neg]
      _ ≤ |β| * |B| := mul_le_mul_of_nonneg_left (hB0 t ω) (abs_nonneg β)
  have hmW0 : ∀ t, Measurable fun ω => Real.exp (-β * E0 t ω) := fun t =>
    Real.measurable_exp.comp ((hm0 t).const_mul (-β))
  have hmW1 : ∀ t, Measurable fun ω => -β * E1 t ω * Real.exp (-β * E0 t ω) := fun t =>
    ((hm1 t).const_mul (-β)).mul (hmW0 t)
  have hmW2 : ∀ t, Measurable fun ω =>
      (-β * E2 t ω + β ^ 2 * E1 t ω ^ 2) * Real.exp (-β * E0 t ω) := fun t =>
    (((hm2 t).const_mul (-β)).add (((hm1 t).pow_const 2).const_mul (β ^ 2))).mul (hmW0 t)
  -- pointwise derivatives
  have hdW0 : ∀ ω t, HasDerivAt (fun s => Real.exp (-β * E0 s ω))
      (-β * E1 t ω * Real.exp (-β * E0 t ω)) t := by
    intro ω t
    have h := ((hd0 ω t).const_mul (-β)).exp
    convert h using 1
    ring
  have hdW1 : ∀ ω t, HasDerivAt (fun s => -β * E1 s ω * Real.exp (-β * E0 s ω))
      ((-β * E2 t ω + β ^ 2 * E1 t ω ^ 2) * Real.exp (-β * E0 t ω)) t := by
    intro ω t
    have h : HasDerivAt (fun s => -β * E1 s ω * Real.exp (-β * E0 s ω))
        (-β * E2 t ω * Real.exp (-β * E0 t ω)
          + -β * E1 t ω * (-β * E1 t ω * Real.exp (-β * E0 t ω))) t :=
      ((hd1 ω t).const_mul (-β)).mul (hdW0 ω t)
    convert h using 1
    ring
  -- bounds
  have hbW1 : ∀ t ω, ‖-β * E1 t ω * Real.exp (-β * E0 t ω)‖ ≤ |β| * |B| * Real.exp (|β| * |B|) := by
    intro t ω
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hB1 t ω) (abs_nonneg β)) (hexp t ω)
      (Real.exp_pos _).le (mul_nonneg (abs_nonneg β) (abs_nonneg B))
  have hbW2 : ∀ t ω, ‖(-β * E2 t ω + β ^ 2 * E1 t ω ^ 2) * Real.exp (-β * E0 t ω)‖
      ≤ (|β| * |B| + β ^ 2 * |B| ^ 2) * Real.exp (|β| * |B|) := by
    intro t ω
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 : |-β * E2 t ω + β ^ 2 * E1 t ω ^ 2| ≤ |β| * |B| + β ^ 2 * |B| ^ 2 := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_neg]
        exact mul_le_mul_of_nonneg_left (hB2 t ω) (abs_nonneg β)
      · rw [abs_mul, abs_of_nonneg (sq_nonneg β), abs_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hB1 t ω) 2) (sq_nonneg β)
    exact mul_le_mul h1 (hexp t ω) (Real.exp_pos _).le
      (add_nonneg (mul_nonneg (abs_nonneg β) (abs_nonneg B)) (mul_nonneg (sq_nonneg β) (sq_nonneg _)))
  have hint0 : ∀ t, Integrable (fun ω => Real.exp (-β * E0 t ω)) μ := fun t =>
    Integrable.of_bound (hmW0 t).aestronglyMeasurable (Real.exp (|β| * |B|)) (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact hexp t ω)
  have hint1 : ∀ t, Integrable (fun ω => -β * E1 t ω * Real.exp (-β * E0 t ω)) μ := fun t =>
    Integrable.of_bound (hmW1 t).aestronglyMeasurable _ (ae_of_all _ (hbW1 t))
  -- differentiate under the integral, twice
  have key1 : ∀ t, HasDerivAt (fun s => ∫ ω, Real.exp (-β * E0 s ω) ∂μ)
      (∫ ω, -β * E1 t ω * Real.exp (-β * E0 t ω) ∂μ) t := fun t =>
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
      (F := fun s ω => Real.exp (-β * E0 s ω))
      (F' := fun s ω => -β * E1 s ω * Real.exp (-β * E0 s ω)) (x₀ := t) (s := Set.univ)
      (bound := fun _ => |β| * |B| * Real.exp (|β| * |B|))
      Filter.univ_mem (Filter.Eventually.of_forall fun s => (hmW0 s).aestronglyMeasurable) (hint0 t)
      (hmW1 t).aestronglyMeasurable (ae_of_all _ fun ω s _ => hbW1 s ω) (integrable_const _)
      (ae_of_all _ fun ω s _ => hdW0 ω s)).2
  have key2 : ∀ t, HasDerivAt (fun s => ∫ ω, -β * E1 s ω * Real.exp (-β * E0 s ω) ∂μ)
      (∫ ω, (-β * E2 t ω + β ^ 2 * E1 t ω ^ 2) * Real.exp (-β * E0 t ω) ∂μ) t := fun t =>
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
      (F := fun s ω => -β * E1 s ω * Real.exp (-β * E0 s ω))
      (F' := fun s ω => (-β * E2 s ω + β ^ 2 * E1 s ω ^ 2) * Real.exp (-β * E0 s ω)) (x₀ := t)
      (s := Set.univ) (bound := fun _ => (|β| * |B| + β ^ 2 * |B| ^ 2) * Real.exp (|β| * |B|))
      Filter.univ_mem (Filter.Eventually.of_forall fun s => (hmW1 s).aestronglyMeasurable) (hint1 t)
      (hmW2 t).aestronglyMeasurable (ae_of_all _ fun ω s _ => hbW2 s ω) (integrable_const _)
      (ae_of_all _ fun ω s _ => hdW1 ω s)).2
  -- a function that does not change has derivative zero
  have hZ1 : ∀ t, ∫ ω, -β * E1 t ω * Real.exp (-β * E0 t ω) ∂μ = 0 := by
    intro t
    have hc : (fun s => ∫ ω, Real.exp (-β * E0 s ω) ∂μ)
        = fun _ => ∫ ω, Real.exp (-β * E0 0 ω) ∂μ := funext hZ
    have h0 : HasDerivAt (fun s => ∫ ω, Real.exp (-β * E0 s ω) ∂μ) 0 t := by
      rw [hc]
      exact hasDerivAt_const t _
    exact (key1 t).unique h0
  have hZ2 : ∀ t, ∫ ω, (-β * E2 t ω + β ^ 2 * E1 t ω ^ 2) * Real.exp (-β * E0 t ω) ∂μ = 0 := by
    intro t
    have hc : (fun s => ∫ ω, -β * E1 s ω * Real.exp (-β * E0 s ω) ∂μ) = fun _ => (0 : ℝ) := funext hZ1
    have h0 : HasDerivAt (fun s => ∫ ω, -β * E1 s ω * Real.exp (-β * E0 s ω) ∂μ) 0 t := by
      rw [hc]
      exact hasDerivAt_const t _
    exact (key2 t).unique h0
  constructor
  · have h := hZ1 0
    have e : (fun ω => -β * E1 0 ω * Real.exp (-β * E0 0 ω))
        = fun ω => -β * (E1 0 ω * Real.exp (-β * E0 0 ω)) := by funext ω; ring
    rw [e, integral_const_mul] at h
    rcases mul_eq_zero.mp h with h' | h'
    · exact absurd (neg_eq_zero.mp h') hβ
    · exact h'
  · have h := hZ2 0
    have e : (fun ω => (-β * E2 0 ω + β ^ 2 * E1 0 ω ^ 2) * Real.exp (-β * E0 0 ω))
        = fun ω => -β * ((E2 0 ω - β * E1 0 ω ^ 2) * Real.exp (-β * E0 0 ω)) := by funext ω; ring
    rw [e, integral_const_mul] at h
    rcases mul_eq_zero.mp h with h' | h'
    · exact absurd (neg_eq_zero.mp h') hβ
    · exact h'

end abstract

/-! ### 2. A plaquette with exponential twists at its corners -/

section matrices

open scoped Matrix.Norms.L2Operator

variable {n : ℕ}

/-- The trace, as a continuous linear map. -/
def traceCLM : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap (Matrix.traceLinearMap (Fin (n + 1)) ℂ ℂ)

lemma traceCLM_apply (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) : traceCLM A = A.trace := rfl

/-- `X^a · exp(z u X)`: a corner twist along the axis `X` at speed `u`, with `a` insertions of `X`. -/
def Pf (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (u : ℝ) (a : ℕ) (z : ℂ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  X ^ a * NormedSpace.exp ((z * (u : ℂ)) • X)

lemma hasDerivAt_Pf (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (u : ℝ) (a : ℕ) (z : ℂ) :
    HasDerivAt (Pf X u a) ((u : ℂ) • Pf X u (a + 1) z) z := by
  have h1 : HasDerivAt (fun r : ℂ => NormedSpace.exp (r • X))
      (X * NormedSpace.exp ((z * (u : ℂ)) • X)) (z * (u : ℂ)) := hasDerivAt_exp_smul_const' X _
  have h2 : HasDerivAt (fun s : ℂ => s * (u : ℂ)) (u : ℂ) z := by
    simpa using (hasDerivAt_id z).mul_const (u : ℂ)
  have h3' := h1.scomp z h2
  have h3 : HasDerivAt (fun s : ℂ => NormedSpace.exp ((s * (u : ℂ)) • X))
      ((u : ℂ) • (X * NormedSpace.exp ((z * (u : ℂ)) • X))) z := h3'
  have h4 : HasDerivAt (Pf X u a)
      (X ^ a * ((u : ℂ) • (X * NormedSpace.exp ((z * (u : ℂ)) • X)))) z := h3.const_mul (X ^ a)
  refine h4.congr_deriv ?_
  unfold Pf
  rw [mul_smul_comm, ← mul_assoc, pow_succ]

/-- **The plaquette with a twist `X^• e^{z u_i X}` at each corner**, between the matrices `U 0, …, U 3`. -/
def plaqM (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (u : Fin 4 → ℝ) (U : Fin 4 → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (a b c d : ℕ) (z : ℂ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Pf X (u 0) a z * U 0 * Pf X (u 1) b z * U 1 * Pf X (u 2) c z * U 2 * Pf X (u 3) d z * U 3

/-- Its derivative: the sum over the corners of the speed times the same with one more `X` there. -/
lemma hasDerivAt_plaqM (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (u : Fin 4 → ℝ)
    (U : Fin 4 → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (a b c d : ℕ) (z : ℂ) :
    HasDerivAt (plaqM X u U a b c d)
      ((u 0 : ℂ) • plaqM X u U (a + 1) b c d z + (u 1 : ℂ) • plaqM X u U a (b + 1) c d z
        + (u 2 : ℂ) • plaqM X u U a b (c + 1) d z + (u 3 : ℂ) • plaqM X u U a b c (d + 1) z) z := by
  have h0 := hasDerivAt_Pf X (u 0) a z
  have h1 := hasDerivAt_Pf X (u 1) b z
  have h2 := hasDerivAt_Pf X (u 2) c z
  have h3 := hasDerivAt_Pf X (u 3) d z
  have h := ((((((h0.mul_const (U 0)).mul h1).mul_const (U 1)).mul h2).mul_const (U 2)).mul
    h3).mul_const (U 3)
  refine HasDerivAt.congr_deriv (f := plaqM X u U a b c d) h ?_
  simp only [plaqM, add_mul, smul_mul_assoc, mul_smul_comm, Pi.mul_apply]

/-- The trace of the twisted plaquette. -/
def plaqT (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (u : Fin 4 → ℝ) (U : Fin 4 → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (a b c d : ℕ) (z : ℂ) : ℂ := (plaqM X u U a b c d z).trace

lemma hasDerivAt_plaqT (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (u : Fin 4 → ℝ)
    (U : Fin 4 → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (a b c d : ℕ) (z : ℂ) :
    HasDerivAt (plaqT X u U a b c d)
      ((u 0 : ℂ) * plaqT X u U (a + 1) b c d z + (u 1 : ℂ) * plaqT X u U a (b + 1) c d z
        + (u 2 : ℂ) * plaqT X u U a b (c + 1) d z + (u 3 : ℂ) * plaqT X u U a b c (d + 1) z) z := by
  have h := (traceCLM (n := n)).hasFDerivAt.comp_hasDerivAt z (hasDerivAt_plaqM X u U a b c d z)
  refine HasDerivAt.congr_deriv (f := plaqT X u U a b c d) h ?_
  simp only [map_add, map_smul, traceCLM_apply, smul_eq_mul, plaqT]

/-- **The real part of the trace of the twisted plaquette**, at a real parameter. -/
def plaqm (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (u : Fin 4 → ℝ) (U : Fin 4 → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (a b c d : ℕ) (t : ℝ) : ℝ := (plaqT X u U a b c d (t : ℂ)).re

lemma hasDerivAt_plaqm (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (u : Fin 4 → ℝ)
    (U : Fin 4 → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (a b c d : ℕ) (t : ℝ) :
    HasDerivAt (plaqm X u U a b c d)
      (u 0 * plaqm X u U (a + 1) b c d t + u 1 * plaqm X u U a (b + 1) c d t
        + u 2 * plaqm X u U a b (c + 1) d t + u 3 * plaqm X u U a b c (d + 1) t) t := by
  have h := (hasDerivAt_plaqT X u U a b c d (t : ℂ)).real_of_complex
  refine HasDerivAt.congr_deriv (f := plaqm X u U a b c d) h ?_
  simp only [plaqm, Complex.add_re, Complex.re_ofReal_mul]

/-- **The derivatives of every order**, by recursion: `iter k` is the sum over the corners of the speed times
`iter (k − 1)` with one more `X` at that corner. -/
def iter (u : Fin 4 → ℝ) (m : ℕ → ℕ → ℕ → ℕ → ℝ → ℝ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℝ → ℝ
  | 0, a, b, c, d, t => m a b c d t
  | k + 1, a, b, c, d, t =>
      u 0 * iter u m k (a + 1) b c d t + u 1 * iter u m k a (b + 1) c d t
        + u 2 * iter u m k a b (c + 1) d t + u 3 * iter u m k a b c (d + 1) t

/-- **The derivative of `iter k` is `iter (k + 1)`**, for every `k`. -/
theorem hasDerivAt_iter (u : Fin 4 → ℝ) (m : ℕ → ℕ → ℕ → ℕ → ℝ → ℝ)
    (hm : ∀ a b c d t, HasDerivAt (m a b c d)
      (u 0 * m (a + 1) b c d t + u 1 * m a (b + 1) c d t
        + u 2 * m a b (c + 1) d t + u 3 * m a b c (d + 1) t) t) :
    ∀ k a b c d t, HasDerivAt (fun s => iter u m k a b c d s) (iter u m (k + 1) a b c d t) t
  | 0, a, b, c, d, t => hm a b c d t
  | k + 1, a, b, c, d, t =>
      ((((hasDerivAt_iter u m hm k (a + 1) b c d t).const_mul (u 0)).add
        ((hasDerivAt_iter u m hm k a (b + 1) c d t).const_mul (u 1))).add
        ((hasDerivAt_iter u m hm k a b (c + 1) d t).const_mul (u 2))).add
        ((hasDerivAt_iter u m hm k a b c (d + 1) t).const_mul (u 3))

/-- A uniform bound on every derivative. -/
theorem abs_iter_le (u : Fin 4 → ℝ) (m : ℕ → ℕ → ℕ → ℕ → ℝ → ℝ) {K r : ℝ} (hK : 0 ≤ K) (hr : 0 ≤ r)
    (hm : ∀ a b c d t, |m a b c d t| ≤ K * r ^ (a + b + c + d)) :
    ∀ k a b c d t, |iter u m k a b c d t| ≤ (∑ i, |u i|) ^ k * (K * r ^ (a + b + c + d + k))
  | 0, a, b, c, d, t => by simpa [iter] using hm a b c d t
  | k + 1, a, b, c, d, t => by
      have hS : (∑ i, |u i|) = |u 0| + |u 1| + |u 2| + |u 3| := Fin.sum_univ_four _
      have hS0 : 0 ≤ ∑ i, |u i| := Finset.sum_nonneg fun i _ => abs_nonneg _
      have ha := abs_iter_le u m hK hr hm k (a + 1) b c d t
      have hb := abs_iter_le u m hK hr hm k a (b + 1) c d t
      have hc := abs_iter_le u m hK hr hm k a b (c + 1) d t
      have hd := abs_iter_le u m hK hr hm k a b c (d + 1) t
      have e1 : a + 1 + b + c + d + k = a + b + c + d + (k + 1) := by omega
      have e2 : a + (b + 1) + c + d + k = a + b + c + d + (k + 1) := by omega
      have e3 : a + b + (c + 1) + d + k = a + b + c + d + (k + 1) := by omega
      have e4 : a + b + c + (d + 1) + k = a + b + c + d + (k + 1) := by omega
      rw [e1] at ha
      rw [e2] at hb
      rw [e3] at hc
      rw [e4] at hd
      obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = (∑ i, |u i|) ^ k * (K * r ^ (a + b + c + d + (k + 1))) := ⟨_, rfl⟩
      rw [← hQ] at ha hb hc hd
      have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
      show |u 0 * iter u m k (a + 1) b c d t + u 1 * iter u m k a (b + 1) c d t
          + u 2 * iter u m k a b (c + 1) d t + u 3 * iter u m k a b c (d + 1) t| ≤ _
      have h1 : |u 0 * iter u m k (a + 1) b c d t + u 1 * iter u m k a (b + 1) c d t
          + u 2 * iter u m k a b (c + 1) d t + u 3 * iter u m k a b c (d + 1) t|
          ≤ |u 0| * Q + |u 1| * Q + |u 2| * Q + |u 3| * Q := by
        refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
          ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_)
        · rw [abs_mul]; exact mul_le_mul_of_nonneg_left ha (abs_nonneg _)
        · rw [abs_mul]; exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)
        · rw [abs_mul]; exact mul_le_mul_of_nonneg_left hc (abs_nonneg _)
        · rw [abs_mul]; exact mul_le_mul_of_nonneg_left hd (abs_nonneg _)
      refine h1.trans (le_of_eq ?_)
      rw [hQ, pow_succ, hS]
      ring

/-- The real part of the trace of the twisted plaquette is bounded, uniformly in the parameter, when the
exponentials along the axis and the matrices between the corners have norm at most one. -/
lemma abs_plaqm_le (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (u : Fin 4 → ℝ) (U : Fin 4 → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hX : ∀ s : ℝ, ‖NormedSpace.exp ((s : ℂ) • X)‖ ≤ 1) (hU : ∀ i, ‖U i‖ ≤ 1) (a b c d : ℕ) (t : ℝ) :
    |plaqm X u U a b c d t| ≤ ‖traceCLM (n := n)‖ * ‖X‖ ^ (a + b + c + d) := by
  have hP : ∀ (v : ℝ) (e : ℕ), ‖Pf X v e (t : ℂ)‖ ≤ ‖X‖ ^ e := by
    intro v e
    unfold Pf
    have h1 := hX (t * v)
    rw [Complex.ofReal_mul] at h1
    calc ‖X ^ e * NormedSpace.exp (((t : ℂ) * (v : ℂ)) • X)‖
        ≤ ‖X ^ e‖ * ‖NormedSpace.exp (((t : ℂ) * (v : ℂ)) • X)‖ := norm_mul_le _ _
      _ ≤ ‖X‖ ^ e * 1 := mul_le_mul (norm_pow_le X e) h1 (norm_nonneg _) (pow_nonneg (norm_nonneg _) _)
      _ = ‖X‖ ^ e := mul_one _
  have hM : ‖plaqM X u U a b c d (t : ℂ)‖ ≤ ‖X‖ ^ (a + b + c + d) := by
    unfold plaqM
    have h := norm_mul_le_of_le (norm_mul_le_of_le (norm_mul_le_of_le (norm_mul_le_of_le
      (norm_mul_le_of_le (norm_mul_le_of_le (norm_mul_le_of_le (hP (u 0) a) (hU 0)) (hP (u 1) b)) (hU 1))
      (hP (u 2) c)) (hU 2)) (hP (u 3) d)) (hU 3)
    refine h.trans (le_of_eq ?_)
    rw [pow_add, pow_add, pow_add]
    ring
  unfold plaqm plaqT
  calc |((plaqM X u U a b c d (t : ℂ)).trace).re| ≤ ‖(plaqM X u U a b c d (t : ℂ)).trace‖ :=
        Complex.abs_re_le_norm _
    _ = ‖traceCLM (plaqM X u U a b c d (t : ℂ))‖ := rfl
    _ ≤ ‖traceCLM (n := n)‖ * ‖plaqM X u U a b c d (t : ℂ)‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖traceCLM (n := n)‖ * ‖X‖ ^ (a + b + c + d) :=
        mul_le_mul_of_nonneg_left hM (ContinuousLinearMap.opNorm_nonneg _)

end matrices

/-! ### 3. The exponential of the Lie algebra in the group, and the one-axis corner twist -/

section axis

open scoped Matrix.Norms.L2Operator
open CornerTwist PinnedStiffness

variable {g : GaugeGroup} {l : ℕ+}

/-- Real and complex multiples of a complex matrix agree. -/
lemma real_smul_eq {n : ℕ} (s : ℝ) (X : Matrix (Fin n) (Fin n) ℂ) : s • X = (s : ℂ) • X := by
  ext i j
  simp [Matrix.smul_apply]

lemma image_ext {a b : g.image} (h : a.val.val = b.val.val) : a = b := Subtype.ext (Subtype.ext h)

/-- **The exponential of an element of the Lie algebra, as an element of the group** (`GaugeGroup.generates`). -/
def expAt (X : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) (hX : X ∈ g.lieAlgebra) (s : ℝ) : g.image :=
  Classical.choose ((g.generates X).mp hX s)

lemma expAt_val (X : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) (hX : X ∈ g.lieAlgebra) (s : ℝ) :
    (expAt X hX s).val.val = NormedSpace.exp ((s : ℂ) • X) := by
  have h := Classical.choose_spec ((g.generates X).mp hX s)
  rw [← real_smul_eq]
  exact h

lemma expAt_zero (X : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) (hX : X ∈ g.lieAlgebra) :
    expAt X hX 0 = 1 := by
  apply image_ext
  rw [expAt_val]
  simp

lemma expAt_add (X : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) (hX : X ∈ g.lieAlgebra) (s s' : ℝ) :
    expAt X hX (s + s') = expAt X hX s * expAt X hX s' := by
  apply image_ext
  have e : (expAt X hX s * expAt X hX s').val.val
      = (expAt X hX s).val.val * (expAt X hX s').val.val := rfl
  rw [e, expAt_val, expAt_val, expAt_val, Complex.ofReal_add, add_smul]
  exact Matrix.exp_add_of_commute _ _ (((Commute.refl X).smul_left _).smul_right _)

lemma expAt_neg (X : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) (hX : X ∈ g.lieAlgebra) (s : ℝ) :
    expAt X hX (-s) = (expAt X hX s)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← expAt_add, neg_add_cancel, expAt_zero]

/-- The elements of the group have norm one. -/
lemma norm_image (h : g.image) : ‖h.val.val‖ = 1 :=
  CStarRing.norm_of_mem_unitary h.val.2

lemma norm_exp_le (X : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) (hX : X ∈ g.lieAlgebra) (s : ℝ) :
    ‖NormedSpace.exp ((s : ℂ) • X)‖ ≤ 1 := by
  rw [← expAt_val X hX s]
  exact (norm_image _).le

/-- **The corner twist along one axis**: `exp(t u_i X)` at the corner `i`. -/
def axisCorners (X : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) (hX : X ∈ g.lieAlgebra) (u : Fin 4 → ℝ)
    (t : ℝ) : Corners g :=
  ⟨expAt X hX (t * u 0), expAt X hX (t * u 1), expAt X hX (t * u 2), expAt X hX (t * u 3)⟩

/-- The speeds at the corners of a plaquette that a function on the links gives: the counterpart of the gradient
of a function on the sites. -/
def speeds (f : Site l × Axis → ℝ) (x : Site l) (i j : Axis) : Fin 4 → ℝ :=
  ![f (x, i) - f (x, j), f (x + Pi.single i 1, j), 0, -f (x + Pi.single j 1, i)]

/-- **The exact twist along one axis.** Twisting the links on the left by `exp(t f X)` moves the trivial corner
twist to the corner twist along `X` with the speeds of `f`. -/
lemma move_axis (X : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) (hX : X ∈ g.lieAlgebra)
    (f : Site l × Axis → ℝ) (t : ℝ) (x : Site l) (i j : Axis) :
    (Corners.one : Corners g).move (fun e => expAt X hX (t * f e)) (fun _ => 1) x i j
      = axisCorners X hX (speeds f x i j) t := by
  refine Corners.ext ?_ ?_ ?_ ?_
  · show (expAt X hX (t * f (x, j)))⁻¹ * 1 * expAt X hX (t * f (x, i))
      = expAt X hX (t * (f (x, i) - f (x, j)))
    rw [← expAt_neg, mul_one, ← expAt_add]
    congr 1
    ring
  · show (1 : g.image)⁻¹ * 1 * expAt X hX (t * f (x + Pi.single i 1, j))
      = expAt X hX (t * f (x + Pi.single i 1, j))
    rw [inv_one, one_mul, one_mul]
  · show (1 : g.image)⁻¹ * 1 * 1 = expAt X hX (t * 0)
    rw [mul_zero, expAt_zero, inv_one, one_mul, one_mul]
  · show (expAt X hX (t * f (x + Pi.single j 1, i)))⁻¹ * 1 * 1
      = expAt X hX (t * -f (x + Pi.single j 1, i))
    rw [← expAt_neg, mul_one, mul_one]
    congr 1
    ring

/-- The matrices between the corners of a plaquette. -/
def mats (W : Configuration g l) (x : Site l) (i j : Axis) :
    Fin 4 → Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ :=
  ![(W (x, i)).val.val, (W (x + Pi.single i 1, j)).val.val, ((W (x + Pi.single j 1, i))⁻¹).val.val,
    ((W (x, j))⁻¹).val.val]

lemma norm_mats_le (W : Configuration g l) (x : Site l) (i j : Axis) (k : Fin 4) :
    ‖mats W x i j k‖ ≤ 1 := by
  fin_cases k <;> exact (norm_image _).le

/-- **The corner-twisted plaquette along one axis is the twisted plaquette of section 2.** -/
lemma rtr_axis (X : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) (hX : X ∈ g.lieAlgebra) (u : Fin 4 → ℝ)
    (t : ℝ) (W : Configuration g l) (x : Site l) (i j : Axis) :
    rtr (cornerPlaquette (axisCorners X hX u t) W x i j)
      = plaqm X u (mats W x i j) 0 0 0 0 t / ((g.n + 1 : ℕ) : ℝ) := by
  have hP : ∀ v : ℝ, (expAt X hX (t * v)).val.val = Pf X v 0 (t : ℂ) := by
    intro v
    rw [expAt_val, Complex.ofReal_mul]
    unfold Pf
    rw [pow_zero, one_mul]
  have hmat : (cornerPlaquette (axisCorners X hX u t) W x i j).val.val
      = plaqM X u (mats W x i j) 0 0 0 0 (t : ℂ) := by
    have e : (cornerPlaquette (axisCorners X hX u t) W x i j).val.val
        = (expAt X hX (t * u 0)).val.val * (W (x, i)).val.val * (expAt X hX (t * u 1)).val.val
          * (W (x + Pi.single i 1, j)).val.val * (expAt X hX (t * u 2)).val.val
          * ((W (x + Pi.single j 1, i))⁻¹).val.val * (expAt X hX (t * u 3)).val.val
          * ((W (x, j))⁻¹).val.val := rfl
    rw [e, hP, hP, hP, hP]
    rfl
  unfold rtr plaqm plaqT
  rw [hmat]

/-! ### 4. The energy of the one-axis twist of a pinned cell, its derivatives, and the two Ward identities -/

variable (X : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) (f : Site l × Axis → ℝ)

/-- The `k`-th derivative in `t` of the real trace of the plaquette `p` twisted along `X` with the speeds of
`f`. -/
def plaqIter (k : ℕ) (t : ℝ) (W : Configuration g l) (p : Site l × Directions) : ℝ :=
  iter (speeds f p.1 p.2.val.1 p.2.val.2)
    (plaqm X (speeds f p.1 p.2.val.1 p.2.val.2) (mats W p.1 p.2.val.1 p.2.val.2)) k 0 0 0 0 t

/-- **The energy of the one-axis twist.** -/
def axisE0 (t : ℝ) (W : Configuration g l) : ℝ :=
  ∑ p : Site l × Directions, (1 - plaqIter X f 0 t W p / ((g.n + 1 : ℕ) : ℝ))

/-- **Its `k`-th derivative in `t`**, for `k ≥ 1`. -/
def axisE (k : ℕ) (t : ℝ) (W : Configuration g l) : ℝ :=
  -∑ p : Site l × Directions, plaqIter X f k t W p / ((g.n + 1 : ℕ) : ℝ)

lemma axisE0_eq (hX : X ∈ g.lieAlgebra) (t : ℝ) (W : Configuration g l) :
    axisE0 X f t W
      = cornerEnergy (fun p => axisCorners X hX (speeds f p.1 p.2.val.1 p.2.val.2) t) W := by
  unfold axisE0 cornerEnergy
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [rtr_axis]
  rfl

/-- At `t = 0` the energy of the twist is the Wilson energy. -/
lemma axisE0_zero (hX : X ∈ g.lieAlgebra) (W : Configuration g l) :
    axisE0 X f 0 W = wilsonEnergy W := by
  rw [axisE0_eq X f hX, ← twistEnergy_one, ← cornerEnergy_base]
  congr 1
  funext p
  unfold axisCorners Corners.base
  simp only [zero_mul, expAt_zero]

lemma hasDerivAt_plaqIter (k : ℕ) (t : ℝ) (W : Configuration g l) (p : Site l × Directions) :
    HasDerivAt (fun s => plaqIter X f k s W p) (plaqIter X f (k + 1) t W p) t :=
  hasDerivAt_iter _ _ (fun a b c d s => hasDerivAt_plaqm X _ _ a b c d s) k 0 0 0 0 t

lemma hasDerivAt_axisE0 (t : ℝ) (W : Configuration g l) :
    HasDerivAt (fun s => axisE0 X f s W) (axisE X f 1 t W) t := by
  have h := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Site l × Directions)))
    (A := fun p s => 1 - plaqIter X f 0 s W p / ((g.n + 1 : ℕ) : ℝ))
    (A' := fun p => -(plaqIter X f 1 t W p / ((g.n + 1 : ℕ) : ℝ))) (x := t)
    (fun p _ => ((hasDerivAt_plaqIter X f 0 t W p).div_const _).const_sub 1)
  refine HasDerivAt.congr_deriv (f := fun s => axisE0 X f s W) h ?_
  unfold axisE
  rw [Finset.sum_neg_distrib]

lemma hasDerivAt_axisE (k : ℕ) (t : ℝ) (W : Configuration g l) :
    HasDerivAt (fun s => axisE X f k s W) (axisE X f (k + 1) t W) t := by
  have h := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Site l × Directions)))
    (A := fun p s => plaqIter X f k s W p / ((g.n + 1 : ℕ) : ℝ))
    (A' := fun p => plaqIter X f (k + 1) t W p / ((g.n + 1 : ℕ) : ℝ)) (x := t)
    (fun p _ => (hasDerivAt_plaqIter X f k t W p).div_const _)
  exact h.neg

/-- The bound on the `k`-th derivative of one plaquette. -/
lemma abs_plaqIter_le (hX : X ∈ g.lieAlgebra) (k : ℕ) (t : ℝ) (W : Configuration g l)
    (p : Site l × Directions) :
    |plaqIter X f k t W p|
      ≤ (∑ i, |speeds f p.1 p.2.val.1 p.2.val.2 i|) ^ k * (‖traceCLM (n := g.n)‖ * ‖X‖ ^ k) := by
  have h := abs_iter_le (speeds f p.1 p.2.val.1 p.2.val.2)
    (plaqm X (speeds f p.1 p.2.val.1 p.2.val.2) (mats W p.1 p.2.val.1 p.2.val.2))
    (K := ‖traceCLM (n := g.n)‖) (r := ‖X‖) (ContinuousLinearMap.opNorm_nonneg _) (norm_nonneg _)
    (fun a b c d s => abs_plaqm_le X _ _ (norm_exp_le X hX) (norm_mats_le W _ _ _) a b c d s)
    k 0 0 0 0 t
  unfold plaqIter
  simpa using h

/-- The bound used for the energy and its first two derivatives. -/
def axisBound : ℝ :=
  (Fintype.card (Site l × Directions) : ℝ)
    + ∑ p : Site l × Directions, ∑ k ∈ Finset.range 3,
        (∑ i, |speeds f p.1 p.2.val.1 p.2.val.2 i|) ^ k * (‖traceCLM (n := g.n)‖ * ‖X‖ ^ k)

lemma abs_div_card_le (y : ℝ) : |y / ((g.n + 1 : ℕ) : ℝ)| ≤ |y| := by
  have hN : (1 : ℝ) ≤ ((g.n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
  rw [abs_div, abs_of_pos (lt_of_lt_of_le one_pos hN)]
  exact div_le_self (abs_nonneg _) hN

lemma term_le_axisBound (hX : X ∈ g.lieAlgebra) {k : ℕ} (hk : k < 3) (t : ℝ) (W : Configuration g l) :
    ∑ p : Site l × Directions, |plaqIter X f k t W p / ((g.n + 1 : ℕ) : ℝ)|
      ≤ ∑ p : Site l × Directions, ∑ j ∈ Finset.range 3,
          (∑ i, |speeds f p.1 p.2.val.1 p.2.val.2 i|) ^ j * (‖traceCLM (n := g.n)‖ * ‖X‖ ^ j) := by
  refine Finset.sum_le_sum fun p _ => ?_
  refine ((abs_div_card_le _).trans (abs_plaqIter_le X f hX k t W p)).trans ?_
  exact Finset.single_le_sum
    (f := fun j => (∑ i, |speeds f p.1 p.2.val.1 p.2.val.2 i|) ^ j * (‖traceCLM (n := g.n)‖ * ‖X‖ ^ j))
    (fun j _ => mul_nonneg (pow_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _) _)
      (mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) (pow_nonneg (norm_nonneg _) _)))
    (Finset.mem_range.mpr hk)

lemma abs_axisE0_le (hX : X ∈ g.lieAlgebra) (t : ℝ) (W : Configuration g l) :
    |axisE0 X f t W| ≤ axisBound (l := l) X f := by
  unfold axisE0 axisBound
  have h1 : |∑ p : Site l × Directions, (1 - plaqIter X f 0 t W p / ((g.n + 1 : ℕ) : ℝ))|
      ≤ ∑ p : Site l × Directions, ((1 : ℝ) + |plaqIter X f 0 t W p / ((g.n + 1 : ℕ) : ℝ)|) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => by
      refine (abs_sub _ _).trans ?_
      rw [abs_one])
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h1
  exact h1.trans (add_le_add (le_refl _) (term_le_axisBound X f hX (k := 0) (by norm_num) t W))

lemma abs_axisE_le (hX : X ∈ g.lieAlgebra) {k : ℕ} (hk : k < 3) (t : ℝ) (W : Configuration g l) :
    |axisE X f k t W| ≤ axisBound (l := l) X f := by
  unfold axisE axisBound
  rw [abs_neg]
  refine ((Finset.abs_sum_le_sum_abs _ _).trans (term_le_axisBound X f hX hk t W)).trans ?_
  exact le_add_of_nonneg_left (Nat.cast_nonneg _)

/-- The trace of the twisted plaquette is continuous in the configuration. -/
lemma continuous_plaqm (u : Fin 4 → ℝ) (x : Site l) (i j : Axis) (a b c d : ℕ) (t : ℝ) :
    Continuous fun W : Configuration g l => plaqm X u (mats W x i j) a b c d t := by
  have h0 : Continuous fun W : Configuration g l => (W (x, i)).val.val :=
    continuous_subtype_val.comp (continuous_subtype_val.comp (continuous_apply _))
  have h1 : Continuous fun W : Configuration g l => (W (x + Pi.single i 1, j)).val.val :=
    continuous_subtype_val.comp (continuous_subtype_val.comp (continuous_apply _))
  have h2 : Continuous fun W : Configuration g l => ((W (x + Pi.single j 1, i))⁻¹).val.val :=
    continuous_subtype_val.comp (continuous_subtype_val.comp (continuous_apply _).inv)
  have h3 : Continuous fun W : Configuration g l => ((W (x, j))⁻¹).val.val :=
    continuous_subtype_val.comp (continuous_subtype_val.comp (continuous_apply _).inv)
  have ha : Continuous fun W : Configuration g l => Pf X (u 0) a (t : ℂ) * (W (x, i)).val.val :=
    continuous_const.mul h0
  have hb : Continuous fun W : Configuration g l =>
      Pf X (u 0) a (t : ℂ) * (W (x, i)).val.val * Pf X (u 1) b (t : ℂ) := ha.mul continuous_const
  have hc : Continuous fun W : Configuration g l =>
      Pf X (u 0) a (t : ℂ) * (W (x, i)).val.val * Pf X (u 1) b (t : ℂ)
        * (W (x + Pi.single i 1, j)).val.val := hb.mul h1
  have hd : Continuous fun W : Configuration g l =>
      Pf X (u 0) a (t : ℂ) * (W (x, i)).val.val * Pf X (u 1) b (t : ℂ)
        * (W (x + Pi.single i 1, j)).val.val * Pf X (u 2) c (t : ℂ) := hc.mul continuous_const
  have he : Continuous fun W : Configuration g l =>
      Pf X (u 0) a (t : ℂ) * (W (x, i)).val.val * Pf X (u 1) b (t : ℂ)
        * (W (x + Pi.single i 1, j)).val.val * Pf X (u 2) c (t : ℂ)
        * ((W (x + Pi.single j 1, i))⁻¹).val.val := hd.mul h2
  have hf : Continuous fun W : Configuration g l =>
      Pf X (u 0) a (t : ℂ) * (W (x, i)).val.val * Pf X (u 1) b (t : ℂ)
        * (W (x + Pi.single i 1, j)).val.val * Pf X (u 2) c (t : ℂ)
        * ((W (x + Pi.single j 1, i))⁻¹).val.val * Pf X (u 3) d (t : ℂ) := he.mul continuous_const
  have hg : Continuous fun W : Configuration g l => plaqM X u (mats W x i j) a b c d (t : ℂ) :=
    hf.mul h3
  exact Complex.continuous_re.comp ((traceCLM (n := g.n)).continuous.comp hg)

lemma continuous_iter (u : Fin 4 → ℝ) (m : Configuration g l → ℕ → ℕ → ℕ → ℕ → ℝ → ℝ) (t : ℝ)
    (hm : ∀ a b c d, Continuous fun W => m W a b c d t) :
    ∀ k a b c d, Continuous fun W => iter u (m W) k a b c d t
  | 0, a, b, c, d => hm a b c d
  | k + 1, a, b, c, d =>
      (((continuous_const.mul (continuous_iter u m t hm k (a + 1) b c d)).add
        (continuous_const.mul (continuous_iter u m t hm k a (b + 1) c d))).add
        (continuous_const.mul (continuous_iter u m t hm k a b (c + 1) d))).add
        (continuous_const.mul (continuous_iter u m t hm k a b c (d + 1)))

lemma continuous_plaqIter (k : ℕ) (t : ℝ) (p : Site l × Directions) :
    Continuous fun W : Configuration g l => plaqIter X f k t W p :=
  continuous_iter _ (fun W => plaqm X _ (mats W p.1 p.2.val.1 p.2.val.2)) t
    (fun a b c d => continuous_plaqm X _ _ _ _ a b c d t) k 0 0 0 0

lemma continuous_axisE0 (t : ℝ) : Continuous fun W : Configuration g l => axisE0 X f t W :=
  continuous_finsetSum _ fun p _ => continuous_const.sub ((continuous_plaqIter X f 0 t p).div_const _)

lemma continuous_axisE (k : ℕ) (t : ℝ) : Continuous fun W : Configuration g l => axisE X f k t W :=
  (continuous_finsetSum _ fun p _ => (continuous_plaqIter X f k t p).div_const _).neg

/-- **The two Ward identities of the one-axis twist of a pinned cell.** For `X` in the Lie algebra, `f` a
function on the links that vanishes off the free links, `β ≠ 0`, and a measure on the group invariant on both
sides: under the law of the pinned cell with weight `exp(−β · energy)`,

* the mean of the first derivative of the energy along the twist vanishes;
* the mean of the second derivative is `β` times the mean square of the first.

The counterpart, to second order, of their `Z_gradient_line` and `fourthResponse_axisGradient`. -/
theorem ward_axis (Λ : Set (Site l × Axis)) [DecidablePred (· ∈ Λ)] {β : ℝ} (hβ : β ≠ 0)
    (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsMulLeftInvariant]
    [haar.IsMulRightInvariant] (hX : X ∈ g.lieAlgebra) (hf : ∀ e, e ∉ Λ → f e = 0)
    (V : Configuration g l) :
    (∫ W, axisE X f 1 0 W * Real.exp (-β * axisE0 X f 0 W) ∂pinnedLaw Λ haar V = 0) ∧
      (∫ W, (axisE X f 2 0 W - β * axisE X f 1 0 W ^ 2) * Real.exp (-β * axisE0 X f 0 W)
        ∂pinnedLaw Λ haar V = 0) := by
  refine ward_of_const (pinnedLaw Λ haar V) hβ (fun t W => axisE0 X f t W) (fun t W => axisE X f 1 t W)
    (fun t W => axisE X f 2 t W) (fun W t => hasDerivAt_axisE0 X f t W)
    (fun W t => hasDerivAt_axisE X f 1 t W) (B := axisBound (l := l) X f)
    (fun t W => abs_axisE0_le X f hX t W) (fun t W => abs_axisE_le X f hX (by norm_num) t W)
    (fun t W => abs_axisE_le X f hX (by norm_num) t W)
    (fun t => (continuous_axisE0 X f t).measurable) (fun t => (continuous_axisE X f 1 t).measurable)
    (fun t => (continuous_axisE X f 2 t).measurable) ?_
  -- the partition function does not change: the twist is exact
  have hconst : ∀ t, ∫ W, Real.exp (-β * axisE0 X f t W) ∂pinnedLaw Λ haar V
      = cellZ β (pinnedLaw Λ haar V) (fun _ => (1 : g.image)) := by
    intro t
    have hγ : ∀ e, e ∉ Λ → expAt X hX (t * f e) = 1 := fun e he => by
      rw [hf e he, mul_zero, expAt_zero]
    have h := cornerZ_exact Λ β haar (γ := fun e => expAt X hX (t * f e)) (δ := fun _ => 1) hγ
      (fun _ _ => rfl) V
    rw [← h]
    unfold cornerZ
    refine integral_congr_ae (ae_of_all _ fun W => ?_)
    show Real.exp (-β * axisE0 X f t W) = Real.exp (-β * cornerEnergy
      (fun p => (Corners.one : Corners g).move (fun e => expAt X hX (t * f e)) (fun _ => 1)
        p.1 p.2.val.1 p.2.val.2) W)
    rw [axisE0_eq X f hX]
    congr 3
    funext p
    rw [move_axis]
  intro t
  rw [hconst t, hconst 0]

end axis

end TwistCalculus

end YangMills
