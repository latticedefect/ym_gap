import YMGap.TwistCalculus

/-!
# Two axes: the mixed derivatives of the partition function along an exact twist (2026-11-17)

Tom, 2026-11-17: "Yes, two axes" (after `TwistCalculus.lean`: one axis, to second order).

## Where this stands against theirs

In `openai-math/lean/OAI/Probability/ClassicalON/` the mixed Ward identity (`mixedResponse_ward`) is read off the
fourth derivative, in a plane of rotations, of a partition function that does not change
(`fourthResponse_plane_even`). This file writes that fourth derivative for the lattice law: the twist of the links
`exp(s f A) · exp(t h B)` along two axes `A`, `B` of the Lie algebra is exact (`CornerTwist.cornerZ_exact`), so
every mixed derivative of the partition function in `(s, t)` vanishes.

## What is here

**1. Two parameters** (`ward_two_of_const`). `E i j` the derivative of an energy `i` times in the first
parameter and `j` times in the second, bounded and measurable for `i, j ≤ 2`. If `∫ exp(−β E)` does not depend
on the two parameters, then at the origin

* `∫ (E₁₁ − β E₁₀ E₀₁) e^{−βE} = 0`;
* `∫ (∂₁² ∂₂² e^{−βE}) = 0`, the weight's fourth mixed derivative written out:
  `−β E₂₂ + β²(2E₁₁² + 2E₀₁E₂₁ + E₂₀E₀₂ + 2E₁₀E₁₂) − β³(E₂₀E₀₁² + 4E₁₀E₀₁E₁₁ + E₁₀²E₀₂) + β⁴E₁₀²E₀₁²`.

(`integral_deriv_eq_zero`: one differentiation under the integral; `exists_bound_cont`: a continuous function is
bounded on a box, which bounds every weight at once.)

**2. A plaquette with twists along two axes** (`T2`, `J`, `I`). The word
`A₀ B₀ U₀ A₁ B₁ U₁ A₂ U₂ B₂ A₃ U₃ B₃`, with `A_i = A^{a_i} e^{s u_i A}` and `B_j = B^{b_j} e^{t v_j B}`. Read from
its first `A`-twist it is the one-axis plaquette of `TwistCalculus` in `s`; read from its first `B`-twist
(`T2_cyc`, the trace is cyclic) it is the one-axis plaquette in `t`. So both derivative rules hold
(`hasDerivAt_T2_s`, `hasDerivAt_T2_t`), and `I ka kb` is the mixed derivative of every order
(`hasDerivAt_I_s`, `hasDerivAt_I_t`), bounded uniformly in both parameters (`abs_I_le`).

**3. The exact two-axis twist of a pinned cell.** `twoTwist`: `exp(s f A) · exp(t h B)` on the left of each
link. `move_two`: it moves the trivial corner twist to `twoCorners`, whose base corner is
`e^{−t h₄ B} e^{s (f₁ − f₄) A} e^{t h₁ B}`: the two axes do not commute, and the order of the three factors is
where that shows. `rtr_two`: its plaquette is the word of part 2 with speeds `speeds f` and
`speedsB h = (h₁, h₂, −h₃, −h₄)`. `twoE i j`: the energy and its mixed derivatives. **`ward_two_axis`**: for `A`,
`B` in the Lie algebra, `f`, `h` vanishing off the free links, `β ≠ 0`, a measure invariant on both sides: under
the law of the pinned cell with weight `exp(−β · energy)`, at `s = t = 0`, the mean of the mixed second derivative
of the energy is `β` times the mean of the product of the two first derivatives, and the mean of the fourth mixed
derivative of the weight vanishes.

## What is not here

* **The reorganisation.** Their `mixedResponse_ward` states the fourth-order identity as: a fourth response to
  gradients equals second responses to commutator forms. Here the identity is the derivative itself, in the
  `twoE i j`. Separating in it the response to the commutator `[A, B]` (which enters through the order of the
  factors at the corners) from the responses to `A` and `B` alone is not done.
* **The inequality** on commutator forms (`commutatorForm_bound`, `rotation_family_bound`), hence the gain.
* A lower bound on the stiffness, and the passage from a small stiffness to decorrelation and the doubling bound.
  `FamilyBlockStart` is not reduced. No door uses this file (since: by `dag/graph.jsonl` one of its lemmas,
  `continuous_mats`, is used by the door `StiffnessIteration.jointExistenceWithGap_of_iterationByGroup`).
-/

set_option autoImplicit false

noncomputable section

namespace YangMills

namespace TwoAxis

open MeasureTheory

/-! ### 1. A family of partition functions in two parameters that does not change -/

section abstract

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]

/-- A continuous function is bounded on a box. -/
lemma exists_bound_cont {k : ℕ} (P : (Fin k → ℝ) → ℝ) (hP : Continuous P) (B : ℝ) :
    ∃ C : ℝ, ∀ x : Fin k → ℝ, (∀ i, |x i| ≤ B) → |P x| ≤ C := by
  have hK : IsCompact (Set.pi Set.univ fun _ : Fin k => Set.Icc (-B) B) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hP.continuousOn
  refine ⟨C, fun x hx => ?_⟩
  have h := hC x (fun i _ => abs_le.mp (hx i))
  simpa using h

/-- **One differentiation under the integral.** If `∫ F r` does not depend on `r`, the integral of the derivative
vanishes. -/
lemma integral_deriv_eq_zero (F F' : ℝ → Ω → ℝ)
    (hd : ∀ ω r, HasDerivAt (fun r' => F r' ω) (F' r ω) r)
    (hmF : ∀ r, Measurable (F r)) (hmF' : ∀ r, Measurable (F' r))
    {C C' : ℝ} (hbF : ∀ r ω, |F r ω| ≤ C) (hbF' : ∀ r ω, |F' r ω| ≤ C')
    {c : ℝ} (hc : ∀ r, ∫ ω, F r ω ∂μ = c) : ∀ r, ∫ ω, F' r ω ∂μ = 0 := by
  intro r
  have hint : Integrable (F r) μ :=
    Integrable.of_bound (hmF r).aestronglyMeasurable C (ae_of_all _ fun ω => hbF r ω)
  have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := F) (F' := F') (x₀ := r)
    (s := Set.univ) (bound := fun _ => C') Filter.univ_mem
    (Filter.Eventually.of_forall fun s => (hmF s).aestronglyMeasurable) hint
    (hmF' r).aestronglyMeasurable (ae_of_all _ fun ω s _ => hbF' s ω) (integrable_const _)
    (ae_of_all _ fun ω s _ => hd ω s)).2
  have hfun : (fun s => ∫ ω, F s ω ∂μ) = fun _ => c := funext hc
  have h0 : HasDerivAt (fun s => ∫ ω, F s ω ∂μ) 0 r := by
    rw [hfun]
    exact hasDerivAt_const r _
  exact key.unique h0

/-- A prefactor times the weight: its derivative. -/
lemma hasDerivAt_mul_weight {q wf : ℝ → ℝ} {q' e' β r : ℝ} (hq : HasDerivAt q q' r)
    (hw : HasDerivAt wf (-β * e' * wf r) r) :
    HasDerivAt (fun x => q x * wf x) ((q' - β * e' * q r) * wf r) r := by
  have h := hq.mul hw
  refine h.congr_deriv ?_
  ring

/-- The nine derivatives `E i j`, `i, j ≤ 2`, as a vector. -/
def vec9 (E : ℕ → ℕ → ℝ → ℝ → Ω → ℝ) (s t : ℝ) (ω : Ω) : Fin 9 → ℝ :=
  ![E 0 0 s t ω, E 0 1 s t ω, E 0 2 s t ω, E 1 0 s t ω, E 1 1 s t ω, E 1 2 s t ω, E 2 0 s t ω,
    E 2 1 s t ω, E 2 2 s t ω]

/-- **The mixed Ward identities of a family of partition functions in two parameters that does not change.**
`E i j` is the derivative of the energy `i` times in the first parameter and `j` times in the second. If
`∫ exp(−β E)` does not depend on the two parameters, then at the origin

* `∫ (E₁₁ − β E₁₀ E₀₁) e^{−βE} = 0`: the mixed second derivative of the energy is `β` times the product of the two
  first derivatives, in the mean;
* the integral of the fourth mixed derivative `∂₁² ∂₂²` of the weight vanishes. -/
theorem ward_two_of_const {β : ℝ} (hβ : β ≠ 0) (E : ℕ → ℕ → ℝ → ℝ → Ω → ℝ)
    (hs : ∀ i j ω s t, HasDerivAt (fun s' => E i j s' t ω) (E (i + 1) j s t ω) s)
    (ht : ∀ i j ω s t, HasDerivAt (fun t' => E i j s t' ω) (E i (j + 1) s t ω) t)
    {B : ℝ} (hb : ∀ i j, i ≤ 2 → j ≤ 2 → ∀ s t ω, |E i j s t ω| ≤ B)
    (hm : ∀ i j, i ≤ 2 → j ≤ 2 → ∀ s t, Measurable (E i j s t))
    (hZ : ∀ s t, ∫ ω, Real.exp (-β * E 0 0 s t ω) ∂μ = ∫ ω, Real.exp (-β * E 0 0 0 0 ω) ∂μ) :
    (∫ ω, (E 1 1 0 0 ω - β * (E 1 0 0 0 ω * E 0 1 0 0 ω)) * Real.exp (-β * E 0 0 0 0 ω) ∂μ = 0) ∧
      (∫ ω, (-β * E 2 2 0 0 ω
          + β ^ 2 * (2 * E 1 1 0 0 ω ^ 2 + 2 * (E 0 1 0 0 ω * E 2 1 0 0 ω) + E 2 0 0 0 ω * E 0 2 0 0 ω
              + 2 * (E 1 0 0 0 ω * E 1 2 0 0 ω))
          - β ^ 3 * (E 2 0 0 0 ω * E 0 1 0 0 ω ^ 2 + 4 * (E 1 0 0 0 ω * E 0 1 0 0 ω * E 1 1 0 0 ω)
              + E 1 0 0 0 ω ^ 2 * E 0 2 0 0 ω)
          + β ^ 4 * (E 1 0 0 0 ω ^ 2 * E 0 1 0 0 ω ^ 2)) * Real.exp (-β * E 0 0 0 0 ω) ∂μ = 0) := by
  -- the values, bounded and measurable
  have hvec : ∀ s t ω i, |vec9 E s t ω i| ≤ |B| := by
    intro s t ω i
    fin_cases i <;> exact (hb _ _ (by norm_num) (by norm_num) s t ω).trans (le_abs_self B)
  have hvecm : ∀ s t i, Measurable fun ω => vec9 E s t ω i := by
    intro s t i
    fin_cases i <;> exact hm _ _ (by norm_num) (by norm_num) s t
  have hexp : ∀ s t ω, Real.exp (-β * E 0 0 s t ω) ≤ Real.exp (|β| * |B|) := by
    intro s t ω
    apply Real.exp_le_exp.mpr
    calc -β * E 0 0 s t ω ≤ |-β * E 0 0 s t ω| := le_abs_self _
      _ = |β| * |E 0 0 s t ω| := by rw [abs_mul, abs_neg]
      _ ≤ |β| * |B| := mul_le_mul_of_nonneg_left
          ((hb 0 0 (by norm_num) (by norm_num) s t ω).trans (le_abs_self B)) (abs_nonneg β)
  have hmw : ∀ s t, Measurable fun ω => Real.exp (-β * E 0 0 s t ω) := fun s t =>
    Real.measurable_exp.comp ((hm 0 0 (by norm_num) (by norm_num) s t).const_mul (-β))
  have bdd : ∀ P : (Fin 9 → ℝ) → ℝ, Continuous P →
      ∃ C : ℝ, ∀ s t ω, |P (vec9 E s t ω) * Real.exp (-β * E 0 0 s t ω)| ≤ C := by
    intro P hP
    obtain ⟨C, hC⟩ := exists_bound_cont P hP |B|
    refine ⟨|C| * Real.exp (|β| * |B|), fun s t ω => ?_⟩
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul ((hC _ (hvec s t ω)).trans (le_abs_self C)) (hexp s t ω) (Real.exp_pos _).le
      (abs_nonneg C)
  have meas : ∀ P : (Fin 9 → ℝ) → ℝ, Continuous P → ∀ s t,
      Measurable fun ω => P (vec9 E s t ω) * Real.exp (-β * E 0 0 s t ω) := fun P hP s t =>
    (hP.measurable.comp (measurable_pi_lambda _ (hvecm s t))).mul (hmw s t)
  -- the weight
  have hwt : ∀ ω s t, HasDerivAt (fun t' => Real.exp (-β * E 0 0 s t' ω))
      (-β * E 0 1 s t ω * Real.exp (-β * E 0 0 s t ω)) t := by
    intro ω s t
    have h := ((ht 0 0 ω s t).const_mul (-β)).exp
    refine h.congr_deriv ?_
    ring
  have hws : ∀ ω s t, HasDerivAt (fun s' => Real.exp (-β * E 0 0 s' t ω))
      (-β * E 1 0 s t ω * Real.exp (-β * E 0 0 s t ω)) s := by
    intro ω s t
    have h := ((hs 0 0 ω s t).const_mul (-β)).exp
    refine h.congr_deriv ?_
    ring
  -- the prefactors
  obtain ⟨Pt, hPt⟩ : ∃ P : (Fin 9 → ℝ) → ℝ, P = fun x => -β * x 1 := ⟨_, rfl⟩
  obtain ⟨Ptt, hPtt⟩ : ∃ P : (Fin 9 → ℝ) → ℝ, P = fun x => -β * x 2 + β ^ 2 * x 1 ^ 2 := ⟨_, rfl⟩
  obtain ⟨Pst, hPst⟩ : ∃ P : (Fin 9 → ℝ) → ℝ, P = fun x => -β * x 4 + β ^ 2 * (x 3 * x 1) := ⟨_, rfl⟩
  obtain ⟨Pstt, hPstt⟩ : ∃ P : (Fin 9 → ℝ) → ℝ, P = fun x =>
      -β * x 5 + 2 * β ^ 2 * (x 1 * x 4) + β ^ 2 * (x 3 * x 2) - β ^ 3 * (x 3 * x 1 ^ 2) := ⟨_, rfl⟩
  obtain ⟨Psstt, hPsstt⟩ : ∃ P : (Fin 9 → ℝ) → ℝ, P = fun x =>
      -β * x 8 + β ^ 2 * (2 * x 4 ^ 2 + 2 * (x 1 * x 7) + x 6 * x 2 + 2 * (x 3 * x 5))
        - β ^ 3 * (x 6 * x 1 ^ 2 + 4 * (x 3 * x 1 * x 4) + x 3 ^ 2 * x 2)
        + β ^ 4 * (x 3 ^ 2 * x 1 ^ 2) := ⟨_, rfl⟩
  have cPt : Continuous Pt := by rw [hPt]; fun_prop
  have cPtt : Continuous Ptt := by rw [hPtt]; fun_prop
  have cPst : Continuous Pst := by rw [hPst]; fun_prop
  have cPstt : Continuous Pstt := by rw [hPstt]; fun_prop
  have cPsstt : Continuous Psstt := by rw [hPsstt]; fun_prop
  -- the five derivatives of the weights
  have dT1 : ∀ ω s t, HasDerivAt (fun t' => Real.exp (-β * E 0 0 s t' ω))
      (Pt (vec9 E s t ω) * Real.exp (-β * E 0 0 s t ω)) t := by
    intro ω s t
    rw [hPt]
    exact hwt ω s t
  have dT2 : ∀ ω s t, HasDerivAt (fun t' => Pt (vec9 E s t' ω) * Real.exp (-β * E 0 0 s t' ω))
      (Ptt (vec9 E s t ω) * Real.exp (-β * E 0 0 s t ω)) t := by
    intro ω s t
    rw [hPt, hPtt]
    have hq := (ht 0 1 ω s t).const_mul (-β)
    refine (hasDerivAt_mul_weight hq (hwt ω s t)).congr_deriv ?_
    show (-β * E 0 2 s t ω - β * E 0 1 s t ω * (-β * E 0 1 s t ω)) * Real.exp (-β * E 0 0 s t ω)
      = (-β * E 0 2 s t ω + β ^ 2 * E 0 1 s t ω ^ 2) * Real.exp (-β * E 0 0 s t ω)
    ring
  have dS3 : ∀ ω s t, HasDerivAt (fun s' => Pt (vec9 E s' t ω) * Real.exp (-β * E 0 0 s' t ω))
      (Pst (vec9 E s t ω) * Real.exp (-β * E 0 0 s t ω)) s := by
    intro ω s t
    rw [hPt, hPst]
    have hq := (hs 0 1 ω s t).const_mul (-β)
    refine (hasDerivAt_mul_weight hq (hws ω s t)).congr_deriv ?_
    show (-β * E 1 1 s t ω - β * E 1 0 s t ω * (-β * E 0 1 s t ω)) * Real.exp (-β * E 0 0 s t ω)
      = (-β * E 1 1 s t ω + β ^ 2 * (E 1 0 s t ω * E 0 1 s t ω)) * Real.exp (-β * E 0 0 s t ω)
    ring
  have dS4 : ∀ ω s t, HasDerivAt (fun s' => Ptt (vec9 E s' t ω) * Real.exp (-β * E 0 0 s' t ω))
      (Pstt (vec9 E s t ω) * Real.exp (-β * E 0 0 s t ω)) s := by
    intro ω s t
    rw [hPtt, hPstt]
    have hq := ((hs 0 2 ω s t).const_mul (-β)).add (((hs 0 1 ω s t).pow 2).const_mul (β ^ 2))
    refine (hasDerivAt_mul_weight hq (hws ω s t)).congr_deriv ?_
    show (-β * E 1 2 s t ω + β ^ 2 * ((2 : ℕ) * E 0 1 s t ω ^ (2 - 1) * E 1 1 s t ω)
        - β * E 1 0 s t ω * (-β * E 0 2 s t ω + β ^ 2 * E 0 1 s t ω ^ 2))
          * Real.exp (-β * E 0 0 s t ω)
      = (-β * E 1 2 s t ω + 2 * β ^ 2 * (E 0 1 s t ω * E 1 1 s t ω) + β ^ 2 * (E 1 0 s t ω * E 0 2 s t ω)
          - β ^ 3 * (E 1 0 s t ω * E 0 1 s t ω ^ 2)) * Real.exp (-β * E 0 0 s t ω)
    push_cast
    ring
  have dS5 : ∀ ω s t, HasDerivAt (fun s' => Pstt (vec9 E s' t ω) * Real.exp (-β * E 0 0 s' t ω))
      (Psstt (vec9 E s t ω) * Real.exp (-β * E 0 0 s t ω)) s := by
    intro ω s t
    rw [hPstt, hPsstt]
    have hq := ((((hs 1 2 ω s t).const_mul (-β)).add
      (((hs 0 1 ω s t).mul (hs 1 1 ω s t)).const_mul (2 * β ^ 2))).add
      (((hs 1 0 ω s t).mul (hs 0 2 ω s t)).const_mul (β ^ 2))).sub
      (((hs 1 0 ω s t).mul ((hs 0 1 ω s t).pow 2)).const_mul (β ^ 3))
    refine (hasDerivAt_mul_weight hq (hws ω s t)).congr_deriv ?_
    show (-β * E 2 2 s t ω
          + 2 * β ^ 2 * (E 1 1 s t ω * E 1 1 s t ω + E 0 1 s t ω * E 2 1 s t ω)
          + β ^ 2 * (E 2 0 s t ω * E 0 2 s t ω + E 1 0 s t ω * E 1 2 s t ω)
          - β ^ 3 * (E 2 0 s t ω * E 0 1 s t ω ^ 2
              + E 1 0 s t ω * ((2 : ℕ) * E 0 1 s t ω ^ (2 - 1) * E 1 1 s t ω))
          - β * E 1 0 s t ω * (-β * E 1 2 s t ω + 2 * β ^ 2 * (E 0 1 s t ω * E 1 1 s t ω)
              + β ^ 2 * (E 1 0 s t ω * E 0 2 s t ω) - β ^ 3 * (E 1 0 s t ω * E 0 1 s t ω ^ 2)))
          * Real.exp (-β * E 0 0 s t ω)
      = (-β * E 2 2 s t ω
          + β ^ 2 * (2 * E 1 1 s t ω ^ 2 + 2 * (E 0 1 s t ω * E 2 1 s t ω) + E 2 0 s t ω * E 0 2 s t ω
              + 2 * (E 1 0 s t ω * E 1 2 s t ω))
          - β ^ 3 * (E 2 0 s t ω * E 0 1 s t ω ^ 2 + 4 * (E 1 0 s t ω * E 0 1 s t ω * E 1 1 s t ω)
              + E 1 0 s t ω ^ 2 * E 0 2 s t ω)
          + β ^ 4 * (E 1 0 s t ω ^ 2 * E 0 1 s t ω ^ 2)) * Real.exp (-β * E 0 0 s t ω)
    push_cast
    ring
  -- bounds and measurability of the five weights
  obtain ⟨Ct, hCt⟩ := bdd Pt cPt
  obtain ⟨Ctt, hCtt⟩ := bdd Ptt cPtt
  obtain ⟨Cst, hCst⟩ := bdd Pst cPst
  obtain ⟨Cstt, hCstt⟩ := bdd Pstt cPstt
  obtain ⟨Csstt, hCsstt⟩ := bdd Psstt cPsstt
  have hbw : ∀ s t ω, |Real.exp (-β * E 0 0 s t ω)| ≤ Real.exp (|β| * |B|) := fun s t ω => by
    rw [abs_of_pos (Real.exp_pos _)]
    exact hexp s t ω
  -- the chain
  have c1 : ∀ s t, ∫ ω, Pt (vec9 E s t ω) * Real.exp (-β * E 0 0 s t ω) ∂μ = 0 := fun s =>
    integral_deriv_eq_zero μ (fun r ω => Real.exp (-β * E 0 0 s r ω))
      (fun r ω => Pt (vec9 E s r ω) * Real.exp (-β * E 0 0 s r ω)) (fun ω r => dT1 ω s r)
      (fun r => hmw s r) (fun r => meas Pt cPt s r) (fun r ω => hbw s r ω) (fun r ω => hCt s r ω)
      (fun r => hZ s r)
  have c2 : ∀ s t, ∫ ω, Ptt (vec9 E s t ω) * Real.exp (-β * E 0 0 s t ω) ∂μ = 0 := fun s =>
    integral_deriv_eq_zero μ (fun r ω => Pt (vec9 E s r ω) * Real.exp (-β * E 0 0 s r ω))
      (fun r ω => Ptt (vec9 E s r ω) * Real.exp (-β * E 0 0 s r ω)) (fun ω r => dT2 ω s r)
      (fun r => meas Pt cPt s r) (fun r => meas Ptt cPtt s r) (fun r ω => hCt s r ω)
      (fun r ω => hCtt s r ω) (fun r => c1 s r)
  have c3 : ∀ s, ∫ ω, Pst (vec9 E s 0 ω) * Real.exp (-β * E 0 0 s 0 ω) ∂μ = 0 :=
    integral_deriv_eq_zero μ (fun r ω => Pt (vec9 E r 0 ω) * Real.exp (-β * E 0 0 r 0 ω))
      (fun r ω => Pst (vec9 E r 0 ω) * Real.exp (-β * E 0 0 r 0 ω)) (fun ω r => dS3 ω r 0)
      (fun r => meas Pt cPt r 0) (fun r => meas Pst cPst r 0) (fun r ω => hCt r 0 ω)
      (fun r ω => hCst r 0 ω) (fun r => c1 r 0)
  have c4 : ∀ s, ∫ ω, Pstt (vec9 E s 0 ω) * Real.exp (-β * E 0 0 s 0 ω) ∂μ = 0 :=
    integral_deriv_eq_zero μ (fun r ω => Ptt (vec9 E r 0 ω) * Real.exp (-β * E 0 0 r 0 ω))
      (fun r ω => Pstt (vec9 E r 0 ω) * Real.exp (-β * E 0 0 r 0 ω)) (fun ω r => dS4 ω r 0)
      (fun r => meas Ptt cPtt r 0) (fun r => meas Pstt cPstt r 0) (fun r ω => hCtt r 0 ω)
      (fun r ω => hCstt r 0 ω) (fun r => c2 r 0)
  have c5 : ∀ s, ∫ ω, Psstt (vec9 E s 0 ω) * Real.exp (-β * E 0 0 s 0 ω) ∂μ = 0 :=
    integral_deriv_eq_zero μ (fun r ω => Pstt (vec9 E r 0 ω) * Real.exp (-β * E 0 0 r 0 ω))
      (fun r ω => Psstt (vec9 E r 0 ω) * Real.exp (-β * E 0 0 r 0 ω)) (fun ω r => dS5 ω r 0)
      (fun r => meas Pstt cPstt r 0) (fun r => meas Psstt cPsstt r 0) (fun r ω => hCstt r 0 ω)
      (fun r ω => hCsstt r 0 ω) (fun r => c4 r)
  constructor
  · have h := c3 0
    rw [hPst] at h
    have e : (fun ω => (-β * vec9 E 0 0 ω 4 + β ^ 2 * (vec9 E 0 0 ω 3 * vec9 E 0 0 ω 1))
          * Real.exp (-β * E 0 0 0 0 ω))
        = fun ω => -β * ((E 1 1 0 0 ω - β * (E 1 0 0 0 ω * E 0 1 0 0 ω))
            * Real.exp (-β * E 0 0 0 0 ω)) := by
      funext ω
      show (-β * E 1 1 0 0 ω + β ^ 2 * (E 1 0 0 0 ω * E 0 1 0 0 ω)) * Real.exp (-β * E 0 0 0 0 ω) = _
      ring
    rw [e, integral_const_mul] at h
    rcases mul_eq_zero.mp h with h' | h'
    · exact absurd (neg_eq_zero.mp h') hβ
    · exact h'
  · have h := c5 0
    rw [hPsstt] at h
    exact h

end abstract

/-! ### 2. A plaquette with twists along two axes -/

section plaquette

open scoped Matrix.Norms.L2Operator
open TwistCalculus

variable {n : ℕ} (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (u v : Fin 4 → ℝ)
  (U : Fin 4 → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)

/-- The matrices between the `A`-corners, with the `B`-twists: `e^{t v B}` after the first two `A`-twists and
after the last two links. -/
def Ut (b0 b1 b2 b3 : ℕ) (t : ℝ) : Fin 4 → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  ![Pf B (v 0) b0 (t : ℂ) * U 0, Pf B (v 1) b1 (t : ℂ) * U 1, U 2 * Pf B (v 2) b2 (t : ℂ),
    U 3 * Pf B (v 3) b3 (t : ℂ)]

/-- The matrices between the `B`-corners, with the `A`-twists. -/
def Us (a0 a1 a2 a3 : ℕ) (s : ℝ) : Fin 4 → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  ![U 0 * Pf A (u 1) a1 (s : ℂ), U 1 * Pf A (u 2) a2 (s : ℂ) * U 2, Pf A (u 3) a3 (s : ℂ) * U 3,
    Pf A (u 0) a0 (s : ℂ)]

/-- **The real trace of the plaquette twisted along two axes**: the word
`A₀ B₀ U₀ A₁ B₁ U₁ A₂ U₂ B₂ A₃ U₃ B₃`, `A_i = A^{a_i} e^{s u_i A}`, `B_j = B^{b_j} e^{t v_j B}`. -/
def T2 (a0 a1 a2 a3 b0 b1 b2 b3 : ℕ) (s t : ℝ) : ℝ :=
  plaqm A u (Ut B v U b0 b1 b2 b3 t) a0 a1 a2 a3 s

/-- The same word read from its first `B`-twist: the trace is cyclic. -/
lemma T2_cyc (a0 a1 a2 a3 b0 b1 b2 b3 : ℕ) (s t : ℝ) :
    T2 A B u v U a0 a1 a2 a3 b0 b1 b2 b3 s t = plaqm B v (Us A u U a0 a1 a2 a3 s) b0 b1 b2 b3 t := by
  have e1 : plaqM A u (Ut B v U b0 b1 b2 b3 t) a0 a1 a2 a3 (s : ℂ)
      = Pf A (u 0) a0 (s : ℂ) * (Pf B (v 0) b0 (t : ℂ) * (U 0 * (Pf A (u 1) a1 (s : ℂ)
        * (Pf B (v 1) b1 (t : ℂ) * (U 1 * (Pf A (u 2) a2 (s : ℂ) * (U 2 * (Pf B (v 2) b2 (t : ℂ)
        * (Pf A (u 3) a3 (s : ℂ) * (U 3 * Pf B (v 3) b3 (t : ℂ))))))))))) := by
    show Pf A (u 0) a0 (s : ℂ) * (Pf B (v 0) b0 (t : ℂ) * U 0) * Pf A (u 1) a1 (s : ℂ)
        * (Pf B (v 1) b1 (t : ℂ) * U 1) * Pf A (u 2) a2 (s : ℂ) * (U 2 * Pf B (v 2) b2 (t : ℂ))
        * Pf A (u 3) a3 (s : ℂ) * (U 3 * Pf B (v 3) b3 (t : ℂ)) = _
    simp only [mul_assoc]
  have e2 : plaqM B v (Us A u U a0 a1 a2 a3 s) b0 b1 b2 b3 (t : ℂ)
      = (Pf B (v 0) b0 (t : ℂ) * (U 0 * (Pf A (u 1) a1 (s : ℂ)
        * (Pf B (v 1) b1 (t : ℂ) * (U 1 * (Pf A (u 2) a2 (s : ℂ) * (U 2 * (Pf B (v 2) b2 (t : ℂ)
        * (Pf A (u 3) a3 (s : ℂ) * (U 3 * Pf B (v 3) b3 (t : ℂ))))))))))) * Pf A (u 0) a0 (s : ℂ) := by
    show Pf B (v 0) b0 (t : ℂ) * (U 0 * Pf A (u 1) a1 (s : ℂ)) * Pf B (v 1) b1 (t : ℂ)
        * (U 1 * Pf A (u 2) a2 (s : ℂ) * U 2) * Pf B (v 2) b2 (t : ℂ) * (Pf A (u 3) a3 (s : ℂ) * U 3)
        * Pf B (v 3) b3 (t : ℂ) * Pf A (u 0) a0 (s : ℂ) = _
    simp only [mul_assoc]
  unfold T2 plaqm plaqT
  rw [e1, e2, Matrix.trace_mul_comm]

/-- The derivative in the first parameter. -/
lemma hasDerivAt_T2_s (a0 a1 a2 a3 b0 b1 b2 b3 : ℕ) (s t : ℝ) :
    HasDerivAt (fun s' => T2 A B u v U a0 a1 a2 a3 b0 b1 b2 b3 s' t)
      (u 0 * T2 A B u v U (a0 + 1) a1 a2 a3 b0 b1 b2 b3 s t
        + u 1 * T2 A B u v U a0 (a1 + 1) a2 a3 b0 b1 b2 b3 s t
        + u 2 * T2 A B u v U a0 a1 (a2 + 1) a3 b0 b1 b2 b3 s t
        + u 3 * T2 A B u v U a0 a1 a2 (a3 + 1) b0 b1 b2 b3 s t) s :=
  hasDerivAt_plaqm A u (Ut B v U b0 b1 b2 b3 t) a0 a1 a2 a3 s

/-- The derivative in the second parameter. -/
lemma hasDerivAt_T2_t (a0 a1 a2 a3 b0 b1 b2 b3 : ℕ) (s t : ℝ) :
    HasDerivAt (fun t' => T2 A B u v U a0 a1 a2 a3 b0 b1 b2 b3 s t')
      (v 0 * T2 A B u v U a0 a1 a2 a3 (b0 + 1) b1 b2 b3 s t
        + v 1 * T2 A B u v U a0 a1 a2 a3 b0 (b1 + 1) b2 b3 s t
        + v 2 * T2 A B u v U a0 a1 a2 a3 b0 b1 (b2 + 1) b3 s t
        + v 3 * T2 A B u v U a0 a1 a2 a3 b0 b1 b2 (b3 + 1) s t) t := by
  have hfun : (fun t' => T2 A B u v U a0 a1 a2 a3 b0 b1 b2 b3 s t')
      = fun t' => plaqm B v (Us A u U a0 a1 a2 a3 s) b0 b1 b2 b3 t' :=
    funext fun t' => T2_cyc A B u v U a0 a1 a2 a3 b0 b1 b2 b3 s t'
  rw [hfun, T2_cyc A B u v U a0 a1 a2 a3 (b0 + 1) b1 b2 b3 s t,
    T2_cyc A B u v U a0 a1 a2 a3 b0 (b1 + 1) b2 b3 s t,
    T2_cyc A B u v U a0 a1 a2 a3 b0 b1 (b2 + 1) b3 s t,
    T2_cyc A B u v U a0 a1 a2 a3 b0 b1 b2 (b3 + 1) s t]
  exact hasDerivAt_plaqm B v (Us A u U a0 a1 a2 a3 s) b0 b1 b2 b3 t

/-- The derivatives in the second parameter, of every order. -/
def J (kb a0 a1 a2 a3 b0 b1 b2 b3 : ℕ) (s t : ℝ) : ℝ :=
  iter v (fun c0 c1 c2 c3 t' => T2 A B u v U a0 a1 a2 a3 c0 c1 c2 c3 s t') kb b0 b1 b2 b3 t

/-- **The mixed derivatives of every order**: `ka` times in the first parameter, `kb` times in the second. -/
def I (ka kb a0 a1 a2 a3 b0 b1 b2 b3 : ℕ) (s t : ℝ) : ℝ :=
  iter u (fun c0 c1 c2 c3 s' => J A B u v U kb c0 c1 c2 c3 b0 b1 b2 b3 s' t) ka a0 a1 a2 a3 s

lemma J_succ (kb a0 a1 a2 a3 b0 b1 b2 b3 : ℕ) (s t : ℝ) :
    J A B u v U (kb + 1) a0 a1 a2 a3 b0 b1 b2 b3 s t
      = v 0 * J A B u v U kb a0 a1 a2 a3 (b0 + 1) b1 b2 b3 s t
        + v 1 * J A B u v U kb a0 a1 a2 a3 b0 (b1 + 1) b2 b3 s t
        + v 2 * J A B u v U kb a0 a1 a2 a3 b0 b1 (b2 + 1) b3 s t
        + v 3 * J A B u v U kb a0 a1 a2 a3 b0 b1 b2 (b3 + 1) s t := rfl

lemma hasDerivAt_J_t (kb a0 a1 a2 a3 b0 b1 b2 b3 : ℕ) (s t : ℝ) :
    HasDerivAt (fun t' => J A B u v U kb a0 a1 a2 a3 b0 b1 b2 b3 s t')
      (J A B u v U (kb + 1) a0 a1 a2 a3 b0 b1 b2 b3 s t) t :=
  hasDerivAt_iter v _ (fun c0 c1 c2 c3 t' => hasDerivAt_T2_t A B u v U a0 a1 a2 a3 c0 c1 c2 c3 s t')
    kb b0 b1 b2 b3 t

lemma hasDerivAt_J_s : ∀ (kb a0 a1 a2 a3 b0 b1 b2 b3 : ℕ) (s t : ℝ),
    HasDerivAt (fun s' => J A B u v U kb a0 a1 a2 a3 b0 b1 b2 b3 s' t)
      (u 0 * J A B u v U kb (a0 + 1) a1 a2 a3 b0 b1 b2 b3 s t
        + u 1 * J A B u v U kb a0 (a1 + 1) a2 a3 b0 b1 b2 b3 s t
        + u 2 * J A B u v U kb a0 a1 (a2 + 1) a3 b0 b1 b2 b3 s t
        + u 3 * J A B u v U kb a0 a1 a2 (a3 + 1) b0 b1 b2 b3 s t) s
  | 0, a0, a1, a2, a3, b0, b1, b2, b3, s, t => hasDerivAt_T2_s A B u v U a0 a1 a2 a3 b0 b1 b2 b3 s t
  | kb + 1, a0, a1, a2, a3, b0, b1, b2, b3, s, t => by
      have h := ((((hasDerivAt_J_s kb a0 a1 a2 a3 (b0 + 1) b1 b2 b3 s t).const_mul (v 0)).add
        ((hasDerivAt_J_s kb a0 a1 a2 a3 b0 (b1 + 1) b2 b3 s t).const_mul (v 1))).add
        ((hasDerivAt_J_s kb a0 a1 a2 a3 b0 b1 (b2 + 1) b3 s t).const_mul (v 2))).add
        ((hasDerivAt_J_s kb a0 a1 a2 a3 b0 b1 b2 (b3 + 1) s t).const_mul (v 3))
      refine HasDerivAt.congr_deriv
        (f := fun s' => J A B u v U (kb + 1) a0 a1 a2 a3 b0 b1 b2 b3 s' t) h ?_
      simp only [J_succ]
      ring

lemma hasDerivAt_I_s (ka kb a0 a1 a2 a3 b0 b1 b2 b3 : ℕ) (s t : ℝ) :
    HasDerivAt (fun s' => I A B u v U ka kb a0 a1 a2 a3 b0 b1 b2 b3 s' t)
      (I A B u v U (ka + 1) kb a0 a1 a2 a3 b0 b1 b2 b3 s t) s :=
  hasDerivAt_iter u _
    (fun c0 c1 c2 c3 s' => hasDerivAt_J_s A B u v U kb c0 c1 c2 c3 b0 b1 b2 b3 s' t) ka a0 a1 a2 a3 s

lemma hasDerivAt_I_t (kb b0 b1 b2 b3 : ℕ) (s t : ℝ) : ∀ (ka a0 a1 a2 a3 : ℕ),
    HasDerivAt (fun t' => I A B u v U ka kb a0 a1 a2 a3 b0 b1 b2 b3 s t')
      (I A B u v U ka (kb + 1) a0 a1 a2 a3 b0 b1 b2 b3 s t) t
  | 0, a0, a1, a2, a3 => hasDerivAt_J_t A B u v U kb a0 a1 a2 a3 b0 b1 b2 b3 s t
  | ka + 1, a0, a1, a2, a3 =>
      ((((hasDerivAt_I_t kb b0 b1 b2 b3 s t ka (a0 + 1) a1 a2 a3).const_mul (u 0)).add
        ((hasDerivAt_I_t kb b0 b1 b2 b3 s t ka a0 (a1 + 1) a2 a3).const_mul (u 1))).add
        ((hasDerivAt_I_t kb b0 b1 b2 b3 s t ka a0 a1 (a2 + 1) a3).const_mul (u 2))).add
        ((hasDerivAt_I_t kb b0 b1 b2 b3 s t ka a0 a1 a2 (a3 + 1)).const_mul (u 3))

/-! ### Bounds -/

lemma norm_Pf_le (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hX : ∀ s : ℝ, ‖NormedSpace.exp ((s : ℂ) • X)‖ ≤ 1) (w : ℝ) (e : ℕ) (r : ℝ) :
    ‖Pf X w e (r : ℂ)‖ ≤ ‖X‖ ^ e := by
  unfold Pf
  have h1 := hX (r * w)
  rw [Complex.ofReal_mul] at h1
  calc ‖X ^ e * NormedSpace.exp (((r : ℂ) * (w : ℂ)) • X)‖
      ≤ ‖X ^ e‖ * ‖NormedSpace.exp (((r : ℂ) * (w : ℂ)) • X)‖ := norm_mul_le _ _
    _ ≤ ‖X‖ ^ e * 1 := mul_le_mul (norm_pow_le X e) h1 (norm_nonneg _) (pow_nonneg (norm_nonneg _) _)
    _ = ‖X‖ ^ e := mul_one _

lemma abs_T2_le (hA : ∀ s : ℝ, ‖NormedSpace.exp ((s : ℂ) • A)‖ ≤ 1)
    (hB : ∀ s : ℝ, ‖NormedSpace.exp ((s : ℂ) • B)‖ ≤ 1) (hU : ∀ k, ‖U k‖ ≤ 1)
    (a0 a1 a2 a3 b0 b1 b2 b3 : ℕ) (s t : ℝ) :
    |T2 A B u v U a0 a1 a2 a3 b0 b1 b2 b3 s t|
      ≤ ‖traceCLM (n := n)‖ * ‖A‖ ^ (a0 + a1 + a2 + a3) * ‖B‖ ^ (b0 + b1 + b2 + b3) := by
  have h0 : ‖Pf B (v 0) b0 (t : ℂ) * U 0‖ ≤ ‖B‖ ^ b0 :=
    (norm_mul_le_of_le (norm_Pf_le B hB (v 0) b0 t) (hU 0)).trans (le_of_eq (mul_one _))
  have h1 : ‖Pf B (v 1) b1 (t : ℂ) * U 1‖ ≤ ‖B‖ ^ b1 :=
    (norm_mul_le_of_le (norm_Pf_le B hB (v 1) b1 t) (hU 1)).trans (le_of_eq (mul_one _))
  have h2 : ‖U 2 * Pf B (v 2) b2 (t : ℂ)‖ ≤ ‖B‖ ^ b2 :=
    (norm_mul_le_of_le (hU 2) (norm_Pf_le B hB (v 2) b2 t)).trans (le_of_eq (one_mul _))
  have h3 : ‖U 3 * Pf B (v 3) b3 (t : ℂ)‖ ≤ ‖B‖ ^ b3 :=
    (norm_mul_le_of_le (hU 3) (norm_Pf_le B hB (v 3) b3 t)).trans (le_of_eq (one_mul _))
  have hM : ‖plaqM A u (Ut B v U b0 b1 b2 b3 t) a0 a1 a2 a3 (s : ℂ)‖
      ≤ ‖A‖ ^ a0 * ‖B‖ ^ b0 * ‖A‖ ^ a1 * ‖B‖ ^ b1 * ‖A‖ ^ a2 * ‖B‖ ^ b2 * ‖A‖ ^ a3 * ‖B‖ ^ b3 := by
    show ‖Pf A (u 0) a0 (s : ℂ) * (Pf B (v 0) b0 (t : ℂ) * U 0) * Pf A (u 1) a1 (s : ℂ)
        * (Pf B (v 1) b1 (t : ℂ) * U 1) * Pf A (u 2) a2 (s : ℂ) * (U 2 * Pf B (v 2) b2 (t : ℂ))
        * Pf A (u 3) a3 (s : ℂ) * (U 3 * Pf B (v 3) b3 (t : ℂ))‖ ≤ _
    exact norm_mul_le_of_le (norm_mul_le_of_le (norm_mul_le_of_le (norm_mul_le_of_le
      (norm_mul_le_of_le (norm_mul_le_of_le (norm_mul_le_of_le (norm_Pf_le A hA (u 0) a0 s) h0)
      (norm_Pf_le A hA (u 1) a1 s)) h1) (norm_Pf_le A hA (u 2) a2 s)) h2)
      (norm_Pf_le A hA (u 3) a3 s)) h3
  unfold T2 plaqm plaqT
  calc |((plaqM A u (Ut B v U b0 b1 b2 b3 t) a0 a1 a2 a3 (s : ℂ)).trace).re|
      ≤ ‖(plaqM A u (Ut B v U b0 b1 b2 b3 t) a0 a1 a2 a3 (s : ℂ)).trace‖ := Complex.abs_re_le_norm _
    _ = ‖traceCLM (plaqM A u (Ut B v U b0 b1 b2 b3 t) a0 a1 a2 a3 (s : ℂ))‖ := rfl
    _ ≤ ‖traceCLM (n := n)‖ * ‖plaqM A u (Ut B v U b0 b1 b2 b3 t) a0 a1 a2 a3 (s : ℂ)‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖traceCLM (n := n)‖ * (‖A‖ ^ a0 * ‖B‖ ^ b0 * ‖A‖ ^ a1 * ‖B‖ ^ b1 * ‖A‖ ^ a2 * ‖B‖ ^ b2
          * ‖A‖ ^ a3 * ‖B‖ ^ b3) := mul_le_mul_of_nonneg_left hM (ContinuousLinearMap.opNorm_nonneg _)
    _ = ‖traceCLM (n := n)‖ * ‖A‖ ^ (a0 + a1 + a2 + a3) * ‖B‖ ^ (b0 + b1 + b2 + b3) := by
        rw [pow_add, pow_add, pow_add, pow_add, pow_add, pow_add]
        ring

lemma abs_J_le (hA : ∀ s : ℝ, ‖NormedSpace.exp ((s : ℂ) • A)‖ ≤ 1)
    (hB : ∀ s : ℝ, ‖NormedSpace.exp ((s : ℂ) • B)‖ ≤ 1) (hU : ∀ k, ‖U k‖ ≤ 1)
    (kb a0 a1 a2 a3 b0 b1 b2 b3 : ℕ) (s t : ℝ) :
    |J A B u v U kb a0 a1 a2 a3 b0 b1 b2 b3 s t|
      ≤ (∑ i, |v i|) ^ kb * (‖traceCLM (n := n)‖ * ‖A‖ ^ (a0 + a1 + a2 + a3)
          * ‖B‖ ^ (b0 + b1 + b2 + b3 + kb)) :=
  abs_iter_le v _ (K := ‖traceCLM (n := n)‖ * ‖A‖ ^ (a0 + a1 + a2 + a3)) (r := ‖B‖)
    (mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) (pow_nonneg (norm_nonneg _) _)) (norm_nonneg _)
    (fun c0 c1 c2 c3 t' => abs_T2_le A B u v U hA hB hU a0 a1 a2 a3 c0 c1 c2 c3 s t') kb b0 b1 b2 b3 t

lemma abs_I_le (hA : ∀ s : ℝ, ‖NormedSpace.exp ((s : ℂ) • A)‖ ≤ 1)
    (hB : ∀ s : ℝ, ‖NormedSpace.exp ((s : ℂ) • B)‖ ≤ 1) (hU : ∀ k, ‖U k‖ ≤ 1)
    (ka kb a0 a1 a2 a3 b0 b1 b2 b3 : ℕ) (s t : ℝ) :
    |I A B u v U ka kb a0 a1 a2 a3 b0 b1 b2 b3 s t|
      ≤ (∑ i, |u i|) ^ ka * ((∑ i, |v i|) ^ kb * (‖traceCLM (n := n)‖ * ‖B‖ ^ (b0 + b1 + b2 + b3 + kb))
          * ‖A‖ ^ (a0 + a1 + a2 + a3 + ka)) :=
  abs_iter_le u _ (K := (∑ i, |v i|) ^ kb * (‖traceCLM (n := n)‖ * ‖B‖ ^ (b0 + b1 + b2 + b3 + kb)))
    (r := ‖A‖)
    (mul_nonneg (pow_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _) _)
      (mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) (pow_nonneg (norm_nonneg _) _)))
    (norm_nonneg _)
    (fun c0 c1 c2 c3 s' => (abs_J_le A B u v U hA hB hU kb c0 c1 c2 c3 b0 b1 b2 b3 s' t).trans
      (le_of_eq (by ring))) ka a0 a1 a2 a3 s

/-- The twisted plaquette is continuous in whatever its matrices depend on continuously. -/
lemma continuous_plaqm_gen {α : Type*} [TopologicalSpace α]
    (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (w : Fin 4 → ℝ)
    (Um : α → Fin 4 → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hUm : ∀ k, Continuous fun x => Um x k)
    (a b c d : ℕ) (t : ℝ) : Continuous fun x => plaqm X w (Um x) a b c d t := by
  have ha : Continuous fun x => Pf X (w 0) a (t : ℂ) * Um x 0 := continuous_const.mul (hUm 0)
  have hb : Continuous fun x => Pf X (w 0) a (t : ℂ) * Um x 0 * Pf X (w 1) b (t : ℂ) :=
    ha.mul continuous_const
  have hc : Continuous fun x => Pf X (w 0) a (t : ℂ) * Um x 0 * Pf X (w 1) b (t : ℂ) * Um x 1 :=
    hb.mul (hUm 1)
  have hd : Continuous fun x =>
      Pf X (w 0) a (t : ℂ) * Um x 0 * Pf X (w 1) b (t : ℂ) * Um x 1 * Pf X (w 2) c (t : ℂ) :=
    hc.mul continuous_const
  have he : Continuous fun x =>
      Pf X (w 0) a (t : ℂ) * Um x 0 * Pf X (w 1) b (t : ℂ) * Um x 1 * Pf X (w 2) c (t : ℂ) * Um x 2 :=
    hd.mul (hUm 2)
  have hf : Continuous fun x =>
      Pf X (w 0) a (t : ℂ) * Um x 0 * Pf X (w 1) b (t : ℂ) * Um x 1 * Pf X (w 2) c (t : ℂ) * Um x 2
        * Pf X (w 3) d (t : ℂ) := he.mul continuous_const
  have hg : Continuous fun x => plaqM X w (Um x) a b c d (t : ℂ) := hf.mul (hUm 3)
  exact Complex.continuous_re.comp ((traceCLM (n := n)).continuous.comp hg)

lemma continuous_T2 {α : Type*} [TopologicalSpace α]
    (Um : α → Fin 4 → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hUm : ∀ k, Continuous fun x => Um x k)
    (a0 a1 a2 a3 b0 b1 b2 b3 : ℕ) (s t : ℝ) :
    Continuous fun x => T2 A B u v (Um x) a0 a1 a2 a3 b0 b1 b2 b3 s t := by
  refine continuous_plaqm_gen A u (fun x => Ut B v (Um x) b0 b1 b2 b3 t) (fun k => ?_) a0 a1 a2 a3 s
  fin_cases k
  · exact continuous_const.mul (hUm 0)
  · exact continuous_const.mul (hUm 1)
  · exact (hUm 2).mul continuous_const
  · exact (hUm 3).mul continuous_const

end plaquette

/-! ### 3. The exact two-axis twist of a pinned cell -/

section cell

open scoped Matrix.Norms.L2Operator
open TwistCalculus CornerTwist PinnedStiffness

variable {g : GaugeGroup} {l : ℕ+}
variable (A B : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) (f h : Site l × Axis → ℝ)

/-- The speeds of the second axis at the four `B`-places of the word: `(h₁, h₂, −h₃, −h₄)`. -/
def speedsB (h : Site l × Axis → ℝ) (x : Site l) (i j : Axis) : Fin 4 → ℝ :=
  ![h (x, i), h (x + Pi.single i 1, j), -h (x + Pi.single j 1, i), -h (x, j)]

/-- **The twist of the links along two axes**: `exp(s f A) · exp(t h B)` on the left of each link. -/
def twoTwist (hA : A ∈ g.lieAlgebra) (hB : B ∈ g.lieAlgebra) (s t : ℝ) : Site l × Axis → g.image :=
  fun e => expAt A hA (s * f e) * expAt B hB (t * h e)

/-- The corner twist that the two-axis twist of the links moves the trivial one to. -/
def twoCorners (hA : A ∈ g.lieAlgebra) (hB : B ∈ g.lieAlgebra) (s t : ℝ) (x : Site l) (i j : Axis) :
    Corners g :=
  ⟨expAt B hB (t * speedsB h x i j 3) * expAt A hA (s * speeds f x i j 0)
      * expAt B hB (t * speedsB h x i j 0),
    expAt A hA (s * speeds f x i j 1) * expAt B hB (t * speedsB h x i j 1), 1,
    expAt B hB (t * speedsB h x i j 2) * expAt A hA (s * speeds f x i j 3)⟩

lemma move_two (hA : A ∈ g.lieAlgebra) (hB : B ∈ g.lieAlgebra) (s t : ℝ) (x : Site l) (i j : Axis) :
    (Corners.one : Corners g).move (twoTwist A B f h hA hB s t) (fun _ => 1) x i j
      = twoCorners A B f h hA hB s t x i j := by
  refine Corners.ext ?_ ?_ ?_ ?_
  · show (expAt A hA (s * f (x, j)) * expAt B hB (t * h (x, j)))⁻¹ * 1
        * (expAt A hA (s * f (x, i)) * expAt B hB (t * h (x, i)))
      = expAt B hB (t * -h (x, j)) * expAt A hA (s * (f (x, i) - f (x, j)))
        * expAt B hB (t * h (x, i))
    have e1 : expAt A hA (s * (f (x, i) - f (x, j)))
        = expAt A hA (-(s * f (x, j))) * expAt A hA (s * f (x, i)) := by
      rw [← expAt_add]
      congr 1
      ring
    have e2 : expAt B hB (t * -h (x, j)) = expAt B hB (-(t * h (x, j))) := by
      congr 1
      ring
    rw [mul_inv_rev, ← expAt_neg, ← expAt_neg, mul_one, e1, e2]
    simp only [mul_assoc]
  · show (1 : g.image)⁻¹ * 1
        * (expAt A hA (s * f (x + Pi.single i 1, j)) * expAt B hB (t * h (x + Pi.single i 1, j)))
      = expAt A hA (s * f (x + Pi.single i 1, j)) * expAt B hB (t * h (x + Pi.single i 1, j))
    rw [inv_one, one_mul, one_mul]
  · show (1 : g.image)⁻¹ * 1 * 1 = 1
    rw [inv_one, one_mul, one_mul]
  · show (expAt A hA (s * f (x + Pi.single j 1, i)) * expAt B hB (t * h (x + Pi.single j 1, i)))⁻¹ * 1 * 1
      = expAt B hB (t * -h (x + Pi.single j 1, i)) * expAt A hA (s * -f (x + Pi.single j 1, i))
    have e1 : expAt B hB (t * -h (x + Pi.single j 1, i))
        = expAt B hB (-(t * h (x + Pi.single j 1, i))) := by
      congr 1
      ring
    have e2 : expAt A hA (s * -f (x + Pi.single j 1, i))
        = expAt A hA (-(s * f (x + Pi.single j 1, i))) := by
      congr 1
      ring
    rw [mul_inv_rev, ← expAt_neg, ← expAt_neg, mul_one, mul_one, e1, e2]

lemma Pf_zero (X : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) (z : ℂ) : Pf X 0 0 z = 1 := by
  unfold Pf
  simp

/-- **The corner-twisted plaquette along two axes is the two-axis word of section 2.** -/
lemma rtr_two (hA : A ∈ g.lieAlgebra) (hB : B ∈ g.lieAlgebra) (s t : ℝ) (W : Configuration g l)
    (x : Site l) (i j : Axis) :
    rtr (cornerPlaquette (twoCorners A B f h hA hB s t x i j) W x i j)
      = T2 A B (speeds f x i j) (speedsB h x i j) (mats W x i j) 0 0 0 0 0 0 0 0 s t
          / ((g.n + 1 : ℕ) : ℝ) := by
  have hPA : ∀ w : ℝ, (expAt A hA (s * w)).val.val = Pf A w 0 (s : ℂ) := by
    intro w
    rw [expAt_val, Complex.ofReal_mul]
    unfold Pf
    rw [pow_zero, one_mul]
  have hPB : ∀ w : ℝ, (expAt B hB (t * w)).val.val = Pf B w 0 (t : ℂ) := by
    intro w
    rw [expAt_val, Complex.ofReal_mul]
    unfold Pf
    rw [pow_zero, one_mul]
  have hc : (cornerPlaquette (twoCorners A B f h hA hB s t x i j) W x i j).val.val
      = Pf B (speedsB h x i j 3) 0 (t : ℂ) * (Pf A (speeds f x i j 0) 0 (s : ℂ)
        * (Pf B (speedsB h x i j 0) 0 (t : ℂ) * (mats W x i j 0 * (Pf A (speeds f x i j 1) 0 (s : ℂ)
        * (Pf B (speedsB h x i j 1) 0 (t : ℂ) * (mats W x i j 1 * (mats W x i j 2
        * (Pf B (speedsB h x i j 2) 0 (t : ℂ) * (Pf A (speeds f x i j 3) 0 (s : ℂ)
        * mats W x i j 3))))))))) := by
    have e : (cornerPlaquette (twoCorners A B f h hA hB s t x i j) W x i j).val.val
        = (expAt B hB (t * speedsB h x i j 3)).val.val * (expAt A hA (s * speeds f x i j 0)).val.val
          * (expAt B hB (t * speedsB h x i j 0)).val.val * mats W x i j 0
          * ((expAt A hA (s * speeds f x i j 1)).val.val * (expAt B hB (t * speedsB h x i j 1)).val.val)
          * mats W x i j 1 * (1 : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) * mats W x i j 2
          * ((expAt B hB (t * speedsB h x i j 2)).val.val * (expAt A hA (s * speeds f x i j 3)).val.val)
          * mats W x i j 3 := rfl
    rw [e]
    simp only [hPA, hPB, mul_one, mul_assoc]
  have hT : plaqM A (speeds f x i j) (Ut B (speedsB h x i j) (mats W x i j) 0 0 0 0 t) 0 0 0 0 (s : ℂ)
      = (Pf A (speeds f x i j 0) 0 (s : ℂ)
        * (Pf B (speedsB h x i j 0) 0 (t : ℂ) * (mats W x i j 0 * (Pf A (speeds f x i j 1) 0 (s : ℂ)
        * (Pf B (speedsB h x i j 1) 0 (t : ℂ) * (mats W x i j 1 * (mats W x i j 2
        * (Pf B (speedsB h x i j 2) 0 (t : ℂ) * (Pf A (speeds f x i j 3) 0 (s : ℂ)
        * mats W x i j 3)))))))))
        * Pf B (speedsB h x i j 3) 0 (t : ℂ) := by
    show Pf A (speeds f x i j 0) 0 (s : ℂ) * (Pf B (speedsB h x i j 0) 0 (t : ℂ) * mats W x i j 0)
        * Pf A (speeds f x i j 1) 0 (s : ℂ) * (Pf B (speedsB h x i j 1) 0 (t : ℂ) * mats W x i j 1)
        * Pf A 0 0 (s : ℂ) * (mats W x i j 2 * Pf B (speedsB h x i j 2) 0 (t : ℂ))
        * Pf A (speeds f x i j 3) 0 (s : ℂ) * (mats W x i j 3 * Pf B (speedsB h x i j 3) 0 (t : ℂ)) = _
    rw [Pf_zero]
    simp only [mul_one, mul_assoc]
  unfold rtr T2 plaqm plaqT
  rw [hc, hT, Matrix.trace_mul_comm]

/-- The mixed derivative, `ka` times in `s` and `kb` times in `t`, of the real trace of the plaquette `p`
twisted along the two axes with the speeds of `f` and `h`. -/
def plaqI (ka kb : ℕ) (s t : ℝ) (W : Configuration g l) (p : Site l × Directions) : ℝ :=
  I A B (speeds f p.1 p.2.val.1 p.2.val.2) (speedsB h p.1 p.2.val.1 p.2.val.2)
    (mats W p.1 p.2.val.1 p.2.val.2) ka kb 0 0 0 0 0 0 0 0 s t

/-- **The energy of the two-axis twist and its mixed derivatives**: `twoE i j` is the derivative `i` times in
`s` and `j` times in `t`; `twoE 0 0` is the energy. -/
def twoE (i j : ℕ) (s t : ℝ) (W : Configuration g l) : ℝ :=
  (if i = 0 ∧ j = 0 then (Fintype.card (Site l × Directions) : ℝ) else 0)
    - ∑ p : Site l × Directions, plaqI A B f h i j s t W p / ((g.n + 1 : ℕ) : ℝ)

lemma hasDerivAt_twoE_s (i j : ℕ) (s t : ℝ) (W : Configuration g l) :
    HasDerivAt (fun s' => twoE A B f h i j s' t W) (twoE A B f h (i + 1) j s t W) s := by
  have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Site l × Directions)))
    (A := fun p s' => plaqI A B f h i j s' t W p / ((g.n + 1 : ℕ) : ℝ))
    (A' := fun p => plaqI A B f h (i + 1) j s t W p / ((g.n + 1 : ℕ) : ℝ)) (x := s)
    (fun p _ => (hasDerivAt_I_s A B _ _ _ i j 0 0 0 0 0 0 0 0 s t).div_const _)
  have h2 := hsum.const_sub (if i = 0 ∧ j = 0 then (Fintype.card (Site l × Directions) : ℝ) else 0)
  refine HasDerivAt.congr_deriv (f := fun s' => twoE A B f h i j s' t W) h2 ?_
  unfold twoE
  rw [if_neg (by omega), zero_sub]

lemma hasDerivAt_twoE_t (i j : ℕ) (s t : ℝ) (W : Configuration g l) :
    HasDerivAt (fun t' => twoE A B f h i j s t' W) (twoE A B f h i (j + 1) s t W) t := by
  have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Site l × Directions)))
    (A := fun p t' => plaqI A B f h i j s t' W p / ((g.n + 1 : ℕ) : ℝ))
    (A' := fun p => plaqI A B f h i (j + 1) s t W p / ((g.n + 1 : ℕ) : ℝ)) (x := t)
    (fun p _ => (hasDerivAt_I_t A B _ _ _ j 0 0 0 0 s t i 0 0 0 0).div_const _)
  have h2 := hsum.const_sub (if i = 0 ∧ j = 0 then (Fintype.card (Site l × Directions) : ℝ) else 0)
  refine HasDerivAt.congr_deriv (f := fun t' => twoE A B f h i j s t' W) h2 ?_
  unfold twoE
  rw [if_neg (by omega), zero_sub]

/-- The bound on one mixed derivative of one plaquette. -/
def twoTerm (p : Site l × Directions) (i j : ℕ) : ℝ :=
  (∑ k, |speeds f p.1 p.2.val.1 p.2.val.2 k|) ^ i
    * ((∑ k, |speedsB h p.1 p.2.val.1 p.2.val.2 k|) ^ j * (‖traceCLM (n := g.n)‖ * ‖B‖ ^ j) * ‖A‖ ^ i)

lemma twoTerm_nonneg (p : Site l × Directions) (i j : ℕ) : 0 ≤ twoTerm A B f h p i j :=
  mul_nonneg (pow_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) _)
    (mul_nonneg (mul_nonneg (pow_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) _)
      (mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) (pow_nonneg (norm_nonneg _) _)))
      (pow_nonneg (norm_nonneg _) _))

lemma abs_plaqI_le (hA : A ∈ g.lieAlgebra) (hB : B ∈ g.lieAlgebra) (ka kb : ℕ) (s t : ℝ)
    (W : Configuration g l) (p : Site l × Directions) :
    |plaqI A B f h ka kb s t W p| ≤ twoTerm A B f h p ka kb := by
  have h' := abs_I_le A B (speeds f p.1 p.2.val.1 p.2.val.2) (speedsB h p.1 p.2.val.1 p.2.val.2)
    (mats W p.1 p.2.val.1 p.2.val.2) (norm_exp_le A hA) (norm_exp_le B hB) (norm_mats_le W _ _ _)
    ka kb 0 0 0 0 0 0 0 0 s t
  unfold plaqI twoTerm
  simpa using h'

/-- The bound used for the energy and its mixed derivatives up to order two in each parameter. -/
def twoBound : ℝ :=
  (Fintype.card (Site l × Directions) : ℝ)
    + ∑ p : Site l × Directions, ∑ q ∈ Finset.range 3 ×ˢ Finset.range 3, twoTerm A B f h p q.1 q.2

lemma abs_twoE_le (hA : A ∈ g.lieAlgebra) (hB : B ∈ g.lieAlgebra) {i j : ℕ} (hi : i ≤ 2) (hj : j ≤ 2)
    (s t : ℝ) (W : Configuration g l) : |twoE A B f h i j s t W| ≤ twoBound A B f h := by
  unfold twoE twoBound
  have h1 : |(if i = 0 ∧ j = 0 then (Fintype.card (Site l × Directions) : ℝ) else 0)|
      ≤ (Fintype.card (Site l × Directions) : ℝ) := by
    split_ifs
    · rw [abs_of_nonneg (Nat.cast_nonneg _)]
    · rw [abs_zero]
      exact Nat.cast_nonneg _
  have h2 : |∑ p : Site l × Directions, plaqI A B f h i j s t W p / ((g.n + 1 : ℕ) : ℝ)|
      ≤ ∑ p : Site l × Directions, ∑ q ∈ Finset.range 3 ×ˢ Finset.range 3,
          twoTerm A B f h p q.1 q.2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
    refine ((abs_div_card_le _).trans (abs_plaqI_le A B f h hA hB i j s t W p)).trans ?_
    exact Finset.single_le_sum (f := fun q : ℕ × ℕ => twoTerm A B f h p q.1 q.2)
      (fun q _ => twoTerm_nonneg A B f h p q.1 q.2)
      (Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩ :
        (i, j) ∈ Finset.range 3 ×ˢ Finset.range 3)
  exact (abs_sub _ _).trans (add_le_add h1 h2)

lemma continuous_mats (x : Site l) (i j : Axis) (k : Fin 4) :
    Continuous fun W : Configuration g l => mats W x i j k := by
  fin_cases k
  · exact continuous_subtype_val.comp (continuous_subtype_val.comp (continuous_apply (x, i)))
  · exact continuous_subtype_val.comp
      (continuous_subtype_val.comp (continuous_apply (x + Pi.single i 1, j)))
  · exact continuous_subtype_val.comp
      (continuous_subtype_val.comp (continuous_apply (x + Pi.single j 1, i)).inv)
  · exact continuous_subtype_val.comp (continuous_subtype_val.comp (continuous_apply (x, j)).inv)

lemma continuous_plaqI (ka kb : ℕ) (s t : ℝ) (p : Site l × Directions) :
    Continuous fun W : Configuration g l => plaqI A B f h ka kb s t W p := by
  unfold plaqI I
  refine continuous_iter _
    (fun W c0 c1 c2 c3 s' => J A B (speeds f p.1 p.2.val.1 p.2.val.2) (speedsB h p.1 p.2.val.1 p.2.val.2)
      (mats W p.1 p.2.val.1 p.2.val.2) kb c0 c1 c2 c3 0 0 0 0 s' t) s (fun c0 c1 c2 c3 => ?_) ka 0 0 0 0
  unfold J
  exact continuous_iter _
    (fun W d0 d1 d2 d3 t' => T2 A B (speeds f p.1 p.2.val.1 p.2.val.2)
      (speedsB h p.1 p.2.val.1 p.2.val.2) (mats W p.1 p.2.val.1 p.2.val.2) c0 c1 c2 c3 d0 d1 d2 d3 s t') t
    (fun d0 d1 d2 d3 => continuous_T2 A B _ _ _ (continuous_mats _ _ _) c0 c1 c2 c3 d0 d1 d2 d3 s t)
    kb 0 0 0 0

lemma continuous_twoE (i j : ℕ) (s t : ℝ) :
    Continuous fun W : Configuration g l => twoE A B f h i j s t W :=
  continuous_const.sub (continuous_finsetSum _ fun p _ => (continuous_plaqI A B f h i j s t p).div_const _)

lemma twoE_eq (hA : A ∈ g.lieAlgebra) (hB : B ∈ g.lieAlgebra) (s t : ℝ) (W : Configuration g l) :
    twoE A B f h 0 0 s t W
      = cornerEnergy (fun p => (Corners.one : Corners g).move (twoTwist A B f h hA hB s t)
          (fun _ => 1) p.1 p.2.val.1 p.2.val.2) W := by
  have hsum : ∀ p : Site l × Directions,
      rtr (cornerPlaquette ((Corners.one : Corners g).move (twoTwist A B f h hA hB s t) (fun _ => 1)
        p.1 p.2.val.1 p.2.val.2) W p.1 p.2.val.1 p.2.val.2)
        = plaqI A B f h 0 0 s t W p / ((g.n + 1 : ℕ) : ℝ) := by
    intro p
    rw [move_two, rtr_two]
    rfl
  unfold twoE cornerEnergy
  rw [if_pos ⟨rfl, rfl⟩]
  simp only [hsum]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

/-- **The mixed Ward identities of the two-axis twist of a pinned cell.** For `A`, `B` in the Lie algebra, `f`,
`h` functions on the links that vanish off the free links, `β ≠ 0`, and a measure on the group invariant on both
sides: under the law of the pinned cell with weight `exp(−β · energy)`, at `s = t = 0`,

* the mean of the mixed second derivative of the energy is `β` times the mean of the product of the two first
  derivatives;
* the mean of the fourth mixed derivative `∂_s² ∂_t²` of the weight vanishes.

The second is the fourth-order identity from which their mixed Ward identity is read off; it is stated here as the
derivative, not reorganised into second responses of commutator forms. -/
theorem ward_two_axis (Λ : Set (Site l × Axis)) [DecidablePred (· ∈ Λ)] {β : ℝ} (hβ : β ≠ 0)
    (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsMulLeftInvariant]
    [haar.IsMulRightInvariant] (hA : A ∈ g.lieAlgebra) (hB : B ∈ g.lieAlgebra)
    (hf : ∀ e, e ∉ Λ → f e = 0) (hh : ∀ e, e ∉ Λ → h e = 0) (V : Configuration g l) :
    (∫ W, (twoE A B f h 1 1 0 0 W - β * (twoE A B f h 1 0 0 0 W * twoE A B f h 0 1 0 0 W)) * Real.exp (-β * twoE A B f h 0 0 0 0 W) ∂pinnedLaw Λ haar V = 0) ∧
      (∫ W, (-β * twoE A B f h 2 2 0 0 W
          + β ^ 2 * (2 * twoE A B f h 1 1 0 0 W ^ 2 + 2 * (twoE A B f h 0 1 0 0 W * twoE A B f h 2 1 0 0 W) + twoE A B f h 2 0 0 0 W * twoE A B f h 0 2 0 0 W
              + 2 * (twoE A B f h 1 0 0 0 W * twoE A B f h 1 2 0 0 W))
          - β ^ 3 * (twoE A B f h 2 0 0 0 W * twoE A B f h 0 1 0 0 W ^ 2 + 4 * (twoE A B f h 1 0 0 0 W * twoE A B f h 0 1 0 0 W * twoE A B f h 1 1 0 0 W)
              + twoE A B f h 1 0 0 0 W ^ 2 * twoE A B f h 0 2 0 0 W)
          + β ^ 4 * (twoE A B f h 1 0 0 0 W ^ 2 * twoE A B f h 0 1 0 0 W ^ 2)) * Real.exp (-β * twoE A B f h 0 0 0 0 W) ∂pinnedLaw Λ haar V = 0) := by
  have hconst : ∀ s t, ∫ W, Real.exp (-β * twoE A B f h 0 0 s t W) ∂pinnedLaw Λ haar V
      = cellZ β (pinnedLaw Λ haar V) (fun _ => (1 : g.image)) := by
    intro s t
    have hγ : ∀ e, e ∉ Λ → twoTwist A B f h hA hB s t e = 1 := fun e he => by
      unfold twoTwist
      rw [hf e he, hh e he, mul_zero, mul_zero, expAt_zero, expAt_zero, mul_one]
    have h' := cornerZ_exact Λ β haar (γ := twoTwist A B f h hA hB s t) (δ := fun _ => 1) hγ
      (fun _ _ => rfl) V
    rw [← h']
    unfold cornerZ
    refine integral_congr_ae (ae_of_all _ fun W => ?_)
    show Real.exp (-β * twoE A B f h 0 0 s t W) = Real.exp (-β * cornerEnergy
      (fun p => (Corners.one : Corners g).move (twoTwist A B f h hA hB s t) (fun _ => 1)
        p.1 p.2.val.1 p.2.val.2) W)
    rw [twoE_eq A B f h hA hB]
  exact ward_two_of_const (pinnedLaw Λ haar V) hβ (fun i j s t W => twoE A B f h i j s t W)
    (fun i j W s t => hasDerivAt_twoE_s A B f h i j s t W)
    (fun i j W s t => hasDerivAt_twoE_t A B f h i j s t W) (B := twoBound A B f h)
    (fun i j hi hj s t W => abs_twoE_le A B f h hA hB hi hj s t W)
    (fun i j _ _ s t => (continuous_twoE A B f h i j s t).measurable)
    (fun s t => by rw [hconst s t, hconst 0 0])

end cell

end TwoAxis

end YangMills
