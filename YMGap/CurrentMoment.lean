import YMGap.MixedWard

/-!
# The current of an exact twist: its second moment (2026-11-18)

Tom, 2026-11-18: "Yes, the estimate" (their `fourth_family_lower`, the lower bound on the mixed fourth responses
of a family that `MixedWard.family_lower_of_mixed` leaves open).

## Their estimate, and what it rests on

`fourth_family_lower` (`FamilyLower.lean`) is a bound on an explicit observable, in three steps.

1. `familyObservable_contraction` (`FamilyBound.lean`): the sum over the pairs of the family of the mixed
   observable is `P · conj P + R`, with `P = Σ_i (current along A of u_i) (current along B of ū_i) + …` and `R`
   eleven sums in which the profiles enter only through the kernel `T(e, l) = Σ_i u_i(e) conj(u_i(l))`.
2. `averageComplex_pos_square`: the mean of `P · conj P` is not negative.
3. `norm_familyRemainder_le`: each of the eleven sums is bounded by `β²`, `β √β` or `β` times the
   Hilbert–Schmidt square of the kernel. Every one of these bounds uses the same Ward input,
   `row_current_moment`: the row `T(e, ·)` of the kernel is the gradient of a function on the sites, so the
   second moment of its current is at most `β` times the square of the row
   (`complex_gradient_current_bound`).

## What is proved here: the Ward input

The current of a corner twist with speeds `u` along `C` is the first derivative `Lg C W u` of the energy
(`MixedWard.lean`). For an exact twist the second response vanishes, in both arguments:

* **`secondBil_exact_right`** (their `secondAxisResponse_gradient_right`): for `C` in the Lie algebra and `φ`,
  `ψ` zero off the free links, `secondBil u (exactSp φ ψ) = 0` for every `u`.
* **`ward_current`**: for `β ≠ 0`, the mean of `β · (current of u) · (current of the exact twist)` is the mean
  of the second derivative `Bg u (exactSp φ ψ)`.
* **`current_moment`** (their `row_current_moment`): for `β ≥ 0`,

    `β · ∫ (current of the exact twist)² · weight ≤ ‖C‖² · Σ_p (Σ_corners |speed|)² · Z`.

  For `φ = ψ` the speeds of the exact twist are the differences of `φ` at the corners, so this is the bound of
  the second moment of the current of a gradient by `1/β` times the square of the gradient.

## What is not here

The estimate itself is not written. What it needs on the lattice, in the order of their proof:

* **The mixed response as the mean of an explicit observable** (their `mixedObservable`, `four` with
  `mixedCoefficients`). In theirs the energy is a sum over the bonds and the coefficients are numbers on the
  bonds. Here a plaquette carries four corners and the derivatives of its energy put matrices at several corners
  at once: the coefficient of order `n` is a tensor over `n` corners of one plaquette. `MixedWard.mixedR` is
  defined through the fourth responses, so this expansion has to be proved, not unfolded. (Same day,
  `MixedObservable.lean`: proved; `mixedObs`, `mixedR_eq_mean`.)
* **The contraction over the family** (their `four_family_contraction`): the square of the paired current plus
  the remainder, with the kernel over pairs of corners.
* **The eleven bounds** (their `norm_familyRemainder_le`), with `current_moment` for the rows of the kernel and
  the Cauchy–Schwarz inequality for the mean.

`FamilyBlockStart` is not reduced. No door uses this file (since: by `dag/graph.jsonl` five of its lemmas,
`abs_Bg_diag_le`, `abs_Lg_le`, `continuous_Bg_diag`, `continuous_Lg` and `integrable_cont_bdd`, are used by the door
`StiffnessIteration.jointExistenceWithGap_of_iterationByGroup`).
-/

namespace YangMills

namespace CurrentMoment

open MeasureTheory

noncomputable section

section cell

open scoped Matrix.Norms.L2Operator
open TwistCalculus CornerTwist PinnedStiffness CommutatorForm FourthWard CommutatorBound TwoSidedWard
open MixedWard

variable {g : GaugeGroup} {l : ℕ+}

variable (C : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ)

lemma continuous_Lg (u : Sp l) : Continuous fun W : Configuration g l => Lg C W u := by
  have h := continuous_axE C u 1 0
  simpa only [axE_one_Lg] using h

lemma continuous_Bg_diag (u : Sp l) : Continuous fun W : Configuration g l => Bg C W u u := by
  have h := continuous_axE C u 2 0
  simpa only [axE_two_Bg] using h

lemma abs_Lg_le (u : Sp l) (W : Configuration g l) : |Lg C W u| ≤ ‖C‖ * speedSum u := by
  rw [← axE_one_Lg]
  exact abs_axE_one_le C u W

lemma abs_Bg_diag_le (u : Sp l) (W : Configuration g l) : |Bg C W u u| ≤ ‖C‖ ^ 2 * speedSq u := by
  rw [← axE_two_Bg]
  exact abs_axE_two_le C u W

/-- A bounded continuous function times the Wilson weight is integrable. -/
lemma integrable_cont_bdd (β : ℝ) (ν : Measure (Configuration g l)) [IsFiniteMeasure ν]
    (P : Configuration g l → ℝ) (hP : Continuous P) {c : ℝ} (hc : ∀ W, |P W| ≤ c) :
    Integrable (fun W => P W * Real.exp (-β * wilsonEnergy W)) ν := by
  have hcont : Continuous fun W : Configuration g l => P W * Real.exp (-β * wilsonEnergy W) :=
    hP.mul (Real.continuous_exp.comp (continuous_const.mul continuous_wilsonEnergy))
  refine Integrable.mono' ((integrable_wilson β ν).const_mul c)
    hcont.measurable.aestronglyMeasurable (ae_of_all _ fun W => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right (hc W) (Real.exp_pos _).le

variable (Λ : Set (Site l × Axis)) [DecidablePred (· ∈ Λ)] (β : ℝ) (haar : Measure g.image)
  [IsProbabilityMeasure haar] [haar.IsMulLeftInvariant] [haar.IsMulRightInvariant]

/-- The second response of an exact twist vanishes. -/
lemma secondBil_exact_diag (hC : C ∈ g.lieAlgebra) (φ ψ : Site l × Axis → ℝ)
    (hφ : ∀ e, e ∉ Λ → φ e = 0) (hψ : ∀ e, e ∉ Λ → ψ e = 0) (V : Configuration g l) :
    secondBil C β (pinnedLaw Λ haar V) (exactSp φ ψ) (exactSp φ ψ) = 0 := by
  have h := secondResp_add_exact C Λ β haar hC (0 : Sp l) φ ψ hφ hψ V
  have e : (fun p i => (0 : Sp l) p i + exactSp φ ψ p i) = exactSp φ ψ := by
    funext p i
    simp
  rw [e, secondResp_eq_bil, secondResp_eq_bil, secondBil_zero_left] at h
  exact h

/-- **The second response to an exact twist vanishes against every twist** (their
`secondAxisResponse_gradient_right`). -/
theorem secondBil_exact_right (hC : C ∈ g.lieAlgebra) (u : Sp l) (φ ψ : Site l × Axis → ℝ)
    (hφ : ∀ e, e ∉ Λ → φ e = 0) (hψ : ∀ e, e ∉ Λ → ψ e = 0) (V : Configuration g l) :
    secondBil C β (pinnedLaw Λ haar V) u (exactSp φ ψ) = 0 := by
  have h := secondResp_add_exact C Λ β haar hC u φ ψ hφ hψ V
  have e : (fun p i => u p i + exactSp φ ψ p i) = u + exactSp φ ψ := rfl
  rw [e, secondResp_eq_bil, secondResp_eq_bil, secondBil_add_left, secondBil_add_right,
    secondBil_add_right, secondBil_exact_diag C Λ β haar hC φ ψ hφ hψ V,
    secondBil_symm C β _ (exactSp φ ψ) u] at h
  linarith

/-- **The Ward identity for the current of an exact twist.** For `β ≠ 0`: the mean of `β` times the product
of the current of `u` and the current of the exact twist is the mean of the second derivative of the energy in
the two. -/
theorem ward_current (hβ : β ≠ 0) (hC : C ∈ g.lieAlgebra) (u : Sp l) (φ ψ : Site l × Axis → ℝ)
    (hφ : ∀ e, e ∉ Λ → φ e = 0) (hψ : ∀ e, e ∉ Λ → ψ e = 0) (V : Configuration g l) :
    ∫ W, (β * (Lg C W u * Lg C W (exactSp φ ψ)) - Bg C W u (exactSp φ ψ))
        * Real.exp (-β * wilsonEnergy W) ∂pinnedLaw Λ haar V = 0 := by
  have h := secondBil_exact_right C Λ β haar hC u φ ψ hφ hψ V
  unfold secondBil at h
  have e : (fun W : Configuration g l =>
      (-β * Bg C W u (exactSp φ ψ) + β ^ 2 * (Lg C W u * Lg C W (exactSp φ ψ)))
        * Real.exp (-β * wilsonEnergy W))
      = fun W => β * ((β * (Lg C W u * Lg C W (exactSp φ ψ)) - Bg C W u (exactSp φ ψ))
        * Real.exp (-β * wilsonEnergy W)) := by
    funext W
    ring
  rw [e, integral_const_mul] at h
  rcases mul_eq_zero.mp h with h' | h'
  · exact absurd h' hβ
  · exact h'

/-- **The second moment of the current of an exact twist** (their `row_current_moment`). For `β ≥ 0` and `C` in
the Lie algebra: `β` times the mean square of the current of an exact twist is at most `‖C‖²` times the squares
of its speeds, times the partition function. -/
theorem current_moment {β : ℝ} (hβ : 0 ≤ β) (hC : C ∈ g.lieAlgebra) (φ ψ : Site l × Axis → ℝ)
    (hφ : ∀ e, e ∉ Λ → φ e = 0) (hψ : ∀ e, e ∉ Λ → ψ e = 0) (V : Configuration g l) :
    β * ∫ W, Lg C W (exactSp φ ψ) ^ 2 * Real.exp (-β * wilsonEnergy W) ∂pinnedLaw Λ haar V
      ≤ ‖C‖ ^ 2 * speedSq (exactSp φ ψ)
          * ∫ W, Real.exp (-β * wilsonEnergy W) ∂pinnedLaw Λ haar V := by
  have hZ : 0 ≤ ∫ W, Real.exp (-β * wilsonEnergy W) ∂pinnedLaw Λ haar V :=
    integral_nonneg fun W => (Real.exp_pos _).le
  have hsq : 0 ≤ ‖C‖ ^ 2 * speedSq (exactSp φ ψ) :=
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun p _ => sq_nonneg _)
  rcases eq_or_lt_of_le hβ with h0 | hpos
  · have hz : β * ∫ W, Lg C W (exactSp φ ψ) ^ 2 * Real.exp (-β * wilsonEnergy W)
        ∂pinnedLaw Λ haar V = 0 := by
      rw [← h0, zero_mul]
    rw [hz]
    exact mul_nonneg hsq hZ
  · have hw := ward_current C Λ β haar hpos.ne' hC (exactSp φ ψ) φ ψ hφ hψ V
    have hcL2 : Continuous fun W : Configuration g l => Lg C W (exactSp φ ψ) ^ 2 :=
      (continuous_Lg C _).pow 2
    have hbL2 : ∀ W : Configuration g l,
        |Lg C W (exactSp φ ψ) ^ 2| ≤ (‖C‖ * speedSum (exactSp φ ψ)) ^ 2 := fun W => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_Lg_le C _ W) 2
    have hiL : Integrable (fun W : Configuration g l =>
        Lg C W (exactSp φ ψ) ^ 2 * Real.exp (-β * wilsonEnergy W)) (pinnedLaw Λ haar V) :=
      integrable_cont_bdd β _ _ hcL2 hbL2
    have hiB : Integrable (fun W : Configuration g l =>
        Bg C W (exactSp φ ψ) (exactSp φ ψ) * Real.exp (-β * wilsonEnergy W))
        (pinnedLaw Λ haar V) :=
      integrable_cont_bdd β _ _ (continuous_Bg_diag C _) (abs_Bg_diag_le C _)
    have hsplit : ∫ W, (β * (Lg C W (exactSp φ ψ) * Lg C W (exactSp φ ψ))
          - Bg C W (exactSp φ ψ) (exactSp φ ψ)) * Real.exp (-β * wilsonEnergy W)
          ∂pinnedLaw Λ haar V
        = β * ∫ W, Lg C W (exactSp φ ψ) ^ 2 * Real.exp (-β * wilsonEnergy W) ∂pinnedLaw Λ haar V
          - ∫ W, Bg C W (exactSp φ ψ) (exactSp φ ψ) * Real.exp (-β * wilsonEnergy W)
              ∂pinnedLaw Λ haar V := by
      rw [← integral_const_mul, ← integral_sub (hiL.const_mul β) hiB]
      refine integral_congr_ae (ae_of_all _ fun W => ?_)
      show (β * (Lg C W (exactSp φ ψ) * Lg C W (exactSp φ ψ))
          - Bg C W (exactSp φ ψ) (exactSp φ ψ)) * Real.exp (-β * wilsonEnergy W)
        = β * (Lg C W (exactSp φ ψ) ^ 2 * Real.exp (-β * wilsonEnergy W))
          - Bg C W (exactSp φ ψ) (exactSp φ ψ) * Real.exp (-β * wilsonEnergy W)
      ring
    have hB : ∫ W, Bg C W (exactSp φ ψ) (exactSp φ ψ) * Real.exp (-β * wilsonEnergy W)
          ∂pinnedLaw Λ haar V
        ≤ ‖C‖ ^ 2 * speedSq (exactSp φ ψ)
            * ∫ W, Real.exp (-β * wilsonEnergy W) ∂pinnedLaw Λ haar V := by
      rw [← integral_const_mul]
      refine integral_mono hiB ((integrable_wilson β _).const_mul _) fun W => ?_
      exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (abs_Bg_diag_le C _ W))
        (Real.exp_pos _).le
    rw [hsplit] at hw
    linarith

end cell

end

end CurrentMoment

end YangMills
