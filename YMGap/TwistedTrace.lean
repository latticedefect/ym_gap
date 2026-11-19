import YMGap.CenterSymmetry

/-!
# The twisted partition function of the lattice law (2026-11-15)

`CenterSymmetry.lean` twists the links of one sheet by a scalar element `z = ω · 1` of the gauge group and finds
that nothing changes. This file twists the action instead: on a plaquette `p` the holonomy is multiplied by
`z ^ n p`, for an integer function `n` on the plaquettes. The partition function with that action,
`twistedPartition β haar ω n`, is the partition function with twisted boundary conditions: for `n` supported on
the plaquettes of one closed sheet it is the trace of the transfer operator with the twist inserted, the "twisted
trace". Its ratio to the untwisted partition function is the object the Tomboulis–Yaffe inequality compares
with a Wilson loop, and the gauge-theory counterpart of the ratio `Z(π)/Z(0)` of twisted to untwisted partition
functions on which the exponential-decay proof for the two-dimensional `O(n)` model runs
(`openai-math/lean/OAI/Probability/ClassicalON/PeriodicPartition.lean`, `AnnulusCrossing.lean`).

## What is here

* `linkTwist z k`: multiply the link `e` by `z ^ k e`, for an integer function `k` on the links.
* `linkPairing k γ`: the pairing of `k` with a path (each forward step counts `k`, each backward step `−k`).
  **`holonomy_linkTwist`**, **`wilsonLoop_linkTwist`**: the Wilson loop along `γ` is multiplied by
  `ω ^ linkPairing k γ`.
* `plaqCoboundary k`: the coboundary of `k`, the pairing of `k` with the boundary of each plaquette.
* `twistedEnergy ω n`: `Σ_p (1 − Re(ω^{n p} · W_p))`, with `W_p` the normalised trace of the plaquette;
  `twistedEnergy_zero`: at `n = 0` it is `wilsonEnergy`.
* **`twistedEnergy_linkTwist`**: twisting the links by `k` adds the coboundary of `k` to the twist of the action.
* `twistedPartition β haar ω n` (its positivity is not a lemma of its own; `twistedPartition_ratio_bounds` bounds it
  against the untwisted partition function).
* **`twistedPartition_add_coboundary`**: the twisted partition function depends on `n` only through its class
  modulo coboundaries. Moving the sheet of twisted plaquettes does not change it.
* `twistedLoop β haar ω n γ`: the unnormalised expectation of a Wilson loop with the twisted action.
  **`twistedLoop_add_coboundary`**: moving the sheet across the loop multiplies it by `ω` to minus the pairing
  ('t Hooft's commutation relation between a Wilson loop and a twist).
* `IsScalar.norm_eq_one`; **`twistedEnergy_sub_le`**, **`twistedPartition_ratio_bounds`**: the logarithm of the
  ratio of twisted to untwisted partition functions is at most `2|β|` times the number of twisted plaquettes, in
  absolute value. The free energy of a twist is bounded by the area of its sheet.

## What is not here

Any bound in the other direction. The area law for Wilson loops would follow from the ratio tending to one
exponentially fast in the cross-section of the lattice (Tomboulis–Yaffe); in the `O(n)` proof the corresponding
bound `Z(π)/Z(0) ≥ 1 − ε` at one scale comes from a fourth-order Ward inequality in two rotation directions that do
not commute (`RotationInequality.lean`, `rotation_family_bound`). No such inequality is proved here for the
plaquette action. The identification of the twisted partition function with a trace over the states of a spatial
torus is not formalised either.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills

open MeasureTheory
open scoped BigOperators

variable {g : GaugeGroup} {l : ℕ+}

/-! ## Twisting the links by an integer function -/

/-- Multiply the link `e` by `z ^ k e`. -/
def linkTwist (z : g.image) (k : Site l × Axis → ℤ) (U : Configuration g l) : Configuration g l :=
  fun e => z ^ (k e) * U e

/-- The contribution of one step to the pairing: `k` of its link, with a sign for the direction. -/
def stepPairing (k : Site l × Axis → ℤ) (s : Step l) : ℤ := if s.forward then k s.link else -k s.link

/-- **The pairing** of an integer function on the links with a path. -/
def linkPairing (k : Site l × Axis → ℤ) (γ : List (Step l)) : ℤ := (γ.map (stepPairing k)).sum

@[simp] lemma linkPairing_nil (k : Site l × Axis → ℤ) : linkPairing k ([] : List (Step l)) = 0 := rfl

@[simp] lemma linkPairing_cons (k : Site l × Axis → ℤ) (s : Step l) (γ : List (Step l)) :
    linkPairing k (s :: γ) = stepPairing k s + linkPairing k γ := by
  simp [linkPairing]

lemma zpow_central {z : g.image} (hz : ∀ h : g.image, z * h = h * z) (m : ℤ) (h : g.image) :
    z ^ m * h = h * z ^ m :=
  ((show Commute z h from hz h).zpow_left m).eq

lemma transport_linkTwist {z : g.image} (hz : ∀ h : g.image, z * h = h * z) (k : Site l × Axis → ℤ)
    (U : Configuration g l) (s : Step l) :
    s.transport (linkTwist z k U) = z ^ (stepPairing k s) * s.transport U := by
  unfold Step.transport linkTwist stepPairing
  by_cases hf : s.forward
  · simp only [hf, if_true]
  · simp only [hf, Bool.false_eq_true, if_false]
    rw [mul_inv_rev, ← zpow_neg]
    exact (zpow_central hz _ _).symm

/-- **The holonomy along a path is multiplied by `z` to the pairing.** -/
theorem holonomy_linkTwist {z : g.image} (hz : ∀ h : g.image, z * h = h * z) (k : Site l × Axis → ℤ)
    (U : Configuration g l) :
    ∀ γ : List (Step l), holonomy (linkTwist z k U) γ = z ^ (linkPairing k γ) * holonomy U γ
  | [] => by simp [holonomy]
  | s :: γ => by
      simp only [holonomy, linkPairing_cons]
      rw [transport_linkTwist hz, holonomy_linkTwist hz k U γ, zpow_add]
      calc z ^ stepPairing k s * s.transport U * (z ^ linkPairing k γ * holonomy U γ)
          = z ^ stepPairing k s * (s.transport U * z ^ linkPairing k γ) * holonomy U γ := by group
        _ = z ^ stepPairing k s * (z ^ linkPairing k γ * s.transport U) * holonomy U γ := by
            rw [← zpow_central hz (linkPairing k γ) (s.transport U)]
        _ = z ^ stepPairing k s * z ^ linkPairing k γ * (s.transport U * holonomy U γ) := by group

/-- **The Wilson loop along a path is multiplied by `ω` to the pairing.** -/
theorem wilsonLoop_linkTwist {z : g.image} {ω : ℂ} (hz : IsScalar z ω) (k : Site l × Axis → ℤ)
    (U : Configuration g l) (γ : List (Step l)) :
    wilsonLoop (linkTwist z k U) γ = ω ^ (linkPairing k γ) * wilsonLoop U γ := by
  unfold wilsonLoop
  rw [holonomy_linkTwist hz.central, (hz.zpow _).trace_mul, mul_div_assoc]

/-- The twist of the links preserves the product of left-invariant measures. -/
theorem measurePreserving_linkTwist (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsMulLeftInvariant] (z : g.image) (k : Site l × Axis → ℤ) :
    MeasurePreserving (linkTwist (l := l) z k) (Measure.pi fun _ : Site l × Axis => haar)
      (Measure.pi fun _ : Site l × Axis => haar) :=
  measurePreserving_pi (fun _ : Site l × Axis => haar) (fun _ : Site l × Axis => haar)
    (f := fun (e : Site l × Axis) (u : g.image) => z ^ (k e) * u)
    (fun e => measurePreserving_mul_left haar (z ^ (k e)))

/-! ## The twisted action -/

/-- The coboundary of an integer function on the links: its pairing with the boundary of each plaquette. -/
def plaqCoboundary (k : Site l × Axis → ℤ) (p : Site l × Directions) : ℤ :=
  linkPairing k (square p.1 p.2.val.1 p.2.val.2)

lemma plaqCoboundary_eq (k : Site l × Axis → ℤ) (p : Site l × Directions) :
    plaqCoboundary k p = k (p.1, p.2.val.1) + k (p.1 + Pi.single p.2.val.1 1, p.2.val.2)
      - k (p.1 + Pi.single p.2.val.2 1, p.2.val.1) - k (p.1, p.2.val.2) := by
  simp [plaqCoboundary, linkPairing, square, stepPairing, Step.link]
  ring

/-- **The twisted energy**: on the plaquette `p` the normalised trace is multiplied by `ω ^ n p`. -/
def twistedEnergy (ω : ℂ) (n : Site l × Directions → ℤ) (U : Configuration g l) : ℝ :=
  ∑ p : Site l × Directions, (1 - (ω ^ (n p) * wilsonLoop U (square p.1 p.2.val.1 p.2.val.2)).re)

/-- With no twist the twisted energy is the Wilson energy. -/
lemma twistedEnergy_zero (ω : ℂ) (U : Configuration g l) :
    twistedEnergy ω (0 : Site l × Directions → ℤ) U = wilsonEnergy U := by
  rw [wilsonEnergy_eq_sum_wilsonLoop]
  unfold twistedEnergy
  simp

lemma continuous_twistedEnergy (ω : ℂ) (n : Site l × Directions → ℤ) :
    Continuous fun U : Configuration g l => twistedEnergy ω n U :=
  continuous_finsetSum _ fun _ _ =>
    continuous_const.sub (Complex.continuous_re.comp (continuous_const.mul (continuous_wilsonLoop _)))

/-- **Twisting the links by `k` adds the coboundary of `k` to the twist of the action.** -/
theorem twistedEnergy_linkTwist {z : g.image} {ω : ℂ} (hz : IsScalar z ω) (n : Site l × Directions → ℤ)
    (k : Site l × Axis → ℤ) (U : Configuration g l) :
    twistedEnergy ω n (linkTwist z k U) = twistedEnergy ω (n + plaqCoboundary k) U := by
  unfold twistedEnergy
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [wilsonLoop_linkTwist hz, Pi.add_apply, zpow_add₀ hz.ne_zero, mul_assoc]
  rfl

/-! ## The twisted partition function -/

/-- **The twisted partition function**: the integral of `exp(−β · twisted energy)` against the product
measure. -/
def twistedPartition (β : ℝ) (haar : Measure g.image) (ω : ℂ) (n : Site l × Directions → ℤ) : ℝ :=
  ∫ U : Configuration g l, Real.exp (-β * twistedEnergy ω n U) ∂(Measure.pi fun _ : Site l × Axis => haar)

lemma measurable_twistedWeight (β : ℝ) (ω : ℂ) (n : Site l × Directions → ℤ) :
    Measurable fun U : Configuration g l => Real.exp (-β * twistedEnergy ω n U) :=
  (Real.continuous_exp.comp (continuous_const.mul (continuous_twistedEnergy ω n))).measurable

/-- **The twisted partition function depends on the twist only modulo coboundaries.** -/
theorem twistedPartition_add_coboundary (β : ℝ) (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsMulLeftInvariant] {z : g.image} {ω : ℂ} (hz : IsScalar z ω) (n : Site l × Directions → ℤ)
    (k : Site l × Axis → ℤ) :
    twistedPartition (l := l) β haar ω (n + plaqCoboundary k) = twistedPartition β haar ω n := by
  unfold twistedPartition
  have hT := measurePreserving_linkTwist (l := l) haar z k
  have hmap := integral_map (μ := Measure.pi fun _ : Site l × Axis => haar) hT.measurable.aemeasurable
    (measurable_twistedWeight (g := g) (l := l) β ω n).aestronglyMeasurable
  rw [hT.map_eq] at hmap
  rw [hmap]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  show Real.exp (-β * twistedEnergy ω (n + plaqCoboundary k) U)
    = Real.exp (-β * twistedEnergy ω n (linkTwist z k U))
  rw [twistedEnergy_linkTwist hz]

/-! ## Wilson loops with the twisted action -/

/-- The unnormalised expectation of the Wilson loop along `γ` with the twisted action. -/
def twistedLoop (β : ℝ) (haar : Measure g.image) (ω : ℂ) (n : Site l × Directions → ℤ)
    (γ : List (Step l)) : ℂ :=
  ∫ U : Configuration g l, wilsonLoop U γ * ((Real.exp (-β * twistedEnergy ω n U) : ℝ) : ℂ)
    ∂(Measure.pi fun _ : Site l × Axis => haar)

/-- **Moving the twist across a loop multiplies the loop by a phase.** Adding the coboundary of `k` to the
twist multiplies the Wilson loop along `γ` by `ω` to minus the pairing of `k` with `γ`. -/
theorem twistedLoop_add_coboundary (β : ℝ) (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsMulLeftInvariant] {z : g.image} {ω : ℂ} (hz : IsScalar z ω) (n : Site l × Directions → ℤ)
    (k : Site l × Axis → ℤ) (γ : List (Step l)) :
    twistedLoop (l := l) β haar ω (n + plaqCoboundary k) γ
      = (ω ^ (linkPairing k γ))⁻¹ * twistedLoop β haar ω n γ := by
  have hT := measurePreserving_linkTwist (l := l) haar z k
  have hmeas : Measurable fun U : Configuration g l =>
      wilsonLoop U γ * ((Real.exp (-β * twistedEnergy ω n U) : ℝ) : ℂ) :=
    (continuous_wilsonLoop γ).measurable.mul
      (Complex.measurable_ofReal.comp (measurable_twistedWeight β ω n))
  have hmap := integral_map (μ := Measure.pi fun _ : Site l × Axis => haar) hT.measurable.aemeasurable
    hmeas.aestronglyMeasurable
  rw [hT.map_eq] at hmap
  have h : twistedLoop (l := l) β haar ω n γ
      = ω ^ (linkPairing k γ) * twistedLoop β haar ω (n + plaqCoboundary k) γ := by
    unfold twistedLoop
    rw [hmap, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun U => ?_)
    show wilsonLoop (linkTwist z k U) γ * ((Real.exp (-β * twistedEnergy ω n (linkTwist z k U)) : ℝ) : ℂ)
      = ω ^ linkPairing k γ
        * (wilsonLoop U γ * ((Real.exp (-β * twistedEnergy ω (n + plaqCoboundary k) U) : ℝ) : ℂ))
    rw [wilsonLoop_linkTwist hz, twistedEnergy_linkTwist hz, mul_assoc]
  rw [h, ← mul_assoc, inv_mul_cancel₀ (zpow_ne_zero _ hz.ne_zero), one_mul]

/-! ## The free energy of a twist is bounded by the area of its sheet -/

/-- A scalar element of the group has a scalar of modulus one. -/
lemma IsScalar.norm_eq_one {z : g.image} {ω : ℂ} (hz : IsScalar z ω) : ‖ω‖ = 1 := by
  have h1 : ‖ω‖ ≤ 1 := by
    have h := entry_norm_bound_of_unitary z.val.2 (0 : Fin (g.n + 1)) 0
    have he : z.val.val 0 0 = ω := by
      rw [hz]
      simp
    rwa [he] at h
  have h2 : ‖ω⁻¹‖ ≤ 1 := by
    have h := entry_norm_bound_of_unitary (z⁻¹).val.2 (0 : Fin (g.n + 1)) 0
    have he : (z⁻¹).val.val 0 0 = ω⁻¹ := by
      rw [hz.inv]
      simp
    rwa [he] at h
  have hω : ω ≠ 0 := hz.ne_zero
  have hpos : 0 < ‖ω‖ := norm_pos_iff.mpr hω
  rw [norm_inv, inv_le_one₀ hpos] at h2
  exact le_antisymm h1 h2

/-- The twisted energy differs from the Wilson energy by at most two per twisted plaquette. -/
theorem twistedEnergy_sub_le {ω : ℂ} (hω : ‖ω‖ = 1) (n : Site l × Directions → ℤ)
    (U : Configuration g l) :
    |twistedEnergy ω n U - wilsonEnergy U|
      ≤ 2 * ((Finset.univ.filter fun p : Site l × Directions => n p ≠ 0).card : ℝ) := by
  rw [wilsonEnergy_eq_sum_wilsonLoop]
  unfold twistedEnergy
  rw [← Finset.sum_sub_distrib]
  have hterm : ∀ p : Site l × Directions,
      |(1 - (ω ^ (n p) * wilsonLoop U (square p.1 p.2.val.1 p.2.val.2)).re)
        - (1 - (wilsonLoop U (square p.1 p.2.val.1 p.2.val.2)).re)|
      ≤ if n p ≠ 0 then 2 else 0 := by
    intro p
    by_cases hp : n p = 0
    · simp [hp]
    · rw [if_pos hp]
      have hW := norm_wilsonLoop_le_one U (square p.1 p.2.val.1 p.2.val.2)
      have h1 : |(ω ^ (n p) * wilsonLoop U (square p.1 p.2.val.1 p.2.val.2)).re| ≤ 1 := by
        refine (Complex.abs_re_le_norm _).trans ?_
        rw [norm_mul, norm_zpow, hω, one_zpow, one_mul]
        exact hW
      have h2 : |(wilsonLoop U (square p.1 p.2.val.1 p.2.val.2)).re| ≤ 1 :=
        (Complex.abs_re_le_norm _).trans hW
      have h1' := abs_le.mp h1
      have h2' := abs_le.mp h2
      rw [abs_le]
      constructor <;> linarith [h1'.1, h1'.2, h2'.1, h2'.2]
  calc |∑ p : Site l × Directions,
        ((1 - (ω ^ (n p) * wilsonLoop U (square p.1 p.2.val.1 p.2.val.2)).re)
          - (1 - (wilsonLoop U (square p.1 p.2.val.1 p.2.val.2)).re))|
      ≤ ∑ p : Site l × Directions,
        |(1 - (ω ^ (n p) * wilsonLoop U (square p.1 p.2.val.1 p.2.val.2)).re)
          - (1 - (wilsonLoop U (square p.1 p.2.val.1 p.2.val.2)).re)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p : Site l × Directions, (if n p ≠ 0 then (2 : ℝ) else 0) := Finset.sum_le_sum fun p _ => hterm p
    _ = 2 * ((Finset.univ.filter fun p : Site l × Directions => n p ≠ 0).card : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- **The free energy of a twist is bounded by the area of its sheet.** With `A` the number of twisted
plaquettes, `e^{−2|β|A} · Z ≤ Z_twisted ≤ e^{2|β|A} · Z`. -/
theorem twistedPartition_ratio_bounds (β : ℝ) (haar : Measure g.image) [IsProbabilityMeasure haar] {ω : ℂ}
    (hω : ‖ω‖ = 1) (n : Site l × Directions → ℤ) :
    Real.exp (-(2 * |β| * ((Finset.univ.filter fun p : Site l × Directions => n p ≠ 0).card : ℝ)))
        * twistedPartition (l := l) β haar ω 0 ≤ twistedPartition (l := l) β haar ω n ∧
      twistedPartition (l := l) β haar ω n
        ≤ Real.exp (2 * |β| * ((Finset.univ.filter fun p : Site l × Directions => n p ≠ 0).card : ℝ))
          * twistedPartition (l := l) β haar ω 0 := by
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = ((Finset.univ.filter fun p : Site l × Directions => n p ≠ 0).card : ℝ) :=
    ⟨_, rfl⟩
  rw [← hA]
  have hint : ∀ m : Site l × Directions → ℤ, Integrable
      (fun U : Configuration g l => Real.exp (-β * twistedEnergy ω m U))
      (Measure.pi fun _ : Site l × Axis => haar) := by
    intro m
    have hcont : Continuous fun U : Configuration g l => Real.exp (-β * twistedEnergy ω m U) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_twistedEnergy ω m))
    refine Integrable.of_bound hcont.aestronglyMeasurable
      (Real.exp (|β| * (2 * ((Finset.univ.filter fun p : Site l × Directions => m p ≠ 0).card : ℝ)
        + 2 * (Fintype.card (Site l × Directions) : ℝ)))) (ae_of_all _ fun U => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
    have h1 := abs_le.mp (twistedEnergy_sub_le hω m U)
    have h2 := wilsonEnergy_le U
    have h3 := wilsonEnergy_nonneg U
    have h4 : |twistedEnergy ω m U| ≤ 2 * ((Finset.univ.filter fun p : Site l × Directions => m p ≠ 0).card : ℝ)
        + 2 * (Fintype.card (Site l × Directions) : ℝ) := by
      rw [abs_le]
      constructor <;> linarith [h1.1, h1.2]
    calc -β * twistedEnergy ω m U ≤ |β * twistedEnergy ω m U| := by
          rw [neg_mul]; exact neg_le_abs _
      _ = |β| * |twistedEnergy ω m U| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 (abs_nonneg β)
  have hpt : ∀ U : Configuration g l,
      Real.exp (-(2 * |β| * A)) * Real.exp (-β * twistedEnergy ω 0 U)
          ≤ Real.exp (-β * twistedEnergy ω n U) ∧
        Real.exp (-β * twistedEnergy ω n U)
          ≤ Real.exp (2 * |β| * A) * Real.exp (-β * twistedEnergy ω 0 U) := by
    intro U
    have hd := twistedEnergy_sub_le hω n U
    rw [← hA] at hd
    rw [twistedEnergy_zero]
    have hd' := abs_le.mp hd
    have hb : |β * (twistedEnergy ω n U - wilsonEnergy U)| ≤ |β| * (2 * A) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hd (abs_nonneg β)
    have hb' := abs_le.mp hb
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, Real.exp_le_exp]
    constructor <;> nlinarith [hb'.1, hb'.2]
  unfold twistedPartition
  constructor
  · rw [← integral_const_mul]
    exact integral_mono ((hint 0).const_mul _) (hint n) fun U => (hpt U).1
  · rw [← integral_const_mul]
    exact integral_mono (hint n) ((hint 0).const_mul _) fun U => (hpt U).2

end YangMills
