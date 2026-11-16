import Mathlib
import YMGap.TwistedTrace

/-!
# A selection rule for Wilson loops, and the order of vanishing at strong coupling (2026-11-16)

The submission proves nothing about Wilson loops, and its assessment lists them and the area law among the open
questions. `YMGap/CenterSymmetry.lean` and `YMGap/TwistedTrace.lean` prove that twisting the links by a scalar
element `z = ω · 1` of the gauge group, by an integer function `k` on the links, multiplies a Wilson loop along
`γ` by `ω ^ ⟨k, γ⟩` and changes the plaquette `p` by `ω ^ (δk)(p)`. This file draws the consequence that holds at
every coupling and on every lattice, and from it the first statement of the area-law kind for `β ≠ 0`.

## What is here

* `wilsonLoop_square_linkTwist`: a plaquette on which the coboundary of `k` vanishes is not changed by the twist.
* **`integral_wilsonLoop_mul_eq_zero`** (the selection rule): if an observable `F` is unchanged by the twist by
  `k`, and `ω ^ ⟨k, γ⟩ ≠ 1`, then `∫ W_γ · F = 0` against the product of left-invariant measures. The loop carries
  a charge under the twist and `F` does not.
* `plaqProd f`, **`integral_wilsonLoop_mul_plaqProd_eq_zero`**: in particular for a product of plaquette energies
  `∏ᵢ (1 − Re W_{f i})` over plaquettes on which `δk = 0`. These are the terms of the strong-coupling expansion:
  a term survives only if its plaquettes meet the coboundary of every such `k`.
* `Spans z γ A`: every family of fewer than `A` plaquettes is missed by the coboundary of some `k` with
  `ω ^ ⟨k, γ⟩ ≠ 1`. For a planar loop the `k` are the indicators of strips ending on the columns of plaquettes
  through its interior, and `A` is the area (on a torus, the smaller of the two areas the loop bounds). That
  geometric statement is proved for a planar rectangle in `YMGap/RectangleSpans.lean` (`spans_rect`).
* **`integral_wilsonLoop_mul_energy_pow_eq_zero`**: under `Spans z γ A`, `∫ W_γ · Eⁿ = 0` for every `n < A`, with
  `E` the Wilson energy. The expectation of the loop vanishes to order `A` in `β`.
* **`norm_integral_wilsonLoop_mul_exp_le`**: under `Spans z γ A`,
  `‖∫ W_γ e^{−βE}‖ ≤ (2|β|P)^A e^{2|β|P}` with `P` the number of plaquettes: the unnormalised expectation of the
  loop is of order `|β|^A`.

## What it is and is not

* It is exact, for every real `β` and every lattice size, for the submission's own lattice measure.
* The exponent `A` is the area; the constant is not uniform in the volume (it contains the number of
  plaquettes `P`). The area law with a constant uniform in the volume needs the cluster expansion of the loop,
  which is not done. So this is the order of vanishing in `β`, not yet the area law.
* `Spans` is proved for the planar rectangle through the origin only (`YMGap/RectangleSpans.lean`), and the
  gauge group must contain a nontrivial scalar (`SU(N)` does).
* Nothing here is a step on `WordLossContraction`.
-/

set_option autoImplicit false

namespace YangMills

open MeasureTheory
open scoped BigOperators

variable {g : GaugeGroup} {l : ℕ+}

/-- A plaquette on which the coboundary of `k` vanishes is unchanged by the twist. -/
theorem wilsonLoop_square_linkTwist {z : g.image} {ω : ℂ} (hz : IsScalar z ω) (k : Site l × Axis → ℤ)
    (U : Configuration g l) (p : Site l × Directions) (hp : plaqCoboundary k p = 0) :
    wilsonLoop (linkTwist z k U) (square p.1 p.2.val.1 p.2.val.2)
      = wilsonLoop U (square p.1 p.2.val.1 p.2.val.2) := by
  have h : linkPairing k (square p.1 p.2.val.1 p.2.val.2) = 0 := hp
  rw [wilsonLoop_linkTwist hz, h, zpow_zero, one_mul]

/-- **The selection rule.** If the observable `F` is unchanged by the twist of the links by `k`, and the loop
`γ` has `ω ^ ⟨k, γ⟩ ≠ 1`, then `∫ W_γ · F = 0`. -/
theorem integral_wilsonLoop_mul_eq_zero (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsMulLeftInvariant] {z : g.image} {ω : ℂ} (hz : IsScalar z ω) (k : Site l × Axis → ℤ)
    (γ : List (Step l)) (hγ : ω ^ (linkPairing k γ) ≠ 1) (F : Configuration g l → ℂ) (hF : Measurable F)
    (hinv : ∀ U, F (linkTwist z k U) = F U) :
    ∫ U : Configuration g l, wilsonLoop U γ * F U ∂(Measure.pi fun _ : Site l × Axis => haar) = 0 := by
  have hT := measurePreserving_linkTwist (l := l) haar z k
  have hmeas : Measurable fun U : Configuration g l => wilsonLoop U γ * F U :=
    (continuous_wilsonLoop γ).measurable.mul hF
  have hmap := integral_map (μ := Measure.pi fun _ : Site l × Axis => haar) hT.measurable.aemeasurable
    hmeas.aestronglyMeasurable
  rw [hT.map_eq] at hmap
  have h : ∫ U : Configuration g l, wilsonLoop U γ * F U ∂(Measure.pi fun _ : Site l × Axis => haar)
      = ω ^ (linkPairing k γ)
        * ∫ U : Configuration g l, wilsonLoop U γ * F U ∂(Measure.pi fun _ : Site l × Axis => haar) := by
    conv_lhs => rw [hmap]
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun U => ?_)
    show wilsonLoop (linkTwist z k U) γ * F (linkTwist z k U)
      = ω ^ linkPairing k γ * (wilsonLoop U γ * F U)
    rw [wilsonLoop_linkTwist hz, hinv, mul_assoc]
  have h2 : (1 - ω ^ (linkPairing k γ))
      * ∫ U : Configuration g l, wilsonLoop U γ * F U ∂(Measure.pi fun _ : Site l × Axis => haar) = 0 := by
    rw [sub_mul, one_mul, ← h, sub_self]
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact absurd (sub_eq_zero.mp h3).symm hγ
  · exact h3

/-- The energy of the plaquette `p`: `1 − Re W_p`. -/
noncomputable def plaqEnergy (U : Configuration g l) (p : Site l × Directions) : ℝ :=
  1 - (wilsonLoop U (square p.1 p.2.val.1 p.2.val.2)).re

lemma wilsonEnergy_eq_sum_plaqEnergy (U : Configuration g l) :
    wilsonEnergy U = ∑ p : Site l × Directions, plaqEnergy U p :=
  wilsonEnergy_eq_sum_wilsonLoop U

lemma continuous_plaqEnergy (p : Site l × Directions) :
    Continuous fun U : Configuration g l => plaqEnergy U p :=
  continuous_const.sub (Complex.continuous_re.comp (continuous_wilsonLoop _))

lemma plaqEnergy_nonneg (U : Configuration g l) (p : Site l × Directions) : 0 ≤ plaqEnergy U p := by
  have h := (abs_le.mp (abs_re_wilsonLoop_le_one U (square p.1 p.2.val.1 p.2.val.2))).2
  unfold plaqEnergy
  linarith

lemma abs_plaqEnergy_le (U : Configuration g l) (p : Site l × Directions) : |plaqEnergy U p| ≤ 2 := by
  have h := abs_le.mp (abs_re_wilsonLoop_le_one U (square p.1 p.2.val.1 p.2.val.2))
  unfold plaqEnergy
  rw [abs_le]
  constructor <;> linarith [h.1, h.2]

/-- A continuous bounded observable is integrable against a probability measure on the configurations. -/
lemma integrable_of_continuous_bound {μ : Measure (Configuration g l)} [IsFiniteMeasure μ]
    {F : Configuration g l → ℂ} (hF : Continuous F) (C : ℝ) (hb : ∀ U, ‖F U‖ ≤ C) : Integrable F μ :=
  (integrable_const C).mono' hF.measurable.aestronglyMeasurable (ae_of_all _ hb)

/-- A product of plaquette energies along a family of plaquettes. -/
noncomputable def plaqProd {n : ℕ} (f : Fin n → Site l × Directions) (U : Configuration g l) : ℝ :=
  ∏ i, plaqEnergy U (f i)

lemma continuous_plaqProd {n : ℕ} (f : Fin n → Site l × Directions) :
    Continuous fun U : Configuration g l => plaqProd f U :=
  continuous_finsetProd _ fun i _ => continuous_plaqEnergy (f i)

/-- **A term of the strong-coupling expansion vanishes unless its plaquettes meet the coboundary.** -/
theorem integral_wilsonLoop_mul_plaqProd_eq_zero (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsMulLeftInvariant] {z : g.image} {ω : ℂ} (hz : IsScalar z ω) (k : Site l × Axis → ℤ)
    (γ : List (Step l)) (hγ : ω ^ (linkPairing k γ) ≠ 1) {n : ℕ} (f : Fin n → Site l × Directions)
    (hf : ∀ i, plaqCoboundary k (f i) = 0) :
    ∫ U : Configuration g l, wilsonLoop U γ * ((plaqProd f U : ℝ) : ℂ)
      ∂(Measure.pi fun _ : Site l × Axis => haar) = 0 := by
  refine integral_wilsonLoop_mul_eq_zero haar hz k γ hγ (fun U => ((plaqProd f U : ℝ) : ℂ))
    (Complex.measurable_ofReal.comp (continuous_plaqProd f).measurable) fun U => ?_
  have e : plaqProd f (linkTwist z k U) = plaqProd f U := by
    unfold plaqProd plaqEnergy
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [wilsonLoop_square_linkTwist hz k U (f i) (hf i)]
  rw [e]

/-- **The loop needs `A` plaquettes.** Every family of fewer than `A` plaquettes is missed by the coboundary of
some integer function `k` on the links with `ω ^ ⟨k, γ⟩ ≠ 1`. -/
def Spans (ω : ℂ) (γ : List (Step l)) (A : ℕ) : Prop :=
  ∀ n, n < A → ∀ f : Fin n → Site l × Directions,
    ∃ k : Site l × Axis → ℤ, ω ^ (linkPairing k γ) ≠ 1 ∧ ∀ i, plaqCoboundary k (f i) = 0

/-- **The low moments of the energy against the loop vanish**: `∫ W_γ · Eⁿ = 0` for `n < A`. -/
theorem integral_wilsonLoop_mul_energy_pow_eq_zero (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsMulLeftInvariant] {z : g.image} {ω : ℂ} (hz : IsScalar z ω) (γ : List (Step l)) {A : ℕ}
    (hs : Spans (l := l) ω γ A) {n : ℕ} (hn : n < A) :
    ∫ U : Configuration g l, wilsonLoop U γ * ((wilsonEnergy U ^ n : ℝ) : ℂ)
      ∂(Measure.pi fun _ : Site l × Axis => haar) = 0 := by
  -- Eⁿ = Σ over families of n plaquettes of the product of their energies
  have hexp : ∀ U : Configuration g l,
      wilsonEnergy U ^ n = ∑ f : Fin n → Site l × Directions, plaqProd f U := by
    intro U
    rw [wilsonEnergy_eq_sum_plaqEnergy]
    have h := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset (Site l × Directions)))
      (fun (_ : Fin n) (p : Site l × Directions) => plaqEnergy U p)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
    rw [h, Fintype.piFinset_univ]
    rfl
  have hterm : ∀ f : Fin n → Site l × Directions,
      ∫ U : Configuration g l, wilsonLoop U γ * ((plaqProd f U : ℝ) : ℂ)
        ∂(Measure.pi fun _ : Site l × Axis => haar) = 0 := by
    intro f
    obtain ⟨k, hk, hf⟩ := hs n hn f
    exact integral_wilsonLoop_mul_plaqProd_eq_zero haar hz k γ hk f hf
  have hint : ∀ f : Fin n → Site l × Directions,
      Integrable (fun U : Configuration g l => wilsonLoop U γ * ((plaqProd f U : ℝ) : ℂ))
        (Measure.pi fun _ : Site l × Axis => haar) := by
    intro f
    have hc : Continuous fun U : Configuration g l => wilsonLoop U γ * ((plaqProd f U : ℝ) : ℂ) :=
      (continuous_wilsonLoop γ).mul (Complex.continuous_ofReal.comp (continuous_plaqProd f))
    refine integrable_of_continuous_bound hc (2 ^ n) fun U => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 := norm_wilsonLoop_le_one U γ
    have h2 : |plaqProd f U| ≤ 2 ^ n := by
      unfold plaqProd
      rw [Finset.abs_prod]
      calc ∏ i, |plaqEnergy U (f i)| ≤ ∏ _i : Fin n, (2 : ℝ) :=
            Finset.prod_le_prod (fun i _ => abs_nonneg _) fun i _ => abs_plaqEnergy_le U (f i)
        _ = 2 ^ n := by simp
    calc ‖wilsonLoop U γ‖ * |plaqProd f U| ≤ 1 * 2 ^ n := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
      _ = 2 ^ n := one_mul _
  have hsum : (fun U : Configuration g l => wilsonLoop U γ * ((wilsonEnergy U ^ n : ℝ) : ℂ))
      = fun U => ∑ f : Fin n → Site l × Directions, wilsonLoop U γ * ((plaqProd f U : ℝ) : ℂ) := by
    funext U
    rw [hexp U, Complex.ofReal_sum, Finset.mul_sum]
  rw [hsum, integral_finsetSum _ fun f _ => hint f]
  exact Finset.sum_eq_zero fun f _ => hterm f

/-- **The unnormalised expectation of the loop is of order `|β|^A`.** Under `Spans ω γ A`,
`‖∫ W_γ e^{−βE}‖ ≤ (2|β|P)^A e^{2|β|P}` with `P` the number of plaquettes. -/
theorem norm_integral_wilsonLoop_mul_exp_le (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsMulLeftInvariant] {z : g.image} {ω : ℂ} (hz : IsScalar z ω) (γ : List (Step l)) {A : ℕ}
    (hs : Spans (l := l) ω γ A) (β : ℝ) :
    ‖∫ U : Configuration g l, wilsonLoop U γ * Complex.exp (((-β * wilsonEnergy U : ℝ)) : ℂ)
        ∂(Measure.pi fun _ : Site l × Axis => haar)‖
      ≤ (2 * |β| * (Fintype.card (Site l × Directions) : ℝ)) ^ A
        * Real.exp (2 * |β| * (Fintype.card (Site l × Directions) : ℝ)) := by
  set μ : Measure (Configuration g l) := Measure.pi fun _ : Site l × Axis => haar with hμ
  set P : ℝ := (Fintype.card (Site l × Directions) : ℝ) with hP
  -- the size of the exponent
  have hx : ∀ U : Configuration g l, ‖(((-β * wilsonEnergy U : ℝ)) : ℂ)‖ ≤ 2 * |β| * P := by
    intro U
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (wilsonEnergy_nonneg U)]
    have h := wilsonEnergy_le U
    nlinarith [abs_nonneg β, wilsonEnergy_nonneg U]
  have hc0 : (0 : ℝ) ≤ 2 * |β| * P := by positivity
  -- the Taylor polynomial integrates to zero against the loop
  have hpoly : ∫ U : Configuration g l, wilsonLoop U γ
      * ∑ m ∈ Finset.range A, (((-β * wilsonEnergy U : ℝ)) : ℂ) ^ m / (m.factorial : ℂ) ∂μ = 0 := by
    have hterm : ∀ m ∈ Finset.range A, ∀ U : Configuration g l,
        wilsonLoop U γ * ((((-β * wilsonEnergy U : ℝ)) : ℂ) ^ m / (m.factorial : ℂ))
          = (((-β : ℝ) : ℂ) ^ m / (m.factorial : ℂ)) * (wilsonLoop U γ * ((wilsonEnergy U ^ m : ℝ) : ℂ)) := by
      intro m _ U
      push_cast
      ring
    have hint : ∀ m ∈ Finset.range A, Integrable (fun U : Configuration g l =>
        wilsonLoop U γ * ((((-β * wilsonEnergy U : ℝ)) : ℂ) ^ m / (m.factorial : ℂ))) μ := by
      intro m _
      have hc : Continuous fun U : Configuration g l =>
          wilsonLoop U γ * ((((-β * wilsonEnergy U : ℝ)) : ℂ) ^ m / (m.factorial : ℂ)) :=
        (continuous_wilsonLoop γ).mul (((Complex.continuous_ofReal.comp
          (continuous_const.mul continuous_wilsonEnergy)).pow m).div_const _)
      refine integrable_of_continuous_bound hc ((2 * |β| * P) ^ m) fun U => ?_
      rw [norm_mul, norm_div, norm_pow]
      have h1 := norm_wilsonLoop_le_one U γ
      have h2 : ‖(((-β * wilsonEnergy U : ℝ)) : ℂ)‖ ^ m ≤ (2 * |β| * P) ^ m :=
        pow_le_pow_left₀ (norm_nonneg _) (hx U) m
      have h3 : (1 : ℝ) ≤ ‖(m.factorial : ℂ)‖ := by
        rw [Complex.norm_natCast]
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero m)
      have h4 : ‖(((-β * wilsonEnergy U : ℝ)) : ℂ)‖ ^ m / ‖(m.factorial : ℂ)‖ ≤ (2 * |β| * P) ^ m :=
        (div_le_self (pow_nonneg (norm_nonneg _) m) h3).trans h2
      calc ‖wilsonLoop U γ‖ * (‖(((-β * wilsonEnergy U : ℝ)) : ℂ)‖ ^ m / ‖(m.factorial : ℂ)‖)
          ≤ 1 * (2 * |β| * P) ^ m :=
            mul_le_mul h1 h4 (div_nonneg (pow_nonneg (norm_nonneg _) m) (norm_nonneg _)) zero_le_one
        _ = (2 * |β| * P) ^ m := one_mul _
    have hsum : (fun U : Configuration g l => wilsonLoop U γ
        * ∑ m ∈ Finset.range A, (((-β * wilsonEnergy U : ℝ)) : ℂ) ^ m / (m.factorial : ℂ))
        = fun U => ∑ m ∈ Finset.range A,
            wilsonLoop U γ * ((((-β * wilsonEnergy U : ℝ)) : ℂ) ^ m / (m.factorial : ℂ)) := by
      funext U
      rw [Finset.mul_sum]
    rw [hsum, integral_finsetSum _ hint]
    refine Finset.sum_eq_zero fun m hm => ?_
    have e : (fun U : Configuration g l =>
        wilsonLoop U γ * ((((-β * wilsonEnergy U : ℝ)) : ℂ) ^ m / (m.factorial : ℂ)))
        = fun U => (((-β : ℝ) : ℂ) ^ m / (m.factorial : ℂ))
            * (wilsonLoop U γ * ((wilsonEnergy U ^ m : ℝ) : ℂ)) := funext (hterm m hm)
    rw [e, integral_const_mul,
      integral_wilsonLoop_mul_energy_pow_eq_zero haar hz γ hs (Finset.mem_range.mp hm), mul_zero]
  -- so the integral is that of the remainder, which is small pointwise
  have hcexp : Continuous fun U : Configuration g l =>
      wilsonLoop U γ * Complex.exp (((-β * wilsonEnergy U : ℝ)) : ℂ) :=
    (continuous_wilsonLoop γ).mul (Complex.continuous_exp.comp
      (Complex.continuous_ofReal.comp (continuous_const.mul continuous_wilsonEnergy)))
  have hcpoly : Continuous fun U : Configuration g l => wilsonLoop U γ
      * ∑ m ∈ Finset.range A, (((-β * wilsonEnergy U : ℝ)) : ℂ) ^ m / (m.factorial : ℂ) :=
    (continuous_wilsonLoop γ).mul (continuous_finsetSum _ fun m _ =>
      ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_wilsonEnergy)).pow m).div_const _)
  have hrem : ∀ U : Configuration g l,
      ‖wilsonLoop U γ * Complex.exp (((-β * wilsonEnergy U : ℝ)) : ℂ) - wilsonLoop U γ
        * ∑ m ∈ Finset.range A, (((-β * wilsonEnergy U : ℝ)) : ℂ) ^ m / (m.factorial : ℂ)‖
      ≤ (2 * |β| * P) ^ A * Real.exp (2 * |β| * P) := by
    intro U
    rw [← mul_sub, norm_mul]
    have h1 := norm_wilsonLoop_le_one U γ
    have h2 := Complex.norm_exp_sub_sum_le_norm_mul_exp (((-β * wilsonEnergy U : ℝ)) : ℂ) A
    have h3 : ‖(((-β * wilsonEnergy U : ℝ)) : ℂ)‖ ^ A * Real.exp ‖(((-β * wilsonEnergy U : ℝ)) : ℂ)‖
        ≤ (2 * |β| * P) ^ A * Real.exp (2 * |β| * P) :=
      mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hx U) A) (Real.exp_le_exp.mpr (hx U))
        (Real.exp_pos _).le (pow_nonneg hc0 A)
    calc ‖wilsonLoop U γ‖ * ‖Complex.exp (((-β * wilsonEnergy U : ℝ)) : ℂ)
          - ∑ m ∈ Finset.range A, (((-β * wilsonEnergy U : ℝ)) : ℂ) ^ m / (m.factorial : ℂ)‖
        ≤ 1 * ((2 * |β| * P) ^ A * Real.exp (2 * |β| * P)) :=
          mul_le_mul h1 (h2.trans h3) (norm_nonneg _) zero_le_one
      _ = (2 * |β| * P) ^ A * Real.exp (2 * |β| * P) := one_mul _
  have hCnn : (0 : ℝ) ≤ (2 * |β| * P) ^ A * Real.exp (2 * |β| * P) :=
    mul_nonneg (pow_nonneg hc0 A) (Real.exp_pos _).le
  have hi1 : Integrable (fun U : Configuration g l =>
      wilsonLoop U γ * Complex.exp (((-β * wilsonEnergy U : ℝ)) : ℂ)) μ := by
    refine integrable_of_continuous_bound hcexp (Real.exp (2 * |β| * P)) fun U => ?_
    rw [norm_mul, Complex.norm_exp]
    have h1 := norm_wilsonLoop_le_one U γ
    have h2 : Real.exp ((((-β * wilsonEnergy U : ℝ)) : ℂ)).re ≤ Real.exp (2 * |β| * P) := by
      refine Real.exp_le_exp.mpr ?_
      have := hx U
      rw [Complex.norm_real, Real.norm_eq_abs] at this
      rw [Complex.ofReal_re]
      exact (le_abs_self _).trans this
    calc ‖wilsonLoop U γ‖ * Real.exp ((((-β * wilsonEnergy U : ℝ)) : ℂ)).re
        ≤ 1 * Real.exp (2 * |β| * P) := mul_le_mul h1 h2 (Real.exp_pos _).le zero_le_one
      _ = Real.exp (2 * |β| * P) := one_mul _
  have hi2 : Integrable (fun U : Configuration g l => wilsonLoop U γ
      * ∑ m ∈ Finset.range A, (((-β * wilsonEnergy U : ℝ)) : ℂ) ^ m / (m.factorial : ℂ)) μ := by
    have hd : (fun U : Configuration g l => wilsonLoop U γ
        * ∑ m ∈ Finset.range A, (((-β * wilsonEnergy U : ℝ)) : ℂ) ^ m / (m.factorial : ℂ))
        = fun U => wilsonLoop U γ * Complex.exp (((-β * wilsonEnergy U : ℝ)) : ℂ)
            - (wilsonLoop U γ * Complex.exp (((-β * wilsonEnergy U : ℝ)) : ℂ) - wilsonLoop U γ
              * ∑ m ∈ Finset.range A, (((-β * wilsonEnergy U : ℝ)) : ℂ) ^ m / (m.factorial : ℂ)) := by
      funext U
      ring
    rw [hd]
    exact hi1.sub (integrable_of_continuous_bound (hcexp.sub hcpoly) _ hrem)
  have hkey : ∫ U : Configuration g l, wilsonLoop U γ * Complex.exp (((-β * wilsonEnergy U : ℝ)) : ℂ) ∂μ
      = ∫ U : Configuration g l, (wilsonLoop U γ * Complex.exp (((-β * wilsonEnergy U : ℝ)) : ℂ)
          - wilsonLoop U γ
            * ∑ m ∈ Finset.range A, (((-β * wilsonEnergy U : ℝ)) : ℂ) ^ m / (m.factorial : ℂ)) ∂μ := by
    rw [integral_sub hi1 hi2, hpoly, sub_zero]
  rw [hkey]
  have hfin := norm_integral_le_of_norm_le_const (μ := μ) (ae_of_all _ hrem)
  have hμ1 : μ.real Set.univ = 1 := by
    rw [hμ]
    simp [Measure.real]
  rw [hμ1, mul_one] at hfin
  exact hfin

end YangMills
