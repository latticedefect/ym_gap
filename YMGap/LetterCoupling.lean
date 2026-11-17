import YMGap.PlaquetteDecay

/-!
# The coupling of the flip: `letter⁴ = 1/q` (2026-11-16)

Tom: "All, 1a first" (the list of 2026-11-16: 1a, the coupling at which the condition of `plaquette_decay_flip`
holds; 1c, the loss of the plaquette word; then 1b and 2).

`YMGap/PlaquetteDecay.lean` proves that `t` kinetic steps multiply the trace of a spatial plaquette by `letter^{4t}`
relative to the vacuum, and `plaquette_decay_flip` gives the Born weight `q^{−t}` per step *if* the coupling satisfies
`letter β ^ 4 = 1/q`. Its header records that nothing there shows such a coupling exists, because the letter was not
shown to be continuous or monotone. This file shows that it exists, for `SU(d)` with `d ≥ 2` and for `U(d)`, at
every `q > 1`, and removes the condition.

## What is here

* `continuous_linkZ`, `continuous_num`, `continuousOn_letter`: the vacuum weight, the numerator of the letter and the
  letter are continuous in the coupling (the letter for `β ≥ 0`).
* **`num_mul_linkZ_le`**, **`letter_mono`**, `monotoneOn_letter`: the letter does not decrease as `β` grows. The
  proof is pointwise on two copies of the link: with `a`, `b` the prices of the two copies,
  `(b − a)(e^{−β₂a−β₁b} − e^{−β₁a−β₂b}) ≥ 0` for `β₁ ≤ β₂` (`two_copy_nonneg`).
* **`exists_letter_ge`**: for every `t < 1` some coupling `β ≥ 0` has `letter β ≥ t`. The Haar measure of the set
  where the price is below `δ/2` is positive (the set is open and holds the identity); the weight there is at least
  `e^{−βδ/2}`, and where the price is at least `δ` it is at most `e^{−βδ}`.
* **`letter_zero_eq_zero`**: if the gauge group holds a scalar `ω·1` with `ω ≠ 1`, the Haar mean of the trace is
  zero (left invariance) and `letter 0 = 0`. `letter_zero_su`: `SU(d)`, `d ≥ 2`, with `ω = e^{2πi/d}`;
  `letter_zero_unitary`: `U(d)`, with `ω = −1`.
* **`exists_letter_eq`**: every value in `[letter 0, 1)` is the letter of a coupling `β ≥ 0` (intermediate values).
* **`exists_letter_pow_four_eq_inv`**: if `letter 0 = 0`, for every `q > 1` there is `β_q ≥ 0` with
  `letter β_q ^ 4 = 1/q` (the letter is `q^{−1/4}` there). `exists_letter_su`, `exists_letter_unitary`.
* **`plaquette_decay_flip_su`**, `plaquette_decay_flip_unitary`: for `SU(d)`, `d ≥ 2` (and for `U(d)`) and every
  `q > 1` there is a coupling at which `t` kinetic steps multiply the trace of every spatial plaquette by exactly
  `q^{−t}` relative to the vacuum, on every torus of side at least two and for every slice. The condition of
  `plaquette_decay_flip` is met; the statement has no hypothesis.

## The loss of the plaquette word (1c)

* `relPlaq`: the plaquette after `k` kinetic steps divided by the vacuum after `k` steps; **`relPlaq_eq`**: it is
  `letter^{4k}` times the plaquette.
* `plaqLoss k = Re relPlaq k − Re relPlaq (k + 1)`, the loss of one step in the sense of
  `YMGap/LossContraction.lean` (`D_k = Re C(ks) − Re C((k + 1)s)`), for this word and this kernel.
  `plaqLoss_eq`: it is `letter^{4k} (1 − letter⁴) Re plaq`.
* **`plaqLoss_succ`**: `plaqLoss (k + 1) = letter⁴ · plaqLoss k` at every step: the shape of
  `Hierarchy.MixedLossContraction` with `κ = letter⁴`, with equality and at every step, not only late ones.
* **`plaqLoss_su`**, `plaqLoss_unitary`: for `SU(d)`, `d ≥ 2` (and `U(d)`) and every `q > 1` there is a coupling at
  which the loss of the plaquette word contracts by exactly `1/q` at every step.

## What is not here

* Uniqueness of `β_q`. The letter is shown monotone, not strictly monotone.
* The value of `β_q`. Nothing here computes it (for `SU(2)` and `U(1)` the letter is a ratio of Bessel functions,
  `LatticeLetter.lean`; not formalised).
* The spatial coupling. Everything about the plaquette is at zero spatial coupling, in the kinetic kernel of
  `PlaquetteLetter.lean`. With a spatial coupling the plaquette is not an eigenfunction and `letter⁴` is only the
  leading term of its decay.
* Any step on `wordLossContraction`. `plaqLoss_succ` has its form for one word (the plaquette) and one kernel (the
  kinetic step at zero spatial coupling). The open statement is for every word, in the mixed state of the
  submission's family, with the spatial plaquettes in the action. No theorem here reaches the terminal.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.LetterCoupling

open MeasureTheory YM Set Filter Topology
open YangMills.LatticeLetter YangMills.SpecialUnitary YangMills.UnitaryCommutant

variable (G : Gauge)

/-! ### Continuity in the coupling -/

/-- The numerator of the letter, `∫ ret · w_β`. -/
def num (β : ℝ) : ℝ := ∫ g, ret G g * linkWeight G β g ∂G.probHaar

lemma letter_eq_num_div (β : ℝ) : letter G β = num G β / linkZ G β := rfl

lemma continuous_integral_of_uncurry {f : ℝ → G.El → ℝ} (hf : Continuous (Function.uncurry f)) :
    Continuous fun β => ∫ g, f β g ∂G.probHaar := by
  have h := continuous_parametric_integral_of_continuous (μ := G.probHaar) hf isCompact_univ
  simpa [Measure.restrict_univ] using h

/-- The vacuum weight is continuous in the coupling. -/
lemma continuous_linkZ : Continuous (linkZ G) := by
  apply continuous_integral_of_uncurry G (f := fun β g => linkWeight G β g)
  show Continuous fun p : ℝ × G.El => Real.exp (-p.1 * G.price p.2)
  fun_prop

/-- The numerator of the letter is continuous in the coupling. -/
lemma continuous_num : Continuous (num G) := by
  apply continuous_integral_of_uncurry G (f := fun β g => ret G g * linkWeight G β g)
  show Continuous fun p : ℝ × G.El => (1 - G.price p.2) * Real.exp (-p.1 * G.price p.2)
  fun_prop

/-- **The letter is continuous in the coupling**, for `β ≥ 0`. -/
lemma continuousOn_letter : ContinuousOn (letter G) (Ici 0) := by
  intro β hβ
  exact ((continuous_num G).continuousAt.div (continuous_linkZ G).continuousAt
    (linkZ_pos G hβ).ne').continuousWithinAt

/-! ### The letter grows with the coupling -/

/-- **Two copies of the link, pointwise.** For `β₁ ≤ β₂`,
`(ret x − ret y)(w₂(x) w₁(y) − w₁(x) w₂(y)) ≥ 0`. -/
lemma two_copy_nonneg {β₁ β₂ : ℝ} (h : β₁ ≤ β₂) (x y : G.El) :
    0 ≤ (ret G x - ret G y) *
      (linkWeight G β₂ x * linkWeight G β₁ y - linkWeight G β₁ x * linkWeight G β₂ y) := by
  unfold ret linkWeight
  rw [← Real.exp_add, ← Real.exp_add]
  rcases le_total (G.price x) (G.price y) with hab | hab
  · apply mul_nonneg (by linarith)
    rw [sub_nonneg, Real.exp_le_exp]
    nlinarith
  · apply mul_nonneg_of_nonpos_of_nonpos (by linarith)
    rw [sub_nonpos, Real.exp_le_exp]
    nlinarith

lemma integrable_two {f : G.El × G.El → ℝ} (hf : Continuous f) :
    Integrable f (G.probHaar.prod G.probHaar) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- **The cross inequality.** For `β₁ ≤ β₂`, `num β₁ · Z β₂ ≤ num β₂ · Z β₁`: twice the difference is the integral
over two copies of the link of the function of `two_copy_nonneg`. -/
theorem num_mul_linkZ_le {β₁ β₂ : ℝ} (h : β₁ ≤ β₂) :
    num G β₁ * linkZ G β₂ ≤ num G β₂ * linkZ G β₁ := by
  have cw₁ : Continuous (linkWeight G β₁) := continuous_linkWeight G β₁
  have cw₂ : Continuous (linkWeight G β₂) := continuous_linkWeight G β₂
  have cr : Continuous (ret G) := continuous_ret G
  have e1 : num G β₂ * linkZ G β₁ =
      ∫ p, (ret G p.1 * linkWeight G β₂ p.1) * linkWeight G β₁ p.2 ∂G.probHaar.prod G.probHaar :=
    (integral_prod_mul (fun x => ret G x * linkWeight G β₂ x) (linkWeight G β₁)).symm
  have e2 : num G β₂ * linkZ G β₁ =
      ∫ p, linkWeight G β₁ p.1 * (ret G p.2 * linkWeight G β₂ p.2) ∂G.probHaar.prod G.probHaar := by
    rw [mul_comm]
    exact (integral_prod_mul (linkWeight G β₁) (fun x => ret G x * linkWeight G β₂ x)).symm
  have e3 : num G β₁ * linkZ G β₂ =
      ∫ p, (ret G p.1 * linkWeight G β₁ p.1) * linkWeight G β₂ p.2 ∂G.probHaar.prod G.probHaar :=
    (integral_prod_mul (fun x => ret G x * linkWeight G β₁ x) (linkWeight G β₂)).symm
  have e4 : num G β₁ * linkZ G β₂ =
      ∫ p, linkWeight G β₂ p.1 * (ret G p.2 * linkWeight G β₁ p.2) ∂G.probHaar.prod G.probHaar := by
    rw [mul_comm]
    exact (integral_prod_mul (linkWeight G β₂) (fun x => ret G x * linkWeight G β₁ x)).symm
  have i1 : Integrable (fun p : G.El × G.El => (ret G p.1 * linkWeight G β₂ p.1) * linkWeight G β₁ p.2)
      (G.probHaar.prod G.probHaar) := integrable_two G
    (((cr.comp continuous_fst).mul (cw₂.comp continuous_fst)).mul (cw₁.comp continuous_snd))
  have i2 : Integrable (fun p : G.El × G.El => linkWeight G β₁ p.1 * (ret G p.2 * linkWeight G β₂ p.2))
      (G.probHaar.prod G.probHaar) := integrable_two G
    ((cw₁.comp continuous_fst).mul ((cr.comp continuous_snd).mul (cw₂.comp continuous_snd)))
  have i3 : Integrable (fun p : G.El × G.El => (ret G p.1 * linkWeight G β₁ p.1) * linkWeight G β₂ p.2)
      (G.probHaar.prod G.probHaar) := integrable_two G
    (((cr.comp continuous_fst).mul (cw₁.comp continuous_fst)).mul (cw₂.comp continuous_snd))
  have i4 : Integrable (fun p : G.El × G.El => linkWeight G β₂ p.1 * (ret G p.2 * linkWeight G β₁ p.2))
      (G.probHaar.prod G.probHaar) := integrable_two G
    ((cw₂.comp continuous_fst).mul ((cr.comp continuous_snd).mul (cw₁.comp continuous_snd)))
  have key : 0 ≤ ∫ p, (ret G p.1 - ret G p.2) *
      (linkWeight G β₂ p.1 * linkWeight G β₁ p.2 - linkWeight G β₁ p.1 * linkWeight G β₂ p.2)
        ∂G.probHaar.prod G.probHaar :=
    integral_nonneg fun p => two_copy_nonneg G h p.1 p.2
  have hexp : ∀ p : G.El × G.El, (ret G p.1 - ret G p.2) *
      (linkWeight G β₂ p.1 * linkWeight G β₁ p.2 - linkWeight G β₁ p.1 * linkWeight G β₂ p.2) =
        ((ret G p.1 * linkWeight G β₂ p.1) * linkWeight G β₁ p.2 +
          linkWeight G β₁ p.1 * (ret G p.2 * linkWeight G β₂ p.2)) -
        ((ret G p.1 * linkWeight G β₁ p.1) * linkWeight G β₂ p.2 +
          linkWeight G β₂ p.1 * (ret G p.2 * linkWeight G β₁ p.2)) := fun p => by ring
  have i12 : Integrable (fun p : G.El × G.El => (ret G p.1 * linkWeight G β₂ p.1) * linkWeight G β₁ p.2 +
      linkWeight G β₁ p.1 * (ret G p.2 * linkWeight G β₂ p.2)) (G.probHaar.prod G.probHaar) := i1.add i2
  have i34 : Integrable (fun p : G.El × G.El => (ret G p.1 * linkWeight G β₁ p.1) * linkWeight G β₂ p.2 +
      linkWeight G β₂ p.1 * (ret G p.2 * linkWeight G β₁ p.2)) (G.probHaar.prod G.probHaar) := i3.add i4
  simp_rw [hexp] at key
  rw [integral_sub i12 i34, integral_add i1 i2, integral_add i3 i4, ← e1, ← e2, ← e3, ← e4] at key
  linarith

/-- **The letter does not decrease as the coupling grows.** -/
theorem letter_mono {β₁ β₂ : ℝ} (h0 : 0 ≤ β₁) (h : β₁ ≤ β₂) : letter G β₁ ≤ letter G β₂ := by
  rw [letter_eq_num_div, letter_eq_num_div,
    div_le_div_iff₀ (linkZ_pos G h0) (linkZ_pos G (h0.trans h))]
  exact num_mul_linkZ_le G h

theorem monotoneOn_letter : MonotoneOn (letter G) (Ici 0) := fun _ h₁ _ _ h => letter_mono G h₁ h

/-! ### The letter comes as close to one as one likes -/

/-- The numerator is the vacuum weight minus the integral of the price against the weight. -/
lemma num_eq (β : ℝ) :
    num G β = linkZ G β - ∫ g, G.price g * linkWeight G β g ∂G.probHaar := by
  have hw : Integrable (fun g => linkWeight G β g) G.probHaar :=
    integrable_of_continuous G (continuous_linkWeight G β)
  have hp : Integrable (fun g => G.price g * linkWeight G β g) G.probHaar :=
    integrable_of_continuous G (G.continuous_price.mul (continuous_linkWeight G β))
  unfold linkZ
  rw [← integral_sub hw hp]
  unfold num ret
  congr 1
  funext g
  ring

/-- **For every `t < 1` some coupling `β ≥ 0` has `letter β ≥ t`.** -/
theorem exists_letter_ge {t : ℝ} (ht : t < 1) : ∃ β, 0 ≤ β ∧ t ≤ letter G β := by
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = (1 - t) / 2 := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  obtain ⟨U, hU⟩ : ∃ U : Set G.El, U = {g | G.price g < δ / 2} := ⟨_, rfl⟩
  have hUo : IsOpen U := by rw [hU]; exact isOpen_lt G.continuous_price continuous_const
  have h1 : (1 : G.El) ∈ U := by
    rw [hU]
    show G.price 1 < δ / 2
    rw [G.price_one]
    linarith
  have hm : 0 < G.probHaar.real U := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (hUo.measure_ne_zero G.probHaar ⟨1, h1⟩) (measure_ne_top _ _)
  obtain ⟨m, hmdef⟩ : ∃ m : ℝ, m = G.probHaar.real U := ⟨_, rfl⟩
  rw [← hmdef] at hm
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = Real.log (2 / (δ * m)) := ⟨_, rfl⟩
  obtain ⟨β, hβdef⟩ : ∃ β : ℝ, β = (2 / δ) * max 0 c := ⟨_, rfl⟩
  have hβ0 : 0 ≤ β := by rw [hβdef]; exact mul_nonneg (by positivity) (le_max_left _ _)
  have hexpβ : Real.exp (-(β * (δ / 2))) ≤ δ * m / 2 := by
    have e : β * (δ / 2) = max 0 c := by
      rw [hβdef]
      field_simp
    rw [e]
    calc Real.exp (-(max 0 c)) ≤ Real.exp (-c) := Real.exp_le_exp.mpr (by linarith [le_max_right 0 c])
      _ = δ * m / 2 := by
        rw [Real.exp_neg, hc, Real.exp_log (by positivity)]
        field_simp
  refine ⟨β, hβ0, ?_⟩
  have hZ := linkZ_pos G hβ0
  have hw := integrable_of_continuous G (continuous_linkWeight G β)
  -- the vacuum weight is at least `e^{−βδ/2} · m`
  have hlow : Real.exp (-(β * (δ / 2))) * m ≤ linkZ G β := by
    have hind : ∀ g, U.indicator (fun _ => Real.exp (-(β * (δ / 2)))) g ≤ linkWeight G β g := by
      intro g
      by_cases hg : g ∈ U
      · rw [Set.indicator_of_mem hg]
        unfold linkWeight
        rw [Real.exp_le_exp]
        have hp : G.price g < δ / 2 := by rw [hU] at hg; exact hg
        nlinarith
      · rw [Set.indicator_of_notMem hg]
        exact (linkWeight_pos G β g).le
    have hi := integral_mono ((integrable_const _).indicator hUo.measurableSet) hw hind
    rw [integral_indicator_const _ hUo.measurableSet, smul_eq_mul, ← hmdef] at hi
    unfold linkZ
    linarith
  -- the price integral is at most `δ Z + 2 e^{−βδ}`
  have hup : ∫ g, G.price g * linkWeight G β g ∂G.probHaar ≤
      δ * linkZ G β + 2 * Real.exp (-(β * δ)) := by
    have hpt : ∀ g, G.price g * linkWeight G β g ≤ δ * linkWeight G β g + 2 * Real.exp (-(β * δ)) := by
      intro g
      have hp := G.price_range g
      have hwg := linkWeight_pos G β g
      rcases lt_or_ge (G.price g) δ with hlt | hge
      · have h1 : G.price g * linkWeight G β g ≤ δ * linkWeight G β g :=
          mul_le_mul_of_nonneg_right hlt.le hwg.le
        have h2 : 0 ≤ 2 * Real.exp (-(β * δ)) := by positivity
        linarith
      · have hwle : linkWeight G β g ≤ Real.exp (-(β * δ)) := by
          unfold linkWeight
          rw [Real.exp_le_exp]
          nlinarith
        have h1 : G.price g * linkWeight G β g ≤ 2 * Real.exp (-(β * δ)) :=
          mul_le_mul hp.2 hwle hwg.le (by norm_num)
        have h2 : 0 ≤ δ * linkWeight G β g := by positivity
        linarith
    have hpw : Integrable (fun g => G.price g * linkWeight G β g) G.probHaar :=
      integrable_of_continuous G (G.continuous_price.mul (continuous_linkWeight G β))
    have hδw : Integrable (fun g => δ * linkWeight G β g) G.probHaar := hw.const_mul δ
    have hc2 : Integrable (fun _ : G.El => 2 * Real.exp (-(β * δ))) G.probHaar := integrable_const _
    have hi : ∫ g, G.price g * linkWeight G β g ∂G.probHaar ≤
        ∫ g, (δ * linkWeight G β g + 2 * Real.exp (-(β * δ))) ∂G.probHaar :=
      integral_mono hpw (hδw.add hc2) hpt
    rw [integral_add hδw hc2, integral_const_mul, integral_const] at hi
    simpa [linkZ] using hi
  -- `2 e^{−βδ} ≤ δ Z`
  have hsq : 2 * Real.exp (-(β * δ)) ≤ δ * linkZ G β := by
    have e : Real.exp (-(β * δ)) = Real.exp (-(β * (δ / 2))) * Real.exp (-(β * (δ / 2))) := by
      rw [← Real.exp_add]
      ring_nf
    have hpos := Real.exp_pos (-(β * (δ / 2)))
    calc 2 * Real.exp (-(β * δ)) = (2 * Real.exp (-(β * (δ / 2)))) * Real.exp (-(β * (δ / 2))) := by
          rw [e]
          ring
      _ ≤ (δ * m) * Real.exp (-(β * (δ / 2))) := by
          apply mul_le_mul_of_nonneg_right _ hpos.le
          linarith
      _ = δ * (Real.exp (-(β * (δ / 2))) * m) := by ring
      _ ≤ δ * linkZ G β := mul_le_mul_of_nonneg_left hlow hδ0.le
  have ht' : t * linkZ G β = linkZ G β - 2 * (δ * linkZ G β) := by
    rw [hδ]
    ring
  rw [letter_eq_num_div, num_eq, le_div_iff₀ hZ]
  linarith

/-! ### At zero coupling -/

/-- **If the gauge group holds a scalar `ω · 1` with `ω ≠ 1`, then `letter 0 = 0`**: the Haar mean of the trace is
`ω` times itself. -/
theorem letter_zero_eq_zero {z : G.El} {ω : ℂ} (hz : G.mat z = ω • 1) (hω : ω ≠ 1) : letter G 0 = 0 := by
  have htr : ∫ g, (G.mat g).trace ∂G.probHaar = 0 := by
    have h1 : ∫ g, (G.mat (z * g)).trace ∂G.probHaar = ∫ g, (G.mat g).trace ∂G.probHaar :=
      integral_mul_left_eq_self (fun g => (G.mat g).trace) z
    have h2 : ∀ g, (G.mat (z * g)).trace = ω * (G.mat g).trace := fun g => by
      rw [G.mat_mul, hz, Matrix.smul_mul, one_mul, Matrix.trace_smul, smul_eq_mul]
    simp_rw [h2] at h1
    rw [integral_const_mul] at h1
    have h3 : (ω - 1) * ∫ g, (G.mat g).trace ∂G.probHaar = 0 := by rw [sub_mul, h1, one_mul, sub_self]
    exact (mul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr hω)
  have hint : Integrable (fun g => (G.mat g).trace) G.probHaar :=
    integrable_of_continuousC G G.continuous_mat.matrix_trace
  rw [letter_zero]
  simp_rw [ret_eq]
  rw [integral_div]
  have hre : ∫ g, ((G.mat g).trace).re ∂G.probHaar = (∫ g, (G.mat g).trace ∂G.probHaar).re :=
    integral_re hint
  rw [hre, htr, Complex.zero_re, zero_div]

/-- A scalar of modulus one times the identity is unitary. -/
lemma scalar_mem_unitary {d : ℕ} {ω : ℂ} (hω : ω * star ω = 1) :
    ω • (1 : Matrix (Fin d) (Fin d) ℂ) ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_smul, star_one, Matrix.smul_mul, Matrix.mul_smul, mul_one, smul_smul,
    hω, one_smul]

/-- `SU(d)`, `d ≥ 2`, holds the scalar `e^{2πi/d} · 1`, and `e^{2πi/d} ≠ 1`. -/
lemma exists_central_su (n : ℕ) (hn : 1 ≤ n) :
    ∃ (z : (suGauge n).El) (ω : ℂ), (suGauge n).mat z = ω • 1 ∧ ω ≠ 1 := by
  have hprim : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / ((n + 1 : ℕ) : ℂ))) (n + 1) :=
    Complex.isPrimitiveRoot_exp (n + 1) (Nat.succ_ne_zero n)
  obtain ⟨ω, hωdef⟩ : ∃ ω : ℂ, ω = Complex.exp (2 * Real.pi * Complex.I / ((n + 1 : ℕ) : ℂ)) := ⟨_, rfl⟩
  rw [← hωdef] at hprim
  have hne : ω ≠ 1 := hprim.ne_one (by omega)
  have hnorm : ‖ω‖ = 1 := hprim.norm'_eq_one (Nat.succ_ne_zero n)
  have hωs : ω * star ω = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
    norm_num
  have hU := scalar_mem_unitary (d := n + 1) hωs
  have hdet : (ω • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)).det = 1 := by
    rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, hprim.pow_eq_one]
  exact ⟨⟨⟨ω • 1, hU⟩, (mem_suSubgroup n _).mpr hdet⟩, ω, rfl, hne⟩

/-- `U(d)` holds `−1`. -/
lemma exists_central_unitary (n : ℕ) :
    ∃ (z : (unitaryGauge n).El) (ω : ℂ), (unitaryGauge n).mat z = ω • 1 ∧ ω ≠ 1 := by
  have hωs : (-1 : ℂ) * star (-1 : ℂ) = 1 := by simp
  exact ⟨⟨⟨(-1 : ℂ) • 1, scalar_mem_unitary hωs⟩, Subgroup.mem_top _⟩, -1, rfl, by norm_num⟩

/-- **For `SU(d)`, `d ≥ 2`, the letter at zero coupling is zero.** -/
theorem letter_zero_su (n : ℕ) (hn : 1 ≤ n) : letter (suGauge n) 0 = 0 := by
  obtain ⟨z, ω, hz, hω⟩ := exists_central_su n hn
  exact letter_zero_eq_zero _ hz hω

/-- **For `U(d)` the letter at zero coupling is zero.** -/
theorem letter_zero_unitary (n : ℕ) : letter (unitaryGauge n) 0 = 0 := by
  obtain ⟨z, ω, hz, hω⟩ := exists_central_unitary n
  exact letter_zero_eq_zero _ hz hω

/-! ### The coupling -/

/-- **Every value in `[letter 0, 1)` is the letter of a coupling `β ≥ 0`.** -/
theorem exists_letter_eq {t : ℝ} (h0 : letter G 0 ≤ t) (ht : t < 1) : ∃ β, 0 ≤ β ∧ letter G β = t := by
  obtain ⟨B, hB0, hB⟩ := exists_letter_ge G ht
  have hc : ContinuousOn (letter G) (Icc 0 B) := (continuousOn_letter G).mono Icc_subset_Ici_self
  obtain ⟨β, hβ, hβt⟩ := intermediate_value_Icc hB0 hc ⟨h0, hB⟩
  exact ⟨β, hβ.1, hβt⟩

/-- **If `letter 0 = 0`, for every `q > 1` there is a coupling `β_q ≥ 0` with `letter β_q ^ 4 = 1/q`.** -/
theorem exists_letter_pow_four_eq_inv (h0 : letter G 0 = 0) {q : ℝ} (hq : 1 < q) :
    ∃ β, 0 ≤ β ∧ letter G β ^ 4 = q⁻¹ := by
  have hq0 : 0 < q := by linarith
  have ht0 : 0 < q ^ (-(1 / 4 : ℝ)) := Real.rpow_pos_of_pos hq0 _
  have ht1 : q ^ (-(1 / 4 : ℝ)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq (by norm_num)
  obtain ⟨β, hβ0, hβ⟩ := exists_letter_eq G (by rw [h0]; exact ht0.le) ht1
  refine ⟨β, hβ0, ?_⟩
  rw [hβ, ← Real.rpow_natCast, ← Real.rpow_mul hq0.le]
  norm_num [Real.rpow_neg_one]

theorem exists_letter_su (n : ℕ) (hn : 1 ≤ n) {q : ℝ} (hq : 1 < q) :
    ∃ β, 0 ≤ β ∧ letter (suGauge n) β ^ 4 = q⁻¹ :=
  exists_letter_pow_four_eq_inv _ (letter_zero_su n hn) hq

theorem exists_letter_unitary (n : ℕ) {q : ℝ} (hq : 1 < q) :
    ∃ β, 0 ≤ β ∧ letter (unitaryGauge n) β ^ 4 = q⁻¹ :=
  exists_letter_pow_four_eq_inv _ (letter_zero_unitary n) hq

/-! ### The plaquette at that coupling -/

open YM.Lattice YM.Slice YangMills.PlaquetteDecay

/-- **For `SU(d)`, `d ≥ 2`, and every `q > 1` there is a coupling at which `t` kinetic steps multiply the plaquette
by exactly `q^{−t}` relative to the vacuum**, on every torus of side at least two and for every slice: the condition
of `plaquette_decay_flip` is met. -/
theorem plaquette_decay_flip_su (d : ℕ) (hd : 1 ≤ d) {q : ℝ} (hq : 1 < q) :
    ∃ β, 0 ≤ β ∧ ∀ {n : Side} (a : Axis), 1 < n.val → ∀ (f : SmallFace a n) (t : ℕ)
      (X : Leaf (suGauge d) a n),
      (kinStep (suGauge d) a β)^[t] (plaq (suGauge d) a f) X =
        (kinStep (suGauge d) a β)^[t] (fun _ => (1 : ℂ)) X * ((q⁻¹ : ℝ) : ℂ) ^ t *
          plaq (suGauge d) a f X := by
  obtain ⟨β, hβ0, hβ⟩ := exists_letter_su d hd hq
  exact ⟨β, hβ0, fun a hn f t X => plaquette_decay_flip _ a (scalarCommutant_suGauge d) hβ0 hn f t X hβ⟩

/-- The same for `U(d)`. -/
theorem plaquette_decay_flip_unitary (d : ℕ) {q : ℝ} (hq : 1 < q) :
    ∃ β, 0 ≤ β ∧ ∀ {n : Side} (a : Axis), 1 < n.val → ∀ (f : SmallFace a n) (t : ℕ)
      (X : Leaf (unitaryGauge d) a n),
      (kinStep (unitaryGauge d) a β)^[t] (plaq (unitaryGauge d) a f) X =
        (kinStep (unitaryGauge d) a β)^[t] (fun _ => (1 : ℂ)) X * ((q⁻¹ : ℝ) : ℂ) ^ t *
          plaq (unitaryGauge d) a f X := by
  obtain ⟨β, hβ0, hβ⟩ := exists_letter_unitary d hq
  exact ⟨β, hβ0, fun a hn f t X =>
    plaquette_decay_flip _ a (scalarCommutant_unitaryGauge d) hβ0 hn f t X hβ⟩

/-! ### The loss of the plaquette word (1c) -/

variable {G}

/-- The plaquette after `k` kinetic steps, relative to the vacuum after `k` steps. -/
def relPlaq (a : Axis) {n : Side} (β : ℝ) (f : SmallFace a n) (X : Leaf G a n) (k : ℕ) : ℂ :=
  (kinStep G a β)^[k] (plaq G a f) X / (kinStep G a β)^[k] (fun _ => (1 : ℂ)) X

/-- **Relative to the vacuum, `k` steps give `letter^{4k}` times the plaquette.** -/
theorem relPlaq_eq (hirr : ScalarCommutant G) {β : ℝ} (hβ : 0 ≤ β) (a : Axis) {n : Side} (hn : 1 < n.val)
    (f : SmallFace a n) (X : Leaf G a n) (k : ℕ) :
    relPlaq a β f X k = (letter G β : ℂ) ^ (4 * k) * plaq G a f X := by
  have hv : (kinStep G a β)^[k] (fun _ : Leaf G a n => (1 : ℂ)) X ≠ 0 := by
    simp only [kinStep_iterate_one, vacuumWeight]
    exact pow_ne_zero _ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (linkZ_pos G hβ).ne'))
  unfold relPlaq
  rw [plaquette_decay G a hirr hβ hn f k X, mul_assoc, mul_div_cancel_left₀ _ hv]

/-- **The loss of the plaquette word over the step `k`**, in the sense of `LossContraction.lean`. -/
def plaqLoss (a : Axis) {n : Side} (β : ℝ) (f : SmallFace a n) (X : Leaf G a n) (k : ℕ) : ℝ :=
  (relPlaq a β f X k).re - (relPlaq a β f X (k + 1)).re

theorem plaqLoss_eq (hirr : ScalarCommutant G) {β : ℝ} (hβ : 0 ≤ β) (a : Axis) {n : Side} (hn : 1 < n.val)
    (f : SmallFace a n) (X : Leaf G a n) (k : ℕ) :
    plaqLoss a β f X k = letter G β ^ (4 * k) * (1 - letter G β ^ 4) * (plaq G a f X).re := by
  unfold plaqLoss
  rw [relPlaq_eq hirr hβ a hn f X k, relPlaq_eq hirr hβ a hn f X (k + 1), ← Complex.ofReal_pow,
    ← Complex.ofReal_pow, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  ring

/-- **The loss of the plaquette word contracts by `letter⁴` at every step**, with equality. -/
theorem plaqLoss_succ (hirr : ScalarCommutant G) {β : ℝ} (hβ : 0 ≤ β) (a : Axis) {n : Side} (hn : 1 < n.val)
    (f : SmallFace a n) (X : Leaf G a n) (k : ℕ) :
    plaqLoss a β f X (k + 1) = letter G β ^ 4 * plaqLoss a β f X k := by
  rw [plaqLoss_eq hirr hβ a hn f X (k + 1), plaqLoss_eq hirr hβ a hn f X k]
  ring

/-- **For `SU(d)`, `d ≥ 2`, and every `q > 1` there is a coupling at which the loss of the plaquette word contracts
by exactly `1/q` at every step.** -/
theorem plaqLoss_su (d : ℕ) (hd : 1 ≤ d) {q : ℝ} (hq : 1 < q) :
    ∃ β, 0 ≤ β ∧ ∀ {n : Side} (a : Axis), 1 < n.val → ∀ (f : SmallFace a n) (X : Leaf (suGauge d) a n)
      (k : ℕ), plaqLoss a β f X (k + 1) = q⁻¹ * plaqLoss a β f X k := by
  obtain ⟨β, hβ0, hβ⟩ := exists_letter_su d hd hq
  refine ⟨β, hβ0, fun a hn f X k => ?_⟩
  rw [plaqLoss_succ (scalarCommutant_suGauge d) hβ0 a hn f X k, hβ]

/-- The same for `U(d)`. -/
theorem plaqLoss_unitary (d : ℕ) {q : ℝ} (hq : 1 < q) :
    ∃ β, 0 ≤ β ∧ ∀ {n : Side} (a : Axis), 1 < n.val → ∀ (f : SmallFace a n) (X : Leaf (unitaryGauge d) a n)
      (k : ℕ), plaqLoss a β f X (k + 1) = q⁻¹ * plaqLoss a β f X k := by
  obtain ⟨β, hβ0, hβ⟩ := exists_letter_unitary d hq
  refine ⟨β, hβ0, fun a hn f X k => ?_⟩
  rw [plaqLoss_succ (scalarCommutant_unitaryGauge d) hβ0 a hn f X k, hβ]

end YangMills.LetterCoupling
