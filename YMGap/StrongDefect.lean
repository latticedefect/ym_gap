import YMGap.InfiniteVolume
import YMGap.StiffnessIteration
import YMGap.WilsonDoubling

/-!
# P3 at the lattice scale: the doubling defect decays at strong coupling (2026-11-22)

Tom, 2026-11-22: "okay so what is next on the proof path", then "Yes, build it" (P3 at the lattice scale first).

`ProofPath.decorrelation_connected` (P3) asks that cells of side `m` with small stiffness give, on every torus of side
`n ≥ Y m`, a doubling defect `D(n) = log Z(n) − log Z(2n)/16` at most `K e^{−n/(Y m)}`, at every coupling. The record
(PLAN, row R8) names R6's strong-coupling results as its lattice-scale analogue. This file proves that analogue for
the doubling defect itself: at small `β ≥ 0`, with no stiffness hypothesis, `D(n)` decays exponentially in `n`.

**The argument.**
* At `β = 0` both partition functions are `1`, so `D(n) = 0` (`bZ_zero`).
* `d/dβ log Z(n) = −⟨E⟩_n` (`hasDerivAt_log_bZ`, differentiating under the integral; `mean_energy_eq` writes the ratio
  as the expectation under `wilsonLaw`).
* By translation invariance (`integral_pE_shift`), `⟨E⟩_n = n⁴ Σ_planes ⟨e⟩_n`, with `e` the energy of the plaquette
  of the plane at the origin (`integral_energy`). The `16` of the defect is `(2n)⁴/n⁴`, so
  `D'(β) = −n⁴ Σ_planes (⟨e⟩_n − ⟨e⟩_{2n})`.
* The plaquette at the origin is an observable of the box `[0, 2)⁴` (`placed_boxE`), and
  `InfiniteVolume.torusMean_sub_le` compares it on the two tori: `|⟨e⟩_n − ⟨e⟩_{2n}| ≤ 8 λ^{m−1} (22/21)^{384}`, with
  `m = ⌊(n − 2)/2⌋` and `λ = 63 (e^{4β} − 1)` (`plaquetteMean_sub_le`).
* The mean value theorem on `[0, β]` closes it.

**What is proved.**
* **`abs_doublingDefect_le`**: for every gauge group, `β ≥ 0` and `n ≥ 2`,
  `|D(n)| ≤ 48 (22/21)^{384} · β · n⁴ · (63 (e^{4β} − 1))^{⌊(n−2)/2⌋ − 1}`.
* **`doublingDefect_le_exp`**: for `63 (e^{4β} − 1) ≤ e^{−4}` (so `β < 10⁻⁴`), `|D(n)| ≤ K e^{−n}` with
  `K = 1152 e^{10} (22/21)^{384}`, on every torus of side `n ≥ 2`. This is the shape of P3's conclusion,
  `D(n) ≤ K e^{−n/(Y m)}`, at `m = Y = 1`.
* **`stiffDecorrelationAt_of_above`**: P3's statement `StiffDecorrelationAt g θ Y K` follows, with `Y ≥ 1` and the
  constant `max K K₀`, from the same decay at the couplings **outside** `SmallCoupling` alone. Below the range the
  decay needs no stiffness, so P3 is open only above `β ≈ 7·10⁻⁵`.

**What it is not.** It is not P3. P3 gets the decay from small *stiffness* at a cell side `m`, at *every* coupling,
and the family's couplings are far above `10⁻⁴`. What this file fixes is the far end of the stiffness route: once the
effective coupling at some scale is this small, the defect decays at that scale. The lifted step (small stiffness at
side `m` gives the cell's conditional law near Haar, then this argument at scale `m`) is the new mathematics P3 needs.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 400

noncomputable section

namespace YangMills.StrongDefect

open MeasureTheory YangMills.WilsonDoubling
open scoped BigOperators

/-! ## 1. The coupling derivative of a partition function -/

section Abstract

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

/-- The partition function in the coupling, `Z(β) = ∫ e^{−β E}`. -/
def bZ (E : Ω → ℝ) (β : ℝ) : ℝ := ∫ x, Real.exp (-β * E x) ∂μ

variable [IsFiniteMeasure μ] {E : Ω → ℝ}

lemma exp_neg_mul_le {B : ℝ} (hB : ∀ x, |E x| ≤ B) (b c : ℝ) (hb : |b| ≤ c) (x : Ω) :
    Real.exp (-b * E x) ≤ Real.exp (c * B) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB x)
  refine Real.exp_le_exp.mpr ?_
  calc -b * E x = -(b * E x) := by ring
    _ ≤ |b * E x| := neg_le_abs _
    _ = |b| * |E x| := abs_mul _ _
    _ ≤ c * B := mul_le_mul hb (hB x) (abs_nonneg _) ((abs_nonneg b).trans hb)

lemma integrable_exp_mul (hE : Measurable E) {B : ℝ} (hB : ∀ x, |E x| ≤ B) (β : ℝ) :
    Integrable (fun x => Real.exp (-β * E x)) μ :=
  Integrable.of_bound (Real.continuous_exp.measurable.comp (measurable_const.mul hE)).aestronglyMeasurable
    (Real.exp (|β| * B)) (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact exp_neg_mul_le hB β |β| le_rfl x)

/-- **The coupling derivative of the partition function**, under the integral: `Z'(β) = ∫ −E e^{−βE}`. -/
theorem hasDerivAt_bZ (hE : Measurable E) {B : ℝ} (hB : ∀ x, |E x| ≤ B) (β : ℝ) :
    HasDerivAt (bZ μ E) (∫ x, -E x * Real.exp (-β * E x) ∂μ) β := by
  have hmeas : ∀ b : ℝ, Measurable fun x => Real.exp (-b * E x) := fun b =>
    Real.continuous_exp.measurable.comp (measurable_const.mul hE)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun b x => Real.exp (-b * E x)) (F' := fun b x => -E x * Real.exp (-b * E x))
    (x₀ := β) (s := Metric.ball β 1) (bound := fun _ => B * Real.exp ((|β| + 1) * B))
    (Metric.ball_mem_nhds β one_pos)
    (Filter.Eventually.of_forall fun b => (hmeas b).aestronglyMeasurable)
    (integrable_exp_mul μ hE hB β) (hE.neg.mul (hmeas β)).aestronglyMeasurable ?_ (integrable_const _) ?_).2
  · refine ae_of_all _ fun x b hb => ?_
    have hb' : |b| ≤ |β| + 1 := by
      have h1 := Metric.mem_ball.mp hb
      rw [Real.dist_eq] at h1
      have h2 := abs_sub_abs_le_abs_sub b β
      linarith
    rw [norm_mul, norm_neg, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul (hB x) (exp_neg_mul_le hB b _ hb' x) (Real.exp_pos _).le ((abs_nonneg _).trans (hB x))
  · refine ae_of_all _ fun x b _ => ?_
    exact ((hasDerivAt_neg b).mul_const (E x)).exp.congr_deriv (by ring)

variable [NeZero μ]

lemma bZ_pos (hE : Measurable E) {B : ℝ} (hB : ∀ x, |E x| ≤ B) (β : ℝ) : 0 < bZ μ E β :=
  integral_exp_pos (integrable_exp_mul μ hE hB β)

/-- **The coupling derivative of `log Z`**: `(log Z)'(β) = Z'(β)/Z(β)`. -/
theorem hasDerivAt_log_bZ (hE : Measurable E) {B : ℝ} (hB : ∀ x, |E x| ≤ B) (β : ℝ) :
    HasDerivAt (fun b => Real.log (bZ μ E b)) ((∫ x, -E x * Real.exp (-β * E x) ∂μ) / bZ μ E β) β :=
  (hasDerivAt_bZ μ hE hB β).log (bZ_pos μ hE hB β).ne'

omit [NeZero μ] in
lemma bZ_zero [IsProbabilityMeasure μ] : bZ μ E 0 = 1 := by
  simp [bZ]

end Abstract

/-! ## 2. On the lattice: the energy, one plaquette at a time -/

section Lattice

variable {g : GaugeGroup}

/-- The energy of one plaquette: their `price` of the public plaquette. -/
def pE {l : ℕ+} (p : Site l × Directions) (U : Configuration g l) : ℝ :=
  g.core.price (plaquette U p.1 p.2.val.1 p.2.val.2)

lemma wilsonEnergy_eq_sum {l : ℕ+} (U : Configuration g l) : wilsonEnergy U = ∑ p, pE p U :=
  Finset.sum_congr rfl fun _ _ => rfl

lemma continuous_plaquette {l : ℕ+} (x : Site l) (i j : Axis) :
    Continuous fun U : Configuration g l => plaquette U x i j := by
  unfold plaquette
  fun_prop

lemma continuous_pE {l : ℕ+} (p : Site l × Directions) : Continuous (pE (g := g) p) :=
  g.core.continuous_price.comp (continuous_plaquette _ _ _)

lemma abs_pE_le {l : ℕ+} (p : Site l × Directions) (U : Configuration g l) : |pE p U| ≤ 2 := by
  have h := g.core.price_range (plaquette U p.1 p.2.val.1 p.2.val.2)
  unfold pE
  rw [abs_of_nonneg h.1]
  exact h.2

lemma abs_wilsonEnergy_le {l : ℕ+} (U : Configuration g l) :
    |wilsonEnergy U| ≤ 2 * Fintype.card (Site l × Directions) := by
  rw [wilsonEnergy_eq_sum]
  calc |∑ p, pE p U| ≤ ∑ p, |pE p U| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p : Site l × Directions, (2 : ℝ) := Finset.sum_le_sum fun p _ => abs_pE_le p U
    _ = 2 * Fintype.card (Site l × Directions) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

/-- **Their partition function is the public one**: `Z(n) = ∫ e^{−β E}` over the product of Haar measures. -/
lemma partition_eq (β : ℝ) (l : ℕ+) :
    YM.Wilson.partition g.core l β
      = bZ (Measure.pi fun _ : Site l × Axis => coreHaar g) (wilsonEnergy (g := g) (l := l)) β := by
  unfold YM.Wilson.partition YM.Wilson.bare YM.Wilson.prior bZ
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  exact congrArg (fun t => Real.exp (-β * t)) (energy_eq (g := g) U).symm

/-- **The derivative of `log Z` is minus the mean energy** under `wilsonLaw`. -/
lemma mean_energy_eq (β : ℝ) (l : ℕ+) :
    (∫ U, -wilsonEnergy U * Real.exp (-β * wilsonEnergy U) ∂(Measure.pi fun _ : Site l × Axis => coreHaar g))
        / bZ (Measure.pi fun _ : Site l × Axis => coreHaar g) (wilsonEnergy (g := g) (l := l)) β
      = -(∫ U, (wilsonEnergy U : ℂ) ∂wilsonLaw g l β (coreHaar g)).re := by
  rw [integral_wilsonLaw_eq]
  have hfun : (fun U : Configuration g l =>
      ((Real.exp (-β * wilsonEnergy U) / ∫ V : Configuration g l, Real.exp (-β * wilsonEnergy V)
        ∂(Measure.pi fun _ : Site l × Axis => coreHaar g) : ℝ) : ℂ) * (wilsonEnergy U : ℂ))
      = fun U => ((Real.exp (-β * wilsonEnergy U) / bZ (Measure.pi fun _ : Site l × Axis => coreHaar g)
          (wilsonEnergy (g := g) (l := l)) β * wilsonEnergy U : ℝ) : ℂ) := by
    funext U
    push_cast
    rfl
  rw [hfun, integral_complex_ofReal, Complex.ofReal_re, ← integral_neg, ← integral_div]
  congr 1
  funext U
  ring

/-- **Translation invariance**: every plaquette of a plane has the mean of the one at the origin. -/
lemma integral_pE_shift (β : ℝ) {l : ℕ+} (x : Site l) (d : Directions) :
    ∫ U, (pE (x, d) U : ℂ) ∂wilsonLaw g l β (coreHaar g)
      = ∫ U, (pE ((0 : Site l), d) U : ℂ) ∂wilsonLaw g l β (coreHaar g) := by
  have h := integral_wilsonLaw_shiftConfig β (coreHaar g) x (fun U => (pE ((0 : Site l), d) U : ℂ))
    (Complex.measurable_ofReal.comp (continuous_pE _).measurable)
  rw [← h]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  simp only [pE, plaquette_shiftConfig, zero_add]

/-- The mean energy of the plaquette of the plane `d` at the origin. -/
def mE (β : ℝ) (l : ℕ+) (d : Directions) : ℂ :=
  ∫ U, (pE ((0 : Site l), d) U : ℂ) ∂wilsonLaw g l β (coreHaar g)

lemma card_site (l : ℕ+) : Fintype.card (Site l) = l.val ^ 4 := by
  simp [Site, ZMod.card]

/-- **The mean energy is `n⁴` times the sum over the planes of the plaquette at the origin.** -/
lemma integral_energy (β : ℝ) (l : ℕ+) :
    ∫ U, (wilsonEnergy U : ℂ) ∂wilsonLaw g l β (coreHaar g)
      = (((l.val : ℝ) ^ 4 : ℝ) : ℂ) * ∑ d, mE (g := g) β l d := by
  haveI := isProbabilityMeasure_wilsonLaw (g := g) (l := l) β (coreHaar g)
  have hint : ∀ p : Site l × Directions,
      Integrable (fun U : Configuration g l => (pE p U : ℂ)) (wilsonLaw g l β (coreHaar g)) := fun p =>
    Integrable.of_bound (Complex.continuous_ofReal.comp (continuous_pE p)).aestronglyMeasurable 2
      (ae_of_all _ fun U => by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_pE_le p U)
  have hsum : (fun U : Configuration g l => (wilsonEnergy U : ℂ)) = fun U => ∑ p, (pE p U : ℂ) := by
    funext U
    rw [wilsonEnergy_eq_sum, Complex.ofReal_sum]
  rw [hsum, integral_finsetSum _ fun p _ => hint p, Fintype.sum_prod_type]
  rw [Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun d _ => integral_pE_shift β x d]
  rw [Finset.sum_const, Finset.card_univ, card_site, nsmul_eq_mul]
  unfold mE
  push_cast
  ring

/-! ## 3. The plaquette at the origin as an observable of a box -/

/-- The corner `e_i` of the box `[0, 2)⁴`. -/
def corner (i : Axis) : Axis → Fin 2 := fun k => if k = i then 1 else 0

lemma obsEmb_zero (l : ℕ+) (j : Axis) : obsEmb l 2 0 ((fun _ => 0), j) = ((0 : Site l), j) := by
  refine Prod.ext (funext fun k => ?_) rfl
  simp [obsEmb]

lemma obsEmb_corner (l : ℕ+) (i j : Axis) :
    obsEmb l 2 0 (corner i, j) = ((0 : Site l) + Pi.single i 1, j) := by
  refine Prod.ext (funext fun k => ?_) rfl
  by_cases hk : k = i
  · subst hk
    simp [obsEmb, corner]
  · simp [obsEmb, corner, hk]

/-- The plaquette of the plane `d` at the origin, read from the links of the box `[0, 2)⁴`. -/
def boxPlaq (d : Directions) (V : BoxLink 2 → g.image) : g.image :=
  V ((fun _ => 0), d.val.1) * (V (corner d.val.1, d.val.2)
    * ((V (corner d.val.2, d.val.1))⁻¹ * (V ((fun _ => 0), d.val.2))⁻¹))

/-- **The energy of the plaquette of the plane `d` at the origin, as an observable of the box `[0, 2)⁴`.** -/
def boxE (d : Directions) (V : BoxLink 2 → g.image) : ℂ := (g.core.price (boxPlaq d V) : ℂ)

lemma placed_boxE (l : ℕ+) (d : Directions) (U : Configuration g l) :
    placed l 2 0 (boxE d) U = (pE ((0 : Site l), d) U : ℂ) := by
  simp only [placed, boxE, boxPlaq, pE, plaquette, obsEmb_zero, obsEmb_corner]

lemma measurable_boxE (d : Directions) : Measurable (boxE (g := g) d) := by
  have hp : Continuous (boxPlaq (g := g) d) := by
    unfold boxPlaq
    fun_prop
  exact (Complex.continuous_ofReal.comp (g.core.continuous_price.comp hp)).measurable

lemma norm_boxE_le (d : Directions) (V : BoxLink 2 → g.image) : ‖boxE d V‖ ≤ 2 := by
  unfold boxE
  rw [Complex.norm_real, Real.norm_eq_abs]
  have h := g.core.price_range (boxPlaq d V)
  rw [abs_of_nonneg h.1]
  exact h.2

lemma mE_eq_torusMean (β : ℝ) (l : ℕ+) (d : Directions) :
    mE (g := g) β l d = torusMean β (coreHaar g) 2 (boxE d) l := by
  unfold mE torusMean
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  exact (placed_boxE l d U).symm

lemma card_boxLink : Fintype.card (BoxLink 2) = 64 := by
  simp [BoxLink, Fintype.card_prod]

/-- **One plaquette on two tori**: `|⟨e⟩_n − ⟨e⟩_{2n}| ≤ 8 λ^{m−1} (22/21)^{384}`, `m = ⌊(n − 2)/2⌋`,
`λ = 63 (e^{4|β|} − 1)`. -/
theorem plaquetteMean_sub_le (β : ℝ) (n : ℕ+) (hn : 2 ≤ n.val) (d : Directions) :
    ‖mE (g := g) β n d - mE (g := g) β (2 * n) d‖
      ≤ 8 * (63 * (Real.exp (4 * |β|) - 1)) ^ ((n.val - 2) / 2 - 1) * (1 + 1 / 21 : ℝ) ^ 384 := by
  rw [mE_eq_torusMean, mE_eq_torusMean]
  have h := torusMean_sub_le (coreHaar g) β 2 ((n.val - 2) / 2) (boxE d) (measurable_boxE d) 2
    (norm_boxE_le d) n (2 * n) (by omega) (by rw [PNat.mul_coe]; simp only [PNat.val_ofNat]; omega)
  rw [card_boxLink] at h
  convert h using 2
  ring

end Lattice

/-! ## 4. The doubling defect -/

section Defect

open StiffnessDoor

variable {g : GaugeGroup}

lemma card_directions : Fintype.card Directions = 6 := by decide

/-- **The doubling defect at strong coupling.** For every gauge group, every `β ≥ 0` and every side `n ≥ 2`:
`|D(n)| ≤ 48 (22/21)^{384} · β · n⁴ · (63 (e^{4β} − 1))^{⌊(n − 2)/2⌋ − 1}`. -/
theorem abs_doublingDefect_le (n : ℕ+) (hn : 2 ≤ n.val) {β : ℝ} (hβ : 0 ≤ β) :
    |doublingDefect g n β|
      ≤ 48 * (1 + 1 / 21 : ℝ) ^ 384 * β * (n.val : ℝ) ^ 4
        * (63 * (Real.exp (4 * β) - 1)) ^ ((n.val - 2) / 2 - 1) := by
  set k := (n.val - 2) / 2 - 1 with hk
  set μn := (Measure.pi fun _ : Site n × Axis => coreHaar g) with hμn
  set μ2 := (Measure.pi fun _ : Site (2 * n) × Axis => coreHaar g) with hμ2
  have hBn := abs_wilsonEnergy_le (g := g) (l := n)
  have hB2 := abs_wilsonEnergy_le (g := g) (l := 2 * n)
  have hmn : Measurable (wilsonEnergy (g := g) (l := n)) := continuous_wilsonEnergy.measurable
  have hm2 : Measurable (wilsonEnergy (g := g) (l := 2 * n)) := continuous_wilsonEnergy.measurable
  -- the defect as a function of the coupling, and its derivative
  let F : ℝ → ℝ := fun b => Real.log (bZ μn wilsonEnergy b) - Real.log (bZ μ2 wilsonEnergy b) / 16
  let F' : ℝ → ℝ := fun b =>
    -(∫ U, (wilsonEnergy U : ℂ) ∂wilsonLaw g n b (coreHaar g)).re
      - -(∫ U, (wilsonEnergy U : ℂ) ∂wilsonLaw g (2 * n) b (coreHaar g)).re / 16
  have hF : ∀ b, HasDerivAt F (F' b) b := by
    intro b
    have h1 := hasDerivAt_log_bZ μn hmn hBn b
    have h2 := hasDerivAt_log_bZ μ2 hm2 hB2 b
    rw [mean_energy_eq] at h1 h2
    exact h1.sub (h2.div_const 16)
  have hDF : doublingDefect g n β = F β := by
    unfold doublingDefect
    rw [partition_eq, partition_eq]
  have hF0 : F 0 = 0 := by
    show Real.log (bZ μn wilsonEnergy 0) - Real.log (bZ μ2 wilsonEnergy 0) / 16 = 0
    rw [bZ_zero, bZ_zero, Real.log_one]
    ring
  -- the derivative, plane by plane
  have hbound : ∀ b ∈ Set.Ico (0 : ℝ) β, ‖F' b‖ ≤ 48 * (1 + 1 / 21 : ℝ) ^ 384 * (n.val : ℝ) ^ 4
      * (63 * (Real.exp (4 * β) - 1)) ^ k := by
    intro b hb
    have hb0 : 0 ≤ b := hb.1
    have hF'eq : F' b = -((n.val : ℝ) ^ 4
        * ((∑ d, mE (g := g) b n d).re - (∑ d, mE (g := g) b (2 * n) d).re)) := by
      show -(∫ U, (wilsonEnergy U : ℂ) ∂wilsonLaw g n b (coreHaar g)).re
          - -(∫ U, (wilsonEnergy U : ℂ) ∂wilsonLaw g (2 * n) b (coreHaar g)).re / 16 = _
      rw [integral_energy, integral_energy, Complex.re_ofReal_mul, Complex.re_ofReal_mul, PNat.mul_coe]
      push_cast
      ring
    have hl0 : 0 ≤ 63 * (Real.exp (4 * |b|) - 1) := by
      have := Real.one_le_exp (by positivity : (0 : ℝ) ≤ 4 * |b|)
      linarith
    have hl : 63 * (Real.exp (4 * |b|) - 1) ≤ 63 * (Real.exp (4 * β) - 1) := by
      rw [abs_of_nonneg hb0]
      have := Real.exp_le_exp.mpr (by linarith [hb.2] : 4 * b ≤ 4 * β)
      linarith
    have hdiff : ‖(∑ d, mE (g := g) b n d) - ∑ d, mE (g := g) b (2 * n) d‖
        ≤ 48 * (63 * (Real.exp (4 * β) - 1)) ^ k * (1 + 1 / 21 : ℝ) ^ 384 := by
      rw [← Finset.sum_sub_distrib]
      calc ‖∑ d, (mE (g := g) b n d - mE (g := g) b (2 * n) d)‖
          ≤ ∑ d, ‖mE (g := g) b n d - mE (g := g) b (2 * n) d‖ := norm_sum_le _ _
        _ ≤ ∑ _d : Directions, 8 * (63 * (Real.exp (4 * |b|) - 1)) ^ k * (1 + 1 / 21 : ℝ) ^ 384 :=
            Finset.sum_le_sum fun d _ => plaquetteMean_sub_le b n hn d
        _ = 48 * (63 * (Real.exp (4 * |b|) - 1)) ^ k * (1 + 1 / 21 : ℝ) ^ 384 := by
            rw [Finset.sum_const, Finset.card_univ, card_directions, nsmul_eq_mul]
            push_cast
            ring
        _ ≤ 48 * (63 * (Real.exp (4 * β) - 1)) ^ k * (1 + 1 / 21 : ℝ) ^ 384 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl0 hl k) (by norm_num))
              (by positivity)
    rw [hF'eq, Real.norm_eq_abs, abs_neg, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n.val : ℝ) ^ 4),
      ← Complex.sub_re]
    calc (n.val : ℝ) ^ 4 * |((∑ d, mE (g := g) b n d) - ∑ d, mE (g := g) b (2 * n) d).re|
        ≤ (n.val : ℝ) ^ 4 * ‖(∑ d, mE (g := g) b n d) - ∑ d, mE (g := g) b (2 * n) d‖ :=
          mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by positivity)
      _ ≤ (n.val : ℝ) ^ 4 * (48 * (63 * (Real.exp (4 * β) - 1)) ^ k * (1 + 1 / 21 : ℝ) ^ 384) :=
          mul_le_mul_of_nonneg_left hdiff (by positivity)
      _ = 48 * (1 + 1 / 21 : ℝ) ^ 384 * (n.val : ℝ) ^ 4 * (63 * (Real.exp (4 * β) - 1)) ^ k := by ring
  -- the mean value theorem on [0, β]
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' (f := F) (f' := F') (a := 0) (b := β)
    (fun x _ => (hF x).hasDerivWithinAt) hbound β ⟨hβ, le_rfl⟩
  calc |doublingDefect g n β| = ‖F β - F 0‖ := by rw [hDF, hF0, sub_zero, Real.norm_eq_abs]
    _ ≤ 48 * (1 + 1 / 21 : ℝ) ^ 384 * (n.val : ℝ) ^ 4 * (63 * (Real.exp (4 * β) - 1)) ^ k * (β - 0) := hmvt
    _ = _ := by ring

/-- **The doubling defect decays exponentially at strong coupling.** For `63 (e^{4β} − 1) ≤ e^{−4}` (so
`0 ≤ β < 10⁻⁴`), on every torus of side `n ≥ 2`: `|D(n)| ≤ 1152 e^{10} (22/21)^{384} e^{−n}`. -/
theorem doublingDefect_le_exp (n : ℕ+) (hn : 2 ≤ n.val) {β : ℝ} (hβ : 0 ≤ β)
    (hsmall : 63 * (Real.exp (4 * β) - 1) ≤ Real.exp (-4)) :
    |doublingDefect g n β| ≤ 1152 * Real.exp 10 * (1 + 1 / 21 : ℝ) ^ 384 * Real.exp (-(n.val : ℝ)) := by
  set k := (n.val - 2) / 2 - 1 with hk
  set c : ℝ := (1 + 1 / 21 : ℝ) ^ 384 with hc
  have hc0 : 0 ≤ c := by positivity
  have hl0 : 0 ≤ 63 * (Real.exp (4 * β) - 1) := by
    have := Real.one_le_exp (by positivity : (0 : ℝ) ≤ 4 * β)
    linarith
  have hβ1 : β ≤ 1 := by
    have h1 := Real.add_one_le_exp (4 * β)
    have h2 : Real.exp (-4) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    linarith
  have hkn : (2 * n.val : ℝ) ≤ 4 * k + 10 := by
    have : 2 * n.val ≤ 4 * k + 10 := by omega
    exact_mod_cast this
  have hpowk : (63 * (Real.exp (4 * β) - 1)) ^ k ≤ Real.exp (-(4 * k)) := by
    refine (pow_le_pow_left₀ hl0 hsmall k).trans (le_of_eq ?_)
    rw [← Real.exp_nat_mul]
    ring_nf
  have hn4 : (n.val : ℝ) ^ 4 ≤ 24 * Real.exp n.val := by
    have h := Real.pow_div_factorial_le_exp _ (Nat.cast_nonneg (n.val)) 4
    have h24 : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
    rw [h24, div_le_iff₀ (by norm_num)] at h
    linarith
  have h1 : β * (n.val : ℝ) ^ 4 * (63 * (Real.exp (4 * β) - 1)) ^ k
      ≤ 1 * (24 * Real.exp n.val) * Real.exp (-(4 * k)) :=
    mul_le_mul (mul_le_mul hβ1 hn4 (by positivity) zero_le_one) hpowk (pow_nonneg hl0 k) (by positivity)
  calc |doublingDefect g n β|
      ≤ 48 * c * β * (n.val : ℝ) ^ 4 * (63 * (Real.exp (4 * β) - 1)) ^ k := abs_doublingDefect_le n hn hβ
    _ = 48 * c * (β * (n.val : ℝ) ^ 4 * (63 * (Real.exp (4 * β) - 1)) ^ k) := by ring
    _ ≤ 48 * c * (1 * (24 * Real.exp n.val) * Real.exp (-(4 * k))) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 1152 * c * Real.exp ((n.val : ℝ) + -(4 * k)) := by rw [Real.exp_add]; ring
    _ ≤ 1152 * c * Real.exp (10 + -(n.val : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
    _ = 1152 * Real.exp 10 * c * Real.exp (-(n.val : ℝ)) := by rw [Real.exp_add]; ring

/-- The strong-coupling range of this file: `63 (e^{4β} − 1) ≤ e^{−4}`. -/
def SmallCoupling (β : ℝ) : Prop := 63 * (Real.exp (4 * β) - 1) ≤ Real.exp (-4)

/-- The constant of `doublingDefect_le_exp`. -/
def defectConst : ℝ := 1152 * Real.exp 10 * (1 + 1 / 21 : ℝ) ^ 384

lemma defectConst_pos : 0 < defectConst := by unfold defectConst; positivity

/-- **P3 is open only above the strong-coupling range.** If cells of side `m` with stiffness `θ` give the decay of
the doubling defect at every coupling outside `SmallCoupling`, with a factor `Y ≥ 1`, then `StiffDecorrelationAt`
holds at every coupling, with the constant `max K defectConst`: below the range the decay needs no stiffness. -/
theorem stiffDecorrelationAt_of_above {θ Y K : ℝ} (hY : 1 ≤ Y)
    (h : ∀ β : ℝ, 0 ≤ β → ¬ SmallCoupling β → ∀ m : ℕ, 2 ≤ m → StiffnessIteration.StiffAt g β m θ →
      ∀ n : YM.Lattice.Side, Y * m ≤ ((n : ℕ) : ℝ) →
        doublingDefect g n β ≤ K * Real.exp (-(((n : ℕ) : ℝ) / (Y * m)))) :
    StiffnessIteration.StiffDecorrelationAt g (fun _ => θ) (fun _ => Y) (max K defectConst) := by
  intro β hβ m hm hst n hn
  have hm1 : (1 : ℝ) ≤ Y * m := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    nlinarith
  have hYm : 0 < Y * m := by linarith
  have hE0 : 0 ≤ Real.exp (-(((n : ℕ) : ℝ) / (Y * m))) := (Real.exp_pos _).le
  by_cases hs : SmallCoupling β
  · have hn2 : 2 ≤ (n : ℕ) := by
      have : (2 : ℝ) ≤ ((n : ℕ) : ℝ) := by
        have : (2 : ℝ) ≤ m := by exact_mod_cast hm
        nlinarith
      exact_mod_cast this
    have hD := doublingDefect_le_exp (g := g) n hn2 hβ hs
    have hexp : Real.exp (-((n : ℕ) : ℝ)) ≤ Real.exp (-(((n : ℕ) : ℝ) / (Y * m))) := by
      refine Real.exp_le_exp.mpr (neg_le_neg ?_)
      rw [div_le_iff₀ hYm]
      have : (0 : ℝ) ≤ ((n : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith
    calc doublingDefect g n β ≤ |doublingDefect g n β| := le_abs_self _
      _ ≤ defectConst * Real.exp (-((n : ℕ) : ℝ)) := hD
      _ ≤ defectConst * Real.exp (-(((n : ℕ) : ℝ) / (Y * m))) :=
          mul_le_mul_of_nonneg_left hexp defectConst_pos.le
      _ ≤ max K defectConst * Real.exp (-(((n : ℕ) : ℝ) / (Y * m))) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hE0
  · exact (h β hβ hs m hm hst n hn).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hE0)

end Defect

end YangMills.StrongDefect
