import YMGap.StiffnessDoor
import YMGap.CurrentMoment

/-!
# The stiffness iteration for Yang–Mills, stated (2026-11-18)

Tom, 2026-11-18: "Yes, state it" (the O(3) paper's Lemma "Stiffness iteration", `preliminary.tex` l. 185–603, for
the Wilson law, with the cell stiffness defined).

## The paper's objects, and ours

* **The stiffness of a pinned square** (`eq:prelim-stiffness`): contact minus the covariance of the current, for a
  twist that is constant on the square, `𝓗_Q = S^{-2} E Σ w_e F·E_e F − Cov(X_Q(F), X_Q(F))`. Here, for a pinned cell
  of side `m` with the corner twist along an axis `C` of speed `A(i, j)/m²` at the base corner of every plaquette of
  the cell (`unitTwist`; the per-plaquette angle `1/m²` makes the twist of a whole 2-plane of the cell `A`, and the
  form scale free in four dimensions):

    `cellStiff = β · mean(second derivative of the energy) − β² · Var(first derivative)`,

  under the Wilson weight of the pinned cell (`cellStiff`, `gibbsMean`). This is minus the second derivative of the
  free energy; the first and second derivatives are the current and the contact of `MixedWard.lean`
  (`Lg`, `Bg`).
* **The initial bound** `H_Q ≤ b` (`eq:prelim-initial-stiffness`): **`cellStiff_le`**,
  `cellStiff ≤ β ‖C‖² speedSq`, the variance dropped and the contact bounded plaquette by plaquette, and
  **`stiffAt_initial`**: `StiffAt g β m β` for every side `m ≥ 1` (`speedSq_unitTwist_le`: the unit twist has
  `speedSq ≤ Σ A² ≤ 1`).
* **`StiffAt g β m h`**: every pinned cell of side `m` (free links: those with both ends strictly inside the box,
  `cellLinks`), at every place, every boundary, every axis `C` of the Lie algebra with `‖C‖ ≤ 1`, and every unit
  constant twist, has `cellStiff ≤ h`. The counterpart of "`H_R ≤ h` uniformly over all boundary pins".

## The open inputs, for one gauge group

* **`StiffIterationAt g θ κ E`** (the paper's Lemma "Stiffness iteration", with `κ = 4π` there): at every coupling,
  if `StiffAt g β R h`, there is a side `R' ≥ R` with `StiffAt g β R' (θ β)` and `log(R'/R) ≤ κ h + E(β)`.
* **`StiffDecorrelationAt g θ Y K`** (the paper's "From small stiffness to local decorrelation" with the rest of its
  proposition): `StiffAt g β m (θ β)` gives, on every torus of side `n ≥ Y(β) m`, a doubling defect at most
  `K e^{−n/(Y(β) m)}`.
* **`CoupledLengthAt g Xc`**: along every family of the group, `a · Xc(β) ≤ L`.

The constants may depend on the group, and must: a mixing length common to every simple group forces the exponent to
zero, because the slope of the running grows with the group (another session's `MixingExponent.slope_le_of_uniform`).

## The door

* **`coupledMixingAt_of_iteration`**: from `stiffAt_initial` at side 2, the iteration gives a side
  `R' ≤ 2 e^{κβ + E(β)}` with small stiffness, and the decorrelation gives the doubling defect decaying on the scale
  `Xc(β) = Y(β) · 2 e^{κβ + E(β)}` (`CoupledMixingAt`).
* **`ownStart_of_coupledByGroup`**: for every simple group a scale with `CoupledMixingAt` and `CoupledLengthAt` gives
  `FamilyOwnStart`. **`IterationByGroup`** (for every simple group, constants with the three inputs),
  **`jointExistenceWithGap_of_iterationByGroup`**: the terminal. The door of `StiffnessDoor.lean` factors through
  the same statement (`coupledMixingAt_of_pinnedMixing`, `coupledLengthAt_of_mixingLength`).

## What this asks

* **`CoupledLengthAt` leaves the rate no slack.** Their library runs the coupling at one loop along every family:
  `β = bar + slope_g · log(1/a) + o(log(1/a))`, `slope_g = 11 C_A/(24π²)` (`History.Selected.running`, read in
  `MixingExponent.lean`). So `a · e^{κβ}` is unbounded along every family when `κ · slope_g > 1`, and bounded when
  `κ · slope_g < 1` with `Y` and `E` of lower order. Below that rate the scale would be shorter than the correlation
  length, which grows like `e^{(β − bar)/slope_g}` (`MixingExponent.lean`, *physics, not Lean*). This door can
  therefore hold only at `κ = 24π²/(11 C_A)` exactly, where the `o(log(1/a))` of the running decides, and their
  library does not pin it. (Corrected the same day: the first version of this note stopped at
  `κ < 24π²/(11 C_A)`, without the lower bound.) `ReferenceStiffness.lean` reads the scale in the family's own
  spacing and asks no rate. The paper's own iteration has `κ = 4π`, twice the O(3) running in its normalisation,
  which is why the paper runs its renormalisation group to one coupling first.
* **How the iteration would be proved** (the reading of the paper in the session record): condition on the
  boundaries of the cells of a larger cell, add Gaussian noise to the conditional current so that
  `H = v − Var J` exactly, and bound `Var J` below by integration by parts on the rotation coordinates of the
  boundaries. In O(3) the directions are rotations of sites and the nonabelian signal is first order; for a gauge
  field a rotation of the sites is a gauge transformation and costs nothing, so the directions are link twists and
  the signal is the second-order commutator form of two link functions (`CommutatorForm`, `TwoSidedWard`,
  `MixedWard`). The gain there is `Σ_{M ≤ |k| ≤ K} |k|^{-2} = (1/2π) log(K/M)`, the two-dimensional logarithm; in four
  dimensions the counterpart has to be re-derived. Neither input is proved, and their Lean has no counterpart.
* `FamilyBlockStart`, `FamilyOwnStart` are not reduced: the inputs are a factoring of the start through the stiffness
  of cells.
-/

namespace YangMills

namespace StiffnessIteration

open MeasureTheory Filter

open scoped Matrix.Norms.L2Operator Classical

noncomputable section

open TwistCalculus CornerTwist PinnedStiffness CommutatorForm FourthWard CommutatorBound TwoSidedWard
open MixedWard CurrentMoment StiffnessDoor

variable {g : GaugeGroup} {l : ℕ+}

/-! ### 1. Cells, the unit twist, and the cell stiffness -/

/-- A site in the half-open box of side `m` at `x₀`. -/
def inBox (m : ℕ) (x₀ x : Site l) : Prop := ∀ ν, (x ν - x₀ ν).val < m

/-- A site strictly inside the closed box of side `m` at `x₀` (its coordinates `1, …, m − 1` from `x₀`). -/
def inInterior (m : ℕ) (x₀ x : Site l) : Prop := ∀ ν, 0 < (x ν - x₀ ν).val ∧ (x ν - x₀ ν).val < m

/-- **The free links of the pinned cell of side `m` at `x₀`**: both ends strictly inside the box. -/
def cellLinks (m : ℕ) (x₀ : Site l) : Set (Site l × Axis) :=
  {e | inInterior m x₀ e.1 ∧ inInterior m x₀ (e.1 + Pi.single e.2 1)}

/-- **The unit constant twist of a cell**: speed `A(i, j)/m²` at the base corner of every plaquette of the box. -/
def unitTwist (m : ℕ) (x₀ : Site l) (A : Directions → ℝ) : Sp l :=
  baseSp fun p => if inBox m x₀ p.1 then A p.2 / (m : ℝ) ^ 2 else 0

/-- The mean under the Wilson weight. -/
def gibbsMean (β : ℝ) (ν : Measure (Configuration g l)) (f : Configuration g l → ℝ) : ℝ :=
  (∫ W, f W * Real.exp (-β * wilsonEnergy W) ∂ν) / ∫ W, Real.exp (-β * wilsonEnergy W) ∂ν

/-- **The cell stiffness** (the paper's `𝓗_Q`): `β` times the mean of the second derivative of the energy along the
twist, minus `β²` times the covariance of the first derivatives. Minus the second derivative of the free energy. -/
def cellStiff (C : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) (β : ℝ) (ν : Measure (Configuration g l))
    (u v : Sp l) : ℝ :=
  β * gibbsMean β ν (fun W => Bg C W u v)
    - β ^ 2 * (gibbsMean β ν (fun W => Lg C W u * Lg C W v)
      - gibbsMean β ν (fun W => Lg C W u) * gibbsMean β ν (fun W => Lg C W v))

variable (C : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ)

/-- **The initial bound** (the paper's `H_Q ≤ b`): for `β ≥ 0`, the cell stiffness of a twist is at most
`β ‖C‖² speedSq`. The variance is dropped and the contact bounded plaquette by plaquette. -/
theorem cellStiff_le {β : ℝ} (hβ : 0 ≤ β) (ν : Measure (Configuration g l)) [IsProbabilityMeasure ν]
    (u : Sp l) : cellStiff C β ν u u ≤ β * ‖C‖ ^ 2 * speedSq u := by
  have hZ : 0 < ∫ W, Real.exp (-β * wilsonEnergy W) ∂ν := integral_exp_pos (integrable_wilson β ν)
  obtain ⟨Z, hZd⟩ : ∃ Z : ℝ, Z = ∫ W, Real.exp (-β * wilsonEnergy W) ∂ν := ⟨_, rfl⟩
  rw [← hZd] at hZ
  -- integrability
  have iB : Integrable (fun W : Configuration g l => Bg C W u u * Real.exp (-β * wilsonEnergy W)) ν :=
    integrable_cont_bdd β ν _ (continuous_Bg_diag C u) (abs_Bg_diag_le C u)
  have iL : Integrable (fun W : Configuration g l => Lg C W u * Real.exp (-β * wilsonEnergy W)) ν :=
    integrable_cont_bdd β ν _ (continuous_Lg C u) (abs_Lg_le C u)
  have iLL : Integrable (fun W : Configuration g l => (Lg C W u * Lg C W u) * Real.exp (-β * wilsonEnergy W))
      ν := integrable_cont_bdd β ν _ ((continuous_Lg C u).mul (continuous_Lg C u))
      (c := (‖C‖ * speedSum u) ^ 2) (fun W => by
        rw [abs_mul, ← pow_two]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_Lg_le C u W) 2)
  have iw := integrable_wilson (g := g) (l := l) β ν
  -- the contact
  have hB : ∫ W, Bg C W u u * Real.exp (-β * wilsonEnergy W) ∂ν ≤ ‖C‖ ^ 2 * speedSq u * Z := by
    rw [hZd, ← integral_const_mul]
    refine integral_mono iB (iw.const_mul _) fun W => ?_
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (abs_Bg_diag_le C u W)) (Real.exp_pos _).le
  -- the variance is not negative
  obtain ⟨mL, hmL⟩ : ∃ m : ℝ, m = (∫ W, Lg C W u * Real.exp (-β * wilsonEnergy W) ∂ν) / Z := ⟨_, rfl⟩
  have hsq : 0 ≤ ∫ W, (Lg C W u - mL) ^ 2 * Real.exp (-β * wilsonEnergy W) ∂ν :=
    integral_nonneg fun W => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hexp : ∫ W, (Lg C W u - mL) ^ 2 * Real.exp (-β * wilsonEnergy W) ∂ν
      = ∫ W, (Lg C W u * Lg C W u) * Real.exp (-β * wilsonEnergy W) ∂ν
        - 2 * mL * ∫ W, Lg C W u * Real.exp (-β * wilsonEnergy W) ∂ν + mL ^ 2 * Z := by
    have e : (fun W : Configuration g l => (Lg C W u - mL) ^ 2 * Real.exp (-β * wilsonEnergy W))
        = fun W => ((Lg C W u * Lg C W u) * Real.exp (-β * wilsonEnergy W)
          - (2 * mL) * (Lg C W u * Real.exp (-β * wilsonEnergy W)))
          + mL ^ 2 * Real.exp (-β * wilsonEnergy W) := by
      funext W
      ring
    have i1 : Integrable (fun W : Configuration g l => (Lg C W u * Lg C W u) * Real.exp (-β * wilsonEnergy W)
        - (2 * mL) * (Lg C W u * Real.exp (-β * wilsonEnergy W))) ν := iLL.sub (iL.const_mul _)
    have i2 : Integrable (fun W : Configuration g l => mL ^ 2 * Real.exp (-β * wilsonEnergy W)) ν :=
      iw.const_mul _
    have i3 : Integrable (fun W : Configuration g l => (2 * mL) * (Lg C W u * Real.exp (-β * wilsonEnergy W)))
        ν := iL.const_mul _
    rw [e, integral_add i1 i2, integral_sub iLL i3, integral_const_mul, integral_const_mul, ← hZd]
  have hL1 : ∫ W, Lg C W u * Real.exp (-β * wilsonEnergy W) ∂ν = mL * Z := by
    rw [hmL]
    field_simp
  have hvar : mL ^ 2 * Z ≤ ∫ W, (Lg C W u * Lg C W u) * Real.exp (-β * wilsonEnergy W) ∂ν := by
    rw [hexp, hL1] at hsq
    nlinarith
  -- together
  unfold cellStiff gibbsMean
  rw [← hZd, ← hmL]
  have hm1 : (∫ W, Bg C W u u * Real.exp (-β * wilsonEnergy W) ∂ν) / Z ≤ ‖C‖ ^ 2 * speedSq u := by
    rw [div_le_iff₀ hZ]
    exact hB
  have hm2 : mL * mL ≤ (∫ W, (Lg C W u * Lg C W u) * Real.exp (-β * wilsonEnergy W) ∂ν) / Z := by
    rw [le_div_iff₀ hZ]
    nlinarith
  have hb2 : 0 ≤ β ^ 2 := sq_nonneg β
  nlinarith [mul_le_mul_of_nonneg_left hm1 hβ, mul_le_mul_of_nonneg_left (sub_nonneg.mpr hm2) hb2]

omit C in
/-- A box of side `m` has at most `m⁴` sites. -/
lemma card_box_le (m : ℕ) (x₀ : Site l) :
    (Finset.univ.filter fun x : Site l => inBox m x₀ x).card ≤ m ^ 4 := by
  haveI : NeZero (l : ℕ) := ⟨l.ne_zero⟩
  let f : {x : Site l // inBox m x₀ x} → (Axis → Fin m) := fun x ν => ⟨(x.1 ν - x₀ ν).val, x.2 ν⟩
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    funext ν
    have h1 : (x.1 ν - x₀ ν).val = (y.1 ν - x₀ ν).val := congrArg (fun F => (F ν).val) h
    exact sub_left_inj.mp (ZMod.val_injective _ h1)
  have h := Fintype.card_le_of_injective f hf
  rw [Fintype.card_subtype] at h
  simpa using h

omit C in
/-- **The unit twist has `speedSq` at most `Σ A²`.** -/
lemma speedSq_unitTwist_le {m : ℕ} (hm : 1 ≤ m) (x₀ : Site l) (A : Directions → ℝ) :
    speedSq (unitTwist m x₀ A) ≤ ∑ d, A d ^ 2 := by
  unfold unitTwist
  rw [speedSq_base]
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm4 : (0 : ℝ) < (m : ℝ) ^ 4 := pow_pos hmR 4
  have e : ∀ p : Site l × Directions, (if inBox m x₀ p.1 then A p.2 / (m : ℝ) ^ 2 else 0) ^ 2
      = (if inBox m x₀ p.1 then (1 : ℝ) else 0) * (A p.2 ^ 2 / (m : ℝ) ^ 4) := by
    intro p
    split_ifs
    · field_simp
    · simp
  simp only [e]
  rw [Fintype.sum_prod_type]
  have e2 : ∀ x : Site l, ∑ d : Directions, (if inBox m x₀ x then (1 : ℝ) else 0) * (A d ^ 2 / (m : ℝ) ^ 4)
      = (if inBox m x₀ x then (1 : ℝ) else 0) * ((∑ d, A d ^ 2) / (m : ℝ) ^ 4) := fun x => by
    rw [← Finset.mul_sum, Finset.sum_div]
  rw [Finset.sum_congr rfl (fun x _ => e2 x), ← Finset.sum_mul]
  have hc : (∑ x : Site l, (if inBox m x₀ x then (1 : ℝ) else 0))
      = ((Finset.univ.filter fun x : Site l => inBox m x₀ x).card : ℝ) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hc]
  have hcard : ((Finset.univ.filter fun x : Site l => inBox m x₀ x).card : ℝ) ≤ (m : ℝ) ^ 4 := by
    exact_mod_cast card_box_le m x₀
  have hS : 0 ≤ ∑ d : Directions, A d ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc ((Finset.univ.filter fun x : Site l => inBox m x₀ x).card : ℝ) * ((∑ d, A d ^ 2) / (m : ℝ) ^ 4)
      ≤ (m : ℝ) ^ 4 * ((∑ d, A d ^ 2) / (m : ℝ) ^ 4) :=
        mul_le_mul_of_nonneg_right hcard (div_nonneg hS hm4.le)
    _ = ∑ d, A d ^ 2 := by field_simp

/-- **The stiffness of the cells of side `m` is at most `h`**: at every place, every boundary, every axis of the Lie
algebra of norm at most one and every unit constant twist (the paper's "`H_R ≤ h` uniformly over all boundary
pins"). -/
def StiffAt (g : GaugeGroup) (β : ℝ) (m : ℕ) (h : ℝ) : Prop :=
  ∀ (l : ℕ+) (x₀ : Site l) (V : Configuration g l) (C : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ),
    C ∈ g.lieAlgebra → ‖C‖ ≤ 1 → ∀ A : Directions → ℝ, ∑ d, A d ^ 2 ≤ 1 →
      cellStiff C β (pinnedLaw (cellLinks m x₀) g.core.probHaar V) (unitTwist m x₀ A) (unitTwist m x₀ A) ≤ h

omit C in
/-- **The initial bound holds at every side**: `StiffAt g β m β` for `β ≥ 0`, `m ≥ 1`. -/
theorem stiffAt_initial (g : GaugeGroup) {β : ℝ} (hβ : 0 ≤ β) {m : ℕ} (hm : 1 ≤ m) : StiffAt g β m β := by
  intro l x₀ V C _ hC1 A hA
  haveI : @IsProbabilityMeasure g.image (inferInstance : MeasurableSpace g.image) g.core.probHaar :=
    inferInstanceAs (IsProbabilityMeasure g.core.probHaar)
  have h := cellStiff_le C hβ (pinnedLaw (cellLinks m x₀) g.core.probHaar V) (unitTwist m x₀ A)
  have hs := (speedSq_unitTwist_le hm x₀ A).trans hA
  have hs0 : 0 ≤ speedSq (unitTwist m x₀ A) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hC2 : ‖C‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hC1
  have hprod : ‖C‖ ^ 2 * speedSq (unitTwist m x₀ A) ≤ 1 := by nlinarith [sq_nonneg ‖C‖]
  have := mul_le_mul_of_nonneg_left hprod hβ
  linarith

/-! ### 2. The iteration, the decorrelation, and the door -/

/-- **Open input: the stiffness iteration, for one gauge group** (the paper's Lemma "Stiffness iteration", where
`κ = 4π`). At every coupling, from the stiffness `h` of the cells of side `R ≥ 2`, a side `R' ≥ R` with stiffness
`θ(β)`, at the cost `log(R'/R) ≤ κ h + E(β)`. -/
def StiffIterationAt (g : GaugeGroup) (θ : ℝ → ℝ) (κ : ℝ) (E : ℝ → ℝ) : Prop :=
  ∀ β : ℝ, 0 ≤ β → ∀ R : ℕ, 2 ≤ R → ∀ h : ℝ, 0 ≤ h → StiffAt g β R h →
    ∃ R' : ℕ, R ≤ R' ∧ StiffAt g β R' (θ β) ∧ Real.log ((R' : ℝ) / R) ≤ κ * h + E β

/-- **Open input: from small stiffness to the doubling defect, for one gauge group** (the paper's "From small
stiffness to local decorrelation", with the rest of its proposition). Cells of side `m` with stiffness `θ(β)` give, on
every torus of side `n ≥ Y(β) m`, a doubling defect at most `K e^{−n/(Y(β) m)}`. -/
def StiffDecorrelationAt (g : GaugeGroup) (θ : ℝ → ℝ) (Y : ℝ → ℝ) (K : ℝ) : Prop :=
  ∀ β : ℝ, 0 ≤ β → ∀ m : ℕ, 2 ≤ m → StiffAt g β m (θ β) →
    ∀ n : YM.Lattice.Side, Y β * m ≤ ((n : ℕ) : ℝ) →
      doublingDefect g n β ≤ K * Real.exp (-(((n : ℕ) : ℝ) / (Y β * m)))

/-- **Mixing on a scale `Xc(β)`, for one gauge group**: the doubling defect of every torus of side `n ≥ Xc(β)` is at
most `K e^{−n/Xc(β)}`. -/
def CoupledMixingAt (g : GaugeGroup) (Xc : ℝ → ℝ) (K : ℝ) : Prop :=
  ∀ β : ℝ, 0 ≤ β → ∀ n : YM.Lattice.Side, Xc β ≤ ((n : ℕ) : ℝ) →
    doublingDefect g n β ≤ K * Real.exp (-(((n : ℕ) : ℝ) / Xc β))

/-- **Open input: the mixing scale against the family's spacing, for one gauge group**: along every family of the
group with their history and every `Final` on it, `Xc(β)` is positive and at most a constant over the spacing. -/
def CoupledLengthAt (g : GaugeGroup) (Xc : ℝ → ℝ) : Prop :=
  ∀ C : YM.Family g.core, C.Makes →
    ∀ (o : YM.Extraction.Order) (S : YM.Table C.book), YM.Spec.Final C o S →
      ∃ L : ℝ, 0 < L ∧ ∀ᶠ x in o.fuse, 0 < Xc (C.beta x.1 x.2) ∧ C.S.a x.1 * Xc (C.beta x.1 x.2) ≤ L

/-- **The iteration and the decorrelation give mixing on the scale `Y(β) · 2 e^{κβ + E(β)}`.** Start from the initial
bound at side 2. -/
theorem coupledMixingAt_of_iteration {g : GaugeGroup} {θ Y E : ℝ → ℝ} {κ K : ℝ} (hI : StiffIterationAt g θ κ E)
    (hD : StiffDecorrelationAt g θ Y K) (hY : ∀ β, 0 < Y β) (hK : 0 ≤ K) :
    CoupledMixingAt g (fun β => Y β * (2 * Real.exp (κ * β + E β))) K := by
  intro β hβ n hn
  obtain ⟨R', hR', hst, hlog⟩ := hI β hβ 2 le_rfl β hβ (stiffAt_initial g hβ (by norm_num))
  have hR'0 : (0 : ℝ) < (R' : ℝ) := by
    have : (2 : ℝ) ≤ (R' : ℝ) := by exact_mod_cast hR'
    linarith
  have hR'le : (R' : ℝ) ≤ 2 * Real.exp (κ * β + E β) := by
    have h2 : ((R' : ℝ) / ((2 : ℕ) : ℝ)) ≤ Real.exp (κ * β + E β) :=
      (Real.log_le_iff_le_exp (by positivity)).mp hlog
    push_cast at h2
    linarith [(div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mp h2]
  have hYR : Y β * R' ≤ Y β * (2 * Real.exp (κ * β + E β)) :=
    mul_le_mul_of_nonneg_left hR'le (hY β).le
  have hYR0 : 0 < Y β * R' := mul_pos (hY β) hR'0
  have hd := hD β hβ R' hR' hst n (hYR.trans hn)
  refine hd.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hK)
  have hn0 : (0 : ℝ) ≤ ((n : ℕ) : ℝ) := Nat.cast_nonneg _
  have : ((n : ℕ) : ℝ) / (Y β * (2 * Real.exp (κ * β + E β))) ≤ ((n : ℕ) : ℝ) / (Y β * R') :=
    div_le_div_of_nonneg_left hn0 hYR0 hYR
  linarith

/-- **Mixing on a scale that the family's spacing keeps bounded, for every simple group, gives the start**
(`BoxDoor.FamilyOwnStart`), with the whole torus as the start cube and the rate `1/(2L)`. -/
theorem ownStart_of_coupledByGroup
    (h : ∀ g : GaugeGroup, g.IsSimple → ∃ (Xc : ℝ → ℝ) (K : ℝ), CoupledMixingAt g Xc K ∧ CoupledLengthAt g Xc) :
    FamilyOwnStart := by
  intro g hg C hm o S F c hc
  obtain ⟨Xc, K, hM, hL⟩ := h g hg
  obtain ⟨L, hL0, hev⟩ := hL C hm o S F
  obtain ⟨P, hP⟩ := exists_nat_ge (max L (2 * L * Real.log (max K c / c)))
  refine ⟨1 / (2 * L), by positivity, ?_⟩
  filter_upwards [hev, eventually_period_ge C o P] with x hx hper
  obtain ⟨hX0, hXL⟩ := hx
  refine ⟨0, C.side x.1 x.2, 2 * C.side x.1 x.2, ?_, ?_, ?_⟩
  · rw [BlockRoute.W_zero, one_mul]
  · rw [PNat.mul_coe]
    rfl
  · have hβ := TimeDefectRoute.beta_nonneg hm x.1 x.2
    have hper' : C.S.a x.1 * (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ) = (((C.S.period x.2 : ℕ+) : ℕ) : ℝ) :=
      C.S.span_side x.1 x.2
    have hn0 : (0 : ℝ) < (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ) := by exact_mod_cast (C.side x.1 x.2).pos
    have hPer : (P : ℝ) ≤ C.S.a x.1 * (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ) := by
      rw [hper']
      exact_mod_cast hper
    have hPL := hP.trans hPer
    have hLan : L ≤ C.S.a x.1 * (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ) := (le_max_left _ _).trans hPL
    have hlog : 2 * L * Real.log (max K c / c) ≤ C.S.a x.1 * (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ) :=
      (le_max_right _ _).trans hPL
    have ha0 : 0 < C.S.a x.1 := by nlinarith
    have hXn : Xc (C.beta x.1 x.2) ≤ (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ) := by nlinarith
    have hmix := hM (C.beta x.1 x.2) hβ (C.side x.1 x.2) hXn
    unfold doublingDefect at hmix
    have h12 : C.S.a x.1 * (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ) / L
        ≤ (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ) / Xc (C.beta x.1 x.2) := by
      rw [div_le_div_iff₀ hL0 hX0]
      nlinarith
    have hl2 : Real.log (max K c / c) ≤ C.S.a x.1 * (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ) / L / 2 := by
      rw [div_div, le_div_iff₀ (by positivity)]
      linarith
    refine hmix.trans ((exp_chain hc h12 hl2).trans_eq ?_)
    congr 2
    field_simp

/-- **The iteration, for every simple group**: constants with the stiffness iteration, the decorrelation and the
length. -/
def IterationByGroup : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∃ (θ Y E : ℝ → ℝ) (κ K : ℝ),
    StiffIterationAt g θ κ E ∧ StiffDecorrelationAt g θ Y K ∧ (∀ β, 0 < Y β) ∧ 0 ≤ K ∧
      CoupledLengthAt g (fun β => Y β * (2 * Real.exp (κ * β + E β)))

/-- **The start from the iteration for every simple group.** -/
theorem ownStart_of_iterationByGroup (h : IterationByGroup) : FamilyOwnStart :=
  ownStart_of_coupledByGroup fun g hg => by
    obtain ⟨θ, Y, E, κ, K, hI, hD, hY, hK, hL⟩ := h g hg
    exact ⟨_, K, coupledMixingAt_of_iteration hI hD hY hK, hL⟩

/-- **The terminal from the stiffness iteration, the decorrelation and the length, for every simple group.** -/
theorem jointExistenceWithGap_of_iterationByGroup (h : IterationByGroup) : JointExistenceWithGap :=
  jointExistenceWithGap_of_ownStart (ownStart_of_iterationByGroup h)

/-- The door of `StiffnessDoor.lean` factors through the same statement: its mixing gives mixing at each coupling. -/
theorem coupledMixingAt_of_pinnedMixing {X : ℝ → ℝ} {K : ℝ} (hM : PinnedMixing X K) (g : GaugeGroup)
    (hg : g.IsSimple) : CoupledMixingAt g (fun β => X (2 * β)) K :=
  fun β hβ n hn => hM g hg β (2 * β) hβ (stiffnessBound_two_beta g hβ) n hn

/-- And its length is this length. -/
theorem coupledLengthAt_of_mixingLength {X : ℝ → ℝ} (hL : MixingLength X) (g : GaugeGroup)
    (hg : g.IsSimple) : CoupledLengthAt g (fun β => X (2 * β)) :=
  hL g hg

end

end StiffnessIteration

end YangMills
