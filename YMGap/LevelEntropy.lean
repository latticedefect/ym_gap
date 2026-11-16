import YMGap.ReferenceLevel

/-!
# The loss and the entropy at every level (2026-11-16)

Tom: "yeah I think we want all levels"; "dones't the YM have all levels"; "Yes, every level".

`YMGap/LossContraction.lean` states the loss for the limit theory and `YMGap/WalkEntropy.lean` the entropy for a
finite walk. The submission's construction has a level for every step of its renormalisation group
(`YMGap/ReferenceLevel.lean`). For a history `A`: the law `A.levelLaw N p m` of the field at level `m` (cutoff
`N`, volume `p`), from the Wilson lattice at `m = N` down to the reference level at `m = 0`; the step down
`A.cond N p k`, the conditional mean of an observable of level `k + 1` given the field of level `k`; and the step
up `lift`, the average over the blocking kernel. This file states the loss and the entropy at each level.

## The walk of a level

`levelWalk N p k Φ = lift (cond Φ)`: one step down to level `k` and back. It is a reversible walk on the fields
of level `k + 1`, in the sense of `YMGap/WalkEntropy.lean`, with the level law as its weights:

* **Ward**: it fixes the constants (`cond_const`, `levelWalk_const`).
* **Born weights**: it is self-adjoint for the level law. `⟨Ψ · walk Φ⟩` at level `k + 1` is `⟨cond Ψ · cond Φ⟩`
  at level `k` (`integral_mul_levelWalk`, from the adjointness of the step up and the step down,
  `integral_lift_mul`), which is symmetric (`integral_mul_levelWalk_comm`).
* **Perfect squares**: `(cond Φ)² ≤ cond (Φ²)` (`cond_sq_le`).

## The loss

`levelLoss N p k Φ = ⟨Φ²⟩_{k+1} − ⟨(cond Φ)²⟩_k`. It is the mean conditional variance (`levelLoss_eq`), it is
nonnegative (`levelLoss_nonneg`), and it is the loss of the level's walk, `⟨Φ²⟩ − ⟨Φ · walk Φ⟩` at level `k + 1`
(`levelLoss_eq_walk`). Over several levels, `descentLoss N p j k Φ = ⟨Φ²⟩_{j+k} − ⟨(condDownR Φ)²⟩_j` is the sum of
the losses of the steps (`descentLoss_succ`) and is nonnegative (`descentLoss_nonneg`).

## The entropy

`levelR N p m f = −⟨log f⟩_m`, the reverse relative entropy of the letter to Turok ("Entropy on the walk"), with
the level law as the weights. If `f` is a density at level `k + 1`, its image at level `k` has the density
`cond f` (`integral_lift_mul` with `Φ = f`), and the mean is kept (`integral_levelLaw_condDownR`).

* **The second law for a level step, with the loss** (`levelR_step`): for `a₀ ≤ f ≤ M`, `a₀ > 0`,

    `levelR k (cond f) + levelLoss k f / (4M²) ≤ levelR (k + 1) f`.

  It is Jensen's inequality for `−log` with a square to spare: `−log x ≥ −log a − (x − a)/a + (x − a)²/(4M²)` for
  `0 < x, a ≤ M` (`neg_log_tangent`, from `log t ≤ 2(√t − 1)`), applied under the conditional mean
  (`cond_tangent_le`, `cond_neg_log_ge`).
* **Through every level** (`levelR_descent`):

    `levelR j (condDownR k f) + descentLoss j k f / (4M²) ≤ levelR (j + k) f`.

  With `j + k = N` the function is an observable of the Wilson lattice (`levelR_top`), and with `j = 0` the descent
  reaches the reference level. In particular the entropy does not increase down the levels
  (`levelR_cond_le`, `levelR_condDownR_le`), and it is nonnegative for a density (`levelR_nonneg`).

So at every level the entropy lost in a step is at least the quadratic loss of that step over `4M²`: the level
form of `Walk.loss_log_le_dissipation`.

## What is here

* `mul_eval_integrable`, `slice_integrable`, `push_eval_eq`, `cond_const_mul`, `cond_add`, **`cond_const`**,
  `cond_mono`, `cond_ge`, `cond_le`, `cond_quadratic`, **`cond_tangent_le`**, **`cond_sq_le`**.
* `levelLoss`, `levelLoss_eq`, `levelLoss_nonneg`, **`integral_lift_mul`**, `levelWalk`, **`levelWalk_const`**,
  **`integral_mul_levelWalk`**, `integral_mul_levelWalk_comm`, **`levelLoss_eq_walk`**.
* `levelR`, `neg_log_tangent`, `cond_neg_log_ge`, **`levelR_step`**, `levelR_cond_le`.
* `condDownR`, `condDownR_measurable`, `condDownR_mem`, `integral_levelLaw_condDownR`, `descentLoss`,
  `descentLoss_succ`, `descentLoss_nonneg`, **`levelR_descent`**, `levelR_condDownR_le`, `levelR_nonneg`,
  `levelR_top`.

## What is not here

* A rate. Nothing here bounds the loss of a level step from below, so nothing here gives a decay. The inequality
  runs one way: a bound from below on the loss would be a bound from below on the entropy lost.
* The time direction at a level. `LevelClusters m Δ` (decay in Euclidean time at level `m`) is not touched. No
  transfer step in time is defined at a level; it would need reflection positivity of the level law, which is not
  in this project. So the loss of `YMGap/LossContraction.lean` (a loss per step of time) is still stated for the
  limit only; the loss here is per step of the renormalisation group.
* Any change to the open statements of the level route (`ReferenceGap`, `ReferenceBridge`, `LevelTransfer`,
  `SourceBridge`, `ConditionalInput`, `ProjectedInputRef`). No theorem here has one of them as hypothesis or
  conclusion.
* The forward relative entropy `⟨f log f⟩`; unbounded `f` (the theorems ask `a₀ ≤ f ≤ M`).
* The identification of `descentLoss` with `conditionalVar` of `YMGap/ReferenceLevel.lean`, which is the same
  quantity for complex observables.
* One formula from the Wilson lattice to the reference level: the theorems are stated over the level `j + k`, and
  `0 + N` is not `N` by reduction.
-/

set_option autoImplicit false

noncomputable section

namespace YM.RG.History

open MeasureTheory Wilson Lattice Filter
open scoped ENNReal Topology

variable {G : Gauge} (A : History G)

/-! ### The step down a level is linear, monotone and fixes the constants -/

theorem mul_eval_integrable (h : A.Selected) {N p m : ℕ} (hm : m ≤ N)
    {Φ : Config G (A.S.side m p) → ℝ} (hΦ : Measurable Φ) {M : ℝ} (hM : ∀ U, |Φ U| ≤ M) :
    Integrable (fun U => Φ U * (A.rep N p m).eval U) (prior G (A.S.side m p)) :=
  (A.eval_integrable h hm).bdd_smul M hΦ.aestronglyMeasurable
    (Eventually.of_forall fun U => by simpa [Real.norm_eq_abs] using hM U)

theorem slice_integrable (h : A.Selected) {N p k : ℕ} (hk : k < N)
    {Φ : Config G (A.S.side (k + 1) p) → ℝ} (hΦ : Measurable Φ) {M : ℝ} (hM : ∀ U, |Φ U| ≤ M)
    (V : Config G (A.S.side k p)) :
    Integrable (fun U => (A.levels.clock.op k p).density (A.β N p (k + 1)) U V
      • (Φ U * (A.rep N p (k + 1)).eval U)) (prior G (A.S.side (k + 1) p)) :=
  StepData.push_slice (A.levels.transition_mass k p (A.β N p (k + 1))) V _
    (A.mul_eval_integrable h (Nat.succ_le_of_lt hk) hΦ hM)

theorem push_eval_eq (h : A.Selected) {N p k : ℕ} (hk : k < N) (V : Config G (A.S.side k p)) :
    (A.levels.clock.op k p).push (A.β N p (k + 1)) (A.rep N p (k + 1)).eval V
      = (A.rep N p k).eval V :=
  (congrFun (h.steps N p k hk).1 V).symm

theorem cond_const_mul (N p k : ℕ) (c : ℝ) (Φ : Config G (A.S.side (k + 1) p) → ℝ)
    (V : Config G (A.S.side k p)) :
    A.cond N p k (fun U => c * Φ U) V = c * A.cond N p k Φ V := by
  have e : (A.levels.clock.op k p).push (A.β N p (k + 1))
        (fun U => c * Φ U * (A.rep N p (k + 1)).eval U) V
      = c * (A.levels.clock.op k p).push (A.β N p (k + 1))
        (fun U => Φ U * (A.rep N p (k + 1)).eval U) V := by
    unfold StepData.push
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    show _ • (c * Φ U * _) = c * (_ • (Φ U * _))
    simp only [smul_eq_mul]
    ring
  show (A.levels.clock.op k p).push (A.β N p (k + 1))
        (fun U => c * Φ U * (A.rep N p (k + 1)).eval U) V / (A.rep N p k).eval V
      = c * ((A.levels.clock.op k p).push (A.β N p (k + 1))
        (fun U => Φ U * (A.rep N p (k + 1)).eval U) V / (A.rep N p k).eval V)
  rw [e, mul_div_assoc]

theorem cond_add (h : A.Selected) {N p k : ℕ} (hk : k < N)
    {Φ Ψ : Config G (A.S.side (k + 1) p) → ℝ} (hΦ : Measurable Φ) (hΨ : Measurable Ψ)
    {M₁ M₂ : ℝ} (h1 : ∀ U, |Φ U| ≤ M₁) (h2 : ∀ U, |Ψ U| ≤ M₂) (V : Config G (A.S.side k p)) :
    A.cond N p k (fun U => Φ U + Ψ U) V = A.cond N p k Φ V + A.cond N p k Ψ V := by
  have i1 := A.slice_integrable h hk hΦ h1 V
  have i2 := A.slice_integrable h hk hΨ h2 V
  have e : (A.levels.clock.op k p).push (A.β N p (k + 1))
        (fun U => (Φ U + Ψ U) * (A.rep N p (k + 1)).eval U) V
      = (A.levels.clock.op k p).push (A.β N p (k + 1))
          (fun U => Φ U * (A.rep N p (k + 1)).eval U) V
        + (A.levels.clock.op k p).push (A.β N p (k + 1))
          (fun U => Ψ U * (A.rep N p (k + 1)).eval U) V := by
    unfold StepData.push
    rw [← integral_add i1 i2]
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    show _ • ((Φ U + Ψ U) * _) = _ • (Φ U * _) + _ • (Ψ U * _)
    simp only [smul_eq_mul]
    ring
  show (A.levels.clock.op k p).push (A.β N p (k + 1))
        (fun U => (Φ U + Ψ U) * (A.rep N p (k + 1)).eval U) V / (A.rep N p k).eval V
      = (A.levels.clock.op k p).push (A.β N p (k + 1))
          (fun U => Φ U * (A.rep N p (k + 1)).eval U) V / (A.rep N p k).eval V
        + (A.levels.clock.op k p).push (A.β N p (k + 1))
          (fun U => Ψ U * (A.rep N p (k + 1)).eval U) V / (A.rep N p k).eval V
  rw [e, add_div]

/-- **Ward at a level: the step down fixes the constants.** -/
theorem cond_const (h : A.Selected) {N p k : ℕ} (hk : k < N) (c : ℝ) (V : Config G (A.S.side k p)) :
    A.cond N p k (fun _ => c) V = c := by
  have hpos := A.eval_pos h N p hk.le V
  have e : (A.levels.clock.op k p).push (A.β N p (k + 1))
        (fun U => c * (A.rep N p (k + 1)).eval U) V = c * (A.rep N p k).eval V := by
    rw [← A.push_eval_eq h hk V]
    unfold StepData.push
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    show _ • (c * _) = c * (_ • _)
    simp only [smul_eq_mul]
    ring
  show (A.levels.clock.op k p).push (A.β N p (k + 1))
        (fun U => c * (A.rep N p (k + 1)).eval U) V / (A.rep N p k).eval V = c
  rw [e, mul_div_assoc, div_self hpos.ne', mul_one]

theorem cond_mono (h : A.Selected) {N p k : ℕ} (hk : k < N)
    {Φ Ψ : Config G (A.S.side (k + 1) p) → ℝ} (hΦ : Measurable Φ) (hΨ : Measurable Ψ)
    {M₁ M₂ : ℝ} (h1 : ∀ U, |Φ U| ≤ M₁) (h2 : ∀ U, |Ψ U| ≤ M₂) (hle : ∀ U, Φ U ≤ Ψ U)
    (V : Config G (A.S.side k p)) : A.cond N p k Φ V ≤ A.cond N p k Ψ V := by
  have hpos := A.eval_pos h N p hk.le V
  have i1 := A.slice_integrable h hk hΦ h1 V
  have i2 := A.slice_integrable h hk hΨ h2 V
  have e : (A.levels.clock.op k p).push (A.β N p (k + 1))
        (fun U => Φ U * (A.rep N p (k + 1)).eval U) V
      ≤ (A.levels.clock.op k p).push (A.β N p (k + 1))
        (fun U => Ψ U * (A.rep N p (k + 1)).eval U) V := by
    unfold StepData.push
    refine integral_mono i1 i2 fun U => ?_
    show _ • (Φ U * _) ≤ _ • (Ψ U * _)
    exact smul_le_smul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hle U) (A.eval_nonneg h N p (Nat.succ_le_of_lt hk) U))
      (StepData.density_positive _ _ U V)
  exact div_le_div_of_nonneg_right e hpos.le

theorem cond_ge (h : A.Selected) {N p k : ℕ} (hk : k < N)
    {Φ : Config G (A.S.side (k + 1) p) → ℝ} (hΦ : Measurable Φ) {M : ℝ} (hM : ∀ U, |Φ U| ≤ M)
    {a : ℝ} (ha : ∀ U, a ≤ Φ U) (V : Config G (A.S.side k p)) : a ≤ A.cond N p k Φ V := by
  have hc := A.cond_mono h hk (Φ := fun _ => a) measurable_const hΦ (fun _ => le_refl |a|) hM ha V
  rwa [A.cond_const h hk] at hc

theorem cond_le (h : A.Selected) {N p k : ℕ} (hk : k < N)
    {Φ : Config G (A.S.side (k + 1) p) → ℝ} (hΦ : Measurable Φ) {M : ℝ} (hM : ∀ U, |Φ U| ≤ M)
    {b : ℝ} (hb : ∀ U, Φ U ≤ b) (V : Config G (A.S.side k p)) : A.cond N p k Φ V ≤ b := by
  have hc := A.cond_mono h hk (Ψ := fun _ => b) hΦ measurable_const hM (fun _ => le_refl |b|) hb V
  rwa [A.cond_const h hk] at hc

/-- The step down on `α + β Φ + γ Φ²`. -/
theorem cond_quadratic (h : A.Selected) {N p k : ℕ} (hk : k < N)
    {Φ : Config G (A.S.side (k + 1) p) → ℝ} (hΦ : Measurable Φ) {M : ℝ} (hM : ∀ U, |Φ U| ≤ M)
    (α β γ : ℝ) (V : Config G (A.S.side k p)) :
    A.cond N p k (fun U => α + β * Φ U + γ * Φ U ^ 2) V
      = α + β * A.cond N p k Φ V + γ * A.cond N p k (fun U => Φ U ^ 2) V := by
  have hsq : Measurable fun U => Φ U ^ 2 := hΦ.pow_const 2
  have hsqM : ∀ U, |Φ U ^ 2| ≤ |M| ^ 2 := fun U => by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) ((hM U).trans (le_abs_self M)) 2
  have hbΦ : ∀ U, |β * Φ U| ≤ |β| * |M| := fun U => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((hM U).trans (le_abs_self M)) (abs_nonneg _)
  have hgΦ : ∀ U, |γ * Φ U ^ 2| ≤ |γ| * |M| ^ 2 := fun U => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hsqM U) (abs_nonneg _)
  have hab : ∀ U, |α + β * Φ U| ≤ |α| + |β| * |M| := fun U =>
    (abs_add_le _ _).trans (add_le_add le_rfl (hbΦ U))
  rw [A.cond_add h hk (Φ := fun U => α + β * Φ U) (Ψ := fun U => γ * Φ U ^ 2)
      (measurable_const.add (hΦ.const_mul β)) (hsq.const_mul γ) hab hgΦ V,
    A.cond_add h hk (Φ := fun _ => α) (Ψ := fun U => β * Φ U) measurable_const (hΦ.const_mul β)
      (fun _ => le_refl |α|) hbΦ V,
    A.cond_const h hk, A.cond_const_mul, A.cond_const_mul]

/-- **Jensen with a tangent parabola.** If `α + β Φ + γ Φ² ≤ Γ` pointwise, the same holds after the step down a
level, with the step applied to `Φ`, `Φ²` and `Γ`. -/
theorem cond_tangent_le (h : A.Selected) {N p k : ℕ} (hk : k < N)
    {Φ : Config G (A.S.side (k + 1) p) → ℝ} (hΦ : Measurable Φ) {M : ℝ} (hM : ∀ U, |Φ U| ≤ M)
    {Γ : Config G (A.S.side (k + 1) p) → ℝ} (hΓ : Measurable Γ) {L : ℝ} (hL : ∀ U, |Γ U| ≤ L)
    (α β γ : ℝ) (hle : ∀ U, α + β * Φ U + γ * Φ U ^ 2 ≤ Γ U) (V : Config G (A.S.side k p)) :
    α + β * A.cond N p k Φ V + γ * A.cond N p k (fun U => Φ U ^ 2) V ≤ A.cond N p k Γ V := by
  have hsq : Measurable fun U => Φ U ^ 2 := hΦ.pow_const 2
  have hq : Measurable fun U => α + β * Φ U + γ * Φ U ^ 2 :=
    (measurable_const.add (hΦ.const_mul β)).add (hsq.const_mul γ)
  have hqb : ∀ U, |α + β * Φ U + γ * Φ U ^ 2| ≤ |α| + |β| * |M| + |γ| * |M| ^ 2 := fun U => by
    have h1 : |β * Φ U| ≤ |β| * |M| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((hM U).trans (le_abs_self M)) (abs_nonneg _)
    have h2 : |γ * Φ U ^ 2| ≤ |γ| * |M| ^ 2 := by
      rw [abs_mul, abs_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg _) ((hM U).trans (le_abs_self M)) 2) (abs_nonneg _)
    calc |α + β * Φ U + γ * Φ U ^ 2| ≤ |α + β * Φ U| + |γ * Φ U ^ 2| := abs_add_le _ _
      _ ≤ (|α| + |β * Φ U|) + |γ * Φ U ^ 2| := add_le_add (abs_add_le _ _) le_rfl
      _ ≤ |α| + |β| * |M| + |γ| * |M| ^ 2 := add_le_add (add_le_add le_rfl h1) h2
  rw [← A.cond_quadratic h hk hΦ hM α β γ V]
  exact A.cond_mono h hk hq hΓ hqb hL hle V

/-- **A perfect square at a level.** The square of the conditional mean is at most the conditional mean of the
square. -/
theorem cond_sq_le (h : A.Selected) {N p k : ℕ} (hk : k < N)
    {Φ : Config G (A.S.side (k + 1) p) → ℝ} (hΦ : Measurable Φ) {M : ℝ} (hM : ∀ U, |Φ U| ≤ M)
    (V : Config G (A.S.side k p)) :
    A.cond N p k Φ V ^ 2 ≤ A.cond N p k (fun U => Φ U ^ 2) V := by
  have hsq : Measurable fun U => Φ U ^ 2 := hΦ.pow_const 2
  have hsqb : ∀ U, |Φ U ^ 2| ≤ |M| ^ 2 := fun U => by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) ((hM U).trans (le_abs_self M)) 2
  have key := A.cond_tangent_le h hk hΦ hM hsq hsqb (-(A.cond N p k Φ V) ^ 2)
    (2 * A.cond N p k Φ V) 0
    (fun U => by nlinarith [sq_nonneg (Φ U - A.cond N p k Φ V)]) V
  nlinarith [key]

/-! ### The loss of a level step, and the walk of a level -/

/-- **The loss of the step from level `k + 1` to level `k`**: the mean square lost by the conditional mean. -/
def levelLoss (N p k : ℕ) (Φ : Config G (A.S.side (k + 1) p) → ℝ) : ℝ :=
  ∫ U, Φ U ^ 2 ∂A.levelLaw N p (k + 1) - ∫ V, A.cond N p k Φ V ^ 2 ∂A.levelLaw N p k

/-- **The loss is the mean conditional variance.** -/
theorem levelLoss_eq (h : A.Selected) {N p k : ℕ} (hk : k < N)
    {Φ : Config G (A.S.side (k + 1) p) → ℝ} (hΦ : Measurable Φ) {M : ℝ} (hM : ∀ U, |Φ U| ≤ M) :
    A.levelLoss N p k Φ
      = ∫ V, (A.cond N p k (fun U => Φ U ^ 2) V - A.cond N p k Φ V ^ 2) ∂A.levelLaw N p k := by
  haveI := A.levelLaw_isProbabilityMeasure h (p := p) hk.le
  have hM' : ∀ U, |Φ U| ≤ |M| := fun U => (hM U).trans (le_abs_self M)
  have hsq : Measurable fun U => Φ U ^ 2 := hΦ.pow_const 2
  have hsqb : ∀ U, |Φ U ^ 2| ≤ |M| ^ 2 := fun U => by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hM' U) 2
  have i1 : Integrable (A.cond N p k fun U => Φ U ^ 2) (A.levelLaw N p k) :=
    Integrable.of_bound (A.cond_measurable h hk hsq).aestronglyMeasurable (|M| ^ 2)
      (Eventually.of_forall fun V => by
        rw [Real.norm_eq_abs]
        exact A.cond_abs_le h hk hsq (sq_nonneg _) hsqb V)
  have i2 : Integrable (fun V => A.cond N p k Φ V ^ 2) (A.levelLaw N p k) :=
    Integrable.of_bound ((A.cond_measurable h hk hΦ).pow_const 2).aestronglyMeasurable (|M| ^ 2)
      (Eventually.of_forall fun V => by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (A.cond_abs_le h hk hΦ (abs_nonneg M) hM' V) 2)
  unfold levelLoss
  rw [integral_sub i1 i2, ← A.integral_levelLaw_cond h hk hsq hsqb]

theorem levelLoss_nonneg (h : A.Selected) {N p k : ℕ} (hk : k < N)
    {Φ : Config G (A.S.side (k + 1) p) → ℝ} (hΦ : Measurable Φ) {M : ℝ} (hM : ∀ U, |Φ U| ≤ M) :
    0 ≤ A.levelLoss N p k Φ := by
  rw [A.levelLoss_eq h hk hΦ hM]
  exact integral_nonneg fun V => sub_nonneg.mpr (A.cond_sq_le h hk hΦ hM V)

/-- **The step up and the step down are adjoint**: for a coarse observable `Ψ` and a fine observable `Φ`,
`⟨lift Ψ · Φ⟩` at level `k + 1` is `⟨Ψ · cond Φ⟩` at level `k`. -/
theorem integral_lift_mul (h : A.Selected) {N p k : ℕ} (hk : k < N)
    {Ψ : Config G (A.S.side k p) → ℝ} (hΨ : Measurable Ψ) {M₁ : ℝ} (h1 : ∀ V, |Ψ V| ≤ M₁)
    {Φ : Config G (A.S.side (k + 1) p) → ℝ} (hΦ : Measurable Φ) {M₂ : ℝ} (h2 : ∀ U, |Φ U| ≤ M₂) :
    ∫ U, (A.levels.clock.op k p).lift (A.β N p (k + 1)) Ψ U * Φ U ∂A.levelLaw N p (k + 1)
      = ∫ V, Ψ V * A.cond N p k Φ V ∂A.levelLaw N p k := by
  have hker := A.levels.transition_mass k p (A.β N p (k + 1))
  have e := StepData.integral_mul_push _ hker hΨ h1 _
    (A.mul_eval_integrable h (Nat.succ_le_of_lt hk) hΦ h2)
  rw [A.integral_levelLaw h (Nat.succ_le_of_lt hk), A.integral_levelLaw h hk.le]
  congr 1
  calc ∫ U, (A.levels.clock.op k p).lift (A.β N p (k + 1)) Ψ U * Φ U
          * (A.rep N p (k + 1)).eval U ∂prior G (A.S.side (k + 1) p)
      = ∫ U, (A.levels.clock.op k p).lift (A.β N p (k + 1)) Ψ U
          * (Φ U * (A.rep N p (k + 1)).eval U) ∂prior G (A.S.side (k + 1) p) :=
        integral_congr_ae (Eventually.of_forall fun U => mul_assoc _ _ _)
    _ = ∫ V, Ψ V * (A.levels.clock.op k p).push (A.β N p (k + 1))
          (fun U => Φ U * (A.rep N p (k + 1)).eval U) V ∂prior G (A.S.side k p) := e.symm
    _ = ∫ V, Ψ V * A.cond N p k Φ V * (A.rep N p k).eval V ∂prior G (A.S.side k p) :=
        integral_congr_ae (Eventually.of_forall fun V => by
          show Ψ V * _ = Ψ V * A.cond N p k Φ V * (A.rep N p k).eval V
          rw [mul_assoc, A.cond_mul_eval h hk hΦ h2 V])

/-- **The walk of level `k + 1`**: one step down to level `k` and back. -/
def levelWalk (N p k : ℕ) (Φ : Config G (A.S.side (k + 1) p) → ℝ) :
    Config G (A.S.side (k + 1) p) → ℝ :=
  (A.levels.clock.op k p).lift (A.β N p (k + 1)) (A.cond N p k Φ)

/-- **Ward at a level: the walk fixes the constants.** -/
theorem levelWalk_const (h : A.Selected) {N p k : ℕ} (hk : k < N) (c : ℝ)
    (U : Config G (A.S.side (k + 1) p)) : A.levelWalk N p k (fun _ => c) U = c := by
  have hker := A.levels.transition_mass k p (A.β N p (k + 1))
  have e : A.cond N p k (fun _ => c) = fun _ => c := funext (A.cond_const h hk c)
  unfold levelWalk
  rw [e]
  unfold StepData.lift
  simp only [smul_eq_mul]
  rw [integral_const_mul, hker.total U, mul_one]

/-- **The Born weights at a level: the walk is self-adjoint for the level law.** The pairing of `Ψ` with the walk
of `Φ` is the pairing, one level down, of the two conditional means; it is symmetric in `Φ` and `Ψ`. -/
theorem integral_mul_levelWalk (h : A.Selected) {N p k : ℕ} (hk : k < N)
    {Ψ Φ : Config G (A.S.side (k + 1) p) → ℝ} (hΨ : Measurable Ψ) (hΦ : Measurable Φ)
    {M₁ M₂ : ℝ} (h1 : ∀ U, |Ψ U| ≤ M₁) (h2 : ∀ U, |Φ U| ≤ M₂) :
    ∫ U, Ψ U * A.levelWalk N p k Φ U ∂A.levelLaw N p (k + 1)
      = ∫ V, A.cond N p k Ψ V * A.cond N p k Φ V ∂A.levelLaw N p k := by
  have e := A.integral_lift_mul h hk (A.cond_measurable h hk hΦ)
    (fun V => A.cond_abs_le h hk hΦ (abs_nonneg M₂) (fun U => (h2 U).trans (le_abs_self M₂)) V) hΨ h1
  calc ∫ U, Ψ U * A.levelWalk N p k Φ U ∂A.levelLaw N p (k + 1)
      = ∫ U, (A.levels.clock.op k p).lift (A.β N p (k + 1)) (A.cond N p k Φ) U * Ψ U
          ∂A.levelLaw N p (k + 1) :=
        integral_congr_ae (Eventually.of_forall fun U => mul_comm _ _)
    _ = ∫ V, A.cond N p k Φ V * A.cond N p k Ψ V ∂A.levelLaw N p k := e
    _ = ∫ V, A.cond N p k Ψ V * A.cond N p k Φ V ∂A.levelLaw N p k :=
        integral_congr_ae (Eventually.of_forall fun V => mul_comm _ _)

theorem integral_mul_levelWalk_comm (h : A.Selected) {N p k : ℕ} (hk : k < N)
    {Ψ Φ : Config G (A.S.side (k + 1) p) → ℝ} (hΨ : Measurable Ψ) (hΦ : Measurable Φ)
    {M₁ M₂ : ℝ} (h1 : ∀ U, |Ψ U| ≤ M₁) (h2 : ∀ U, |Φ U| ≤ M₂) :
    ∫ U, Ψ U * A.levelWalk N p k Φ U ∂A.levelLaw N p (k + 1)
      = ∫ U, Φ U * A.levelWalk N p k Ψ U ∂A.levelLaw N p (k + 1) := by
  rw [A.integral_mul_levelWalk h hk hΨ hΦ h1 h2, A.integral_mul_levelWalk h hk hΦ hΨ h2 h1]
  exact integral_congr_ae (Eventually.of_forall fun V => mul_comm _ _)

/-- **The loss of the level step is the loss of the level's walk**: `⟨Φ²⟩ − ⟨Φ · walk Φ⟩` at level `k + 1`. -/
theorem levelLoss_eq_walk (h : A.Selected) {N p k : ℕ} (hk : k < N)
    {Φ : Config G (A.S.side (k + 1) p) → ℝ} (hΦ : Measurable Φ) {M : ℝ} (hM : ∀ U, |Φ U| ≤ M) :
    A.levelLoss N p k Φ
      = ∫ U, Φ U ^ 2 ∂A.levelLaw N p (k + 1)
        - ∫ U, Φ U * A.levelWalk N p k Φ U ∂A.levelLaw N p (k + 1) := by
  rw [A.integral_mul_levelWalk h hk hΦ hΦ hM hM]
  unfold levelLoss
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun V => pow_two _)

/-! ### The entropy at a level, and the second law for the level step -/

/-- **The entropy at level `m`** of a positive function `f` of the level-`m` field: the reverse relative entropy
`−⟨log f⟩` in the level law (`R` of `YMGap/WalkEntropy.lean`, with the level law as the weights). -/
def levelR (N p m : ℕ) (f : Config G (A.S.side m p) → ℝ) : ℝ :=
  -∫ V, Real.log (f V) ∂A.levelLaw N p m

/-- For `0 < x ≤ M` and `0 < a ≤ M`: `−log a − (x − a)/a + (x − a)²/(4M²) ≤ −log x`. The tangent of `−log` at
`a`, with a square to spare (`log t ≤ 2(√t − 1)`). -/
lemma neg_log_tangent {x a M : ℝ} (hx : 0 < x) (ha : 0 < a) (hxM : x ≤ M) (haM : a ≤ M) :
    -Real.log a - (x - a) / a + (x - a) ^ 2 / (4 * M ^ 2) ≤ -Real.log x := by
  have hM : 0 < M := ha.trans_le haM
  obtain ⟨r, hr⟩ : ∃ r, r = Real.sqrt x := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = Real.sqrt a := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; exact Real.sqrt_pos.mpr hx
  have hq0 : 0 < q := by rw [hq]; exact Real.sqrt_pos.mpr ha
  have hqne : q ≠ 0 := hq0.ne'
  have hrx : r ^ 2 = x := by rw [hr]; exact Real.sq_sqrt hx.le
  have hqa : q ^ 2 = a := by rw [hq]; exact Real.sq_sqrt ha.le
  have hlr : Real.log r = Real.log x / 2 := by rw [hr]; exact Real.log_sqrt hx.le
  have hlq : Real.log q = Real.log a / 2 := by rw [hq]; exact Real.log_sqrt ha.le
  have h1 := Real.log_le_sub_one_of_pos (div_pos hr0 hq0)
  rw [Real.log_div hr0.ne' hqne, hlr, hlq] at h1
  have h3 : (r + q) ^ 2 ≤ 4 * M := by nlinarith [sq_nonneg (r - q)]
  have h4 : (r + q) ^ 2 * a ≤ 4 * M ^ 2 := by
    calc (r + q) ^ 2 * a ≤ 4 * M * M := mul_le_mul h3 haM ha.le (by positivity)
      _ = 4 * M ^ 2 := by ring
  have e : (x - a) ^ 2 = (r - q) ^ 2 * (r + q) ^ 2 := by
    rw [← hrx, ← hqa]
    ring
  have h2 : (x - a) ^ 2 / (4 * M ^ 2) ≤ (r - q) ^ 2 / a := by
    rw [div_le_div_iff₀ (by positivity) ha, e]
    calc (r - q) ^ 2 * (r + q) ^ 2 * a = (r - q) ^ 2 * ((r + q) ^ 2 * a) := by ring
      _ ≤ (r - q) ^ 2 * (4 * M ^ 2) := mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
  have h5 : (r - q) ^ 2 / a = (x - a) / a - 2 * (r / q) + 2 := by
    rw [← hrx, ← hqa]
    field_simp
    ring
  rw [h5] at h2
  linarith

/-- **Jensen for `−log` at a level, with the conditional variance to spare.** -/
theorem cond_neg_log_ge (h : A.Selected) {N p k : ℕ} (hk : k < N)
    {f : Config G (A.S.side (k + 1) p) → ℝ} (hf : Measurable f) {a₀ M : ℝ} (ha₀ : 0 < a₀)
    (hlo : ∀ U, a₀ ≤ f U) (hhi : ∀ U, f U ≤ M) (V : Config G (A.S.side k p)) :
    -Real.log (A.cond N p k f V)
        + (A.cond N p k (fun U => f U ^ 2) V - A.cond N p k f V ^ 2) / (4 * M ^ 2)
      ≤ A.cond N p k (fun U => -Real.log (f U)) V := by
  have hfM : ∀ U, |f U| ≤ M := fun U => by
    rw [abs_of_pos (ha₀.trans_le (hlo U))]
    exact hhi U
  obtain ⟨a, ha⟩ : ∃ a, a = A.cond N p k f V := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; exact ha₀.trans_le (A.cond_ge h hk hf hfM hlo V)
  have haM : a ≤ M := by rw [ha]; exact A.cond_le h hk hf hfM hhi V
  have hM : 0 < M := ha0.trans_le haM
  have hΓ : Measurable fun U => -Real.log (f U) := (Real.measurable_log.comp hf).neg
  have hΓb : ∀ U, |-Real.log (f U)| ≤ |Real.log a₀| + |Real.log M| := fun U => by
    rw [abs_neg, abs_le]
    have h1 := Real.log_le_log ha₀ (hlo U)
    have h2 := Real.log_le_log (ha₀.trans_le (hlo U)) (hhi U)
    constructor
    · linarith [neg_abs_le (Real.log a₀), abs_nonneg (Real.log M)]
    · linarith [le_abs_self (Real.log M), abs_nonneg (Real.log a₀)]
  have key := A.cond_tangent_le h hk hf hfM hΓ hΓb (-Real.log a + 1 + a ^ 2 / (4 * M ^ 2))
    (-(1 / a) - a / (2 * M ^ 2)) (1 / (4 * M ^ 2))
    (fun U => by
      have ht := neg_log_tangent (ha₀.trans_le (hlo U)) ha0 (hhi U) haM
      have e : -Real.log a + 1 + a ^ 2 / (4 * M ^ 2) + (-(1 / a) - a / (2 * M ^ 2)) * f U
            + 1 / (4 * M ^ 2) * f U ^ 2
          = -Real.log a - (f U - a) / a + (f U - a) ^ 2 / (4 * M ^ 2) := by
        field_simp
        ring
      rw [e]
      exact ht) V
  rw [← ha] at key ⊢
  have e2 : -Real.log a + 1 + a ^ 2 / (4 * M ^ 2) + (-(1 / a) - a / (2 * M ^ 2)) * a
        + 1 / (4 * M ^ 2) * A.cond N p k (fun U => f U ^ 2) V
      = -Real.log a + (A.cond N p k (fun U => f U ^ 2) V - a ^ 2) / (4 * M ^ 2) := by
    field_simp
    ring
  rw [e2] at key
  exact key

/-- **The second law for one level step, with the loss.** For a positive function `f` of the level-`(k + 1)`
field with `a₀ ≤ f ≤ M`, the entropy of its conditional mean at level `k`, plus the loss of the step over `4M²`, is
at most its entropy at level `k + 1`. -/
theorem levelR_step (h : A.Selected) {N p k : ℕ} (hk : k < N)
    {f : Config G (A.S.side (k + 1) p) → ℝ} (hf : Measurable f) {a₀ M : ℝ} (ha₀ : 0 < a₀)
    (haM : a₀ ≤ M) (hlo : ∀ U, a₀ ≤ f U) (hhi : ∀ U, f U ≤ M) :
    A.levelR N p k (A.cond N p k f) + A.levelLoss N p k f / (4 * M ^ 2)
      ≤ A.levelR N p (k + 1) f := by
  haveI := A.levelLaw_isProbabilityMeasure h (p := p) hk.le
  have hM0 : 0 < M := ha₀.trans_le haM
  have hfM : ∀ U, |f U| ≤ M := fun U => by
    rw [abs_of_pos (ha₀.trans_le (hlo U))]
    exact hhi U
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = |Real.log a₀| + |Real.log M| := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := by rw [hL]; positivity
  have hlogb : ∀ x : ℝ, a₀ ≤ x → x ≤ M → |Real.log x| ≤ L := fun x h1 h2 => by
    rw [hL, abs_le]
    have e1 := Real.log_le_log ha₀ h1
    have e2 := Real.log_le_log (ha₀.trans_le h1) h2
    constructor
    · linarith [neg_abs_le (Real.log a₀), abs_nonneg (Real.log M)]
    · linarith [le_abs_self (Real.log M), abs_nonneg (Real.log a₀)]
  have hΓ : Measurable fun U => -Real.log (f U) := (Real.measurable_log.comp hf).neg
  have hΓb : ∀ U, |-Real.log (f U)| ≤ L := fun U => by
    rw [abs_neg]
    exact hlogb _ (hlo U) (hhi U)
  have hc : Measurable (A.cond N p k f) := A.cond_measurable h hk hf
  have hclo : ∀ V, a₀ ≤ A.cond N p k f V := fun V => A.cond_ge h hk hf hfM hlo V
  have hchi : ∀ V, A.cond N p k f V ≤ M := fun V => A.cond_le h hk hf hfM hhi V
  have hsq : Measurable fun U => f U ^ 2 := hf.pow_const 2
  have hsqb : ∀ U, |f U ^ 2| ≤ M ^ 2 := fun U => by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hfM U) 2
  have e1 : A.levelR N p (k + 1) f
      = ∫ V, A.cond N p k (fun U => -Real.log (f U)) V ∂A.levelLaw N p k := by
    rw [← A.integral_levelLaw_cond h hk hΓ hΓb, levelR, integral_neg]
  have i1 : Integrable (fun V => -Real.log (A.cond N p k f V)) (A.levelLaw N p k) :=
    Integrable.of_bound (Real.measurable_log.comp hc).neg.aestronglyMeasurable L
      (Eventually.of_forall fun V => by
        rw [Real.norm_eq_abs, abs_neg]
        exact hlogb _ (hclo V) (hchi V))
  have i2 : Integrable (fun V => (A.cond N p k (fun U => f U ^ 2) V - A.cond N p k f V ^ 2)
      / (4 * M ^ 2)) (A.levelLaw N p k) :=
    Integrable.of_bound ((((A.cond_measurable h hk hsq).sub (hc.pow_const 2)).div_const
      (4 * M ^ 2))).aestronglyMeasurable ((M ^ 2 + M ^ 2) / (4 * M ^ 2))
      (Eventually.of_forall fun V => by
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * M ^ 2)]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have b1 := A.cond_abs_le h hk hsq (sq_nonneg M) hsqb V
        have b2 : |A.cond N p k f V ^ 2| ≤ M ^ 2 := by
          rw [abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (A.cond_abs_le h hk hf hM0.le hfM V) 2
        exact (abs_sub _ _).trans (add_le_add b1 b2))
  have i3 : Integrable (A.cond N p k fun U => -Real.log (f U)) (A.levelLaw N p k) :=
    Integrable.of_bound (A.cond_measurable h hk hΓ).aestronglyMeasurable L
      (Eventually.of_forall fun V => by
        rw [Real.norm_eq_abs]
        exact A.cond_abs_le h hk hΓ hL0 hΓb V)
  have e3 : A.levelR N p k (A.cond N p k f) + A.levelLoss N p k f / (4 * M ^ 2)
      = ∫ V, (-Real.log (A.cond N p k f V)
          + (A.cond N p k (fun U => f U ^ 2) V - A.cond N p k f V ^ 2) / (4 * M ^ 2))
          ∂A.levelLaw N p k := by
    rw [integral_add i1 i2, integral_neg, integral_div, ← A.levelLoss_eq h hk hf hfM, levelR]
  rw [e1, e3]
  exact integral_mono (i1.add i2) i3 fun V => A.cond_neg_log_ge h hk hf ha₀ hlo hhi V

/-- **The second law for one level step.** The entropy does not increase from level `k + 1` to level `k`. -/
theorem levelR_cond_le (h : A.Selected) {N p k : ℕ} (hk : k < N)
    {f : Config G (A.S.side (k + 1) p) → ℝ} (hf : Measurable f) {a₀ M : ℝ} (ha₀ : 0 < a₀)
    (haM : a₀ ≤ M) (hlo : ∀ U, a₀ ≤ f U) (hhi : ∀ U, f U ≤ M) :
    A.levelR N p k (A.cond N p k f) ≤ A.levelR N p (k + 1) f := by
  have hfM : ∀ U, |f U| ≤ M := fun U => by
    rw [abs_of_pos (ha₀.trans_le (hlo U))]
    exact hhi U
  have h1 := A.levelR_step h hk hf ha₀ haM hlo hhi
  have h2 : 0 ≤ A.levelLoss N p k f / (4 * M ^ 2) :=
    div_nonneg (A.levelLoss_nonneg h hk hf hfM) (by positivity)
  linarith

/-! ### Every level -/

/-- **The descent of a real observable**: from level `j + k` to level `j`, `k` steps of `cond`. -/
def condDownR (N p j : ℕ) :
    (k : ℕ) → (Config G (A.S.side (j + k) p) → ℝ) → Config G (A.S.side j p) → ℝ
  | 0, Φ => Φ
  | k + 1, Φ => condDownR N p j k (A.cond N p (j + k) Φ)

theorem condDownR_succ (N p j k : ℕ) (Φ : Config G (A.S.side (j + (k + 1)) p) → ℝ) :
    A.condDownR N p j (k + 1) Φ = A.condDownR N p j k (A.cond N p (j + k) Φ) := rfl

theorem condDownR_measurable (h : A.Selected) {N p j : ℕ} (k : ℕ) (hk : j + k ≤ N)
    {Φ : Config G (A.S.side (j + k) p) → ℝ} (hΦ : Measurable Φ) :
    Measurable (A.condDownR N p j k Φ) := by
  induction k with
  | zero => exact hΦ
  | succ k ih =>
    rw [A.condDownR_succ]
    exact ih (by omega) (A.cond_measurable h (show j + k < N by omega) hΦ)

/-- The descent keeps a function between its bounds. -/
theorem condDownR_mem (h : A.Selected) {N p j : ℕ} (k : ℕ) (hk : j + k ≤ N)
    {Φ : Config G (A.S.side (j + k) p) → ℝ} (hΦ : Measurable Φ) {a b : ℝ}
    (ha : ∀ U, a ≤ Φ U) (hb : ∀ U, Φ U ≤ b) (V : Config G (A.S.side j p)) :
    a ≤ A.condDownR N p j k Φ V ∧ A.condDownR N p j k Φ V ≤ b := by
  induction k with
  | zero => exact ⟨ha V, hb V⟩
  | succ k ih =>
    have hk' : j + k < N := by omega
    have hM : ∀ U, |Φ U| ≤ max |a| |b| := fun U =>
      abs_le.mpr ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, ha U],
        by linarith [le_abs_self b, le_max_right |a| |b|, hb U]⟩
    rw [A.condDownR_succ]
    exact ih (by omega) (A.cond_measurable h hk' hΦ) (fun W => A.cond_ge h hk' hΦ hM ha W)
      (fun W => A.cond_le h hk' hΦ hM hb W)

/-- **The tower property over any number of levels**, for a real observable. -/
theorem integral_levelLaw_condDownR (h : A.Selected) {N p j : ℕ} (k : ℕ) (hk : j + k ≤ N)
    {Φ : Config G (A.S.side (j + k) p) → ℝ} (hΦ : Measurable Φ) {M : ℝ} (hM : ∀ U, |Φ U| ≤ M) :
    ∫ U, Φ U ∂A.levelLaw N p (j + k) = ∫ V, A.condDownR N p j k Φ V ∂A.levelLaw N p j := by
  have hM0 : 0 ≤ |M| := abs_nonneg M
  have hM' : ∀ U, |Φ U| ≤ |M| := fun U => (hM U).trans (le_abs_self M)
  clear hM
  generalize |M| = M' at hM0 hM'
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk' : j + k < N := by omega
    rw [A.condDownR_succ]
    exact (A.integral_levelLaw_cond h hk' hΦ hM').trans
      (ih (by omega) (A.cond_measurable h hk' hΦ) (fun W => A.cond_abs_le h hk' hΦ hM0 hM' W))

/-- **The loss of the descent** from level `j + k` to level `j`: the mean square lost. -/
def descentLoss (N p j k : ℕ) (Φ : Config G (A.S.side (j + k) p) → ℝ) : ℝ :=
  ∫ U, Φ U ^ 2 ∂A.levelLaw N p (j + k) - ∫ V, A.condDownR N p j k Φ V ^ 2 ∂A.levelLaw N p j

/-- **The loss of the descent is the sum of the losses of its level steps.** -/
theorem descentLoss_succ (N p j k : ℕ) (Φ : Config G (A.S.side (j + (k + 1)) p) → ℝ) :
    A.descentLoss N p j (k + 1) Φ
      = A.levelLoss N p (j + k) Φ + A.descentLoss N p j k (A.cond N p (j + k) Φ) := by
  show (∫ U, Φ U ^ 2 ∂A.levelLaw N p (j + k + 1))
        - ∫ V, A.condDownR N p j k (A.cond N p (j + k) Φ) V ^ 2 ∂A.levelLaw N p j
      = ((∫ U, Φ U ^ 2 ∂A.levelLaw N p (j + k + 1))
          - ∫ V, A.cond N p (j + k) Φ V ^ 2 ∂A.levelLaw N p (j + k))
        + ((∫ U, A.cond N p (j + k) Φ U ^ 2 ∂A.levelLaw N p (j + k))
          - ∫ V, A.condDownR N p j k (A.cond N p (j + k) Φ) V ^ 2 ∂A.levelLaw N p j)
  ring

theorem descentLoss_zero (N p j : ℕ) (Φ : Config G (A.S.side (j + 0) p) → ℝ) :
    A.descentLoss N p j 0 Φ = 0 := by
  show (∫ U, Φ U ^ 2 ∂A.levelLaw N p j) - ∫ V, Φ V ^ 2 ∂A.levelLaw N p j = 0
  exact sub_self _

theorem descentLoss_nonneg (h : A.Selected) {N p j : ℕ} (k : ℕ) (hk : j + k ≤ N)
    {Φ : Config G (A.S.side (j + k) p) → ℝ} (hΦ : Measurable Φ) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ U, |Φ U| ≤ M) : 0 ≤ A.descentLoss N p j k Φ := by
  induction k with
  | zero => exact (A.descentLoss_zero N p j Φ).ge
  | succ k ih =>
    have hk' : j + k < N := by omega
    rw [A.descentLoss_succ]
    exact add_nonneg (A.levelLoss_nonneg h hk' hΦ hM)
      (ih (by omega) (A.cond_measurable h hk' hΦ) (fun W => A.cond_abs_le h hk' hΦ hM0 hM W))

/-- **The second law through every level, with the loss.** For a positive function `f` of the level-`(j + k)`
field with `a₀ ≤ f ≤ M`, the entropy of its descent to level `j`, plus the loss of the descent over `4M²`, is at
most its entropy at level `j + k`. With `j + k = N` the function is an observable of the Wilson lattice, and
with `j = 0` the descent reaches the reference level. -/
theorem levelR_descent (h : A.Selected) {N p j : ℕ} (k : ℕ) (hk : j + k ≤ N)
    {f : Config G (A.S.side (j + k) p) → ℝ} (hf : Measurable f) {a₀ M : ℝ} (ha₀ : 0 < a₀)
    (haM : a₀ ≤ M) (hlo : ∀ U, a₀ ≤ f U) (hhi : ∀ U, f U ≤ M) :
    A.levelR N p j (A.condDownR N p j k f) + A.descentLoss N p j k f / (4 * M ^ 2)
      ≤ A.levelR N p (j + k) f := by
  induction k with
  | zero =>
    rw [A.descentLoss_zero, zero_div, add_zero]
    exact le_rfl
  | succ k ih =>
    have hk' : j + k < N := by omega
    have hfM : ∀ U, |f U| ≤ M := fun U => by
      rw [abs_of_pos (ha₀.trans_le (hlo U))]
      exact hhi U
    have step := A.levelR_step h hk' hf ha₀ haM hlo hhi
    have rest := ih (by omega) (A.cond_measurable h hk' hf)
      (fun W => A.cond_ge h hk' hf hfM hlo W) (fun W => A.cond_le h hk' hf hfM hhi W)
    rw [A.condDownR_succ, A.descentLoss_succ, add_div]
    refine le_trans ?_ step
    linarith [rest]

/-- **The second law through every level.** The entropy does not increase along the descent. -/
theorem levelR_condDownR_le (h : A.Selected) {N p j : ℕ} (k : ℕ) (hk : j + k ≤ N)
    {f : Config G (A.S.side (j + k) p) → ℝ} (hf : Measurable f) {a₀ M : ℝ} (ha₀ : 0 < a₀)
    (haM : a₀ ≤ M) (hlo : ∀ U, a₀ ≤ f U) (hhi : ∀ U, f U ≤ M) :
    A.levelR N p j (A.condDownR N p j k f) ≤ A.levelR N p (j + k) f := by
  have hfM : ∀ U, |f U| ≤ M := fun U => by
    rw [abs_of_pos (ha₀.trans_le (hlo U))]
    exact hhi U
  have h1 := A.levelR_descent h k hk hf ha₀ haM hlo hhi
  have h2 : 0 ≤ A.descentLoss N p j k f / (4 * M ^ 2) :=
    div_nonneg (A.descentLoss_nonneg h k hk hf (ha₀.le.trans haM) hfM) (by positivity)
  linarith

/-- **The entropy of a density is nonnegative, at every level.** If `f` is positive with mean one in the level
law, `−⟨log f⟩ ≥ 0` (`log x ≤ x − 1`). -/
theorem levelR_nonneg (h : A.Selected) {N p m : ℕ} (hm : m ≤ N)
    {f : Config G (A.S.side m p) → ℝ} (hf : Measurable f) {a₀ M : ℝ} (ha₀ : 0 < a₀)
    (hlo : ∀ U, a₀ ≤ f U) (hhi : ∀ U, f U ≤ M) (hone : ∫ U, f U ∂A.levelLaw N p m = 1) :
    0 ≤ A.levelR N p m f := by
  haveI := A.levelLaw_isProbabilityMeasure h (p := p) hm
  have hfi : Integrable f (A.levelLaw N p m) :=
    Integrable.of_bound hf.aestronglyMeasurable M (Eventually.of_forall fun U => by
      rw [Real.norm_eq_abs, abs_of_pos (ha₀.trans_le (hlo U))]
      exact hhi U)
  have hli : Integrable (fun U => Real.log (f U)) (A.levelLaw N p m) :=
    Integrable.of_bound (Real.measurable_log.comp hf).aestronglyMeasurable
      (|Real.log a₀| + |Real.log M|) (Eventually.of_forall fun U => by
        rw [Real.norm_eq_abs, abs_le]
        have e1 := Real.log_le_log ha₀ (hlo U)
        have e2 := Real.log_le_log (ha₀.trans_le (hlo U)) (hhi U)
        constructor
        · linarith [neg_abs_le (Real.log a₀), abs_nonneg (Real.log M)]
        · linarith [le_abs_self (Real.log M), abs_nonneg (Real.log a₀)])
  have hle : ∫ U, Real.log (f U) ∂A.levelLaw N p m ≤ ∫ U, (f U - 1) ∂A.levelLaw N p m :=
    integral_mono hli (hfi.sub (integrable_const 1)) fun U =>
      Real.log_le_sub_one_of_pos (ha₀.trans_le (hlo U))
  rw [integral_sub hfi (integrable_const 1), hone, integral_const] at hle
  simp at hle
  unfold levelR
  linarith

/-- At the top level the entropy is taken in the Wilson law. -/
theorem levelR_top (h : A.Selected) (N p : ℕ) (f : Config G (A.S.side N p) → ℝ) :
    A.levelR N p N f = -∫ U, Real.log (f U) ∂law G (A.S.side N p) (A.β N p N) := by
  unfold levelR
  rw [A.levelLaw_top h]

end YM.RG.History
