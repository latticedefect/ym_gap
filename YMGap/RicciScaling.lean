import Mathlib

/-!
# The Ricci-scaling door and the mass of a dilation (2026-11-22)

Tom, 2026-11-22, on the second of the two rh-lean pieces offered: "Mass from defect and distortion (WidenRicci,
FlowedPrimes)… positive approximants whose defect shrinks by e^(−δ) at each flow step force positivity at the end…
The abstract core is Mathlib-only and easy to port."

## Where it comes from

rh-lean, read end to end, the parts that use Mathlib only; the changes are in `RicciScaling.pin.diff`:

* `intake/raw/plans_2026-11-21/widen_ricci/WidenRicci.lean` (`RH.WidenRicci`): the dilation of the widening step and
  its Ricci time, and the pole operator under a dilation: `stepDilation`, `one_lt_stepDilation`, `prod_stepDilation`,
  `ricciTime`, `ricciEigen`, `ricciEigen_dilation`, `ricciTime_path`, `poleOp`, `deriv_dilate`, `poleOp_dilate`. Not
  the four statements about rh-lean's windows and Weil form (`isWindow_compress`, `moment_compress_eq_zero`,
  `weilForm_step_ricci`, `widen_iff_ricci`).
* `Vendor/Nov01/BanachWiden.lean` (`contraction_of_ricciScaling_vendored`, sealed there as
  `RH.Thesis.BanachWiden.contraction_of_ricciScaling`): the contraction of the distance.
* `intake/raw/plans_2026-11-21/widen_ricci/FlowedPrimes.lean`: `le_of_lower_geom`, the door `widen_of_ricciScaling`,
  `exp_flow`, the flow `flowFamily`, `flowFamily_scale`, `flowFamily_pos_iff`, **abstracted**: rh-lean states them for
  its level-`n` Weil form `W_n(g)` on windows; here the target is any real number `W` and the flow's time any `t > 0`. The
  proofs are the sources' with that substitution. Not the flowed-primes start and its door (rh-lean's windows).

## What is here

* **The door** (`nonneg_of_ricciScaling`): numbers `Q k ≥ 0` whose distance to `W` contracts,
  `Q (k+1) − W = e^{−Δ_k}(Q k − W)` with `Δ_k ≥ δ > 0`, force `W ≥ 0`. The distance contracts by `e^{−δ}` per step
  (`contraction_of_ricciScaling`), so `W` is a limit of nonnegative numbers (`le_of_lower_geom`).
* **The flow** `flowFamily W Q0 t k = W + e^{−kt}(Q0 − W)` from a start `Q0` to the target `W`: it meets the door with
  `Δ_k = t` (`flowFamily_scale`), and from a nonnegative start it stays nonnegative exactly when `W ≥ 0`
  (`flowFamily_pos_iff`).
* **The dilation and its Ricci time.** `stepDilation n = log(n+1)/log n`, the steps multiply to `log N/log 3`
  (`prod_stepDilation`); a dilation `λ` is the hyperbolic Ricci flow at time `(λ² − 1)/2` (`ricciEigen_dilation`).
* **The mass of a dilation** (`poleOp_dilate`): on `h(·/λ)` the operator `−d²/dw² + ¼` is `λ⁻²` times the same operator
  plus the mass `(1 − λ⁻²)/4`. In rh-lean: dilating the photon's leg creates a mass; "under a flow of everything the form
  would only be rescaled; the step is the defect between the flowed metric and the rigid primes".

## What it is for here

`ProofPath` Part IX: the soft regime of the stiffness. One doubling drops a stiff cell by a bounded amount (P2, the
running's step); below a threshold rh-lean's door is the right shape, the stiffness contracting by a fixed factor per
doubling toward `0`, the stiffness bounds along the doublings being `flowFamily 0 θ δ k`.

## What it does not do

Nothing here is about the Yang–Mills measure: these are facts about real numbers and functions on `ℝ`. Nothing here is
a step on `WordLossContraction`.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.RicciScaling

/-! ## The dilation of a step and its Ricci time (rh-lean `RH.WidenRicci`) -/

/-- The dilation of the widening step at level `n`: `λ_n = log(n+1)/log n`. -/
def stepDilation (n : ℕ) : ℝ := Real.log ((n : ℝ) + 1) / Real.log n

theorem log_pos_of_two_le {n : ℕ} (hn : 2 ≤ n) : 0 < Real.log (n : ℝ) :=
  Real.log_pos (by exact_mod_cast (show 1 < n by omega))

theorem one_lt_stepDilation {n : ℕ} (hn : 2 ≤ n) : 1 < stepDilation n := by
  unfold stepDilation
  have h0 := log_pos_of_two_le hn
  rw [one_lt_div h0]
  exact Real.log_lt_log (by exact_mod_cast (show 0 < n by omega)) (by linarith)

theorem stepDilation_pos {n : ℕ} (hn : 2 ≤ n) : 0 < stepDilation n := lt_trans one_pos (one_lt_stepDilation hn)

/-- **The steps multiply to the whole path**: `∏_{3 ≤ k < N} λ_k = log N / log 3`. -/
theorem prod_stepDilation {N : ℕ} (hN : 3 ≤ N) :
    ∏ k ∈ Finset.Ico 3 N, stepDilation k = Real.log N / Real.log 3 := by
  induction N, hN using Nat.le_induction with
  | base => simp [div_self (Real.log_pos (by norm_num : (1 : ℝ) < 3)).ne']
  | succ N hN ih =>
    rw [Finset.prod_Ico_succ_top hN, ih]
    unfold stepDilation
    have hN0 : Real.log (N : ℝ) ≠ 0 := (log_pos_of_two_le (by omega)).ne'
    push_cast
    field_simp

/-- The Ricci time of a dilation `λ` on a hyperbolic surface: `g(t) = (1 + 2t) g₀` with `1 + 2t = λ²`. -/
def ricciTime (lam : ℝ) : ℝ := (lam ^ 2 - 1) / 2

theorem one_add_two_ricciTime (lam : ℝ) : 1 + 2 * ricciTime lam = lam ^ 2 := by
  unfold ricciTime; ring

/-- The hyperbolic Ricci flow at time `t` divides a Laplace eigenvalue `μ` by `1 + 2t`. -/
def ricciEigen (t μ : ℝ) : ℝ := μ / (1 + 2 * t)

/-- **The dilation is the flow on the spectrum**: `(¼ + u²)/(1 + 2t) = 1/(4λ²) + (u/λ)²` at `t = ricciTime λ`. -/
theorem ricciEigen_dilation (lam u : ℝ) (hl : lam ≠ 0) :
    ricciEigen (ricciTime lam) (1 / 4 + u ^ 2) = 1 / (4 * lam ^ 2) + (u / lam) ^ 2 := by
  unfold ricciEigen
  rw [one_add_two_ricciTime]
  field_simp

theorem ricciTime_step_pos {n : ℕ} (hn : 2 ≤ n) : 0 < ricciTime (stepDilation n) := by
  unfold ricciTime
  have := one_lt_stepDilation hn
  nlinarith

/-- **The whole path to level `N` is one flow**: `1 + 2T = (log N / log 3)²`. -/
theorem ricciTime_path {N : ℕ} (hN : 3 ≤ N) :
    1 + 2 * ricciTime (∏ k ∈ Finset.Ico 3 N, stepDilation k) = (Real.log N / Real.log 3) ^ 2 := by
  rw [one_add_two_ricciTime, prod_stepDilation hN]

/-! ## The mass of a dilation (rh-lean `RH.WidenRicci`) -/

/-- The pole operator with mass `c`: `−h'' + c h`; the photon's leg is `c = ¼`. -/
def poleOp (c : ℝ) (h : ℝ → ℝ) (w : ℝ) : ℝ := -(deriv (deriv h) w) + c * h w

theorem deriv_dilate (lam : ℝ) {h : ℝ → ℝ} (hh : Differentiable ℝ h) :
    deriv (fun w => h (w / lam)) = fun w => deriv h (w / lam) / lam := by
  funext w
  have hd : HasDerivAt (fun w => w / lam) (1 / lam) w := (hasDerivAt_id w).div_const lam
  have := ((hh (w / lam)).hasDerivAt.comp w hd).deriv
  change deriv (h ∘ fun w => w / lam) w = _
  rw [this]
  ring

/-- **The dilated photon leg is the Ricci-flowed leg plus a mass**: on `h(·/λ)`,
`−d²/dw² + ¼ = λ⁻²(−d²/du² + ¼) + (1 − λ⁻²)/4`, read at `u = w/λ`. -/
theorem poleOp_dilate {lam : ℝ} (hl : lam ≠ 0) {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h) (w : ℝ) :
    poleOp (1 / 4) (fun w => h (w / lam)) w =
      lam⁻¹ ^ 2 * poleOp (1 / 4) h (w / lam) + (1 - lam⁻¹ ^ 2) / 4 * h (w / lam) := by
  have h1 : Differentiable ℝ h := hh.differentiable (by norm_num)
  have h2 : Differentiable ℝ (deriv h) := (hh.iterate_deriv' 1 1).differentiable (by norm_num)
  have e1 := deriv_dilate lam h1
  have e2 : deriv (fun w => deriv h (w / lam) / lam) = fun w => deriv (deriv h) (w / lam) / lam / lam := by
    funext v
    have := congrFun (deriv_dilate lam h2) v
    rw [show (fun w => deriv h (w / lam) / lam) = fun w => (fun w => deriv h (w / lam)) w * lam⁻¹ by
      funext x; ring]
    rw [deriv_mul_const_field, this]
    ring
  unfold poleOp
  rw [e1, e2]
  field_simp
  ring

/-! ## The door (rh-lean `BanachWiden`, `FlowedPrimes`, abstracted) -/

/-- **The distance contracts.** If `d (k+1) = e^{−Δ_k} d k` with `Δ_k ≥ δ`, then `|d (k+1)| ≤ e^{−δ} |d k|`. -/
theorem contraction_of_ricciScaling (d : ℕ → ℝ) (Δ : ℕ → ℝ) {δ : ℝ}
    (hΔ : ∀ k, δ ≤ Δ k) (hscale : ∀ k, d (k + 1) = Real.exp (-Δ k) * d k) :
    ∀ k, |d (k + 1)| ≤ Real.exp (-δ) * |d k| := by
  intro k
  rw [hscale k, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [hΔ k])) (abs_nonneg _)

theorem le_of_lower_geom {W C r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (h : ∀ k : ℕ, -(r ^ k * C) ≤ W) : 0 ≤ W := by
  have ht : Filter.Tendsto (fun k : ℕ => -(r ^ k * C)) Filter.atTop (nhds 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const C
    simpa using this.neg
  exact le_of_tendsto' ht h

/-- **The Ricci-scaling door.** Nonnegative numbers `Q k` whose distance to `W` contracts by `e^{−Δ_k}`, `Δ_k ≥ δ > 0`,
force `W ≥ 0`. -/
theorem nonneg_of_ricciScaling (Q : ℕ → ℝ) (W : ℝ) (hpos : ∀ k, 0 ≤ Q k)
    (hscale : ∃ δ : ℝ, 0 < δ ∧ ∃ Δ : ℕ → ℝ, (∀ k, δ ≤ Δ k) ∧
      ∀ k, Q (k + 1) - W = Real.exp (-Δ k) * (Q k - W)) : 0 ≤ W := by
  obtain ⟨δ, hδ, Δ, hΔ, hrec⟩ := hscale
  set d : ℕ → ℝ := fun k => Q k - W with hd
  have hc := contraction_of_ricciScaling d Δ hΔ (fun k => hrec k)
  have hb : ∀ k : ℕ, |d k| ≤ Real.exp (-δ) ^ k * |d 0| := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc |d (k + 1)| ≤ Real.exp (-δ) * |d k| := hc k
        _ ≤ Real.exp (-δ) * (Real.exp (-δ) ^ k * |d 0|) := by gcongr
        _ = Real.exp (-δ) ^ (k + 1) * |d 0| := by ring
  refine le_of_lower_geom (r := Real.exp (-δ)) (C := |d 0|) (Real.exp_pos _).le
    (Real.exp_lt_one_iff.2 (by linarith)) (fun k => ?_)
  have h1 := hpos k
  have h2 : Q k - W ≤ |d k| := le_abs_self _
  linarith [hb k]

/-- **The flow along Ricci time** from a start `Q0` to the target `W`, time `t` per step. -/
def flowFamily (W Q0 t : ℝ) (k : ℕ) : ℝ := W + Real.exp (-((k : ℝ) * t)) * (Q0 - W)

theorem exp_flow (t : ℝ) (k : ℕ) : Real.exp (-((k : ℝ) * t)) = Real.exp (-t) ^ k := by
  rw [← Real.exp_nat_mul]; congr 1; ring

/-- **The flow meets the door's contraction** with `Δ_k = t`. -/
theorem flowFamily_scale (W Q0 : ℝ) {t : ℝ} (ht : 0 < t) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ Δ : ℕ → ℝ, (∀ k, δ ≤ Δ k) ∧
      ∀ k, flowFamily W Q0 t (k + 1) - W = Real.exp (-Δ k) * (flowFamily W Q0 t k - W) := by
  refine ⟨t, ht, fun _ => t, fun _ => le_rfl, fun k => ?_⟩
  unfold flowFamily
  rw [exp_flow, exp_flow]
  ring

/-- **From a nonnegative start the flow stays nonnegative exactly when the target is.** -/
theorem flowFamily_pos_iff (W Q0 : ℝ) {t : ℝ} (ht : 0 < t) (h0 : 0 ≤ Q0) :
    (∀ k, 0 ≤ flowFamily W Q0 t k) ↔ 0 ≤ W := by
  set r := Real.exp (-t) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by linarith)
  constructor
  · intro h
    refine le_of_lower_geom hr0 hr1 (C := |Q0 - W|) (fun k => ?_)
    have := h k
    unfold flowFamily at this
    rw [exp_flow, ← hr] at this
    have hk : 0 ≤ r ^ k := pow_nonneg hr0 k
    have : r ^ k * (Q0 - W) ≤ r ^ k * |Q0 - W| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) hk
    linarith
  · intro hW k
    unfold flowFamily
    rw [exp_flow, ← hr]
    have hk0 : 0 ≤ r ^ k := pow_nonneg hr0 k
    have hk1 : r ^ k ≤ 1 := pow_le_one₀ hr0 hr1.le
    nlinarith

/-- The flow to the target `0` is the geometric sequence: `flowFamily 0 Q0 t k = (e^{−t})^k · Q0`. -/
theorem flowFamily_zero (Q0 t : ℝ) (k : ℕ) : flowFamily 0 Q0 t k = Real.exp (-t) ^ k * Q0 := by
  unfold flowFamily
  rw [exp_flow]
  ring

end YangMills.RicciScaling
