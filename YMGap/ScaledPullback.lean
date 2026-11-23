import YMGap.TowerPullback

/-!
# The scaled pullback: backwards, the half-step gets smaller (2026-11-23)

Tom, 2026-11-23: "if you take a half step and your are double.. if you go backwards the half steps gets smaller wick
rotation"; "Yes, state it".

## Where it stood

* **`TowerPullback`** pulls Ramanujan pages back into their chamber at one step `h`, dominated by the lazy half-step
  `(1 + P)/2`. That contracts their semigroup by `(1 + √κ₀)/2`, a fixed rate per step. Tied to their lattice step it
  is false at weak coupling: `e^{−am} → 1`, while the tower's rate stays below one.
* **The record.** Two half-steps double the torus (`HalfStepClock.two_halfSteps`). The Wick rotation puts the vacuum at
  the Wick distance `½ log q`, with contraction `1/cosh(½ log q)` (`LadderGap.wickEnergy_photon`,
  `contraction_eq_sech`). With `q = e^h`, the tree's gap tends to the plane's like `h²/4`
  (`LadderGap.tree_gap_scaling`).

## What is here

Going backwards the step halves at each level, `h_k = h₀/2^k`, and so does the weight of the half-step,
`ε_k = ε₀/2^k`. The page is kept, and so are its norm `q` and the bound of Ramanujan; only the weight shrinks.
`L_ε = (1 − ε) + ε P` is the half-step of weight `ε` (`TowerPullback.lazy` is `ε = ½`). It is the discrete form of
the walk in imaginary time `e^{−t(1 − P)}`.

**The page.**
* `lazyW`; `lazyW_matter`.
* **`lazyW_sq_le`**: `Σ m (L_ε u)² ≤ (1 − ε(1 − √κ))² Σ m u²` for `0 ≤ ε ≤ 1`.
* **`lazyW_sq_ge`**: `(1 − ε(1 + √κ))² Σ m u² ≤ Σ m (L_ε u)²` for `0 ≤ ε ≤ ½`.

Both are Ramanujan with Cauchy–Schwarz for the masses.

**The statement** (open).
* `PagePullbackW V h ε P`: as `TowerPullback.PagePullback`, dominated by `L_ε`.
* `TowerPullbackW V h ε κ₀`: Ramanujan pages with `κ ≤ κ₀`, their pullbacks, images dense off the ground space.
* **`ScaledPullbackAt V h₀ ε₀ κ₀`**: one at every level `k`, at the step `h₀/2^k` and the weight `ε₀/2^k`.
* `FamilyScaledPullback`: one along every family their construction returns.

**The theorems** (proved).
* `TowerPullbackW.offGround_contract`: `‖e^{−hH} v‖ ≤ (1 − ε(1 − √κ₀)) ‖v‖` off the ground space.
* `iterate_le`: off the ground space a contraction at the step `h` is a contraction by `rⁿ` at `n h`.
* **`ScaledPullbackAt.offGround_exp`**: from any one level `k`, `‖e^{−h₀H} v‖ ≤ e^{−ε₀(1 − √κ₀)} ‖v‖` off the ground
  space. The physical rate `ε₀(1 − √κ₀)/h₀` is the same from every level: the `2^k` steps of level `k` give
  `(1 − ε₀δ/2^k)^{2^k} ≤ e^{−ε₀δ}`.
* **`wordLossContraction_of_scaledPullback`**: `FamilyScaledPullback → WordLossContraction`, and the terminal.
* **The converse at every level.** `floor_of_gap`: if `ε₀(1 + √κ) ≤ m h₀/(1 + m h₀)`, then
  `e^{−m h₀/2^k} ≤ 1 − (ε₀/2^k)(1 + √κ)` at every `k`. **`PagePullbackW.ofGap`**: so a gap `m` makes every isometry
  off the ground space a pullback of every page at every level, at the steps `h₀/2^k`, which reach their lattice
  steps.

## What it is

The scaled pullback is the gap in a form that holds at every scale.
* **Both directions.** It gives the gap `m ≥ c(1 − √κ₀)`, with `c = ε₀/h₀`. A gap `m` gives it at every level,
  with any `c` up to `m/((1 + √κ)(1 + m h₀))`. At `q = 2` the two bounds differ by `(1 + √κ)/(1 − √κ) ≈ 35`.
* **Consistent at weak coupling.** Unlike the fixed-step pullback there is no contradiction at small steps: the
  rate per step tends to one as the step does.
* **The scale.** `c = ε₀/h₀` is the physical scale, the weight of the half-step per unit of time. Nothing in the
  tower sets it, because the half-step doubles the same way at every level. In Yang–Mills it has to come from the
  running coupling.
* **The hyperbolic limit.** In the Wick limit `q = e^h → 1` the walk becomes the heat semigroup of the hyperbolic
  plane, with continuous spectrum from `¼` and the gap set by the curvature (`|K|/4`). That limit leaves the
  arithmetic and is not formalised here; the version here keeps the page.

## The scale, worked out (Tom: "with the kerr black hole plank scale and exttreaml at C and we have the angle can't you work it out")

The value of `c` is fixed by the record, by their running coupling.
* **The Planck cell.** `ProofPath.planck_gap_eq` puts the Planck cell where their flow reaches
  `planckCoupling G n = n · slope · log φ` (SU(3): 86 at `n = 214`, 97 at 240). A gap `φ^{−n}` per Planck length is
  then `e^{−bar/slope}` per unit of their length, whatever `n`. So `c`, in their units, is of order `e^{−bar/slope}`:
  dimensional transmutation.
* **The Kerr hole near extremality.** rh-lean `ErgoTemp.surface_gravity_prime` gives `κ₊ = tanh(touch)/p` at the
  prime's hole, and `surface_gravity_extremal` makes it zero where the horizons meet (rung 2, touch 0). Backwards,
  as the half-step shrinks toward the extremal hole, the Hawking temperature falls linearly in the angle while the gap
  falls as its square (`LadderGap.tree_gap_scaling`). That is the shape `ε ∝ h`: the weight of the half-step per
  unit of time stays fixed.

What knowing `c` does not give.
* The theorems here need some `c > 0`, not its value. Any smaller `c` also works (`PagePullbackW.ofGap`). Knowing
  where the gap should be is not a proof that it is there.
* Between their reference level and the Planck cell their flow crosses `84 < β < 8.9·10⁵`, where `reference_weak`
  fails (R8ʰ). That is where the pullback, at any `c`, would have to be shown.

## What is not proved

That such pullbacks exist for their chamber at any one `c > 0`. That is the gap, together with the scale it sets.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.ScaledPullback

open YM YM.Spec YM.OPE YM.OPE.Orbits YM.Boundary
open Function Set MeasureTheory Filter
open scoped Topology NNReal InnerProductSpace
open YangMills.TowerPullback

/-! ## 1. The half-step of weight `ε` -/

section page

variable {ι : Type*} [Fintype ι] (P : HalfStepFamily ι)

/-- **The half-step of weight `ε`**: `L_ε u = (1 − ε) u + ε P u`. -/
def lazyW (ε : ℝ) (u : ι → ℝ) : ι → ℝ := fun i => (1 - ε) * u i + ε * step P u i

theorem lazyW_matter (ε : ℝ) (u : ι → ℝ) (hu : Matter P u) : Matter P (lazyW P ε u) := by
  have hs := step_matter P u hu
  unfold Matter lazyW at *
  have e : ∑ i, P.mass i * ((1 - ε) * u i + ε * step P u i)
      = (1 - ε) * (∑ i, P.mass i * u i) + ε * ∑ i, P.mass i * step P u i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e, hu, hs]
  ring

/-- The cross term of a field and its half-step. -/
def cross (u : ι → ℝ) : ℝ := ∑ i, P.mass i * (u i * step P u i)

lemma lazyW_expand (ε : ℝ) (u : ι → ℝ) :
    massNormSq P (lazyW P ε u)
      = (1 - ε) ^ 2 * massNormSq P u + 2 * (ε * (1 - ε)) * cross P u + ε ^ 2 * massNormSq P (step P u) := by
  unfold massNormSq lazyW cross
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Cauchy–Schwarz for the masses. -/
lemma cross_sq_le (u : ι → ℝ) : cross P u ^ 2 ≤ massNormSq P u * massNormSq P (step P u) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => Real.sqrt (P.mass i) * u i)
    (fun i => Real.sqrt (P.mass i) * step P u i)
  have e1 : ∑ i, (Real.sqrt (P.mass i) * u i) * (Real.sqrt (P.mass i) * step P u i) = cross P u := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_mul_mul_comm, Real.mul_self_sqrt (P.mass_pos i).le]
  have e2 : ∑ i, (Real.sqrt (P.mass i) * u i) ^ 2 = massNormSq P u := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow, Real.sq_sqrt (P.mass_pos i).le]
  have e3 : ∑ i, (Real.sqrt (P.mass i) * step P u i) ^ 2 = massNormSq P (step P u) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow, Real.sq_sqrt (P.mass_pos i).le]
  rw [e1, e2, e3] at h
  exact h

/-- The square roots: `√b ≤ √κ √a` and `|c| ≤ √a √b`. -/
lemma roots (hR : P.Ramanujan) (u : ι → ℝ) (hu : Matter P u) :
    Real.sqrt (massNormSq P (step P u)) ≤ Real.sqrt P.kappa * Real.sqrt (massNormSq P u) ∧
      |cross P u| ≤ Real.sqrt (massNormSq P u) * Real.sqrt (massNormSq P (step P u)) := by
  constructor
  · rw [← Real.sqrt_mul (kappa_nonneg P)]
    exact Real.sqrt_le_sqrt (step_sq_le P hR u hu)
  · rw [← Real.sqrt_mul (massNormSq_nonneg P u), ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (cross_sq_le P u)

/-- **The half-step of weight `ε` contracts matter by `1 − ε(1 − √κ)`**, for `0 ≤ ε ≤ 1`. -/
theorem lazyW_sq_le (hR : P.Ramanujan) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (u : ι → ℝ) (hu : Matter P u) :
    massNormSq P (lazyW P ε u) ≤ (1 - ε * (1 - Real.sqrt P.kappa)) ^ 2 * massNormSq P u := by
  obtain ⟨hyk, hc⟩ := roots P hR u hu
  rw [lazyW_expand]
  have ha := massNormSq_nonneg P u
  have hb := massNormSq_nonneg P (step P u)
  set x := Real.sqrt (massNormSq P u)
  set y := Real.sqrt (massNormSq P (step P u))
  set k := Real.sqrt P.kappa
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hy : 0 ≤ y := Real.sqrt_nonneg _
  have hk : 0 ≤ k := Real.sqrt_nonneg _
  have hax : massNormSq P u = x ^ 2 := (Real.sq_sqrt ha).symm
  have hby : massNormSq P (step P u) = y ^ 2 := (Real.sq_sqrt hb).symm
  rw [hax, hby]
  have hc' : cross P u ≤ x * y := (abs_le.mp hc).2
  have hw : 0 ≤ ε * (1 - ε) := mul_nonneg hε0 (by linarith)
  have h1 : (1 - ε) ^ 2 * x ^ 2 + 2 * (ε * (1 - ε)) * cross P u + ε ^ 2 * y ^ 2 ≤ ((1 - ε) * x + ε * y) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hc' hw]
  have h2 : (1 - ε) * x + ε * y ≤ (1 - ε * (1 - k)) * x := by nlinarith [mul_le_mul_of_nonneg_left hyk hε0]
  have h3 : 0 ≤ (1 - ε) * x + ε * y := add_nonneg (mul_nonneg (by linarith) hx) (mul_nonneg hε0 hy)
  calc (1 - ε) ^ 2 * x ^ 2 + 2 * (ε * (1 - ε)) * cross P u + ε ^ 2 * y ^ 2 ≤ ((1 - ε) * x + ε * y) ^ 2 := h1
    _ ≤ ((1 - ε * (1 - k)) * x) ^ 2 := pow_le_pow_left₀ h3 h2 2
    _ = (1 - ε * (1 - k)) ^ 2 * x ^ 2 := by ring

/-- **The half-step of weight `ε` never shrinks matter below `1 − ε(1 + √κ)`**, for `0 ≤ ε ≤ ½`. -/
theorem lazyW_sq_ge (hR : P.Ramanujan) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2) (u : ι → ℝ) (hu : Matter P u) :
    (1 - ε * (1 + Real.sqrt P.kappa)) ^ 2 * massNormSq P u ≤ massNormSq P (lazyW P ε u) := by
  obtain ⟨hyk, hc⟩ := roots P hR u hu
  rw [lazyW_expand]
  have ha := massNormSq_nonneg P u
  have hb := massNormSq_nonneg P (step P u)
  have hk1 : Real.sqrt P.kappa ≤ 1 := Real.sqrt_le_one.mpr (kappa_le_one P)
  set x := Real.sqrt (massNormSq P u)
  set y := Real.sqrt (massNormSq P (step P u))
  set k := Real.sqrt P.kappa
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hy : 0 ≤ y := Real.sqrt_nonneg _
  have hk : 0 ≤ k := Real.sqrt_nonneg _
  have hax : massNormSq P u = x ^ 2 := (Real.sq_sqrt ha).symm
  have hby : massNormSq P (step P u) = y ^ 2 := (Real.sq_sqrt hb).symm
  rw [hax, hby]
  have hc' : -(x * y) ≤ cross P u := (abs_le.mp hc).1
  have hw : 0 ≤ ε * (1 - ε) := mul_nonneg hε0 (by linarith)
  have h1 : ((1 - ε) * x - ε * y) ^ 2 ≤ (1 - ε) ^ 2 * x ^ 2 + 2 * (ε * (1 - ε)) * cross P u + ε ^ 2 * y ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hc' hw]
  have h2 : (1 - ε * (1 + k)) * x ≤ (1 - ε) * x - ε * y := by nlinarith [mul_le_mul_of_nonneg_left hyk hε0]
  have h0 : 0 ≤ (1 - ε * (1 + k)) * x := mul_nonneg (by nlinarith) hx
  calc (1 - ε * (1 + k)) ^ 2 * x ^ 2 = ((1 - ε * (1 + k)) * x) ^ 2 := by ring
    _ ≤ ((1 - ε) * x - ε * y) ^ 2 := pow_le_pow_left₀ h0 h2 2
    _ ≤ _ := h1

end page

/-! ## 2. The weighted pullback, the tower, and the levels -/

section chamber

variable {G : YM.Gauge} {C : YM.Family G} {S : YM.Table C.book}

/-- **A pullback of one page at the step `h`, dominated by the half-step of weight `ε`** (a structure; open). -/
structure PagePullbackW (V : YM.OS.Chamber S YM.timeAxis) (h : ℝ≥0) (ε : ℝ) {ι : Type*} [Fintype ι]
    (P : HalfStepFamily ι) where
  J : (ι → ℝ) →ₗ[ℝ] V.H
  isometry : ∀ u, Matter P u → ‖J u‖ ^ 2 = massNormSq P u
  offGround : ∀ u, Matter P u → V.flow.orth (J u) = 0
  dominated : ∀ u, Matter P u → ‖V.flow.E h (J u)‖ ^ 2 ≤ massNormSq P (lazyW P ε u)

theorem PagePullbackW.E_le {V : YM.OS.Chamber S YM.timeAxis} {h : ℝ≥0} {ε : ℝ} {ι : Type*} [Fintype ι]
    {P : HalfStepFamily ι} (B : PagePullbackW V h ε P) (hR : P.Ramanujan) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (u : ι → ℝ) (hu : Matter P u) :
    ‖V.flow.E h (B.J u)‖ ≤ (1 - ε * (1 - Real.sqrt P.kappa)) * ‖B.J u‖ := by
  have h1 := B.dominated u hu
  have h2 := lazyW_sq_le P hR hε0 hε1 u hu
  rw [← B.isometry u hu] at h2
  have hk1 : Real.sqrt P.kappa ≤ 1 := Real.sqrt_le_one.mpr (kappa_le_one P)
  have hr : 0 ≤ 1 - ε * (1 - Real.sqrt P.kappa) := by nlinarith [Real.sqrt_nonneg P.kappa]
  have hsq : ‖V.flow.E h (B.J u)‖ ^ 2 ≤ ((1 - ε * (1 - Real.sqrt P.kappa)) * ‖B.J u‖) ^ 2 := by
    rw [mul_pow]
    exact h1.trans h2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hr (norm_nonneg _)) two_ne_zero).mp hsq

/-- **Below the floor of weight `ε`, every isometry off the ground space is a pullback.** -/
def PagePullbackW.ofContract {V : YM.OS.Chamber S YM.timeAxis} {h : ℝ≥0} {ε : ℝ} {ι : Type*} [Fintype ι]
    {P : HalfStepFamily ι} (hR : P.Ramanujan) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2) (J : (ι → ℝ) →ₗ[ℝ] V.H)
    (hiso : ∀ u, Matter P u → ‖J u‖ ^ 2 = massNormSq P u)
    (hoff : ∀ u, Matter P u → V.flow.orth (J u) = 0)
    (hc : ∀ v : V.H, V.flow.orth v = 0 → ‖V.flow.E h v‖ ≤ (1 - ε * (1 + Real.sqrt P.kappa)) * ‖v‖) :
    PagePullbackW V h ε P where
  J := J
  isometry := hiso
  offGround := hoff
  dominated u hu := by
    have hk1 : Real.sqrt P.kappa ≤ 1 := Real.sqrt_le_one.mpr (kappa_le_one P)
    have h0 : 0 ≤ 1 - ε * (1 + Real.sqrt P.kappa) := by nlinarith [Real.sqrt_nonneg P.kappa]
    have h1 := hc (J u) (hoff u hu)
    have h2 : ‖V.flow.E h (J u)‖ ^ 2 ≤ ((1 - ε * (1 + Real.sqrt P.kappa)) * ‖J u‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [mul_pow, hiso u hu] at h2
    exact h2.trans (lazyW_sq_ge P hR hε0 hε u hu)

/-- **A pullback of the tower at the step `h`, weight `ε`, contractions at most `κ₀`** (a structure; open). -/
structure TowerPullbackW (V : YM.OS.Chamber S YM.timeAxis) (h : ℝ≥0) (ε κ₀ : ℝ) where
  ι : ℕ → Type
  fin : ∀ n, Fintype (ι n)
  page : ∀ n, @HalfStepFamily (ι n) (fin n)
  ramanujan : ∀ n, @HalfStepFamily.Ramanujan (ι n) (fin n) (page n)
  kappa_le : ∀ n, @HalfStepFamily.kappa (ι n) (fin n) (page n) ≤ κ₀
  pull : ∀ n, @PagePullbackW G C S V h ε (ι n) (fin n) (page n)
  dense : ∀ v : V.H, V.flow.orth v = 0 → ∀ δ : ℝ, 0 < δ →
    ∃ (n : ℕ) (u : ι n → ℝ), @Matter (ι n) (fin n) (page n) u ∧ ‖v - (pull n).J u‖ < δ

/-- **The weighted tower contracts their semigroup off the ground space by `1 − ε(1 − √κ₀)`.** -/
theorem TowerPullbackW.offGround_contract {V : YM.OS.Chamber S YM.timeAxis} {h : ℝ≥0} {ε κ₀ : ℝ}
    (T : TowerPullbackW V h ε κ₀) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hκ1 : κ₀ ≤ 1) (v : V.H)
    (hv : V.flow.orth v = 0) : ‖V.flow.E h v‖ ≤ (1 - ε * (1 - Real.sqrt κ₀)) * ‖v‖ := by
  have hsk1 : Real.sqrt κ₀ ≤ 1 := Real.sqrt_le_one.mpr hκ1
  have hr0 : 0 ≤ 1 - ε * (1 - Real.sqrt κ₀) := by nlinarith [Real.sqrt_nonneg κ₀]
  have hr1 : 1 - ε * (1 - Real.sqrt κ₀) ≤ 1 := by nlinarith
  refine le_of_forall_pos_lt_add fun δ hδ => ?_
  set η := δ / 3 with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨n, u, hu, hclose⟩ := T.dense v hv η hη0
  letI := T.fin n
  set w := (T.pull n).J u
  have hw : ‖V.flow.E h w‖ ≤ (1 - ε * (1 - Real.sqrt κ₀)) * ‖w‖ := by
    have h1 := (T.pull n).E_le (T.ramanujan n) hε0 hε1 u hu
    have h2 : 1 - ε * (1 - Real.sqrt (T.page n).kappa) ≤ 1 - ε * (1 - Real.sqrt κ₀) := by
      have := Real.sqrt_le_sqrt (T.kappa_le n)
      nlinarith
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
  have hdiff : ‖V.flow.E h (v - w)‖ ≤ ‖v - w‖ := norm_flow_le h (v - w)
  have hsplit : ‖V.flow.E h v‖ ≤ ‖V.flow.E h (v - w)‖ + ‖V.flow.E h w‖ := by
    have e : V.flow.E h v = V.flow.E h (v - w) + V.flow.E h w := by
      rw [← map_add, sub_add_cancel]
    rw [e]
    exact norm_add_le _ _
  have hwv : ‖w‖ ≤ ‖v‖ + η := by
    have h3 : ‖w - v‖ = ‖v - w‖ := norm_sub_rev w v
    have h4 := norm_sub_norm_le w v
    linarith
  have hk : (1 - ε * (1 - Real.sqrt κ₀)) * ‖w‖ ≤ (1 - ε * (1 - Real.sqrt κ₀)) * ‖v‖ + η := by
    have := mul_le_mul_of_nonneg_left hwv hr0
    nlinarith
  linarith

/-- **Off the ground space a contraction at the step `h` is a contraction by `rⁿ` at `n h`.** -/
theorem iterate_le {V : YM.OS.Chamber S YM.timeAxis} {h : ℝ≥0} {r : ℝ} (hr : 0 ≤ r)
    (hc : ∀ v : V.H, V.flow.orth v = 0 → ‖V.flow.E h v‖ ≤ r * ‖v‖) (n : ℕ) (v : V.H)
    (hv : V.flow.orth v = 0) : ‖V.flow.E (n • h) v‖ ≤ r ^ n * ‖v‖ := by
  induction n with
  | zero =>
    rw [pow_zero, one_mul]
    exact norm_flow_le _ v
  | succ n ih =>
    rw [E_succ_nsmul]
    have hoff : V.flow.orth (V.flow.E (n • h) v) = 0 := by rw [orth_E]; exact hv
    calc ‖V.flow.E h (V.flow.E (n • h) v)‖ ≤ r * ‖V.flow.E (n • h) v‖ := hc _ hoff
      _ ≤ r * (r ^ n * ‖v‖) := mul_le_mul_of_nonneg_left ih hr
      _ = r ^ (n + 1) * ‖v‖ := by ring

/-- `2^k` steps of `h₀/2^k` make `h₀`. -/
lemma pow_nsmul_div (h₀ : ℝ≥0) (k : ℕ) : (2 ^ k : ℕ) • (h₀ / 2 ^ k) = h₀ := by
  rw [nsmul_eq_mul]
  push_cast
  exact mul_div_cancel₀ h₀ (pow_ne_zero k two_ne_zero)

/-- **The scaled pullback** (open): at every level `k`, a pullback of the tower at the step `h₀/2^k` with the weight
`ε₀/2^k`: backwards, the time step and the half-step's weight halve together. -/
def ScaledPullbackAt (V : YM.OS.Chamber S YM.timeAxis) (h₀ : ℝ≥0) (ε₀ κ₀ : ℝ) : Prop :=
  ∀ k : ℕ, Nonempty (TowerPullbackW V (h₀ / 2 ^ k) (ε₀ / 2 ^ k) κ₀)

/-- **The physical rate, the same from every level**: from level `k`, `‖e^{−h₀H} v‖ ≤ e^{−ε₀(1 − √κ₀)} ‖v‖` off the
ground space. -/
theorem offGround_exp_of_level {V : YM.OS.Chamber S YM.timeAxis} {h₀ : ℝ≥0} {ε₀ κ₀ : ℝ} (k : ℕ)
    (T : TowerPullbackW V (h₀ / 2 ^ k) (ε₀ / 2 ^ k) κ₀) (hε0 : 0 ≤ ε₀) (hε : ε₀ ≤ 1 / 2) (hκ1 : κ₀ ≤ 1)
    (v : V.H) (hv : V.flow.orth v = 0) :
    ‖V.flow.E h₀ v‖ ≤ Real.exp (-(ε₀ * (1 - Real.sqrt κ₀))) * ‖v‖ := by
  have hsk0 := Real.sqrt_nonneg κ₀
  have hsk1 : Real.sqrt κ₀ ≤ 1 := Real.sqrt_le_one.mpr hκ1
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  have h1k : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have hεk0 : 0 ≤ ε₀ / 2 ^ k := div_nonneg hε0 h2k.le
  have hεk1 : ε₀ / 2 ^ k ≤ 1 := by
    rw [div_le_one h2k]; linarith
  set t := ε₀ * (1 - Real.sqrt κ₀) with ht
  have ht0 : 0 ≤ t := mul_nonneg hε0 (by linarith)
  have htk : t ≤ ((2 ^ k : ℕ) : ℝ) := by
    push_cast
    nlinarith
  have hr : 1 - ε₀ / 2 ^ k * (1 - Real.sqrt κ₀) = 1 - t / ((2 ^ k : ℕ) : ℝ) := by
    push_cast
    rw [ht]; ring
  have hr0 : 0 ≤ 1 - ε₀ / 2 ^ k * (1 - Real.sqrt κ₀) := by nlinarith
  have hc := T.offGround_contract hεk0 hεk1 hκ1
  have hit := iterate_le hr0 hc (2 ^ k) v hv
  rw [pow_nsmul_div] at hit
  have hexp : (1 - ε₀ / 2 ^ k * (1 - Real.sqrt κ₀)) ^ (2 ^ k) ≤ Real.exp (-t) := by
    rw [hr]
    exact Real.one_sub_div_pow_le_exp_neg htk
  exact hit.trans (mul_le_mul_of_nonneg_right hexp (norm_nonneg _))

/-- **The scaled pullback gives the physical rate `ε₀(1 − √κ₀)` per time `h₀`.** -/
theorem ScaledPullbackAt.offGround_exp {V : YM.OS.Chamber S YM.timeAxis} {h₀ : ℝ≥0} {ε₀ κ₀ : ℝ}
    (hS : ScaledPullbackAt V h₀ ε₀ κ₀) (hε0 : 0 ≤ ε₀) (hε : ε₀ ≤ 1 / 2) (hκ1 : κ₀ ≤ 1) (k : ℕ) (v : V.H)
    (hv : V.flow.orth v = 0) : ‖V.flow.E h₀ v‖ ≤ Real.exp (-(ε₀ * (1 - Real.sqrt κ₀))) * ‖v‖ :=
  offGround_exp_of_level k (Classical.choice (hS k)) hε0 hε hκ1 v hv

/-- **A gap meets the floor at every level**: if `ε₀(1 + k₀) ≤ m h₀/(1 + m h₀)`, then at every level
`e^{−m h₀/2^k} ≤ 1 − (ε₀/2^k)(1 + k₀)`. -/
lemma floor_of_gap {m h₀ ε₀ k₀ : ℝ} (hm : 0 ≤ m) (hh : 0 ≤ h₀) (hc : ε₀ * (1 + k₀) ≤ m * h₀ / (1 + m * h₀))
    (k : ℕ) : Real.exp (-(m * (h₀ / 2 ^ k))) ≤ 1 - ε₀ / 2 ^ k * (1 + k₀) := by
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  have h1k : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  set Y := m * h₀ with hY
  have hY0 : 0 ≤ Y := mul_nonneg hm hh
  set y := m * (h₀ / 2 ^ k) with hy
  have hyY : y = Y / 2 ^ k := by rw [hy, hY]; ring
  have hy0 : 0 ≤ y := by rw [hyY]; positivity
  -- `1 − e^{−y} ≥ y/(1 + y)`
  have he : Real.exp (-y) ≤ 1 / (1 + y) := by
    have h1 := Real.add_one_le_exp y
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  -- `(ε₀/2^k)(1 + k₀) ≤ y/(1 + y)`
  have hx : ε₀ / 2 ^ k * (1 + k₀) ≤ y / (1 + y) := by
    have h1 : ε₀ / 2 ^ k * (1 + k₀) ≤ Y / (1 + Y) / 2 ^ k := by
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right h2k]
      exact hc
    have h2 : Y / (1 + Y) / 2 ^ k ≤ y / (1 + y) := by
      rw [hyY, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have : Y / 2 ^ k * ((1 + Y) * 2 ^ k) = Y * (1 + Y) := by field_simp
      rw [this]
      have h3 : Y * (1 + Y / 2 ^ k) ≤ Y * (1 + Y) := by
        apply mul_le_mul_of_nonneg_left _ hY0
        have : Y / 2 ^ k ≤ Y := div_le_self hY0 h1k
        linarith
      nlinarith
    exact h1.trans h2
  have hfrac : 1 / (1 + y) = 1 - y / (1 + y) := by
    have h1y : (1 + y) ≠ 0 := by positivity
    field_simp
    ring
  rw [hfrac] at he
  linarith

/-- **A gap gives pullbacks at every level.** If their semigroup has the gap `m` off the ground space and
`ε₀(1 + √κ) ≤ m h₀/(1 + m h₀)`, every isometry off the ground space is a pullback of the page at the step `h₀/2^k`
with the weight `ε₀/2^k`, at every level `k`. -/
def PagePullbackW.ofGap {V : YM.OS.Chamber S YM.timeAxis} {ι : Type*} [Fintype ι] {P : HalfStepFamily ι}
    (hR : P.Ramanujan) {m : ℝ} {h₀ : ℝ≥0} {ε₀ : ℝ} (hm : 0 ≤ m) (hε0 : 0 ≤ ε₀) (hε : ε₀ ≤ 1 / 2)
    (hc : ε₀ * (1 + Real.sqrt P.kappa) ≤ m * h₀ / (1 + m * h₀))
    (hgap : ∀ (t : ℝ≥0) (v : V.H), V.flow.orth v = 0 → ‖V.flow.E t v‖ ≤ Real.exp (-(m * t)) * ‖v‖)
    (J : (ι → ℝ) →ₗ[ℝ] V.H) (hiso : ∀ u, Matter P u → ‖J u‖ ^ 2 = massNormSq P u)
    (hoff : ∀ u, Matter P u → V.flow.orth (J u) = 0) (k : ℕ) :
    PagePullbackW V (h₀ / 2 ^ k) (ε₀ / 2 ^ k) P :=
  PagePullbackW.ofContract hR (div_nonneg hε0 (by positivity))
    (le_trans (div_le_self hε0 (one_le_pow₀ (by norm_num))) hε) J hiso hoff fun v hv => by
      have h1 := hgap (h₀ / 2 ^ k) v hv
      have h2 := floor_of_gap hm h₀.2 hc k
      have e : ((h₀ / 2 ^ k : ℝ≥0) : ℝ) = (h₀ : ℝ) / 2 ^ k := by push_cast; rfl
      rw [e] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))

end chamber

/-! ## 3. At their families -/

section main

variable {g : GaugeGroup} {C : Family g.core} {p : Extraction.Order} {S : Table C.book}
variable (F : Final C p S) (Q : Reader F.sector.derivatives F.sector.turns F.room.kernel.spin)

/-- **The scaled pullback gives the contraction of the loss of every word**, at the step `2h₀`, by
`e^{−2ε₀(1 − √κ₀)}`. -/
theorem mixedLossContraction_of_scaledPullback {h₀ : ℝ≥0} {ε₀ κ₀ : ℝ} (hS : ScaledPullbackAt F.α.room h₀ ε₀ κ₀)
    (hε0 : 0 ≤ ε₀) (hε : ε₀ ≤ 1 / 2) (hκ1 : κ₀ ≤ 1) :
    (hierarchy F Q).MixedLossContraction starTag (2 * (h₀ : ℝ)) (Real.exp (-(ε₀ * (1 - Real.sqrt κ₀))) ^ 2) := by
  have hsk1 : Real.sqrt κ₀ ≤ 1 := Real.sqrt_le_one.mpr hκ1
  have hw1 : Real.exp (-(ε₀ * (1 - Real.sqrt κ₀))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hε0 (sub_nonneg.mpr hsk1)])
  exact mixedLossContraction_of_off_ground F Q hw1 fun v hv => hS.offGround_exp hε0 hε hκ1 0 v hv

end main

/-- **The scaled pullback along every family** (open): at every simple group and every family their construction
returns, a step `h₀ > 0`, a weight `0 < ε₀ ≤ ½`, a bound `κ₀ < 1`, and the scaled pullback. -/
def FamilyScaledPullback : Prop :=
  ∀ (g : GaugeGroup), g.IsSimple → ∀ (C : YM.Family g.core) (o : Extraction.Order) (S : Table C.book)
    (F : Final C o S), ∃ (h₀ : ℝ≥0) (ε₀ κ₀ : ℝ), 0 < h₀ ∧ 0 < ε₀ ∧ ε₀ ≤ 1 / 2 ∧ 0 ≤ κ₀ ∧ κ₀ < 1 ∧
      ScaledPullbackAt F.α.room h₀ ε₀ κ₀

/-- **Backwards, the half-step gets smaller, and the words contract**: `FamilyScaledPullback → WordLossContraction`. -/
theorem wordLossContraction_of_scaledPullback (hS : FamilyScaledPullback) : WordLossContraction := by
  intro g hg C o S F Q
  obtain ⟨h₀, ε₀, κ₀, hh, hε0, hε, hκ0, hκ1, hP⟩ := hS g hg C o S F
  have hsk : Real.sqrt κ₀ < 1 := (Real.sqrt_lt' one_pos).mpr (by simpa using hκ1)
  have ht : 0 < ε₀ * (1 - Real.sqrt κ₀) := mul_pos hε0 (by linarith)
  refine ⟨2 * (h₀ : ℝ), Real.exp (-(ε₀ * (1 - Real.sqrt κ₀))) ^ 2, by positivity, by positivity, ?_,
    mixedLossContraction_of_scaledPullback F Q hP hε0.le hε hκ1.le⟩
  have h1 : Real.exp (-(ε₀ * (1 - Real.sqrt κ₀))) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h0 := Real.exp_pos (-(ε₀ * (1 - Real.sqrt κ₀)))
  nlinarith

/-- **The terminal from the scaled pullback.** -/
theorem jointExistenceWithGap_of_scaledPullback (hS : FamilyScaledPullback) : JointExistenceWithGap :=
  jointExistenceWithGap_of_lossContraction (wordLossContraction_of_scaledPullback hS)

end YangMills.ScaledPullback
