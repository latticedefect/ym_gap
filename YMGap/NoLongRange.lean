import YMGap.ChainStep
import YMGap.DirectionalStart
import YMGap.VitaliDoor
import YMGap.TorusSymmetry

/-!
# No long-range order: the half period is the cube's doubling defect, and the zeros decide it (2026-11-27)

Tom, 2026-11-27: "attack the no long-range order step".

## Where this comes from

`ChainStep.SpatialHalfStepFrom` asks, at the finer coupling `β` of a chain step, that the half-period defect
`halfDefect g β n` (time period `⌊n/2⌋` on the spatial torus of side `n`) be below `1/4` on all large tori: no
long-range order on tori much larger than the correlation length. It is qualitative (no rate), and it is what fails
in a massless phase.

## What is here

1. **The half period on the doubled torus is the cube's doubling defect.** Doubling the cube of side `m` one direction
   at a time (`DirectionalStart.delta_chain`): `Δ = 8D₀ + 4D₁ + 2D₂ + D₃`, every one-direction defect `≥ 0`
   (`TorusExtension.torus_positivity`), `Δ = 16 · doublingDefect`. The last link `D₃` is the torus with periods
   `(2m, 2m, 2m, m)` doubled in its short direction: after a permutation of the axes (`TorusSymmetry.torusL_perm`), the
   time defect at period `m` on the spatial torus of side `2m`. **`halfDefect_double_le`**:
   `halfDefect g β (2m) ≤ 16 · doublingDefect g m β`, at every coupling.
   **`ownPeriod_double_le_doubling_sq`**: with `ChainStep.ownPeriod_le_half_sq`,
   `P g β (2m) ≤ 1024 · doublingDefect(m)²` once `doublingDefect(m) < 1/64`: a quadratic gain at one coupling.
2. **In the flip's range it holds** (**`halfDefect_double_flip`**): for `18 tanh β < 1`,
   `halfDefect g β (2m) ≤ 16 K e^{−rm}`, from `WilsonFlip.doublingDefect_decays_flip`.
3. **Above it, the zeros decide** (the Vitali door for the doubling defect). `ratioD g n z = Z(2n)/Z(n)¹⁶` on the cubes,
   holomorphic where `Z(n) ≠ 0`, equal to `e^{−16 · doublingDefect}` on the real axis (`ratioD_real`), tending to `1`
   on the flip's segment (`tendsto_ratioD_flip`). `LocalBoundD g U` (open): `U` open, preconnected, containing
   `(0, 1/20)`, the cube partition functions without zeros on `U` on a tail, the ratios locally bounded.
   **`tendsto_doubling_of_localBound`**: then `doublingDefect g n β → 0` at every real `β ≥ 0` in `U` (their
   `propagate_limit`).
4. **No long-range order on even sides from the absence of zeros** (**`noLongRange_even`**): under `LocalBoundD g U`
   with `β ∈ U`, eventually `halfDefect g β (2m) < 1/4`.

## What it does not

* **Odd sides.** The doubling chain reaches only spatial tori of side `2m`; `SpatialHalfStepFrom` also asks the odd
  sides, which no doubling relates to a cube. With dyadic blocking this is the parity problem of
  `TrajectoryDoor.two_pow_dvd_side` again.
* **`LocalBoundD` is not proved.** It says the cube partition functions have no zeros on a region joining the flip's
  segment to `β`, uniformly in the size, with the ratios bounded there: no phase transition between strong coupling
  and `β`. It is the doubling-defect form of `VitaliDoor.LocalBoundAt`, and fails for any group with a bulk
  transition on the path (lattice studies report one for `SU(N)`, `N ≥ 5`, with the Wilson action).
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.NoLongRange

open MeasureTheory Filter
open scoped Topology
open YM YM.Lattice YM.Wilson YangMills.TorusLattice YangMills.CompressionDoor YangMills.ConnectedStart
open YangMills.TraceDoublingFour YangMills.TorusExtension YangMills.DirectionalStart YangMills.VitaliDoor
open YangMills.StiffnessDoor YangMills.ChainStep

variable {g : GaugeGroup}

/-! ## 1. The half period on the doubled torus and the cube's doubling defect -/

lemma box_eq_x3_swap (m : ℕ) :
    CubicRoute.box m (2 * m) = x3 (fun _ => m) ∘ Equiv.swap (0 : Fin 4) 3 := by
  funext i
  fin_cases i <;> simp [CubicRoute.box, x1, x2, x3, Equiv.swap_apply_def]

lemma two_mul_coe (m : Side) : ((2 * m : Side) : ℕ) = 2 * (m : ℕ) := by
  rw [PNat.mul_coe]
  rfl

/-- **The half-period defect on the doubled torus is at most sixteen times the cube's doubling defect.** -/
theorem halfDefect_double_le {β : ℝ} (hβ : 0 ≤ β) (m : Side) :
    halfDefect g β (2 * m) ≤ 16 * doublingDefect g m β := by
  have hpos := torus_positivity g.core β hβ
  have hchain := delta_chain (torusL g.core β) (fun _ => (m : ℕ))
  have hD0 := hpos.nonneg 0 (fun _ => (m : ℕ))
  have hD1 := hpos.nonneg 1 (x1 (fun _ => (m : ℕ)))
  have hD2 := hpos.nonneg 2 (x2 (fun _ => (m : ℕ)))
  have hΔ : Δ (torusL g.core β) (fun _ => (m : ℕ)) = 16 * doublingDefect g m β := by
    rw [delta_eq]
    simp only [Fintype.card_fin]
    rw [torusL_cube, torusL_cube_double]
    unfold doublingDefect
    ring
  have hhalf : halfDefect g β (2 * m) = D (torusL g.core β) 3 (x3 (fun _ => (m : ℕ))) := by
    unfold halfDefect SliceDoubling.defect D
    rw [x4_eq, two_mul_coe, Nat.mul_div_cancel_left (m : ℕ) (by norm_num : 0 < 2)]
    have e1 := torus_agrees g.core β (2 * m) (m : ℕ) m.pos
    have e2 := torus_agrees g.core β (2 * m) (2 * (m : ℕ)) (by have := m.pos; omega)
    rw [two_mul_coe] at e1 e2
    rw [box_eq_x3_swap, TorusSymmetry.torusL_perm] at e1
    rw [CubicRoute.box_self] at e2
    rw [← e1, ← e2]
  linarith

lemma halfDefect_double_nonneg {β : ℝ} (hβ : 0 ≤ β) (m : Side) : 0 ≤ halfDefect g β (2 * m) := by
  unfold halfDefect
  rw [two_mul_coe, Nat.mul_div_cancel_left (m : ℕ) (by norm_num : 0 < 2)]
  exact SliceDoubling.defect_nonneg YM.timeAxis β hβ m.pos

/-- **A quadratic gain at one coupling**: the own-period defect on the doubled torus is at most `1024` times the
square of the cube's doubling defect, once that is below `1/64`. -/
theorem ownPeriod_double_le_doubling_sq {β : ℝ} (hβ : 0 ≤ β) (m : Side) (h : doublingDefect g m β < 1 / 64) :
    P g β (2 * m) ≤ 1024 * doublingDefect g m β ^ 2 := by
  have hh := halfDefect_double_le (g := g) hβ m
  have hh0 := halfDefect_double_nonneg (g := g) hβ m
  have hs : halfDefect g β (2 * m) < 1 / 4 := by linarith
  have h2 : 2 ≤ ((2 * m : Side) : ℕ) := by
    rw [two_mul_coe]
    have := m.pos
    omega
  have hP := ownPeriod_le_half_sq (g := g) hβ (2 * m) h2 hs
  nlinarith [mul_self_le_mul_self hh0 hh]

/-! ## 2. In the flip's range -/

/-- **No long-range order in the flip's range**, with a rate. -/
theorem halfDefect_double_flip {β : ℝ} (hβ : 0 ≤ β) (h : 18 * Real.tanh β < 1) :
    ∃ K r : ℝ, 0 < K ∧ 0 < r ∧ ∀ m : Side, 2 ≤ m.val →
      halfDefect g β (2 * m) ≤ K * Real.exp (-(r * m.val)) := by
  obtain ⟨K, r, hK, hr, hD⟩ := WilsonFlip.doublingDefect_decays_flip (g := g) hβ h
  refine ⟨16 * K, r, by positivity, hr, fun m hm => ?_⟩
  have h1 := halfDefect_double_le (g := g) hβ m
  have h2 := (le_abs_self _).trans (hD m hm)
  linarith

/-! ## 3. The Vitali door for the doubling defect -/

/-- **The ratio `Z(2n)/Z(n)¹⁶`** of the cube partition functions at a complex coupling. -/
def ratioD (g : GaugeGroup) (n : Side) (z : ℂ) : ℂ := Zc g.core (cubeT (2 * n)) z / Zc g.core (cubeT n) z ^ 16

lemma log_boxZ_cube (β : ℝ) (n : Side) :
    Real.log (boxZ g.core (cubeT n) β) = Real.log (partition g.core n β) := by
  have h := log_periodZ g.core β n (N := (n : ℕ)) n.pos
  have hs := SliceGaussLaw.periodZ_side (G := g.core) (n := n) YM.timeAxis β
  rw [hs, Complex.ofReal_re] at h
  exact h.symm

/-- **On the real axis the ratio is `e^{−16 · doublingDefect}`.** -/
theorem ratioD_real {β : ℝ} (hβ : 0 ≤ β) (n : Side) :
    ratioD g n β = (Real.exp (-(16 * doublingDefect g n β)) : ℂ) := by
  have h1 := VortexBlock.boxZ_pos (G := g.core) YM.timeAxis hβ (cubeT n)
  have h2 := VortexBlock.boxZ_pos (G := g.core) YM.timeAxis hβ (cubeT (2 * n))
  have e : Real.exp (-(16 * doublingDefect g n β)) =
      boxZ g.core (cubeT (2 * n)) β / boxZ g.core (cubeT n) β ^ 16 := by
    unfold doublingDefect
    rw [← log_boxZ_cube β n, ← log_boxZ_cube β (2 * n)]
    rw [show -(16 * (Real.log (boxZ g.core (cubeT n) β) - Real.log (boxZ g.core (cubeT (2 * n)) β) / 16)) =
        Real.log (boxZ g.core (cubeT (2 * n)) β) - Real.log (boxZ g.core (cubeT n) β ^ 16) by
      rw [Real.log_pow]
      push_cast
      ring]
    rw [Real.exp_sub, Real.exp_log h2, Real.exp_log (pow_pos h1 16)]
  unfold ratioD
  rw [Zc_ofReal, Zc_ofReal, e, Complex.ofReal_div, Complex.ofReal_pow]

lemma differentiableOn_ratioD {U : Set ℂ} {n : Side} (h : ∀ z ∈ U, Zc g.core (cubeT n) z ≠ 0) :
    DifferentiableOn ℂ (ratioD g n) U :=
  differentiable_Zc.differentiableOn.div (differentiable_Zc.differentiableOn.pow 16)
    fun z hz => pow_ne_zero 16 (h z hz)

lemma tendsto_exp_side {K r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : Side => K * Real.exp (-(r * (n.val : ℝ)))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : Side => ((n.val : ℕ) : ℝ)) atTop atTop := by
    refine Filter.tendsto_atTop_atTop.mpr fun b => ⟨⟨⌈b⌉₊ + 1, Nat.succ_pos _⟩, fun n hn => ?_⟩
    have hn' : ⌈b⌉₊ + 1 ≤ n.val := hn
    have h2 : b ≤ ⌈b⌉₊ := Nat.le_ceil b
    have h3 : ((⌈b⌉₊ : ℕ) : ℝ) ≤ n.val := by exact_mod_cast (by omega : ⌈b⌉₊ ≤ n.val)
    linarith
  have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (h1.const_mul_atTop hr))
  simpa using h2.const_mul K

/-- **On the flip's segment the ratio tends to `1`.** -/
lemma tendsto_ratioD_flip {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 20) :
    Tendsto (fun n : Side => ratioD g n t) atTop (𝓝 1) := by
  obtain ⟨K, r, hK, hr, hD⟩ :=
    WilsonFlip.doublingDefect_decays_flip (g := g) ht0 (WilsonFlip.flip_range_of_le ht1)
  have hdd : Tendsto (fun n : Side => doublingDefect g n t) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_exp_side (K := K) hr)
    rw [eventually_atTop]
    exact ⟨⟨2, by norm_num⟩, fun n hn => by
      rw [Real.norm_eq_abs]
      exact hD n hn⟩
  have h3 : Tendsto (fun n : Side => Real.exp (-(16 * doublingDefect g n t))) atTop (𝓝 1) := by
    have hneg : Tendsto (fun n : Side => -(16 * doublingDefect g n t)) atTop (𝓝 0) := by
      simpa using (hdd.const_mul 16).neg
    have h := (Real.continuous_exp.tendsto 0).comp hneg
    rw [Real.exp_zero] at h
    exact h
  have h4 := (Complex.continuous_ofReal.tendsto 1).comp h3
  simp only [Complex.ofReal_one] at h4
  refine h4.congr' (Eventually.of_forall fun n => ?_)
  simp [ratioD_real ht0]

/-- **The Vitali door's input for the doubling defect** (open): `U` open, preconnected, containing `(0, 1/20)`; on a
tail the cube partition functions do not vanish on `U`; near every point of `U` the ratios are bounded on a tail. -/
def LocalBoundD (g : GaugeGroup) (U : Set ℂ) : Prop :=
  IsOpen U ∧ IsPreconnected U ∧ (∀ t : ℝ, 0 < t → t < 1 / 20 → (t : ℂ) ∈ U) ∧
    (∀ᶠ n : Side in atTop, ∀ z ∈ U, Zc g.core (cubeT n) z ≠ 0) ∧
    ∀ x ∈ U, YM.EveryPhase.boundedHere (fun n : Side => ratioD g n) atTop x

/-- **The Vitali door for the doubling defect**: under `LocalBoundD g U` the cube's doubling defect tends to `0` at
every real coupling `β ≥ 0` of `U`. -/
theorem tendsto_doubling_of_localBound {U : Set ℂ} (hU : LocalBoundD g U) {β : ℝ} (hβ : 0 ≤ β)
    (hβU : (β : ℂ) ∈ U) : Tendsto (fun n : Side => doublingDefect g n β) atTop (𝓝 0) := by
  obtain ⟨hUo, hUc, hseg, hne, hbd⟩ := hU
  have he : ∀ᶠ n : Side in atTop, DifferentiableOn ℂ (ratioD g n) U :=
    hne.mono fun n hn => differentiableOn_ratioD hn
  have hx : ((1 / 40 : ℝ) : ℂ) ∈ U := hseg _ (by norm_num) (by norm_num)
  have hf : ∃ᶠ z in 𝓝[≠] ((1 / 40 : ℝ) : ℂ),
      z ∈ U ∧ Tendsto (fun n : Side => ratioD g n z) atTop (𝓝 ((fun _ : ℂ => (1 : ℂ)) z)) :=
    frequently_real (a := 0) (b := 1 / 20) (by norm_num) (by norm_num)
      fun t ht0 ht1 => ⟨hseg t ht0 ht1, tendsto_ratioD_flip ht0.le ht1.le⟩
  have hlim := YM.EveryPhase.propagate_limit (F := fun n : Side => ratioD g n) (f := fun _ => (1 : ℂ)) hUo hUc
    he (differentiableOn_const 1) hbd hx hf hβU
  have hre : Tendsto (fun n : Side => Real.exp (-(16 * doublingDefect g n β))) atTop (𝓝 1) := by
    have := (Complex.continuous_re.tendsto 1).comp hlim
    simp only [Complex.one_re] at this
    refine this.congr' (Eventually.of_forall fun n => ?_)
    show (ratioD g n β).re = _
    rw [ratioD_real hβ, Complex.ofReal_re]
  have hlog := ((Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp hre).neg
  simp only [Real.log_one, neg_zero] at hlog
  have h16 : Tendsto (fun n : Side => 16 * doublingDefect g n β) atTop (𝓝 0) :=
    hlog.congr' (Eventually.of_forall fun n => by simp [Real.log_exp])
  have := h16.const_mul (1 / 16)
  simp only [mul_zero] at this
  refine this.congr' (Eventually.of_forall fun n => ?_)
  ring

/-! ## 4. No long-range order on even sides from the absence of zeros -/

/-- **No long-range order on even sides**: under `LocalBoundD g U` with `β ∈ U`, eventually the half-period defect
on the doubled torus is below `1/4`. -/
theorem noLongRange_even {U : Set ℂ} (hU : LocalBoundD g U) {β : ℝ} (hβ : 0 ≤ β) (hβU : (β : ℂ) ∈ U) :
    ∀ᶠ m : Side in atTop, halfDefect g β (2 * m) < 1 / 4 := by
  have h := tendsto_doubling_of_localBound hU hβ hβU
  filter_upwards [h.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 64 by norm_num))] with m hm
  have := halfDefect_double_le (g := g) hβ m
  linarith

end YangMills.NoLongRange
