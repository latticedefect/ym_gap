import YMGap.CubeA1gFull
import YMGap.SO3Defect

/-!
# The asymptotic-freedom door on the A₁g block (2026-11-20)

## Where this comes from

Candidate (e) for the open step S6 of `CubeSkeleton` (`A1gRungAt`, `CubeA1g`). Line A's start from the mixing exponent
their running coupling pins (`MixingExponent`): `PinnedMixingAt g X K` (at every coupling, on every cube of side
`n ≥ X(b)`, the cubic doubling defect is at most `K e^{−n/X(b)}`) and `MixingLengthAt g X` (along every family,
`a · X(2β)` bounded) give `FamilyOwnStart` and the terminal (`jointExistenceWithGap_of_mixingByGroup`). The question:
is there an A₁g version that asks less and gives the rung?

## What is here

* `cubeFixedDefect g n β = 2 log ZA(n) − log ZA(2n)` (real parts) on the cube of side `n` at time period `n`: the
  A₁g time defect at the torus's own period (the same quantity as `CubeA1gDefect.DA β n`, written here at the cube
  so that the door does not depend on that module).
* **`cubeFixedDefect_le_two`**: `cubeFixedDefect ≤ 2 D`, `D` the full time defect (`SliceDoubling.defect`), from
  `ZA_facts`, at every coupling `β ≥ 0`; `cubeFixedDefect_nonneg`.
* `A1gTimeMixingAt g X K`: at every `β ≥ 0` and every cube of side `n ≥ X(2β)`, `cubeFixedDefect ≤ K e^{−n/X(2β)}`.
* **`a1gTimeMixingAt_of_pinned`**: `PinnedMixingAt g X K → A1gTimeMixingAt g X (4K)` (`timeDefect_le_two`: the time
  defect at the cube is at most twice the cubic one). So the A₁g door asks no more than line A's per-group start.
* **`a1gRungAt_of_a1gMixing`**: `A1gTimeMixingAt g X K` and `MixingLengthAt g X` give `A1gRungAt C o` at every family
  their construction returns, with `n = 1/(4 L log φ)`, `L` the bound of `a · X(2β)`, at the torus's own period.
* **`a1gRung_of_mixingByGroup`**: so `MixingExponent.MixingByGroup` gives the A₁g rung at every simple group (through
  the A₁g door, not through the terminal).

## What it is

`A1gTimeMixingAt` is weaker than `PinnedMixingAt` (proved, with the constant `4K`): it asks the defect only of the
cube-fixed block, and only in time. It is not weaker than `A1gRungAt`: it is asked at every coupling and every large
cube, not only along the family, and with an exponential rate in the side; together with `MixingLengthAt` it is a
sufficient condition. `MixingLengthAt` is unchanged from line A, and so is its verdict (`MixingExponent`): it holds
for `X = C₀ e^{κb}` exactly when `2κ · slope_g < 1`, while a mixing length is at least a correlation length, so the A₁g
door also sits at the asymptotic-freedom exponent `κ* = 12π²/(11 C_A)`; restricting to A₁g does not move the
exponent, since the A₁g block holds the lightest glueball, whose mass sets the correlation length. What it removes is
the flux and the non-scalar sectors from the mixing statement: at `SO(3) × ℤ/2`, whose all-sector start is refuted
(`TwoComponent`, `SO3Defect.not_mixingByGroup`), the A₁g door is not refuted by those proofs (the four cube-fixed
combinations of the eight vacua would refute it, and that is not proved). It does not give S5 (the full time defect at
the own period), which the terminal still needs.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.CubeSkeleton

open Filter YangMills.CubeTransfer YangMills.SliceGaussLaw YangMills.MixingExponent YangMills.StiffnessDoor
open YM YM.Lattice YM.Slice
open YangMills.GoldenCubeGap YangMills.H4Fold YangMills.BraidTime
open scoped goldenRatio

/-- **The A₁g time defect at the cube of side `n`**, time period `n`: `2 log ZA(n) − log ZA(2n)` (real parts). -/
def cubeFixedDefect (g : GaugeGroup) (n : Side) (β : ℝ) : ℝ :=
  2 * Real.log (ZA (G := g.core) (n := n) β n.val).re - Real.log (ZA (G := g.core) (n := n) β (2 * n.val)).re

theorem cubeFixedDefect_nonneg (g : GaugeGroup) (n : Side) {β : ℝ} (hβ : 0 ≤ β) : 0 ≤ cubeFixedDefect g n β := by
  obtain ⟨-, -, h3, -, h5⟩ := ZA_facts (G := g.core) (n := n) β hβ n.pos
  have h6 := (ZA_facts (G := g.core) (n := n) β hβ (show 0 < 2 * n.val by have := n.pos; omega)).2.2.2.2
  unfold cubeFixedDefect
  have := Real.log_le_log h6 h3
  rw [Real.log_pow] at this
  push_cast at this
  linarith

/-- **The A₁g defect is at most twice the full time defect**, at every coupling `β ≥ 0`. -/
theorem cubeFixedDefect_le_two (g : GaugeGroup) (n : Side) {β : ℝ} (hβ : 0 ≤ β) :
    cubeFixedDefect g n β ≤ 2 * SliceDoubling.defect (G := g.core) (n := n) YM.timeAxis β n.val := by
  have hN := n.pos
  obtain ⟨-, h2, -, h4, h5⟩ := ZA_facts (G := g.core) (n := n) β hβ hN
  have h6 := (ZA_facts (G := g.core) (n := n) β hβ (show 0 < 2 * n.val by omega)).2.2.2.2
  have hZ1 := SliceDoubling.periodZ_pos (G := g.core) (n := n) YM.timeAxis β hβ hN
  have hZ2 := SliceDoubling.periodZ_pos (G := g.core) (n := n) YM.timeAxis β hβ (show 0 < 2 * n.val by omega)
  set A1 := (ZA (G := g.core) (n := n) β n.val).re
  set A2 := (ZA (G := g.core) (n := n) β (2 * n.val)).re
  set Z1 := (periodZ (G := g.core) (n := n) YM.timeAxis β n.val).re
  set Z2 := (periodZ (G := g.core) (n := n) YM.timeAxis β (2 * n.val)).re
  have l1 : Real.log A1 ≤ Real.log Z1 := Real.log_le_log h5 h2
  have l2 : Real.log (Z2 ^ 4) ≤ Real.log (A2 ^ 2 * Z1 ^ 4) := Real.log_le_log (by positivity) h4
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at l2
  push_cast at l2
  unfold cubeFixedDefect SliceDoubling.defect
  linarith

/-- **The A₁g time mixing for one gauge group**: at every coupling `β ≥ 0` and on every cube of side `n ≥ X(2β)`, the
A₁g time defect at the own period is at most `K e^{−n/X(2β)}`. -/
def A1gTimeMixingAt (g : GaugeGroup) (X : ℝ → ℝ) (K : ℝ) : Prop :=
  ∀ β : ℝ, 0 ≤ β → ∀ n : Side, X (2 * β) ≤ ((n : ℕ) : ℝ) →
    cubeFixedDefect g n β ≤ K * Real.exp (-(((n : ℕ) : ℝ) / X (2 * β)))

/-- **Line A's per-group pinned mixing gives the A₁g time mixing**, with the constant `4K`. -/
theorem a1gTimeMixingAt_of_pinned {g : GaugeGroup} {X : ℝ → ℝ} {K : ℝ} (h : PinnedMixingAt g X K) :
    A1gTimeMixingAt g X (4 * K) := by
  intro β hβ n hn
  have h1 := cubeFixedDefect_le_two g n hβ
  have h2 := SO3Defect.timeDefect_le_two g n hβ
  have h3 := h β (2 * β) hβ (stiffnessBound_two_beta g hβ) n hn
  nlinarith

/-- With `s, s₂ > 0` and `D = 2 log s − log s₂`: `(e^D − 1) e^D < 2c` gives `(s² − s₂) s² < 2 c s₂²`. -/
lemma rung_of_logDefect {s s₂ c : ℝ} (hs : 0 < s) (hs₂ : 0 < s₂)
    (h : (Real.exp (2 * Real.log s - Real.log s₂) - 1) * Real.exp (2 * Real.log s - Real.log s₂) < 2 * c) :
    (s ^ 2 - s₂) * s ^ 2 < 2 * c * s₂ ^ 2 := by
  have he : Real.exp (2 * Real.log s - Real.log s₂) = s ^ 2 / s₂ := by
    rw [Real.exp_sub, show 2 * Real.log s = Real.log (s ^ 2) by rw [Real.log_pow]; push_cast; ring,
      Real.exp_log (by positivity), Real.exp_log hs₂]
  rw [he] at h
  have e : (s ^ 2 - s₂) * s ^ 2 = (s ^ 2 / s₂ - 1) * (s ^ 2 / s₂) * s₂ ^ 2 := by field_simp
  rw [e]
  exact mul_lt_mul_of_pos_right h (by positivity)

/-- **The A₁g door: the A₁g time mixing and the mixing length give the A₁g rung**, at the torus's own period, with
`n = 1/(4 L log φ)`. -/
theorem a1gRungAt_of_a1gMixing {g : GaugeGroup} {X : ℝ → ℝ} {K : ℝ} (hM : A1gTimeMixingAt g X K)
    (hL : MixingLengthAt g X) (C : YM.Family g.core) (hm : C.Makes) (o : YM.Extraction.Order) (S : YM.Table C.book)
    (F : YM.Spec.Final C o S) : A1gRungAt C o := by
  obtain ⟨L, hL0, hev⟩ := hL C hm o S F
  have hlogφ := log_φ_pos
  set K' := max K 1 with hK'
  have hK'1 : 1 ≤ K' := le_max_right _ _
  refine ⟨1 / (4 * L * Real.log φ), by positivity, ?_⟩
  obtain ⟨P, hP⟩ := exists_nat_gt (max L (4 * L * Real.log (4 * K')))
  filter_upwards [hev, eventually_period_ge C o P] with x hx hp
  obtain ⟨hX0, hXL⟩ := hx
  set side := ((C.side x.1 x.2 : ℕ+) : ℕ)
  set per := (((C.S.period x.2 : ℕ+) : ℕ) : ℝ)
  set a := C.S.a x.1
  set X0 := X (2 * C.beta x.1 x.2)
  have hside : 0 < side := (C.side x.1 x.2).pos
  have hsideR : (0 : ℝ) < (side : ℝ) := by exact_mod_cast hside
  have ha : 0 < a := C.S.a_pos x.1
  have hβ := TimeDefectRoute.beta_nonneg hm x.1 x.2
  have hper : a * (side : ℝ) = per := C.S.span_side x.1 x.2
  have hPper : (P : ℝ) ≤ per := Nat.cast_le.mpr hp
  have hLper : L < per := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hP hPper)
  have hlper : 4 * L * Real.log (4 * K') < per := lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hP hPper)
  -- the cube is large enough for the mixing
  have hXside : X0 ≤ (side : ℝ) := by
    have : a * X0 ≤ a * (side : ℝ) := by linarith
    exact le_of_mul_le_mul_left this ha
  have hD := hM (C.beta x.1 x.2) hβ (C.side x.1 x.2) hXside
  have hD0 := cubeFixedDefect_nonneg g (C.side x.1 x.2) hβ
  set D := cubeFixedDefect g (C.side x.1 x.2) (C.beta x.1 x.2)
  -- `side / X ≥ per / L`
  have hratio : per / L ≤ (side : ℝ) / X0 := by
    rw [div_le_div_iff₀ hL0 hX0, ← hper]
    nlinarith
  set E := Real.exp (-(per / (4 * L))) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hE4 : Real.exp (-(per / L)) = E ^ 4 := by
    rw [hE, ← Real.exp_nat_mul]
    congr 1
    field_simp
    ring
  have hDle : D ≤ K' * E ^ 4 := by
    calc D ≤ K * Real.exp (-((side : ℝ) / X0)) := hD
      _ ≤ K' * Real.exp (-((side : ℝ) / X0)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
      _ ≤ K' * Real.exp (-(per / L)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
      _ = K' * E ^ 4 := by rw [hE4]
  -- `E ≤ 1/(4K')`
  have hEsmall : E ≤ 1 / (4 * K') := by
    have h1 : Real.log (4 * K') < per / (4 * L) := by
      rw [lt_div_iff₀ (by positivity)]; linarith
    have h2 : Real.exp (-(per / (4 * L))) < Real.exp (-(Real.log (4 * K'))) := Real.exp_lt_exp.mpr (by linarith)
    have h3 : Real.exp (-(Real.log (4 * K'))) = 1 / (4 * K') := by
      rw [Real.exp_neg, Real.exp_log (by positivity), one_div]
    rw [hE]
    linarith
  have hE1 : E ≤ 1 / 4 := hEsmall.trans (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
  have hK'E : K' * E ≤ 1 / 4 := by
    have := mul_le_mul_of_nonneg_left hEsmall (by positivity : (0 : ℝ) ≤ K')
    rw [show K' * (1 / (4 * K')) = 1 / 4 by field_simp] at this
    exact this
  have hE3 : E ^ 3 ≤ E := by
    have : E ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have hDhalf : D ≤ 1 / 2 := by
    have : K' * E ^ 4 ≤ K' * E := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith
    linarith
  -- the rung at the own period
  refine ⟨side, hside, ?_⟩
  have hρ : rungFactor (1 / (4 * L * Real.log φ) * a) ^ side = E := by
    unfold rungFactor
    rw [← Real.exp_nat_mul, hE]
    congr 1
    rw [← hper]
    field_simp
  have hA1 := (ZA_facts (G := g.core) (n := C.side x.1 x.2) (C.beta x.1 x.2) hβ hside).2.2.2.2
  have hA2 := (ZA_facts (G := g.core) (n := C.side x.1 x.2) (C.beta x.1 x.2) hβ
    (show 0 < 2 * side by omega)).2.2.2.2
  rw [hρ]
  refine rung_of_logDefect hA1 hA2 ?_
  change (Real.exp D - 1) * Real.exp D < 2 * E
  have hexpD : Real.exp D ≤ 1 + 2 * D := by
    have h1 := TraceConcentration.exp_sub_one_le D
    have h2 : Real.exp D ≤ 2 :=
      (Real.exp_le_exp.mpr hDhalf).trans TraceConcentration.exp_half_le_two
    nlinarith
  have hexp2 : Real.exp D ≤ 2 :=
    (Real.exp_le_exp.mpr hDhalf).trans TraceConcentration.exp_half_le_two
  have hlhs : (Real.exp D - 1) * Real.exp D ≤ 4 * D := by
    have h2 : 0 ≤ Real.exp D - 1 := by linarith [Real.add_one_le_exp D]
    nlinarith [Real.exp_pos D]
  -- `4 K' E⁴ < 2 E`
  have hfin : 4 * (K' * E ^ 4) < 2 * E := by
    have : K' * E ^ 4 = (K' * E) * E ^ 3 := by ring
    rw [this]
    have h3 : (K' * E) * E ^ 3 ≤ 1 / 4 * E := by
      have := mul_le_mul hK'E hE3 (by positivity) (by norm_num)
      linarith
    linarith
  linarith

/-- **`MixingExponent.MixingByGroup` gives the A₁g rung at every simple group**, through the A₁g door. -/
theorem a1gRung_of_mixingByGroup (h : MixingByGroup) (g : GaugeGroup) (hg : g.IsSimple) (C : YM.Family g.core)
    (hm : C.Makes) (o : YM.Extraction.Order) (S : YM.Table C.book) (F : YM.Spec.Final C o S) : A1gRungAt C o := by
  obtain ⟨X, K, hM, hL⟩ := h g hg
  exact a1gRungAt_of_a1gMixing (a1gTimeMixingAt_of_pinned hM) hL C hm o S F

end YangMills.CubeSkeleton
