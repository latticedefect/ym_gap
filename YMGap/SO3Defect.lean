import YMGap.SectorCycles
import YMGap.MixingExponent
import YMGap.FluxCost
import YMGap.StiffnessIteration
import YMGap.ReferenceStiffness
import YMGap.SplitDoor
import YMGap.DirectionalStart

/-!
# The time defect of `SO(3) ⊕ 1₄` along the families of `SO(3) × ℤ/2`, from a statement about `SO(3) ⊕ 1₄` alone
(2026-11-20)

## Where this comes from

`SectorCycles.jointExistenceWithGapAt₂_cycles` gives the terminal at `SO(3) × ℤ/2` from two inputs along every family
`C : YM.Family G₂` their construction returns at penalty one. The second is the `ℤ/2` sectors. The first,
`SOTimeDefectAt C o` here, is the time defect of `SO(3) ⊕ 1₄` at the coupling and on the torus of a family of the
*two-component* group: `2 log Z_SO(n) − log Z_SO(n; 2n) ≤ e^{−ΔP}`. Nothing in the record maps a family of `G₂` to a
family of `gaugeSO.core`, so none of line A's inputs at `SO(3) ⊕ 1₄` (`ConnectedStart.StartAt gaugeSO`,
`CentrelessDoors.torusStartSO_of_*`) reaches it: they quantify over the families of `SO(3) ⊕ 1₄`.

## What is proved

* **`timeDefect_le_two`**: at every simple group, side and coupling `β ≥ 0`, the time defect at the cube is at most
  twice the cubic doubling defect of `StiffnessDoor` (`FluxCost.doublingDefect_ge_time` with
  `SliceGaussLaw.periodZ_side`).
* `SOTimeMixing X K` (open): at **every** coupling `β ≥ 0` and every side `n ≥ X(2β)`, the time defect of
  `SO(3) ⊕ 1₄` at the cube is at most `K e^{−n/X(2β)}`. A statement about `SO(3) ⊕ 1₄` alone, no family in it.
  `SOMixing X K`: the same for the cubic doubling defect (the `b = 2β` instance of
  `MixingExponent.PinnedMixingAt gaugeSO X K`).
* Where it comes from: **`soTimeMixing_of_soMixing`** (`K ↦ 2K`), **`soMixing_of_pinnedSO`**
  (`PinnedMixingAt gaugeSO X K → SOMixing X K`), **`soMixing_of_pinned₂`** (`PinnedMixingAt gauge₂ X K → SOMixing X
  K`: `TwoComponent.partition_eq₂` and the nonnegative cubic defect of `ℤ/2`, `Z2Gauge.defect_nonneg`).
* **The door, `soTimeDefectAt_of_mixing`**: `SOTimeMixing X K` and the mixing length along the families of `G₂`
  (`MixingExponent.MixingLengthAt gauge₂ X`) give `SOTimeDefectAt C o` along every family of `G₂` with rate `1/(2L)`.
  **`soTimeDefectAt_of_expMixing`**: with `X = C₀ e^{κb}`, `2κ · slope_{G₂} < 1`, the mixing length is a theorem of
  the record (`MixingExponent.mixingLengthAt_exp`), so the door asks `SOTimeMixing (expLength C₀ κ) K` alone.
* **`jointExistenceWithGapAt₂_of_mixing`** (any `X` with `MixingLengthAt gauge₂ X`),
  **`jointExistenceWithGapAt₂_of_expMixing`**, **`jointExistenceWithGapAt₂_of_pinnedSO`**: the terminal at
  `SO(3) × ℤ/2` from that statement about `SO(3) ⊕ 1₄` and the `ℤ/2` cycle sums of `SectorCycles`.
* **Exact refutations** (corollaries of `TwoComponent.not_ownStart` and `doublingDefect₂_ge`): `MixingByGroup`,
  `IterationByGroup`, `ReferenceIterationByGroup`, `FamilySplitStart`, `FamilyDirectionalStart` and
  `PinnedMixing X K ∧ MixingLength X` are false (each is the input of a door to `FamilyOwnStart`, which is false);
  **`not_pinnedMixingAt₂`**: `PinnedMixingAt gauge₂ X K` is false for every `K` once `X(60) > 0`.

## What it means

Line A's per-group input of `MixingExponent` cannot be asked of `SO(3) × ℤ/2` (it is false there), but its
`SO(3) ⊕ 1₄` part reaches the two-component terminal: the families of `G₂` enter only through their coupling and
spacing, which the mixing length of their running controls for every group. So for the time defect of this file the
weakest named statement is `SOTimeMixing (expLength C₀ κ) K` with `2κ · slope < 1`: the time defect of `SO(3) ⊕ 1₄`
decaying on the scale `C₀ e^{2κβ}` at every coupling.

## Not here

`SOTimeMixing` itself (open; at the couplings of the family, above `6.5·10⁵`, it is the gap of `SO(3)` Yang–Mills on
a torus of side `n` at weak coupling). The slope of `G₂` is not shown equal to that of `SO(3) ⊕ 1₄`; the hypothesis is
stated with the slope of `G₂`, the one the family runs with. A caution that is not a theorem: with `2κ · slope < 1`
strictly and their running `β ≈ bar + slope · log(1/a)`, `a · C₀ e^{2κβ}` falls like `a^{1 − 2κ·slope}` (the record
proves only the bound, `bounded_below_exponent`), so the exponential form asks the defect to decay on a vanishing
fraction of the physical unit at every coupling; read against asymptotic freedom that is shorter than the
correlation length. The door with a general `X`
(`soTimeDefectAt_of_mixing`) uses only `a · X(2β) ≤ L`.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.SO3Defect

open Filter
open YM YM.Lattice YM.Wilson
open YangMills.TwoComponent YangMills.MixingExponent YangMills.StiffnessDoor

/-! ## The input -/

/-- **The time defect of `SO(3) ⊕ 1₄` along a family of `SO(3) × ℤ/2`** (the first input of
`SectorCycles.jointExistenceWithGapAt₂_cycles`): some `Δ > 0` with, at all large lattices of the order,
`2 log Z_SO(n) − log Z_SO(n; 2n) ≤ e^{−ΔP}` at the family's coupling, `n` its side, `P` its physical period. -/
def SOTimeDefectAt (C : YM.Family G₂) (o : YM.Extraction.Order) : Prop :=
  ∃ Δ : ℝ, 0 < Δ ∧ ∀ᶠ x in o.fuse, SliceDoubling.defect (G := SO) (n := C.side x.1 x.2) YM.timeAxis
    (C.beta x.1 x.2) (C.side x.1 x.2).val ≤ Real.exp (-(Δ * ((C.S.period x.2 : ℕ+) : ℕ)))

/-! ## The time defect against the cubic doubling defect -/

/-- **The time defect at the cube is at most twice the cubic doubling defect**, at every coupling `β ≥ 0`:
`2 log Z(n) − log Z(n; 2n) ≤ 2 (log Z(n) − log Z(2n)/16)`. -/
theorem timeDefect_le_two (g : GaugeGroup) (n : Side) {β : ℝ} (hβ : 0 ≤ β) :
    SliceDoubling.defect (G := g.core) (n := n) YM.timeAxis β n.val ≤ 2 * doublingDefect g n β := by
  have h := FluxCost.doublingDefect_ge_time g n hβ
  have hs := SliceGaussLaw.periodZ_side (G := g.core) (n := n) YM.timeAxis β
  unfold SliceDoubling.defect
  rw [hs, Complex.ofReal_re]
  linarith

/-! ## The statements about `SO(3) ⊕ 1₄` alone -/

/-- **The time mixing of `SO(3) ⊕ 1₄` (open).** At every coupling `β ≥ 0` and on every cube of side `n ≥ X(2β)`, the
time defect of `SO(3) ⊕ 1₄` is at most `K e^{−n/X(2β)}`. No family in it. -/
def SOTimeMixing (X : ℝ → ℝ) (K : ℝ) : Prop :=
  ∀ β : ℝ, 0 ≤ β → ∀ n : Side, X (2 * β) ≤ ((n : ℕ) : ℝ) →
    SliceDoubling.defect (G := SO) (n := n) YM.timeAxis β n.val ≤ K * Real.exp (-(((n : ℕ) : ℝ) / X (2 * β)))

/-- **The cubic mixing of `SO(3) ⊕ 1₄` (open)**: `MixingExponent.PinnedMixingAt gaugeSO X K` at the stiffness bound
`b = 2β` that holds at every coupling. -/
def SOMixing (X : ℝ → ℝ) (K : ℝ) : Prop :=
  ∀ β : ℝ, 0 ≤ β → ∀ n : Side, X (2 * β) ≤ ((n : ℕ) : ℝ) →
    doublingDefect Centreless.gaugeSO n β ≤ K * Real.exp (-(((n : ℕ) : ℝ) / X (2 * β)))

/-- **The cubic mixing gives the time mixing**, with the constant doubled (`timeDefect_le_two`). -/
theorem soTimeMixing_of_soMixing {X : ℝ → ℝ} {K : ℝ} (h : SOMixing X K) : SOTimeMixing X (2 * K) := by
  intro β hβ n hn
  have h1 := timeDefect_le_two Centreless.gaugeSO n hβ
  have h2 := h β hβ n hn
  rw [mul_assoc]
  exact h1.trans (by linarith)

/-- **Line A's per-group pinned mixing at `SO(3) ⊕ 1₄` gives the cubic mixing** (its instance `b = 2β`,
`stiffnessBound_two_beta`). -/
theorem soMixing_of_pinnedSO {X : ℝ → ℝ} {K : ℝ} (h : PinnedMixingAt Centreless.gaugeSO X K) : SOMixing X K :=
  fun β hβ n hn => h β (2 * β) hβ (stiffnessBound_two_beta Centreless.gaugeSO hβ) n hn

/-- **The cubic doubling defect of `SO(3) ⊕ 1₄` is at most that of `SO(3) × ℤ/2`**: the partition functions factor
(`partition_eq₂`) and the `ℤ/2` factor's cubic defect at `4β/7` is nonnegative. -/
theorem doublingDefectSO_le₂ (n : Side) {β : ℝ} (hβ : 0 ≤ β) :
    doublingDefect Centreless.gaugeSO n β ≤ doublingDefect gauge₂ n β := by
  have hZ := Z2Gauge.defect_nonneg Z2Gauge.Z2G n (by linarith : (0 : ℝ) ≤ 4 / 7 * β)
  have hp1 := partition_pos (G := SO) (n := n) β
  have hp2 := partition_pos (G := SO) (n := 2 * n) β
  have hp3 := partition_pos (G := Z2Gauge.Z2G) (n := n) (4 / 7 * β)
  have hp4 := partition_pos (G := Z2Gauge.Z2G) (n := 2 * n) (4 / 7 * β)
  unfold doublingDefect
  rw [core₂, partition_eq₂, partition_eq₂, Real.log_mul hp1.ne' hp3.ne', Real.log_mul hp2.ne' hp4.ne']
  change Real.log (partition SO n β) - Real.log (partition SO (2 * n) β) / 16 ≤ _
  linarith

/-- **The pinned mixing at `SO(3) × ℤ/2` would give the cubic mixing of `SO(3) ⊕ 1₄`** (`doublingDefectSO_le₂`). So
`SOMixing` is weaker than both groups' instances of `MixingExponent.PinnedMixingAt`. -/
theorem soMixing_of_pinned₂ {X : ℝ → ℝ} {K : ℝ} (h : PinnedMixingAt gauge₂ X K) : SOMixing X K :=
  fun β hβ n hn => (doublingDefectSO_le₂ n hβ).trans
    (h β (2 * β) hβ (stiffnessBound_two_beta gauge₂ hβ) n hn)

/-! ## The door -/

/-- **The door: the time mixing of `SO(3) ⊕ 1₄` and the mixing length along the families of `SO(3) × ℤ/2` give the
time defect of `SO(3) ⊕ 1₄` along every such family**, with rate `1/(2L)` (the proof of
`MixingExponent.ownStart_of_mixingByGroup`, at the time defect, with the group of the defect and the group of the
family different). -/
theorem soTimeDefectAt_of_mixing {X : ℝ → ℝ} {K : ℝ} (hM : SOTimeMixing X K) (hLg : MixingLengthAt gauge₂ X)
    (C : YM.Family G₂) (hm : C.Makes) (o : YM.Extraction.Order) (S : YM.Table C.book) (F : YM.Spec.Final C o S) :
    SOTimeDefectAt C o := by
  obtain ⟨L, hL0, hev⟩ := hLg C hm o S F
  obtain ⟨P, hP⟩ := exists_nat_ge (max L (2 * L * Real.log (max K 1 / 1)))
  refine ⟨1 / (2 * L), by positivity, ?_⟩
  filter_upwards [hev, eventually_period_ge C o P] with x hx hper
  obtain ⟨hX0, hXL⟩ := hx
  have hβ := TimeDefectRoute.beta_nonneg hm x.1 x.2
  have hper' : C.S.a x.1 * (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ) = (((C.S.period x.2 : ℕ+) : ℕ) : ℝ) :=
    C.S.span_side x.1 x.2
  have hn0 : (0 : ℝ) < (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ) := by exact_mod_cast (C.side x.1 x.2).pos
  have hPer : (P : ℝ) ≤ C.S.a x.1 * (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ) := by
    rw [hper']
    exact_mod_cast hper
  have hPL := hP.trans hPer
  have hLan : L ≤ C.S.a x.1 * (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ) := (le_max_left _ _).trans hPL
  have hlog : 2 * L * Real.log (max K 1 / 1) ≤ C.S.a x.1 * (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ) :=
    (le_max_right _ _).trans hPL
  have ha0 : 0 < C.S.a x.1 := C.S.a_pos x.1
  have hXn : X (2 * C.beta x.1 x.2) ≤ (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ) := by nlinarith
  have hmix := hM (C.beta x.1 x.2) hβ (C.side x.1 x.2) hXn
  have h12 : C.S.a x.1 * (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ) / L
      ≤ (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ) / X (2 * C.beta x.1 x.2) := by
    rw [div_le_div_iff₀ hL0 hX0]
    nlinarith
  have hl2 : Real.log (max K 1 / 1) ≤ C.S.a x.1 * (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ) / L / 2 := by
    rw [div_div, le_div_iff₀ (by positivity)]
    linarith
  have hc := exp_chain (c := 1) one_pos h12 hl2
  rw [one_mul] at hc
  refine hmix.trans (hc.trans_eq ?_)
  rw [hper']
  congr 1
  field_simp

/-- **The door with the exponential mixing length**: below the exponent of their running, `2κ · slope_{G₂} < 1`, the
mixing length along the families of `G₂` is a theorem (`mixingLengthAt_exp`), and the time mixing of `SO(3) ⊕ 1₄` on
the scale `C₀ e^{κb}` alone gives the time defect along every family of `SO(3) × ℤ/2`. -/
theorem soTimeDefectAt_of_expMixing {C₀ κ K : ℝ} (hC₀ : 0 < C₀) (hκ : 0 ≤ κ)
    (hs : 2 * κ * G₂.slopeConstant < 1) (hM : SOTimeMixing (expLength C₀ κ) K)
    (C : YM.Family G₂) (hm : C.Makes) (o : YM.Extraction.Order) (S : YM.Table C.book) (F : YM.Spec.Final C o S) :
    SOTimeDefectAt C o :=
  soTimeDefectAt_of_mixing hM (mixingLengthAt_exp gauge₂ hC₀ hκ hs) C hm o S F

/-! ## The terminal at `SO(3) × ℤ/2` -/

open YangMills.SectorProduct YangMills.SectorCycles in
/-- **The terminal at `SO(3) × ℤ/2` from the time mixing of `SO(3) ⊕ 1₄` at any mixing length `X` with
`MixingLengthAt gauge₂ X`, and the `ℤ/2` cycle sums** (the second input of `jointExistenceWithGapAt₂_cycles`
unchanged). -/
theorem jointExistenceWithGapAt₂_of_mixing {X : ℝ → ℝ} {K : ℝ} (hM : SOTimeMixing X K)
    (hL : MixingLengthAt gauge₂ X)
    (hZ : ∀ C : YM.Family G₂, C.Makes → C.path.levels.clock.kernel.penalty = 1 →
      ∀ (o : YM.Extraction.Order) (S : YM.Table C.book), YM.Spec.Final C o S →
        ∃ Δ : ℝ, 0 < Δ ∧ ∀ᶠ x in o.fuse, ∀ (s : Per (C.side x.1 x.2)) (e : ZMod 2 × ZMod 2 × ZMod 2),
          0 < cycleSum (C.side x.1 x.2) (4 / 7 * C.beta x.1 x.2) ax0 ax1 ax2 s e (C.side x.1 x.2) ∧
          0 < cycleSum (C.side x.1 x.2) (4 / 7 * C.beta x.1 x.2) ax0 ax1 ax2 s e (2 * C.side x.1 x.2) ∧
          2 * Real.log (cycleSum (C.side x.1 x.2) (4 / 7 * C.beta x.1 x.2) ax0 ax1 ax2 s e (C.side x.1 x.2))
            - Real.log (cycleSum (C.side x.1 x.2) (4 / 7 * C.beta x.1 x.2) ax0 ax1 ax2 s e (2 * C.side x.1 x.2))
            ≤ Real.exp (-(Δ * ((C.S.period x.2 : ℕ+) : ℕ)))) :
    ConnectedStart.JointExistenceWithGapAt gauge₂ :=
  jointExistenceWithGapAt₂_cycles fun C hm hp o S F =>
    ⟨soTimeDefectAt_of_mixing hM hL C hm o S F, hZ C hm hp o S F⟩

open YangMills.SectorProduct YangMills.SectorCycles in
/-- **The terminal at `SO(3) × ℤ/2` from the time mixing of `SO(3) ⊕ 1₄` and the `ℤ/2` cycle sums**: the first input of
`SectorCycles.jointExistenceWithGapAt₂_cycles` replaced by `SOTimeMixing (expLength C₀ κ) K`, a statement about
`SO(3) ⊕ 1₄` at each coupling, below the exponent of their running. -/
theorem jointExistenceWithGapAt₂_of_expMixing {C₀ κ K : ℝ} (hC₀ : 0 < C₀) (hκ : 0 ≤ κ)
    (hs : 2 * κ * G₂.slopeConstant < 1) (hM : SOTimeMixing (expLength C₀ κ) K)
    (hZ : ∀ C : YM.Family G₂, C.Makes → C.path.levels.clock.kernel.penalty = 1 →
      ∀ (o : YM.Extraction.Order) (S : YM.Table C.book), YM.Spec.Final C o S →
        ∃ Δ : ℝ, 0 < Δ ∧ ∀ᶠ x in o.fuse, ∀ (s : Per (C.side x.1 x.2)) (e : ZMod 2 × ZMod 2 × ZMod 2),
          0 < cycleSum (C.side x.1 x.2) (4 / 7 * C.beta x.1 x.2) ax0 ax1 ax2 s e (C.side x.1 x.2) ∧
          0 < cycleSum (C.side x.1 x.2) (4 / 7 * C.beta x.1 x.2) ax0 ax1 ax2 s e (2 * C.side x.1 x.2) ∧
          2 * Real.log (cycleSum (C.side x.1 x.2) (4 / 7 * C.beta x.1 x.2) ax0 ax1 ax2 s e (C.side x.1 x.2))
            - Real.log (cycleSum (C.side x.1 x.2) (4 / 7 * C.beta x.1 x.2) ax0 ax1 ax2 s e (2 * C.side x.1 x.2))
            ≤ Real.exp (-(Δ * ((C.S.period x.2 : ℕ+) : ℕ)))) :
    ConnectedStart.JointExistenceWithGapAt gauge₂ :=
  jointExistenceWithGapAt₂_cycles fun C hm hp o S F =>
    ⟨soTimeDefectAt_of_expMixing hC₀ hκ hs hM C hm o S F, hZ C hm hp o S F⟩

open YangMills.SectorProduct YangMills.SectorCycles in
/-- **The terminal at `SO(3) × ℤ/2` from line A's per-group pinned mixing at `SO(3) ⊕ 1₄`** (the `SO(3) ⊕ 1₄` part of
`MixingExponent.MixingByGroup`, at an exponential mixing length below the exponent) and the `ℤ/2` cycle sums. -/
theorem jointExistenceWithGapAt₂_of_pinnedSO {C₀ κ K : ℝ} (hC₀ : 0 < C₀) (hκ : 0 ≤ κ)
    (hs : 2 * κ * G₂.slopeConstant < 1) (hM : PinnedMixingAt Centreless.gaugeSO (expLength C₀ κ) K)
    (hZ : ∀ C : YM.Family G₂, C.Makes → C.path.levels.clock.kernel.penalty = 1 →
      ∀ (o : YM.Extraction.Order) (S : YM.Table C.book), YM.Spec.Final C o S →
        ∃ Δ : ℝ, 0 < Δ ∧ ∀ᶠ x in o.fuse, ∀ (s : Per (C.side x.1 x.2)) (e : ZMod 2 × ZMod 2 × ZMod 2),
          0 < cycleSum (C.side x.1 x.2) (4 / 7 * C.beta x.1 x.2) ax0 ax1 ax2 s e (C.side x.1 x.2) ∧
          0 < cycleSum (C.side x.1 x.2) (4 / 7 * C.beta x.1 x.2) ax0 ax1 ax2 s e (2 * C.side x.1 x.2) ∧
          2 * Real.log (cycleSum (C.side x.1 x.2) (4 / 7 * C.beta x.1 x.2) ax0 ax1 ax2 s e (C.side x.1 x.2))
            - Real.log (cycleSum (C.side x.1 x.2) (4 / 7 * C.beta x.1 x.2) ax0 ax1 ax2 s e (2 * C.side x.1 x.2))
            ≤ Real.exp (-(Δ * ((C.S.period x.2 : ℕ+) : ℕ)))) :
    ConnectedStart.JointExistenceWithGapAt gauge₂ :=
  jointExistenceWithGapAt₂_of_expMixing hC₀ hκ hs (soTimeMixing_of_soMixing (soMixing_of_pinnedSO hM)) hZ

/-! ## Exact refutations: the per-group and all-group doors below line A's start, at `SO(3) × ℤ/2` -/

/-- **`MixingByGroup` is false**: it gives `FamilyOwnStart` (`ownStart_of_mixingByGroup`), which is false
(`TwoComponent.not_ownStart`). -/
theorem not_mixingByGroup : ¬ MixingByGroup := fun h => not_ownStart (ownStart_of_mixingByGroup h)

/-- **`IterationByGroup` is false** (`StiffnessIteration.ownStart_of_iterationByGroup`). -/
theorem not_iterationByGroup : ¬ StiffnessIteration.IterationByGroup :=
  fun h => not_ownStart (StiffnessIteration.ownStart_of_iterationByGroup h)

/-- **`ReferenceIterationByGroup` is false** (`ReferenceStiffness.ownStart_of_reference`). -/
theorem not_referenceIterationByGroup : ¬ ReferenceStiffness.ReferenceIterationByGroup :=
  fun h => not_ownStart (ReferenceStiffness.ownStart_of_reference h)

/-- **`FamilySplitStart` is false** (`SplitDoor.ownStart_of_split`). -/
theorem not_familySplitStart : ¬ SplitDoor.FamilySplitStart :=
  fun h => not_ownStart (SplitDoor.ownStart_of_split h)

/-- **`FamilyDirectionalStart` is false** (`DirectionalStart.ownStart_of_directional`). -/
theorem not_familyDirectionalStart : ¬ DirectionalStart.FamilyDirectionalStart :=
  fun h => not_ownStart (DirectionalStart.ownStart_of_directional h)

/-- **`StiffnessDoor`'s pair is false for every mixing length and constant** (`ownStart_of_mixing`). -/
theorem not_pinnedMixing_and_length (X : ℝ → ℝ) (K : ℝ) : ¬ (PinnedMixing X K ∧ MixingLength X) :=
  fun h => not_ownStart (ownStart_of_mixing h.1 h.2)

/-- **The pinned mixing at `SO(3) × ℤ/2` is false for every constant once `X(60) > 0`**: at `β = 30` (stiffness bound
`60`) the cubic doubling defect stays above `(29/16) log 2` (`doublingDefect₂_ge`) on every side, while
`K e^{−n/X(60)}` falls below it on a large side. So of `MixingByGroup` only the groups without a deconfined discrete
part can be asked; `soMixing_of_pinnedSO` keeps the `SO(3) ⊕ 1₄` part. -/
theorem not_pinnedMixingAt₂ (X : ℝ → ℝ) (K : ℝ) (hX : 0 < X 60) : ¬ PinnedMixingAt gauge₂ X K := by
  intro h
  set c : ℝ := 29 / 16 * Real.log 2 with hcdef
  have hc : 0 < c := by
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    positivity
  set Kp : ℝ := max K c with hKp
  have hKp0 : 0 < Kp := lt_of_lt_of_le hc (le_max_right _ _)
  obtain ⟨m, hm⟩ := exists_nat_gt (max (X 60) (X 60 * (Real.log (Kp / c) + 1)))
  have hm0 : 0 < m := by
    have : (0 : ℝ) < m := lt_of_le_of_lt (le_max_left _ _ |>.trans' hX.le) hm
    exact_mod_cast this
  set n : Side := ⟨m, hm0⟩ with hn
  have hnm : ((n : ℕ) : ℝ) = (m : ℝ) := rfl
  have hb : StiffnessBound gauge₂ 30 60 := by
    have := stiffnessBound_two_beta gauge₂ (by norm_num : (0 : ℝ) ≤ 30)
    norm_num at this
    exact this
  have hXn : X 60 ≤ ((n : ℕ) : ℝ) := by
    rw [hnm]
    exact (le_max_left _ _).trans hm.le
  have hup := h 30 60 (by norm_num) hb n hXn
  have hlow := doublingDefect₂_ge n (by norm_num : (30 : ℝ) ≤ 30)
  -- `K e^{−m/X(60)} < c`
  have hlog : Real.log (Kp / c) < (m : ℝ) / X 60 := by
    rw [lt_div_iff₀ hX]
    have := (le_max_right _ _).trans_lt hm
    nlinarith
  have he : Real.exp (-((m : ℝ) / X 60)) < c / Kp := by
    have h1 : Real.exp (-((m : ℝ) / X 60)) < Real.exp (-Real.log (Kp / c)) :=
      Real.exp_lt_exp.mpr (by linarith)
    have e : Real.exp (-Real.log (Kp / c)) = c / Kp := by
      rw [Real.exp_neg, Real.exp_log (div_pos hKp0 hc), inv_div]
    rwa [e] at h1
  have hK : K * Real.exp (-((m : ℝ) / X 60)) < c := by
    have h1 : K * Real.exp (-((m : ℝ) / X 60)) ≤ Kp * Real.exp (-((m : ℝ) / X 60)) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    have h2 : Kp * Real.exp (-((m : ℝ) / X 60)) < Kp * (c / Kp) := mul_lt_mul_of_pos_left he hKp0
    rw [mul_div_cancel₀ c hKp0.ne'] at h2
    linarith
  rw [hnm] at hup
  linarith

end YangMills.SO3Defect
