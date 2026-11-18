import YMGap.TimeDefectRoute
import YMGap.CubicClock

/-!
# The cubic start to the terminal, and the pole on their kernel (2026-11-17)

Tom: "wait the cubic start is intersting though does it connect"; "we alos have the 2x2 at the pole"; "Yes, write
both".

## Where this comes from

`TimeDefectRoute.sliceRatio_of_timeDefect` uses its two inputs, `WilsonDiagonalGrowth` (a) and
`WilsonTimeDefectSmall` (b), in one place: `wilson_defect_iterate`, the bound on the time defect at the box
`(2ᵏN₀, 2ᵏn₀)`. Everything after that line needs that bound and nothing else. On the cubic diagonal `N₀ = n₀` the
same bound comes from `CubicClock.clock_of_positivity`: a cubic start and the positivity of
`TraceDoublingFour` in the four directions. This file joins the two, so the cubic start has a door.

Two things make the cube the box to ask for. At time period equal to the side the partition function is the
submission's own (`SliceGaussLaw.periodZ_side`), so the cubic start is an inequality between two of their partition
functions (`WilsonCubicStart`, `cubicStart_iff_wilson`). And the family's torus has a fixed physical size
(`side · a = period`, `BlockRoute`), so a cube that reaches it by doublings has a fixed physical size too; the tall
box of `OpeningSize` has not.

## What is here

* **`sliceRatio_of_defect`**: the last step of `sliceRatio_of_timeDefect` for one box. A time defect `δ` of their
  partition functions with `4δ ≤ ε < 1` at the box (time period `M`, spatial side `n`) gives
  `TimeDefectRoute.SliceRatio G β n (exp(log ε / M))`.
* **`sliceRatio_of_pole`**: the same step with the pole as the threshold (`CubicClock.ratio_pow_le_pole`). If the
  time defect at the box `(M, n)` is below the pole's, `log((q + 1)²/(q² + 1))` (the doubling defect of the two
  eigenvalues `q`, `1`), the ratio is the pole's: `SliceRatio G β n (exp(−log q / M))`. Any `q > 1`: no `1/4`, and
  for a small defect `δ` the bound is `δ/2` where `sliceRatio_of_defect` has `2δ`.
* `box N m`: the periods with time period `N` and the three spatial periods `m`.
  **`CubicExtension G β L`**: a function `L` of four periods that is the logarithm of their partition function at
  every box `(N; m, m, m)` and has `TraceDoublingFour.Positivity`. `cubicExtension_of_time`: it follows from the
  symmetry under permutations of the periods and the time direction (`CubicClock.positivity_of_time`).
* `D_cube`: the time defect of `L` at a cube is `SliceDoubling.defect` at time period equal to the side.
* **`WilsonCubicStart G β n`**: `16 log Z(n) − log Z(2n) ≤ 4⁻⁷ = 2⁻¹⁴`, `Z` their `Wilson.partition`.
  **`cubicStart_iff_wilson`**: for an extension, `CubicClock.CubicStart L n` is this inequality.
* **`sliceRatio_of_cubicStart`**: an extension and a cubic start at side `n₀` give
  `SliceRatio G β n (exp(−log 16 / n₀))` at every side `n = 2ᵏn₀`.
* **`FamilyCubicStart`** (open): along the family, at all large lattices, a cube of side `n₀` that reaches the
  family's side by doublings, of time extent at most `log 16 / Δ` in physical units, with an extension and a cubic
  start at the family's coupling. **`familySliceGapInput_of_cubicStart`**.
* **Doors:** `jointExistenceWithGap_of_cubicStart` (with T7, `SliceTransferBridge`),
  `jointExistenceWithGap_of_cubicStart_thermal` (with T7c), `jointExistenceWithGap_of_cubicStart_byDefect`.
* **The torus at its own time period.** `defect_own_period_le`: from a cubic start, the time defect of their
  partition functions at time period equal to the side is at most `4⁻⁵ (1/16)^{2ᵏ}` at every side `2ᵏn₀`.
  `eventually_period_ge`: along an order the period is eventually as large as one likes.
  **`OwnPeriodDefectVanishes`**: on the family's tori the time defect at the torus's own time period tends to zero.
  **`ownPeriodDefectVanishes_of_cubicStart`**: `FamilyCubicStart` gives it, with the bound
  `log 16 / (Δ · period)`. This statement is, term for term, the open input `FamilyPeriodDefect` of
  `ChessRoute.lean` (the reduction of T7c to a chessboard expectation, another session's module, in progress on
  2026-11-17 and not imported here), with its `periodDefect` unfolded. So the cubic start feeds the thermal side as
  well as the gap of the spectra: with `FamilyChessBound` there, T7c follows (`familyChessDefect_of_bound`). The
  door that joins the two is one line and belongs where `ChessRoute` is filed; it is not written here.

## What is restated here

`sliceRatio_of_defect` is the step written inline in `TimeDefectRoute.sliceRatio_of_timeDefect` and in
`BlockRoute.sliceRatio_of_block`, taken out for one box; `TripleRatio.sliceRatio_of_defect_decay` is its form for a
defect that decays at every period. A bound on every pair (vacuum, other eigenvalue) by the pole's is the velocity
floor of `SurfaceGravity.sliceRatio_iff_sliceVelocity`; `sliceRatio_of_pole` is new in taking it from the time
defect of the partition functions with the pole as the threshold.

## What is open

`FamilyCubicStart`, in two parts of different kinds, and T7c as for the other doors of `TimeDefectRoute`.

* **The extension (construction).** The Wilson partition functions on tori with unequal periods, agreeing with
  theirs on the boxes `(N; m, m, m)`, with the positivity in every direction. By `cubicExtension_of_time` that is
  the symmetry under permutations of the periods and the time direction at arbitrary spatial periods; on a cubic
  spatial torus the time direction is `SliceDoubling.defect_nonneg`, `defect_double_le`. Their lattice has one
  side length, so this is new lattice code (plan step T6, without spatial transfer operators).
* **The cubic start (the open mathematics).** `WilsonCubicStart` at one cube of fixed physical size, at the
  family's coupling, at every large lattice. With `k = 0` it is asked at the family's own torus.

## What this is not

**The periods: this door says nothing about the family their theorem returns.** Their schedule
(`YM/Lattice/Scale.lean`, `Schedule`) gives `side = period · denominator` with every block odd and `4 ∣ period`.
`FamilyCubicStart` asks `side = 2ᵏn₀` with `n₀ a_N` bounded, so `2ᵏ` divides the period and `period / 2ᵏ` stays
bounded. I wrote this door without finding the periods their construction uses. The session that wrote
`ChessRoute` found them: the one place a schedule is built is `YM/Price/Waits.lean` (`page M = 4(M + 1)`,
`period i = page (M + i)`), so the period is `4q` with `q = M + i + 1`, odd for every other period, and unbounded.
Its lemmas in `YMGap/CubicChess.lean` make the consequence exact: `quarter_le_of_dyadic` (for an odd quarter `q`,
a dyadic factorisation of the side has `q ≤ n₀ a_N`) and `cubicStart_bounds_odd_quarter` (under
`FamilyCubicStart`, eventually every odd quarter is at most `log 16 / Δ`). An order through odd quarters exists, so
`FamilyCubicStart` fails there, and the doors below and `jointExistenceWithGap_of_cubicStart_chessBound` are
vacuous for their lattices. The statements at one lattice (`sliceRatio_of_defect`, `sliceRatio_of_pole`,
`cubicStart_iff_wilson`, `defect_own_period_le`, `sliceRatio_of_cubicStart`) are unaffected. What fits their
lattices is a start that reaches the side through the family's own odd blocks, as `BlockRoute.FamilyBlockDefect`
does for the time defect; the box recursion of `TraceDoublingFour` is for doublings only, and its form for a
winding by an odd factor in every direction is not written.

Not a proof of either part. The cubic start replaces input (a), `WilsonDiagonalGrowth`, by the extension; it does
not prove (a), and `FamilyTimeDefect` is not a special case. The threshold `2⁻¹⁴` is that of
`TraceDoublingFour.box_double`, sufficient and not sharp. As in `BlockRoute`, the diagonal of boxes is taken at one
coupling, that of the lattice it ends at. `sliceRatio_of_pole` is a statement at one box: it places the threshold
at the pole and does not show that a box of their theory is below it.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills

open YM YM.Spec YM.OPE YM.OPE.Orbits YM.Boundary
open MeasureTheory Filter
open YM.Slice YM.TimeKernel
open YangMills.SliceGaussLaw YangMills.TraceConcentration YangMills.OpeningTrace YangMills.OpeningTraceWilson
open YangMills.EvenOddTrace YangMills.TraceLadder
open scoped Topology NNReal

namespace CubicRoute

open TimeDefectRoute CubicClock

/-! ## One box: from the time defect to the ratio of the spectra -/

/-- **A small time defect at one box gives the ratio of the time transfer spectra at its spatial side.** The last
step of `TimeDefectRoute.sliceRatio_of_timeDefect`, for one box: `4δ ≤ ε < 1` at time period `M` gives the ratio
`exp(log ε / M)`. -/
theorem sliceRatio_of_defect {G : YM.Gauge} {β : ℝ} (hβ : 0 ≤ β) {n : YM.Lattice.Side} {M : ℕ} (hM : 0 < M)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hδ : 4 * SliceDoubling.defect (G := G) (n := n) YM.timeAxis β M ≤ ε) :
    SliceRatio G β n (Real.exp (Real.log ε / M)) := by
  classical
  intro d S hS
  have hδ0 : 0 ≤ SliceDoubling.defect (G := G) (n := n) YM.timeAxis β M :=
    SliceDoubling.defect_nonneg YM.timeAxis β hβ hM
  have hpos1 := SliceDoubling.periodZ_pos (G := G) (n := n) YM.timeAxis β hβ hM
  have hpos2 := SliceDoubling.periodZ_pos (G := G) (n := n) YM.timeAxis β hβ (show 0 < 2 * M by omega)
  have hl1 := (hS M hM).log hpos1.ne'
  have hl2 := (hS (2 * M) (by omega)).log hpos2.ne'
  have hp : Tendsto (fun j => (S j).p M) atTop
      (𝓝 (SliceDoubling.defect (G := G) (n := n) YM.timeAxis β M)) := by
    have := (hl1.const_mul 2).sub hl2
    simpa [Spectrum.p, SliceDoubling.defect] using this
  have hlim : SliceDoubling.defect (G := G) (n := n) YM.timeAxis β M < min (1 / 4) (ε / 2) :=
    lt_min (by linarith) (by linarith)
  filter_upwards [hp.eventually (gt_mem_nhds hlim)] with j hj i hi
  have hj4 : (S j).p M ≤ 1 / 4 := le_trans hj.le (min_le_left _ _)
  have hj2 : (S j).p M < ε / 2 := lt_of_lt_of_le hj (min_le_right _ _)
  have hr := (S j).ratio_pow_le M hj4 i hi
  have hx0 : 0 ≤ (S j).lam i / (S j).lam (S j).top := div_nonneg ((S j).nonneg i) (S j).top_pos.le
  have h1 : ((S j).lam i / (S j).lam (S j).top) ^ M ≤ ε := by linarith
  have hexp : Real.exp (Real.log ε / M) ^ M = ε := by
    rw [← Real.exp_nat_mul]
    have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    have e : (M : ℝ) * (Real.log ε / M) = Real.log ε := by field_simp
    rw [e, Real.exp_log hε0]
  rw [← hexp] at h1
  exact (pow_le_pow_iff_left₀ hx0 (Real.exp_pos _).le hM.ne').mp h1

/-- **The pole as the threshold, on their kernel.** If the time defect of their partition functions at the box
(time period `M`, spatial side `n`) is below the pole's, `log((q + 1)²/(q² + 1))` with `q > 1`, the ratio of the
time transfer spectra at the side `n` is the pole's: `exp(−log q / M)`. -/
theorem sliceRatio_of_pole {G : YM.Gauge} {β : ℝ} (hβ : 0 ≤ β) {n : YM.Lattice.Side} {M : ℕ} (hM : 0 < M)
    {q : ℝ} (hq : 1 < q)
    (hδ : SliceDoubling.defect (G := G) (n := n) YM.timeAxis β M <
      Real.log ((q + 1) ^ 2 / (q ^ 2 + 1))) :
    SliceRatio G β n (Real.exp (-(Real.log q / M))) := by
  classical
  intro d S hS
  have hq0 : 0 < q := by linarith
  have hpos1 := SliceDoubling.periodZ_pos (G := G) (n := n) YM.timeAxis β hβ hM
  have hpos2 := SliceDoubling.periodZ_pos (G := G) (n := n) YM.timeAxis β hβ (show 0 < 2 * M by omega)
  have hl1 := (hS M hM).log hpos1.ne'
  have hl2 := (hS (2 * M) (by omega)).log hpos2.ne'
  have hp : Tendsto (fun j => (S j).p M) atTop
      (𝓝 (SliceDoubling.defect (G := G) (n := n) YM.timeAxis β M)) := by
    have := (hl1.const_mul 2).sub hl2
    simpa [Spectrum.p, SliceDoubling.defect] using this
  filter_upwards [hp.eventually (gt_mem_nhds hδ)] with j hj i hi
  have hx0 : 0 ≤ (S j).lam i / (S j).lam (S j).top := div_nonneg ((S j).nonneg i) (S j).top_pos.le
  have hexp : Real.exp (-(Real.log q / M)) ^ M = q⁻¹ := by
    rw [← Real.exp_nat_mul]
    have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    have e : (M : ℝ) * (-(Real.log q / M)) = -Real.log q := by field_simp
    rw [e, Real.exp_neg, Real.exp_log hq0]
  have h1 : ((S j).lam i / (S j).lam (S j).top) ^ M ≤ q⁻¹ := by
    rcases ((S j).nonneg i).eq_or_lt with h0 | hpos
    · rw [← h0, zero_div, zero_pow hM.ne']
      positivity
    · have hO := oddTr_pos (S j) M hi hpos
      have h2 := two_lt (S j) M hO
      have he := exp_p_ladder (S j) M hO
      have hq2 : (0 : ℝ) < q ^ 2 + 1 := by positivity
      have hlt : Real.exp ((S j).p M) < (q + 1) ^ 2 / (q ^ 2 + 1) := by
        have := Real.exp_lt_exp.mpr hj
        rwa [Real.exp_log (by positivity)] at this
      rw [he] at hlt
      have hs2 : 0 < traceLadder (S j) M - 2 := by linarith
      have h3 : traceLadder (S j) M < (q + 1) ^ 2 / (q ^ 2 + 1) * (traceLadder (S j) M - 2) :=
        (div_lt_iff₀ hs2).mp hlt
      have h4 : (q + 1) ^ 2 / (q ^ 2 + 1) * (traceLadder (S j) M - 2) =
          (q + 1) ^ 2 * (traceLadder (S j) M - 2) / (q ^ 2 + 1) := by ring
      rw [h4, lt_div_iff₀ hq2] at h3
      have hle : (q + 1) ^ 2 / q ≤ traceLadder (S j) M := by
        rw [div_le_iff₀ hq0]
        nlinarith
      exact ratio_pow_le_pole (S j) M hi hpos hq0 hle
  rw [← hexp] at h1
  exact (pow_le_pow_iff_left₀ hx0 (Real.exp_pos _).le hM.ne').mp h1

/-! ## The four periods, and the cubic start on their lattices -/

/-- The periods with time period `N` (direction `0`) and the three spatial periods `m`. -/
def box (N m : ℕ) : Fin 4 → ℕ := Function.update (fun _ => m) 0 N

lemma box_self (m : ℕ) : box m m = fun _ => m := Function.update_eq_self 0 _

/-- **A four-period extension of their partition functions** (construction; plan step T6). `L` is the logarithm
of the Wilson partition function at every box with a cubic spatial torus, and has the positivity of
`TraceDoublingFour` in the four directions. -/
structure CubicExtension (G : YM.Gauge) (β : ℝ) (L : (Fin 4 → ℕ) → ℝ) : Prop where
  agrees : ∀ (m : YM.Lattice.Side) (N : ℕ), 0 < N →
    L (box N m) = Real.log (periodZ (G := G) (n := m) YM.timeAxis β N).re
  positive : TraceDoublingFour.Positivity L

/-- The positivity of an extension follows from the symmetry under permutations of the periods and the time
direction (`CubicClock.positivity_of_time`). -/
theorem cubicExtension_of_time {G : YM.Gauge} {β : ℝ} {L : (Fin 4 → ℕ) → ℝ}
    (hag : ∀ (m : YM.Lattice.Side) (N : ℕ), 0 < N →
      L (box N m) = Real.log (periodZ (G := G) (n := m) YM.timeAxis β N).re)
    (hs : PeriodSymmetric L) (ht : TimePositive L 0) : CubicExtension G β L :=
  ⟨hag, positivity_of_time hs ht⟩

/-- The time defect of an extension at a cube is the time defect of their partition functions at time period
equal to the side. -/
lemma D_cube {G : YM.Gauge} {β : ℝ} {L : (Fin 4 → ℕ) → ℝ} (h : CubicExtension G β L) (m : YM.Lattice.Side) :
    TraceDoublingFour.D L 0 (fun _ => (m : ℕ)) =
      SliceDoubling.defect (G := G) (n := m) YM.timeAxis β (m : ℕ) := by
  have h1 := h.agrees m (m : ℕ) m.pos
  have h2 := h.agrees m (2 * (m : ℕ)) (Nat.mul_pos two_pos m.pos)
  rw [box_self] at h1
  unfold SliceDoubling.defect
  show 2 * L (fun _ => (m : ℕ)) - L (box (2 * (m : ℕ)) m) = _
  rw [h1, h2]

/-- **The cubic start on the submission's own lattices**: `16 log Z(n) − log Z(2n) ≤ 4⁻⁷`, `Z(n)` the Wilson
partition function of their torus of side `n`. Two partition functions. -/
def WilsonCubicStart (G : YM.Gauge) (β : ℝ) (n : YM.Lattice.Side) : Prop :=
  16 * Real.log (YM.Wilson.partition G n β) - Real.log (YM.Wilson.partition G (2 * n) β) ≤ (1 / 4 : ℝ) ^ 7

/-- For an extension, the cubic start is the inequality between their two partition functions. -/
theorem cubicStart_iff_wilson {G : YM.Gauge} {β : ℝ} {L : (Fin 4 → ℕ) → ℝ} (h : CubicExtension G β L)
    (n : YM.Lattice.Side) : CubicStart L (n : ℕ) ↔ WilsonCubicStart G β n := by
  have h1 := h.agrees n (n : ℕ) n.pos
  have h2 := h.agrees (2 * n) ((2 * n : YM.Lattice.Side) : ℕ) (2 * n).pos
  rw [box_self, periodZ_side, Complex.ofReal_re] at h1 h2
  have hΔ : TraceDoublingFour.Δ L (fun _ => (n : ℕ)) =
      16 * Real.log (YM.Wilson.partition G n β) - Real.log (YM.Wilson.partition G (2 * n) β) := by
    rw [TraceDoublingFour.delta_eq]
    have e : (fun _ : Fin 4 => 2 * (n : ℕ)) = fun _ => ((2 * n : YM.Lattice.Side) : ℕ) := by
      funext j
      simp
    show 2 ^ Fintype.card (Fin 4) * L (fun _ => (n : ℕ)) - L (fun _ : Fin 4 => 2 * (n : ℕ)) = _
    rw [e, h1, h2, Fintype.card_fin]
    norm_num
  unfold CubicStart WilsonCubicStart
  rw [hΔ, Fintype.card_fin]

/-! ## From the cubic start to the ratio at every larger cube -/

/-- **The torus at its own time period.** From a cubic start at side `n₀`, the time defect of their partition
functions at time period equal to the side is at most `4⁻⁵ (1/16)^{2ᵏ}` at the side `2ᵏn₀`. -/
theorem defect_own_period_le {G : YM.Gauge} {β : ℝ} {L : (Fin 4 → ℕ) → ℝ} (hL : CubicExtension G β L)
    {n₀ k : ℕ} {n : YM.Lattice.Side} (hn : (n : ℕ) = 2 ^ k * n₀) (h0 : CubicStart L n₀) :
    SliceDoubling.defect (G := G) (n := n) YM.timeAxis β (n : ℕ) ≤
      (1 / 4 : ℝ) ^ 5 * (1 / 16 : ℝ) ^ (2 ^ k) := by
  have hclock := clock_of_positivity hL.positive h0 k (0 : Fin 4)
  rw [← hn, D_cube hL n, Fintype.card_fin] at hclock
  have e : (4 + 1 : ℕ) = 5 := rfl
  rw [e] at hclock
  exact hclock

/-- **The ratio at the cube of side `2ᵏn₀` from a cubic start at side `n₀`.** The bound that
`TimeDefectRoute.sliceRatio_of_timeDefect` takes from inputs (a) and (b) comes here from the extension and the
cubic start (`CubicClock.clock_of_positivity`). -/
theorem sliceRatio_of_cubicStart {G : YM.Gauge} {β : ℝ} (hβ : 0 ≤ β) {L : (Fin 4 → ℕ) → ℝ}
    (hL : CubicExtension G β L) {n₀ k : ℕ} (hn₀ : 0 < n₀) {n : YM.Lattice.Side}
    (hn : (n : ℕ) = 2 ^ k * n₀) (h0 : CubicStart L n₀) :
    SliceRatio G β n (Real.exp (-(Real.log 16 / n₀))) := by
  have hclock := defect_own_period_le hL hn h0
  have hε0 : (0 : ℝ) < (1 / 16 : ℝ) ^ (2 ^ k) := by positivity
  have hε1 : (1 / 16 : ℝ) ^ (2 ^ k) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by positivity)
  have h4 : 4 * SliceDoubling.defect (G := G) (n := n) YM.timeAxis β (n : ℕ) ≤ (1 / 16 : ℝ) ^ (2 ^ k) := by
    have hq : (1 / 4 : ℝ) ^ 5 ≤ 1 / 4 := by norm_num
    have := mul_le_mul_of_nonneg_right hq hε0.le
    linarith
  have hr := sliceRatio_of_defect hβ n.pos hε0 hε1 h4
  have hn₀' : (n₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn₀.ne'
  have e : Real.log ((1 / 16 : ℝ) ^ (2 ^ k)) / ((n : ℕ) : ℝ) = -(Real.log 16 / n₀) := by
    rw [hn, Real.log_pow, one_div, Real.log_inv]
    push_cast
    field_simp
  rwa [e] at hr

/-- **The cubic start along the family (open).** At all large lattices `(N, p)` of the order: a cube of side `n₀`
that reaches the family's side by `k` doublings, of time extent `n₀ a_N` at most `log 16 / Δ` (a cube of fixed
physical size), a four-period extension of the Wilson partition functions at the family's coupling, and the cubic
start at that cube. -/
def FamilyCubicStart : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∀ C : YM.Family g.core, C.Makes →
    ∀ (o : Extraction.Order) (S : Table C.book), Final C o S → ∃ Δ : ℝ, 0 < Δ ∧
      ∀ᶠ x in o.fuse, ∃ (n₀ k : ℕ) (L : (Fin 4 → ℕ) → ℝ), 0 < n₀ ∧
        ((C.side x.1 x.2 : ℕ+) : ℕ) = 2 ^ k * n₀ ∧ -(Real.log 16 / n₀) ≤ -(Δ * C.S.a x.1) ∧
        CubicExtension g.core (C.beta x.1 x.2) L ∧ CubicStart L n₀

/-- **The cubic start along the family gives the gap of the spectra along the family.** -/
theorem familySliceGapInput_of_cubicStart (h : FamilyCubicStart) : FamilySliceGapInput := by
  intro g hg C hm o S F
  obtain ⟨Δ, hΔ, hev⟩ := h g hg C hm o S F
  refine ⟨Δ, hΔ, hev.mono fun x hx => ?_⟩
  obtain ⟨n₀, k, L, hn₀, hn, hrate, hL, h0⟩ := hx
  exact sliceRatio_mono (sliceRatio_of_cubicStart (beta_nonneg hm x.1 x.2) hL hn₀ hn h0)
    (Real.exp_le_exp.mpr hrate)

/-! ## The time defect at the torus's own time period tends to zero -/

lemma inv_sixteen_pow_le (k : ℕ) : (1 / 16 : ℝ) ^ (2 ^ k) ≤ 1 / (2 : ℝ) ^ k := by
  have h1 : ((2 ^ k : ℕ) : ℝ) < 2 ^ (2 ^ k) := by exact_mod_cast Nat.lt_two_pow_self
  have h2 : (2 : ℝ) ^ (2 ^ k) ≤ 16 ^ (2 ^ k) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have h3 : (0 : ℝ) < 2 ^ k := by positivity
  rw [one_div_pow]
  apply one_div_le_one_div_of_le h3
  push_cast at h1
  linarith

/-- Along an order the period of the torus is eventually as large as one likes (`Schedule.period_strict`). -/
lemma eventually_period_ge {G : YM.Gauge} (C : YM.Family G) (o : Extraction.Order) (P : ℕ) :
    ∀ᶠ x in o.fuse, P ≤ ((C.S.period x.2 : ℕ+) : ℕ) := by
  rw [Extraction.Order.fused]
  unfold Extraction.Order.late
  filter_upwards [eventually_ge_atTop P] with k hk
  refine Filter.Eventually.of_forall fun j => ?_
  have h1 : k ≤ o.per k := o.per.monotone.id_le k
  have h2 : o.per k ≤ ((C.S.period (o.per k) : ℕ+) : ℕ) := C.S.period_strict.id_le (o.per k)
  exact hk.trans (h1.trans h2)

/-- **The time defect at the torus's own time period tends to zero along the family.** On the lattice `x` of the
family, with `n` its side: `2 log Z(n) − log Z(2n)` of the Wilson partition functions at time period `n`. Term for
term the open input `FamilyPeriodDefect` of `ChessRoute.lean`, with its `periodDefect` unfolded. -/
def OwnPeriodDefectVanishes : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∀ C : YM.Family g.core, C.Makes →
    ∀ (o : Extraction.Order) (S : Table C.book), Final C o S →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ x in o.fuse,
        SliceDoubling.defect (G := g.core) (n := C.side x.1 x.2) YM.timeAxis (C.beta x.1 x.2)
          (C.side x.1 x.2).val < ε

/-- **The cubic start gives it.** At the lattice `x` the defect is at most `4⁻⁵ (1/16)^{2ᵏ}` with
`2ᵏ ≥ Δ · period / log 16`, hence at most `log 16 / (Δ · period)`, and the period grows along the order. -/
theorem ownPeriodDefectVanishes_of_cubicStart (h : FamilyCubicStart) : OwnPeriodDefectVanishes := by
  intro g hg C hm o S F ε hε
  obtain ⟨Δ, hΔ, hev⟩ := h g hg C hm o S F
  obtain ⟨P₀, hP₀⟩ := exists_nat_gt (Real.log 16 / (Δ * ε))
  filter_upwards [hev, eventually_period_ge C o P₀] with x hx hP
  obtain ⟨n₀, k, L, hn₀, hn, hrate, hL, h0⟩ := hx
  have hdef := defect_own_period_le hL hn h0
  have hden : (0 : ℝ) < ((C.S.denominator x.1 : ℕ+) : ℕ) := by exact_mod_cast (C.S.denominator x.1).pos
  have hper : (0 : ℝ) < ((C.S.period x.2 : ℕ+) : ℕ) := by exact_mod_cast (C.S.period x.2).pos
  have hn₀' : (0 : ℝ) < n₀ := by exact_mod_cast hn₀
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  have hside : ((C.side x.1 x.2 : ℕ+) : ℕ) =
      ((C.S.period x.2 : ℕ+) : ℕ) * ((C.S.denominator x.1 : ℕ+) : ℕ) := by
    show ((C.S.period x.2 * C.S.denominator x.1 : ℕ+) : ℕ) = _
    exact PNat.mul_coe _ _
  have hsideR : (2 : ℝ) ^ k * n₀ =
      (((C.S.period x.2 : ℕ+) : ℕ) : ℝ) * (((C.S.denominator x.1 : ℕ+) : ℕ) : ℝ) := by
    have := congrArg (Nat.cast : ℕ → ℝ) (hn.symm.trans hside)
    push_cast at this
    exact this
  have ha : C.S.a x.1 = (((C.S.denominator x.1 : ℕ+) : ℕ) : ℝ)⁻¹ := rfl
  have h1 : Δ * n₀ ≤ Real.log 16 * (((C.S.denominator x.1 : ℕ+) : ℕ) : ℝ) := by
    have h' := neg_le_neg_iff.mp hrate
    rw [ha, ← div_eq_mul_inv, div_le_div_iff₀ hden hn₀'] at h'
    exact h'
  have h2 : Δ * (((C.S.period x.2 : ℕ+) : ℕ) : ℝ) ≤ Real.log 16 * 2 ^ k := by
    refine le_of_mul_le_mul_right ?_ hden
    calc Δ * (((C.S.period x.2 : ℕ+) : ℕ) : ℝ) * (((C.S.denominator x.1 : ℕ+) : ℕ) : ℝ)
        = 2 ^ k * (Δ * n₀) := by rw [mul_assoc, ← hsideR]; ring
      _ ≤ 2 ^ k * (Real.log 16 * (((C.S.denominator x.1 : ℕ+) : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 h2k.le
      _ = Real.log 16 * 2 ^ k * (((C.S.denominator x.1 : ℕ+) : ℕ) : ℝ) := by ring
  have hΔP : 0 < Δ * (((C.S.period x.2 : ℕ+) : ℕ) : ℝ) := mul_pos hΔ hper
  have hPR : (P₀ : ℝ) ≤ (((C.S.period x.2 : ℕ+) : ℕ) : ℝ) := by exact_mod_cast hP
  calc SliceDoubling.defect (G := g.core) (n := C.side x.1 x.2) YM.timeAxis (C.beta x.1 x.2)
        (C.side x.1 x.2).val
      ≤ (1 / 4 : ℝ) ^ 5 * (1 / 16 : ℝ) ^ (2 ^ k) := hdef
    _ ≤ (1 / 16 : ℝ) ^ (2 ^ k) := mul_le_of_le_one_left (by positivity) (by norm_num)
    _ ≤ 1 / (2 : ℝ) ^ k := inv_sixteen_pow_le k
    _ ≤ Real.log 16 / (Δ * (((C.S.period x.2 : ℕ+) : ℕ) : ℝ)) := by
        rw [div_le_div_iff₀ h2k hΔP]
        linarith
    _ < ε := by
        rw [div_lt_iff₀ hΔP]
        have h3 : Real.log 16 < P₀ * (Δ * ε) := (div_lt_iff₀ (mul_pos hΔ hε)).mp hP₀
        have h4 : (P₀ : ℝ) * (Δ * ε) ≤ (((C.S.period x.2 : ℕ+) : ℕ) : ℝ) * (Δ * ε) :=
          mul_le_mul_of_nonneg_right hPR (mul_pos hΔ hε).le
        have e : ε * (Δ * (((C.S.period x.2 : ℕ+) : ℕ) : ℝ)) =
            (((C.S.period x.2 : ℕ+) : ℕ) : ℝ) * (Δ * ε) := by ring
        rw [e]
        linarith

end CubicRoute

open CubicRoute TimeDefectRoute

/-- **The terminal from the cubic start along the family and T7.** -/
theorem jointExistenceWithGap_of_cubicStart (hA : FamilyCubicStart) (hB : SliceTransferBridge) :
    JointExistenceWithGap :=
  jointExistenceWithGap_of_sliceGap (familySliceGapInput_of_cubicStart hA) hB

/-- **The terminal from the cubic start along the family and T7c.** -/
theorem jointExistenceWithGap_of_cubicStart_thermal (hA : FamilyCubicStart) (hC : ThermalVanishes) :
    JointExistenceWithGap :=
  jointExistenceWithGap_of_cubicStart hA (sliceTransferBridge_of_thermalVanishes hC)

/-- **The terminal from the cubic start and the defect at the remaining period.** -/
theorem jointExistenceWithGap_of_cubicStart_byDefect (hA : FamilyCubicStart) (hC : ThermalByDefect) :
    JointExistenceWithGap :=
  jointExistenceWithGap_of_cubicStart_thermal hA (thermalVanishes_of_byDefect hC)

end YangMills

#print axioms YangMills.CubicRoute.sliceRatio_of_defect
#print axioms YangMills.CubicRoute.sliceRatio_of_pole
#print axioms YangMills.CubicRoute.cubicStart_iff_wilson
#print axioms YangMills.CubicRoute.sliceRatio_of_cubicStart
#print axioms YangMills.CubicRoute.familySliceGapInput_of_cubicStart
#print axioms YangMills.CubicRoute.defect_own_period_le
#print axioms YangMills.CubicRoute.ownPeriodDefectVanishes_of_cubicStart
#print axioms YangMills.jointExistenceWithGap_of_cubicStart
#print axioms YangMills.jointExistenceWithGap_of_cubicStart_thermal
#print axioms YangMills.jointExistenceWithGap_of_cubicStart_byDefect
