import YMGap.VitaliDoor
import YMGap.DoorWiring

/-!
# R10 along their trajectory: compress level by level with their own blocks and couplings (2026-11-23)

Tom, 2026-11-23: "okay so keep attack the ym proof", "we have lee yang arleady", "so fix it".

## What was wrong with R10's descent

Their lattices have side `side(m, p) = period(p) · ∏_{k<m} block(k)` (`YM.Schedule.side`), with every block odd and at
least `3`. Along an order whose periods are four times an odd number, `side = 2ʲ m` forces `j ≤ 2`
(`two_pow_dvd_side`; the same fact as `CubicChess.quarter_le_of_dyadic`). So `CompressionDoor.DescentAt` (and
`DescentQAt` at `q = 2`) asks the coupling to fall from the family's coupling to the base within two doublings. For a
blocked coupling `R` that moves like a renormalisation group, it cannot. A fixed prime `q` fails the same way unless the
blocks are powers of `q`, and the schedule is theirs, not ours. The descent has to go through their own blocks.

## The fix

Their renormalisation group already runs along the blocks: at cutoff `N` and period `p`, the level-`m` couplings
`β N p m` (`YM.RG.History.β`) step by the one-loop amount `slopeConstant · log block(m)` up to a drift (`Transfer`), and
**level `0` is pinned at their reference coupling: `β N p 0 = bar`** (`Selected.reaches`, part of `C.Makes`). The
lattice at level `0` has side `period(p)` (`side_zero`). So the descent needs no hypothesis.

* **`TrajectoryCompressionAt g C a`** (open): along every family of `g`, beyond some period, at every level
  `m < N`, the own-period defect of the Wilson theory at the level-`(m+1)` coupling on the level-`(m+1)` torus is at
  most the one at level `m`, up to `C φ^{−a·side(m)}`: one block of their schedule at their running coupling does
  not raise the defect.
* **`trajectory_iterate`**: the defect at the cutoff is at most the defect at `bar` on the torus of side `period(p)`,
  plus the corrections.
* **`corr_sum_side_le`**: the corrections along the levels add up to at most `C φ^{−a·period}/(1 − φ^{−a})`, because the
  sides grow at least by one per level (`period_add_le_side`).
* **`periodRateAt_of_trajectory`**: with a base at `bar` (`VitaliDoor.BaseRateAt g bar`: the Wilson theory at the one
  coupling `bar` has a defect decaying in the side), the own-period rate along every family. The door to the terminal
  for connected groups: `jointExistenceWithGapConnected_of_trajectory` (`FamilyTrajectory`), and with the base from
  the strip, `jointExistenceWithGapConnected_of_trajectoryStrip` (`FamilyTrajectoryStrip`).

* **No rate is needed for S5** (`DoorWiring`: the connected terminal is S5, the defect tending to zero, plus a gap).
  **`periodDefectAt_of_trajectoryLocal`**: the trajectory and the Vitali door at `bar` (`VitaliDoor.LocalBoundAt`,
  locally bounded ratios on a region round the flip's segment and `bar`) give S5 with no strip bound, no three lines
  and no rate. Doors: `jointExistenceWithGapConnected_of_trajectoryLocal_sliceGap` (line A) and
  `jointExistenceWithGapConnected_of_trajectoryLocal_cubeGap` (the cube route); `familyTrajectoryLocal_of_strip`.

## What is open, and what it now says

* `TrajectoryCompressionAt`: blocking by their block at their running coupling does not raise the own-period defect.
  If the defect is a decreasing function of the physical size of the torus, this is "their couplings run no slower
  than the lattice's": at two loops the physical size grows a little along their trajectory, which is the right
  direction. Open.
* The base at the single coupling `bar` (above `6.5·10⁵`): the Wilson theory at one fixed coupling has a decaying
  own-period defect on large tori. This is confinement at one coupling, with no continuum limit in it; through the
  strip (`VitaliDoor.baseRateAt_of_stripBound`) it is the absence of partition-function zeros near `[0, bar]`.
* What this removes: the descent. It was a hypothesis (`DescentAt`, `DescentQAt`) and it is now their theorem.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.TrajectoryDoor

open MeasureTheory Filter
open YM YM.Lattice YangMills.CompressionDoor YangMills.ConnectedStart YangMills.VitaliDoor

variable {g : GaugeGroup}

/-! ## 1. Why the fixed-scale descent fails on their lattices -/

/-- **On a period four times odd, the side has exactly two factors of two**: `2ʲ ∣ side` forces `j ≤ 2`. -/
theorem two_pow_dvd_side (S : YM.Schedule) (m p : ℕ) {q : ℕ} (hq : (S.period p).val = 4 * q) (hodd : Odd q)
    {j : ℕ} (hj : 2 ^ j ∣ (S.side m p).val) : j ≤ 2 := by
  have hside : (S.side m p).val = 4 * (q * (S.denominator m).val) := by
    show ((S.period p * S.denominator m : ℕ+) : ℕ) = _
    rw [PNat.mul_coe, hq]; ring
  obtain ⟨t, ht⟩ := hodd.mul (S.den_odd m)
  by_contra h
  push Not at h
  have h8 : 2 ^ 3 ∣ 2 ^ j := pow_dvd_pow 2 h
  have h8' : 8 ∣ 4 * (q * (S.denominator m).val) := by rw [← hside]; exact (by simpa using h8.trans hj)
  rw [ht] at h8'
  omega

/-! ## 2. The sides along the levels -/

lemma side_succ (S : YM.Schedule) (m p : ℕ) : S.side (m + 1) p = S.side m p * S.block m := by
  show S.period p * S.denominator (m + 1) = S.period p * S.denominator m * S.block m
  rw [mul_assoc]; rfl

lemma side_zero (S : YM.Schedule) (p : ℕ) : S.side 0 p = S.period p := by
  show S.period p * S.denominator 0 = S.period p
  rw [S.den_zero, mul_one]

/-- The sides grow at least by one per level. -/
lemma period_add_le_side (S : YM.Schedule) (m p : ℕ) : (S.period p).val + m ≤ (S.side m p).val := by
  induction m with
  | zero => rw [side_zero]; simp
  | succ m ih =>
    rw [side_succ, PNat.mul_coe]
    have h3 := S.block_large m
    have hpos := (S.side m p).pos
    nlinarith

/-! ## 3. The compression along their trajectory -/

/-- **One level of their schedule at their running coupling** (open): at every family of `g` at kernel penalty one,
beyond some period `P₁`, at every cutoff `N`, period `p` and level `m < N`, the own-period defect at the
level-`(m+1)` coupling on the level-`(m+1)` torus is at most the one at level `m`, up to `C φ^{−a · side(m)}`. -/
def TrajectoryCompressionAt (g : GaugeGroup) (Cv a : ℝ) : Prop :=
  ∀ C : YM.Family g.core, C.Makes → C.path.levels.clock.kernel.penalty = 1 → ∃ P₁ : ℕ,
    ∀ N p m : ℕ, P₁ ≤ (C.S.period p).val → m < N →
      P g (C.path.β N p (m + 1)) (C.S.side (m + 1) p) ≤
        P g (C.path.β N p m) (C.S.side m p) + corr Cv a (C.S.side m p)

/-- **Down the levels to `0`**: the defect at level `k` is at most the defect at level `0` plus the corrections. -/
theorem trajectory_iterate {Cv a : ℝ} (hT : TrajectoryCompressionAt g Cv a) (C : YM.Family g.core) (hm : C.Makes)
    (hpen : C.path.levels.clock.kernel.penalty = 1) :
    ∃ P₁ : ℕ, ∀ N p : ℕ, P₁ ≤ (C.S.period p).val → ∀ k : ℕ, k ≤ N → P g (C.path.β N p k) (C.S.side k p) ≤
      P g (C.path.β N p 0) (C.S.side 0 p) + ∑ m ∈ Finset.range k, corr Cv a (C.S.side m p) := by
  obtain ⟨P₁, hP₁⟩ := hT C hm hpen
  refine ⟨P₁, fun N p hp k => ?_⟩
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    rw [Finset.sum_range_succ]
    have h1 := hP₁ N p k hp (by omega)
    have h2 := ih (by omega)
    linarith

/-- **At the cutoff, through their pinned level `0`**: `P_{β_N}(side N p) ≤ P_{bar}(period p) + Σ corrections`. -/
theorem defect_le_bar {Cv a : ℝ} (hT : TrajectoryCompressionAt g Cv a) (C : YM.Family g.core) (hm : C.Makes)
    (hpen : C.path.levels.clock.kernel.penalty = 1) :
    ∃ P₁ : ℕ, ∀ N p : ℕ, P₁ ≤ (C.S.period p).val → P g (C.beta N p) (C.side N p) ≤
      P g C.path.levels.clock.bar (C.S.period p) + ∑ m ∈ Finset.range N, corr Cv a (C.S.side m p) := by
  obtain ⟨P₁, h⟩ := trajectory_iterate hT C hm hpen
  refine ⟨P₁, fun N p hp => ?_⟩
  have h' := h N p hp N le_rfl
  rw [hm.wilson.reaches N p, side_zero] at h'
  exact h'

/-- **The corrections along the levels**: at most `C φ^{−a·period}/(1 − φ^{−a})`. -/
theorem corr_sum_side_le (S : YM.Schedule) {Cv a : ℝ} (hCv : 0 ≤ Cv) (ha : 0 < a) (N p : ℕ) :
    ∑ m ∈ Finset.range N, corr Cv a (S.side m p) ≤
      Cv * Real.exp (-(a * Real.log Real.goldenRatio * (S.period p).val)) /
        (1 - Real.exp (-(a * Real.log Real.goldenRatio))) := by
  set s := a * Real.log Real.goldenRatio with hs
  have hs0 : 0 < s := mul_pos ha (Real.log_pos Real.one_lt_goldenRatio)
  set ρ := Real.exp (-s) with hρ
  have hρ0 : 0 ≤ ρ := (Real.exp_pos _).le
  have hρ1 : ρ < 1 := by
    have := Real.exp_lt_exp.mpr (show -s < 0 by linarith)
    rwa [Real.exp_zero] at this
  have hcorr : ∀ k : Side, corr Cv a k = Cv * Real.exp (-(s * (k : ℕ))) := by
    intro k
    unfold corr
    rw [Real.rpow_def_of_pos Real.goldenRatio_pos, hs]
    congr 2
    ring
  have hterm : ∀ m : ℕ, corr Cv a (S.side m p) ≤ Cv * Real.exp (-(s * (S.period p).val)) * ρ ^ m := by
    intro m
    have h1 : ((S.period p).val : ℝ) + m ≤ (S.side m p).val := by exact_mod_cast period_add_le_side S m p
    have e : Cv * Real.exp (-(s * (S.period p).val)) * ρ ^ m =
        Cv * Real.exp (-(s * (S.period p).val) + -(s * m)) := by
      rw [hρ, ← Real.exp_nat_mul, Real.exp_add, show (m : ℝ) * -s = -(s * m) by ring]; ring
    calc corr Cv a (S.side m p) = Cv * Real.exp (-(s * (S.side m p : ℕ))) := hcorr _
      _ ≤ Cv * Real.exp (-(s * (S.period p).val) + -(s * m)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hCv
      _ = Cv * Real.exp (-(s * (S.period p).val)) * ρ ^ m := e.symm
  have hgeom : ∑ m ∈ Finset.range N, ρ ^ m ≤ (1 - ρ)⁻¹ :=
    Summable.sum_le_tsum _ (fun _ _ => pow_nonneg hρ0 _) (summable_geometric_of_lt_one hρ0 hρ1) |>.trans
      (tsum_geometric_of_lt_one hρ0 hρ1).le
  calc ∑ m ∈ Finset.range N, corr Cv a (S.side m p)
      ≤ ∑ m ∈ Finset.range N, Cv * Real.exp (-(s * (S.period p).val)) * ρ ^ m := Finset.sum_le_sum fun m _ => hterm m
    _ = Cv * Real.exp (-(s * (S.period p).val)) * ∑ m ∈ Finset.range N, ρ ^ m := by rw [Finset.mul_sum]
    _ ≤ Cv * Real.exp (-(s * (S.period p).val)) * (1 - ρ)⁻¹ :=
        mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = Cv * Real.exp (-(s * (S.period p).val)) / (1 - ρ) := by rw [div_eq_mul_inv]

/-! ## 4. The door -/

/-- **R10 along their trajectory, at one group**: the compression along their levels and a base at their reference
coupling give the own-period defect with a rate along every family. No descent is assumed: it is theirs. -/
theorem periodRateAt_of_trajectory {Cv a : ℝ} (hCv : 0 ≤ Cv) (ha : 0 < a) (hT : TrajectoryCompressionAt g Cv a)
    (hbase : ∀ C : YM.Family g.core, C.Makes → BaseRateAt g C.path.levels.clock.bar) :
    PeriodRateConnected.PeriodRateAt g := by
  intro C hm hpen o S F
  obtain ⟨K, r, hK, hr, N₀, hb⟩ := hbase C hm
  set s := a * Real.log Real.goldenRatio with hs
  have hs0 : 0 < s := mul_pos ha (Real.log_pos Real.one_lt_goldenRatio)
  set ρ := Real.exp (-s) with hρ
  have hρ1 : ρ < 1 := by
    have := Real.exp_lt_exp.mpr (show -s < 0 by linarith)
    rwa [Real.exp_zero] at this
  set r' := min r s with hr'
  have hr'0 : 0 < r' := lt_min hr hs0
  set K' := K + Cv / (1 - ρ) with hK'
  have hK'0 : 0 < K' := by
    have : 0 ≤ Cv / (1 - ρ) := div_nonneg hCv (by linarith)
    linarith
  obtain ⟨P₁, hdef⟩ := defect_le_bar hT C hm hpen
  obtain ⟨P₀, hP₀⟩ := exists_nat_gt (max (max (2 * Real.log K' / r') (N₀ : ℝ)) (P₁ : ℝ))
  refine ⟨r' / 2, by positivity, ?_⟩
  filter_upwards [YangMills.eventually_period_ge C o P₀] with x hper
  set Pp : ℝ := (((C.S.period x.2 : ℕ+) : ℕ) : ℝ) with hPp
  have hper' : (P₀ : ℝ) ≤ Pp := by rw [hPp]; exact_mod_cast hper
  have hbar : 0 ≤ C.path.levels.clock.bar := C.path.levels.clock.bar_pos.le
  have hP₁ : P₁ ≤ (C.S.period x.2).val := by
    have h1 : (P₁ : ℝ) < P₀ := lt_of_le_of_lt (le_max_right _ _) hP₀
    have h2 : (P₁ : ℝ) ≤ Pp := by linarith
    rw [hPp] at h2
    exact_mod_cast h2
  have hN₀ : N₀ ≤ (C.S.period x.2).val := by
    have h1 : (N₀ : ℝ) < P₀ := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hP₀
    have h2 : (N₀ : ℝ) ≤ Pp := by linarith
    rw [hPp] at h2
    exact_mod_cast h2
  have hP1 : periodDefect C x = P g (C.beta x.1 x.2) (C.side x.1 x.2) := rfl
  have hP2 := hdef x.1 x.2 hP₁
  have hP3 := hb _ hbar le_rfl (C.S.period x.2) hN₀
  have hP4 := corr_sum_side_le C.S hCv ha x.1 x.2
  rw [← hs] at hP4
  rw [← hρ] at hP4
  have hA : Real.exp (-(r * Pp)) ≤ Real.exp (-(r' * Pp)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left r s) (by positivity)))
  have hB : Real.exp (-(s * Pp)) ≤ Real.exp (-(r' * Pp)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right r s) (by positivity)))
  have hE : K' * Real.exp (-(r' * Pp)) ≤ Real.exp (-(r' / 2 * Pp)) := by
    have hlogK : Real.log K' ≤ r' / 2 * Pp := by
      have h1 := (div_lt_iff₀ hr'0).mp
        (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hP₀)
      have := mul_le_mul_of_nonneg_right hper' hr'0.le
      linarith
    calc K' * Real.exp (-(r' * Pp)) = Real.exp (Real.log K' + -(r' * Pp)) := by
          rw [Real.exp_add, Real.exp_log hK'0]
      _ ≤ Real.exp (-(r' / 2 * Pp)) := Real.exp_le_exp.mpr (by linarith)
  have h1ρ : 0 < 1 - ρ := by linarith
  rw [hP1]
  calc P g (C.beta x.1 x.2) (C.side x.1 x.2)
      ≤ P g C.path.levels.clock.bar (C.S.period x.2) +
          ∑ m ∈ Finset.range x.1, corr Cv a (C.S.side m x.2) := hP2
    _ ≤ K * Real.exp (-(r * Pp)) + Cv * Real.exp (-(s * Pp)) / (1 - ρ) := add_le_add hP3 hP4
    _ ≤ K * Real.exp (-(r' * Pp)) + Cv * Real.exp (-(r' * Pp)) / (1 - ρ) := by
        gcongr
    _ = K' * Real.exp (-(r' * Pp)) := by rw [hK']; field_simp
    _ ≤ Real.exp (-(r' / 2 * Pp)) := hE

/-- **The terminal at one group, through their trajectory.** -/
theorem jointExistenceWithGapAt_of_trajectory (hg : g.IsSimple) {Cv a : ℝ} (hCv : 0 ≤ Cv) (ha : 0 < a)
    (hT : TrajectoryCompressionAt g Cv a)
    (hbase : ∀ C : YM.Family g.core, C.Makes → BaseRateAt g C.path.levels.clock.bar) :
    JointExistenceWithGapAt g :=
  PeriodRateConnected.jointExistenceWithGapAt_of_periodRateAt g hg (periodRateAt_of_trajectory hCv ha hT hbase)

/-- **The compression along their trajectory and a base at their reference coupling, at every simple connected
group** (open). -/
def FamilyTrajectory : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ConnectedGroup g →
    ∃ Cv a : ℝ, 0 ≤ Cv ∧ 0 < a ∧ TrajectoryCompressionAt g Cv a ∧
      ∀ C : YM.Family g.core, C.Makes → BaseRateAt g C.path.levels.clock.bar

theorem familyPeriodRateConnected_of_trajectory (h : FamilyTrajectory) :
    PeriodRateConnected.FamilyPeriodRateConnected := by
  intro g hg hc
  obtain ⟨Cv, a, hCv, ha, hT, hb⟩ := h g hg hc
  exact periodRateAt_of_trajectory hCv ha hT hb

/-- **The trajectory door: the terminal at every simple connected group.** -/
theorem jointExistenceWithGapConnected_of_trajectory (h : FamilyTrajectory) : JointExistenceWithGapConnected :=
  PeriodRateConnected.jointExistenceWithGapConnected_of_periodRate (familyPeriodRateConnected_of_trajectory h)

/-- **The same with the base from the strip** (open): the compression along their trajectory, and at every family's
reference coupling a strip round `[0, bar]` without partition-function zeros. -/
def FamilyTrajectoryStrip : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ConnectedGroup g →
    ∃ Cv a : ℝ, 0 ≤ Cv ∧ 0 < a ∧ TrajectoryCompressionAt g Cv a ∧
      ∀ C : YM.Family g.core, C.Makes → ∃ h : ℝ, 0 < h ∧ StripBoundAt g C.path.levels.clock.bar h

theorem familyTrajectory_of_strip (h : FamilyTrajectoryStrip) : FamilyTrajectory := by
  intro g hg hc
  obtain ⟨Cv, a, hCv, ha, hT, hS⟩ := h g hg hc
  refine ⟨Cv, a, hCv, ha, hT, fun C hm => ?_⟩
  obtain ⟨w, hw, hSw⟩ := hS C hm
  exact baseRateAt_of_stripBound hw hSw

theorem jointExistenceWithGapConnected_of_trajectoryStrip (h : FamilyTrajectoryStrip) :
    JointExistenceWithGapConnected :=
  jointExistenceWithGapConnected_of_trajectory (familyTrajectory_of_strip h)

/-! ## 5. The vanishing defect needs no rate: Vitali at their reference coupling

`DoorWiring` splits the connected terminal into S5, the own-period defect tending to zero with no rate
(`DoorWiring.PeriodDefectAt`), and a gap (of the transfer spectra for line A, on the cube-fixed block for the cube
route). For S5 the Vitali door is enough as it is: locally bounded ratios round the flip's segment and `bar` give
`P_bar(n) → 0` (`VitaliDoor.tendsto_of_localBound`), and the trajectory takes the cutoff's defect to it. No strip
bound, no three lines, no rate. -/

/-- **The corrections fall below any `ε` once the period is large.** -/
lemma corr_bound_small {Cv a ε : ℝ} (hCv : 0 ≤ Cv) (ha : 0 < a) (hε : 0 < ε) :
    ∃ T : ℕ, ∀ t : ℝ, (T : ℝ) ≤ t →
      Cv * Real.exp (-(a * Real.log Real.goldenRatio * t)) /
        (1 - Real.exp (-(a * Real.log Real.goldenRatio))) < ε := by
  set s := a * Real.log Real.goldenRatio with hs
  have hs0 : 0 < s := mul_pos ha (Real.log_pos Real.one_lt_goldenRatio)
  set ρ := Real.exp (-s) with hρ
  have hρ1 : ρ < 1 := by
    have := Real.exp_lt_exp.mpr (show -s < 0 by linarith)
    rwa [Real.exp_zero] at this
  have h1ρ : 0 < 1 - ρ := by linarith
  set c := (Cv + 1) / (ε * (1 - ρ)) with hc
  have hc0 : 0 < c := by positivity
  obtain ⟨T, hT⟩ := exists_nat_gt (Real.log c / s)
  refine ⟨T, fun t ht => ?_⟩
  have h1 : Real.log c < s * t := by
    have := (div_lt_iff₀ hs0).mp hT
    have := mul_le_mul_of_nonneg_left ht hs0.le
    linarith
  have h2 : Real.exp (-(s * t)) < 1 / c := by
    rw [one_div, ← Real.exp_log hc0, ← Real.exp_neg]
    exact Real.exp_lt_exp.mpr (by linarith)
  have h3 : Cv * Real.exp (-(s * t)) < (Cv + 1) * (1 / c) := by
    have he := (Real.exp_pos (-(s * t))).le
    nlinarith
  have h4 : (Cv + 1) * (1 / c) = ε * (1 - ρ) := by
    rw [hc]; field_simp
  rw [div_lt_iff₀ h1ρ]
  linarith

/-- **S5 at one group from the trajectory and the Vitali door at each family's reference coupling.** -/
theorem periodDefectAt_of_trajectoryLocal {Cv a : ℝ} (hCv : 0 ≤ Cv) (ha : 0 < a)
    (hT : TrajectoryCompressionAt g Cv a)
    (hU : ∀ C : YM.Family g.core, C.Makes →
      ∃ U : Set ℂ, LocalBoundAt g U ∧ ((C.path.levels.clock.bar : ℝ) : ℂ) ∈ U) :
    DoorWiring.PeriodDefectAt g := by
  intro C hm hpen o S F ε hε
  obtain ⟨U, hLU, hbarU⟩ := hU C hm
  have hbar : 0 ≤ C.path.levels.clock.bar := C.path.levels.clock.bar_pos.le
  have hlim := tendsto_of_localBound hLU hbar hbarU
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds (half_pos hε)))
  obtain ⟨P₁, hdef⟩ := defect_le_bar hT C hm hpen
  obtain ⟨T, hTc⟩ := corr_bound_small hCv ha (half_pos hε)
  filter_upwards [YangMills.eventually_period_ge C o (max (max P₁ n₀.val) T)] with x hx
  have hP₁ : P₁ ≤ (C.S.period x.2).val := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hn : n₀ ≤ C.S.period x.2 := by
    have : n₀.val ≤ (C.S.period x.2).val := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
    exact this
  have hTx : (T : ℝ) ≤ ((C.S.period x.2).val : ℝ) := by
    have : T ≤ (C.S.period x.2).val := le_trans (le_max_right _ _) hx
    exact_mod_cast this
  have h1 := hdef x.1 x.2 hP₁
  have h2 := hn₀ _ hn
  have h3 := (corr_sum_side_le C.S hCv ha x.1 x.2).trans (hTc _ hTx).le
  show P g (C.beta x.1 x.2) (C.side x.1 x.2) < ε
  linarith

/-- **The compression along their trajectory and the Vitali door at their reference coupling, for every simple
connected group** (open). -/
def FamilyTrajectoryLocal : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ConnectedGroup g →
    ∃ Cv a : ℝ, 0 ≤ Cv ∧ 0 < a ∧ TrajectoryCompressionAt g Cv a ∧
      ∀ C : YM.Family g.core, C.Makes →
        ∃ U : Set ℂ, LocalBoundAt g U ∧ ((C.path.levels.clock.bar : ℝ) : ℂ) ∈ U

/-- **S5 for connected groups.** -/
theorem periodDefectConnected_of_trajectoryLocal (h : FamilyTrajectoryLocal) :
    DoorWiring.FamilyPeriodDefectConnected := by
  intro g hg hc
  obtain ⟨Cv, a, hCv, ha, hT, hU⟩ := h g hg hc
  exact periodDefectAt_of_trajectoryLocal hCv ha hT hU

/-- **Line A without the rate**: S5 from the trajectory and Vitali, with the gap of the transfer spectra. -/
theorem jointExistenceWithGapConnected_of_trajectoryLocal_sliceGap (h : FamilyTrajectoryLocal)
    (hG : DoorWiring.FamilySliceGapConnected) : JointExistenceWithGapConnected :=
  DoorWiring.jointExistenceWithGapConnected_of_defect_gap (periodDefectConnected_of_trajectoryLocal h) hG

/-- **The cube route**: S5 from the trajectory and Vitali, with the gap on the cube-fixed block. -/
theorem jointExistenceWithGapConnected_of_trajectoryLocal_cubeGap (h : FamilyTrajectoryLocal)
    (hG : DoorWiring.FamilyCubeGapConnected) : JointExistenceWithGapConnected :=
  DoorWiring.jointExistenceWithGapConnected_of_defect_cubeGap (periodDefectConnected_of_trajectoryLocal h) hG

/-- Their reference coupling is above `1`: `1 < hatBeta 0 = bar` (`Fits.delayed`). -/
lemma one_lt_bar (C : YM.Family g.core) : 1 < C.path.levels.clock.bar := by
  have h := C.path.levels.fits.delayed 0
  have e : C.path.levels.clock.hatBeta 0 = C.path.levels.clock.bar := by
    simp [YM.RG.Calendar.hatBeta, YM.Schedule.scale, YM.Schedule.a]
  rwa [e] at h

/-- **The strip version gives the local one** (the strip is a region round `[0, bar]`). -/
theorem familyTrajectoryLocal_of_strip (h : FamilyTrajectoryStrip) : FamilyTrajectoryLocal := by
  intro g hg hc
  obtain ⟨Cv, a, hCv, ha, hT, hS⟩ := h g hg hc
  refine ⟨Cv, a, hCv, ha, hT, fun C hm => ?_⟩
  obtain ⟨w, hw, hSw⟩ := hS C hm
  have hb := one_lt_bar (g := g) C
  refine ⟨strip C.path.levels.clock.bar w, localBoundAt_of_stripBound (by linarith) hw hSw, ?_⟩
  refine ⟨?_, ?_, ?_⟩ <;> simp <;> linarith

end YangMills.TrajectoryDoor
