import YMGap.DoorWiring
import YMGap.TrajectoryDoor

/-!
# The half-period door: a gap of the spectra and a bound at half the own period give the rate (2026-11-23)

Tom, 2026-11-23: "the 0.5 is the imaginary time. time is complex", then "Half-period door".

## Why half the period

On the time transfer spectra of the torus of spatial side `n`, write `x_i = λ_i/λ_top` and let
`E(N) = Σ_{i ≠ top} x_i^N` be the share of the excited states at time period `N`. Then
`Z(N) = λ_top^N (1 + E(N))`, and the time defect is `P(N) = 2 log(1 + E(N)) − log(1 + E(2N))`.

* `P(2m) ≤ 2 E(2m)`: the doubled torus is at least its vacuum.
* `E(2m) ≤ r^m E(m)` when every `x_i ≤ r` (`i ≠ top`): each excited term loses a factor `x_i^m ≤ r^m` from the half
  period to the full one.
* `E(m) ≤ e^{P(m)} − 1`, since `E(2m) ≤ E(m)`.

So **`P(2m) ≤ 2 r^m (e^{P(m)} − 1)`** (`Spectrum.p_two_mul_le`). In words: the defect at the own period is the
defect at half the period times `r^{n/2}`, where `r` is the ratio of the spectra. A bound at half the period is
enough: the number of excited states, which grows with the spatial volume and is why a gap and a vanishing defect do
not give a rate (`DoorWiring`), is paid once at the half period.

## What is here

* `Spectrum.p_two_mul_le`, on finite spectra.
* **`defect_two_mul_le_of_sliceRatio`**: the same for the Wilson partition functions, from `SliceRatio` through the
  spectra that approximate them (`SliceGaussLaw.slice_spectrum`).
* `halfDefect C x`: the time defect at half the own period, `2 log Z(n; n/2) − log Z(n; n)` on the lattice `x` of
  the family. Their sides are divisible by four (`YM.Schedule.side_four`), so the half period is a period.
* **`HalfPeriodBoundAt g`** (open): along every family, the half-period defect stays bounded. No decay is asked.
* **`periodRateAt_of_sliceGap_half`**: the gap of the spectra (`DoorWiring.SliceGapAt`) and the half-period bound give
  the own-period rate `periodDefect ≤ e^{−(Δ/4)·period}`, because `r^{n/2} = e^{−Δ a n/2} = e^{−Δ·period/2}`.
* Doors: `jointExistenceWithGapAt_of_sliceGap_half`, `jointExistenceWithGapConnected_of_sliceGap_half`
  (`FamilyHalfPeriodBoundConnected` with `DoorWiring.FamilySliceGapConnected`).

* **Down their trajectory** (Tom: "Yes, carry it"): `HalfTrajectoryCompressionAt` (open; one block at their
  running coupling does not raise the half-period defect) and `HalfBaseAt g bar` (open; at the one coupling `bar`
  the half-period defect stays bounded on large tori) give the bound (`halfPeriodBoundAt_of_trajectory`), with no
  descent hypothesis. Doors: `periodRateAt_of_sliceGap_halfTrajectory`,
  `jointExistenceWithGapConnected_of_sliceGap_halfTrajectory` (`FamilyHalfTrajectory`).

## What it changes, and what it does not

Line A's pair was S5 (the defect tends to zero) and the gap. Here the pair is a **bound** at half the period and the
gap, and it gives the rate, which gives both. The gap of the spectra is still open: it is the mass gap at the
lattice, with the right units along the family.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.HalfPeriodDoor

open MeasureTheory Filter
open scoped Topology
open YM YM.Lattice YangMills.TraceConcentration YangMills.TimeDefectRoute YangMills.ChessRoute
open YangMills.ConnectedStart YangMills.PeriodRateConnected

/-! ## 1. On a finite spectrum -/

namespace Spectrum

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (S : TraceConcentration.Spectrum ι)

/-- The share of the excited states at time period `N`. -/
def E (N : ℕ) : ℝ := ∑ i ∈ Finset.univ.erase S.top, (S.lam i / S.lam S.top) ^ N

lemma E_nonneg (N : ℕ) : 0 ≤ E S N :=
  Finset.sum_nonneg fun i _ => pow_nonneg (div_nonneg (S.nonneg i) S.top_pos.le) N

lemma ratio_le_one (i : ι) : S.lam i / S.lam S.top ≤ 1 := (div_le_one S.top_pos).mpr (S.le_top i)

lemma Z_eq (N : ℕ) : S.Z N = S.lam S.top ^ N * (1 + E S N) := by
  unfold TraceConcentration.Spectrum.Z E
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ S.top), mul_add, mul_one, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero _ S.top_pos.ne')]

lemma Z_pos (N : ℕ) : 0 < S.Z N := by
  rw [Z_eq]; have := E_nonneg S N; exact mul_pos (pow_pos S.top_pos _) (by linarith)

/-- The defect in the excited shares: `p(N) = 2 log(1 + E N) − log(1 + E (2N))`. -/
lemma p_eq (N : ℕ) : S.p N = 2 * Real.log (1 + E S N) - Real.log (1 + E S (2 * N)) := by
  have h1 := E_nonneg S N
  have h2 := E_nonneg S (2 * N)
  have ht := S.top_pos
  unfold TraceConcentration.Spectrum.p
  rw [Z_eq, Z_eq, Real.log_mul (pow_ne_zero _ ht.ne') (by linarith), Real.log_mul (pow_ne_zero _ ht.ne') (by linarith),
    Real.log_pow, Real.log_pow]
  push_cast
  ring

/-- Doubling the period lowers every excited term. -/
lemma E_two_mul_le (m : ℕ) : E S (2 * m) ≤ E S m := by
  unfold E
  refine Finset.sum_le_sum fun i _ => ?_
  have hx0 : 0 ≤ S.lam i / S.lam S.top := div_nonneg (S.nonneg i) S.top_pos.le
  exact pow_le_pow_of_le_one hx0 (ratio_le_one S i) (by omega)

/-- **With a ratio `r`, half the period costs `r^m`**: `E(2m) ≤ r^m E(m)`. -/
lemma E_two_mul_le_ratio {r : ℝ} (hr : ∀ i, i ≠ S.top → S.lam i / S.lam S.top ≤ r) (m : ℕ) :
    E S (2 * m) ≤ r ^ m * E S m := by
  unfold E
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have hx0 : 0 ≤ S.lam i / S.lam S.top := div_nonneg (S.nonneg i) S.top_pos.le
  have hxr := hr i (Finset.ne_of_mem_erase hi)
  rw [pow_mul', sq]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx0 hxr m) (pow_nonneg hx0 m)

/-- **The half-period bound on a finite spectrum**: `p(2m) ≤ 2 r^m (e^{p(m)} − 1)`. -/
theorem p_two_mul_le {r : ℝ} (hr0 : 0 ≤ r) (hr : ∀ i, i ≠ S.top → S.lam i / S.lam S.top ≤ r) (m : ℕ) :
    S.p (2 * m) ≤ 2 * r ^ m * (Real.exp (S.p m) - 1) := by
  have hE1 := E_nonneg S m
  have hE2 := E_nonneg S (2 * m)
  have hE4 := E_nonneg S (2 * (2 * m))
  -- `p(2m) ≤ 2 E(2m)`
  have hA : S.p (2 * m) ≤ 2 * E S (2 * m) := by
    rw [p_eq]
    have h1 : Real.log (1 + E S (2 * m)) ≤ E S (2 * m) := by
      have := Real.log_le_sub_one_of_pos (show 0 < 1 + E S (2 * m) by linarith)
      linarith
    have h2 : 0 ≤ Real.log (1 + E S (2 * (2 * m))) := Real.log_nonneg (by linarith)
    linarith
  -- `E(m) ≤ e^{p(m)} − 1`
  have hB : E S m ≤ Real.exp (S.p m) - 1 := by
    have hlog : Real.log (1 + E S m) ≤ S.p m := by
      rw [p_eq]
      have := Real.log_le_log (by linarith) (by linarith [E_two_mul_le S m] : 1 + E S (2 * m) ≤ 1 + E S m)
      linarith
    have := Real.exp_le_exp.mpr hlog
    rw [Real.exp_log (by linarith)] at this
    linarith
  have hC := E_two_mul_le_ratio S hr m
  have hrm : 0 ≤ r ^ m := pow_nonneg hr0 m
  calc S.p (2 * m) ≤ 2 * E S (2 * m) := hA
    _ ≤ 2 * (r ^ m * E S m) := by linarith
    _ ≤ 2 * (r ^ m * (Real.exp (S.p m) - 1)) := by
        have := mul_le_mul_of_nonneg_left hB hrm
        linarith
    _ = 2 * r ^ m * (Real.exp (S.p m) - 1) := by ring

end Spectrum

/-! ## 2. For the Wilson partition functions -/

section Wilson

variable {G : Gauge} {n : Side}

/-- The spectral defects converge to the Wilson defect. -/
lemma tendsto_p {d : ℕ → ℕ} {S : ∀ j, TraceConcentration.Spectrum (Fin (d j))} {β : ℝ} (hβ : 0 ≤ β)
    (hS : ∀ N, 0 < N → Tendsto (fun j => (S j).Z N) atTop
      (𝓝 (SliceGaussLaw.periodZ (G := G) (n := n) YM.timeAxis β N).re)) {N : ℕ} (hN : 0 < N) :
    Tendsto (fun j => (S j).p N) atTop (𝓝 (SliceDoubling.defect (G := G) (n := n) YM.timeAxis β N)) := by
  have h1 := (hS N hN).log (SliceDoubling.periodZ_pos (G := G) (n := n) YM.timeAxis β hβ hN).ne'
  have h2 := (hS (2 * N) (by omega)).log
    (SliceDoubling.periodZ_pos (G := G) (n := n) YM.timeAxis β hβ (show 0 < 2 * N by omega)).ne'
  exact (h1.const_mul 2).sub h2

/-- **The half-period bound for the Wilson partition functions**: if the spectra have ratio at most `r`, the
defect at period `2m` is at most `2 r^m (e^{defect at m} − 1)`. -/
theorem defect_two_mul_le_of_sliceRatio {β r : ℝ} (hβ : 0 ≤ β) (hr0 : 0 ≤ r) (h : SliceRatio G β n r)
    {m : ℕ} (hm : 0 < m) :
    SliceDoubling.defect (G := G) (n := n) YM.timeAxis β (2 * m) ≤
      2 * r ^ m * (Real.exp (SliceDoubling.defect (G := G) (n := n) YM.timeAxis β m) - 1) := by
  obtain ⟨d, S, hS⟩ := SliceGaussLaw.slice_spectrum (G := G) (n := n) YM.timeAxis β hβ
  have hev := h d S hS
  have hl := tendsto_p (G := G) (n := n) hβ hS (show 0 < 2 * m by omega)
  have hr := ((Real.continuous_exp.tendsto _).comp (tendsto_p (G := G) (n := n) hβ hS hm)).sub_const 1
    |>.const_mul (2 * r ^ m)
  refine le_of_tendsto_of_tendsto hl hr ?_
  filter_upwards [hev] with j hj
  exact Spectrum.p_two_mul_le (S j) hr0 hj m

end Wilson

/-! ## 3. Along the family -/

/-- **The time defect at half the own period** on the lattice `x` of the family: spatial side `n`, time periods
`n/2` and `n`. -/
noncomputable def halfDefect {G : YM.Gauge} (C : YM.Family G) (x : ℕ × ℕ) : ℝ :=
  SliceDoubling.defect (G := G) (n := C.side x.1 x.2) YM.timeAxis (C.beta x.1 x.2) ((C.side x.1 x.2).val / 2)

/-- **The half-period bound at one group** (open): along every family of `g` at kernel penalty one and every order
with their history, the defect at half the own period stays bounded. -/
def HalfPeriodBoundAt (g : GaugeGroup) : Prop :=
  ∀ C : YM.Family g.core, C.Makes → C.path.levels.clock.kernel.penalty = 1 →
    ∀ (o : YM.Extraction.Order) (S : YM.Table C.book), YM.Spec.Final C o S →
      ∃ L : ℝ, ∀ᶠ x in o.fuse, halfDefect C x ≤ L

variable {g : GaugeGroup}

/-- **The half-period door at one group**: the gap of the spectra and the half-period bound give the own-period
rate. -/
theorem periodRateAt_of_sliceGap_half (hG : DoorWiring.SliceGapAt g) (hH : HalfPeriodBoundAt g) :
    PeriodRateAt g := by
  intro C hm hpen o S F
  obtain ⟨Δ, hΔ, hfam⟩ := hG C hm hpen o S F
  obtain ⟨L, hL⟩ := hH C hm hpen o S F
  set K := 2 * |Real.exp L - 1| + 1 with hK
  have hK1 : 1 ≤ K := by have := abs_nonneg (Real.exp L - 1); linarith
  have hK0 : 0 < K := by linarith
  obtain ⟨P₀, hP₀⟩ := exists_nat_gt (4 * Real.log K / Δ)
  refine ⟨Δ / 4, by positivity, ?_⟩
  filter_upwards [hfam, hL, YangMills.eventually_period_ge C o P₀] with x hx hLx hper
  set n := C.side x.1 x.2 with hn
  set m := n.val / 2 with hmdef
  have h4 : 4 ∣ n.val := C.S.side_four x.1 x.2
  have hn2 : n.val = 2 * m := by omega
  have hm0 : 0 < m := by have := n.pos; omega
  set Pp : ℝ := (((C.S.period x.2 : ℕ+) : ℕ) : ℝ) with hPp
  have hspan : C.S.a x.1 * (n.val : ℝ) = Pp := C.S.span_side x.1 x.2
  set r := Real.exp (-(Δ * C.S.a x.1)) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hβ := TimeDefectRoute.beta_nonneg hm x.1 x.2
  have hkey := defect_two_mul_le_of_sliceRatio (G := g.core) (n := n) hβ hr0 hx hm0
  rw [← hn2] at hkey
  -- `r^m = e^{−Δ·period/2}`
  have hrm : r ^ m = Real.exp (-(Δ / 2 * Pp)) := by
    rw [hr, ← Real.exp_nat_mul]
    congr 1
    have : (m : ℝ) = (n.val : ℝ) / 2 := by rw [hn2]; push_cast; ring
    rw [this, ← hspan]; ring
  have hexp : Real.exp (halfDefect C x) - 1 ≤ |Real.exp L - 1| := by
    have := Real.exp_le_exp.mpr hLx
    have := le_abs_self (Real.exp L - 1)
    linarith
  have hbound : periodDefect C x ≤ K * Real.exp (-(Δ / 2 * Pp)) := by
    show SliceDoubling.defect (G := g.core) (n := n) YM.timeAxis (C.beta x.1 x.2) n.val ≤ _
    have hrm0 : 0 ≤ r ^ m := pow_nonneg hr0 m
    calc SliceDoubling.defect (G := g.core) (n := n) YM.timeAxis (C.beta x.1 x.2) n.val
        ≤ 2 * r ^ m * (Real.exp (halfDefect C x) - 1) := hkey
      _ ≤ 2 * r ^ m * |Real.exp L - 1| := mul_le_mul_of_nonneg_left hexp (by positivity)
      _ ≤ K * r ^ m := by
          have := abs_nonneg (Real.exp L - 1)
          nlinarith
      _ = K * Real.exp (-(Δ / 2 * Pp)) := by rw [hrm]
  have hper' : (P₀ : ℝ) ≤ Pp := by rw [hPp]; exact_mod_cast hper
  have hlogK : Real.log K ≤ Δ / 4 * Pp := by
    have h1 := (div_lt_iff₀ hΔ).mp hP₀
    have := mul_le_mul_of_nonneg_left hper' hΔ.le
    linarith
  calc periodDefect C x ≤ K * Real.exp (-(Δ / 2 * Pp)) := hbound
    _ = Real.exp (Real.log K + -(Δ / 2 * Pp)) := by rw [Real.exp_add, Real.exp_log hK0]
    _ ≤ Real.exp (-(Δ / 4 * Pp)) := Real.exp_le_exp.mpr (by linarith)

/-- **The terminal at one group through the half period.** -/
theorem jointExistenceWithGapAt_of_sliceGap_half (hg : g.IsSimple) (hG : DoorWiring.SliceGapAt g)
    (hH : HalfPeriodBoundAt g) : JointExistenceWithGapAt g :=
  jointExistenceWithGapAt_of_periodRateAt g hg (periodRateAt_of_sliceGap_half hG hH)

/-- **The half-period bound at every simple connected group** (open). -/
def FamilyHalfPeriodBoundConnected : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ConnectedGroup g → HalfPeriodBoundAt g

/-- **The gap and the half-period bound give the rate at every connected group.** -/
theorem familyPeriodRateConnected_of_sliceGap_half (hG : DoorWiring.FamilySliceGapConnected)
    (hH : FamilyHalfPeriodBoundConnected) : FamilyPeriodRateConnected :=
  fun g hg hc => periodRateAt_of_sliceGap_half (hG g hg hc) (hH g hg hc)

/-- **The half-period door: the terminal at every simple connected group.** -/
theorem jointExistenceWithGapConnected_of_sliceGap_half (hG : DoorWiring.FamilySliceGapConnected)
    (hH : FamilyHalfPeriodBoundConnected) : JointExistenceWithGapConnected :=
  jointExistenceWithGapConnected_of_periodRate (familyPeriodRateConnected_of_sliceGap_half hG hH)

/-! ## 4. The half-period bound down their trajectory

As for S5 (`TrajectoryDoor`), their levels carry the bound to their reference coupling. Level `0` is pinned at
`bar` with side the period (`Selected.reaches`, `TrajectoryDoor.side_zero`), and every side is divisible by four, so
the half period exists at every level. -/

/-- The defect at half the own period, at coupling `β` on the torus of side `n`. -/
noncomputable def Ph (g : GaugeGroup) (β : ℝ) (n : Side) : ℝ :=
  SliceDoubling.defect (G := g.core) (n := n) YM.timeAxis β (n.val / 2)

/-- **One level of their schedule does not raise the half-period defect** (open): along every family of `g`,
beyond some period, at every level `m < N`, up to `C φ^{−a·side(m)}`. -/
def HalfTrajectoryCompressionAt (g : GaugeGroup) (Cv a : ℝ) : Prop :=
  ∀ C : YM.Family g.core, C.Makes → C.path.levels.clock.kernel.penalty = 1 → ∃ P₁ : ℕ,
    ∀ N p m : ℕ, P₁ ≤ (C.S.period p).val → m < N →
      Ph g (C.path.β N p (m + 1)) (C.S.side (m + 1) p) ≤
        Ph g (C.path.β N p m) (C.S.side m p) + CompressionDoor.corr Cv a (C.S.side m p)

/-- **A bounded half-period defect at one coupling** (open): the Wilson theory at the coupling `B` has a bounded
defect at half the own period on all large tori. -/
def HalfBaseAt (g : GaugeGroup) (B : ℝ) : Prop :=
  ∃ L : ℝ, ∃ N₀ : ℕ, ∀ n : Side, N₀ ≤ n.val → Ph g B n ≤ L

/-- **Down the levels to `0`**, for the half-period defect. -/
theorem half_trajectory_iterate {Cv a : ℝ} (hT : HalfTrajectoryCompressionAt g Cv a) (C : YM.Family g.core)
    (hm : C.Makes) (hpen : C.path.levels.clock.kernel.penalty = 1) :
    ∃ P₁ : ℕ, ∀ N p : ℕ, P₁ ≤ (C.S.period p).val → ∀ k : ℕ, k ≤ N → Ph g (C.path.β N p k) (C.S.side k p) ≤
      Ph g (C.path.β N p 0) (C.S.side 0 p) + ∑ m ∈ Finset.range k, CompressionDoor.corr Cv a (C.S.side m p) := by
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

/-- **The half-period bound from their trajectory and a bound at their reference coupling.** -/
theorem halfPeriodBoundAt_of_trajectory {Cv a : ℝ} (hCv : 0 ≤ Cv) (ha : 0 < a)
    (hT : HalfTrajectoryCompressionAt g Cv a)
    (hbase : ∀ C : YM.Family g.core, C.Makes → HalfBaseAt g C.path.levels.clock.bar) : HalfPeriodBoundAt g := by
  intro C hm hpen o S F
  obtain ⟨P₁, hit⟩ := half_trajectory_iterate hT C hm hpen
  obtain ⟨L, N₀, hb⟩ := hbase C hm
  set s := a * Real.log Real.goldenRatio with hs
  have hs0 : 0 < s := mul_pos ha (Real.log_pos Real.one_lt_goldenRatio)
  set ρ := Real.exp (-s) with hρ
  have hρ1 : ρ < 1 := by
    have := Real.exp_lt_exp.mpr (show -s < 0 by linarith)
    rwa [Real.exp_zero] at this
  have h1ρ : 0 < 1 - ρ := by linarith
  refine ⟨L + Cv / (1 - ρ), ?_⟩
  filter_upwards [YangMills.eventually_period_ge C o (max P₁ N₀)] with x hx
  have hP₁ : P₁ ≤ (C.S.period x.2).val := le_trans (le_max_left _ _) hx
  have hN₀ : N₀ ≤ (C.S.period x.2).val := le_trans (le_max_right _ _) hx
  have h1 := hit x.1 x.2 hP₁ x.1 le_rfl
  rw [hm.wilson.reaches x.1 x.2, TrajectoryDoor.side_zero] at h1
  have h2 := hb (C.S.period x.2) hN₀
  have h3 := TrajectoryDoor.corr_sum_side_le C.S hCv ha x.1 x.2
  rw [← hs, ← hρ] at h3
  have h4 : Cv * Real.exp (-(s * ((C.S.period x.2).val : ℝ))) / (1 - ρ) ≤ Cv / (1 - ρ) := by
    refine div_le_div_of_nonneg_right ?_ h1ρ.le
    have : Real.exp (-(s * ((C.S.period x.2).val : ℝ))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by have : (0 : ℝ) ≤ ((C.S.period x.2).val : ℝ) := by positivity
                                  nlinarith)
    nlinarith
  show Ph g (C.path.β x.1 x.2 x.1) (C.S.side x.1 x.2) ≤ _
  linarith

/-- **The gap of the spectra, the half-period compression and a bound at `bar` give the rate at one group.** -/
theorem periodRateAt_of_sliceGap_halfTrajectory {Cv a : ℝ} (hCv : 0 ≤ Cv) (ha : 0 < a)
    (hG : DoorWiring.SliceGapAt g) (hT : HalfTrajectoryCompressionAt g Cv a)
    (hbase : ∀ C : YM.Family g.core, C.Makes → HalfBaseAt g C.path.levels.clock.bar) : PeriodRateAt g :=
  periodRateAt_of_sliceGap_half hG (halfPeriodBoundAt_of_trajectory hCv ha hT hbase)

/-- **The half-period compression and a bound at every family's `bar`, at every simple connected group**
(open). -/
def FamilyHalfTrajectory : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ConnectedGroup g →
    ∃ Cv a : ℝ, 0 ≤ Cv ∧ 0 < a ∧ HalfTrajectoryCompressionAt g Cv a ∧
      ∀ C : YM.Family g.core, C.Makes → HalfBaseAt g C.path.levels.clock.bar

theorem halfPeriodBoundConnected_of_halfTrajectory (h : FamilyHalfTrajectory) : FamilyHalfPeriodBoundConnected := by
  intro g hg hc
  obtain ⟨Cv, a, hCv, ha, hT, hb⟩ := h g hg hc
  exact halfPeriodBoundAt_of_trajectory hCv ha hT hb

/-- **The terminal at every simple connected group from the gap and the half trajectory.** -/
theorem jointExistenceWithGapConnected_of_sliceGap_halfTrajectory (hG : DoorWiring.FamilySliceGapConnected)
    (h : FamilyHalfTrajectory) : JointExistenceWithGapConnected :=
  jointExistenceWithGapConnected_of_sliceGap_half hG (halfPeriodBoundConnected_of_halfTrajectory h)

end YangMills.HalfPeriodDoor
