import YMGap.LevelChain
import YMGap.SliceDoubling

/-!
# A chain step is a spatial blocking: the time half is exact on their transfer operator (2026-11-27)

Tom, 2026-11-27: "Attack the comparison", "Attack a chain step".

## Where this comes from

`LevelChain.CompareStep g q β β' Cv a` compares the own-period defect `P g β n` (spatial torus of side `n`, time
period `n`) with `P g β' n'` on a coarse side `n' ≥ n/q`. The own-period defect is
`SliceDoubling.defect = 2 log Z(N) − log Z(2N)` at `N = n`, with `Z(N)` the cyclic integral of their heat kernel over
the spatial torus, a trace of the `N`-th power of a positive kernel. Blocking the torus changes both the spatial side
and the time period. The time part can be done on the transfer operator, exactly.

## What is here

1. **The defect falls with the period.** On a finite spectrum, Cauchy–Schwarz gives `Z(k+1)² ≤ Z(k) Z(k+2)`
   (`Spectrum.Z_sq_le`): `log Z` is convex, its increments rise (`Spectrum.incr_mono`), and so `p(N+1) ≤ p(N)`
   (`Spectrum.p_succ_le`). Along the quadrature spectra of `SliceGaussLaw` this passes to the cyclic integrals
   (`closed_defect_succ_le`) and to the Wilson partition functions: **`defect_succ_le`**, **`defect_antitone`**: at a
   fixed spatial torus and coupling, the defect is non-increasing in the time period.
2. **The own-period defect is controlled by the half period.** With `SliceDoubling.defect_double_le`
   (`D(2N) ≤ 4 D(N)²` below `1/4`): **`ownPeriod_le_half_sq`**: for every side `n ≥ 2`, if the defect at period
   `⌊n/2⌋` on the same spatial torus (`halfDefect`) is below `1/4`, then `P g β n ≤ 4 · halfDefect² `. (For odd `n`
   the period `n` is first lowered to `2⌊n/2⌋`, by the monotonicity.)
3. **The chain step as a spatial blocking.** **`SpatialHalfStep g β β' Cv a`** (open): on every spatial torus of side
   `n ≥ 3`, the half-period defect at `β` is below `1/4`, and four times its square is at most the own-period defect
   at `β'` on the spatial torus of side `⌊n/2⌋` (time period `⌊n/2⌋` again), up to the vacuum correction.
   **`compareStep_of_spatial`**: it gives `CompareStep g 3 β β' Cv a`. **`chainToFlip_of_spatial`**,
   `FamilySpatialChains`, **`jointExistenceWithGapConnected_of_spatialChains`**: chains of spatial half steps give the
   terminal at every simple connected group.

4. **What the blocking costs, and large tori only** (section 5). **`halfDefect_double_eq`** (an identity): the
   half-period defect on the doubled spatial torus is `8 P g β m` plus `X(2m) − 2X(m)`, `X(T) = 8 log Z_m(T) − log
   Z_{2m}(T)` the spatial doubling defect at time extent `T` (`spatialDefect`): eight times as many low states, up to the
   failure of `X` to be extensive in time. `SpatialHalfStepFrom g β β' Cv a N₀` (open): the step from the side `N₀`
   on. **`compareStep_of_spatialFrom`**: the small tori are absorbed by the vacuum correction (every defect is
   `≥ 0`, finitely many sides), with the constant `Cv + absorb`. `chainToFlip_of_spatialFrom`,
   `FamilySpatialChainsFrom`, **`jointExistenceWithGapConnected_of_spatialChainsFrom`**; `familySpatialChainsFrom_of_all`.

## What the step on every torus cannot do (found the same day)

`SpatialHalfStep` asks the half-period defect below `1/4` on **every** torus of side `n ≥ 3`, with no correction.
On small tori, and at weak coupling on every torus below the correlation length, that defect is of order one, so the
step on every torus fails where the chain starts; `SpatialHalfStepFrom` asks it only on large tori. Dropping the square
instead (`halfDefect ≤ P'`) goes the wrong way: with an exact blocking the coarse own-period torus at `m` is the fine
torus at time `2m`, and the defect is antitone in time (`defect_antitone`), so the coarse side is the smaller one. The
time recursion squares only defects below `1/4`. So what the large-tori step asks at the fine coupling is that the
half-period defect is eventually below `1/4`: no long-range order on tori much larger than the correlation length,
which fails in a massless phase. That qualitative part, with the squared comparison, is the step's content.

## What the step now asks

On both sides of `SpatialHalfStep` the time extents are the same, `⌊n/2⌋` and `2⌊n/2⌋`: it compares the transfer
operator of the spatial torus of side `n` at `β` with that of side `⌊n/2⌋` at `β'`. It is a purely spatial blocking.
In spectral terms (*physics, not Lean*): the left side is about `16 e^{−2mΔ_n(β)}` and the right side about
`2 e^{−mΔ_m(β')}` (`m = ⌊n/2⌋`, `Δ` the gap in lattice units, with the multiplicities of the low states). An exact
renormalisation group would double the gap in lattice units, `Δ_m(β') = 2Δ_n(β)`, the marginal case. With `β'` taken
a little above the exactly blocked coupling, `Δ_m(β') < 2Δ_n(β)` and the exponential beats the multiplicities on large
tori. So the step asks the blocked coupling to drop a little less than the exact one, and the chain still descends.

## Overlap with `HalfPeriodDoor` (found the next day)

`HalfPeriodDoor` (2026-11-23), not read before this file was written, has the same half period: its `Ph g β n` is
`halfDefect g β n`, and its `Spectrum.p_two_mul_le` (`D(2m) ≤ 2 r^m (e^{D(m)} − 1)`, with the ratio `r` of the spectra)
is the form of `ownPeriod_le_half_sq` that uses the gap. New here: `defect_antitone` and the spatial half step.

## What it does not

`SpatialHalfStep` is not proved: spatial blocking of their transfer operator with a change of coupling is the
renormalisation group's content. Nothing here is uniform in the spatial volume except what the step asks.
-/

set_option autoImplicit false

noncomputable section

/-! ## 1. On a finite spectrum the defect falls with the period -/

namespace YangMills.TraceConcentration.Spectrum

variable {ι : Type*} [Fintype ι] (S : Spectrum ι)

/-- **Cauchy–Schwarz on the spectrum**: `Z(k+1)² ≤ Z(k) Z(k+2)`, the log-convexity of the trace in the period. -/
lemma Z_sq_le (k : ℕ) : S.Z (k + 1) ^ 2 ≤ S.Z k * S.Z (k + 2) := by
  unfold Spectrum.Z
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => Real.sqrt (S.lam i ^ k))
    (fun i => Real.sqrt (S.lam i ^ k) * S.lam i)
  have e1 : ∀ i, Real.sqrt (S.lam i ^ k) * (Real.sqrt (S.lam i ^ k) * S.lam i) = S.lam i ^ (k + 1) := fun i => by
    rw [← mul_assoc, Real.mul_self_sqrt (pow_nonneg (S.nonneg i) k), pow_succ]
  have e2 : ∀ i, Real.sqrt (S.lam i ^ k) ^ 2 = S.lam i ^ k := fun i =>
    Real.sq_sqrt (pow_nonneg (S.nonneg i) k)
  have e3 : ∀ i, (Real.sqrt (S.lam i ^ k) * S.lam i) ^ 2 = S.lam i ^ (k + 2) := fun i => by
    rw [mul_pow, Real.sq_sqrt (pow_nonneg (S.nonneg i) k), pow_add]
  simp only [e1, e2, e3] at h
  exact h

/-- The increment of `log Z`. -/
def incr (k : ℕ) : ℝ := Real.log (S.Z (k + 1)) - Real.log (S.Z k)

lemma incr_le_succ (k : ℕ) : S.incr k ≤ S.incr (k + 1) := by
  show Real.log (S.Z (k + 1)) - Real.log (S.Z k) ≤ Real.log (S.Z (k + 2)) - Real.log (S.Z (k + 1))
  have h := Real.log_le_log (pow_pos (S.Z_pos (k + 1)) 2) (S.Z_sq_le k)
  rw [Real.log_pow, Real.log_mul (S.Z_pos k).ne' (S.Z_pos (k + 2)).ne'] at h
  push_cast at h
  linarith

/-- **The increments of `log Z` rise.** -/
lemma incr_mono {j k : ℕ} (h : j ≤ k) : S.incr j ≤ S.incr k := by
  induction k, h using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih => exact ih.trans (S.incr_le_succ m)

/-- **The defect falls with the period**, on a finite spectrum. -/
lemma p_succ_le (N : ℕ) : S.p (N + 1) ≤ S.p N := by
  have h1 := S.incr_mono (show N ≤ 2 * N by omega)
  have h2 := S.incr_mono (show N ≤ 2 * N + 1 by omega)
  unfold incr at h1 h2
  unfold Spectrum.p
  have e : 2 * (N + 1) = 2 * N + 1 + 1 := by ring
  rw [e]
  linarith

end YangMills.TraceConcentration.Spectrum

namespace YangMills.ChainStep

open MeasureTheory Measure Filter Function
open YM YM.Lattice YM.Wilson YM.Slice YM.Slice.Time YM.TimeKernel YM.Analysis
open YangMills.SliceGaussLaw YangMills.SliceGap YangMills.TraceConcentration YangMills.SliceDoubling
open scoped Topology BigOperators ComplexOrder

/-! ## 2. The same for the cyclic integrals and the Wilson partition functions -/

section Kernel

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
  [MetricSpace X] [BorelSpace X] [CompactSpace X] [SecondCountableTopology X]

/-- **The defect of the cyclic integrals falls with the period.** -/
theorem closed_defect_succ_le (T : K X) (h : NNKernel T) (hT : Continuous (uncurry T))
    (hpos : ∀ M, 0 < M → 0 < (closed μ (List.replicate M T)).re) {N : ℕ} (hN : 0 < N) :
    2 * Real.log (closed μ (List.replicate (N + 1) T)).re -
        Real.log (closed μ (List.replicate (2 * (N + 1)) T)).re ≤
      2 * Real.log (closed μ (List.replicate N T)).re - Real.log (closed μ (List.replicate (2 * N) T)).re := by
  have hne : closed μ (List.replicate N T) ≠ 0 := fun h0 => by
    have := hpos N hN
    rw [h0] at this
    simp at this
  have hS := eventually_spectrum μ T h hT hN hne
  have hl : ∀ M, 0 < M → Tendsto (fun k => Real.log (quadZ μ T h k M)) atTop
      (𝓝 (Real.log (closed μ (List.replicate M T)).re)) :=
    fun M hM => (quadZ_tendsto μ T h hT hM).log (hpos M hM).ne'
  have hA := ((hl (N + 1) (by omega)).const_mul 2).sub (hl (2 * (N + 1)) (by omega))
  have hB := ((hl N hN).const_mul 2).sub (hl (2 * N) (by omega))
  refine le_of_tendsto_of_tendsto hA hB ?_
  filter_upwards [hS] with k hSk
  obtain ⟨S, hZ⟩ := hSk
  have hd := S.p_succ_le N
  unfold Spectrum.p at hd
  simp only [hZ] at hd
  exact hd

end Kernel

section Wilson

variable {n : Side} {G : Gauge} (a : Axis)

open scoped Matrix.Norms.Frobenius in
/-- **The Wilson defect falls with the time period**, at a fixed spatial torus and coupling. -/
theorem defect_succ_le (β : ℝ) (hβ : 0 ≤ β) {N : ℕ} (hN : 0 < N) :
    defect (G := G) (n := n) a β (N + 1) ≤ defect (G := G) (n := n) a β N := by
  letI : @BorelSpace (Leaf G a n) (MetricSpace.toPseudoMetricSpace (α := Leaf G a n)).toUniformSpace.toTopologicalSpace (inferInstance : MeasurableSpace _) := instBorelSpaceLeaf _
  letI : @SecondCountableTopology (Leaf G a n) (MetricSpace.toPseudoMetricSpace (α := Leaf G a n)).toUniformSpace.toTopologicalSpace := instSecondCountableTopologyLeaf _
  letI : @CompactSpace (Leaf G a n) (MetricSpace.toPseudoMetricSpace (α := Leaf G a n)).toUniformSpace.toTopologicalSpace := (inferInstance : CompactSpace (Leaf G a n))
  exact closed_defect_succ_le (trans n G a) _ (step_positive a hβ) (heat_cont a β)
    (fun M hM => periodZ_pos (G := G) (n := n) a β hβ hM) hN

/-- **The Wilson defect is antitone in the time period.** -/
theorem defect_antitone (β : ℝ) (hβ : 0 ≤ β) {N M : ℕ} (hN : 0 < N) (hNM : N ≤ M) :
    defect (G := G) (n := n) a β M ≤ defect (G := G) (n := n) a β N := by
  induction M, hNM using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih => exact (defect_succ_le a β hβ (by omega)).trans ih

end Wilson

/-! ## 3. The own-period defect and the half period -/

variable {g : GaugeGroup}

/-- The defect at half the own period, `⌊n/2⌋`, on the spatial torus of side `n`. -/
def halfDefect (g : GaugeGroup) (β : ℝ) (n : Side) : ℝ :=
  defect (G := g.core) (n := n) YM.timeAxis β ((n : ℕ) / 2)

/-- **The own-period defect is at most four times the square of the half-period defect**, on every spatial torus of
side `n ≥ 2`, once the latter is below `1/4`. -/
theorem ownPeriod_le_half_sq {β : ℝ} (hβ : 0 ≤ β) (n : Side) (hn : 2 ≤ (n : ℕ))
    (hsmall : halfDefect g β n < 1 / 4) : CompressionDoor.P g β n ≤ 4 * halfDefect g β n ^ 2 := by
  have hm : 0 < (n : ℕ) / 2 := Nat.div_pos hn (by norm_num)
  have h1 : CompressionDoor.P g β n ≤ defect (G := g.core) (n := n) YM.timeAxis β (2 * ((n : ℕ) / 2)) :=
    defect_antitone YM.timeAxis β hβ (by omega) (Nat.mul_div_le (n : ℕ) 2)
  exact h1.trans (defect_double_le YM.timeAxis β hβ hm hsmall)

/-! ## 4. The chain step as a spatial blocking -/

/-- The spatial side `⌊n/2⌋` (at least one). -/
def half (n : Side) : Side := ⟨max 1 ((n : ℕ) / 2), lt_of_lt_of_le one_pos (le_max_left _ _)⟩

lemma half_val {n : Side} (hn : 2 ≤ (n : ℕ)) : ((half n : Side) : ℕ) = (n : ℕ) / 2 :=
  max_eq_right (by omega)

/-- **The spatial half of a chain step** (open): blocking the spatial torus of side `n` by two at the fixed time
extent `⌊n/2⌋`, from `β` to `β'`. -/
def SpatialHalfStep (g : GaugeGroup) (β β' Cv a : ℝ) : Prop :=
  ∀ n : Side, 3 ≤ (n : ℕ) → halfDefect g β n < 1 / 4 ∧
    4 * halfDefect g β n ^ 2 ≤ CompressionDoor.P g β' (half n) + CompressionDoor.corr Cv a (half n)

/-- **A spatial half step is a chain step**, with blocking scale `3`. -/
theorem compareStep_of_spatial {β β' Cv a : ℝ} (hβ : 0 ≤ β) (h : SpatialHalfStep g β β' Cv a) :
    LevelChain.CompareStep g 3 β β' Cv a := by
  intro n hn
  obtain ⟨hs, hle⟩ := h n hn
  refine ⟨half n, ?_, (ownPeriod_le_half_sq hβ n (by omega) hs).trans hle⟩
  rw [half_val (by omega)]
  have : (n : ℕ) ≤ 3 * ((n : ℕ) / 2) := by omega
  exact_mod_cast this

/-- **A chain of spatial half steps from `B` to the flip's range.** -/
theorem chainToFlip_of_spatial {B Cv a b₁ : ℝ} {j : ℕ} {β : ℕ → ℝ} (h0 : β 0 = B) (hj : β j ≤ b₁)
    (hnn : ∀ k, k ≤ j → 0 ≤ β k) (hS : ∀ k, k < j → SpatialHalfStep g (β k) (β (k + 1)) Cv a) :
    LevelChain.ChainToFlip g B 3 Cv a b₁ :=
  ⟨j, β, h0, hj, hnn, fun k hk => compareStep_of_spatial (hnn k hk.le) (hS k hk)⟩

/-- **One chain of spatial half steps per family** (open): their comparison above the reference, and for every
family a chain of spatial blockings from its `bar` to the flip's range. -/
def FamilySpatialChains : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ConnectedStart.ConnectedGroup g →
    ∃ (Cv a : ℝ), 0 ≤ Cv ∧ 0 < a ∧ TrajectoryDoor.TrajectoryCompressionAt g Cv a ∧
      ∀ C : YM.Family g.core, C.Makes → ∃ (Cl al b₁ : ℝ) (j : ℕ) (β : ℕ → ℝ), 0 ≤ Cl ∧ 0 < al ∧ 0 ≤ b₁ ∧
        18 * Real.tanh b₁ < 1 ∧ β 0 = C.path.levels.clock.bar ∧ β j ≤ b₁ ∧ (∀ k, k ≤ j → 0 ≤ β k) ∧
        ∀ k, k < j → SpatialHalfStep g (β k) (β (k + 1)) Cl al

theorem familyChains_of_spatial (h : FamilySpatialChains) : LevelChain.FamilyChains := by
  intro g hg hc
  obtain ⟨Cv, a, hCv, ha, hT, hch⟩ := h g hg hc
  refine ⟨Cv, a, hCv, ha, hT, fun C hm => ?_⟩
  obtain ⟨Cl, al, b₁, j, β, hCl, hal, hb0, hb₁, h0, hj, hnn, hS⟩ := hch C hm
  exact ⟨3, Cl, al, b₁, by norm_num, hCl, hal, hb0, hb₁, chainToFlip_of_spatial h0 hj hnn hS⟩

/-- **The terminal at every simple connected group from chains of spatial half steps.** -/
theorem jointExistenceWithGapConnected_of_spatialChains (h : FamilySpatialChains) :
    ConnectedStart.JointExistenceWithGapConnected :=
  LevelChain.jointExistenceWithGapConnected_of_chains (familyChains_of_spatial h)

/-! ## 5. What the spatial blocking costs, and the step on large tori only -/

/-- The spatial doubling defect at time extent `T`: `8 log Z_m(T) − log Z_{2m}(T)`, `Z_k(T)` the partition function
of the spatial torus of side `k` with time period `T`. -/
def spatialDefect (g : GaugeGroup) (β : ℝ) (m : Side) (T : ℕ) : ℝ :=
  8 * Real.log (periodZ (G := g.core) (n := m) YM.timeAxis β T).re -
    Real.log (periodZ (G := g.core) (n := 2 * m) YM.timeAxis β T).re

/-- **The half-period defect on the doubled spatial torus is eight times the own-period defect on the small one,
plus the failure of the spatial doubling defect to be extensive in time** (an identity). -/
theorem halfDefect_double_eq (β : ℝ) (m : Side) :
    halfDefect g β (2 * m) = 8 * CompressionDoor.P g β m +
      (spatialDefect g β m (2 * (m : ℕ)) - 2 * spatialDefect g β m (m : ℕ)) := by
  have e : ((2 * m : Side) : ℕ) / 2 = (m : ℕ) := by
    rw [PNat.mul_coe]
    simp
  unfold halfDefect CompressionDoor.P spatialDefect defect
  rw [e]
  ring

lemma P_nonneg {β : ℝ} (hβ : 0 ≤ β) (n : Side) : 0 ≤ CompressionDoor.P g β n :=
  defect_nonneg YM.timeAxis β hβ n.pos

/-- **The spatial half step on large tori** (open): from the side `N₀` on, the half-period defect at `β` is below
`1/4`, and four times its square is at most the coarse own-period defect at `β'`, up to the vacuum correction. -/
def SpatialHalfStepFrom (g : GaugeGroup) (β β' Cv a : ℝ) (N₀ : ℕ) : Prop :=
  ∀ n : Side, N₀ ≤ (n : ℕ) → 3 ≤ (n : ℕ) → halfDefect g β n < 1 / 4 ∧
    4 * halfDefect g β n ^ 2 ≤ CompressionDoor.P g β' (half n) + CompressionDoor.corr Cv a (half n)

/-- What the vacuum correction has to carry for the small tori: the own-period defects below `N₀`, scaled. -/
def absorb (g : GaugeGroup) (β a : ℝ) (N₀ : ℕ) : ℝ :=
  (∑ k ∈ Finset.range N₀, CompressionDoor.P g β (Nat.succPNat k)) *
    Real.exp (a * Real.log Real.goldenRatio * N₀)

lemma absorb_nonneg {β : ℝ} (hβ : 0 ≤ β) (a : ℝ) (N₀ : ℕ) : 0 ≤ absorb g β a N₀ :=
  mul_nonneg (Finset.sum_nonneg fun _ _ => P_nonneg hβ _) (Real.exp_pos _).le

lemma compareStep_mono {q : ℕ} {β β' Cv Cv' a : ℝ} (h : LevelChain.CompareStep g q β β' Cv a) (hC : Cv ≤ Cv') :
    LevelChain.CompareStep g q β β' Cv' a := by
  intro n hn
  obtain ⟨n', h1, h2⟩ := h n hn
  refine ⟨n', h1, h2.trans ?_⟩
  rw [LevelsBelow.corr_eq_exp, LevelsBelow.corr_eq_exp]
  have := mul_le_mul_of_nonneg_right hC
    (Real.exp_pos (-(a * Real.log Real.goldenRatio * ((n' : ℕ) : ℝ)))).le
  linarith

/-- **The small tori are absorbed by the vacuum correction**: a spatial half step on large tori is a chain step,
with the constant `Cv + absorb`. -/
theorem compareStep_of_spatialFrom {β β' Cv a : ℝ} {N₀ : ℕ} (hβ : 0 ≤ β) (hβ' : 0 ≤ β') (hCv : 0 ≤ Cv)
    (ha : 0 < a)
    (h : SpatialHalfStepFrom g β β' Cv a N₀) :
    LevelChain.CompareStep g 3 β β' (Cv + absorb g β a N₀) a := by
  have hs0 : 0 < a * Real.log Real.goldenRatio := mul_pos ha (Real.log_pos Real.one_lt_goldenRatio)
  have hab := absorb_nonneg (g := g) hβ a N₀
  intro n hn
  have hn2 : 2 ≤ (n : ℕ) := by omega
  refine ⟨half n, ?_, ?_⟩
  · rw [half_val hn2]
    have : (n : ℕ) ≤ 3 * ((n : ℕ) / 2) := by omega
    exact_mod_cast this
  · have hPnn := P_nonneg (g := g) hβ' (half n)
    have hcorr : CompressionDoor.corr Cv a (half n) ≤ CompressionDoor.corr (Cv + absorb g β a N₀) a (half n) := by
      rw [LevelsBelow.corr_eq_exp, LevelsBelow.corr_eq_exp]
      have := mul_le_mul_of_nonneg_right (show Cv ≤ Cv + absorb g β a N₀ by linarith)
        (Real.exp_pos (-(a * Real.log Real.goldenRatio * (((half n : Side) : ℕ) : ℝ)))).le
      linarith
    by_cases hlarge : N₀ ≤ (n : ℕ)
    · obtain ⟨hs1, hle⟩ := h n hlarge hn
      exact (ownPeriod_le_half_sq hβ n hn2 hs1).trans (hle.trans (by linarith))
    · rw [not_le] at hlarge
      have hPn : CompressionDoor.P g β n ≤ ∑ k ∈ Finset.range N₀, CompressionDoor.P g β (Nat.succPNat k) := by
        have hmem : (n : ℕ) - 1 ∈ Finset.range N₀ := Finset.mem_range.mpr (by omega)
        have heq : Nat.succPNat ((n : ℕ) - 1) = n :=
          PNat.eq (by rw [Nat.succPNat_coe]; have := n.pos; omega)
        have hle := Finset.single_le_sum (f := fun k => CompressionDoor.P g β (Nat.succPNat k))
          (fun k _ => P_nonneg hβ _) hmem
        simp only [heq] at hle
        exact hle
      have hh : (((half n : Side) : ℕ) : ℝ) ≤ N₀ := by
        rw [half_val hn2]
        have : (n : ℕ) / 2 ≤ N₀ := by omega
        exact_mod_cast this
      have e1 : Real.exp (-(a * Real.log Real.goldenRatio * N₀)) ≤
          Real.exp (-(a * Real.log Real.goldenRatio * (((half n : Side) : ℕ) : ℝ))) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have hsum0 : 0 ≤ ∑ k ∈ Finset.range N₀, CompressionDoor.P g β (Nat.succPNat k) :=
        Finset.sum_nonneg fun k _ => P_nonneg hβ _
      have hcorr' : ∑ k ∈ Finset.range N₀, CompressionDoor.P g β (Nat.succPNat k) ≤
          CompressionDoor.corr (Cv + absorb g β a N₀) a (half n) := by
        rw [LevelsBelow.corr_eq_exp]
        unfold absorb
        set S := ∑ k ∈ Finset.range N₀, CompressionDoor.P g β (Nat.succPNat k)
        have e0 : S = S * Real.exp (a * Real.log Real.goldenRatio * N₀) *
            Real.exp (-(a * Real.log Real.goldenRatio * N₀)) := by
          rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
        calc S = S * Real.exp (a * Real.log Real.goldenRatio * N₀) * Real.exp (-(a * Real.log Real.goldenRatio * N₀)) :=
              e0
          _ ≤ S * Real.exp (a * Real.log Real.goldenRatio * N₀) *
                Real.exp (-(a * Real.log Real.goldenRatio * (((half n : Side) : ℕ) : ℝ))) :=
              mul_le_mul_of_nonneg_left e1 (by positivity)
          _ ≤ (Cv + S * Real.exp (a * Real.log Real.goldenRatio * N₀)) *
                Real.exp (-(a * Real.log Real.goldenRatio * (((half n : Side) : ℕ) : ℝ))) := by
              refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
              linarith
      linarith

/-- **A chain of spatial half steps on large tori, from `B` to the flip's range**, with one constant for all its
steps. -/
theorem chainToFlip_of_spatialFrom {B Cv a b₁ : ℝ} {j : ℕ} {β : ℕ → ℝ} {N : ℕ → ℕ} (ha : 0 < a) (hCv : 0 ≤ Cv)
    (h0 : β 0 = B) (hj : β j ≤ b₁) (hnn : ∀ k, k ≤ j → 0 ≤ β k)
    (hS : ∀ k, k < j → SpatialHalfStepFrom g (β k) (β (k + 1)) Cv a (N k)) :
    LevelChain.ChainToFlip g B 3 (Cv + ∑ k ∈ Finset.range j, absorb g (β k) a (N k)) a b₁ := by
  refine ⟨j, β, h0, hj, hnn, fun k hk => ?_⟩
  refine compareStep_mono (compareStep_of_spatialFrom (hnn k hk.le) (hnn (k + 1) hk) hCv ha (hS k hk)) ?_
  have := Finset.single_le_sum (f := fun i => absorb g (β i) a (N i))
    (fun i hi => absorb_nonneg (hnn i (Finset.mem_range.mp hi).le) a (N i)) (Finset.mem_range.mpr hk)
  linarith

/-- **One chain of spatial half steps on large tori per family** (open). -/
def FamilySpatialChainsFrom : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ConnectedStart.ConnectedGroup g →
    ∃ (Cv a : ℝ), 0 ≤ Cv ∧ 0 < a ∧ TrajectoryDoor.TrajectoryCompressionAt g Cv a ∧
      ∀ C : YM.Family g.core, C.Makes → ∃ (Cl al b₁ : ℝ) (j : ℕ) (β : ℕ → ℝ) (N : ℕ → ℕ), 0 ≤ Cl ∧ 0 < al ∧
        0 ≤ b₁ ∧ 18 * Real.tanh b₁ < 1 ∧ β 0 = C.path.levels.clock.bar ∧ β j ≤ b₁ ∧ (∀ k, k ≤ j → 0 ≤ β k) ∧
        ∀ k, k < j → SpatialHalfStepFrom g (β k) (β (k + 1)) Cl al (N k)

theorem familyChains_of_spatialFrom (h : FamilySpatialChainsFrom) : LevelChain.FamilyChains := by
  intro g hg hc
  obtain ⟨Cv, a, hCv, ha, hT, hch⟩ := h g hg hc
  refine ⟨Cv, a, hCv, ha, hT, fun C hm => ?_⟩
  obtain ⟨Cl, al, b₁, j, β, N, hCl, hal, hb0, hb₁, h0, hj, hnn, hS⟩ := hch C hm
  have hsum := Finset.sum_nonneg fun k (hk : k ∈ Finset.range j) =>
    absorb_nonneg (g := g) (hnn k (Finset.mem_range.mp hk).le) al (N k)
  exact ⟨3, Cl + ∑ k ∈ Finset.range j, absorb g (β k) al (N k), al, b₁, by norm_num, by linarith, hal, hb0, hb₁,
    chainToFlip_of_spatialFrom hal hCl h0 hj hnn hS⟩

/-- **The terminal at every simple connected group from chains of spatial half steps on large tori.** -/
theorem jointExistenceWithGapConnected_of_spatialChainsFrom (h : FamilySpatialChainsFrom) :
    ConnectedStart.JointExistenceWithGapConnected :=
  LevelChain.jointExistenceWithGapConnected_of_chains (familyChains_of_spatialFrom h)

/-- The steps on every torus ask more than the steps on large tori. -/
theorem familySpatialChainsFrom_of_all (h : FamilySpatialChains) : FamilySpatialChainsFrom := by
  intro g hg hc
  obtain ⟨Cv, a, hCv, ha, hT, hch⟩ := h g hg hc
  refine ⟨Cv, a, hCv, ha, hT, fun C hm => ?_⟩
  obtain ⟨Cl, al, b₁, j, β, hCl, hal, hb0, hb₁, h0, hj, hnn, hS⟩ := hch C hm
  exact ⟨Cl, al, b₁, j, β, fun _ => 0, hCl, hal, hb0, hb₁, h0, hj, hnn, fun k hk n _ h3 => hS k hk n h3⟩

end YangMills.ChainStep
