import YMGap.WilsonFlip
import YMGap.PeriodRateConnected

/-!
# The compression door: block down the ladder to the flip's base (2026-11-23)

Tom, 2026-11-22/23: "strong should be the flip and the weak the half step rotation"; "its the wick rotation, spatial
blocking its compressing dimensions and going down the e8 ladders.. we should have this"; "Build compression door".

## What the record has, and the shape it gives

* **The half-step rotation is the Wick rotation.** Two half-steps `1 + i` are `(1 + i)² = 2i`: one doubling of the
  torus and a quarter turn (`HalfStepClock`: "two half-steps double the torus and turn it a quarter turn";
  `ProofPath` Part III, `quarterTurn`: the `ℤ/4` of the corner `i`, the Wick rotation `η ↦ iη`). On their
  four-period torus the quarter turn is a relabelling of the axes, which the partition functions do not see
  (`TorusSymmetry.torusL_perm`). So two half-step rotations compress the own-period torus by two in every direction,
  space and time together. `LadderGap`: the gap is the unrotated value minus the Wick-rotated one
  (`gap_eq_rot_sub_wick`), the contraction off the vacuum `2√q/(q + 1) = sech(½ log q)` (`contraction_eq_sech`).
* **Spatial blocking goes down the `E₈` ladder.** `E8Block`, `H4Fold` (`par_down`: the squeeze), `E8Touch` (the
  propagator falls by `φ⁻⁴` per level), `PlaquetteLevels` (at coupling `β` one kinetic step is
  `levelsPerStep(letter β) = log(1/letter)/log φ` levels: few at weak coupling, many at strong), `ProofPath` Parts II
  and V (the squeeze, a boost of rapidity `2 log φ` per level).
* **The pattern is rh-lean's `compress_to_base`** (`intake/raw/plans_2026-11-07/kerr_complex_time`, "the signal
  compresses going down"): compress until the base, where a sealed theorem applies. Here the base is the flip
  (`WilsonFlip`): for `18 tanh β < 1`, every gauge group, the own-period time defect decays.

## What is here

* `P g β n`: the time defect at the torus's own period, side `n`, coupling `β`.
* **`CompressionAt g R`** (open): one compression, two half-step rotations, does not lower the defect:
  `P_β(2n) ≤ P_{R β}(n)`, with `R β ≥ 0` the blocked coupling. `compression_iterate`: `P_β(2ʲ n) ≤ P_{Rʲ β}(n)`.
* **`DescentAt g R b₁ c`** (open): along every family of `g`, at all large lattices the side is `2ʲ m`, `m ≥ 2`, the
  `j` compressions bring the coupling to at most `b₁`, and the coarse side `m` is at least `c` times the physical
  period: the descent down the ladder reaches the base within a bounded physical scale (asymptotic freedom read as a
  count of blockings).
* **`doublingDefect_le_uniform`**, **`timeDefect_le_uniform`** (proved): on the base `[0, b₁]`, `18 tanh b₁ < 1`, one
  `K e^{−r n}` for every coupling.
* **`periodRateAt_of_compression`**: compression, descent and the base give `PeriodRateConnected.PeriodRateAt g`;
  **`jointExistenceWithGapAt_of_compression`**: the terminal at `g`; `FamilyCompression`,
  **`jointExistenceWithGapConnected_of_compression`**: at every simple connected group;
  `familyPeriodRateConnected_of_compression`.
* **`stiffDecorrelationAt_of_aboveFlip`**: P3 of the proof path is open only above the flip's range (it was
  `StrongRange.stiffDecorrelationAt_of_aboveRange`, above `β ≈ 3.9·10⁻³`).

**A prime blocking scale, with vacuum corrections in powers of `φ`** (Tom, 2026-11-23: "I think the prime exponent will
change and we'll be adding vaccume corrections with phi^exponents"; "Build it").
* **`CompressionCorrAt g q R C a`** (open): blocking by `q` (two half-steps of norm `q`, `α` and its conjugate, are the
  scalar block `q`), up to the vacuum's finite-size term written as a power of `φ` in the coarse side:
  `P_β(q n) ≤ P_{Rβ}(n) + C φ^{−a n}`. `DescentQAt` is `DescentAt` with `qʲ` in place of `2ʲ`.
* **`corr_iterate`**: `P_β(qʲ n) ≤ P_{Rʲβ}(n) + Σ_{i<j} C φ^{−a qⁱ n}`. **`corr_sum_le`**: for `q ≥ 2` and
  `φ^{−a n} ≤ 1/2` the corrections add up to at most `2 C φ^{−a n}`, whatever the number of compressions: they fall
  geometrically along the descent, the side growing by `q` at each step.
* **`periodRateAt_of_compressionCorr`**, **`jointExistenceWithGapAt_of_compressionCorr`**, `FamilyCompressionCorr`,
  **`jointExistenceWithGapConnected_of_compressionCorr`**: the door closes with the corrections, the rate
  `min(r, a log φ)` from the base and the corrections together.
* `compressionCorr_of_compression`, `descentQ_of_descent`, `familyCompressionCorr_of_compression`: the first door is
  the case `q = 2`, `C = 0`; the corrected statement asks less.

## What it does not do

The compression and the descent are the renormalisation group, and both are open. The compression asks that the
blocked theory at the blocked coupling carries at least the fine defect; with the exact effective action this is an
equality, with the Wilson action it is the open comparison of their kernel with its blocking (the step that is open in
rh-lean too: coming back up from the base). The descent asks that their coupling reaches the flip's range
(`β < log(19/17)/2`) after a number of blockings no more than `log₂` of the inverse spacing plus a constant; at weak
coupling the running is logarithmic (physics, not Lean), so this is asymptotic freedom carried through the crossover.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.CompressionDoor

open MeasureTheory Filter
open YM YM.Lattice YM.Wilson YM.Slice YangMills.SliceGaussLaw YangMills.StiffnessDoor
open YangMills.WilsonFlip YangMills.ConnectedStart

variable {g : GaugeGroup}

/-- The time defect at the torus's own period: side `n`, time period `n` and `2n`, coupling `β`. -/
def P (g : GaugeGroup) (β : ℝ) (n : Side) : ℝ :=
  SliceDoubling.defect (G := g.core) (n := n) YM.timeAxis β (n : ℕ)

/-! ## 1. The compression -/

/-- **One compression** (open): blocking the own-period torus by two in every direction (two half-step rotations; the
quarter turn is a relabelling of the axes) at the blocked coupling `R β` does not lower the time defect. -/
def CompressionAt (g : GaugeGroup) (R : ℝ → ℝ) : Prop :=
  ∀ β : ℝ, 0 ≤ β → 0 ≤ R β ∧ ∀ n : Side, P g β (2 * n) ≤ P g (R β) n

lemma iterate_nonneg {R : ℝ → ℝ} (hR : CompressionAt g R) (j : ℕ) {β : ℝ} (hβ : 0 ≤ β) : 0 ≤ R^[j] β := by
  induction j with
  | zero => exact hβ
  | succ j ih => rw [Function.iterate_succ_apply']; exact (hR _ ih).1

/-- **`j` compressions**: `P_β(2ʲ n) ≤ P_{Rʲ β}(n)`. -/
theorem compression_iterate {R : ℝ → ℝ} (hR : CompressionAt g R) (j : ℕ) :
    ∀ {β : ℝ}, 0 ≤ β → ∀ n : Side, P g β (2 ^ j * n) ≤ P g (R^[j] β) n := by
  induction j with
  | zero => intro β _ n; simp
  | succ j ih =>
    intro β hβ n
    have e : (2 : ℕ+) ^ (j + 1) * n = 2 ^ j * (2 * n) := by rw [pow_succ, mul_assoc]
    rw [e, Function.iterate_succ_apply']
    exact (ih hβ (2 * n)).trans ((hR _ (iterate_nonneg hR j hβ)).2 n)

/-! ## 2. The base, uniformly -/

/-- **The base, one constant for the whole range**: for `0 ≤ b₁` with `18 tanh b₁ < 1`, one `K e^{−r n}` bounds the
doubling defect at every coupling in `[0, b₁]`. -/
theorem doublingDefect_le_uniform {b₁ : ℝ} (hb0 : 0 ≤ b₁) (hb₁ : 18 * Real.tanh b₁ < 1) :
    ∃ K r : ℝ, 0 < K ∧ 0 < r ∧ ∀ β : ℝ, 0 ≤ β → β ≤ b₁ →
      ∀ n : ℕ+, 2 ≤ n.val → |doublingDefect g n β| ≤ K * Real.exp (-(r * n.val)) := by
  set t := Real.tanh b₁ with ht
  have ht0 : 0 ≤ t := tanh_nonneg' hb0
  set lam := 2 / (1 + 18 * t) with hlam
  have hden : 0 < 1 + 18 * t := by linarith
  have hlam1 : 1 < lam := by
    rw [hlam, lt_div_iff₀ hden]
    linarith
  have hα : 18 * lam * t < 1 := by
    have e : 18 * lam * t = 36 * t / (1 + 18 * t) := by
      rw [hlam]
      field_simp
      ring
    rw [e, div_lt_one hden]
    linarith
  set s := Real.log lam with hs
  have hs0 : 0 < s := Real.log_pos hlam1
  set C := 3072 * (b₁ + 1) * (384 / (s / 2) ^ 4) * Real.exp (5 * s / 2) with hC
  refine ⟨C, s / 4, by positivity, by positivity, fun β hβ hβb n hn => ?_⟩
  have hαβ : 18 * lam * Real.tanh β < 1 := by
    have h1 := tanh_le_tanh hβb
    have h2 : 0 ≤ 18 * lam := by linarith
    nlinarith
  have hD := abs_doublingDefect_le_flip (g := g) n hn hβ hlam1.le hαβ
  set k := (n.val - 2) / 2 - 1 with hk
  have hkn : (n.val : ℝ) - 5 ≤ 2 * k := by
    have h1 : n.val ≤ 2 * k + 5 := by omega
    have h2 : (n.val : ℝ) ≤ 2 * k + 5 := by exact_mod_cast h1
    linarith
  have hlamk : lam ^ k = Real.exp (k * s) := by
    rw [hs, Real.exp_nat_mul, Real.exp_log (by linarith)]
  have hn4 := StrongRange.pow_four_le (half_pos hs0) (Nat.cast_nonneg (n.val) : (0 : ℝ) ≤ n.val)
  have hexp : Real.exp (s / 2 * n.val / 2) / Real.exp (k * s)
      ≤ Real.exp (5 * s / 2) * Real.exp (-(s / 4 * n.val)) := by
    rw [div_eq_mul_inv, ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hkn hs0.le])
  rw [hlamk] at hD
  have hb1 : β ≤ b₁ + 1 := by linarith
  calc |doublingDefect g n β| ≤ 3072 * β * (n.val : ℝ) ^ 4 / Real.exp (k * s) := hD
    _ ≤ 3072 * (b₁ + 1) * (384 / (s / 2) ^ 4 * Real.exp (s / 2 * n.val / 2)) / Real.exp (k * s) := by
        gcongr
    _ = 3072 * (b₁ + 1) * (384 / (s / 2) ^ 4) * (Real.exp (s / 2 * n.val / 2) / Real.exp (k * s)) := by ring
    _ ≤ 3072 * (b₁ + 1) * (384 / (s / 2) ^ 4) * (Real.exp (5 * s / 2) * Real.exp (-(s / 4 * n.val))) := by
        gcongr
    _ = C * Real.exp (-(s / 4 * n.val)) := by rw [hC]; ring

/-- **The base for the time defect**, uniformly on `[0, b₁]`. -/
theorem timeDefect_le_uniform {b₁ : ℝ} (hb0 : 0 ≤ b₁) (hb₁ : 18 * Real.tanh b₁ < 1) :
    ∃ K r : ℝ, 0 < K ∧ 0 < r ∧ ∀ β : ℝ, 0 ≤ β → β ≤ b₁ →
      ∀ n : Side, 2 ≤ n.val → P g β n ≤ K * Real.exp (-(r * n.val)) := by
  obtain ⟨K, r, hK, hr, hD⟩ := doublingDefect_le_uniform (g := g) hb0 hb₁
  refine ⟨2 * K, r, by positivity, hr, fun β hβ hβb n hn => ?_⟩
  have h1 := StrongThermal.timeDefect_le_two_doublingDefect (g := g) n hβ
  have h2 := (le_abs_self _).trans (hD β hβ hβb n hn)
  show SliceDoubling.defect (G := g.core) (n := n) YM.timeAxis β (n : ℕ) ≤ _
  linarith

/-! ## 3. The descent and the door -/

/-- **The descent reaches the base** (open): along every family of `g` at kernel penalty one, with their history, at
all large lattices the side is `2ʲ m` with `m ≥ 2`, the `j` compressions bring the coupling to at most `b₁`, and the
coarse side is at least `c` times the physical period. -/
def DescentAt (g : GaugeGroup) (R : ℝ → ℝ) (b₁ c : ℝ) : Prop :=
  ∀ C : YM.Family g.core, C.Makes → C.path.levels.clock.kernel.penalty = 1 →
    ∀ (o : YM.Extraction.Order) (S : YM.Table C.book), YM.Spec.Final C o S →
      ∀ᶠ x in o.fuse, ∃ (j : ℕ) (m : ℕ+), C.side x.1 x.2 = 2 ^ j * m ∧ 2 ≤ m.val ∧
        R^[j] (C.beta x.1 x.2) ≤ b₁ ∧ c * (((C.S.period x.2 : ℕ+) : ℕ) : ℝ) ≤ m.val

/-- **The compression door at one group**: compression, descent to the base, and the flip's base give the own-period
defect with a rate along every family of `g`. -/
theorem periodRateAt_of_compression {R : ℝ → ℝ} {b₁ c : ℝ} (hb0 : 0 ≤ b₁) (hb₁ : 18 * Real.tanh b₁ < 1)
    (hc : 0 < c) (hR : CompressionAt g R) (hD : DescentAt g R b₁ c) : PeriodRateConnected.PeriodRateAt g := by
  obtain ⟨K, r, hK, hr, hbase⟩ := timeDefect_le_uniform (g := g) hb0 hb₁
  intro C hm hpen o S F
  have hrc : 0 < r * c := mul_pos hr hc
  obtain ⟨P₀, hP₀⟩ := exists_nat_gt (2 * Real.log K / (r * c))
  refine ⟨r * c / 2, by positivity, ?_⟩
  filter_upwards [hD C hm hpen o S F, YangMills.eventually_period_ge C o P₀] with x hx hper
  obtain ⟨j, m, hside, hm2, hRj, hcm⟩ := hx
  have hβ : 0 ≤ C.beta x.1 x.2 := TimeDefectRoute.beta_nonneg hm x.1 x.2
  set Pp : ℝ := (((C.S.period x.2 : ℕ+) : ℕ) : ℝ) with hPp
  have hP1 : periodDefect C x = P g (C.beta x.1 x.2) (2 ^ j * m) := by
    show P g (C.beta x.1 x.2) (C.side x.1 x.2) = _
    rw [hside]
  have hP2 := compression_iterate hR j hβ m
  have hP3 := hbase _ (iterate_nonneg hR j hβ) hRj m hm2
  have hP4 : K * Real.exp (-(r * m.val)) ≤ K * Real.exp (-(r * c * Pp)) := by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hK.le
    have := mul_le_mul_of_nonneg_left hcm hr.le
    nlinarith
  have hP5 : K * Real.exp (-(r * c * Pp)) ≤ Real.exp (-(r * c / 2 * Pp)) := by
    have hper' : (P₀ : ℝ) ≤ Pp := by rw [hPp]; exact_mod_cast hper
    have hlogK : Real.log K ≤ r * c / 2 * Pp := by
      have h1 := (div_lt_iff₀ hrc).mp hP₀
      nlinarith
    calc K * Real.exp (-(r * c * Pp)) = Real.exp (Real.log K + -(r * c * Pp)) := by
          rw [Real.exp_add, Real.exp_log hK]
      _ ≤ Real.exp (-(r * c / 2 * Pp)) := Real.exp_le_exp.mpr (by linarith)
  rw [hP1]
  calc P g (C.beta x.1 x.2) (2 ^ j * m) ≤ P g (R^[j] (C.beta x.1 x.2)) m := hP2
    _ ≤ K * Real.exp (-(r * m.val)) := hP3
    _ ≤ K * Real.exp (-(r * c * Pp)) := hP4
    _ ≤ Real.exp (-(r * c / 2 * Pp)) := hP5

/-- **The terminal at one group, through the compression door.** -/
theorem jointExistenceWithGapAt_of_compression (hg : g.IsSimple) {R : ℝ → ℝ} {b₁ c : ℝ} (hb0 : 0 ≤ b₁)
    (hb₁ : 18 * Real.tanh b₁ < 1) (hc : 0 < c) (hR : CompressionAt g R) (hD : DescentAt g R b₁ c) :
    JointExistenceWithGapAt g :=
  PeriodRateConnected.jointExistenceWithGapAt_of_periodRateAt g hg (periodRateAt_of_compression hb0 hb₁ hc hR hD)

/-- **The compression, for every simple connected group** (open): a blocked coupling with the compression, and a
descent to a base inside the flip's range within a bounded physical scale. -/
def FamilyCompression : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ConnectedGroup g →
    ∃ (R : ℝ → ℝ) (b₁ c : ℝ), 0 ≤ b₁ ∧ 18 * Real.tanh b₁ < 1 ∧ 0 < c ∧ CompressionAt g R ∧ DescentAt g R b₁ c

/-- **It gives the one open statement for connected groups.** -/
theorem familyPeriodRateConnected_of_compression (h : FamilyCompression) :
    PeriodRateConnected.FamilyPeriodRateConnected := by
  intro g hg hc
  obtain ⟨R, b₁, c, hb0, hb₁, hc0, hR, hD⟩ := h g hg hc
  exact periodRateAt_of_compression hb0 hb₁ hc0 hR hD

/-- **The compression door: the terminal at every simple connected group.** -/
theorem jointExistenceWithGapConnected_of_compression (h : FamilyCompression) :
    JointExistenceWithGapConnected :=
  PeriodRateConnected.jointExistenceWithGapConnected_of_periodRate (familyPeriodRateConnected_of_compression h)


/-! ## 4. P3 above the flip's range -/

/-- **P3 is open only above the flip's range.** For `0 ≤ b₁` with `18 tanh b₁ < 1` there are `Y₀` and `K₀` such that,
for every `Y ≥ max 1 Y₀`: if cells of side `m` with stiffness `θ` give the decay of the doubling defect at every
coupling above `b₁`, then `StiffDecorrelationAt` holds at every coupling, with the constant `max K K₀`. -/
theorem stiffDecorrelationAt_of_aboveFlip {b₁ : ℝ} (hb0 : 0 ≤ b₁) (hb₁ : 18 * Real.tanh b₁ < 1) :
    ∃ Y₀ K₀ : ℝ, ∀ {θ Y K : ℝ}, 1 ≤ Y → Y₀ ≤ Y →
      (∀ β : ℝ, 0 ≤ β → b₁ < β → ∀ m : ℕ, 2 ≤ m → StiffnessIteration.StiffAt g β m θ →
        ∀ n : YM.Lattice.Side, Y * m ≤ ((n : ℕ) : ℝ) →
          doublingDefect g n β ≤ K * Real.exp (-(((n : ℕ) : ℝ) / (Y * m)))) →
      StiffnessIteration.StiffDecorrelationAt g (fun _ => θ) (fun _ => Y) (max K K₀) := by
  obtain ⟨K₀, r, hK, hr, hD⟩ := doublingDefect_le_uniform (g := g) hb0 hb₁
  refine ⟨1 / r, K₀, fun {θ Y K} hY hYr h => ?_⟩
  intro β hβ m hm hst n hn
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hYm : 0 < Y * m := by nlinarith
  have hE0 : 0 ≤ Real.exp (-(((n : ℕ) : ℝ) / (Y * m))) := (Real.exp_pos _).le
  by_cases hb : β ≤ b₁
  · have hn2 : 2 ≤ (n : ℕ) := by
      have : (2 : ℝ) ≤ ((n : ℕ) : ℝ) := by nlinarith
      exact_mod_cast this
    have hDn := hD β hβ hb n hn2
    have hrY : 1 ≤ r * Y := by
      rw [div_le_iff₀ hr] at hYr
      linarith
    have hexp : Real.exp (-(r * ((n : ℕ) : ℝ))) ≤ Real.exp (-(((n : ℕ) : ℝ) / (Y * m))) := by
      refine Real.exp_le_exp.mpr (neg_le_neg ?_)
      rw [div_le_iff₀ hYm]
      have hn0 : (0 : ℝ) ≤ ((n : ℕ) : ℝ) := Nat.cast_nonneg _
      have h1 : 1 ≤ r * (Y * m) := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h1 hn0]
    calc doublingDefect g n β ≤ |doublingDefect g n β| := le_abs_self _
      _ ≤ K₀ * Real.exp (-(r * n.val)) := hDn
      _ ≤ K₀ * Real.exp (-(((n : ℕ) : ℝ) / (Y * m))) := mul_le_mul_of_nonneg_left hexp hK.le
      _ ≤ max K K₀ * Real.exp (-(((n : ℕ) : ℝ) / (Y * m))) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hE0
  · push Not at hb
    exact (h β hβ hb m hm hst n hn).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hE0)


/-! ## 5. A prime blocking scale, with vacuum corrections in powers of `φ` -/

/-- One vacuum correction, `C φ^{−a k}` at the coarse side `k`. -/
def corr (C a : ℝ) (k : Side) : ℝ := C * Real.goldenRatio ^ (-(a * ((k : ℕ) : ℝ)))

/-- **One compression by a blocking scale `q`, with a vacuum correction** (open). Two half-steps of norm `q`, `α` and
its conjugate, are the scalar block `q` (`E8Block.Oct.conj_mul_mul`); the blocked torus at the blocked coupling carries
the fine defect up to the vacuum's finite-size term, written as a power of `φ` in the coarse side:
`P_β(q n) ≤ P_{Rβ}(n) + C φ^{−a n}`. At `q = 2`, `C = 0` it is `CompressionAt` (`compressionCorr_of_compression`). -/
def CompressionCorrAt (g : GaugeGroup) (q : ℕ+) (R : ℝ → ℝ) (C a : ℝ) : Prop :=
  ∀ β : ℝ, 0 ≤ β → 0 ≤ R β ∧ ∀ n : Side, P g β (q * n) ≤ P g (R β) n + corr C a n

lemma iterate_nonneg_corr {q : ℕ+} {R : ℝ → ℝ} {C a : ℝ} (hR : CompressionCorrAt g q R C a) (j : ℕ) {β : ℝ}
    (hβ : 0 ≤ β) : 0 ≤ R^[j] β := by
  induction j with
  | zero => exact hβ
  | succ j ih => rw [Function.iterate_succ_apply']; exact (hR _ ih).1

/-- **`j` compressions, with their corrections**: `P_β(qʲ n) ≤ P_{Rʲβ}(n) + Σ_{i<j} C φ^{−a qⁱ n}`. -/
theorem corr_iterate {q : ℕ+} {R : ℝ → ℝ} {C a : ℝ} (hR : CompressionCorrAt g q R C a) (j : ℕ) :
    ∀ {β : ℝ}, 0 ≤ β → ∀ n : Side,
      P g β (q ^ j * n) ≤ P g (R^[j] β) n + ∑ i ∈ Finset.range j, corr C a (q ^ i * n) := by
  induction j with
  | zero => intro β _ n; simp
  | succ j ih =>
    intro β hβ n
    have e : q ^ (j + 1) * n = q ^ j * (q * n) := by rw [pow_succ, mul_assoc]
    have h1 := ih hβ (q * n)
    have h2 := (hR _ (iterate_nonneg_corr hR j hβ)).2 n
    have hsum : ∑ i ∈ Finset.range j, corr C a (q ^ (i + 1) * n)
        = ∑ i ∈ Finset.range j, corr C a (q ^ i * (q * n)) :=
      Finset.sum_congr rfl fun i _ => by rw [pow_succ, mul_assoc]
    rw [e, Function.iterate_succ_apply', Finset.sum_range_succ', hsum, pow_zero, one_mul]
    linarith

lemma succ_le_two_pow (i : ℕ) : i + 1 ≤ 2 ^ i := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ]; omega

/-- **The corrections along the descent add up to at most twice the last one**: for `q ≥ 2`, `C ≥ 0`, `a > 0` and
`φ^{−a n} ≤ 1/2`, `Σ_{i<j} C φ^{−a qⁱ n} ≤ 2 C φ^{−a n}`, whatever the number `j` of compressions. -/
theorem corr_sum_le {q : ℕ+} (hq : 2 ≤ (q : ℕ)) {C a : ℝ} (hC : 0 ≤ C) (ha : 0 < a) (n : Side) (j : ℕ)
    (hρ : Real.goldenRatio ^ (-(a * ((n : ℕ) : ℝ))) ≤ 1 / 2) :
    ∑ i ∈ Finset.range j, corr C a (q ^ i * n) ≤ 2 * C * Real.goldenRatio ^ (-(a * ((n : ℕ) : ℝ))) := by
  set ρ := Real.goldenRatio ^ (-(a * ((n : ℕ) : ℝ))) with hρdef
  have hφ : 1 ≤ Real.goldenRatio := Real.one_lt_goldenRatio.le
  have hφ0 : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hρ0 : 0 ≤ ρ := (Real.rpow_pos_of_pos hφ0 _).le
  have hterm : ∀ i, corr C a (q ^ i * n) ≤ C * ρ ^ (i + 1) := by
    intro i
    unfold corr
    refine mul_le_mul_of_nonneg_left ?_ hC
    have hqi : i + 1 ≤ (q : ℕ) ^ i := (succ_le_two_pow i).trans (Nat.pow_le_pow_left hq i)
    have hqi' : ((i : ℝ) + 1) ≤ ((q : ℕ) : ℝ) ^ i := by exact_mod_cast hqi
    have hcast : (((q ^ i * n : ℕ+) : ℕ) : ℝ) = ((q : ℕ) : ℝ) ^ i * ((n : ℕ) : ℝ) := by
      rw [PNat.mul_coe, PNat.pow_coe]
      push_cast
      ring
    have hpow : (Real.goldenRatio ^ (-(a * ((n : ℕ) : ℝ)))) ^ (i + 1)
        = Real.goldenRatio ^ (-(a * ((n : ℕ) : ℝ)) * ((i : ℝ) + 1)) := by
      rw [Real.rpow_mul hφ0.le]
      norm_cast
    rw [hcast, hρdef, hpow]
    refine Real.rpow_le_rpow_of_exponent_le hφ ?_
    have hn0 : (0 : ℝ) ≤ ((n : ℕ) : ℝ) := Nat.cast_nonneg _
    have h1 := mul_le_mul_of_nonneg_right hqi' (mul_nonneg ha.le hn0)
    linarith
  have hgeom : ∑ i ∈ Finset.range j, ρ ^ i ≤ 2 := by
    rw [geom_sum_eq (show ρ ≠ 1 by linarith), div_le_iff_of_neg (by linarith)]
    nlinarith [pow_nonneg hρ0 j]
  calc ∑ i ∈ Finset.range j, corr C a (q ^ i * n) ≤ ∑ i ∈ Finset.range j, C * ρ ^ (i + 1) :=
        Finset.sum_le_sum fun i _ => hterm i
    _ = C * ρ * ∑ i ∈ Finset.range j, ρ ^ i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ C * ρ * 2 := mul_le_mul_of_nonneg_left hgeom (mul_nonneg hC hρ0)
    _ = 2 * C * ρ := by ring

/-- **The descent at the scale `q`** (open): at all large lattices of every family of `g`, the side is `qʲ m`, `m ≥ 2`,
`j` compressions bring the coupling to at most `b₁`, and `m ≥ c ·` physical period. -/
def DescentQAt (g : GaugeGroup) (q : ℕ+) (R : ℝ → ℝ) (b₁ c : ℝ) : Prop :=
  ∀ C : YM.Family g.core, C.Makes → C.path.levels.clock.kernel.penalty = 1 →
    ∀ (o : YM.Extraction.Order) (S : YM.Table C.book), YM.Spec.Final C o S →
      ∀ᶠ x in o.fuse, ∃ (j : ℕ) (m : ℕ+), C.side x.1 x.2 = q ^ j * m ∧ 2 ≤ m.val ∧
        R^[j] (C.beta x.1 x.2) ≤ b₁ ∧ c * (((C.S.period x.2 : ℕ+) : ℕ) : ℝ) ≤ m.val

/-- **The compression door with a prime scale and vacuum corrections, at one group.** -/
theorem periodRateAt_of_compressionCorr {q : ℕ+} (hq : 2 ≤ (q : ℕ)) {R : ℝ → ℝ} {Cv a b₁ c : ℝ}
    (hCv : 0 ≤ Cv) (ha : 0 < a) (hb0 : 0 ≤ b₁) (hb₁ : 18 * Real.tanh b₁ < 1) (hc : 0 < c)
    (hR : CompressionCorrAt g q R Cv a) (hD : DescentQAt g q R b₁ c) : PeriodRateConnected.PeriodRateAt g := by
  obtain ⟨K, r, hK, hr, hbase⟩ := timeDefect_le_uniform (g := g) hb0 hb₁
  have hlogφ : 0 < Real.log Real.goldenRatio := Real.log_pos Real.one_lt_goldenRatio
  set s := a * Real.log Real.goldenRatio with hs
  have hs0 : 0 < s := mul_pos ha hlogφ
  set r' := min r s with hr'
  have hr'0 : 0 < r' := lt_min hr hs0
  set K' := K + 2 * Cv with hK'
  have hK'0 : 0 < K' := by rw [hK']; linarith
  intro C hm hpen o S F
  have hrc : 0 < r' * c := mul_pos hr'0 hc
  have hsc : 0 < s * c := mul_pos hs0 hc
  obtain ⟨P₀, hP₀⟩ := exists_nat_gt (max (2 * Real.log K' / (r' * c)) (Real.log 2 / (s * c)))
  refine ⟨r' * c / 2, by positivity, ?_⟩
  filter_upwards [hD C hm hpen o S F, YangMills.eventually_period_ge C o P₀] with x hx hper
  obtain ⟨j, m, hside, hm2, hRj, hcm⟩ := hx
  have hβ : 0 ≤ C.beta x.1 x.2 := TimeDefectRoute.beta_nonneg hm x.1 x.2
  set Pp : ℝ := (((C.S.period x.2 : ℕ+) : ℕ) : ℝ) with hPp
  have hper' : (P₀ : ℝ) ≤ Pp := by rw [hPp]; exact_mod_cast hper
  set mm : ℝ := ((m : ℕ) : ℝ) with hmm
  have hmm0 : 0 ≤ mm := Nat.cast_nonneg _
  have hcm' : c * Pp ≤ mm := hcm
  have hρeq : Real.goldenRatio ^ (-(a * mm)) = Real.exp (-(s * mm)) := by
    rw [Real.rpow_def_of_pos Real.goldenRatio_pos, hs]
    congr 1
    ring
  have hρ : Real.goldenRatio ^ (-(a * mm)) ≤ 1 / 2 := by
    rw [hρeq]
    have h1 : Real.log 2 / (s * c) < P₀ := lt_of_le_of_lt (le_max_right _ _) hP₀
    have h2 : Real.log 2 < s * c * Pp := by
      rw [div_lt_iff₀ hsc] at h1
      have := mul_le_mul_of_nonneg_right hper' hsc.le
      linarith
    have h3 : s * c * Pp ≤ s * mm := by
      have := mul_le_mul_of_nonneg_left hcm' hs0.le
      linarith
    calc Real.exp (-(s * mm)) ≤ Real.exp (-(Real.log 2)) := Real.exp_le_exp.mpr (by linarith)
      _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have hP1 : periodDefect C x = P g (C.beta x.1 x.2) (q ^ j * m) := by
    show P g (C.beta x.1 x.2) (C.side x.1 x.2) = _
    rw [hside]
  have hP2 := corr_iterate hR j hβ m
  have hP3 := hbase _ (iterate_nonneg_corr hR j hβ) hRj m hm2
  have hP4 := corr_sum_le hq hCv ha m j hρ
  rw [hρeq] at hP4
  have hA : Real.exp (-(r * mm)) ≤ Real.exp (-(r' * mm)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left r s) hmm0))
  have hB : Real.exp (-(s * mm)) ≤ Real.exp (-(r' * mm)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right r s) hmm0))
  have hC : K' * Real.exp (-(r' * mm)) ≤ K' * Real.exp (-(r' * c * Pp)) := by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hK'0.le
    have := mul_le_mul_of_nonneg_left hcm' hr'0.le
    linarith
  have hE : K' * Real.exp (-(r' * c * Pp)) ≤ Real.exp (-(r' * c / 2 * Pp)) := by
    have hlogK : Real.log K' ≤ r' * c / 2 * Pp := by
      have h1 := (div_lt_iff₀ hrc).mp (lt_of_le_of_lt (le_max_left _ _) hP₀)
      have := mul_le_mul_of_nonneg_right hper' hrc.le
      linarith
    calc K' * Real.exp (-(r' * c * Pp)) = Real.exp (Real.log K' + -(r' * c * Pp)) := by
          rw [Real.exp_add, Real.exp_log hK'0]
      _ ≤ Real.exp (-(r' * c / 2 * Pp)) := Real.exp_le_exp.mpr (by linarith)
  rw [hP1]
  calc P g (C.beta x.1 x.2) (q ^ j * m)
      ≤ P g (R^[j] (C.beta x.1 x.2)) m + ∑ i ∈ Finset.range j, corr Cv a (q ^ i * m) := hP2
    _ ≤ K * Real.exp (-(r * mm)) + 2 * Cv * Real.exp (-(s * mm)) := add_le_add hP3 hP4
    _ ≤ K * Real.exp (-(r' * mm)) + 2 * Cv * Real.exp (-(r' * mm)) :=
        add_le_add (mul_le_mul_of_nonneg_left hA hK.le) (mul_le_mul_of_nonneg_left hB (by positivity))
    _ = K' * Real.exp (-(r' * mm)) := by rw [hK']; ring
    _ ≤ K' * Real.exp (-(r' * c * Pp)) := hC
    _ ≤ Real.exp (-(r' * c / 2 * Pp)) := hE

/-- **The terminal at one group, through the corrected door.** -/
theorem jointExistenceWithGapAt_of_compressionCorr (hg : g.IsSimple) {q : ℕ+} (hq : 2 ≤ (q : ℕ)) {R : ℝ → ℝ}
    {Cv a b₁ c : ℝ} (hCv : 0 ≤ Cv) (ha : 0 < a) (hb0 : 0 ≤ b₁) (hb₁ : 18 * Real.tanh b₁ < 1) (hc : 0 < c)
    (hR : CompressionCorrAt g q R Cv a) (hD : DescentQAt g q R b₁ c) : JointExistenceWithGapAt g :=
  PeriodRateConnected.jointExistenceWithGapAt_of_periodRateAt g hg
    (periodRateAt_of_compressionCorr hq hCv ha hb0 hb₁ hc hR hD)

/-- **The corrected compression, for every simple connected group** (open): a blocking scale `q ≥ 2`, a blocked
coupling, corrections `C φ^{−a n}`, and a descent to a base in the flip's range. -/
def FamilyCompressionCorr : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ConnectedGroup g →
    ∃ (q : ℕ+) (R : ℝ → ℝ) (Cv a b₁ c : ℝ), 2 ≤ (q : ℕ) ∧ 0 ≤ Cv ∧ 0 < a ∧ 0 ≤ b₁ ∧ 18 * Real.tanh b₁ < 1 ∧
      0 < c ∧ CompressionCorrAt g q R Cv a ∧ DescentQAt g q R b₁ c

theorem familyPeriodRateConnected_of_compressionCorr (h : FamilyCompressionCorr) :
    PeriodRateConnected.FamilyPeriodRateConnected := by
  intro g hg hc
  obtain ⟨q, R, Cv, a, b₁, c, hq, hCv, ha, hb0, hb₁, hc0, hR, hD⟩ := h g hg hc
  exact periodRateAt_of_compressionCorr hq hCv ha hb0 hb₁ hc0 hR hD

/-- **The corrected compression door: the terminal at every simple connected group.** -/
theorem jointExistenceWithGapConnected_of_compressionCorr (h : FamilyCompressionCorr) :
    JointExistenceWithGapConnected :=
  PeriodRateConnected.jointExistenceWithGapConnected_of_periodRate (familyPeriodRateConnected_of_compressionCorr h)

/-- **The first door is the case `q = 2`, no correction.** -/
theorem compressionCorr_of_compression {R : ℝ → ℝ} (hR : CompressionAt g R) (a : ℝ) :
    CompressionCorrAt g 2 R 0 a := by
  intro β hβ
  refine ⟨(hR β hβ).1, fun n => ?_⟩
  simp only [corr, zero_mul, add_zero]
  exact (hR β hβ).2 n

theorem descentQ_of_descent {R : ℝ → ℝ} {b₁ c : ℝ} (hD : DescentAt g R b₁ c) : DescentQAt g 2 R b₁ c := hD

theorem familyCompressionCorr_of_compression (h : FamilyCompression) : FamilyCompressionCorr := by
  intro g hg hc
  obtain ⟨R, b₁, c, hb0, hb₁, hc0, hR, hD⟩ := h g hg hc
  exact ⟨2, R, 0, 1, b₁, c, by norm_num, le_rfl, one_pos, hb0, hb₁, hc0, compressionCorr_of_compression hR 1,
    descentQ_of_descent hD⟩

end YangMills.CompressionDoor
