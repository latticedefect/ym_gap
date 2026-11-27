import YMGap.BlockSimple
import YMGap.SO3Defect

/-!
# The stiffness line reaches the time half at every `ℤ_q`: the terminal at `SO(3) × ℤ_q` from `SO(3) ⊕ 1₄` alone
(2026-11-26)

Tom, 2026-11-26: "fold it down to z2", "Yes, attack it" (`CycleDoorQ.TimeHalfQ` at `SO(3)`), "you're missing the
dilation invarinat method".

## Where this comes from

**The fold to `ℤ/2`.** The 240 roots of `E₈` are two 600-cells (`H4Fold.fold_top_injective`); the 600-cell is the
binary icosahedral group `2I` of the 120 unit icosians; `2I` is 12 cosets of a cyclic `C₁₀` (the great decagons),
`C₁₀` is 5 antipodal pairs, and the bottom is the centre `{±1}`: `240 = 2 · 12 · 5 · 2` (checked on the icosians the
same day, scratch, not a theorem here). The centre's half of the block door is proved for every `q` along every family
(`CycleDoorQ.cycleInputQ`). What is left above it is the time defect of `SO(3) ⊕ 1₄` at the coupling `w₁β` of its
block, `CycleDoorQ.TimeHalfQ`. A finite group cannot stand in for `SO(3)` there: `YM.Gauge.Simple` asks two generators
with a nonzero bracket and a finite group has only `0` (`BlockSimple.lie_zero_of_finite`).

**The dilation-invariant method** is the stiffness line. The unit twist of `StiffnessIteration` (angle `1/m²` on every
plaquette of a cell of side `m`) has field energy independent of `m`: four-dimensional Yang–Mills is invariant under
dilation, as the two-dimensional Dirichlet energy is, and the iteration (the O(3) paper's Lemma "Stiffness iteration")
asks each dyadic scale to add `O(1)` to the variance of the current. `ModeGain` counts that the rotations of the sites
give no such gain in four dimensions; the twists of the plaquettes are the scale-free family. The line's output at one
group is uniform in the coupling: `SO3Defect.SOTimeMixing X K`, the time defect of `SO(3) ⊕ 1₄` on every cube of side
`n ≥ X(2β)` at most `K e^{−n/X(2β)}`, at every `β ≥ 0`, from `MixingExponent.PinnedMixingAt gaugeSO X K`
(`soMixing_of_pinnedSO`, `soTimeMixing_of_soMixing`). `SO3Defect` carried it to `SO(3) × ℤ/2` with the `ℤ/2` cycle
sums as a hypothesis; this file carries it to every `q`, at the coupling `w₁β` of the `SO(3)` block, and the `ℤ_q` half
is no longer asked.

## What is here

* **`timeHalfQ_of_soTimeMixing`**: `SOTimeMixing X K` and the mixing length at the coupling of the block along the
  families of `SO(3) × ℤ_q`, `MixingLengthAt (gaugeProd SO (ZqG q)) (b ↦ X(w₁ b))`, give `TimeHalfQ SO q` with rate
  `1/(2L)`: the proof of `SO3Defect.soTimeDefectAt_of_mixing` at the coupling `w₁β`.
* **`timeHalfQ_of_expMixing`**: with `X = C₀ e^{κb}` and `2κw₁ · slope < 1` the mixing length is
  `MixingExponent.mixingLengthAt_exp` at the exponent `κw₁`.
* **`jointExistenceWithGapAt_SOZq_of_soTimeMixing`**, **`jointExistenceWithGapAt_SOZq_of_expMixing`**,
  **`jointExistenceWithGapAt_SOZq_of_pinnedSO`**: the terminal at `SO(3) × ℤ_q`, every `q`, through
  `BlockSimple.jointExistenceWithGapAt_SOZq`.

## What it does not

`SOTimeMixing` is open: at the couplings of their families, above `6.5·10⁵`, it is the gap of `SO(3)` Yang–Mills on a
torus of side `n` at weak coupling. The stiffness line gives it from `StiffIterationAt` and `StiffDecorrelationAt`,
the paper's lemmas, open in four dimensions. The caution of `SO3Defect` on the exponential form stands: below the
exponent of the running it asks the defect to decay on a vanishing fraction of the physical unit; the door with a
general `X` (`timeHalfQ_of_soTimeMixing`) uses only `a · X(2w₁β) ≤ L`.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.StiffnessTimeQ

open Filter
open YM YM.Lattice
open YangMills.TwoComponent YangMills.MixingExponent YangMills.StiffnessDoor YangMills.BlockProduct
open YangMills.SO3Defect YangMills.SectorCyclesQ

/-- **The stiffness line at `SO(3) ⊕ 1₄` gives the time half at `SO(3) × ℤ_q`**: the time mixing of `SO(3) ⊕ 1₄` and
the mixing length at the coupling `w₁β` of its block, along the families of `SO(3) × ℤ_q`, give `TimeHalfQ SO q` with
rate `1/(2L)`. -/
theorem timeHalfQ_of_soTimeMixing (q : ℕ) [NeZero q] {X : ℝ → ℝ} {K : ℝ} (hM : SOTimeMixing X K)
    (hL : MixingLengthAt (SectorProductQ.gaugeProd SO (ZqG q)) (fun b => X (w₁ SO (ZqG q) * b))) :
    CycleDoorQ.TimeHalfQ SO q := by
  intro C hm _ o S F
  obtain ⟨L, hL0, hev⟩ := hL C hm o S F
  obtain ⟨P, hP⟩ := exists_nat_ge (max L (2 * L * Real.log (max K 1 / 1)))
  refine ⟨1 / (2 * L), by positivity, ?_⟩
  filter_upwards [hev, eventually_period_ge C o P] with x hx hper
  obtain ⟨hX0, hXL⟩ := hx
  have e2 : w₁ SO (ZqG q) * (2 * C.beta x.1 x.2) = 2 * (w₁ SO (ZqG q) * C.beta x.1 x.2) := by ring
  simp only [e2] at hX0 hXL
  have hβ := TimeDefectRoute.beta_nonneg hm x.1 x.2
  have hwβ : 0 ≤ w₁ SO (ZqG q) * C.beta x.1 x.2 := mul_nonneg (w_nonneg₁ SO (ZqG q)) hβ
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
  have hXn : X (2 * (w₁ SO (ZqG q) * C.beta x.1 x.2)) ≤ (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ) := by nlinarith
  have hmix := hM (w₁ SO (ZqG q) * C.beta x.1 x.2) hwβ (C.side x.1 x.2) hXn
  have h12 : C.S.a x.1 * (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ) / L
      ≤ (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ) / X (2 * (w₁ SO (ZqG q) * C.beta x.1 x.2)) := by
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

/-- **With the exponential mixing length**: below the exponent of the running at the coupling of the block,
`2κw₁ · slope < 1`, the mixing length is a theorem (`mixingLengthAt_exp` at the exponent `κw₁`), and the time mixing
of `SO(3) ⊕ 1₄` on the scale `C₀ e^{κb}` alone gives the time half at `SO(3) × ℤ_q`. -/
theorem timeHalfQ_of_expMixing (q : ℕ) [NeZero q] {C₀ κ K : ℝ} (hC₀ : 0 < C₀) (hκ : 0 ≤ κ)
    (hs : 2 * (κ * w₁ SO (ZqG q)) * (SectorProductQ.gaugeProd SO (ZqG q)).core.slopeConstant < 1)
    (hM : SOTimeMixing (expLength C₀ κ) K) : CycleDoorQ.TimeHalfQ SO q := by
  refine timeHalfQ_of_soTimeMixing q hM ?_
  have h := mixingLengthAt_exp (SectorProductQ.gaugeProd SO (ZqG q)) hC₀
    (mul_nonneg hκ (w_nonneg₁ SO (ZqG q))) hs
  have e : (fun b => expLength C₀ κ (w₁ SO (ZqG q) * b)) = expLength C₀ (κ * w₁ SO (ZqG q)) := by
    funext b
    simp only [expLength, mul_assoc]
  rw [e]
  exact h

/-! ## The terminal at `SO(3) × ℤ_q` -/

/-- **The terminal at `SO(3) × ℤ_q`, every `q`, from the time mixing of `SO(3) ⊕ 1₄`** and the mixing length at the
coupling of its block. The `ℤ_q` half is `CycleDoorQ.cycleInputQ`, proved. -/
theorem jointExistenceWithGapAt_SOZq_of_soTimeMixing (q : ℕ) [NeZero q] {X : ℝ → ℝ} {K : ℝ}
    (hM : SOTimeMixing X K)
    (hL : MixingLengthAt (SectorProductQ.gaugeProd SO (ZqG q)) (fun b => X (w₁ SO (ZqG q) * b))) :
    ConnectedStart.JointExistenceWithGapAt (SectorProductQ.gaugeProd SO (ZqG q)) :=
  BlockSimple.jointExistenceWithGapAt_SOZq q (timeHalfQ_of_soTimeMixing q hM hL)

/-- **The terminal at `SO(3) × ℤ_q` from the time mixing of `SO(3) ⊕ 1₄` on an exponential scale** below the exponent
of the running at the coupling of the block. -/
theorem jointExistenceWithGapAt_SOZq_of_expMixing (q : ℕ) [NeZero q] {C₀ κ K : ℝ} (hC₀ : 0 < C₀) (hκ : 0 ≤ κ)
    (hs : 2 * (κ * w₁ SO (ZqG q)) * (SectorProductQ.gaugeProd SO (ZqG q)).core.slopeConstant < 1)
    (hM : SOTimeMixing (expLength C₀ κ) K) :
    ConnectedStart.JointExistenceWithGapAt (SectorProductQ.gaugeProd SO (ZqG q)) :=
  BlockSimple.jointExistenceWithGapAt_SOZq q (timeHalfQ_of_expMixing q hC₀ hκ hs hM)

/-- **The terminal at `SO(3) × ℤ_q`, every `q`, from the stiffness line's pinned mixing at `SO(3) ⊕ 1₄` alone** (the
`SO(3) ⊕ 1₄` instance of `MixingExponent.PinnedMixingAt`, at an exponential mixing length below the exponent). Against
`SO3Defect.jointExistenceWithGapAt₂_of_pinnedSO`: every `q`, and no `ℤ_q` hypothesis. -/
theorem jointExistenceWithGapAt_SOZq_of_pinnedSO (q : ℕ) [NeZero q] {C₀ κ K : ℝ} (hC₀ : 0 < C₀) (hκ : 0 ≤ κ)
    (hs : 2 * (κ * w₁ SO (ZqG q)) * (SectorProductQ.gaugeProd SO (ZqG q)).core.slopeConstant < 1)
    (hM : PinnedMixingAt Centreless.gaugeSO (expLength C₀ κ) K) :
    ConnectedStart.JointExistenceWithGapAt (SectorProductQ.gaugeProd SO (ZqG q)) :=
  jointExistenceWithGapAt_SOZq_of_expMixing q hC₀ hκ hs (soTimeMixing_of_soMixing (soMixing_of_pinnedSO hM))

end YangMills.StiffnessTimeQ
