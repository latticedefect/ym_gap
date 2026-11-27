import YMGap.StiffnessConnected
import YMGap.StiffnessTimeQ

/-!
# The cone stiffness as the stiffness iteration: a cell that reads the rungs iterates (2026-11-26)

Tom, 2026-11-26: "we have the cone stiffness"; to writing its join to the stiffness iteration as a door: "Yes, write
it"; and, of the fold's shells `24, 24, 144, 24, 24` (`12, 12, 72, 12, 12` by lines): "basically that 12, 12, 144 is
the 12 coordination number it folds down tells you about the gemoetry".

## Where this comes from

* **The cone stiffness** (`ErgoStiffness`): the stiffness of a pair of levels under a twist is the excited level's
  share, `(1 − velocity)/2` in light-cone coordinates, the equatorial thickness of its ergoregion over the radius of
  the ergosurface (`pairStiff_eq_ergo`). On `E₈` the touch moves by whole rungs, so the stiffness holds and then drops
  a rung: after `k` rungs it is `1/(1 + φ^{4k} par/perp)` (`stiffE_iterate`), its odds multiplied by a fixed factor per
  rung (`stiffE_iterate_le`). That module's docstring says what it does not join: the pinned-cell stiffness
  `StiffnessIteration.cellStiff` of their lattice.
* **The geometry the fold reads.** The golden fold of the 240 roots has shells of `24, 24, 144, 24, 24` roots, `12, 12,
  72, 12, 12` lines: the outer shells carry `Z_A = 12` lines, the coordination number of the FCC cell (the
  cuboctahedron), and the central shell `144 = 12²`. The rung of this file is a dilation of that cell.
* **The open step of the stiffness line** (`StiffnessIteration.StiffIterationAt`, the O(3) paper's Lemma "Stiffness
  iteration"): from stiffness `h` at side `R`, a side `R'` with stiffness `θ(β)` at the cost `log(R'/R) ≤ κh + E(β)`.

## What is here

* **`RungReadingAt g b ρ`** (open): the cell stiffness reads the rungs. At every coupling, a stiffness bound `h` on the
  cells of side `R` gives the bound `ρ^k h` on the cells of side `b^k R`, for every `k`: one dilation by the block `b`
  lowers the stiffness bound by the factor `ρ`. The factor is a parameter: on the pair of `E₈` levels one rung
  multiplies the odds by `φ⁻⁴` (`ErgoStiffness.stiffE_iterate_le`, an identity of the levels), but how many levels one
  dilation of their cell reads, and so the factor per dilation, is set by the compression and is not settled here.
* **`stiffIterationAt_of_rungs`**: for `b ≥ 1`, `0 < ρ < 1` and a positive threshold `θ`, the reading gives
  `StiffIterationAt g θ κ E` with `κ = log b / (−log ρ)` and `E(β) = log b · (1 + max(0, −log θ(β)) / (−log ρ))`: from
  `h > θ(β)` take `k = ⌈log(h/θ(β)) / (−log ρ)⌉` rungs, and `log h ≤ h − 1` turns the count into the paper's form.
* **`iterationAt_of_rungs`**, **`RungsByConnectedGroup`**, **`jointExistenceWithGapConnected_of_rungs`**: with the
  decorrelation and the length, the connected terminal (through `StiffnessConnected`).
* **`soTimeMixing_of_rungs`**, **`timeHalfQ_of_rungs`**, **`jointExistenceWithGapAt_SOZq_of_rungs`**: at
  `SO(3) ⊕ 1₄`, the same through `StiffnessIteration.coupledMixingAt_of_iteration`, `SO3Defect.soTimeMixing_of_soMixing`
  and `StiffnessTimeQ`: the time half and the terminal at `SO(3) × ℤ_q`, every `q`.

## What it does not

`RungReadingAt` is the open reading in the stiffness line's form: that a dilation of their cell moves its stiffness as
one rung of `E₈` moves the pair's. The light-cone and squeeze routes ask the same reading of their transfer
(`ProofPath.SliceReadsBoost`, `E8Touch.A1gReadsE8At`); no theorem here proves the forms equivalent. The decorrelation
(`StiffDecorrelationAt`) and the mixing lengths stay as they were. Nothing here builds the reading from their kernel.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.RungStiffness

open Filter
open YangMills.StiffnessDoor YangMills.StiffnessIteration YangMills.StiffnessConnected YangMills.ConnectedStart
open YangMills.TwoComponent YangMills.MixingExponent YangMills.BlockProduct YangMills.SO3Defect
open YangMills.SectorCyclesQ

/-- **The cell stiffness reads the rungs** (open): at every coupling, a stiffness bound `h` on the cells of side `R`
gives `ρ^k h` on the cells of side `b^k R`. -/
def RungReadingAt (g : GaugeGroup) (b : ℕ) (ρ : ℝ) : Prop :=
  ∀ β : ℝ, 0 ≤ β → ∀ R : ℕ, 2 ≤ R → ∀ h : ℝ, 0 ≤ h → StiffAt g β R h →
    ∀ k : ℕ, StiffAt g β (b ^ k * R) (ρ ^ k * h)

/-- The rate of the iteration from the reading: `log b / (−log ρ)`. -/
def rungKappa (b : ℕ) (ρ : ℝ) : ℝ := Real.log b / (-Real.log ρ)

/-- The coupling cost of the iteration from the reading: `log b · (1 + max(0, −log θ(β)) / (−log ρ))`. -/
def rungCost (b : ℕ) (ρ : ℝ) (θ : ℝ → ℝ) (β : ℝ) : ℝ :=
  Real.log b * (1 + max 0 (-Real.log (θ β)) / (-Real.log ρ))

lemma stiffAt_mono {g : GaugeGroup} {β : ℝ} {m : ℕ} {h h' : ℝ} (H : StiffAt g β m h) (hh : h ≤ h') :
    StiffAt g β m h' :=
  fun l x₀ V C hC hC1 A hA => (H l x₀ V C hC hC1 A hA).trans hh

/-- **A cell that reads the rungs iterates**: the reading gives the stiffness iteration with `κ = log b/(−log ρ)` and
`E(β) = log b · (1 + max(0, −log θ(β))/(−log ρ))`. -/
theorem stiffIterationAt_of_rungs {g : GaugeGroup} {b : ℕ} {ρ : ℝ} (hb : 1 ≤ b) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {θ : ℝ → ℝ} (hθ : ∀ β, 0 < θ β) (hR : RungReadingAt g b ρ) :
    StiffIterationAt g θ (rungKappa b ρ) (rungCost b ρ θ) := by
  intro β hβ R hR2 h hh hS
  have hlρ : Real.log ρ < 0 := Real.log_neg hρ0 hρ1
  have hlρne : Real.log ρ ≠ 0 := hlρ.ne
  have hnl : 0 < -Real.log ρ := by linarith
  have hlb : 0 ≤ Real.log b := Real.log_nonneg (by exact_mod_cast hb)
  have hR0 : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  have hRne : (R : ℝ) ≠ 0 := hR0.ne'
  have hκ : 0 ≤ rungKappa b ρ := div_nonneg hlb hnl.le
  have hE : 0 ≤ rungCost b ρ θ β := by
    unfold rungCost
    refine mul_nonneg hlb ?_
    have := div_nonneg (le_max_left 0 (-Real.log (θ β))) hnl.le
    linarith
  have hθβ := hθ β
  by_cases hle : h ≤ θ β
  · refine ⟨R, le_rfl, stiffAt_mono hS hle, ?_⟩
    rw [div_self hRne, Real.log_one]
    exact add_nonneg (mul_nonneg hκ hh) hE
  · rw [not_le] at hle
    have hh0 : 0 < h := lt_trans hθβ hle
    set t : ℝ := Real.log (h / θ β) / (-Real.log ρ) with ht
    have ht0 : 0 ≤ t := div_nonneg (Real.log_nonneg ((one_le_div hθβ).mpr hle.le)) hnl.le
    set k : ℕ := ⌈t⌉₊ with hk
    have hkt : t ≤ k := Nat.le_ceil t
    have hk1 : (k : ℝ) < t + 1 := Nat.ceil_lt_add_one ht0
    have hpow : ρ ^ k * h ≤ θ β := by
      have e1 : ρ ^ k = Real.exp (k * Real.log ρ) := by
        rw [← Real.log_pow, Real.exp_log (pow_pos hρ0 k)]
      have e2 : Real.exp (t * Real.log ρ) = θ β / h := by
        rw [ht, div_mul_eq_mul_div, div_neg, mul_div_assoc, div_self hlρne, mul_one, Real.exp_neg,
          Real.exp_log (div_pos hh0 hθβ), inv_div]
      have hle2 : Real.exp (k * Real.log ρ) ≤ Real.exp (t * Real.log ρ) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hkt hlρ.le)
      rw [e1]
      calc Real.exp (k * Real.log ρ) * h ≤ (θ β / h) * h :=
            mul_le_mul_of_nonneg_right (hle2.trans e2.le) hh0.le
        _ = θ β := by field_simp
    refine ⟨b ^ k * R, ?_, stiffAt_mono (hR β hβ R hR2 h hh hS k) hpow, ?_⟩
    · exact Nat.le_mul_of_pos_left R (pow_pos (by omega) k)
    · have e3 : ((b ^ k * R : ℕ) : ℝ) / R = (b : ℝ) ^ k := by
        rw [Nat.cast_mul, Nat.cast_pow, mul_div_assoc, div_self hRne, mul_one]
      rw [e3, Real.log_pow]
      have h1 : (k : ℝ) * Real.log b ≤ (t + 1) * Real.log b := mul_le_mul_of_nonneg_right hk1.le hlb
      have h2 : Real.log (h / θ β) ≤ h + max 0 (-Real.log (θ β)) := by
        rw [Real.log_div hh0.ne' hθβ.ne']
        have := Real.log_le_sub_one_of_pos hh0
        have := le_max_right 0 (-Real.log (θ β))
        linarith
      have h3 : (t + 1) * Real.log b ≤ rungKappa b ρ * h + rungCost b ρ θ β := by
        unfold rungKappa rungCost
        rw [ht]
        have h4 : Real.log (h / θ β) / -Real.log ρ ≤ (h + max 0 (-Real.log (θ β))) / -Real.log ρ :=
          div_le_div_of_nonneg_right h2 hnl.le
        calc (Real.log (h / θ β) / -Real.log ρ + 1) * Real.log b
            ≤ ((h + max 0 (-Real.log (θ β))) / -Real.log ρ + 1) * Real.log b :=
              mul_le_mul_of_nonneg_right (by linarith) hlb
          _ = Real.log b / -Real.log ρ * h + Real.log b * (1 + max 0 (-Real.log (θ β)) / -Real.log ρ) := by
              ring
      linarith

/-- The mixing scale of the iteration from the reading: `Y(β) · 2 e^{κβ + E(β)}`. -/
def rungScale (b : ℕ) (ρ : ℝ) (θ Y : ℝ → ℝ) (β : ℝ) : ℝ :=
  Y β * (2 * Real.exp (rungKappa b ρ * β + rungCost b ρ θ β))

/-- **The stiffness iteration with a rate, at one group, from the reading**, the decorrelation and the length. -/
theorem iterationAt_of_rungs {g : GaugeGroup} {b : ℕ} {ρ : ℝ} (hb : 1 ≤ b) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {θ Y : ℝ → ℝ} {K : ℝ} (hθ : ∀ β, 0 < θ β) (hR : RungReadingAt g b ρ) (hD : StiffDecorrelationAt g θ Y K)
    (hY : ∀ β, 0 < Y β) (hK : 0 ≤ K) (hL : CoupledLengthAt g (rungScale b ρ θ Y)) : IterationAt g :=
  ⟨θ, Y, rungCost b ρ θ, rungKappa b ρ, K, stiffIterationAt_of_rungs hb hρ0 hρ1 hθ hR, hD, hY, hK, hL⟩

/-! ## The connected terminal -/

/-- **The reading, with the decorrelation and the length, asked of the simple connected groups** (open). -/
def RungsByConnectedGroup : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ConnectedGroup g →
    ∃ (b : ℕ) (ρ : ℝ) (θ Y : ℝ → ℝ) (K : ℝ), 1 ≤ b ∧ 0 < ρ ∧ ρ < 1 ∧ (∀ β, 0 < θ β) ∧ RungReadingAt g b ρ ∧
      StiffDecorrelationAt g θ Y K ∧ (∀ β, 0 < Y β) ∧ 0 ≤ K ∧ CoupledLengthAt g (rungScale b ρ θ Y)

theorem iterationByConnectedGroup_of_rungs (h : RungsByConnectedGroup) : IterationByConnectedGroup :=
  fun g hg hc => by
    obtain ⟨b, ρ, θ, Y, K, hb, hρ0, hρ1, hθ, hR, hD, hY, hK, hL⟩ := h g hg hc
    exact iterationAt_of_rungs hb hρ0 hρ1 hθ hR hD hY hK hL

/-- **The connected terminal from the cone stiffness read by the cells**, the decorrelation and the length. -/
theorem jointExistenceWithGapConnected_of_rungs (h : RungsByConnectedGroup) : JointExistenceWithGapConnected :=
  jointExistenceWithGapConnected_of_iteration (iterationByConnectedGroup_of_rungs h)

/-! ## The time half at `SO(3) × ℤ_q` -/

/-- The time-mixing length from the reading: `rungScale` at half the argument, so that `X(2β)` is the scale at `β`. -/
def rungMix (b : ℕ) (ρ : ℝ) (θ Y : ℝ → ℝ) (c : ℝ) : ℝ := rungScale b ρ θ Y (c / 2)

/-- **The reading at `SO(3) ⊕ 1₄` gives its time mixing**, with the constant doubled. -/
theorem soTimeMixing_of_rungs {b : ℕ} {ρ : ℝ} (hb : 1 ≤ b) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {θ Y : ℝ → ℝ} {K : ℝ}
    (hθ : ∀ β, 0 < θ β) (hR : RungReadingAt Centreless.gaugeSO b ρ)
    (hD : StiffDecorrelationAt Centreless.gaugeSO θ Y K) (hY : ∀ β, 0 < Y β) (hK : 0 ≤ K) :
    SOTimeMixing (rungMix b ρ θ Y) (2 * K) := by
  have hC := coupledMixingAt_of_iteration (stiffIterationAt_of_rungs hb hρ0 hρ1 hθ hR) hD hY hK
  refine soTimeMixing_of_soMixing fun β hβ n hn => ?_
  have e : rungMix b ρ θ Y (2 * β) = rungScale b ρ θ Y β := by
    unfold rungMix
    rw [mul_div_cancel_left₀ β (two_ne_zero : (2 : ℝ) ≠ 0)]
  rw [e] at hn ⊢
  exact hC β hβ n hn

/-- **The time half at `SO(3) × ℤ_q`, every `q`, from the reading at `SO(3) ⊕ 1₄`**, its decorrelation, and the
mixing length at the coupling `w₁β` of the block along the families of `SO(3) × ℤ_q`. -/
theorem timeHalfQ_of_rungs (q : ℕ) [NeZero q] {b : ℕ} {ρ : ℝ} (hb : 1 ≤ b) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {θ Y : ℝ → ℝ} {K : ℝ} (hθ : ∀ β, 0 < θ β) (hR : RungReadingAt Centreless.gaugeSO b ρ)
    (hD : StiffDecorrelationAt Centreless.gaugeSO θ Y K) (hY : ∀ β, 0 < Y β) (hK : 0 ≤ K)
    (hL : MixingLengthAt (SectorProductQ.gaugeProd SO (ZqG q)) (fun c => rungMix b ρ θ Y (w₁ SO (ZqG q) * c))) :
    CycleDoorQ.TimeHalfQ SO q :=
  StiffnessTimeQ.timeHalfQ_of_soTimeMixing q (soTimeMixing_of_rungs hb hρ0 hρ1 hθ hR hD hY hK) hL

/-- **The terminal at `SO(3) × ℤ_q`, every `q`, from the cone stiffness read by the cells of `SO(3) ⊕ 1₄`**, its
decorrelation and the mixing length at the block's coupling. -/
theorem jointExistenceWithGapAt_SOZq_of_rungs (q : ℕ) [NeZero q] {b : ℕ} {ρ : ℝ} (hb : 1 ≤ b) (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) {θ Y : ℝ → ℝ} {K : ℝ} (hθ : ∀ β, 0 < θ β) (hR : RungReadingAt Centreless.gaugeSO b ρ)
    (hD : StiffDecorrelationAt Centreless.gaugeSO θ Y K) (hY : ∀ β, 0 < Y β) (hK : 0 ≤ K)
    (hL : MixingLengthAt (SectorProductQ.gaugeProd SO (ZqG q)) (fun c => rungMix b ρ θ Y (w₁ SO (ZqG q) * c))) :
    ConnectedStart.JointExistenceWithGapAt (SectorProductQ.gaugeProd SO (ZqG q)) :=
  BlockSimple.jointExistenceWithGapAt_SOZq q (timeHalfQ_of_rungs q hb hρ0 hρ1 hθ hR hD hY hK hL)

end YangMills.RungStiffness
