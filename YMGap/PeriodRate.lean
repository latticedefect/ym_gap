import YMGap.ChessBound
import YMGap.CubicRoute

/-!
# The time defect at the torus's own period, with a rate: one input for line A (2026-11-18)

Tom, 2026-11-18, on the scouting run (`SCOUT_2026-11-18.md`, item S3): "Yes, write it".

`BlockPeriod.periodDefect_le_exp` proves, from the block start, that the time defect `2 log Z(n) − log Z(2n)` of
the Wilson partition functions at the torus's own time period decays with the physical period:
`periodDefect ≤ e^{−Δ · period}`. This file takes that conclusion as the input and shows that it gives both inputs
of `jointExistenceWithGap_of_sliceGap_periodDefect`. So the block start's box, its growth constants, its budget and
its factors are one sufficient way to the input here, not part of what is needed.

## The argument

At one lattice of the family, side `n`, spacing `a`, physical period `P = a n` (`Schedule.span_side`):

* With `D = periodDefect ≤ e^{−ΔP}` and `ε = 4e^{−ΔP} < 1` (once `ΔP > log 4`), `CubicRoute.sliceRatio_of_defect`
  at the time period `M = n` gives every excited eigenvalue of the slice spectra at most
  `exp(log ε / n) = exp(log 4 / n − Δa)` times the top one, which is at most `exp(−(Δ/2)a)` once `ΔP ≥ 2 log 4`
  (**`PeriodRate.sliceRatio_of_rate`**).
* The periods of an order grow (`eventually_period_ge`), so along the family this holds at all large lattices:
  **`familySliceGapInput_of_periodRate`**, with gap `Δ/2`; and `e^{−ΔP} → 0`:
  **`familyPeriodDefect_of_periodRate`**.

## What is proved

* `FamilyPeriodRate` (the input), `familyPeriodRate_of_blockStart` (it is `periodDefect_le_exp`).
* **`PeriodRate.sliceRatio_of_rate`**: at one lattice, the own-period defect below `e^{−ΔP}` with `ΔP ≥ 2 log 4`
  gives `SliceRatio` with ratio `exp(−(Δ/2)a)`.
* **`familySliceGapInput_of_periodRate`**, **`familyPeriodDefect_of_periodRate`**.
* **`jointExistenceWithGap_of_periodRate : FamilyPeriodRate → JointExistenceWithGap`**.

## What is open

* **`FamilyPeriodRate`**: at every large lattice of the family, at the family's own coupling, on the torus of side
  `n` and its double in time, `2 log Z(n) − log Z(2n) ≤ e^{−Δ · (physical side)}`. It is implied by
  `FamilyBlockStart` and implies `FamilySliceGapInput` and `FamilyPeriodDefect`; the converses are not claimed. It
  is a statement about two Wilson partition functions per lattice: the excited states' share of the trace at an
  inverse temperature equal to the side. `Z(2n)` is not a torus of the family (their tori are cubic, and the bare
  coupling is chosen per volume, `YM.RG.History.Selected.reaches`), so their `History.partition_eq` does not carry it
  across the levels.
* `WordLossContraction` is not reduced; this is another door to the same terminal.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills

open YM YM.Spec
open MeasureTheory Filter
open TimeDefectRoute ChessRoute
open scoped Topology

/-- **The own-period defect with a rate (open).** For every family with their history and a `Final` on it, some
`Δ > 0` such that at all large lattices `(N, p)` of the order the time defect of the Wilson partition functions at the
torus's own time period is at most `e^{−Δ · period}`, `period` the physical side. -/
def FamilyPeriodRate : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∀ C : YM.Family g.core, C.Makes →
    ∀ (o : YM.Extraction.Order) (S : YM.Table C.book), Final C o S → ∃ Δ : ℝ, 0 < Δ ∧
      ∀ᶠ x in o.fuse, periodDefect C x ≤ Real.exp (-(Δ * ((C.S.period x.2 : ℕ+) : ℕ)))

/-- **The block start gives the rate**: this is `periodDefect_le_exp`. -/
theorem familyPeriodRate_of_blockStart (h : FamilyBlockStart) : FamilyPeriodRate :=
  fun g hg C hm o S F => periodDefect_le_exp h g hg C hm o S F

namespace PeriodRate

/-- **At one lattice: the rate gives the ratio.** If the own-period defect is at most `e^{−ΔP}`, `P` the physical
period, and `ΔP ≥ 2 log 4`, then every excited eigenvalue of the slice spectra is at most `exp(−(Δ/2) a)` times the
top one. -/
theorem sliceRatio_of_rate {G : YM.Gauge} (C : YM.Family G) (hm : C.Makes) (x : ℕ × ℕ) {Δ : ℝ}
    (hP : 2 * Real.log 4 ≤ Δ * ((C.S.period x.2 : ℕ+) : ℕ))
    (hD : periodDefect C x ≤ Real.exp (-(Δ * ((C.S.period x.2 : ℕ+) : ℕ)))) :
    SliceRatio G (C.beta x.1 x.2) (C.side x.1 x.2) (Real.exp (-((Δ / 2) * C.S.a x.1))) := by
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hn : 0 < ((C.side x.1 x.2 : ℕ+) : ℕ) := PNat.pos _
  have hε0 : 0 < 4 * Real.exp (-(Δ * ((C.S.period x.2 : ℕ+) : ℕ))) := by positivity
  have hε1 : 4 * Real.exp (-(Δ * ((C.S.period x.2 : ℕ+) : ℕ))) < 1 := by
    rw [← Real.exp_log (show (0 : ℝ) < 4 by norm_num), ← Real.exp_add, Real.exp_lt_one_iff]
    linarith
  have hδ : 4 * SliceDoubling.defect (G := G) (n := C.side x.1 x.2) YM.timeAxis (C.beta x.1 x.2)
      (C.side x.1 x.2).val ≤ 4 * Real.exp (-(Δ * ((C.S.period x.2 : ℕ+) : ℕ))) := by
    unfold periodDefect at hD
    linarith
  have h := CubicRoute.sliceRatio_of_defect (TimeDefectRoute.beta_nonneg hm x.1 x.2) hn hε0 hε1 hδ
  refine TimeDefectRoute.sliceRatio_mono h (Real.exp_le_exp.mpr ?_)
  have hper : C.S.a x.1 * (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ) = (((C.S.period x.2 : ℕ+) : ℕ) : ℝ) :=
    C.S.span_side x.1 x.2
  have hnpos : (0 : ℝ) < (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ) := by exact_mod_cast hn
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp, div_le_iff₀ hnpos]
  have e : -((Δ / 2) * C.S.a x.1) * (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ)
      = -(Δ / 2) * (((C.S.period x.2 : ℕ+) : ℕ) : ℝ) := by
    rw [← hper]; ring
  rw [e]
  linarith

end PeriodRate

/-- **The rate gives the gap of the spectra along the family**, with gap `Δ/2`. -/
theorem familySliceGapInput_of_periodRate (h : FamilyPeriodRate) : FamilySliceGapInput := by
  intro g hg C hm o S F
  obtain ⟨Δ, hΔ, hev⟩ := h g hg C hm o S F
  obtain ⟨P₀, hP₀⟩ := exists_nat_gt (2 * Real.log 4 / Δ)
  refine ⟨Δ / 2, by positivity, ?_⟩
  filter_upwards [hev, eventually_period_ge C o P₀] with x hx hp
  refine PeriodRate.sliceRatio_of_rate C hm x ?_ hx
  have h1 : (P₀ : ℝ) ≤ (((C.S.period x.2 : ℕ+) : ℕ) : ℝ) := by exact_mod_cast hp
  have h2 := (div_lt_iff₀ hΔ).mp hP₀
  have h3 := mul_le_mul_of_nonneg_left h1 hΔ.le
  linarith

/-- **The rate gives the vanishing of the own-period defect along the family.** -/
theorem familyPeriodDefect_of_periodRate (h : FamilyPeriodRate) : FamilyPeriodDefect := by
  intro g hg C hm o S F ε hε
  obtain ⟨Δ, hΔ, hev⟩ := h g hg C hm o S F
  obtain ⟨P₀, hP₀⟩ := exists_nat_gt (-Real.log ε / Δ)
  filter_upwards [hev, eventually_period_ge C o P₀] with x hx hp
  refine lt_of_le_of_lt hx ?_
  have h1 : (P₀ : ℝ) ≤ (((C.S.period x.2 : ℕ+) : ℕ) : ℝ) := by exact_mod_cast hp
  have h2 := (div_lt_iff₀ hΔ).mp hP₀
  have h3 := mul_le_mul_of_nonneg_left h1 hΔ.le
  calc Real.exp (-(Δ * (((C.S.period x.2 : ℕ+) : ℕ) : ℝ))) < Real.exp (Real.log ε) :=
        Real.exp_lt_exp.mpr (by linarith)
    _ = ε := Real.exp_log hε

/-- **The terminal from the own-period defect with a rate.** `FamilyPeriodRate` is open; it is implied by
`FamilyBlockStart` (`familyPeriodRate_of_blockStart`). -/
theorem jointExistenceWithGap_of_periodRate (h : FamilyPeriodRate) : JointExistenceWithGap :=
  jointExistenceWithGap_of_sliceGap_periodDefect (familySliceGapInput_of_periodRate h)
    (familyPeriodDefect_of_periodRate h)

end YangMills
