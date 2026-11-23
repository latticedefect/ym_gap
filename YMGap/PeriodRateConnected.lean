import YMGap.ConnectedStart
import YMGap.PeriodRate

/-!
# One open statement for connected groups: the thermal state at the torus's own period, pure with a rate (2026-11-22)

Tom, 2026-11-22: "keep pushing YM wil surrender". After the day's merges (P3's lift aimed at the thermal holonomy,
`HolonomyLevels`; the thermal input, `StrongThermal`; the vortex half; route R9, `SectorResonance`) and the SU(2)
laboratory (`scratch_crossover/RESULTS.md`), every route asks one quantity along the family: the time defect at the
torus's own period, `P(n) = 2 log Z(n) − log Z(n; 2n)`, the Rényi-2 entropy of the thermal state.

**The statement is already in the record**, with a door: `FamilyPeriodRate` (`PeriodRate`, 2026-11-18): along every
family, `P(n) ≤ e^{−Δ · (physical period)}`, and `jointExistenceWithGap_of_periodRate`. As stated it is asked of
every simple `GaugeGroup`. It is false there: `PeriodRateRefuted.not_periodRate` (the same day). At `SO(3) × ℤ/2`
the `ℤ/2` part is deconfined at their couplings (`TwoComponent`), the two flux sectors of a sheet carry comparable
weight, and the time defect stays above `log(4/3)` on every torus (`periodDefect₂_ge`; by the exact count of flat
`ℤ/2` connections it is `log 8` at weak coupling). The
same mechanism refuted line A's start (`TwoComponent.not_ownStart`), and `ConnectedStart` restricted the start to
connected groups. This file does the same for the period rate.

**What is proved.**
* `PeriodRateAt g`: the own-period defect with a rate, at every family of `g` at kernel penalty one.
* **`jointExistenceWithGapAt_of_periodRateAt`**: it gives the terminal at `g` (the chain of
  `ConnectedStart.jointExistenceWithGapAt_of_startAt`, entered at the period rate instead of the start).
* **`FamilyPeriodRateConnected`** (the open statement) and **`jointExistenceWithGapConnected_of_periodRate`**: the
  terminal at every simple connected group.
* **`periodRateConnected_of_start`**: it is weaker than `FamilyStartConnected` (the start gives the rate,
  `PenaltyOne.periodRateAt_of_ownStartAt`); **`periodRateConnected_of_periodRate`**: and weaker than
  `FamilyPeriodRate`.

**What it says.** For connected groups the whole record now asks one quantity, with one door. The laboratory measures
that quantity: on SU(2) tori it is zero within noise until the torus is physically smaller than about `1/T_c`, then
jumps (deconfinement at `N_t = n`). So the statement is "along the family, the tori stay confined at the temperature
of their own size, with a rate": physically, a torus larger than `1/T_c` at temperature below `T_c`. That is the open
crossover; nothing here proves it. Groups with several components need P4 (`ProofPath.componentsSectorDefects`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.PeriodRateConnected

open YM Filter
open YangMills.ConnectedStart YangMills.ChessRoute

/-- **The own-period defect with a rate, at one group**: at every family of `g` at kernel penalty one, along every
order with their history, `P(n) ≤ e^{−Δ · (physical period)}` at all large lattices. -/
def PeriodRateAt (g : GaugeGroup) : Prop :=
  ∀ C : YM.Family g.core, C.Makes → C.path.levels.clock.kernel.penalty = 1 →
    ∀ (o : YM.Extraction.Order) (S : YM.Table C.book), YM.Spec.Final C o S →
      ∃ Δ : ℝ, 0 < Δ ∧ ∀ᶠ x in o.fuse, periodDefect C x ≤ Real.exp (-(Δ * ((C.S.period x.2 : ℕ+) : ℕ)))

/-- **The door at one group**: the period rate at `g` gives the terminal at `g`. -/
theorem jointExistenceWithGapAt_of_periodRateAt (g : GaugeGroup) (hg : g.IsSimple) (h : PeriodRateAt g) :
    JointExistenceWithGapAt g := by
  obtain ⟨C, hpen, hmakes, hreg, orders⟩ := YangMills.constructed.{0, 0} g hg 1 zero_lt_one
  refine ⟨wilsonFamily C, hreg, fun p hp => ?_⟩
  obtain ⟨q, S, F, L, Q, M, X, core, -⟩ := orders ⟨.full, ⟨p, hp⟩⟩
  have hR := h C hmakes hpen _ S F
  obtain ⟨Δ, hΔ, hfam⟩ := PenaltyOne.sliceGapAt_of_periodRateAt C hmakes _ hR
  have hD := PenaltyOne.periodDefectAt_of_periodRateAt C _ hR
  have hCh := PenaltyOne.chessDefectAt hg C hmakes _ S F hD
  have hQ := PenaltyOne.quadThermalAt C hmakes _ hCh
  have hTh := PenaltyOne.thermalAt C _ hQ
  obtain ⟨ℓ, κ, hℓ, hκ0, hκ1, hc⟩ := PenaltyOne.bridgeAt C _ hTh Δ hΔ hfam
  obtain ⟨Δ', hΔ'⟩ := hasMassGap_of_gapAbove F Q core hℓ hκ1 (gapAbove_of_lattice F hc)
  exact ⟨q.per, q.per.monotone, hierarchy F Q, core, Δ', hΔ'⟩

/-- **The one open statement, for connected groups.** -/
def FamilyPeriodRateConnected : Prop := ∀ g : GaugeGroup, g.IsSimple → ConnectedGroup g → PeriodRateAt g

/-- **Its door**: the terminal at every simple connected group. -/
theorem jointExistenceWithGapConnected_of_periodRate (h : FamilyPeriodRateConnected) :
    JointExistenceWithGapConnected :=
  fun g hg hc => jointExistenceWithGapAt_of_periodRateAt g hg (h g hg hc)

/-- **It is weaker than the connected start**: the start gives the rate. -/
theorem periodRateConnected_of_start (h : FamilyStartConnected) : FamilyPeriodRateConnected := by
  intro g hg hc C hmakes hpen o S F
  have hT := h g hg hc C hmakes hpen o S F
  have hO := PenaltyOne.ownStartAt_of_torusStartAt C o ((CentrelessDoors.torusStartAt_iff_const C o).mpr hT)
  exact PenaltyOne.periodRateAt_of_ownStartAt C hmakes o hO

/-- **It is weaker than the period rate asked of every simple group.** -/
theorem periodRateConnected_of_periodRate (h : FamilyPeriodRate) : FamilyPeriodRateConnected :=
  fun g hg _ C hmakes _ o S F => h g hg C hmakes o S F

end YangMills.PeriodRateConnected
