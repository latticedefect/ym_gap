import YMGap.ThermalWiring
import YMGap.ConnectedStart

/-!
# Line A's start, read thermally (2026-11-22)

Tom, 2026-11-22: "continue the proof". `ThermalWiring` ran the one-doubling law along a ladder of sides at one
coupling. Its vacuum term is a time defect along the spatial axes of tori that are long in their time direction
(`wilsonVac_split`), and the ladder needs it at every level. Line A does not double one direction at a time: its
start is the doubling defect of the family's own torus in all four directions at once (`CentrelessDoors.
TorusStartConstAt`). The record already runs that start along their own blocks to the terminal, with every step
proved (`BoxWinding`, `TorusFactor`, `BoxDoor`, `PenaltyOne`, `ConnectedStart`). This file reads that start as time
defects. No long torus enters.

**The split** (`doublingDefect_split`, exact, every coupling). For their cubic torus of side `n`,

  `log Z(n) − log Z(2n)/16 = D_n(n)/2 + (4 d₁ + 2 d₂ + d₃)/16`,

* `D_n(n) = 2 log Z_n(n) − log Z_n(2n)` is the time defect at the torus's own period.
* `d₁, d₂, d₃` (`spaceDefects`, from `ThermalWiring.axisDefect`) are the time defects at period `n` along the three
  spatial axes. They are taken on the tori between `(2n, n, n, n)` and `(2n, 2n, 2n, n)`, with the spatial sides
  doubled one at a time.
* All four are thermal defects at temperature `1/n`, of tori whose sides are `n` or `2n`.
* The spatial part is `ThermalWiring`'s vacuum term at its shortest period (`k = 0`, `M = 2n`).

**The door.**
* `ThermalStartAt`: along a family, the own-period time defect and the spatial ones both fall like `e^{−ΔL}`, with
  `L` the physical side.
* `torusStartConstAt_of_thermal`: it gives line A's start.
* `thermal_of_torusStartConstAt`: at the families their construction makes, and so at couplings `β ≥ 0`, line A's
  start gives it back.
* **`thermalStart_iff_start`**: `FamilyThermalStartConnected ↔ ConnectedStart.FamilyStartConnected`.
* **`jointExistenceWithGapConnected_of_thermalStart`**: the terminal at every simple connected group.

**What it says.** Line A's open input is exactly a confinement statement at temperature `1/n` on four tori of bounded
shape, at the family's own coupling and side, with a rate in the physical size. These are the quantities the SU(2)
laboratory saw jump at deconfinement (`scratch_crossover`, `scratch_halfturn`). It is stronger than
`PeriodRateConnected`, which asks only the first of the four, and it is open.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.ThermalStart

open Filter
open YM YM.Lattice YM.Wilson YM.Slice YangMills.SliceGaussLaw YangMills.TorusExtension YangMills.ThermalWiring

/-- **The spatial thermal defects of the start**: at period `n`, along the three spatial axes of the tori between
`(2n, n, n, n)` and `(2n, 2n, 2n, n)`, weighted `4, 2, 1`. -/
def spaceDefects (G : Gauge) (β : ℝ) (n : ℕ) : ℝ :=
  4 * axisDefect G β 1 (CubicRoute.box (2 * n) n) + 2 * axisDefect G β 2 (b₁ (2 * n) n)
    + axisDefect G β 3 (b₂ (2 * n) n)

lemma spaceDefects_nonneg (G : Gauge) {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) : 0 ≤ spaceDefects G β n := by
  unfold spaceDefects
  have := axisDefect_nonneg G hβ 1 (CubicRoute.box (2 * n) n)
  have := axisDefect_nonneg G hβ 2 (b₁ (2 * n) n)
  have := axisDefect_nonneg G hβ 3 (b₂ (2 * n) n)
  linarith

lemma defect_nonneg (G : Gauge) {β : ℝ} (hβ : 0 ≤ β) (n : Side) :
    0 ≤ SliceDoubling.defect (G := G) (n := n) YM.timeAxis β n := by
  rw [← P_torus G n n.pos]
  exact P_nonneg (torus_positivity G β hβ) _ _

lemma log_partition (G : Gauge) (β : ℝ) (n : Side) :
    Real.log (partition G n β) = F (torusL G β) (n : ℕ) (n : ℕ) := by
  rw [F_torus G n n.pos, periodZ_side, Complex.ofReal_re]

lemma log_partition_two (G : Gauge) (β : ℝ) (n : Side) :
    Real.log (partition G (2 * n) β) = F (torusL G β) (2 * (n : ℕ)) (2 * (n : ℕ)) := by
  rw [← coe_two_mul, F_torus G (2 * n) (2 * n).pos, periodZ_side, Complex.ofReal_re]

/-- **Line A's start is the own-period time defect and three spatial thermal defects**, exactly:
`log Z(n) − log Z(2n)/16 = D_n(n)/2 + (4 d₁ + 2 d₂ + d₃)/16`. -/
theorem doublingDefect_split (g : GaugeGroup) (n : Side) (β : ℝ) :
    StiffnessDoor.doublingDefect g n β
      = SliceDoubling.defect (G := g.core) (n := n) YM.timeAxis β n / 2 + spaceDefects g.core β n / 16 := by
  have hV := vac_split (L := torusL g.core β) (n : ℕ) (2 * (n : ℕ))
  rw [D_torus, D_torus, D_torus] at hV
  unfold StiffnessDoor.doublingDefect spaceDefects
  rw [log_partition, log_partition_two, ← P_torus g.core n n.pos, ← hV]
  unfold P
  ring

/-! ## The door -/

/-- The physical side of the family's own torus. -/
abbrev phys {g : GaugeGroup} (C : YM.Family g.core) (x : ℕ × ℕ) : ℝ :=
  C.S.a x.1 * (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ)

/-- **Line A's start, read thermally**, at one family: the own-period time defect and the spatial thermal defects
of the family's own torus fall like `e^{−ΔL}`, `L` its physical side. -/
def ThermalStartAt {g : GaugeGroup} (C : YM.Family g.core) (o : YM.Extraction.Order) : Prop :=
  ∃ K Δ : ℝ, 0 < Δ ∧ ∀ᶠ x in o.fuse,
    SliceDoubling.defect (G := g.core) (n := C.side x.1 x.2) YM.timeAxis (C.beta x.1 x.2) (C.side x.1 x.2)
        ≤ K * Real.exp (-(Δ * phys C x)) ∧
      spaceDefects g.core (C.beta x.1 x.2) (C.side x.1 x.2) ≤ K * Real.exp (-(Δ * phys C x))

/-- **The thermal start gives line A's start.** -/
theorem torusStartConstAt_of_thermal {g : GaugeGroup} (C : YM.Family g.core) (o : YM.Extraction.Order)
    (h : ThermalStartAt C o) : CentrelessDoors.TorusStartConstAt C o := by
  obtain ⟨K, Δ, hΔ, hev⟩ := h
  refine ⟨9 / 16 * K, Δ, hΔ, hev.mono fun x hx => ?_⟩
  rw [doublingDefect_split]
  have e : 9 / 16 * K * Real.exp (-(Δ * phys C x)) = 9 / 16 * (K * Real.exp (-(Δ * phys C x))) := by ring
  rw [e]
  linarith [hx.1, hx.2]

/-- **At the families their construction makes, line A's start gives the thermal start back.** -/
theorem thermal_of_torusStartConstAt {g : GaugeGroup} (C : YM.Family g.core) (hm : C.Makes)
    (o : YM.Extraction.Order) (h : CentrelessDoors.TorusStartConstAt C o) : ThermalStartAt C o := by
  obtain ⟨K, Δ, hΔ, hev⟩ := h
  refine ⟨16 * K, Δ, hΔ, hev.mono fun x hx => ?_⟩
  have hβ := TimeDefectRoute.beta_nonneg hm x.1 x.2
  have hsplit := doublingDefect_split g (C.side x.1 x.2) (C.beta x.1 x.2)
  have hP := defect_nonneg g.core hβ (C.side x.1 x.2)
  have hS := spaceDefects_nonneg g.core hβ (C.side x.1 x.2)
  have e : 16 * K * Real.exp (-(Δ * phys C x)) = 16 * (K * Real.exp (-(Δ * phys C x))) := by ring
  rw [e]
  constructor <;> linarith

/-- **Line A's start, read thermally, along every family at every simple connected group (open).** -/
def FamilyThermalStartConnected : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ConnectedStart.ConnectedGroup g →
    ∀ C : YM.Family g.core, C.Makes → C.path.levels.clock.kernel.penalty = 1 →
      ∀ (o : YM.Extraction.Order) (S : YM.Table C.book), YM.Spec.Final C o S → ThermalStartAt C o

/-- **It is line A's connected start.** -/
theorem thermalStart_iff_start : FamilyThermalStartConnected ↔ ConnectedStart.FamilyStartConnected := by
  constructor
  · intro h g hg hc C hm hpen o S F
    exact torusStartConstAt_of_thermal C o (h g hg hc C hm hpen o S F)
  · intro h g hg hc C hm hpen o S F
    exact thermal_of_torusStartConstAt C hm o (h g hg hc C hm hpen o S F)

/-- **The door**: the thermal start gives the terminal at every simple connected group. -/
theorem jointExistenceWithGapConnected_of_thermalStart (h : FamilyThermalStartConnected) :
    ConnectedStart.JointExistenceWithGapConnected :=
  ConnectedStart.jointExistenceWithGapConnected_of_start (thermalStart_iff_start.mp h)

end YangMills.ThermalStart
