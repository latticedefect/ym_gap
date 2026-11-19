import YMGap.TorusStartConst

/-!
# Line A's input is needed only at the families their construction returns (2026-11-19)

## Where this comes from

Tom, 2026-11-19, asked whether to restrict line A's input to the families their construction uses, or to attack the
remaining inequality by recasting it on the family's own tori: "both I guess". Every door of line A ends in
`jointExistenceWithGap_of_sliceGap` (`TimeDefectRoute`), which takes the family `YangMills.constructed g hg 1`
returns (kernel penalty one) and uses its inputs at that family only; every step of the chain from the start to that
door uses its hypothesis at the same family, order and `Final`.

## What is here

* `OwnStartAt` (the body of `FamilyOwnStart` at one family) and the chain of line A at one family, each step the
  proof of the global step with its hypothesis taken at that family: `ownStartAt_of_torusStartAt`
  (`ownStart_of_ownTorusStart`), `periodRateAt_of_ownStartAt` (`familyPeriodRate_of_ownStart`),
  `sliceGapAt_of_periodRateAt` (`familySliceGapInput_of_periodRate`), `periodDefectAt_of_periodRateAt`
  (`familyPeriodDefect_of_periodRate`), `chessDefectAt` (`familyChessDefect_of_bound`, with the proved
  `familyChessBound`), `quadThermalAt` (`quadThermal_of_chessDefect`), `thermalAt` (`thermalVanishes_of_quadThermal`),
  `bridgeAt` (`sliceTransferBridge_of_thermalVanishes`).
* `FamilyTorusStartConstOne`: line A's start with one constant (`TorusStartConst`), asked only of the families with
  their history and kernel penalty one; `torusStartConstOne_of_const` (it is weaker than `FamilyTorusStartConst`).
  **`jointExistenceWithGap_of_torusStartConstOne`**: it gives `JointExistenceWithGap`.
* **`doublingDefect_eq_levelZero`**: when a volume `p'` has twice the side of `p` at the same cutoff and the **same
  bare coupling**, line A's doubling defect is the difference of the logarithms of two integrals of their level-0
  effective densities (`History.partition_eq`), i.e. a statement about their reference level alone.

## What it means for the inequality

The recast of line A's start onto their reference level holds exactly under one condition: that two volumes of the
family, one of twice the side of the other, share their bare coupling. Their history fixes the coupling `bar` at
level 0 on every volume (`History.Selected.reaches`) and shares only the paths across volumes (`path_shared`): the
bare coupling `β N p N` may depend on the volume (`PLAN.md`, fact F6), and nothing of theirs says it does not. So the
recast is not available for their families as they stand, and with it the start would still be the gap: the
finite-size correction of the level-0 free energy, at coupling `bar > 6.5·10⁵`, falling exponentially on tori far
larger than its correlation length.

## Not here

* Whether their construction can be run with a bare coupling shared across volumes.
* The inequality itself.
-/

set_option autoImplicit false

noncomputable section

/-! ## The start along their blocks, at one family -/

namespace YangMills.PenaltyOne

variable {g : GaugeGroup}

/-- **The start along their own blocks at one family**: the body of `FamilyOwnStart`. -/
def OwnStartAt (C : YM.Family g.core) (o : YM.Extraction.Order) : Prop :=
  ∀ c : ℝ, 0 < c → ∃ Δ : ℝ, 0 < Δ ∧
    ∀ᶠ x in o.fuse, ∃ (k : ℕ) (n₀ n₁ : YM.Lattice.Side),
      ((C.side x.1 x.2 : ℕ+) : ℕ) = BlockRoute.W (fun j => ((C.S.block j : ℕ+) : ℕ)) k * n₀ ∧
      (n₁ : ℕ) = 2 * n₀ ∧
      Real.log (YM.Wilson.partition g.core n₀ (C.beta x.1 x.2))
          - Real.log (YM.Wilson.partition g.core n₁ (C.beta x.1 x.2)) / 16
        ≤ c * Real.exp (-(Δ * (C.S.a x.1 * ((n₀ : ℕ) : ℝ))))

/-- The own torus is a start cube with no blocks (the proof of `ownStart_of_ownTorusStart`, at one family). -/
theorem ownStartAt_of_torusStartAt (C : YM.Family g.core) (o : YM.Extraction.Order)
    (h : CentrelessDoors.TorusStartAt C o) : OwnStartAt C o := by
  intro c hc
  obtain ⟨Δ, hΔ, hev⟩ := h c hc
  refine ⟨Δ, hΔ, hev.mono fun x hx => ⟨0, C.side x.1 x.2, 2 * C.side x.1 x.2, ?_, ?_, hx⟩⟩
  · rw [BlockRoute.W_zero, one_mul]
  · rw [PNat.mul_coe]
    rfl

end YangMills.PenaltyOne

namespace YangMills

open Filter
open YM YM.Spec
open MeasureTheory
open TimeDefectRoute ChessRoute BlockRoute TorusFactor
open scoped Topology

/-- **The start along their blocks gives the own-period defect with a rate, at one family** (the proof of
`familyPeriodRate_of_ownStart`, at one family). -/
theorem PenaltyOne.periodRateAt_of_ownStartAt {g : GaugeGroup} (C : YM.Family g.core) (hm : C.Makes)
    (o : YM.Extraction.Order) (h : PenaltyOne.OwnStartAt C o) :
    ∃ Δ : ℝ, 0 < Δ ∧ ∀ᶠ x in o.fuse, periodDefect C x ≤ Real.exp (-(Δ * ((C.S.period x.2 : ℕ+) : ℕ))) := by
  obtain ⟨B₀, -, hRB⟩ := family_reserveBudget 4 C.path.levels
  generalize TorusFactor.reserve (Real.log (16 * 3 ^ (4 - 1))) (((2 * (4 - 1) : ℕ)) : ℝ) B₀
      (fun j => ((C.path.levels.clock.schedule.block j : ℕ+) : ℕ)) = τ at hRB
  have hb0 : 2 ≤ ((C.S.block 0 : ℕ+) : ℕ) := (hRB 0).1
  have hτ0 : 0 ≤ τ 0 := (hRB 0).2.1
  have hθ := BoxWinding.theta_pos 4 hb0
  have hE0 : 0 < Real.exp (-τ 0) := Real.exp_pos _
  have hE1 : Real.exp (-τ 0) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hc : 0 < BoxWinding.theta 4 ((C.S.block 0 : ℕ+) : ℕ) * Real.exp (-τ 0) / 2 := by positivity
  obtain ⟨Δ, hΔ, hev⟩ := h _ hc
  refine ⟨Δ, hΔ, hev.mono fun x hx => ?_⟩
  obtain ⟨k, n₀, n₁, hn, h1, h0⟩ := hx
  have hβ := beta_nonneg hm x.1 x.2
  have ha := C.S.a_pos x.1
  have ht0 : 0 ≤ Δ * (C.S.a x.1 * ((n₀ : ℕ) : ℝ)) :=
    mul_nonneg hΔ.le (mul_nonneg ha.le (Nat.cast_nonneg _))
  have hρ0 : 0 < Real.exp (-(Δ * (C.S.a x.1 * ((n₀ : ℕ) : ℝ)))) := Real.exp_pos _
  have hρ1 : Real.exp (-(Δ * (C.S.a x.1 * ((n₀ : ℕ) : ℝ)))) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  -- the start, for the doubling
  have hnd2 : BoxWinding.nd 2 (TorusExtension.torusL g.core (C.beta x.1 x.2)) (fun _ => (n₀ : ℕ))
      ≤ BoxWinding.theta 4 ((C.S.block 0 : ℕ+) : ℕ) * Real.exp (-τ 0) / 2
        * Real.exp (-(Δ * (C.S.a x.1 * ((n₀ : ℕ) : ℝ)))) := by
    rw [TorusWinding.nd_cube g.core _ (by norm_num : 0 < 2) h1]
    have e16 : (((2 : ℕ) : ℝ)) ^ 4 = 16 := by norm_num
    rw [e16]
    exact h0
  have h2 : Real.exp (-τ 0) * Real.exp (-(Δ * (C.S.a x.1 * ((n₀ : ℕ) : ℝ)))) ≤ 1 := by nlinarith
  have h3 : BoxWinding.theta 4 ((C.S.block 0 : ℕ+) : ℕ) * Real.exp (-τ 0) / 2
        * Real.exp (-(Δ * (C.S.a x.1 * ((n₀ : ℕ) : ℝ))))
      ≤ BoxWinding.theta 4 ((C.S.block 0 : ℕ+) : ℕ) := by
    nlinarith [mul_le_mul_of_nonneg_left h2 hθ.le]
  -- it is below the threshold of the doubling
  have hθ2 : BoxWinding.theta 4 ((C.S.block 0 : ℕ+) : ℕ) ≤ BoxWinding.theta 4 2 :=
    theta_anti 4 (by norm_num) hb0
  have hthr : BoxWinding.nd 2 (TorusExtension.torusL g.core (C.beta x.1 x.2)) (fun _ => (n₀ : ℕ))
      ≤ BoxWinding.theta (Fintype.card (Fin 4)) 2 := by
    rw [Fintype.card_fin]
    linarith
  -- the change of factor to their first block
  have hy : FactorChange.Pos (fun _ : Fin 4 => (n₀ : ℕ)) := fun _ => n₀.pos
  have hcf := torus_change_of_factor g.core (C.beta x.1 x.2) hβ (b := 2) le_rfl
    (c := ((C.S.block 0 : ℕ+) : ℕ)) (by omega) hy hthr
  have hstart : BoxWinding.nd ((C.S.block 0 : ℕ+) : ℕ) (TorusExtension.torusL g.core (C.beta x.1 x.2))
        (fun _ => (n₀ : ℕ))
      ≤ BoxWinding.theta 4 ((C.S.block 0 : ℕ+) : ℕ)
        * (Real.exp (-(Δ * (C.S.a x.1 * ((n₀ : ℕ) : ℝ)))) * Real.exp (-τ 0)) := by
    have e : 2 * (BoxWinding.theta 4 ((C.S.block 0 : ℕ+) : ℕ) * Real.exp (-τ 0) / 2
          * Real.exp (-(Δ * (C.S.a x.1 * ((n₀ : ℕ) : ℝ)))))
        = BoxWinding.theta 4 ((C.S.block 0 : ℕ+) : ℕ)
          * (Real.exp (-(Δ * (C.S.a x.1 * ((n₀ : ℕ) : ℝ)))) * Real.exp (-τ 0)) := by ring
    linarith
  -- the chain through their first `k` blocks
  have hd := torus_block_defect g.core (C.beta x.1 x.2) hβ hRB hρ0.le hρ1 hstart k hn
  have hper : C.S.a x.1 * (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ) = (((C.S.period x.2 : ℕ+) : ℕ) : ℝ) :=
    C.S.span_side x.1 x.2
  have eside : (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ)
      = (BlockRoute.W (fun j => ((C.S.block j : ℕ+) : ℕ)) k : ℝ) * ((n₀ : ℕ) : ℝ) := by
    rw [hn]; push_cast; ring
  have e : Real.exp (-(Δ * (C.S.a x.1 * ((n₀ : ℕ) : ℝ))))
        ^ (BlockRoute.W (fun j => ((C.S.block j : ℕ+) : ℕ)) k)
      = Real.exp (-(Δ * (((C.S.period x.2 : ℕ+) : ℕ) : ℝ))) := by
    rw [← Real.exp_nat_mul, ← hper, eside]
    congr 1
    ring
  have hfin : periodDefect C x
      ≤ Real.exp (-(Δ * (C.S.a x.1 * ((n₀ : ℕ) : ℝ))))
        ^ (BlockRoute.W (fun j => ((C.S.block j : ℕ+) : ℕ)) k) / 16 := hd
  rw [e] at hfin
  have hpos := Real.exp_pos (-(Δ * (((C.S.period x.2 : ℕ+) : ℕ) : ℝ)))
  linarith

end YangMills

namespace YangMills

open YM YM.Spec
open MeasureTheory Filter
open TimeDefectRoute ChessRoute
open scoped Topology

/-- The rate gives the gap of the transfer spectra, at one family (the proof of `familySliceGapInput_of_periodRate`). -/
theorem PenaltyOne.sliceGapAt_of_periodRateAt {g : GaugeGroup} (C : YM.Family g.core) (hm : C.Makes)
    (o : YM.Extraction.Order)
    (h : ∃ Δ : ℝ, 0 < Δ ∧ ∀ᶠ x in o.fuse, periodDefect C x ≤ Real.exp (-(Δ * ((C.S.period x.2 : ℕ+) : ℕ)))) :
    ∃ Δ : ℝ, 0 < Δ ∧ FamilySliceGap C o Δ := by
  obtain ⟨Δ, hΔ, hev⟩ := h
  obtain ⟨P₀, hP₀⟩ := exists_nat_gt (2 * Real.log 4 / Δ)
  refine ⟨Δ / 2, by positivity, ?_⟩
  filter_upwards [hev, eventually_period_ge C o P₀] with x hx hp
  refine PeriodRate.sliceRatio_of_rate C hm x ?_ hx
  have h1 : (P₀ : ℝ) ≤ (((C.S.period x.2 : ℕ+) : ℕ) : ℝ) := by exact_mod_cast hp
  have h2 := (div_lt_iff₀ hΔ).mp hP₀
  have h3 := mul_le_mul_of_nonneg_left h1 hΔ.le
  linarith

/-- The rate gives the vanishing of the own-period defect, at one family (the proof of
`familyPeriodDefect_of_periodRate`). -/
theorem PenaltyOne.periodDefectAt_of_periodRateAt {g : GaugeGroup} (C : YM.Family g.core) (o : YM.Extraction.Order)
    (h : ∃ Δ : ℝ, 0 < Δ ∧ ∀ᶠ x in o.fuse, periodDefect C x ≤ Real.exp (-(Δ * ((C.S.period x.2 : ℕ+) : ℕ)))) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x in o.fuse, periodDefect C x < ε := by
  intro ε hε
  obtain ⟨Δ, hΔ, hev⟩ := h
  obtain ⟨P₀, hP₀⟩ := exists_nat_gt (-Real.log ε / Δ)
  filter_upwards [hev, eventually_period_ge C o P₀] with x hx hp
  refine lt_of_le_of_lt hx ?_
  have h1 : (P₀ : ℝ) ≤ (((C.S.period x.2 : ℕ+) : ℕ) : ℝ) := by exact_mod_cast hp
  have h2 := (div_lt_iff₀ hΔ).mp hP₀
  have h3 := mul_le_mul_of_nonneg_left h1 hΔ.le
  calc Real.exp (-(Δ * (((C.S.period x.2 : ℕ+) : ℕ) : ℝ))) < Real.exp (Real.log ε) :=
        Real.exp_lt_exp.mpr (by linarith)
    _ = ε := Real.exp_log hε

end YangMills

namespace YangMills

open ChessRoute ChessThermal BrickPairs TransferTrace TimeDefectRoute
open MeasureTheory Filter
open scoped Topology

/-- The bounded chessboard expectation and a vanishing time defect, at one family (the proof of
`familyChessDefect_of_bound`, with `familyChessBound`). -/
theorem PenaltyOne.chessDefectAt {g : GaugeGroup} (hg : g.IsSimple) (C : YM.Family g.core) (hm : C.Makes)
    (o : YM.Extraction.Order) (S : YM.Table C.book) (F : YM.Spec.Final C o S)
    (hD : ∀ ε : ℝ, 0 < ε → ∀ᶠ x in o.fuse, periodDefect C x < ε) :
    ∀ (m : ℕ) (W : Fin m → YM.Table.PastTest C.book YM.timeAxis) (c : Fin m → ℂ) (ε : ℝ), 0 < ε →
      ∀ᶠ x in o.fuse, chess C W c x.1 x.2 * (periodDefect C x * Real.exp (periodDefect C x)) < ε := by
  intro m W c ε hε
  obtain ⟨B, hBev⟩ := familyChessBound g hg C hm o S F m W c
  have hB' : (0 : ℝ) < max B 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hδ : 0 < min 1 (ε / (2 * max B 1 * Real.exp 1)) :=
    lt_min one_pos (div_pos hε (by positivity))
  filter_upwards [hBev, hD _ hδ] with x hb hd
  have hd0 : 0 ≤ periodDefect C x :=
    SliceDoubling.defect_nonneg YM.timeAxis _ (beta_nonneg hm x.1 x.2) (C.side x.1 x.2).pos
  have hd1 : periodDefect C x < 1 := lt_of_lt_of_le hd (min_le_left _ _)
  have hd2 : periodDefect C x < ε / (2 * max B 1 * Real.exp 1) := lt_of_lt_of_le hd (min_le_right _ _)
  have hexp : Real.exp (periodDefect C x) ≤ Real.exp 1 := Real.exp_le_exp.mpr hd1.le
  have hX0 : 0 ≤ periodDefect C x * Real.exp (periodDefect C x) := mul_nonneg hd0 (Real.exp_pos _).le
  have hX : periodDefect C x * Real.exp (periodDefect C x) ≤ periodDefect C x * Real.exp 1 :=
    mul_le_mul_of_nonneg_left hexp hd0
  have hcb : chess C W c x.1 x.2 ≤ max B 1 := hb.trans (le_max_left _ _)
  have h1 : chess C W c x.1 x.2 * (periodDefect C x * Real.exp (periodDefect C x))
      ≤ max B 1 * (periodDefect C x * Real.exp 1) :=
    (mul_le_mul_of_nonneg_right hcb hX0).trans (mul_le_mul_of_nonneg_left hX hB'.le)
  have h2 : max B 1 * (periodDefect C x * Real.exp 1) < ε := by
    have he : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
    have h3 : periodDefect C x * (2 * max B 1 * Real.exp 1) < ε := by
      rwa [lt_div_iff₀ (by positivity)] at hd2
    nlinarith
  exact lt_of_le_of_lt h1 h2

/-- T7c on quadrature pairs, at one family (the proof of `quadThermal_of_chessDefect`). -/
theorem PenaltyOne.quadThermalAt {g : GaugeGroup} (C : YM.Family g.core) (hm : C.Makes) (o : YM.Extraction.Order)
    (h : ∀ (m : ℕ) (W : Fin m → YM.Table.PastTest C.book YM.timeAxis) (c : Fin m → ℂ) (ε : ℝ), 0 < ε →
      ∀ᶠ x in o.fuse, chess C W c x.1 x.2 * (periodDefect C x * Real.exp (periodDefect C x)) < ε) :
    ∀ (m : ℕ) (W : Fin m → YM.Table.PastTest C.book YM.timeAxis) (c : Fin m → ℂ) (ε : ℝ), 0 < ε →
      ∀ᶠ x in o.fuse, ∃ Q : LatticeQuadPairs C x W c, ∀ᶠ j in atTop, Q.toPairRep.thermal j ≤ ε := by
  intro m W c ε hε
  filter_upwards [h m W c (ε ^ 2) (by positivity), quarterSlab C hm o W c] with x hx hq
  obtain ⟨D, b, R, hper, h4, h0, h1, h2, hch⟩ := hq
  have hth := (brickChess D (beta_nonneg hm x.1 x.2) b hper h4).thermal_le (beta_nonneg hm x.1 x.2) hε
    (by rw [hch]; exact hx)
  exact ⟨(brickChess D (beta_nonneg hm x.1 x.2) b hper h4).toQuadPairs.recast h0 h1 h2, hth⟩

/-- T7c, at one family (the proof of `thermalVanishes_of_quadThermal`). -/
theorem PenaltyOne.thermalAt {g : GaugeGroup} (C : YM.Family g.core) (o : YM.Extraction.Order)
    (h : ∀ (m : ℕ) (W : Fin m → YM.Table.PastTest C.book YM.timeAxis) (c : Fin m → ℂ) (ε : ℝ), 0 < ε →
      ∀ᶠ x in o.fuse, ∃ Q : LatticeQuadPairs C x W c, ∀ᶠ j in atTop, Q.toPairRep.thermal j ≤ ε) :
    ∀ (m : ℕ) (W : Fin m → YM.Table.PastTest C.book YM.timeAxis) (c : Fin m → ℂ) (ε : ℝ), 0 < ε →
      ∀ᶠ x in o.fuse, ∃ Q : LatticePairRep C x W c, ∀ᶠ j in atTop, Q.thermal j ≤ ε := by
  intro m W c ε hε
  exact (h m W c ε hε).mono fun x ⟨Q, hQ⟩ => ⟨Q.toPairRep, hQ⟩

end YangMills

namespace YangMills

open YM YM.Spec YM.OPE YM.OPE.Orbits YM.Boundary
open MeasureTheory Filter
open YM.Slice YM.TimeKernel
open YangMills.SliceGaussLaw YangMills.TraceConcentration YangMills.OpeningTrace YangMills.OpeningTraceWilson
open TimeDefectRoute
open scoped Topology NNReal

/-- T7, at one family (the proof of `sliceTransferBridge_of_thermalVanishes`). -/
theorem PenaltyOne.bridgeAt {g : GaugeGroup} (C : YM.Family g.core) (o : Extraction.Order)
    (h : ∀ (m : ℕ) (W : Fin m → YM.Table.PastTest C.book YM.timeAxis) (c : Fin m → ℂ) (ε : ℝ), 0 < ε →
      ∀ᶠ x in o.fuse, ∃ Q : LatticePairRep C x W c, ∀ᶠ j in atTop, Q.thermal j ≤ ε) :
    ∀ Δ : ℝ, 0 < Δ → FamilySliceGap C o Δ →
      ∃ (ℓ : ℝ≥0) (κ : ℝ), 0 < ℓ ∧ 0 ≤ κ ∧ κ < 1 ∧ LatticeGapAbove C o (ℓ + ℓ) κ := by
  intro Δ hΔ hfam
  refine ⟨TimeDefectRoute.half, Real.exp (-Δ), by unfold TimeDefectRoute.half; positivity, (Real.exp_pos _).le,
    Real.exp_lt_one_iff.mpr (by linarith), ?_⟩
  intro m W c ε hε
  filter_upwards [hfam, h m W c (4 * ε) (by positivity)] with x hx hth
  obtain ⟨Q, hQ⟩ := hth
  have hk : Real.exp (-(Δ * C.S.a x.1)) ^ (C.S.denominator x.1).val = Real.exp (-Δ) := by
    rw [← Real.exp_nat_mul]
    congr 1
    have hd : ((C.S.denominator x.1).val : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (C.S.denominator x.1).ne_zero
    show ((C.S.denominator x.1).val : ℝ) * -(Δ * ((C.S.denominator x.1).val : ℝ)⁻¹) = -Δ
    field_simp
  exact Q.gap hx hk.le (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by linarith)) hQ

/-- **Line A's start with one constant, at the families their construction returns (open).** As
`FamilyTorusStartConst`, asked only of the families with their history whose kernel has penalty one: the family
`YangMills.constructed g hg 1` returns, which every door of line A uses. -/
def PenaltyOne.FamilyTorusStartConstOne : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∀ C : YM.Family g.core, C.Makes → C.path.levels.clock.kernel.penalty = 1 →
    ∀ (o : YM.Extraction.Order) (S : YM.Table C.book), YM.Spec.Final C o S → CentrelessDoors.TorusStartConstAt C o

/-- It is weaker than `FamilyTorusStartConst`. -/
theorem PenaltyOne.torusStartConstOne_of_const (h : CentrelessDoors.FamilyTorusStartConst) :
    PenaltyOne.FamilyTorusStartConstOne :=
  fun g hg C hm _ o S F => h g hg C hm o S F

/-- **The door at penalty one**: line A's start with one constant, at the families their construction returns,
gives `JointExistenceWithGap` (the proof of `jointExistenceWithGap_of_sliceGap`, with the chain of line A run at the
one family it uses). -/
theorem PenaltyOne.jointExistenceWithGap_of_torusStartConstOne (h : PenaltyOne.FamilyTorusStartConstOne) :
    JointExistenceWithGap := by
  intro g hg
  obtain ⟨C, hpen, hmakes, hreg, orders⟩ := YangMills.constructed.{0, 0} g hg 1 zero_lt_one
  refine ⟨wilsonFamily C, hreg, fun p hp => ?_⟩
  obtain ⟨q, S, F, L, Q, M, X, core, -⟩ := orders ⟨.full, ⟨p, hp⟩⟩
  have hT := h g hg C hmakes hpen _ S F
  have hO := PenaltyOne.ownStartAt_of_torusStartAt C _ ((CentrelessDoors.torusStartAt_iff_const C _).mpr hT)
  have hR := PenaltyOne.periodRateAt_of_ownStartAt C hmakes _ hO
  obtain ⟨Δ, hΔ, hfam⟩ := PenaltyOne.sliceGapAt_of_periodRateAt C hmakes _ hR
  have hD := PenaltyOne.periodDefectAt_of_periodRateAt C _ hR
  have hCh := PenaltyOne.chessDefectAt hg C hmakes _ S F hD
  have hQ := PenaltyOne.quadThermalAt C hmakes _ hCh
  have hTh := PenaltyOne.thermalAt C _ hQ
  obtain ⟨ℓ, κ, hℓ, hκ0, hκ1, hc⟩ := PenaltyOne.bridgeAt C _ hTh Δ hΔ hfam
  obtain ⟨Δ', hΔ'⟩ := hasMassGap_of_gapAbove F Q core hℓ hκ1 (gapAbove_of_lattice F hc)
  exact ⟨q.per, q.per.monotone, hierarchy F Q, core, Δ', hΔ'⟩

end YangMills

/-! ## Line A's defect at level 0, when two volumes share their bare coupling -/

namespace YangMills

open MeasureTheory

/-- **The doubling defect at their reference level, under a shared bare coupling.** If the volume `p'` has twice the
side of `p` at the same cutoff and the same bare coupling, line A's doubling defect is a statement about the
level-0 densities of their history alone: by their `History.partition_eq`, each partition function is the integral
of the level-0 effective density on its torus of spacing one. Their history fixes the coupling `bar` at level 0 on
every volume (`reaches`) and lets the bare coupling depend on the volume (fact F6 of `PLAN.md`), so the
hypothesis `hβ` is not known for their families. -/
theorem PenaltyOne.doublingDefect_eq_levelZero {g : GaugeGroup} (C : YM.Family g.core) (hm : C.Makes) (N p p' : ℕ)
    (hside : ((C.side N p' : ℕ+) : ℕ) = 2 * ((C.side N p : ℕ+) : ℕ))
    (hβ : C.path.β N p' N = C.path.β N p N) :
    StiffnessDoor.doublingDefect g (C.side N p) (C.beta N p) =
      Real.log (∫ U, (C.path.rep N p 0).eval U ∂YM.Wilson.prior g.core (C.S.side 0 p))
        - Real.log (∫ U, (C.path.rep N p' 0).eval U ∂YM.Wilson.prior g.core (C.S.side 0 p')) / 16 := by
  have h1 := YM.RG.History.partition_eq C.path hm.wilson N p 0 (Nat.zero_le N)
  have h2 := YM.RG.History.partition_eq C.path hm.wilson N p' 0 (Nat.zero_le N)
  have e : C.S.side N p' = 2 * C.side N p := PNat.eq (by rw [PNat.mul_coe]; exact hside)
  rw [h1, h2, hβ, e]
  rfl

end YangMills
