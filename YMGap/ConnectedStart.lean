import YMGap.TwoComponent

/-!
# Line A's start for connected groups (2026-11-19)

## Where this comes from

Tom, 2026-11-19, after `TwoComponent` (line A's start is false for `SO(3) × ℤ/2`): "Yes, connected only". The start is
asked of every simple `GaugeGroup`; a group with two components has a discrete part whose degenerate vacua keep the
doubling defect above a constant. This file asks the start of connected groups only, and gives it its own door.

## What is here

* `ConnectedGroup g`: the image of `g` in its unitary group is connected.
* `JointExistenceWithGapAt g`: the terminal at one group (`JointExistenceWithGap` is `∀ g, g.IsSimple → …At g`,
  `jointExistenceWithGap_iff`); `JointExistenceWithGapConnected`: the terminal at every simple connected group.
* `StartAt g`: line A's start at penalty one, at one group (the body of `PenaltyOne.FamilyTorusStartConstOne`).
  **`jointExistenceWithGapAt_of_startAt`**: the start at `g` gives the terminal at `g` (the proof of
  `PenaltyOne.jointExistenceWithGap_of_torusStartConstOne`, run at one group).
* **`FamilyStartConnected`**: line A's start, asked of simple connected groups only. Door
  **`jointExistenceWithGapConnected_of_start`**. `startConnected_of_one`: it is weaker than
  `FamilyTorusStartConstOne`.
* **`not_connected₂`**: `SO(3) × ℤ/2` is not connected (`M ↦ M E` takes the two values `±E`). So the counterexample
  of `TwoComponent` is outside the restricted statement; **`startAt₂_false`**: the start fails at it.

## What it does not do

The connected start is open. Its door reaches the terminal at connected groups only; the terminal at a group with
several components (such as `SO(3) × ℤ/2`) needs another argument.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.ConnectedStart

open YM Filter

/-- **A connected gauge group**: its image in its unitary group is connected. -/
def ConnectedGroup (g : GaugeGroup) : Prop := IsConnected (g.image : Set (UnitaryRepresentation g.n))

/-- The terminal at one group. -/
def JointExistenceWithGapAt (g : GaugeGroup) : Prop := ∃ C : WilsonFamily g,
  WilsonRegularity C ∧ ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧
    ∃ T : Hierarchy C, T.Properties (p ∘ q) ∧ ∃ Δ : ℝ, T.theory.HasMassGap Δ

theorem jointExistenceWithGap_iff :
    JointExistenceWithGap ↔ ∀ g : GaugeGroup, g.IsSimple → JointExistenceWithGapAt g := Iff.rfl

/-- **The terminal at every simple connected group.** -/
def JointExistenceWithGapConnected : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ConnectedGroup g → JointExistenceWithGapAt g

theorem jointExistenceWithGapConnected_of_full (h : JointExistenceWithGap) : JointExistenceWithGapConnected :=
  fun g hg _ => h g hg

/-- Line A's start at penalty one, at one group. -/
def StartAt (g : GaugeGroup) : Prop :=
  ∀ C : YM.Family g.core, C.Makes → C.path.levels.clock.kernel.penalty = 1 →
    ∀ (o : YM.Extraction.Order) (S : YM.Table C.book), YM.Spec.Final C o S → CentrelessDoors.TorusStartConstAt C o

/-- **The door at one group**: line A's start at `g` gives the terminal at `g`. -/
theorem jointExistenceWithGapAt_of_startAt (g : GaugeGroup) (hg : g.IsSimple) (h : StartAt g) :
    JointExistenceWithGapAt g := by
  obtain ⟨C, hpen, hmakes, hreg, orders⟩ := YangMills.constructed.{0, 0} g hg 1 zero_lt_one
  refine ⟨wilsonFamily C, hreg, fun p hp => ?_⟩
  obtain ⟨q, S, F, L, Q, M, X, core, -⟩ := orders ⟨.full, ⟨p, hp⟩⟩
  have hT := h C hmakes hpen _ S F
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

/-- **Line A's start, for connected groups (open).** -/
def FamilyStartConnected : Prop := ∀ g : GaugeGroup, g.IsSimple → ConnectedGroup g → StartAt g

/-- **The connected door**: the connected start gives the terminal at every simple connected group. -/
theorem jointExistenceWithGapConnected_of_start (h : FamilyStartConnected) : JointExistenceWithGapConnected :=
  fun g hg hc => jointExistenceWithGapAt_of_startAt g hg (h g hg hc)

/-- The connected start is weaker than the start at penalty one. -/
theorem startConnected_of_one (h : PenaltyOne.FamilyTorusStartConstOne) : FamilyStartConnected :=
  fun g hg _ => h g hg

/-! ## `SO(3) × ℤ/2` is not connected -/

open YangMills.Centreless YangMills.TwoComponent YangMills.Z2Gauge

/-- **`SO(3) × ℤ/2` has two components**: `M ↦ M E` is `E` on one and `−E` on the other. -/
theorem not_connected₂ : ¬ ConnectedGroup gauge₂ := by
  intro hc
  have hpre := hc.isPreconnected
  set U := {u : Matrix.unitaryGroup (Fin (6 + 1)) ℂ | (u : M7) * E = E} with hU
  set V := {u : Matrix.unitaryGroup (Fin (6 + 1)) ℂ | (u : M7) * E = -E} with hV
  have hUc : IsClosed U := isClosed_eq ((continuous_subtype_val).matrix_mul continuous_const) continuous_const
  have hVc : IsClosed V := isClosed_eq ((continuous_subtype_val).matrix_mul continuous_const) continuous_const
  have hcover : (gauge₂.image : Set (UnitaryRepresentation gauge₂.n)) ⊆ U ∪ V := fun u hu => hu.2.1
  have hdisj : (gauge₂.image : Set (UnitaryRepresentation gauge₂.n)) ∩ (U ∩ V) = ∅ := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro _ h1 h2
    exact E_ne_neg (h1.symm.trans h2)
  rcases (isPreconnected_iff_subset_of_disjoint_closed.mp hpre) U V hUc hVc hcover hdisj with h | h
  · -- the sign block of `−1` is in the group and sends `E` to `−E`
    have hmem : Dun negEl ∈ (gauge₂.image : Set (UnitaryRepresentation gauge₂.n)) := by
      have := mem_image₂_of 1 negEl
      rw [show unSO (1 : SO.El) = 1 from rfl, one_mul] at this
      exact this
    have h1 : (Dun negEl : M7) * E = E := h hmem
    have h2 : (Dun negEl : M7) * E = -E := by
      show Dm negEl * E = -E
      rw [Dm_E, chi_neg, neg_one_smul]
    exact E_ne_neg (h1.symm.trans h2)
  · have hmem : (1 : Matrix.unitaryGroup (Fin (6 + 1)) ℂ) ∈ (gauge₂.image : Set (UnitaryRepresentation gauge₂.n)) :=
      gauge₂.image.one_mem
    have h1 : ((1 : Matrix.unitaryGroup (Fin (6 + 1)) ℂ) : M7) * E = -E := h hmem
    rw [show ((1 : Matrix.unitaryGroup (Fin (6 + 1)) ℂ) : M7) = 1 from rfl, one_mul] at h1
    exact E_ne_neg h1

/-- **The start fails at `SO(3) × ℤ/2`** (the argument of `TwoComponent.not_torusStartConstOne`, which uses its
hypothesis at this one group). -/
theorem startAt₂_false : ¬ StartAt gauge₂ := by
  intro h
  obtain ⟨C, hpen, hm, -, hord⟩ := YangMills.constructed.{0, 0} gauge₂ isSimple₂ 1 one_pos
  obtain ⟨q, S, F, -⟩ := hord YM.Extraction.Order.full
  obtain ⟨K, Δ, hΔ, hev⟩ := h C hm hpen _ S F
  have hbar := ReferenceCoupling.final_bar_gt F
  have hslope := YM.Gauge.slopeConstant_pos (GaugeGroup.coreSimple isSimple₂)
  have hβ : ∀ N p, 30 ≤ C.beta N p := by
    intro N p
    have hb := (hm.wilson.represents N p N le_rfl).band.1
    have hs := MixingExponent.scale_nonneg C N
    have hhat := MixingExponent.hatBeta_eq C N
    show 30 ≤ C.path.β N p N
    rw [hhat] at hb
    nlinarith
  set K' := max K 1 with hK'
  have hK'0 : 0 < K' := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨P₀, hP₀⟩ := exists_nat_gt (Real.log K' / Δ)
  have hfin : ∀ᶠ x in (YM.Extraction.Order.full.refine q).fuse, False := by
    filter_upwards [hev, YangMills.eventually_period_ge C _ P₀] with x hx hp
    have hD := doublingDefect₂_ge (C.side x.1 x.2) (hβ x.1 x.2)
    have hL : (P₀ : ℝ) ≤ C.S.a x.1 * (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ) := by
      rw [C.S.span_side x.1 x.2]; exact_mod_cast hp
    have hexp : K * Real.exp (-(Δ * (C.S.a x.1 * (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ)))) < 1 := by
      have e1 : Real.exp (-(Δ * (C.S.a x.1 * (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ)))) ≤ Real.exp (-(Δ * P₀)) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have e2 : Real.exp (-(Δ * P₀)) < 1 / K' := by
        rw [one_div, ← Real.exp_log hK'0, ← Real.exp_neg, Real.exp_lt_exp]
        have : Real.log K' < Δ * P₀ := by
          have := (div_lt_iff₀ hΔ).mp hP₀; linarith
        linarith
      calc K * Real.exp (-(Δ * (C.S.a x.1 * (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ))))
          ≤ K' * Real.exp (-(Δ * (C.S.a x.1 * (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ)))) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
        _ ≤ K' * Real.exp (-(Δ * P₀)) := mul_le_mul_of_nonneg_left e1 hK'0.le
        _ < K' * (1 / K') := mul_lt_mul_of_pos_left e2 hK'0
        _ = 1 := by field_simp
    have hlog : (1 : ℝ) < 29 / 16 * Real.log 2 := by
      have := Real.log_two_gt_d9; nlinarith
    linarith
  obtain ⟨x, hx⟩ := hfin.exists
  exact hx


end YangMills.ConnectedStart
