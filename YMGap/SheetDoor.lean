import YMGap.SheetPurity

/-!
# The doors of the sheet: the vortex line at the terminal (2026-11-18)

## Where this comes from

Tom, 2026-11-18: "is it all wired up to the proof and route and have properly docstring as per the reules"; to
"Write the door to the terminal (and the SheetPurity join)?": "Write the doors".

The vortex line (`VortexBlock`, `SheetKernel`, `SheetPurity`) ended at `VortexDecay.VortexArea` and the area law
(`SheetKernel.vortexArea_of_twists`, `familyWilsonArea_of_twists`); no door to `JointExistenceWithGap` used it
(`dag/INVENTORY.md`: none of its theorems on a route). But `VortexArea` is one of the two halves of
`VortexDecay.FamilyCentreHalves`, which reaches the terminal (`VortexDecay.jointExistenceWithGap_of_halves`, through
`SplitDoor`); the other half is `VortexDecay.NoFluxDecay`. This file joins them.

## What is here

* `FamilyVortexTwistHalves`: for every simple group and every family with their final specification, centre data in
  the time axis with a scalar of finite order, `SheetKernel.FamilyVortexTwists` (the sheet's inputs twist by twist and
  a start cube) and `NoFluxDecay` (the states with no flux). **`jointExistenceWithGap_of_vortexTwists`**: they give
  `JointExistenceWithGap`.
* `FamilySheetPurity`: as `FamilyVortexTwists`, with each twist's defect on each step asked as excited weight,
  `SheetPurity.SheetWeightBelow` along the direction of that step (`j` for the step that winds `j`, `k` for the step
  that winds `k`). **`familyVortexTwists_of_purity`**: it gives `FamilyVortexTwists`, each defect being `≤ 0`
  (`SheetPurity.twistDefect_nonpos`) and so below the bound `e^{−W_m² λ₀}/(b_m + 1) > 0`; the tori of each step are
  `VortexBlock.wound` with one direction more (`rest_wound_insert`, `wound_insert_self`).
* `FamilySheetPurityHalves`, `vortexTwistHalves_of_purity`, **`jointExistenceWithGap_of_sheetPurity`**: excited weight
  along the sheet, a start cube and the no-flux half give the terminal.

## The open inputs at these doors

* The sheet's: `SheetWeightBelow` for the Wilson kernels at the family's couplings, on every wound torus of the chain.
  It is not unconditional: on the exact `ℤ₂` tori it fails at sheet length `1` and past the transition
  (`scratch_vortex_letter/sheet_weight.out`, `sheet_spectra.out`). Its equivalent area form is `SheetArea`; the
  alternative input of `SheetColour` is false for non-abelian groups (`TwistFano`, header).
* The start: `xvortexDeficit` at the start cube `c 0` at most `e^{−λ₀}`, with `ρ (a c₀)² ≤ λ₀ − chainLoss`; this is
  the start of line A in another form (`FluxCost`, `FamilyOwnStart`).
* The no-flux half, `NoFluxDecay`, as in `jointExistenceWithGap_of_halves`.

Nothing on `WordLossContraction`.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.SheetDoor

open MeasureTheory Function Filter
open YM YM.Lattice YM.Wilson YM.Slice YM.TimeKernel YM.Analysis
open YangMills.TorusLeaf YangMills.TorusLattice YangMills.TorusTwist YangMills.VortexBlock YangMills.SheetKernel
  YangMills.SheetPurity YangMills.VortexDecay

/-! ## 1. The door with the sheet's inputs twist by twist -/

/-- **The two halves, with the vortex half twist by twist**: for every simple group and every family with their final
specification, centre data in the time axis, a scalar of finite order, the sheet's inputs (`FamilyVortexTwists`) and
the no-flux half. -/
def FamilyVortexTwistHalves : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∀ C : YM.Family g.core, C.Makes →
    ∀ (o : YM.Extraction.Order) (S : YM.Table C.book), YM.Spec.Final C o S →
      ∃ (D : CentreData g) (ω : ℂ), D.a = timeAxis ∧ IsScalar D.z ω ∧ ω ^ (D.q + 1) = 1 ∧
        FamilyVortexTwists C o D ∧ NoFluxDecay C o D

/-- **The door: the sheet's inputs twist by twist and the no-flux half give the terminal**
(`SheetKernel.vortexArea_of_twists`, `VortexDecay.jointExistenceWithGap_of_halves`). -/
theorem jointExistenceWithGap_of_vortexTwists (h : FamilyVortexTwistHalves) : JointExistenceWithGap :=
  jointExistenceWithGap_of_halves fun g hg C hm o S F => by
    obtain ⟨D, ω, hDa, hz, hωq, hT, hN⟩ := h g hg C hm o S F
    exact ⟨D, vortexArea_of_twists C hm o D hDa hz hωq hT, hN⟩

/-! ## 2. The sheet's inputs as excited weight -/

section Purity

variable {g : GaugeGroup}

/-- **The sheet's inputs as excited weight, along the family.** As `FamilyVortexTwists`, with each twist's defect on
each step asked as `SheetWeightBelow`: along `j` for the step from `wound ∅` to `wound {j}`, along `k` for the step
from `wound {j}` to `wound {k, j}`. -/
def FamilySheetPurity (C : YM.Family g.core) (o : YM.Extraction.Order) (D : CentreData g) : Prop :=
  ∃ ρ : ℝ, 0 < ρ ∧ ∃ (j k : Axis) (hja : j ≠ D.a) (hji : j ≠ D.i.val) (hka : k ≠ D.a) (hki : k ≠ D.i.val), j ≠ k ∧
    ∀ᶠ x in o.fuse, ∃ (K : ℕ) (c B : ℕ → Side) (lam0 : ℝ),
      (∀ m, c (m + 1) = B m * c m) ∧ c K = C.side x.1 x.2 ∧ B K = 2 ∧
      xvortexDeficit (q := D.q + 1) (G := g.core) (x := fun _ => c 0) D.a (C.beta x.1 x.2) D.z D.i (-1)
        ≤ Real.exp (-lam0) ∧
      (∀ (hβ : 0 ≤ C.beta x.1 x.2), ∀ m < K + 1, ∀ e : ZMod (D.q + 1),
        SheetWeightBelow g.core j (rest j (wound (c m) (B m) ∅)) hβ
            (gsliceTwist j (D.z ^ e.val) D.i (Ne.symm hja) (Ne.symm hji) (y := rest j (wound (c m) (B m) ∅)) (-1))
            (B m) ((wound (c m) (B m) ∅ j : ℕ+) : ℕ) ∧
          SheetWeightBelow g.core k (rest k (wound (c m) (B m) {j})) hβ
            (gsliceTwist k (D.z ^ e.val) D.i (Ne.symm hka) (Ne.symm hki) (y := rest k (wound (c m) (B m) {j})) (-1))
            (B m) ((wound (c m) (B m) {j} k : ℕ+) : ℕ)) ∧
      ρ * (C.S.a x.1 * ((c 0 : ℕ+) : ℕ)) ^ 2 ≤ lam0 - chainLoss g.core (C.beta x.1 x.2) j k c B (K + 1)

/-- **Excited weight along the sheet gives the sheet's inputs**: each twist's defect is `≤ 0`
(`SheetPurity.twistDefect_nonpos`), below the bound of `FamilyVortexTwists`. -/
theorem familyVortexTwists_of_purity (C : YM.Family g.core) (hm : C.Makes) (o : YM.Extraction.Order)
    (D : CentreData g) (h : FamilySheetPurity C o D) : FamilyVortexTwists C o D := by
  obtain ⟨ρ, hρ, j, k, hja, hji, hka, hki, hjk, hev⟩ := h
  refine ⟨ρ, hρ, j, k, hja, hji, hka, hki, hjk, hev.mono fun x hx => ?_⟩
  obtain ⟨K, c, B, lam0, hc, hcK, hBK, h0, hw, hloss⟩ := hx
  refine ⟨K, c, B, lam0, hc, hcK, hBK, h0, fun m hm' e => ?_, hloss⟩
  have hβ := TimeDefectRoute.beta_nonneg hm x.1 x.2
  have hM : 0 ≤ Real.exp (-((BlockRoute.W (fun m => (B m : ℕ)) m : ℝ) ^ 2 * lam0)) / ((B m : ℝ) + 1) := by
    positivity
  obtain ⟨w1, w2⟩ := hw hβ m hm' e
  have hrest1 : rest j (wound (c m) (B m) {j}) = rest j (wound (c m) (B m) ∅) := by
    have := rest_wound_insert (c m) (B m) (S := (∅ : Finset Axis)) (d := j)
    rwa [Finset.insert_empty] at this
  have hj1 : ((wound (c m) (B m) {j} j : ℕ+) : ℕ) = (B m : ℕ) * ((wound (c m) (B m) ∅ j : ℕ+) : ℕ) := by
    have := wound_insert_self (c m) (B m) (S := (∅ : Finset Axis)) (d := j) (Finset.notMem_empty j)
    rwa [Finset.insert_empty] at this
  have hrest2 : rest k (wound (c m) (B m) {k, j}) = rest k (wound (c m) (B m) {j}) :=
    rest_wound_insert (c m) (B m) (S := ({j} : Finset Axis)) (d := k)
  have hkj : k ∉ ({j} : Finset Axis) := by simpa using hjk.symm
  have hj2 : ((wound (c m) (B m) {k, j} k : ℕ+) : ℕ) = (B m : ℕ) * ((wound (c m) (B m) {j} k : ℕ+) : ℕ) :=
    wound_insert_self (c m) (B m) (S := ({j} : Finset Axis)) (d := k) hkj
  refine ⟨le_trans ?_ hM, le_trans ?_ hM⟩
  · exact twistDefect_nonpos hβ D.i (Ne.symm hja) (Ne.symm hji) _ _ hrest1 (Nat.succ_le_of_lt (B m).pos) hj1 e w1
  · exact twistDefect_nonpos hβ D.i (Ne.symm hka) (Ne.symm hki) _ _ hrest2 (Nat.succ_le_of_lt (B m).pos) hj2 e w2

end Purity

/-- **The two halves, with the vortex half as excited weight along the sheet.** -/
def FamilySheetPurityHalves : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∀ C : YM.Family g.core, C.Makes →
    ∀ (o : YM.Extraction.Order) (S : YM.Table C.book), YM.Spec.Final C o S →
      ∃ (D : CentreData g) (ω : ℂ), D.a = timeAxis ∧ IsScalar D.z ω ∧ ω ^ (D.q + 1) = 1 ∧
        FamilySheetPurity C o D ∧ NoFluxDecay C o D

theorem vortexTwistHalves_of_purity (h : FamilySheetPurityHalves) : FamilyVortexTwistHalves :=
  fun g hg C hm o S F => by
    obtain ⟨D, ω, hDa, hz, hωq, hP, hN⟩ := h g hg C hm o S F
    exact ⟨D, ω, hDa, hz, hωq, familyVortexTwists_of_purity C hm o D hP, hN⟩

/-- **The door: excited weight along the sheet, a start cube and the no-flux half give the terminal.** -/
theorem jointExistenceWithGap_of_sheetPurity (h : FamilySheetPurityHalves) : JointExistenceWithGap :=
  jointExistenceWithGap_of_vortexTwists (vortexTwistHalves_of_purity h)

end YangMills.SheetDoor
