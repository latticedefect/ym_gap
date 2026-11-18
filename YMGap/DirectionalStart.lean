import YMGap.BoxFromDirections
import YMGap.TorusExtension
import YMGap.MixingExponent

/-!
# The door from the four one-direction defects of their tori to the start (2026-11-18)

Tom, 2026-11-18: "look at what it connects to in the ymgap lean please"; "Yes, write the door".

## What it joins

`TorusExtension.torusL G β` is the logarithm of the Wilson partition function of the torus with four periods, and
`torus_positivity` proves `TraceDoublingFour.Positivity` for it (another session's, committed with `FluxCost`).
`BoxFromDirections.delta_four_le` bounds a box defect by the largest one-direction defect. Applied to `torusL` at the
family's cube, the start (`BoxDoor.FamilyOwnStart` at `k = 0`) is bounded by four one-direction defects of their own
tori. `FluxCost.doublingDefect_ge_time` bounds it from below by half the time defect on the cube; so the start is
pinched between one-direction defects.

Each one-direction defect is a time defect: along any direction `torusL` is the line of a cross-section
(`torusL_line`), so `D_j` is `2 log Z(M) − log Z(2M)` for the torus with period `M` in the direction `j` and the
other periods fixed. At the cube the first is the family's own time defect (`SliceDoubling.defect`,
`ChessRoute.periodDefect`); the other three are time defects of tori with some periods doubled. Today
`TimeDefectRoute.FamilyDominated` (the letters line) reaches the terminal only through `SliceTransferBridge`, the
open T7; through this door, domination in all four directions would give the start, and `BoxDoor` takes the start
to the terminal, with no T7.

## What is here

* `x1`, `x2`, `x3`, `x4_eq`: the chain from the torus `x` to its double, one direction at a time.
  **`delta_chain`**: `Δ L x = 8 D₀(x) + 4 D₁(x1) + 2 D₂(x2) + D₃(x3)`, for every `L`.
* `torusL_cube`, `torusL_cube_double`: on the cube of side `n` and its double, `torusL` is `log partition`.
* **`start_le_directional`**: on every cubic torus, at every coupling, the doubling defect of `StiffnessDoor` is at
  most `(15/16) ε` when the four one-direction defects of the chain are at most `ε`.
* **`FamilyDirectionalStart`** (open): along the family, the four one-direction defects of `torusL` at its coupling,
  on the chain from its own cube, are at most `c e^{−ΔL}`. **`ownStart_of_directional`**: it gives
  `FamilyOwnStart`; **`jointExistenceWithGap_of_directional`**: the terminal.
* **The family, through the coupling.** The tori of the chain are not tori of the family (PLAN fact F6: the bare
  coupling is shot per volume; `partition_eq` is exact only on the family's own cube). `DirectionalMixingAt g X K`
  (open) asks the four defects as a property of the theory at one coupling: on every torus with all periods at least
  `m ≥ X(2β)`, every one-direction defect at most `K e^{−m/X(2β)}`. `chain_ge`: the chain from the cube of side `n`
  has every period at least `n`. **`directionalStart_of_mixing`**: with `MixingExponent.MixingLengthAt g X` it gives
  `FamilyDirectionalStart`; **`jointExistenceWithGap_of_directionalMixing`**: the terminal. The family enters only
  through the mixing length, whose exponent their running fixes (`MixingExponent`).

## What it does not do

The four defects are not bounded. The first is the family's own time defect (`PeriodRate.FamilyPeriodRate` asks it);
the other three are time defects on tori with periods `(2n, n, n, n)`, `(2n, 2n, n, n)`, `(2n, 2n, 2n, n)` in the
direction not yet doubled, which `SliceDominated` (stated for the family's cubic slice) does not cover. Not a step on
`WordLossContraction`.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.DirectionalStart

open Filter
open YM YM.Lattice YM.Wilson YangMills.SliceGaussLaw YangMills.TraceDoublingFour YangMills.TorusExtension

/-! ## The chain, one direction at a time -/

/-- The torus with the period of the direction `0` doubled. -/
def x1 (x : Fin 4 → ℕ) : Fin 4 → ℕ := Function.update x 0 (2 * x 0)

/-- Then the direction `1`. -/
def x2 (x : Fin 4 → ℕ) : Fin 4 → ℕ := Function.update (x1 x) 1 (2 * x1 x 1)

/-- Then the direction `2`. -/
def x3 (x : Fin 4 → ℕ) : Fin 4 → ℕ := Function.update (x2 x) 2 (2 * x2 x 2)

/-- Then the direction `3`: the double. -/
lemma x4_eq (x : Fin 4 → ℕ) : Function.update (x3 x) 3 (2 * x3 x 3) = fun j => 2 * x j := by
  funext j
  fin_cases j <;> simp [x1, x2, x3, Function.update]

/-- **The box defect along the chain**: `Δ = 8 D₀(x) + 4 D₁(x1) + 2 D₂(x2) + D₃(x3)`. -/
theorem delta_chain (L : (Fin 4 → ℕ) → ℝ) (x : Fin 4 → ℕ) :
    Δ L x = 8 * D L 0 x + 4 * D L 1 (x1 x) + 2 * D L 2 (x2 x) + D L 3 (x3 x) := by
  rw [delta_eq]
  simp only [Fintype.card_fin]
  unfold D
  rw [x4_eq]
  simp only [x1, x2, x3]
  ring

/-- Four defects at most `ε` give the box defect at most `15 ε`. -/
lemma delta_le_of_chain {L : (Fin 4 → ℕ) → ℝ} {x : Fin 4 → ℕ} {ε : ℝ} (h0 : D L 0 x ≤ ε)
    (h1 : D L 1 (x1 x) ≤ ε) (h2 : D L 2 (x2 x) ≤ ε) (h3 : D L 3 (x3 x) ≤ ε) : Δ L x ≤ 15 * ε := by
  rw [delta_chain]
  linarith

/-! ## Their tori: the extension on the cube and its double -/

/-- On the cube of side `n` the extension is `log partition`. -/
lemma torusL_cube (G : Gauge) (β : ℝ) (n : Side) :
    torusL G β (fun _ => (n : ℕ)) = Real.log (partition G n β) := by
  have h := torus_agrees G β n (n : ℕ) n.pos
  rw [CubicRoute.box_self] at h
  rw [h, periodZ_side, Complex.ofReal_re]

/-- On its double, `log partition` of the side `2n`. -/
lemma torusL_cube_double (G : Gauge) (β : ℝ) (n : Side) :
    torusL G β (fun _ => 2 * (n : ℕ)) = Real.log (partition G (2 * n) β) := by
  have h := torus_agrees G β (2 * n) (2 * (n : ℕ)) (by have := n.pos; omega)
  have hb : CubicRoute.box (2 * (n : ℕ)) ((2 * n : Side) : ℕ) = fun _ => 2 * (n : ℕ) := by
    rw [PNat.mul_coe, PNat.val_ofNat, CubicRoute.box_self]
  rw [hb] at h
  rw [h]
  have h2 := periodZ_side (G := G) (n := 2 * n) YM.timeAxis β
  rw [PNat.mul_coe, PNat.val_ofNat] at h2
  rw [h2, Complex.ofReal_re]

/-- **The start from the four one-direction defects of their tori**: on every cubic torus, at every coupling, if
the four defects of `torusL` along the chain from the cube are at most `ε`, the doubling defect is at most
`(15/16) ε`. -/
theorem start_le_directional (g : GaugeGroup) (n : Side) (β : ℝ) {ε : ℝ}
    (h0 : D (torusL g.core β) 0 (fun _ => (n : ℕ)) ≤ ε)
    (h1 : D (torusL g.core β) 1 (x1 fun _ => (n : ℕ)) ≤ ε)
    (h2 : D (torusL g.core β) 2 (x2 fun _ => (n : ℕ)) ≤ ε)
    (h3 : D (torusL g.core β) 3 (x3 fun _ => (n : ℕ)) ≤ ε) :
    StiffnessDoor.doublingDefect g n β ≤ 15 / 16 * ε := by
  have hb := delta_le_of_chain h0 h1 h2 h3
  rw [delta_eq] at hb
  simp only [Fintype.card_fin] at hb
  rw [torusL_cube, torusL_cube_double] at hb
  unfold StiffnessDoor.doublingDefect
  linarith

/-! ## The door -/

/-- **The four one-direction defects along the family (open)**: at all large lattices, the four defects of
`torusL` at the family's coupling, along the chain from its own cube, are at most `c e^{−ΔL}`, `L` the physical
side. -/
def FamilyDirectionalStart : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∀ C : YM.Family g.core, C.Makes →
    ∀ (o : YM.Extraction.Order) (S : YM.Table C.book), YM.Spec.Final C o S →
      ∀ c : ℝ, 0 < c → ∃ Δ' : ℝ, 0 < Δ' ∧ ∀ᶠ x in o.fuse,
        D (torusL g.core (C.beta x.1 x.2)) 0 (fun _ => ((C.side x.1 x.2 : ℕ+) : ℕ))
            ≤ c * Real.exp (-(Δ' * VortexDecay.physSide C x)) ∧
        D (torusL g.core (C.beta x.1 x.2)) 1 (x1 fun _ => ((C.side x.1 x.2 : ℕ+) : ℕ))
            ≤ c * Real.exp (-(Δ' * VortexDecay.physSide C x)) ∧
        D (torusL g.core (C.beta x.1 x.2)) 2 (x2 fun _ => ((C.side x.1 x.2 : ℕ+) : ℕ))
            ≤ c * Real.exp (-(Δ' * VortexDecay.physSide C x)) ∧
        D (torusL g.core (C.beta x.1 x.2)) 3 (x3 fun _ => ((C.side x.1 x.2 : ℕ+) : ℕ))
            ≤ c * Real.exp (-(Δ' * VortexDecay.physSide C x))

/-- **The four defects give the start** (`BoxDoor.FamilyOwnStart`), the start cube the family's own torus. -/
theorem ownStart_of_directional (h : FamilyDirectionalStart) : FamilyOwnStart := by
  intro g hg C hm o S F c hc
  obtain ⟨Δ', hΔ', hev⟩ := h g hg C hm o S F (16 / 15 * c) (by positivity)
  refine ⟨Δ', hΔ', hev.mono fun x hx => ?_⟩
  obtain ⟨h0, h1, h2, h3⟩ := hx
  refine ⟨0, C.side x.1 x.2, 2 * C.side x.1 x.2, ?_, ?_, ?_⟩
  · rw [BlockRoute.W_zero, one_mul]
  · rw [PNat.mul_coe]
    rfl
  · have hs := start_le_directional g (C.side x.1 x.2) (C.beta x.1 x.2) h0 h1 h2 h3
    unfold StiffnessDoor.doublingDefect at hs
    have e : 15 / 16 * (16 / 15 * c * Real.exp (-(Δ' * VortexDecay.physSide C x)))
        = c * Real.exp (-(Δ' * VortexDecay.physSide C x)) := by ring
    rw [e] at hs
    exact hs

/-- **The terminal from the four one-direction defects of their tori.** -/
theorem jointExistenceWithGap_of_directional (h : FamilyDirectionalStart) : JointExistenceWithGap :=
  jointExistenceWithGap_of_ownStart (ownStart_of_directional h)

/-! ## The family, through the coupling

The tori of the chain are not tori of the family (fact F6 of PLAN: their bare coupling is shot per volume,
`History.Selected.reaches`, and `partition_eq` is exact only for the family's own cube at its own coupling). So the
four defects are asked here as a property of the lattice theory at one coupling, on every torus whose periods exceed
a mixing length, and the family enters through `MixingExponent.MixingLengthAt`, whose exponent their running fixes
(`mixingLengthAt_exp`, `not_mixingLengthAt_exp`). -/

open YangMills.MixingExponent

/-- **The one-direction defects at one coupling (open)**: for one gauge group, a mixing length `X` and a constant
`K` such that at every coupling `β ≥ 0`, on every torus with four periods all at least `m ≥ X(2β)`, every
one-direction defect of `torusL` is at most `K e^{−m/X(2β)}`. -/
def DirectionalMixingAt (g : GaugeGroup) (X : ℝ → ℝ) (K : ℝ) : Prop :=
  ∀ β : ℝ, 0 ≤ β → ∀ m : ℕ, X (2 * β) ≤ (m : ℝ) → ∀ y : Fin 4 → ℕ, (∀ j, m ≤ y j) →
    ∀ i, D (torusL g.core β) i y ≤ K * Real.exp (-((m : ℝ) / X (2 * β)))

/-- The tori of the chain from the cube of side `m` have every period at least `m`. -/
lemma chain_ge (m : ℕ) :
    (∀ j, m ≤ (fun _ : Fin 4 => m) j) ∧ (∀ j, m ≤ x1 (fun _ : Fin 4 => m) j) ∧
      (∀ j, m ≤ x2 (fun _ : Fin 4 => m) j) ∧ (∀ j, m ≤ x3 (fun _ : Fin 4 => m) j) := by
  refine ⟨fun _ => le_rfl, ?_, ?_, ?_⟩ <;> intro j <;> fin_cases j <;> simp [x1, x2, x3, Function.update] <;> omega

/-- **The defects at one coupling and the mixing length give the four defects along the family.** -/
theorem directionalStart_of_mixing
    (h : ∀ g : GaugeGroup, g.IsSimple → ∃ (X : ℝ → ℝ) (K : ℝ), DirectionalMixingAt g X K ∧ MixingLengthAt g X) :
    FamilyDirectionalStart := by
  intro g hg C hm o S F c hc
  obtain ⟨X, K, hM, hLg⟩ := h g hg
  obtain ⟨L, hL0, hev⟩ := hLg C hm o S F
  obtain ⟨P, hP⟩ := exists_nat_ge (max L (2 * L * Real.log (max K c / c)))
  refine ⟨1 / (2 * L), by positivity, ?_⟩
  filter_upwards [hev, eventually_period_ge C o P] with x hx hper
  obtain ⟨hX0, hXL⟩ := hx
  have hβ := TimeDefectRoute.beta_nonneg hm x.1 x.2
  set n : ℕ := ((C.side x.1 x.2 : ℕ+) : ℕ) with hn
  have hper' : C.S.a x.1 * (n : ℝ) = (((C.S.period x.2 : ℕ+) : ℕ) : ℝ) := C.S.span_side x.1 x.2
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (C.side x.1 x.2).pos
  have hPer : (P : ℝ) ≤ C.S.a x.1 * (n : ℝ) := by rw [hper']; exact_mod_cast hper
  have hPL := hP.trans hPer
  have hLan : L ≤ C.S.a x.1 * (n : ℝ) := (le_max_left _ _).trans hPL
  have hlog : 2 * L * Real.log (max K c / c) ≤ C.S.a x.1 * (n : ℝ) := (le_max_right _ _).trans hPL
  have ha0 : 0 < C.S.a x.1 := by nlinarith
  have hXn : X (2 * C.beta x.1 x.2) ≤ (n : ℝ) := by nlinarith
  have h12 : C.S.a x.1 * (n : ℝ) / L ≤ (n : ℝ) / X (2 * C.beta x.1 x.2) := by
    rw [div_le_div_iff₀ hL0 hX0]; nlinarith
  have hl2 : Real.log (max K c / c) ≤ C.S.a x.1 * (n : ℝ) / L / 2 := by
    rw [div_div, le_div_iff₀ (by positivity)]; linarith
  have hphys : VortexDecay.physSide C x = C.S.a x.1 * (n : ℝ) := by
    unfold VortexDecay.physSide
    rw [hn]
  have hfin : K * Real.exp (-((n : ℝ) / X (2 * C.beta x.1 x.2)))
      ≤ c * Real.exp (-(1 / (2 * L) * VortexDecay.physSide C x)) := by
    rw [hphys]
    refine (StiffnessDoor.exp_chain hc h12 hl2).trans_eq ?_
    congr 2
    field_simp
  obtain ⟨g0, g1, g2, g3⟩ := chain_ge n
  have hd := hM (C.beta x.1 x.2) hβ n hXn
  exact ⟨(hd _ g0 0).trans hfin, (hd _ g1 1).trans hfin, (hd _ g2 2).trans hfin, (hd _ g3 3).trans hfin⟩

/-- **The terminal from the defects at one coupling and the mixing length, group by group.** -/
theorem jointExistenceWithGap_of_directionalMixing
    (h : ∀ g : GaugeGroup, g.IsSimple → ∃ (X : ℝ → ℝ) (K : ℝ), DirectionalMixingAt g X K ∧ MixingLengthAt g X) :
    JointExistenceWithGap :=
  jointExistenceWithGap_of_directional (directionalStart_of_mixing h)

end YangMills.DirectionalStart
