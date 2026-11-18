import YMGap.TraceDoublingFour
import YMGap.HolonomyTrace
import YMGap.VortexDecay

/-!
# The box defect from the one-direction defects, and the no-flux half by letters (2026-11-18)

Tom, 2026-11-18: "attack the no-flux half".

## Where it stands

The no-flux half of the start (`VortexDecay.NoFluxDecay`) is a four-direction doubling defect,
`D₀ = log Z₀(n) − log Z₀(2n)/16`. The letters line of the project (the Hawking–Page paper's mechanism,
`HolonomyTrace.lean`) bounds one-direction defects: a trace dominated by a confined holonomy integral, every winding
massive, has `p(n) = 2 log Z(n) − log Z(2n) ≤ 2B`, `B = z/(1 − z)²` from the letter function
(`p_le_of_dominated`). `TraceDoublingFour` has the comparison one way only, `D ≤ Δ` (`D_le_delta`). This file
proves the other way, and with it states the no-flux half in the letters' form.

## What is here

* **`B_le_of_directional`**: if every one-direction defect is at most `ε`, the partial box defect over a set `S` of
  directions is at most `(2^{|S|} − 1) ε` (by `B_insert_last`: `B (R ∪ {i}) = 2 B R + D i`). **`delta_le_of_directional`**:
  `Δ ≤ (2^d − 1) ε`; `delta_four_le`: `Δ ≤ 15 ε` in four directions. No positivity is used.
* **`D_le_of_dominated`**: a one-direction defect that is the defect of a dominated spectrum is at most `2B`
  (`HolonomyTrace.p_le_of_dominated`). **`delta_four_le_letters`**: if in every direction and at every torus the
  defect is bounded so, `Δ ≤ 30 max B`.
* **The no-flux half by letters.** `NoFluxDirections` (open): along the family, an extension `L₀` of the no-flux
  log-partition function to four periods (agreeing with `log noFlux` on the family's cube and its double) whose
  one-direction defects are at most `c e^{−ΔL}`. **`noFluxDecay_of_directions`**: it gives `NoFluxDecay`, with the
  same rate and `c` divided by 15/16. So the no-flux half asks, in each of the four directions, a one-direction
  (time) defect of the no-flux sector, the form in which domination by letters bounds it.

## What it does not do

The four-period extension of the no-flux sector is not constructed: `FluxSectors` defines the sectors on cubic
spatial slices only; the tori with four periods exist (`TorusLattice`, `TorusExtension`), the 't Hooft twist on them
does not. The domination itself (every winding of the no-flux sector massive, uniformly along the family) is the open
physics; nothing here proves it. Not a step on `WordLossContraction`.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.BoxFromDirections

open Finset Filter
open YangMills.TraceDoublingFour

variable {ι : Type*} [DecidableEq ι] (L : (ι → ℕ) → ℝ)

/-- **The partial box defect from the one-direction defects**: `B S x ≤ (2^{|S|} − 1) ε` when every one-direction
defect is at most `ε`. -/
theorem B_le_of_directional {ε : ℝ} (hε : ∀ i y, D L i y ≤ ε) (S : Finset ι) :
    ∀ x, B L S x ≤ (2 ^ S.card - 1) * ε := by
  induction S using Finset.induction_on with
  | empty => intro x; simp [B_empty]
  | insert i R hi ih =>
    intro x
    rw [B_insert_last L hi, card_insert_of_notMem hi, pow_succ]
    have h1 := ih x
    have h2 := hε i (dbl R x)
    nlinarith

/-- **The box defect from the one-direction defects**: `Δ ≤ (2^d − 1) ε`. -/
theorem delta_le_of_directional [Fintype ι] {ε : ℝ} (hε : ∀ i y, D L i y ≤ ε) (x : ι → ℕ) :
    Δ L x ≤ (2 ^ Fintype.card ι - 1) * ε := by
  have h := B_le_of_directional L hε univ x
  rwa [card_univ] at h

/-- In four directions: `Δ ≤ 15 ε`. -/
theorem delta_four_le {L4 : (Fin 4 → ℕ) → ℝ} {ε : ℝ} (hε : ∀ i y, D L4 i y ≤ ε) (x : Fin 4 → ℕ) :
    Δ L4 x ≤ 15 * ε := by
  have h := delta_le_of_directional L4 hε x
  norm_num at h
  linarith

open YangMills.HolonomyTrace YangMills.TraceConcentration

/-- **A one-direction defect of a dominated spectrum is at most `2B`.** -/
theorem D_le_of_dominated {α κ : Type*} [Fintype α] [Fintype κ] (Lt : Letters α) (S : Spectrum κ) {K : ℕ}
    (i : ι) (x : ι → ℕ) (h1 : L x = Real.log (S.Z (x i)))
    (h2 : L (Function.update x i (2 * x i)) = Real.log (S.Z (2 * x i))) (hz : Lt.z (x i) < 1)
    (hd : Dominated Lt S (x i) K) : D L i x ≤ 2 * Lt.B (x i) := by
  have hp := p_le_of_dominated Lt S hz hd
  unfold D
  rw [h1, h2]
  exact hp

/-- **Letters in every direction bound the box defect**: if every one-direction defect is at most `2b`, as it is
for spectra dominated by letters with `B ≤ b`, then `Δ ≤ 30 b`. -/
theorem delta_four_le_letters {L4 : (Fin 4 → ℕ) → ℝ} {b : ℝ} (hb : ∀ i y, D L4 i y ≤ 2 * b) (x : Fin 4 → ℕ) :
    Δ L4 x ≤ 30 * b := by
  have h := delta_four_le hb x
  linarith

/-! ## The no-flux half in the letters' form -/

open YM YM.Lattice YM.Wilson YangMills.FluxSplit YangMills.VortexDecay

/-- The constant torus `(n, n, n, n)`. -/
def cube (n : ℕ) : Fin 4 → ℕ := fun _ => n

lemma delta_cube (L4 : (Fin 4 → ℕ) → ℝ) (n : ℕ) : Δ L4 (cube n) = 16 * L4 (cube n) - L4 (cube (2 * n)) := by
  rw [delta_eq]
  simp [cube, Fintype.card_fin]
  norm_num
  rfl

/-- **The no-flux half by one-direction defects (open)**: along the family, an extension of the no-flux
log-partition function to four periods, agreeing with `log noFlux` on the family's cube and its double, whose
one-direction defects are at most `c e^{−ΔL}`. -/
def NoFluxDirections {g : GaugeGroup} (C : YM.Family g.core) (o : YM.Extraction.Order) (D' : CentreData g) : Prop :=
  ∀ c : ℝ, 0 < c → ∃ Δ' : ℝ, 0 < Δ' ∧ ∀ᶠ x in o.fuse,
    ∀ (s₁ : Per (C.side x.1 x.2)) (s₂ : Per (2 * C.side x.1 x.2)), ∃ L₀ : (Fin 4 → ℕ) → ℝ,
      L₀ (cube ((C.side x.1 x.2 : ℕ+) : ℕ)) = Real.log (noFlux D'.a (C.beta x.1 x.2) D'.order D'.i s₁) ∧
      L₀ (cube (2 * ((C.side x.1 x.2 : ℕ+) : ℕ)))
        = Real.log (noFlux (n := 2 * C.side x.1 x.2) D'.a (C.beta x.1 x.2) D'.order D'.i s₂) ∧
      ∀ i y, D L₀ i y ≤ c * Real.exp (-(Δ' * physSide C x))

/-- **The one-direction defects give the no-flux half** (`VortexDecay.NoFluxDecay`), with the same rate. -/
theorem noFluxDecay_of_directions {g : GaugeGroup} {C : YM.Family g.core} {o : YM.Extraction.Order}
    {D' : CentreData g} (h : NoFluxDirections C o D') : NoFluxDecay C o D' := by
  intro c hc
  obtain ⟨Δ', hΔ', hev⟩ := h (c / 15) (by positivity)
  refine ⟨Δ', hΔ', hev.mono fun x hx s₁ s₂ => ?_⟩
  obtain ⟨L₀, h1, h2, hd⟩ := hx s₁ s₂
  have hb := delta_four_le hd (cube ((C.side x.1 x.2 : ℕ+) : ℕ))
  rw [delta_cube, h1, h2] at hb
  unfold noFluxDefect
  have hE := (Real.exp_pos (-(Δ' * physSide C x))).le
  have e1 : ((2 * C.side x.1 x.2 : ℕ+) : ℕ) = 2 * ((C.side x.1 x.2 : ℕ+) : ℕ) := PNat.mul_coe _ _
  nlinarith

end YangMills.BoxFromDirections
