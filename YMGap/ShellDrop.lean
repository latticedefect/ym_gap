import YMGap.ReferenceStiffness
import YMGap.RungStiffness
import YMGap.OneLoopStiffness
import YMGap.ErgoStiffness

/-!
# The stiffness drops by a fixed amount per block: the one-loop shape, on the reference door (2026-11-26)

Tom, 2026-11-26: "Yes, the one-loop drop", then "okay what else lets make some big moves".

## Where this comes from

* **The one-loop stiffness** (`OneLoopStiffness.oneLoopStiff_scaled`): in the Gaussian model of a cell at coupling `β`,
  with a current and a contact quadratic in the field, the stiffness is `β (κ − ⟪j, C₀ j⟫) + oneLoopTerm`, and the
  one-loop term does not depend on `β`. Integrating out the modes of a block shifts the stiffness by an amount, the
  same at every coupling. It does not multiply it by a factor.
* **The rung reading** (`RungStiffness.RungReadingAt`) asks for a factor: a bound `h` at side `R` gives `ρ^k h` at side
  `b^k R`. At weak coupling, where the stiffness is of the order of `β`, a fixed factor `ρ < 1` per block would run the
  coupling like a power of the length, not like its logarithm. In the Gaussian model it fails at large `β`
  (`gauss_not_rung`).
* **The paper's iteration** (`StiffnessIteration.StiffIterationAt`, the O(3) paper's Lemma "Stiffness iteration") is
  linear in the stiffness: `log(R'/R) ≤ κ h + E`. That is the integral of a drop of fixed size per block.
* **The reference door** (`ReferenceStiffness`) asks only `IteratesFrom`: from stiffness `h₀` to `θ` within a factor
  `M` of the side, with `M` free of the coupling. On that door the rate of the drop is not constrained by the running
  (`CoupledLengthAt` does not appear), so a drop of any fixed size `σ > 0` serves.
* **The cone stiffness** (`ErgoStiffness.stiffE_iterate`): after `k` rungs of `E₈` the pair stiffness is
  `1/(1 + φ^{4k} par/perp)`. Read on its log-odds, every rung is the same drop, `4 log φ` (`logOdds_stiffE_iterate`):
  additive, the shape of this file.

## What is here

* **`ShellDropAt g b σ θ`** (open): at every coupling, a stiffness bound `h > θ(β)` on the cells of side `R` gives the
  bound `max(h − σ, θ(β))` on the cells of side `b R`. One block lowers the bound by `σ`, until it reaches `θ`.
* **`shell_iterate`**, **`stiffIterationAt_of_shellDrop`**: for `b ≥ 1`, `σ > 0`, `θ > 0`, the drop gives
  `StiffIterationAt g θ (log b/σ) (log b)`: `⌈(h − θ)/σ⌉` blocks reach `θ`.
* **`shellDrop_of_rungs`**: the rung reading with `ρ < 1` gives the drop with `σ = (1 − ρ) θ`. The open input of
  this file is weaker than `RungReadingAt`.
* **`iteratesFrom_of_shellDrop`**, **`ShellDropByGroup`**, **`jointExistenceWithGap_of_shellDrop`**: with constant `θ`,
  the drop gives `IteratesFrom g h₀ θ (e^{(log b/σ) max(h₀, 0) + log b})` for every `h₀`; with the decorrelation and
  the reference cells, for every simple group, the terminal `JointExistenceWithGap`. No rate against the running is
  asked.
* **`jointExistenceWithGap_of_rungsReference`**: the rung reading on the same door: the terminal from the rungs, the
  decorrelation and the reference cells, without `CoupledLengthAt`.
* **`gauss_shell_drop`**: in the Gaussian model, a one-loop term `≤ −σ` lowers the stiffness by `σ` at every coupling.
  **`gauss_not_rung`**: when the classical stiffness `κ − ⟪j, C₀ j⟫` is positive, for every `ρ < 1` the one-loop
  stiffness exceeds `ρ` times the classical one at all large `β`.
* **`logOdds_stiffE_iterate`**: the log-odds of the `E₈` pair stiffness after `k` rungs is
  `log(perp/par) − 4k log φ`.

## What it does not

* **`ShellDropAt` is not proved.** At weak coupling the drop per block is the one-loop term summed over the modes
  between side `R` and side `bR`; in the continuum it is `slope_g · log b` with `slope_g = 11 C_A/(24π²)` in the
  normalisation of their running (*physics, not Lean*). Its value and sign for the Wilson action's plaquette twist are
  not computed here (`OneLoopStiffness` leaves `B` and `Q` general). The drop has to hold at every coupling, through
  the crossover to strong coupling, uniformly in `β`: that is the passage `ReferenceStiffness` names as the open core.
* **The Gaussian model is not `cellStiff`.** `gauss_shell_drop` and `gauss_not_rung` are statements about the
  Gaussian model; the small-field link (Bałaban's small- and large-field control) is not here.
  `gauss_not_rung` shows the multiplicative shape fails in the model, and is not a refutation of `RungReadingAt`.
* **`ReferenceCellStiffnessAt`** (their running read on our cells, from the cutoff to the reference level) and
  **`StiffDecorrelationAt`** stay open.
* **For the colour-fixed unit twist the drop is expected to fail** (added the same day, `DeepColour`). At a deep
  site the colour of the twist is a gauge freedom; when it flips, the cell stiffness splits exactly into single-site
  stiffnesses plus the boundary layer (`DeepColour.cellStiff_deep_split`), so it has no long-range term to run
  with, and at weak coupling it tends to a constant times `β` as the cell grows (*a computation, not Lean*). The drop
  of this file is then a statement about a twist on the pins (the Schrödinger-functional coupling), not about
  `unitTwist`.
* **The cone stiffness is not read on the cells.** That the cell stiffness is the log-odds of the `E₈` pair stiffness,
  so that one dilation of their cell reads a whole number of rungs, is a reading, not a theorem here.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.ShellDrop

open YangMills.StiffnessDoor YangMills.StiffnessIteration YangMills.ReferenceStiffness YangMills.RungStiffness

/-! ## 1. The drop and the iteration -/

/-- **The stiffness drops by a fixed amount per block** (open): at every coupling, a stiffness bound `h > θ(β)` on the
cells of side `R` gives `max(h − σ, θ(β))` on the cells of side `b R`. -/
def ShellDropAt (g : GaugeGroup) (b : ℕ) (σ : ℝ) (θ : ℝ → ℝ) : Prop :=
  ∀ β : ℝ, 0 ≤ β → ∀ R : ℕ, 2 ≤ R → ∀ h : ℝ, θ β < h → StiffAt g β R h →
    StiffAt g β (b * R) (max (h - σ) (θ β))

/-- **`k` blocks lower the bound by `k σ`**, while the bound stays above `θ`. -/
theorem shell_iterate {g : GaugeGroup} {b : ℕ} {σ : ℝ} {θ : ℝ → ℝ} (hb : 1 ≤ b) (hS : ShellDropAt g b σ θ)
    {β : ℝ} (hβ : 0 ≤ β) {R : ℕ} (hR : 2 ≤ R) {h : ℝ} (hst : StiffAt g β R h) :
    ∀ k : ℕ, (∀ i : ℕ, i < k → θ β < h - i * σ) →
      StiffAt g β (b ^ k * R) (max (h - k * σ) (θ β)) := by
  intro k
  induction k with
  | zero =>
    intro _
    rw [pow_zero, one_mul, Nat.cast_zero, zero_mul, sub_zero]
    exact stiffAt_mono hst (le_max_left _ _)
  | succ k ih =>
    intro hk
    have hprev := ih (fun i hi => hk i (Nat.lt_succ_of_lt hi))
    have hlt : θ β < h - k * σ := hk k (Nat.lt_succ_self k)
    rw [max_eq_left hlt.le] at hprev
    have hR' : 2 ≤ b ^ k * R := le_trans hR (Nat.le_mul_of_pos_left R (pow_pos (by omega) k))
    have hnext := hS β hβ (b ^ k * R) hR' (h - k * σ) hlt hprev
    have e1 : b * (b ^ k * R) = b ^ (k + 1) * R := by rw [pow_succ]; ring
    have e2 : h - k * σ - σ = h - ((k + 1 : ℕ) : ℝ) * σ := by push_cast; ring
    rw [e1, e2] at hnext
    exact hnext

/-- **A fixed drop per block iterates**: `StiffIterationAt g θ (log b/σ) (log b)`. -/
theorem stiffIterationAt_of_shellDrop {g : GaugeGroup} {b : ℕ} {σ : ℝ} {θ : ℝ → ℝ} (hb : 1 ≤ b) (hσ : 0 < σ)
    (hθ : ∀ β, 0 < θ β) (hS : ShellDropAt g b σ θ) :
    StiffIterationAt g θ (Real.log b / σ) (fun _ => Real.log b) := by
  intro β hβ R hR h hh hst
  beta_reduce
  set t : ℝ := max 0 ((h - θ β) / σ) with ht
  have ht0 : 0 ≤ t := le_max_left _ _
  have hnt : t ≤ (⌈t⌉₊ : ℝ) := Nat.le_ceil t
  have hn1 : (⌈t⌉₊ : ℝ) < t + 1 := Nat.ceil_lt_add_one ht0
  have hdrop : ∀ i : ℕ, i < ⌈t⌉₊ → θ β < h - i * σ := by
    intro i hi
    have hit : (i : ℝ) < t := Nat.lt_ceil.mp hi
    have htpos : 0 < t := lt_of_le_of_lt (Nat.cast_nonneg i) hit
    have hx : 0 ≤ (h - θ β) / σ := by
      by_contra hneg
      rw [not_le] at hneg
      have h0 : t = 0 := by rw [ht]; exact max_eq_left hneg.le
      linarith
    have htv : t = (h - θ β) / σ := by rw [ht]; exact max_eq_right hx
    rw [htv, lt_div_iff₀ hσ] at hit
    linarith
  have hfin : max (h - (⌈t⌉₊ : ℕ) * σ) (θ β) = θ β := by
    apply max_eq_right
    have h1 : (h - θ β) / σ ≤ (⌈t⌉₊ : ℝ) := (le_max_right 0 _).trans hnt
    rw [div_le_iff₀ hσ] at h1
    linarith
  have hk := shell_iterate hb hS hβ hR hst ⌈t⌉₊ hdrop
  rw [hfin] at hk
  refine ⟨b ^ ⌈t⌉₊ * R, Nat.le_mul_of_pos_left R (pow_pos (by omega) _), hk, ?_⟩
  have hR0 : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  have e3 : ((b ^ ⌈t⌉₊ * R : ℕ) : ℝ) / R = (b : ℝ) ^ ⌈t⌉₊ := by
    rw [Nat.cast_mul, Nat.cast_pow, mul_div_assoc, div_self hR0.ne', mul_one]
  rw [e3, Real.log_pow]
  have hlb : 0 ≤ Real.log b := Real.log_nonneg (by exact_mod_cast hb)
  have htle : t ≤ h / σ := by
    rw [ht]
    exact max_le (div_nonneg hh hσ.le) (div_le_div_of_nonneg_right (by linarith [hθ β]) hσ.le)
  calc (⌈t⌉₊ : ℝ) * Real.log b ≤ (t + 1) * Real.log b := mul_le_mul_of_nonneg_right hn1.le hlb
    _ ≤ (h / σ + 1) * Real.log b := mul_le_mul_of_nonneg_right (by linarith) hlb
    _ = Real.log b / σ * h + Real.log b := by field_simp

/-! ## 2. The rung reading is a special case -/

/-- **The rung reading gives the drop**: with `ρ ≤ 1` and a constant `θ > 0`, one rung lowers a bound `h > θ` to
`ρ h ≤ h − (1 − ρ) θ`. -/
theorem shellDrop_of_rungs {g : GaugeGroup} {b : ℕ} {ρ θ : ℝ} (hρ1 : ρ ≤ 1) (hθ : 0 < θ)
    (hR : RungReadingAt g b ρ) : ShellDropAt g b ((1 - ρ) * θ) (fun _ => θ) := by
  intro β hβ R hR2 h hθh hst
  beta_reduce at hθh ⊢
  have hh : 0 ≤ h := by linarith
  have h1 := hR β hβ R hR2 h hh hst 1
  rw [pow_one, pow_one] at h1
  refine stiffAt_mono h1 ((?_ : ρ * h ≤ h - (1 - ρ) * θ).trans (le_max_left _ _))
  nlinarith

/-! ## 3. The reference door -/

/-- **The drop gives `IteratesFrom` for every `h₀`**, with `M = e^{(log b/σ) max(h₀, 0) + log b}`. -/
theorem iteratesFrom_of_shellDrop {g : GaugeGroup} {b : ℕ} {σ θ : ℝ} (hb : 1 ≤ b) (hσ : 0 < σ) (hθ : 0 < θ)
    (hS : ShellDropAt g b σ (fun _ => θ)) (h₀ : ℝ) :
    IteratesFrom g h₀ θ (Real.exp (Real.log b / σ * max h₀ 0 + Real.log b)) := by
  have hI := stiffIterationAt_of_shellDrop hb hσ (fun _ => hθ) hS
  intro β hβ R hR hst
  exact iteratesFrom_of_iteration hI (le_max_right h₀ 0) β hβ R hR (stiffAt_mono hst (le_max_left _ _))

/-- **The drop, with the decorrelation and the reference cells, asked of every simple group** (open). -/
def ShellDropByGroup : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∃ (b : ℕ) (σ θ Y K : ℝ), 1 ≤ b ∧ 0 < σ ∧ 0 < θ ∧ 0 < Y ∧
    ShellDropAt g b σ (fun _ => θ) ∧ StiffDecorrelationAt g (fun _ => θ) (fun _ => Y) K ∧
    ReferenceCellStiffnessAt g

theorem referenceIterationByGroup_of_shellDrop (h : ShellDropByGroup) : ReferenceIterationByGroup := by
  intro g hg
  obtain ⟨b, σ, θ, Y, K, hb, hσ, hθ, hY, hS, hD, hR⟩ := h g hg
  exact ⟨θ, Y, K, hY, hD, fun h₀ => ⟨_, Real.exp_pos _, iteratesFrom_of_shellDrop hb hσ hθ hS h₀⟩, hR⟩

/-- **The terminal from a fixed drop per block**, the decorrelation and the reference cells. No rate is asked. -/
theorem jointExistenceWithGap_of_shellDrop (h : ShellDropByGroup) : JointExistenceWithGap :=
  jointExistenceWithGap_of_referenceIteration (referenceIterationByGroup_of_shellDrop h)

/-- **The rung reading on the reference door** (open): the rungs, the decorrelation and the reference cells, for every
simple group. -/
def RungsReferenceByGroup : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∃ (b : ℕ) (ρ θ Y K : ℝ), 1 ≤ b ∧ ρ < 1 ∧ 0 < θ ∧ 0 < Y ∧
    RungReadingAt g b ρ ∧ StiffDecorrelationAt g (fun _ => θ) (fun _ => Y) K ∧ ReferenceCellStiffnessAt g

theorem shellDropByGroup_of_rungsReference (h : RungsReferenceByGroup) : ShellDropByGroup := by
  intro g hg
  obtain ⟨b, ρ, θ, Y, K, hb, hρ1, hθ, hY, hR, hD, hRef⟩ := h g hg
  exact ⟨b, (1 - ρ) * θ, θ, Y, K, hb, mul_pos (by linarith) hθ, hθ, hY,
    shellDrop_of_rungs hρ1.le hθ hR, hD, hRef⟩

/-- **The terminal from the rungs on the reference door**, without `CoupledLengthAt`. -/
theorem jointExistenceWithGap_of_rungsReference (h : RungsReferenceByGroup) : JointExistenceWithGap :=
  jointExistenceWithGap_of_shellDrop (shellDropByGroup_of_rungsReference h)

/-! ### The all-group doors are vacuous; the connected ones (added the same day)

`ReferenceStiffness`'s door lands on `BoxDoor.FamilyOwnStart`, which `TwoComponent.not_ownStart` refutes at
`SO(3) × ℤ/2` (`SO3Defect.not_referenceIterationByGroup`). So `ShellDropByGroup` and `RungsReferenceByGroup` are
false as stated, and the two doors above are vacuous. Asked of the simple connected groups only, they go through
`StiffnessConnected.jointExistenceWithGapConnected_of_reference`. (`ReferenceCellStiffnessAt` read on the bare
lattice is still expected false for `unitTwist`, `DeepColour`; the level form is `LevelsBelow`.) -/

/-- **`ShellDropByGroup` is false**: it gives the all-group reference iteration, which `TwoComponent` refutes. -/
theorem not_shellDropByGroup : ¬ ShellDropByGroup := fun h =>
  YangMills.SO3Defect.not_referenceIterationByGroup (referenceIterationByGroup_of_shellDrop h)

/-- **`RungsReferenceByGroup` is false**, for the same reason. -/
theorem not_rungsReferenceByGroup : ¬ RungsReferenceByGroup := fun h =>
  not_shellDropByGroup (shellDropByGroup_of_rungsReference h)

/-- **The drop, the decorrelation and the reference cells, asked of the simple connected groups** (open). -/
def ShellDropByConnectedGroup : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → YangMills.ConnectedStart.ConnectedGroup g →
    ∃ (b : ℕ) (σ θ Y K : ℝ), 1 ≤ b ∧ 0 < σ ∧ 0 < θ ∧ 0 < Y ∧
      ShellDropAt g b σ (fun _ => θ) ∧ StiffDecorrelationAt g (fun _ => θ) (fun _ => Y) K ∧
      ReferenceCellStiffnessAt g

/-- **The terminal at every simple connected group from a fixed drop per block.** -/
theorem jointExistenceWithGapConnected_of_shellDrop (h : ShellDropByConnectedGroup) :
    YangMills.ConnectedStart.JointExistenceWithGapConnected :=
  YangMills.StiffnessConnected.jointExistenceWithGapConnected_of_reference fun g hg hc => by
    obtain ⟨b, σ, θ, Y, K, hb, hσ, hθ, hY, hS, hD, hR⟩ := h g hg hc
    exact ⟨θ, Y, K, hY, hD, fun h₀ => ⟨_, Real.exp_pos _, iteratesFrom_of_shellDrop hb hσ hθ hS h₀⟩, hR⟩

/-! ## 4. The one-loop shape in the Gaussian model -/

section Gauss

open YangMills.OneLoopStiffness YangMills.GaussStiffness
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **A negative one-loop term is a drop at every coupling**: if `oneLoopTerm ≤ −σ`, the one-loop stiffness is at
most the classical one less `σ`, for every `β > 0`. -/
theorem gauss_shell_drop {T₀ C₀ : E →ₗ[ℝ] E} (hT : T₀.IsSymmetric) (hpos : ∀ x, x ≠ 0 → 0 < ⟪x, T₀ x⟫)
    (hTC : ∀ w, T₀ (C₀ w) = w) {B Q : E →ₗ[ℝ] E} (hB : B.IsSymmetric) (hQ : Q.IsSymmetric) {σ : ℝ}
    (hneg : oneLoopTerm B Q C₀ ≤ -σ) {β : ℝ} (hβ : 0 < β) (κ : ℝ) (j : E) :
    oneLoopStiff β κ (β • T₀) j B Q ≤ β * (κ - ⟪j, C₀ j⟫) - σ := by
  rw [oneLoopStiff_scaled hT hpos hTC hB hQ hβ κ j]
  linarith

/-- **The factor reading fails in the Gaussian model**: when the classical stiffness is positive, for every `ρ < 1`
the one-loop stiffness exceeds `ρ` times the classical one at all large couplings. -/
theorem gauss_not_rung {T₀ C₀ : E →ₗ[ℝ] E} (hT : T₀.IsSymmetric) (hpos : ∀ x, x ≠ 0 → 0 < ⟪x, T₀ x⟫)
    (hTC : ∀ w, T₀ (C₀ w) = w) {B Q : E →ₗ[ℝ] E} (hB : B.IsSymmetric) (hQ : Q.IsSymmetric) (κ : ℝ) (j : E)
    (hc : 0 < κ - ⟪j, C₀ j⟫) {ρ : ℝ} (hρ : ρ < 1) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
      ρ * (β * (κ - ⟪j, C₀ j⟫)) < oneLoopStiff β κ (β • T₀) j B Q := by
  have hd : 0 < (1 - ρ) * (κ - ⟪j, C₀ j⟫) := mul_pos (by linarith) hc
  refine ⟨(|oneLoopTerm B Q C₀| + 1) / ((1 - ρ) * (κ - ⟪j, C₀ j⟫)), by positivity, fun β hβ => ?_⟩
  have hβ0 : 0 < β := lt_of_lt_of_le (by positivity) hβ
  rw [oneLoopStiff_scaled hT hpos hTC hB hQ hβ0 κ j]
  have h1 : |oneLoopTerm B Q C₀| + 1 ≤ β * ((1 - ρ) * (κ - ⟪j, C₀ j⟫)) := by
    rwa [div_le_iff₀ hd] at hβ
  have h2 : -oneLoopTerm B Q C₀ ≤ |oneLoopTerm B Q C₀| := neg_le_abs _
  have key : ρ * (β * (κ - ⟪j, C₀ j⟫)) =
      β * (κ - ⟪j, C₀ j⟫) - β * ((1 - ρ) * (κ - ⟪j, C₀ j⟫)) := by ring
  rw [key]
  linarith

end Gauss

/-! ## 5. The cone stiffness on its log-odds -/

section Cone

open YangMills.E8Block YangMills.ErgoStiffness
open scoped goldenRatio

/-- The log-odds of a stiffness `s ∈ (0, 1)`: `log(s/(1 − s))`. -/
def logOdds (s : ℝ) : ℝ := Real.log (s / (1 - s))

lemma odds_one_div (A : ℝ) (hA : 0 < A) : (1 / (1 + A)) / (1 - 1 / (1 + A)) = A⁻¹ := by
  have h1 : (1 : ℝ) + A ≠ 0 := by linarith
  have h2 : (1 : ℝ) - 1 / (1 + A) = A / (1 + A) := by
    field_simp
    ring
  rw [h2]
  field_simp

/-- **On its log-odds, every rung of `E₈` is the same drop, `4 log φ`.** -/
theorem logOdds_stiffE_iterate (x : Ico) (hp : 0 < Ico.par x) (hq : 0 < Ico.perp x) (k : ℕ) :
    logOdds (stiffE (Ico.up^[k] x)) = Real.log (Ico.perp x / Ico.par x) - 4 * k * Real.log φ := by
  have hφ : 0 < φ := Real.goldenRatio_pos
  have hA : 0 < φ ^ (4 * k) * (Ico.par x / Ico.perp x) := mul_pos (pow_pos hφ _) (div_pos hp hq)
  rw [stiffE_iterate x hp hq k]
  unfold logOdds
  rw [odds_one_div _ hA, Real.log_inv, Real.log_mul (pow_pos hφ _).ne' (div_pos hp hq).ne', Real.log_pow,
    Real.log_div hp.ne' hq.ne', Real.log_div hq.ne' hp.ne']
  push_cast
  ring

end Cone

end YangMills.ShellDrop
