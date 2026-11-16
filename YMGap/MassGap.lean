import ChallengeSpec

/-!
# The mass gap, stated against the public specification (2026-11-14)

The OpenAI submission of 2026-10-28 (`ChallengeSpec.lean`, `YangMills.JointExistence`) constructs a Wightman
theory from four-dimensional Wilson lattice gauge theory and contains no statement of a mass gap. This file states
one in the submission's own public language and proves the elementary facts that make the statement usable. It
imports only the three public files (`PublicTheory`, `PublicWilson`, `ChallengeSpec`), whose import closure is
Mathlib.

## What is here

* `YangMills.belowGap Δ`: the momenta `p ≠ 0` with `p² < Δ²`.
* `WightmanTheory.HasMassGap Δ`: `0 < Δ` and the energy–momentum projection of `belowGap Δ` is zero.
* `EnergyMomentumMeasure.projection_eq_zero_iff_diagonal`: a region carries no energy–momentum iff every state's
  diagonal measure gives it mass zero.
* `HasMassGap.mono`: a gap `Δ₂` is a gap `Δ₁` for every `0 < Δ₁ ≤ Δ₂`.
* `HasMassGap.energy`: with the spectrum condition, the energy itself has no values in `(0, Δ)`: the projection
  of `{p ≠ 0, time p < Δ}` is zero. This is Jaffe–Witten's `σ(H) ⊂ {0} ∪ [Δ, ∞)`.
* `JointExistenceWithGap` and `JointExistenceWithGap.toJointExistence`: the submission's target with a gap added,
  and the projection back to the proved target.

## What is not here

No proof of a gap. The statement `JointExistenceWithGap` is open. `YMGap/WordDecay.lean` proves it from the
submission's theorem and one named statement, `MixedWordDecay` (exponential convergence of each single word's
reflected two-point function in the mixed state), which `YMGap/Challenge.lean` leaves open with the project's one
`sorry`. The earlier reduction to three named inputs (`YMGap/Reduction.lean`) is no longer on the route.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills

open MeasureTheory Set
open scoped InnerProductSpace

/-! ## The regions -/

lemma continuous_time : Continuous time := by
  unfold time; fun_prop

lemma continuous_spatial : Continuous spatial := by
  unfold spatial; fun_prop

lemma continuous_minkowskiSquare : Continuous minkowskiSquare := by
  unfold minkowskiSquare
  exact (continuous_time.pow 2).sub ((continuous_norm.comp continuous_spatial).pow 2)

/-- Nonzero momenta of invariant mass below `Δ`: `p ≠ 0` and `p² < Δ²`. -/
def belowGap (Δ : ℝ) : Set Spacetime := {p | p ≠ 0 ∧ minkowskiSquare p < Δ ^ 2}

/-- Nonzero momenta of energy below `Δ`. -/
def energyBelow (Δ : ℝ) : Set Spacetime := {p | p ≠ 0 ∧ time p < Δ}

lemma isOpen_belowGap (Δ : ℝ) : IsOpen (belowGap Δ) := by
  show IsOpen ({p : Spacetime | p ≠ 0} ∩ {p | minkowskiSquare p < Δ ^ 2})
  exact isOpen_ne.inter (isOpen_lt continuous_minkowskiSquare continuous_const)

lemma isOpen_energyBelow (Δ : ℝ) : IsOpen (energyBelow Δ) := by
  show IsOpen ({p : Spacetime | p ≠ 0} ∩ {p | time p < Δ})
  exact isOpen_ne.inter (isOpen_lt continuous_time continuous_const)

lemma measurableSet_belowGap (Δ : ℝ) : MeasurableSet (belowGap Δ) := (isOpen_belowGap Δ).measurableSet

lemma measurableSet_energyBelow (Δ : ℝ) : MeasurableSet (energyBelow Δ) :=
  (isOpen_energyBelow Δ).measurableSet

lemma isClosed_forwardCone : IsClosed forwardCone :=
  isClosed_le (continuous_norm.comp continuous_spatial) continuous_time

lemma measurableSet_forwardCone_compl : MeasurableSet forwardConeᶜ :=
  isClosed_forwardCone.measurableSet.compl

lemma belowGap_mono {Δ₁ Δ₂ : ℝ} (h₁ : 0 ≤ Δ₁) (h : Δ₁ ≤ Δ₂) : belowGap Δ₁ ⊆ belowGap Δ₂ := by
  rintro p ⟨hp, hlt⟩
  exact ⟨hp, hlt.trans_le (pow_le_pow_left₀ h₁ h 2)⟩

/-- In the forward cone, energy below `Δ` forces invariant mass below `Δ`. -/
lemma energyBelow_subset (Δ : ℝ) : energyBelow Δ ⊆ forwardConeᶜ ∪ belowGap Δ := by
  rintro p ⟨hp, hlt⟩
  by_cases hc : p ∈ forwardCone
  · right
    refine ⟨hp, ?_⟩
    have h0 : 0 ≤ ‖spatial p‖ := norm_nonneg _
    have ht : 0 ≤ time p := h0.trans hc
    have hsq : time p ^ 2 < Δ ^ 2 := pow_lt_pow_left₀ hlt ht (by norm_num)
    unfold minkowskiSquare
    nlinarith [sq_nonneg ‖spatial p‖]
  · left; exact hc

/-! ## Null regions of the energy–momentum measure -/

namespace EnergyMomentumMeasure

variable {H : HilbertSpace} (E : EnergyMomentumMeasure H)

lemma projection_idem {s : Set Spacetime} (hs : MeasurableSet s) :
    (E.projection s).comp (E.projection s) = E.projection s := by
  have h := E.intersection hs hs
  rwa [inter_self] at h

lemma projection_eq_zero_of_subset {s t : Set Spacetime} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hst : s ⊆ t) (h : E.projection t = 0) : E.projection s = 0 := by
  have hi := E.intersection hs ht
  rw [inter_eq_left.mpr hst, h, ContinuousLinearMap.comp_zero] at hi
  exact hi.symm

/-- A region with zero projection has zero diagonal measure in every state. -/
lemma diagonal_eq_zero {s : Set Spacetime} (hs : MeasurableSet s) (h : E.projection s = 0)
    (ψ : H.carrier) : E.diagonal ψ s = 0 := by
  have h1 := E.diagonalIdentity hs ψ
  rw [h] at h1
  simp only [zero_apply, inner_zero_right, Complex.ofReal_eq_zero] at h1
  rcases (ENNReal.toReal_eq_zero_iff _).mp h1 with h2 | h2
  · exact h2
  · exact absurd h2 (measure_ne_top _ _)

/-- A region of zero diagonal measure in every state has zero projection. -/
lemma projection_eq_zero_of_diagonal {s : Set Spacetime} (hs : MeasurableSet s)
    (h : ∀ ψ : H.carrier, E.diagonal ψ s = 0) : E.projection s = 0 := by
  ext ψ
  have h1 := E.diagonalIdentity hs ψ
  have h0 : inner ℂ ψ (E.projection s ψ) = 0 := by
    rw [← h1]
    simp [Measure.real, h ψ]
  have hidem : E.projection s (E.projection s ψ) = E.projection s ψ :=
    congrArg (fun T : H.Operator => T ψ) (E.projection_idem hs)
  have h2 : inner ℂ (E.projection s ψ) (E.projection s ψ) = inner ℂ ψ (E.projection s ψ) := by
    rw [← ContinuousLinearMap.adjoint_inner_right (E.projection s) ψ (E.projection s ψ),
      E.selfAdjoint hs, hidem]
  have h3 : E.projection s ψ = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℂ), h2, h0]
  simpa using h3

theorem projection_eq_zero_iff_diagonal {s : Set Spacetime} (hs : MeasurableSet s) :
    E.projection s = 0 ↔ ∀ ψ : H.carrier, E.diagonal ψ s = 0 :=
  ⟨fun h ψ => E.diagonal_eq_zero hs h ψ, E.projection_eq_zero_of_diagonal hs⟩

/-- A measurable region covered by two null regions is null. -/
lemma projection_eq_zero_of_subset_union {s t u : Set Spacetime} (hs : MeasurableSet s)
    (ht : MeasurableSet t) (hu : MeasurableSet u) (hst : s ⊆ t ∪ u)
    (h₁ : E.projection t = 0) (h₂ : E.projection u = 0) : E.projection s = 0 := by
  refine E.projection_eq_zero_of_diagonal hs fun ψ => ?_
  have hle : E.diagonal ψ s ≤ E.diagonal ψ t + E.diagonal ψ u :=
    (measure_mono hst).trans (measure_union_le t u)
  rw [E.diagonal_eq_zero ht h₁ ψ, E.diagonal_eq_zero hu h₂ ψ, add_zero] at hle
  exact le_antisymm hle zero_le

end EnergyMomentumMeasure

/-! ## The mass gap of a Wightman theory -/

namespace WightmanTheory

variable {H : HilbertSpace} {Labels : FieldLabels}

/-- **Mass gap `Δ`.** The joint energy–momentum spectrum has nothing at nonzero momenta of invariant mass below
`Δ`. With the spectrum condition this is `spectrum ⊂ {0} ∪ {p in the forward cone : p² ≥ Δ²}`. -/
def HasMassGap (theory : WightmanTheory H Labels) (Δ : ℝ) : Prop :=
  0 < Δ ∧ theory.energyMomentum.projection (belowGap Δ) = 0

namespace HasMassGap

variable {theory : WightmanTheory H Labels} {Δ : ℝ}

/-- A gap is a gap at every smaller positive value. -/
theorem mono (h : theory.HasMassGap Δ) {Δ' : ℝ} (h₀ : 0 < Δ') (hle : Δ' ≤ Δ) : theory.HasMassGap Δ' :=
  ⟨h₀, theory.energyMomentum.projection_eq_zero_of_subset (measurableSet_belowGap Δ')
    (measurableSet_belowGap Δ) (belowGap_mono h₀.le hle) h.2⟩

/-- The gap in every state: no state has energy–momentum at nonzero momenta of mass below `Δ`. -/
theorem diagonal (h : theory.HasMassGap Δ) (ψ : H.carrier) :
    theory.energyMomentum.diagonal ψ (belowGap Δ) = 0 :=
  theory.energyMomentum.diagonal_eq_zero (measurableSet_belowGap Δ) h.2 ψ

/-- **The energy gap.** With the spectrum condition, a mass gap `Δ` leaves no energy in `(0, Δ)` and none at
zero energy except zero momentum: the projection of `{p ≠ 0, time p < Δ}` vanishes. This is the form
`σ(H) ⊂ {0} ∪ [Δ, ∞)` of Jaffe and Witten's statement. -/
theorem energy (h : theory.HasMassGap Δ) (w0 : theory.W0) :
    theory.energyMomentum.projection (energyBelow Δ) = 0 :=
  theory.energyMomentum.projection_eq_zero_of_subset_union (measurableSet_energyBelow Δ)
    measurableSet_forwardCone_compl (measurableSet_belowGap Δ) (energyBelow_subset Δ) w0.positiveEnergy h.2

end HasMassGap

/-- The gap is equivalent to its state-by-state form. -/
theorem hasMassGap_iff_diagonal (theory : WightmanTheory H Labels) (Δ : ℝ) :
    theory.HasMassGap Δ ↔ 0 < Δ ∧ ∀ ψ : H.carrier, theory.energyMomentum.diagonal ψ (belowGap Δ) = 0 := by
  unfold HasMassGap
  rw [theory.energyMomentum.projection_eq_zero_iff_diagonal (measurableSet_belowGap Δ)]

end WightmanTheory

/-! ## The target with a gap -/

/-- **Existence and mass gap, in the submission's language.** `JointExistence` with one more conclusion: the
reconstructed theory of the selected phase has a mass gap. -/
def JointExistenceWithGap : Prop := ∀ g : GaugeGroup, g.IsSimple → ∃ C : WilsonFamily g,
  WilsonRegularity C ∧ ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧
    ∃ T : Hierarchy C, T.Properties (p ∘ q) ∧ ∃ Δ : ℝ, T.theory.HasMassGap Δ

/-- The target with a gap contains the target the submission proves. -/
theorem JointExistenceWithGap.toJointExistence (h : JointExistenceWithGap) : JointExistence := by
  intro g hg
  obtain ⟨C, hreg, horders⟩ := h g hg
  refine ⟨C, hreg, fun p hp => ?_⟩
  obtain ⟨q, hq, T, hT, _⟩ := horders p hp
  exact ⟨q, hq, T, hT⟩

end YangMills
