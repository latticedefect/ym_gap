import YMGap.MassGap
import YMGap.GapSupport

/-!
# The energy gap from decay in Euclidean time, against the public axioms (2026-11-15)

The submission derives its spectrum condition by applying `YM.Paley.supports` to the diagonal energy–momentum measure
of each vector (`YM/Heat/Lift.lean`, `nonneg`), the bound coming from contraction of the heat semigroup. The public
axiom `W0.spectralRepresentation` states the Fourier representation that argument uses:
`charFun (diagonal ψ) q = ⟪ψ, U(q) ψ⟫`. So the same argument with `YM.Paley.supports_above` runs against the public
statement and gives the energy gap from decay.

## What is here

* `WightmanTheory.TimeDecay theory ψ Δ`: the matrix element `p ↦ ⟪ψ, U(p e₀) ψ⟫` of the time translations extends to
  the closed upper half-plane, holomorphic inside, with `‖F z‖ ≤ C e^{−Δ · Im z}`.
* `WightmanTheory.diagonal_time_lt_eq_zero`: under `W0`, a state with that decay has no energy below `Δ`.
* `WightmanTheory.energy_gap_of_timeDecay`: **under `W0`, if every vector with no zero-momentum part has that decay,
  the projection of `{p ≠ 0, time p < Δ}` is zero.** That is `σ(H) ⊂ {0} ∪ [Δ, ∞)`.
* `WightmanTheory.energy_gap_of_timeDecay_dense`: the same from a dense set of vectors.

## What is not here

Two steps separate this from `SpectralInput`. The mass-shell form `HasMassGap` (no spectrum at `p ≠ 0` with
`p² < Δ²`) needs Lorentz covariance of the energy–momentum measure on top of the energy gap; that step is proved in
`YMGap/LorentzGap.lean`. And `TimeDecay` has to be produced from `Hierarchy.TimeClustersAt` through the public
`analytic`, `root` and `boundary` fields; that is not done.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills

open MeasureTheory Complex Set
open scoped InnerProductSpace

variable {H : HilbertSpace} {Labels : FieldLabels}

/-- The unit of time in momentum and position space. -/
def timeUnit : Spacetime := EuclideanSpace.single timeAxis (1 : ℝ)

lemma inner_smul_timeUnit (y : Spacetime) (p : ℝ) : ⟪y, p • timeUnit⟫_ℝ = time y * p := by
  unfold timeUnit time
  rw [real_inner_smul_right, EuclideanSpace.inner_single_right]
  simp
  ring

namespace WightmanTheory

/-- **Decay in Euclidean time, for one state.** The matrix element `p ↦ ⟪ψ, U(p e₀) ψ⟫` of the time translations is
the restriction to the real line of a function continuous on the closed upper half-plane, holomorphic inside, and
bounded there by `C e^{−Δ · Im z}`. -/
def TimeDecay (theory : WightmanTheory H Labels) (ψ : H.carrier) (Δ : ℝ) : Prop :=
  ∃ (F : ℂ → ℂ) (C : ℝ), ContinuousOn F YM.Paley.high ∧ DifferentiableOn ℂ F YM.Paley.loft ∧
    (∀ z ∈ YM.Paley.high, ‖F z‖ ≤ C * Real.exp (-Δ * z.im)) ∧
    ∀ p : ℝ, F p = inner ℂ ψ (theory.translations.operator (p • timeUnit) ψ)

variable (theory : WightmanTheory H Labels)

/-- **A state with decay at rate `Δ` has no energy below `Δ`.** -/
theorem diagonal_time_lt_eq_zero (w0 : theory.W0) {ψ : H.carrier} {Δ : ℝ} (h : theory.TimeDecay ψ Δ) :
    theory.energyMomentum.diagonal ψ {p : Spacetime | time p < Δ} = 0 := by
  obtain ⟨F, C, hc, hd, hb, hF⟩ := h
  haveI := theory.energyMomentum.finite ψ
  have hH : ∀ p : ℝ, F p
      = ∫ y, Complex.exp (↑(time y * p) * I) ∂theory.energyMomentum.diagonal ψ := by
    intro p
    rw [hF p, ← w0.spectralRepresentation ψ (p • timeUnit), charFun_apply]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    show Complex.exp (↑(⟪y, p • timeUnit⟫_ℝ) * I) = Complex.exp (↑(time y * p) * I)
    rw [inner_smul_timeUnit]
  have hsupp := YM.Paley.supports_above (theory.energyMomentum.diagonal ψ) time Δ continuous_time hc hd hb hH
  have hae : ∀ᵐ y ∂theory.energyMomentum.diagonal ψ, Δ ≤ time y :=
    Filter.Eventually.mono Measure.support_mem_ae fun _ hy => hsupp hy
  have hset : {p : Spacetime | time p < Δ} = {y : Spacetime | ¬ Δ ≤ time y} := by
    ext y
    simp
  rw [hset]
  exact ae_iff.mp hae

/-- If the vector with its zero-momentum part removed decays at rate `Δ`, the projection of
`{p ≠ 0, time p < Δ}` annihilates the vector. -/
theorem projection_energyBelow_apply_eq_zero (w0 : theory.W0) {Δ : ℝ} (ψ : H.carrier)
    (h : theory.TimeDecay (theory.energyMomentum.projection ({0}ᶜ) ψ) Δ) :
    theory.energyMomentum.projection (energyBelow Δ) ψ = 0 := by
  have hm0 : MeasurableSet ({0} : Set Spacetime) := measurableSet_singleton 0
  have hS : MeasurableSet (energyBelow Δ) := measurableSet_energyBelow Δ
  have hsub : energyBelow Δ ⊆ ({0} : Set Spacetime)ᶜ := fun p hp => hp.1
  obtain ⟨φ, hφ⟩ : ∃ φ : H.carrier, φ = theory.energyMomentum.projection ({0}ᶜ) ψ := ⟨_, rfl⟩
  rw [← hφ] at h
  have hzero := theory.diagonal_time_lt_eq_zero w0 h
  have hφS : theory.energyMomentum.diagonal φ (energyBelow Δ) = 0 :=
    measure_mono_null (fun p hp => hp.2) hzero
  -- the two states give the region the same mass
  have h1 : (theory.energyMomentum.projection ({0}ᶜ)).comp (theory.energyMomentum.projection (energyBelow Δ))
      = theory.energyMomentum.projection (energyBelow Δ) := by
    have h := theory.energyMomentum.intersection hm0.compl hS
    rwa [inter_eq_right.mpr hsub] at h
  have h2 : (theory.energyMomentum.projection (energyBelow Δ)).comp (theory.energyMomentum.projection ({0}ᶜ))
      = theory.energyMomentum.projection (energyBelow Δ) := by
    have h := theory.energyMomentum.intersection hS hm0.compl
    rwa [inter_eq_left.mpr hsub] at h
  have e1 := congrArg (fun T : H.Operator => T ψ) h1
  have e2 := congrArg (fun T : H.Operator => T ψ) h2
  simp only [ContinuousLinearMap.comp_apply] at e1 e2
  have key : inner ℂ φ (theory.energyMomentum.projection (energyBelow Δ) φ)
      = inner ℂ ψ (theory.energyMomentum.projection (energyBelow Δ) ψ) := by
    rw [hφ, ← ContinuousLinearMap.adjoint_inner_right (theory.energyMomentum.projection ({0}ᶜ)) ψ
      (theory.energyMomentum.projection (energyBelow Δ) (theory.energyMomentum.projection ({0}ᶜ) ψ)),
      theory.energyMomentum.selfAdjoint hm0.compl, e2, e1]
  have i2 := theory.energyMomentum.diagonalIdentity hS φ
  have h0 : inner ℂ ψ (theory.energyMomentum.projection (energyBelow Δ) ψ) = 0 := by
    rw [← key, ← i2]
    simp [Measure.real, hφS]
  have hidem : theory.energyMomentum.projection (energyBelow Δ)
      (theory.energyMomentum.projection (energyBelow Δ) ψ)
        = theory.energyMomentum.projection (energyBelow Δ) ψ :=
    congrArg (fun T : H.Operator => T ψ) (theory.energyMomentum.projection_idem hS)
  have h3 : inner ℂ (theory.energyMomentum.projection (energyBelow Δ) ψ)
      (theory.energyMomentum.projection (energyBelow Δ) ψ)
        = inner ℂ ψ (theory.energyMomentum.projection (energyBelow Δ) ψ) := by
    rw [← ContinuousLinearMap.adjoint_inner_right (theory.energyMomentum.projection (energyBelow Δ)) ψ
      (theory.energyMomentum.projection (energyBelow Δ) ψ), theory.energyMomentum.selfAdjoint hS, hidem]
  rw [← inner_self_eq_zero (𝕜 := ℂ), h3, h0]

/-- **The energy gap from decay.** Under `W0`, if every vector with no zero-momentum part decays in Euclidean time
at rate `Δ`, the energy–momentum projection of `{p ≠ 0, time p < Δ}` is zero. -/
theorem energy_gap_of_timeDecay (w0 : theory.W0) {Δ : ℝ}
    (h : ∀ φ : H.carrier, theory.energyMomentum.projection {0} φ = 0 → theory.TimeDecay φ Δ) :
    theory.energyMomentum.projection (energyBelow Δ) = 0 := by
  have hm0 : MeasurableSet ({0} : Set Spacetime) := measurableSet_singleton 0
  ext ψ
  have hφ0 : theory.energyMomentum.projection {0} (theory.energyMomentum.projection ({0}ᶜ) ψ) = 0 := by
    have h1 := theory.energyMomentum.intersection hm0 hm0.compl
    rw [inter_compl_self, theory.energyMomentum.empty] at h1
    exact congrArg (fun T : H.Operator => T ψ) h1
  simpa using theory.projection_energyBelow_apply_eq_zero w0 ψ (h _ hφ0)

/-- **The energy gap from decay on a dense set.** Under `W0`, if for every vector `ψ` of a dense set the vector
with its zero-momentum part removed decays at rate `Δ`, the projection of `{p ≠ 0, time p < Δ}` is zero. -/
theorem energy_gap_of_timeDecay_dense (w0 : theory.W0) {Δ : ℝ} (D : Set H.carrier) (hD : Dense D)
    (h : ∀ ψ ∈ D, theory.TimeDecay (theory.energyMomentum.projection ({0}ᶜ) ψ) Δ) :
    theory.energyMomentum.projection (energyBelow Δ) = 0 := by
  have heq : Set.EqOn (fun ψ : H.carrier => theory.energyMomentum.projection (energyBelow Δ) ψ)
      (fun _ => (0 : H.carrier)) D :=
    fun ψ hψ => theory.projection_energyBelow_apply_eq_zero w0 ψ (h ψ hψ)
  have hfun := Continuous.ext_on hD (theory.energyMomentum.projection (energyBelow Δ)).continuous
    continuous_const heq
  ext ψ
  simpa using congrFun hfun ψ

end WightmanTheory

end YangMills
