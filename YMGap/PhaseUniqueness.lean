import ChallengeSpec

/-!
# Clustering of the mixed state forces every phase to agree with it (2026-11-14)

The OpenAI submission decomposes its infinite-volume limit into phases: a compact space of characters, a
probability measure of full support on it, and correlations `T.correlation (some ξ)` that depend continuously on the
character `ξ` and average to the mixed correlations `T.correlation none`. It does not prove that there is one phase.

The group's assessment (2026-11-10, §6.2) remarks that if the mixed correlations clustered, "a short calculation
shows `∫ |S^ξ(A) − S^mix(A)|² dν = 0`. Continuity and full support would then identify every component." This file
is that calculation, against the public specification only.

## What is here

* `eq_integral_of_integral_conj_mul_eq`: on a compact space with a probability measure of full support, a continuous
  complex function `f` with `∫ conj f · f = conj (∫ f) · ∫ f` equals its mean everywhere.
* `Hierarchy.SquaringSequence`: for a word `(a, x)`, a sequence of words whose correlation in every phase `ξ` tends
  to `conj (S^ξ(a, x)) · S^ξ(a, x)`, boundedly. In the submission's theory such a sequence is the conjugate word next
  to a far translate of the word itself, and the convergence is clustering in each phase.
* `Hierarchy.SquaringSequence.MixedClusters`: along that sequence the mixed correlation tends to
  `conj (S^mix(a, x)) · S^mix(a, x)`. This is clustering of the mixed state for that word.
* `Hierarchy.phase_eq_mixed`: under those two hypotheses, `S^ξ(a, x) = S^mix(a, x)` for every character `ξ`.
* `Hierarchy.phases_agree`: if they hold for every word, any two phases have the same correlations.

## What is not here

The hypotheses are not proved for the submission's hierarchy. The conjugate word is not part of the public
specification, which is why the squaring sequence is a hypothesis and not a construction. Clustering of the mixed
state is open; it would follow from a mass gap of the mixed theory.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills

open MeasureTheory Filter Set Topology
open scoped ComplexConjugate

/-! ## The calculation on a compact space -/

section Abstract

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- A continuous complex function on a compact space is integrable against a finite measure. -/
lemma integrable_of_continuous_of_compactSpace (ν : Measure X) [IsFiniteMeasure ν] {g : X → ℂ}
    (hg : Continuous g) : Integrable g ν := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  exact Integrable.of_bound hg.aestronglyMeasurable C (ae_of_all _ fun x => hC x (mem_univ x))

/-- **Zero variance forces a constant.** On a compact space carrying a probability measure of full support, a
continuous complex function whose second moment `∫ conj f · f` equals `conj (∫ f) · ∫ f` equals its mean at
every point. -/
theorem eq_integral_of_integral_conj_mul_eq (ν : Measure X) [IsProbabilityMeasure ν] [ν.IsOpenPosMeasure]
    {f : X → ℂ} (hf : Continuous f)
    (h : ∫ ξ, conj (f ξ) * f ξ ∂ν = conj (∫ ξ, f ξ ∂ν) * ∫ ξ, f ξ ∂ν) (ξ : X) :
    f ξ = ∫ ξ', f ξ' ∂ν := by
  set m : ℂ := ∫ ξ', f ξ' ∂ν with hm
  have hconj : Continuous fun ξ => conj (f ξ) := Complex.continuous_conj.comp hf
  have hI : ∀ {g : X → ℂ}, Continuous g → Integrable g ν :=
    fun hg => integrable_of_continuous_of_compactSpace ν hg
  -- the pointwise expansion of the squared distance to the mean
  have hexp : ∀ ξ, (((‖f ξ - m‖ ^ 2 : ℝ)) : ℂ)
      = conj (f ξ) * f ξ - conj m * f ξ - m * conj (f ξ) + conj m * m := by
    intro ξ
    rw [Complex.ofReal_pow, ← Complex.conj_mul', map_sub]
    ring
  -- its integral vanishes
  have hzeroC : ∫ ξ, (((‖f ξ - m‖ ^ 2 : ℝ)) : ℂ) ∂ν = 0 := by
    simp_rw [hexp]
    have h1 : Integrable (fun ξ => conj (f ξ) * f ξ) ν := hI (hconj.mul hf)
    have h2 : Integrable (fun ξ => conj m * f ξ) ν := hI (continuous_const.mul hf)
    have h3 : Integrable (fun ξ => m * conj (f ξ)) ν := hI (continuous_const.mul hconj)
    have h4 : Integrable (fun _ : X => conj m * m) ν := integrable_const _
    have h12 : Integrable (fun ξ => conj (f ξ) * f ξ - conj m * f ξ) ν := h1.sub h2
    have h123 : Integrable (fun ξ => conj (f ξ) * f ξ - conj m * f ξ - m * conj (f ξ)) ν := h12.sub h3
    rw [integral_add h123 h4, integral_sub h12 h3, integral_sub h1 h2,
      integral_const_mul, integral_const_mul, integral_conj, integral_const, h, ← hm]
    simp
    ring
  have hzero : ∫ ξ, ‖f ξ - m‖ ^ 2 ∂ν = 0 := by
    have := hzeroC
    rw [integral_complex_ofReal] at this
    exact_mod_cast this
  -- a nonnegative continuous function with zero integral vanishes almost everywhere, hence everywhere
  have hcont : Continuous fun ξ => ‖f ξ - m‖ ^ 2 := ((hf.sub continuous_const).norm).pow 2
  have hint : Integrable (fun ξ => ‖f ξ - m‖ ^ 2) ν := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
    exact Integrable.of_bound hcont.aestronglyMeasurable C (ae_of_all _ fun x => hC x (mem_univ x))
  have hae : (fun ξ => ‖f ξ - m‖ ^ 2) =ᵐ[ν] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hint).mp hzero
  have hall : (fun ξ => ‖f ξ - m‖ ^ 2) = 0 :=
    (Continuous.ae_eq_iff_eq ν hcont continuous_const).mp hae
  have hξ : ‖f ξ - m‖ ^ 2 = 0 := congrFun hall ξ
  have : f ξ - m = 0 := by
    have h0 : ‖f ξ - m‖ = 0 := by
      exact pow_eq_zero_iff (two_ne_zero) |>.mp hξ
    exact norm_eq_zero.mp h0
  exact sub_eq_zero.mp this

end Abstract

/-! ## The phases of a hierarchy -/

namespace Hierarchy

variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)

/-- A **squaring sequence** for the word `(a, x)`: words whose correlation in every phase `ξ` tends to
`conj (S^ξ(a, x)) · S^ξ(a, x)`, with one bound for all phases and all terms. In the submission's theory this is
the conjugate word placed next to a far translate of `(a, x)`, and `phases` is clustering in each phase. -/
structure SquaringSequence {n : ℕ} (a : Fin n → T.Tag) (x : Points n) where
  size : ℕ
  labels : ℕ → Fin size → T.Tag
  points : ℕ → Points size
  separated : ∀ k, points k ∈ WilsonFamily.separated size
  phases : ∀ ξ : T.Character,
    Tendsto (fun k => T.correlation (some ξ) (labels k) (points k)) atTop
      (𝓝 (conj (T.correlation (some ξ) a x) * T.correlation (some ξ) a x))
  bounded : ∃ M : ℝ, ∀ k (ξ : T.Character), ‖T.correlation (some ξ) (labels k) (points k)‖ ≤ M

/-- **The mixed state clusters along the sequence**: its correlation tends to
`conj (S^mix(a, x)) · S^mix(a, x)`. -/
def SquaringSequence.MixedClusters {T : Hierarchy C} {n : ℕ} {a : Fin n → T.Tag} {x : Points n}
    (sq : T.SquaringSequence a x) : Prop :=
  Tendsto (fun k => T.correlation none (sq.labels k) (sq.points k)) atTop
    (𝓝 (conj (T.correlation none a x) * T.correlation none a x))

variable {T}

/-- **Clustering of the mixed state identifies each phase with it.** If every phase clusters along a squaring
sequence of the word `(a, x)` and the mixed state clusters along the same sequence, then the correlation of
`(a, x)` in every phase equals the mixed correlation. -/
theorem phase_eq_mixed (R : T.Reconstructed) {n : ℕ} {a : Fin n → T.Tag} {x : Points n}
    (hx : x ∈ WilsonFamily.separated n) (sq : T.SquaringSequence a x) (hmix : sq.MixedClusters)
    (ξ : T.Character) : T.correlation (some ξ) a x = T.correlation none a x := by
  haveI := R.normalized
  haveI := R.fullSupport
  set f : T.Character → ℂ := fun i => T.correlation (some i) a x with hf
  have hfc : Continuous f := R.characterContinuity a x hx
  have hmean : ∫ i, f i ∂T.phaseMeasure = T.correlation none a x := R.mixture a x hx
  -- the second moment, by dominated convergence along the squaring sequence
  obtain ⟨M, hM⟩ := sq.bounded
  have hlim : Tendsto (fun k => ∫ i, T.correlation (some i) (sq.labels k) (sq.points k) ∂T.phaseMeasure)
      atTop (𝓝 (∫ i, conj (f i) * f i ∂T.phaseMeasure)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => M) (fun k => ?_) (integrable_const M)
      (fun k => ae_of_all _ fun i => hM k i) (ae_of_all _ fun i => sq.phases i)
    exact (R.characterContinuity (sq.labels k) (sq.points k) (sq.separated k)).aestronglyMeasurable
  have hmixlim : Tendsto (fun k => ∫ i, T.correlation (some i) (sq.labels k) (sq.points k) ∂T.phaseMeasure)
      atTop (𝓝 (conj (T.correlation none a x) * T.correlation none a x)) := by
    have heq : (fun k => ∫ i, T.correlation (some i) (sq.labels k) (sq.points k) ∂T.phaseMeasure)
        = fun k => T.correlation none (sq.labels k) (sq.points k) :=
      funext fun k => R.mixture (sq.labels k) (sq.points k) (sq.separated k)
    rw [heq]
    exact hmix
  have hsecond : ∫ i, conj (f i) * f i ∂T.phaseMeasure
      = conj (∫ i, f i ∂T.phaseMeasure) * ∫ i, f i ∂T.phaseMeasure := by
    rw [hmean]
    exact tendsto_nhds_unique hlim hmixlim
  have := eq_integral_of_integral_conj_mul_eq T.phaseMeasure hfc hsecond ξ
  rw [hmean] at this
  exact this

/-- **One phase, as far as correlations can tell.** If every word has a squaring sequence along which the mixed
state clusters, then any two characters have the same correlations at separated points. -/
theorem phases_agree (R : T.Reconstructed)
    (h : ∀ {n : ℕ} (a : Fin n → T.Tag) (x : Points n), x ∈ WilsonFamily.separated n →
      ∃ sq : T.SquaringSequence a x, sq.MixedClusters)
    {n : ℕ} (a : Fin n → T.Tag) (x : Points n) (hx : x ∈ WilsonFamily.separated n)
    (ξ ξ' : T.Character) : T.correlation (some ξ) a x = T.correlation (some ξ') a x := by
  obtain ⟨sq, hsq⟩ := h a x hx
  rw [phase_eq_mixed R hx sq hsq ξ, phase_eq_mixed R hx sq hsq ξ']

end Hierarchy

end YangMills
