import YMGap.LorentzGap

/-!
# Clustering of the Euclidean correlations gives the mass gap, given the Euclidean vectors (2026-11-15)

`ReconstructionInput` (`YMGap/Reduction.lean`) asks that clustering of the selected phase give decay of the time
translations on a dense set of vectors. **It is not proved here, and this file records why and what is proved
instead.**

## Why the public fields do not reach it directly

The public `Reconstructed` relates the Euclidean correlations to the Wightman theory through three fields only:
`analytic` (a function `continuation`, holomorphic in the complex times on the ordered tube, for each spatial
configuration), `root` (at purely imaginary ordered times it is the correlation of the selected phase) and
`boundary` (smeared against product test functions, its limit at real times is the vacuum expectation). No vector
of the Hilbert space is attached to a Euclidean configuration, and no bound on `continuation` near the real
boundary is given. To get from decay of the correlations to the spectrum one needs the vectors
`Ψ(x) = φ(x₁)⋯φ(xₙ)Ω` at Euclidean points with `⟪Ψ(x), e^{−tH} Ψ(x)⟫` equal to a correlation. Deriving them
from the three fields is the Wightman-to-Euclidean direction of the Osterwalder–Schrader dictionary: the
analytic continuation of the vector-valued Wightman functions from the spectrum condition, and uniqueness of a
holomorphic function on a tube with given distributional boundary values. Neither is in Mathlib, and neither is
a public statement of the submission.

The submission has these vectors inside its construction: its Hilbert space is the Kolmogorov space of the
reflected correlation kernel on future words (`YM.Kernel.Gram.plant`, `.dense`, `.measure` in
`YM/Hilbert/Kolmogorov.lean`, used in `YM/OS/Schwinger.lean`), and its heat semigroup moves them
(`atBirth : plant (travel v t) = E t (plant v)`, `YM/OS/Dynamics.lean`). They are not exported through
`Reconstructed`.

## What is here

* `measure_energyBelow_eq_zero_of_laplace`: a finite measure on the forward cone whose Laplace transform in the
  energy converges exponentially at rate `Δ` gives no mass to `{p ≠ 0, time p < Δ}`.
* `Hierarchy.EuclideanVectors T`: **the statement of the Euclidean vectors on the public objects.** There are a
  conjugation of tags and, for every configuration at strictly increasing positive times, a vector, such that
  the vectors span a dense subspace, the Laplace transform of the energy–momentum measure of each vector is the
  correlation of the reflected configuration followed by the configuration moved forward in time, and the
  correlations of the selected phase are invariant under forward time translation.
* `Hierarchy.energy_gap_of_euclideanVectors`, **`Hierarchy.hasMassGap_of_euclideanVectors`**: for a hierarchy with
  the submission's properties and Euclidean vectors, clustering of the selected phase at rate `Δ` gives the energy
  gap, hence (Lorentz step) the mass gap `Δ`.
* `EuclideanInput`, `spectralInput_of_euclidean`, `jointExistenceWithGap_of_euclidean`: the spectral input and the
  terminal from the statement that every hierarchy with the public properties has Euclidean vectors.
* `ClusteringInputWithVectors`, `jointExistenceWithGap_of_vectors`: the same with the Euclidean vectors carried by
  the existence statement instead; this is the form in which the submission's construction would supply them.

## What is not here

`EuclideanVectors` is not proved in this file for any hierarchy. The definition is written here to match the
submission's internal `plant`/`measure`/`atBirth`. It is proved for every hierarchy of the submission's construction
in `YMGap/ConstructedVectors.lean` (`YangMills.hierarchy_euclideanVectors`), on a copy of their library: from the
isometry `Attachment` of the Wightman space into the Osterwalder–Schrader space with equal energy–momentum measures
(`YM/Next/BOUNDARY/Core.lean`), its surjectivity (`YM/EveryPhase/Surjective.lean`, `onto`), and the Laplace identity
`boltzmann` (`YM/EveryPhase/Projection.lean`). That gives the existential form `ClusteringInputWithVectors` for their
construction, not `EuclideanInput`, which stays unproved. `ReconstructionInput` stays as stated in `Reduction.lean`;
nothing proves it.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace

/-! ## A Laplace transform that converges exponentially -/

/-- On the forward cone, zero energy is zero momentum. -/
lemma eq_zero_of_time_eq_zero {p : Spacetime} (hc : p ∈ forwardCone) (ht : time p = 0) : p = 0 := by
  have h1 : ‖spatial p‖ ≤ 0 := (show ‖spatial p‖ ≤ time p from hc).trans_eq ht
  have h2 : ‖spatial p‖ = 0 := le_antisymm h1 (norm_nonneg _)
  have h3 := norm_sq_eq_time_spatial p
  rw [ht, h2] at h3
  have h4 : ‖p‖ = 0 := by
    have h5 : ‖p‖ ^ 2 = 0 := by rw [h3]; norm_num
    exact pow_eq_zero_iff (two_ne_zero) |>.mp h5
  exact norm_eq_zero.mp h4

lemma tendsto_exp_neg_mul_atTop {r : ℝ} (hr : 0 < r) :
    Tendsto (fun t : ℝ => Real.exp (-r * t)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hr))

/-- **A Laplace transform that converges exponentially.** Let `μ` be a finite measure on the forward cone. If
`∫ e^{−t · time p} dμ(p)` is within `K e^{−Δ t}` of a constant for all large `t`, then `μ` gives no mass to
the nonzero momenta of energy below `Δ`. The constant is then the mass of `{0}`. -/
theorem measure_energyBelow_eq_zero_of_laplace (μ : Measure Spacetime) [IsFiniteMeasure μ]
    (hcone : μ forwardConeᶜ = 0) {Δ K t₀ : ℝ} (hΔ : 0 < Δ) {c : ℂ}
    (h : ∀ t : ℝ, t₀ ≤ t →
      ‖((∫ p, Real.exp (-t * time p) ∂μ : ℝ) : ℂ) - c‖ ≤ K * Real.exp (-Δ * t)) :
    μ (energyBelow Δ) = 0 := by
  have hae : ∀ᵐ p ∂μ, p ∈ forwardCone := by
    rw [ae_iff]
    exact hcone
  have hm0 : MeasurableSet ({0} : Set Spacetime) := measurableSet_singleton 0
  have hmeas : ∀ t : ℝ, AEStronglyMeasurable (fun p : Spacetime => Real.exp (-t * time p)) μ :=
    fun t => (Real.continuous_exp.comp (continuous_const.mul continuous_time)).aestronglyMeasurable
  have hbound : ∀ t : ℝ, 0 ≤ t → ∀ᵐ p ∂μ, ‖Real.exp (-t * time p)‖ ≤ (1 : ℝ) := by
    intro t ht
    filter_upwards [hae] with p hp
    have htp : 0 ≤ time p := ((mem_forwardCone_iff p).mp hp).1
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by nlinarith)
  have hint : ∀ t : ℝ, 0 ≤ t → Integrable (fun p : Spacetime => Real.exp (-t * time p)) μ :=
    fun t ht => (integrable_const (1 : ℝ)).mono' (hmeas t) (hbound t ht)
  have hind : Integrable (({0} : Set Spacetime).indicator (1 : Spacetime → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator hm0
  -- the Laplace transform tends to the mass of the origin
  have hlim : Tendsto (fun t : ℝ => ∫ p, Real.exp (-t * time p) ∂μ) atTop (𝓝 (μ.real {0})) := by
    have h1 : Tendsto (fun t : ℝ => ∫ p, Real.exp (-t * time p) ∂μ) atTop
        (𝓝 (∫ p, ({0} : Set Spacetime).indicator (1 : Spacetime → ℝ) p ∂μ)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
        (Eventually.of_forall hmeas) ?_ (integrable_const _) ?_
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using hbound t ht
      · filter_upwards [hae] with p hp
        by_cases hp0 : p = 0
        · subst hp0
          have h0 : time (0 : Spacetime) = 0 := by simp [time]
          simp [h0]
        · have htp : 0 < time p :=
            lt_of_le_of_ne ((mem_forwardCone_iff p).mp hp).1
              (fun h0 => hp0 (eq_zero_of_time_eq_zero hp h0.symm))
          have hnot : p ∉ ({0} : Set Spacetime) := hp0
          rw [indicator_of_notMem hnot]
          exact Real.tendsto_exp_atBot.comp
            (Filter.Tendsto.atBot_mul_const htp tendsto_neg_atTop_atBot)
    rwa [integral_indicator_one hm0] at h1
  -- so the constant is that mass
  have hc : c = ((μ.real {0} : ℝ) : ℂ) := by
    have h2 : Tendsto (fun t : ℝ => ((∫ p, Real.exp (-t * time p) ∂μ : ℝ) : ℂ)) atTop (𝓝 c) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
        (by filter_upwards [eventually_ge_atTop t₀] with t ht using h t ht) ?_
      simpa using (tendsto_exp_neg_mul_atTop hΔ).const_mul K
    have h3 : Tendsto (fun t : ℝ => ((∫ p, Real.exp (-t * time p) ∂μ : ℝ) : ℂ)) atTop
        (𝓝 ((μ.real {0} : ℝ) : ℂ)) := (Complex.continuous_ofReal.tendsto _).comp hlim
    exact tendsto_nhds_unique h2 h3
  -- no mass at nonzero momenta of energy at most `Δ − δ`
  have hB : ∀ δ : ℝ, 0 < δ → μ {p : Spacetime | p ≠ 0 ∧ time p ≤ Δ - δ} = 0 := by
    intro δ hδ
    have hBm : MeasurableSet {p : Spacetime | p ≠ 0 ∧ time p ≤ Δ - δ} := by
      show MeasurableSet ({p : Spacetime | p ≠ 0} ∩ {p | time p ≤ Δ - δ})
      exact isOpen_ne.measurableSet.inter (isClosed_le continuous_time continuous_const).measurableSet
    have key : ∀ t : ℝ, max t₀ 0 ≤ t →
        μ.real {p : Spacetime | p ≠ 0 ∧ time p ≤ Δ - δ} ≤ K * Real.exp (-δ * t) := by
      intro t ht
      have ht0 : 0 ≤ t := (le_max_right _ _).trans ht
      have ht1 : t₀ ≤ t := (le_max_left _ _).trans ht
      have hlow : μ.real {p : Spacetime | p ≠ 0 ∧ time p ≤ Δ - δ} * Real.exp (-t * (Δ - δ))
          ≤ (∫ p, Real.exp (-t * time p) ∂μ) - μ.real {0} := by
        have e1 : μ.real {p : Spacetime | p ≠ 0 ∧ time p ≤ Δ - δ} * Real.exp (-t * (Δ - δ))
            = ∫ p, ({p : Spacetime | p ≠ 0 ∧ time p ≤ Δ - δ}).indicator
                (fun _ => Real.exp (-t * (Δ - δ))) p ∂μ := by
          rw [integral_indicator_const _ hBm, smul_eq_mul]
        have e2 : (∫ p, Real.exp (-t * time p) ∂μ) - μ.real {0}
            = ∫ p, (Real.exp (-t * time p) - ({0} : Set Spacetime).indicator (1 : Spacetime → ℝ) p) ∂μ := by
          rw [integral_sub (hint t ht0) hind, integral_indicator_one hm0]
        rw [e1, e2]
        refine integral_mono_ae ((integrable_const _).indicator hBm) ((hint t ht0).sub hind) ?_
        filter_upwards [hae] with p hp
        by_cases hp0 : p = 0
        · subst hp0
          have h0 : time (0 : Spacetime) = 0 := by simp [time]
          simp [h0]
        · have hnot : p ∉ ({0} : Set Spacetime) := hp0
          by_cases hpB : p ∈ {p : Spacetime | p ≠ 0 ∧ time p ≤ Δ - δ}
          · simp only [indicator_of_mem hpB, indicator_of_notMem hnot, sub_zero]
            exact Real.exp_le_exp.mpr (by nlinarith [hpB.2])
          · simp only [indicator_of_notMem hpB, indicator_of_notMem hnot, sub_zero]
            exact (Real.exp_pos _).le
      have hup : (∫ p, Real.exp (-t * time p) ∂μ) - μ.real {0} ≤ K * Real.exp (-Δ * t) := by
        have h1 := h t ht1
        rw [hc, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h1
        exact (le_abs_self _).trans h1
      have hsplit : Real.exp (-Δ * t) = Real.exp (-δ * t) * Real.exp (-t * (Δ - δ)) := by
        rw [← Real.exp_add]
        ring_nf
      have h2 : μ.real {p : Spacetime | p ≠ 0 ∧ time p ≤ Δ - δ} * Real.exp (-t * (Δ - δ))
          ≤ K * Real.exp (-δ * t) * Real.exp (-t * (Δ - δ)) := by
        rw [mul_assoc, ← hsplit]
        exact hlow.trans hup
      exact le_of_mul_le_mul_right h2 (Real.exp_pos _)
    have hle : μ.real {p : Spacetime | p ≠ 0 ∧ time p ≤ Δ - δ} ≤ 0 := by
      have hlim0 : Tendsto (fun t : ℝ => K * Real.exp (-δ * t)) atTop (𝓝 0) := by
        simpa using (tendsto_exp_neg_mul_atTop hδ).const_mul K
      exact ge_of_tendsto hlim0
        (by filter_upwards [eventually_ge_atTop (max t₀ 0)] with t ht using key t ht)
    exact (measureReal_eq_zero_iff).mp (le_antisymm hle measureReal_nonneg)
  -- the region is a countable union of those
  have hsub : energyBelow Δ ⊆ ⋃ k : ℕ, {p : Spacetime | p ≠ 0 ∧ time p ≤ Δ - 1 / ((k : ℝ) + 1)} := by
    rintro p ⟨hp0, hlt⟩
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
    exact mem_iUnion.mpr ⟨k, hp0, by linarith⟩
  exact measure_mono_null hsub (measure_iUnion_null fun k => hB _ (by positivity))

/-! ## Null regions from a total set of vectors -/

namespace EnergyMomentumMeasure

variable {H : HilbertSpace} (E : EnergyMomentumMeasure H)

/-- A vector whose diagonal measure gives a region no mass is annihilated by the projection of the region. -/
lemma projection_apply_eq_zero_of_diagonal {s : Set Spacetime} (hs : MeasurableSet s) {ψ : H.carrier}
    (h : E.diagonal ψ s = 0) : E.projection s ψ = 0 := by
  have h1 := E.diagonalIdentity hs ψ
  have h0 : inner ℂ ψ (E.projection s ψ) = 0 := by
    rw [← h1]
    simp [Measure.real, h]
  have hidem : E.projection s (E.projection s ψ) = E.projection s ψ :=
    congrArg (fun T : H.Operator => T ψ) (E.projection_idem hs)
  have h2 : inner ℂ (E.projection s ψ) (E.projection s ψ) = inner ℂ ψ (E.projection s ψ) := by
    rw [← ContinuousLinearMap.adjoint_inner_right (E.projection s) ψ (E.projection s ψ),
      E.selfAdjoint hs, hidem]
  rw [← inner_self_eq_zero (𝕜 := ℂ), h2, h0]

/-- A region that is null for every vector of a set with dense span has zero projection. -/
lemma projection_eq_zero_of_total {s : Set Spacetime} (hs : MeasurableSet s) (B : Set H.carrier)
    (hB : Dense (Submodule.span ℂ B : Set H.carrier)) (h : ∀ ψ ∈ B, E.diagonal ψ s = 0) :
    E.projection s = 0 := by
  have hspan : ∀ ψ ∈ Submodule.span ℂ B, E.projection s ψ = 0 := by
    intro ψ hψ
    induction hψ using Submodule.span_induction with
    | mem x hx => exact E.projection_apply_eq_zero_of_diagonal hs (h x hx)
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | smul a x _ hx => rw [map_smul, hx, smul_zero]
  have heq : Set.EqOn (fun ψ : H.carrier => E.projection s ψ) (fun _ => (0 : H.carrier))
      (Submodule.span ℂ B : Set H.carrier) := fun ψ hψ => hspan ψ hψ
  have hfun := Continuous.ext_on hB (E.projection s).continuous continuous_const heq
  ext ψ
  simpa using congrFun hfun ψ

end EnergyMomentumMeasure

/-! ## Configurations in the future and their reflections -/

lemma norm_timeFlip (v : Spacetime) : ‖timeFlip v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), timeFlip_apply, ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    inner_timeUnit_left, inner_timeUnit_right, time_timeUnit]
  ring

namespace Hierarchy

lemma time_timeShift (t : ℝ) : time (timeShift t) = t := by
  simp [time, timeShift]

/-- A configuration at strictly increasing positive Euclidean times. -/
def FutureOrdered {n : ℕ} (x : Fin n → Spacetime) : Prop :=
  (∀ i, 0 < time (x i)) ∧ StrictMono fun i => time (x i)

/-- The time reflection of a configuration, in reversed order. -/
def reflected {n : ℕ} (x : Fin n → Spacetime) : Fin n → Spacetime := fun i => timeFlip (x i.rev)

lemma mem_separated_iff {n : ℕ} (x : Fin n → Spacetime) :
    (WithLp.toLp 2 x : Points n) ∈ WilsonFamily.separated n ↔ Function.Injective x := Iff.rfl

lemma injective_of_strictMono_time {n : ℕ} {x : Fin n → Spacetime} (h : StrictMono fun i => time (x i)) :
    Function.Injective x := fun _ _ hij => h.injective (congrArg time hij)

namespace FutureOrdered

variable {n : ℕ} {x : Fin n → Spacetime}

lemma time_reflected (x : Fin n → Spacetime) (i : Fin n) : time (reflected x i) = -time (x i.rev) :=
  time_timeFlip _

lemma strictMono_reflected (hx : FutureOrdered x) : StrictMono fun i => time (reflected x i) := by
  intro i j hij
  show time (reflected x i) < time (reflected x j)
  rw [time_reflected, time_reflected]
  exact neg_lt_neg (hx.2 (Fin.rev_lt_rev.mpr hij))

lemma strictMono_shift (hx : FutureOrdered x) (t : ℝ) :
    StrictMono fun i => time (x i + timeShift t) := by
  intro i j hij
  show time (x i + timeShift t) < time (x j + timeShift t)
  rw [time_add, time_add]
  exact add_lt_add_left (hx.2 hij) _

/-- The reflected configuration followed by the configuration moved forward in time has distinct points. -/
lemma injective_append (hx : FutureOrdered x) {t : ℝ} (ht : 0 ≤ t) :
    Function.Injective (Fin.append (reflected x) fun j => x j + timeShift t) := by
  refine Fin.append_injective_iff.mpr ⟨injective_of_strictMono_time hx.strictMono_reflected,
    injective_of_strictMono_time (hx.strictMono_shift t), fun i j hij => ?_⟩
  have h1 : time (reflected x i) < 0 := by
    rw [time_reflected]
    exact neg_lt_zero.mpr (hx.1 _)
  have h2 : 0 < time (x j + timeShift t) := by
    rw [time_add, time_timeShift]
    exact add_pos_of_pos_of_nonneg (hx.1 j) ht
  rw [hij] at h1
  exact lt_asymm h1 h2

/-- A configuration at distinct points has a shape. -/
lemma exists_shape (hx : FutureOrdered x) :
    ∃ M η : ℝ, 0 ≤ M ∧ 0 < η ∧ Shaped M η x ∧ Shaped M η (reflected x) := by
  have hinj : Function.Injective x := injective_of_strictMono_time hx.2
  have hM : ∀ i, ‖x i‖ ≤ ∑ j, ‖x j‖ :=
    fun i => Finset.single_le_sum (f := fun j => ‖x j‖) (fun j _ => norm_nonneg _) (Finset.mem_univ i)
  obtain ⟨η, hη, hsep⟩ : ∃ η : ℝ, 0 < η ∧ ∀ i j, i ≠ j → η ≤ ‖x i - x j‖ := by
    by_cases hne : Nonempty {p : Fin n × Fin n // p.1 ≠ p.2}
    · obtain ⟨p, hp⟩ := Finite.exists_min
        (fun p : {p : Fin n × Fin n // p.1 ≠ p.2} => ‖x p.1.1 - x p.1.2‖)
      exact ⟨_, norm_pos_iff.mpr (sub_ne_zero.mpr fun h => p.2 (hinj h)),
        fun i j hij => hp ⟨(i, j), hij⟩⟩
    · exact ⟨1, one_pos, fun i j hij => (hne ⟨⟨(i, j), hij⟩⟩).elim⟩
  refine ⟨∑ j, ‖x j‖, η, Finset.sum_nonneg fun j _ => norm_nonneg _, hη, ⟨hM, hsep⟩, ?_, ?_⟩
  · intro i
    show ‖timeFlip (x i.rev)‖ ≤ _
    rw [norm_timeFlip]
    exact hM _
  · intro i j hij
    show η ≤ ‖timeFlip (x i.rev) - timeFlip (x j.rev)‖
    rw [← map_sub, norm_timeFlip]
    exact hsep _ _ fun h => hij (Fin.rev_injective h)

end FutureOrdered

variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)

/-- **Euclidean vectors, stated on the public objects.** There are a conjugation `star` of tags and, for every
word of tags at a configuration of strictly increasing positive Euclidean times, a vector `Ψ a x` of the Hilbert
space, such that:

* the vectors span a dense subspace;
* for `t ≥ 0`, the Laplace transform `∫ e^{−t · time p}` of the energy–momentum measure of `Ψ a x`, which is
  `⟪Ψ a x, e^{−tH} Ψ a x⟫`, is the correlation of the selected phase at the reflected configuration (reversed
  order, conjugate tags) followed by the configuration moved forward by `t`;
* the correlations of the selected phase at such configurations do not change when the configuration is moved
  forward in time.

In the Osterwalder–Schrader reconstruction `Ψ a x = φ(x₁) ⋯ φ(xₙ) Ω` at Euclidean points.

`EuclideanVectorsWith star` is the statement for a given conjugation of tags; `EuclideanVectors` says there is
one. -/
def EuclideanVectorsWith (star : T.Tag → T.Tag) : Prop :=
  ∃ (Ψ : (n : ℕ) → (Fin n → T.Tag) → (Fin n → Spacetime) → T.H.carrier),
    Dense (Submodule.span ℂ {v : T.H.carrier | ∃ (n : ℕ) (a : Fin n → T.Tag) (x : Fin n → Spacetime),
      FutureOrdered x ∧ v = Ψ n a x} : Set T.H.carrier) ∧
    (∀ (n : ℕ) (a : Fin n → T.Tag) (x : Fin n → Spacetime), FutureOrdered x → ∀ t : ℝ, 0 ≤ t →
      ((∫ p, Real.exp (-t * time p) ∂T.theory.energyMomentum.diagonal (Ψ n a x) : ℝ) : ℂ)
        = T.correlation (some T.selected) (Fin.append (fun i => star (a i.rev)) a)
            (WithLp.toLp 2 (Fin.append (reflected x) fun j => x j + timeShift t))) ∧
    ∀ (n : ℕ) (a : Fin n → T.Tag) (x : Fin n → Spacetime), FutureOrdered x → ∀ t : ℝ, 0 ≤ t →
      T.correlation (some T.selected) a (WithLp.toLp 2 fun j => x j + timeShift t)
        = T.correlation (some T.selected) a (WithLp.toLp 2 x)

/-- **Euclidean vectors, stated on the public objects**: `EuclideanVectorsWith` for some conjugation of tags. -/
def EuclideanVectors : Prop := ∃ star : T.Tag → T.Tag, T.EuclideanVectorsWith star

/-- **Diagonal decay**: what the spectral step uses of clustering. For every word at strictly increasing positive
times, the correlation of the selected phase at the reflected configuration followed by the configuration moved
forward by `t` converges, as `t → ∞`, at the exponential rate `Δ`. In the reconstruction this correlation is
`⟪Ψ, e^{−tH} Ψ⟫`. -/
def DiagonalDecay (star : T.Tag → T.Tag) (Δ : ℝ) : Prop :=
  ∀ (n : ℕ) (a : Fin n → T.Tag) (x : Fin n → Spacetime), FutureOrdered x →
    ∃ (K t₀ : ℝ) (c : ℂ), ∀ t : ℝ, t₀ ≤ t → 0 ≤ t →
      ‖T.correlation (some T.selected) (Fin.append (fun i => star (a i.rev)) a)
          (WithLp.toLp 2 (Fin.append (reflected x) fun j => x j + timeShift t)) - c‖
        ≤ K * Real.exp (-Δ * t)

variable {T}

/-- **Diagonal decay gives the energy gap, given the Euclidean vectors.** -/
theorem energy_gap_of_diagonalDecay {order : ℕ → ℕ} (hT : T.Properties order) {star : T.Tag → T.Tag}
    (hE : T.EuclideanVectorsWith star) {Δ : ℝ} (hΔ : 0 < Δ) (hd : T.DiagonalDecay star Δ) :
    T.theory.energyMomentum.projection (energyBelow Δ) = 0 := by
  obtain ⟨Ψ, hdense, hlap, -⟩ := hE
  refine T.theory.energyMomentum.projection_eq_zero_of_total (measurableSet_energyBelow Δ) _ hdense ?_
  rintro v ⟨n, a, x, hx, rfl⟩
  have hcone : T.theory.energyMomentum.diagonal (Ψ n a x) forwardConeᶜ = 0 :=
    T.theory.energyMomentum.diagonal_eq_zero measurableSet_forwardCone_compl
      hT.reconstruction.axioms.w0.positiveEnergy _
  obtain ⟨K, t₀, c, hK⟩ := hd n a x hx
  refine measure_energyBelow_eq_zero_of_laplace _ hcone hΔ (K := K) (t₀ := max t₀ 0) (c := c) fun t ht => ?_
  have ht0 : 0 ≤ t := (le_max_right _ _).trans ht
  rw [hlap n a x hx t ht0]
  exact hK t ((le_max_left _ _).trans ht) ht0

/-- **Diagonal decay gives the mass gap, given the Euclidean vectors.** -/
theorem hasMassGap_of_diagonalDecay {order : ℕ → ℕ} (hT : T.Properties order) {star : T.Tag → T.Tag}
    (hE : T.EuclideanVectorsWith star) {Δ : ℝ} (hΔ : 0 < Δ) (hd : T.DiagonalDecay star Δ) :
    T.theory.HasMassGap Δ :=
  T.theory.hasMassGap_of_energy_gap hT.reconstruction.axioms.w0 hΔ (energy_gap_of_diagonalDecay hT hE hΔ hd)

/-- **Clustering gives the energy gap, given the Euclidean vectors.** For a hierarchy with the submission's
properties and Euclidean vectors, exponential clustering of the selected phase at rate `Δ` leaves no
energy–momentum at nonzero momenta of energy below `Δ`. -/
theorem energy_gap_of_euclideanVectors {order : ℕ → ℕ} (hT : T.Properties order) (hE : T.EuclideanVectors)
    {Δ : ℝ} (hΔ : 0 < Δ) (hcl : T.TimeClustersAt (some T.selected) Δ) :
    T.theory.energyMomentum.projection (energyBelow Δ) = 0 := by
  obtain ⟨star, Ψ, hdense, hlap, hinv⟩ := hE
  refine T.theory.energyMomentum.projection_eq_zero_of_total (measurableSet_energyBelow Δ) _ hdense ?_
  rintro v ⟨n, a, x, hx, rfl⟩
  have hcone : T.theory.energyMomentum.diagonal (Ψ n a x) forwardConeᶜ = 0 :=
    T.theory.energyMomentum.diagonal_eq_zero measurableSet_forwardCone_compl
      hT.reconstruction.axioms.w0.positiveEnergy _
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- the empty word: the Laplace transform is constant
    have hcfg : ∀ t : ℝ, (Fin.append (reflected x) fun j => x j + timeShift t)
        = Fin.append (reflected x) fun j => x j + timeShift 0 :=
      fun t => funext fun i => absurd i.2 (Nat.not_lt_zero _)
    refine measure_energyBelow_eq_zero_of_laplace _ hcone hΔ (K := 0) (t₀ := 0)
      (c := T.correlation (some T.selected) (Fin.append (fun i => star (a i.rev)) a)
        (WithLp.toLp 2 (Fin.append (reflected x) fun j => x j + timeShift 0))) fun t ht => ?_
    rw [hlap 0 a x hx t ht, hcfg t]
    simp
  · obtain ⟨M, η, hM, hη, hsx, hsr⟩ := hx.exists_shape
    obtain ⟨K, hK⟩ := hcl n n hn hn (fun i => star (a i.rev)) a M η hM hη
    refine measure_energyBelow_eq_zero_of_laplace _ hcone hΔ (K := K) (t₀ := 2 * M + η)
      (c := T.correlation (some T.selected) (fun i => star (a i.rev)) (WithLp.toLp 2 (reflected x))
        * T.correlation (some T.selected) a (WithLp.toLp 2 x)) fun t ht => ?_
    have ht0 : 0 ≤ t := by linarith
    have hb := hK (reflected x) x t hsr hsx ht
      ((mem_separated_iff _).mpr (injective_of_strictMono_time hx.strictMono_reflected))
      ((mem_separated_iff _).mpr (injective_of_strictMono_time (hx.strictMono_shift t)))
      ((mem_separated_iff _).mpr (hx.injective_append ht0))
    rw [hinv n a x hx t ht0] at hb
    rw [hlap n a x hx t ht0]
    exact hb

/-- **Clustering gives the mass gap, given the Euclidean vectors.** -/
theorem hasMassGap_of_euclideanVectors {order : ℕ → ℕ} (hT : T.Properties order) (hE : T.EuclideanVectors)
    {Δ : ℝ} (hΔ : 0 < Δ) (hcl : T.TimeClustersAt (some T.selected) Δ) : T.theory.HasMassGap Δ :=
  T.theory.hasMassGap_of_energy_gap hT.reconstruction.axioms.w0 hΔ
    (energy_gap_of_euclideanVectors hT hE hΔ hcl)

end Hierarchy

/-! ## The inputs -/

/-- **The Euclidean input (analysis; open).** Every hierarchy with the submission's properties has Euclidean
vectors. This is the Wightman-to-Euclidean direction of the Osterwalder–Schrader dictionary, for the public
fields `analytic`, `root` and `boundary`. It contains no clustering and no gap. -/
def EuclideanInput : Prop :=
  ∀ (g : GaugeGroup) (C : WilsonFamily g) (T : Hierarchy C) (order : ℕ → ℕ), T.Properties order →
    T.EuclideanVectors

/-- The spectral input from the Euclidean input. -/
theorem spectralInput_of_euclidean (hE : EuclideanInput) : SpectralInput :=
  fun g C T order hT _ hΔ hcl => Hierarchy.hasMassGap_of_euclideanVectors hT (hE g C T order hT) hΔ hcl

/-- **The terminal from clustering, transfer and the Euclidean input.** -/
theorem jointExistenceWithGap_of_euclidean (hE : EuclideanInput) (hL : TransferInput)
    (hP : ClusteringInput) : JointExistenceWithGap :=
  jointExistenceWithGap_of_inputs (spectralInput_of_euclidean hE) hL hP

/-- The clustering input with the Euclidean vectors carried by the existence statement: the hierarchies it
produces have them. This is the form in which a construction that builds its Hilbert space from the reflected
correlation kernel, as the submission's does, would supply them. -/
def ClusteringInputWithVectors : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∃ C : WilsonFamily g, WilsonRegularity C ∧
    ∃ Δ : ℝ, 0 < Δ ∧ C.ClustersUniformly Δ ∧
      ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧
        ∃ T : Hierarchy C, T.Properties (p ∘ q) ∧ T.PhasesAgree ∧ T.EuclideanVectors

/-- **The terminal from transfer and clustering with vectors**, with no universal statement about hierarchies. -/
theorem jointExistenceWithGap_of_vectors (hL : TransferInput) (hP : ClusteringInputWithVectors) :
    JointExistenceWithGap := by
  intro g hg
  obtain ⟨C, hreg, Δ, hΔ, hcl, horders⟩ := hP g hg
  refine ⟨C, hreg, fun p hp => ?_⟩
  obtain ⟨q, hq, T, hT, hph, hE⟩ := horders p hp
  have hmixed : T.TimeClustersAt none Δ := hL g C T (p ∘ q) hT Δ hΔ hcl
  have hselected : T.TimeClustersAt (some T.selected) Δ := hmixed.of_phasesAgree hph T.selected
  exact ⟨q, hq, T, hT, Δ, Hierarchy.hasMassGap_of_euclideanVectors hT hE hΔ hselected⟩

end YangMills
