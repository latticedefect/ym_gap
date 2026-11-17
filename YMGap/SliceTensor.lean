import Mathlib
import YMGap.KineticDoeblin
import YMGap.TensorContraction

/-!
# The product of the one-link steps over a family of links contracts mean-zero functions (2026-11-16)

The second of the three steps towards `YangMills.LetterFlip.KineticContraction`: the one-link Doeblin contraction of
`YMGap/KineticDoeblin.lean` is carried to a product over any finite family of links by the tensorisation of
`YMGap/TensorContraction.lean`, with the same constant in every volume.

## What is here

For a finite family `ι` of links, with the product `law` of the Haar probability:

* `measurePreserving_update`, **`integral_resample`**: resampling one link preserves the product measure, so
  `∫ F = ∫ dX ∫ dg F(update X v g)` for continuous `F`.
* `coordStep v β`: the one-link kinetic step acting on the link `v` (at `β = 0`, the average over `v`). It preserves
  continuity (`continuous_coordStep`), has norm at most `linkZ` (`coordStep_sq_le_all`), contracts the functions
  with zero average over `v` by `linkZ − e^{−2β}` (`coordStep_sq_le`), multiplies the functions that do not depend on
  `v` by `linkZ` (`coordStep_of_const`), commutes with the step on any other link (`coordStep_comm`, by Fubini), and
  the average is symmetric (`integral_average_mul`).
* `Fn G ι`: the continuous functions on the family with the `L²` inner product of `law` (a pre-Hilbert space; the
  form is `core`), and the steps as bounded operators on it (`step`, `avg`, `nstep`).
* **`norm_list_nstep_le`**: the hypotheses of `TensorContraction.norm_le_of_average_eq_zero` hold, so the product of
  the normalised steps over any list of links contracts the functions with zero full average by
  `1 − e^{−2β}/linkZ`.
* **`list_step_apply`**, **`prodOp_apply`**: the product of the steps over a list of distinct links is one integral
  against the product of the one-link weights; over all the links it is
  `prodStep β h X = ∫ ∏_p linkWeight β (X_p⁻¹ Y_p) h(Y) dY`.
* **`norm_prodOp_le`**: for `β ≥ 0` and `h` of mean zero,
  `‖P h‖ ≤ linkZ^{#ι} (1 − e^{−2β}/linkZ) ‖h‖`, in every volume.
* `integral_prodOp`: `∫ P h = linkZ^{#ι} ∫ h`.

## What is not here

The temporal gauge field: the identification of the gauge-averaged product with `PlaquetteLetter.kin` is in
`YMGap/KineticSlice.lean`. The constant is the Doeblin one, not the largest nontrivial letter.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.SliceTensor

open MeasureTheory YM Function
open YangMills.LatticeLetter YangMills.LetterCoupling YangMills.KineticDoeblin

variable (G : Gauge)

/-! ## The product measure and resampling one link -/

/-- The product of the Haar probability over a finite family of links. -/
def law (ι : Type*) [Fintype ι] : Measure (ι → G.El) := Measure.pi fun _ : ι => G.probHaar

instance (ι : Type*) [Fintype ι] : IsProbabilityMeasure (law G ι) := by
  unfold law
  infer_instance

/-- A continuous function on a compact space is integrable against a finite measure. -/
lemma integrable_compact {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] {f : X → ℝ} (hf : Continuous f) :
    Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- An integral over a compact space of a jointly continuous function is continuous in the parameter. -/
lemma continuous_integral_param {P Y : Type*} [TopologicalSpace P] [FirstCountableTopology P]
    [LocallyCompactSpace P] [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ] {Φ : P × Y → ℝ} (hΦ : Continuous Φ) :
    Continuous fun x => ∫ y, Φ (x, y) ∂μ := by
  have h := continuous_parametric_integral_of_continuous (μ := μ) (f := fun x y => Φ (x, y)) hΦ
    isCompact_univ
  simpa [Measure.restrict_univ] using h

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Resampling a link preserves the product measure.** -/
theorem measurePreserving_update (v : ι) :
    MeasurePreserving (fun p : (ι → G.El) × G.El => update p.1 v p.2)
      ((law G ι).prod G.probHaar) (law G ι) := by
  refine ⟨measurable_update', ?_⟩
  unfold law
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply measurable_update' (MeasurableSet.univ_pi hs)]
  have hpre : (fun p : (ι → G.El) × G.El => update p.1 v p.2) ⁻¹' Set.univ.pi s =
      (Set.univ.pi (update s v Set.univ)) ×ˢ (s v) := by
    ext ⟨X, g⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun i => ?_, ?_⟩
      · by_cases hi : i = v
        · subst hi
          simp
        · have h1 := h i
          rw [update_of_ne hi] at h1 ⊢
          exact h1
      · have h1 := h v
        simpa using h1
    · rintro ⟨h1, h2⟩ i
      by_cases hi : i = v
      · subst hi
        simpa using h2
      · have h3 := h1 i
        rw [update_of_ne hi] at h3 ⊢
        exact h3
  rw [hpre, Measure.prod_prod, Measure.pi_pi]
  have hupd : ∀ i, G.probHaar (update s v Set.univ i) = update (fun i => G.probHaar (s i)) v 1 i := by
    intro i
    by_cases hi : i = v
    · subst hi
      simp
    · simp [update_of_ne hi]
  simp_rw [hupd]
  rw [Finset.prod_update_of_mem (Finset.mem_univ v), one_mul, Finset.sdiff_singleton_eq_erase,
    Finset.prod_erase_mul _ _ (Finset.mem_univ v)]

lemma continuous_update_pair (v : ι) :
    Continuous fun p : (ι → G.El) × G.El => update p.1 v p.2 :=
  continuous_fst.update v continuous_snd

/-- **The integral of a continuous function is unchanged by resampling a link.** -/
theorem integral_resample (v : ι) {F : (ι → G.El) → ℝ} (hF : Continuous F) :
    ∫ X, F X ∂(law G ι) = ∫ X, ∫ g, F (update X v g) ∂G.probHaar ∂(law G ι) := by
  have mp := measurePreserving_update G v
  have hc : Continuous fun p : (ι → G.El) × G.El => F (update p.1 v p.2) :=
    hF.comp (continuous_update_pair G v)
  calc ∫ X, F X ∂(law G ι)
      = ∫ X, F X ∂(Measure.map (fun p : (ι → G.El) × G.El => update p.1 v p.2)
          ((law G ι).prod G.probHaar)) := by rw [mp.map_eq]
    _ = ∫ p, F (update p.1 v p.2) ∂((law G ι).prod G.probHaar) :=
        integral_map mp.aemeasurable (by rw [mp.map_eq]; exact hF.aestronglyMeasurable)
    _ = ∫ X, ∫ g, F (update X v g) ∂G.probHaar ∂(law G ι) :=
        integral_prod _ (integrable_compact _ hc)

/-! ## The one-link step on a coordinate -/

/-- **The one-link kinetic step on the link `v`** of a family (not normalised). At `β = 0` it is the average over
that link. -/
def coordStep (v : ι) (β : ℝ) (h : (ι → G.El) → ℝ) (X : ι → G.El) : ℝ :=
  ∫ g, linkWeight G β ((X v)⁻¹ * g) * h (update X v g) ∂G.probHaar

lemma coordStep_update (v : ι) (β : ℝ) (h : (ι → G.El) → ℝ) (X : ι → G.El) (x : G.El) :
    coordStep G v β h (update X v x) = linkStep G β (fun g => h (update X v g)) x := by
  unfold coordStep linkStep
  simp only [update_self, update_idem]

lemma coordStep_zero_apply (v : ι) (h : (ι → G.El) → ℝ) (X : ι → G.El) :
    coordStep G v 0 h X = ∫ g, h (update X v g) ∂G.probHaar := by
  simp [coordStep]

/-- The average over a link does not depend on that link. -/
lemma coordStep_zero_update (v : ι) (h : (ι → G.El) → ℝ) (X : ι → G.El) (x : G.El) :
    coordStep G v 0 h (update X v x) = coordStep G v 0 h X := by
  simp [coordStep_zero_apply, update_idem]

lemma continuous_fiber (v : ι) {h : (ι → G.El) → ℝ} (hh : Continuous h) (X : ι → G.El) :
    Continuous fun g : G.El => h (update X v g) :=
  hh.comp (continuous_const.update v continuous_id)

lemma continuous_kernel_pair (v : ι) (β : ℝ) {h : (ι → G.El) → ℝ} (hh : Continuous h) :
    Continuous fun p : (ι → G.El) × G.El => linkWeight G β ((p.1 v)⁻¹ * p.2) * h (update p.1 v p.2) := by
  have h1 : Continuous fun p : (ι → G.El) × G.El => (p.1 v)⁻¹ * p.2 := by fun_prop
  have h2 : Continuous fun p : (ι → G.El) × G.El => linkWeight G β ((p.1 v)⁻¹ * p.2) :=
    Continuous.comp (g := linkWeight G β) (f := fun p : (ι → G.El) × G.El => (p.1 v)⁻¹ * p.2)
      (continuous_linkWeight G β) h1
  exact h2.mul (hh.comp (continuous_update_pair G v))

lemma continuous_kernel_fiber (v : ι) (β : ℝ) {h : (ι → G.El) → ℝ} (hh : Continuous h) (X : ι → G.El) :
    Continuous fun g : G.El => linkWeight G β ((X v)⁻¹ * g) * h (update X v g) :=
  (continuous_left G β (X v)).mul (continuous_fiber G v hh X)

/-- The step of a continuous function is continuous. -/
lemma continuous_coordStep (v : ι) (β : ℝ) {h : (ι → G.El) → ℝ} (hh : Continuous h) :
    Continuous (coordStep G v β h) :=
  continuous_integral_param G.probHaar (continuous_kernel_pair G v β hh)

lemma coordStep_add (v : ι) (β : ℝ) {h k : (ι → G.El) → ℝ} (hh : Continuous h) (hk : Continuous k)
    (X : ι → G.El) :
    coordStep G v β (fun X => h X + k X) X = coordStep G v β h X + coordStep G v β k X := by
  unfold coordStep
  rw [← integral_add (integrable_of_continuous G (continuous_kernel_fiber G v β hh X))
    (integrable_of_continuous G (continuous_kernel_fiber G v β hk X))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  show linkWeight G β ((X v)⁻¹ * g) * (h (update X v g) + k (update X v g)) = _
  ring

lemma coordStep_smul (v : ι) (β c : ℝ) (h : (ι → G.El) → ℝ) (X : ι → G.El) :
    coordStep G v β (fun X => c * h X) X = c * coordStep G v β h X := by
  unfold coordStep
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  show linkWeight G β ((X v)⁻¹ * g) * (c * h (update X v g)) = _
  ring

/-- On a function that does not depend on the link, the step multiplies by `linkZ`. -/
lemma coordStep_of_const (v : ι) (β : ℝ) {h : (ι → G.El) → ℝ} {X : ι → G.El}
    (hc : ∀ g, h (update X v g) = h X) : coordStep G v β h X = linkZ G β * h X := by
  unfold coordStep
  simp_rw [hc]
  rw [integral_mul_const, integral_linkWeight_left]

/-- A one-link bound on every fibre gives the bound on the family. -/
lemma coordStep_sq_le_of (v : ι) (β : ℝ) {h : (ι → G.El) → ℝ} (hh : Continuous h) {C : ℝ}
    (hC : ∀ X : ι → G.El, ∫ x, linkStep G β (fun g => h (update X v g)) x ^ 2 ∂G.probHaar ≤
      C * ∫ g, h (update X v g) ^ 2 ∂G.probHaar) :
    ∫ X, coordStep G v β h X ^ 2 ∂(law G ι) ≤ C * ∫ X, h X ^ 2 ∂(law G ι) := by
  have hT := continuous_coordStep G v β hh
  have c1 : Continuous fun p : (ι → G.El) × G.El => coordStep G v β h (update p.1 v p.2) ^ 2 :=
    (hT.comp (continuous_update_pair G v)).pow 2
  have c2 : Continuous fun p : (ι → G.El) × G.El => h (update p.1 v p.2) ^ 2 :=
    (hh.comp (continuous_update_pair G v)).pow 2
  have hT2 : Continuous fun X => coordStep G v β h X ^ 2 := hT.pow 2
  have hh2 : Continuous fun X => h X ^ 2 := hh.pow 2
  rw [integral_resample G v hT2, integral_resample G v hh2, ← integral_const_mul]
  refine integral_mono (integrable_compact _ (continuous_integral_param G.probHaar c1))
    ((integrable_compact _ (continuous_integral_param G.probHaar c2)).const_mul C) fun X => ?_
  simp only [coordStep_update]
  exact hC X

/-- **The step has norm at most `linkZ`.** -/
theorem coordStep_sq_le_all (v : ι) (β : ℝ) {h : (ι → G.El) → ℝ} (hh : Continuous h) :
    ∫ X, coordStep G v β h X ^ 2 ∂(law G ι) ≤ linkZ G β ^ 2 * ∫ X, h X ^ 2 ∂(law G ι) :=
  coordStep_sq_le_of G v β hh fun X => linkStep_sq_le_all G β (continuous_fiber G v hh X)

/-- **Doeblin on a coordinate.** If the average of `h` over the link `v` vanishes, the step on `v` contracts it by
`linkZ − e^{−2β}`. -/
theorem coordStep_sq_le (v : ι) {β : ℝ} (hβ : 0 ≤ β) {h : (ι → G.El) → ℝ} (hh : Continuous h)
    (h0 : ∀ X, coordStep G v 0 h X = 0) :
    ∫ X, coordStep G v β h X ^ 2 ∂(law G ι) ≤
      (linkZ G β - Real.exp (-(2 * β))) ^ 2 * ∫ X, h X ^ 2 ∂(law G ι) :=
  coordStep_sq_le_of G v β hh fun X => linkStep_sq_le G hβ (continuous_fiber G v hh X)
    (by rw [← coordStep_zero_apply]; exact h0 X)

/-- The integral of the one-link step is `linkZ` times the integral. -/
lemma integral_linkStep (β : ℝ) {f : G.El → ℝ} (hf : Continuous f) :
    ∫ x, linkStep G β f x ∂G.probHaar = linkZ G β * ∫ g, f g ∂G.probHaar := by
  have hc : Continuous fun p : G.El × G.El => linkWeight G β (p.1⁻¹ * p.2) * f p.2 :=
    (continuous_pair G β).mul (hf.comp continuous_snd)
  have hi := integrable_two G hc
  unfold linkStep
  rw [integral_integral_swap hi, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  show ∫ x, linkWeight G β (x⁻¹ * g) * f g ∂G.probHaar = linkZ G β * f g
  rw [integral_mul_const, integral_linkWeight_right]

/-- The average over a link of the step on the same link is `linkZ` times the average. -/
lemma coordStep_zero_coordStep (v : ι) (β : ℝ) {h : (ι → G.El) → ℝ} (hh : Continuous h)
    (X : ι → G.El) :
    coordStep G v 0 (coordStep G v β h) X = linkZ G β * coordStep G v 0 h X := by
  rw [coordStep_zero_apply, coordStep_zero_apply]
  simp only [coordStep_update]
  exact integral_linkStep G β (continuous_fiber G v hh X)

/-- **The steps on two different links commute.** -/
lemma coordStep_comm {v w : ι} (hvw : v ≠ w) (β β' : ℝ) {h : (ι → G.El) → ℝ} (hh : Continuous h)
    (X : ι → G.El) :
    coordStep G v β (coordStep G w β' h) X = coordStep G w β' (coordStep G v β h) X := by
  have hΦ : Continuous fun p : G.El × G.El => linkWeight G β ((X v)⁻¹ * p.1) *
      (linkWeight G β' ((X w)⁻¹ * p.2) * h (update (update X v p.1) w p.2)) := by
    have h1 : Continuous fun p : G.El × G.El => linkWeight G β ((X v)⁻¹ * p.1) :=
      (continuous_left G β (X v)).comp continuous_fst
    have h2 : Continuous fun p : G.El × G.El => linkWeight G β' ((X w)⁻¹ * p.2) :=
      (continuous_left G β' (X w)).comp continuous_snd
    have hu1 : Continuous fun p : G.El × G.El => update X v p.1 :=
      Continuous.update (f := fun _ : G.El × G.El => X) continuous_const v continuous_fst
    have hu2 : Continuous fun p : G.El × G.El => update (update X v p.1) w p.2 :=
      Continuous.update (f := fun p : G.El × G.El => update X v p.1) hu1 w continuous_snd
    have h3 : Continuous fun p : G.El × G.El => h (update (update X v p.1) w p.2) := hh.comp hu2
    exact h1.mul (h2.mul h3)
  have hi := integrable_two G hΦ
  have eL : coordStep G v β (coordStep G w β' h) X = ∫ g, ∫ g', linkWeight G β ((X v)⁻¹ * g) *
      (linkWeight G β' ((X w)⁻¹ * g') * h (update (update X v g) w g')) ∂G.probHaar ∂G.probHaar := by
    unfold coordStep
    refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    show linkWeight G β ((X v)⁻¹ * g) * ∫ g', linkWeight G β' ((update X v g w)⁻¹ * g') *
      h (update (update X v g) w g') ∂G.probHaar = ∫ g', linkWeight G β ((X v)⁻¹ * g) *
      (linkWeight G β' ((X w)⁻¹ * g') * h (update (update X v g) w g')) ∂G.probHaar
    rw [update_of_ne hvw.symm, integral_const_mul]
  have eR : coordStep G w β' (coordStep G v β h) X = ∫ g', ∫ g, linkWeight G β ((X v)⁻¹ * g) *
      (linkWeight G β' ((X w)⁻¹ * g') * h (update (update X v g) w g')) ∂G.probHaar ∂G.probHaar := by
    unfold coordStep
    refine integral_congr_ae (Filter.Eventually.of_forall fun g' => ?_)
    show linkWeight G β' ((X w)⁻¹ * g') * ∫ g, linkWeight G β ((update X w g' v)⁻¹ * g) *
      h (update (update X w g') v g) ∂G.probHaar = ∫ g, linkWeight G β ((X v)⁻¹ * g) *
      (linkWeight G β' ((X w)⁻¹ * g') * h (update (update X v g) w g')) ∂G.probHaar
    rw [update_of_ne hvw, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    show linkWeight G β' ((X w)⁻¹ * g') * (linkWeight G β ((X v)⁻¹ * g) *
      h (update (update X w g') v g)) = linkWeight G β ((X v)⁻¹ * g) *
      (linkWeight G β' ((X w)⁻¹ * g') * h (update (update X v g) w g'))
    rw [update_comm hvw.symm]
    ring
  rw [eL, eR]
  exact integral_integral_swap hi

/-- **The average over a link is symmetric**: `∫ (E h) f = ∫ (E h)(E f)`. -/
lemma integral_average_mul (v : ι) {h f : (ι → G.El) → ℝ} (hh : Continuous h) (hf : Continuous f) :
    ∫ X, coordStep G v 0 h X * f X ∂(law G ι) =
      ∫ X, coordStep G v 0 h X * coordStep G v 0 f X ∂(law G ι) := by
  have hc : Continuous fun X => coordStep G v 0 h X * f X := (continuous_coordStep G v 0 hh).mul hf
  rw [integral_resample G v hc]
  refine integral_congr_ae (Filter.Eventually.of_forall fun X => ?_)
  show ∫ g, coordStep G v 0 h (update X v g) * f (update X v g) ∂G.probHaar = _
  simp_rw [coordStep_zero_update]
  rw [integral_const_mul, ← coordStep_zero_apply]

/-! ## Continuous functions with the `L²` form -/

/-- Continuous real functions on a family of links, carrying the `L²` inner product of the product measure (not the
supremum norm). -/
def Fn (ι : Type*) : Type _ := C(ι → G.El, ℝ)

instance (ι : Type*) : AddCommGroup (Fn G ι) := inferInstanceAs (AddCommGroup C(ι → G.El, ℝ))
instance (ι : Type*) : Module ℝ (Fn G ι) := inferInstanceAs (Module ℝ C(ι → G.El, ℝ))
instance (ι : Type*) : FunLike (Fn G ι) (ι → G.El) ℝ :=
  inferInstanceAs (FunLike C(ι → G.El, ℝ) (ι → G.El) ℝ)

/-- A continuous function as an element of the space. -/
def Fn.mk {ι : Type*} (f : (ι → G.El) → ℝ) (hf : Continuous f) : Fn G ι := (⟨f, hf⟩ : C(ι → G.El, ℝ))

lemma Fn.continuous {ι : Type*} (f : Fn G ι) : Continuous (f : (ι → G.El) → ℝ) :=
  ContinuousMap.continuous (f : C(ι → G.El, ℝ))

@[simp] lemma Fn.mk_apply {ι : Type*} (f : (ι → G.El) → ℝ) (hf : Continuous f) (X : ι → G.El) :
    Fn.mk G f hf X = f X := rfl

lemma Fn.add_apply {ι : Type*} (f g : Fn G ι) (X : ι → G.El) : (f + g) X = f X + g X := rfl

lemma Fn.smul_apply {ι : Type*} (c : ℝ) (f : Fn G ι) (X : ι → G.El) : (c • f) X = c * f X := rfl

lemma Fn.zero_apply {ι : Type*} (X : ι → G.El) : (0 : Fn G ι) X = 0 := rfl

lemma Fn.ext {ι : Type*} {f g : Fn G ι} (h : ∀ X, f X = g X) : f = g := DFunLike.ext f g h

/-- The `L²` form on continuous functions. -/
@[reducible] def core : PreInnerProductSpace.Core ℝ (Fn G ι) where
  inner f g := ∫ X, f X * g X ∂(law G ι)
  conj_inner_symm f g := by
    show (starRingEnd ℝ) (∫ X, g X * f X ∂(law G ι)) = ∫ X, f X * g X ∂(law G ι)
    rw [conj_trivial]
    exact integral_congr_ae (Filter.Eventually.of_forall fun X => mul_comm _ _)
  re_inner_nonneg f := by
    show 0 ≤ RCLike.re (∫ X, f X * f X ∂(law G ι))
    simp only [RCLike.re_to_real]
    exact integral_nonneg fun X => mul_self_nonneg _
  add_left f g k := by
    show ∫ X, (f + g) X * k X ∂(law G ι) =
      ∫ X, f X * k X ∂(law G ι) + ∫ X, g X * k X ∂(law G ι)
    have c1 : Continuous fun X => f X * k X := (Fn.continuous G f).mul (Fn.continuous G k)
    have c2 : Continuous fun X => g X * k X := (Fn.continuous G g).mul (Fn.continuous G k)
    have i1 : Integrable (fun X => f X * k X) (law G ι) := integrable_compact _ c1
    have i2 : Integrable (fun X => g X * k X) (law G ι) := integrable_compact _ c2
    rw [← integral_add i1 i2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun X => ?_)
    show (f X + g X) * k X = f X * k X + g X * k X
    ring
  smul_left f g r := by
    show ∫ X, (r • f) X * g X ∂(law G ι) = (starRingEnd ℝ) r * ∫ X, f X * g X ∂(law G ι)
    rw [conj_trivial, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun X => ?_)
    show r * f X * g X = r * (f X * g X)
    ring

instance : SeminormedAddCommGroup (Fn G ι) :=
  @InnerProductSpace.Core.toSeminormedAddCommGroup ℝ (Fn G ι) _ _ _ (core G)

instance : InnerProductSpace ℝ (Fn G ι) := InnerProductSpace.ofCore (core G)

lemma inner_def (f g : Fn G ι) : inner ℝ f g = ∫ X, f X * g X ∂(law G ι) := rfl

lemma norm_sq_eq (f : Fn G ι) : ‖f‖ ^ 2 = ∫ X, f X ^ 2 ∂(law G ι) := by
  rw [← real_inner_self_eq_norm_sq, inner_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun X => (sq (f X)).symm)

/-- A bound on the integrals of squares is a bound on the norms. -/
lemma norm_le_of_sq_le (f g : Fn G ι) {C : ℝ} (hC : 0 ≤ C)
    (h : ∫ X, f X ^ 2 ∂(law G ι) ≤ C ^ 2 * ∫ X, g X ^ 2 ∂(law G ι)) : ‖f‖ ≤ C * ‖g‖ := by
  refine le_of_sq_le_sq ?_ (mul_nonneg hC (norm_nonneg _))
  rw [mul_pow, norm_sq_eq, norm_sq_eq]
  exact h

/-! ## The steps as operators -/

lemma linkZ_nonneg (β : ℝ) : 0 ≤ linkZ G β := integral_nonneg fun g => (linkWeight_pos G β g).le

/-- The step on the link `v` as a linear map of continuous functions. -/
def stepLin (v : ι) (β : ℝ) : Fn G ι →ₗ[ℝ] Fn G ι where
  toFun f := Fn.mk G (coordStep G v β f) (continuous_coordStep G v β (Fn.continuous G f))
  map_add' f g := Fn.ext G fun X => coordStep_add G v β (Fn.continuous G f) (Fn.continuous G g) X
  map_smul' c f := Fn.ext G fun X => coordStep_smul G v β c f X

lemma norm_stepLin_le (v : ι) (β : ℝ) (f : Fn G ι) : ‖stepLin G v β f‖ ≤ linkZ G β * ‖f‖ :=
  norm_le_of_sq_le G _ _ (linkZ_nonneg G β) (coordStep_sq_le_all G v β (Fn.continuous G f))

/-- **The step on the link `v`** as a bounded operator on the `L²` space. -/
def step (v : ι) (β : ℝ) : Fn G ι →L[ℝ] Fn G ι :=
  (stepLin G v β).mkContinuous (linkZ G β) (norm_stepLin_le G v β)

@[simp] lemma step_apply (v : ι) (β : ℝ) (f : Fn G ι) (X : ι → G.El) :
    step G v β f X = coordStep G v β f X := rfl

lemma norm_step_le (v : ι) (β : ℝ) (f : Fn G ι) : ‖step G v β f‖ ≤ linkZ G β * ‖f‖ :=
  norm_stepLin_le G v β f

/-- The average over the link `v`. -/
abbrev avg (v : ι) : Fn G ι →L[ℝ] Fn G ι := step G v 0

/-- The normalised step on the link `v`. -/
def nstep (v : ι) (β : ℝ) : Fn G ι →L[ℝ] Fn G ι := (linkZ G β)⁻¹ • step G v β

lemma nstep_apply (v : ι) (β : ℝ) (f : Fn G ι) (X : ι → G.El) :
    nstep G v β f X = (linkZ G β)⁻¹ * coordStep G v β f X := rfl

lemma avg_update (v : ι) (f : Fn G ι) (X : ι → G.El) (x : G.El) :
    avg G v f (update X v x) = avg G v f X := coordStep_zero_update G v f X x

lemma step_avg (v : ι) (β : ℝ) (f : Fn G ι) (X : ι → G.El) :
    step G v β (avg G v f) X = linkZ G β * avg G v f X :=
  coordStep_of_const G v β fun g => avg_update G v f X g

lemma avg_idem (v : ι) (f : Fn G ι) : avg G v (avg G v f) = avg G v f := by
  refine Fn.ext G fun X => ?_
  rw [step_avg, linkZ_zero, one_mul]

lemma avg_sa (v : ι) (f g : Fn G ι) : inner ℝ (avg G v f) g = inner ℝ f (avg G v g) := by
  have h1 : inner ℝ (avg G v f) g = ∫ X, avg G v f X * avg G v g X ∂(law G ι) :=
    integral_average_mul G v (Fn.continuous G f) (Fn.continuous G g)
  have h2 : inner ℝ (avg G v g) f = ∫ X, avg G v g X * avg G v f X ∂(law G ι) :=
    integral_average_mul G v (Fn.continuous G g) (Fn.continuous G f)
  rw [h1, ← real_inner_comm, h2]
  exact integral_congr_ae (Filter.Eventually.of_forall fun X => mul_comm _ _)

lemma step_comm {v w : ι} (hvw : v ≠ w) (β β' : ℝ) (f : Fn G ι) :
    step G v β (step G w β' f) = step G w β' (step G v β f) :=
  Fn.ext G fun X => coordStep_comm G hvw β β' (Fn.continuous G f) X

lemma avg_step (v : ι) (β : ℝ) (f : Fn G ι) : avg G v (step G v β f) = linkZ G β • avg G v f :=
  Fn.ext G fun X => coordStep_zero_coordStep G v β (Fn.continuous G f) X

lemma step_avg' (v : ι) (β : ℝ) (f : Fn G ι) : step G v β (avg G v f) = linkZ G β • avg G v f :=
  Fn.ext G fun X => step_avg G v β f X

/-- **The product of the normalised steps over any list of links contracts** the functions whose full average over
the list vanishes, by the one-link constant `1 − e^{−2β}/linkZ`. -/
theorem norm_list_nstep_le {β : ℝ} (hβ : 0 ≤ β) (l : List ι) (h : Fn G ι)
    (h0 : (l.map (avg G)).prod h = 0) :
    ‖(l.map fun v => nstep G v β).prod h‖ ≤ (1 - Real.exp (-(2 * β)) / linkZ G β) * ‖h‖ := by
  have hZ := linkZ_pos G hβ
  have hZ0 : linkZ G β ≠ 0 := hZ.ne'
  have hℓ : 0 ≤ 1 - Real.exp (-(2 * β)) / linkZ G β := by
    rw [sub_nonneg, div_le_one hZ]
    exact exp_le_linkZ G hβ
  refine YangMills.TensorContraction.norm_le_of_average_eq_zero (fun v => nstep G v β) (avg G) _ hℓ
    (avg_idem G) (avg_sa G) ?_ ?_ ?_ ?_ ?_ ?_ l h h0
  · -- averages commute
    intro v w
    by_cases hvw : v = w
    · subst hvw
      exact Commute.refl _
    · exact ContinuousLinearMap.ext fun f => step_comm G hvw 0 0 f
  · -- a step commutes with an average
    intro v w
    refine ContinuousLinearMap.ext fun f => ?_
    show nstep G v β (avg G w f) = avg G w (nstep G v β f)
    unfold nstep
    rw [smul_apply, smul_apply, map_smul]
    by_cases hvw : v = w
    · subst hvw
      rw [step_avg', avg_step]
    · rw [step_comm G hvw β 0 f]
  · -- steps commute
    intro v w
    by_cases hvw : v = w
    · subst hvw
      exact Commute.refl _
    · refine ContinuousLinearMap.ext fun f => ?_
      show nstep G v β (nstep G w β f) = nstep G w β (nstep G v β f)
      unfold nstep
      simp only [smul_apply, map_smul]
      rw [step_comm G hvw β β f]
  · -- a step is a contraction
    intro v f
    unfold nstep
    rw [smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hZ)]
    have h1 := norm_step_le G v β f
    calc (linkZ G β)⁻¹ * ‖step G v β f‖ ≤ (linkZ G β)⁻¹ * (linkZ G β * ‖f‖) :=
          mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hZ).le
      _ = ‖f‖ := by field_simp
  · -- a step fixes what does not depend on its link
    intro v f
    unfold nstep
    rw [smul_apply, step_avg', smul_smul, inv_mul_cancel₀ hZ0, one_smul]
  · -- Doeblin
    intro v f hf
    have h0' : ∀ X, coordStep G v 0 f X = 0 := fun X => by
      have := DFunLike.congr_fun hf X
      exact this
    have h1 : ‖step G v β f‖ ≤ (linkZ G β - Real.exp (-(2 * β))) * ‖f‖ :=
      norm_le_of_sq_le G _ _ (sub_nonneg.mpr (exp_le_linkZ G hβ))
        (coordStep_sq_le G v hβ (Fn.continuous G f) h0')
    unfold nstep
    rw [smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hZ)]
    calc (linkZ G β)⁻¹ * ‖step G v β f‖
        ≤ (linkZ G β)⁻¹ * ((linkZ G β - Real.exp (-(2 * β))) * ‖f‖) :=
          mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hZ).le
      _ = (1 - Real.exp (-(2 * β)) / linkZ G β) * ‖f‖ := by field_simp

/-! ## The product over a list of links as one integral -/

/-- Take the links of the list from `Y` and the others from `X`. -/
def merge (l : List ι) (X Y : ι → G.El) : ι → G.El := fun p => if p ∈ l then Y p else X p

lemma continuous_merge (l : List ι) :
    Continuous fun p : (ι → G.El) × (ι → G.El) => merge G l p.1 p.2 := by
  refine continuous_pi fun i => ?_
  by_cases hi : i ∈ l
  · simp only [merge, hi, if_true]
    fun_prop
  · simp only [merge, hi, if_false]
    fun_prop

lemma continuous_merge_right (l : List ι) (X : ι → G.El) : Continuous fun Y => merge G l X Y :=
  Continuous.comp (g := fun p : (ι → G.El) × (ι → G.El) => merge G l p.1 p.2)
    (f := fun Y : ι → G.El => (X, Y)) (continuous_merge G l) (by fun_prop)

/-- The product of the one-link weights over the links of a list. -/
def listWeight (β : ℝ) (l : List ι) (X Y : ι → G.El) : ℝ :=
  (l.map fun p => linkWeight G β ((X p)⁻¹ * Y p)).prod

lemma continuous_listWeight (β : ℝ) (l : List ι) :
    Continuous fun p : (ι → G.El) × (ι → G.El) => listWeight G β l p.1 p.2 := by
  unfold listWeight
  refine continuous_list_prod l fun i _ => ?_
  have h1 : Continuous fun p : (ι → G.El) × (ι → G.El) => (p.1 i)⁻¹ * p.2 i := by fun_prop
  exact Continuous.comp (g := linkWeight G β)
    (f := fun p : (ι → G.El) × (ι → G.El) => (p.1 i)⁻¹ * p.2 i) (continuous_linkWeight G β) h1

lemma continuous_listWeight_right (β : ℝ) (l : List ι) (X : ι → G.El) :
    Continuous fun Y => listWeight G β l X Y :=
  Continuous.comp (g := fun p : (ι → G.El) × (ι → G.El) => listWeight G β l p.1 p.2)
    (f := fun Y : ι → G.El => (X, Y)) (continuous_listWeight G β l) (by fun_prop)

lemma listWeight_cons (β : ℝ) (v : ι) (l : List ι) (X Y : ι → G.El) :
    listWeight G β (v :: l) X Y = linkWeight G β ((X v)⁻¹ * Y v) * listWeight G β l X Y := by
  simp [listWeight]

lemma listWeight_update_left (β : ℝ) {v : ι} {l : List ι} (hv : v ∉ l) (X Y : ι → G.El) (g : G.El) :
    listWeight G β l (update X v g) Y = listWeight G β l X Y := by
  unfold listWeight
  congr 1
  refine List.map_congr_left fun p hp => ?_
  rw [update_of_ne (ne_of_mem_of_not_mem hp hv)]

lemma listWeight_update_right (β : ℝ) {v : ι} {l : List ι} (hv : v ∉ l) (X Y : ι → G.El) (g : G.El) :
    listWeight G β l X (update Y v g) = listWeight G β l X Y := by
  unfold listWeight
  congr 1
  refine List.map_congr_left fun p hp => ?_
  rw [update_of_ne (ne_of_mem_of_not_mem hp hv)]

lemma merge_cons_update {v : ι} {l : List ι} (hv : v ∉ l) (X Y : ι → G.El) (g : G.El) :
    merge G (v :: l) X (update Y v g) = merge G l (update X v g) Y := by
  funext p
  by_cases hp : p = v
  · subst hp
    simp [merge, hv]
  · simp [merge, hp]

/-- **The product of the steps over a list of distinct links is one integral**: the links of the list are
integrated against the product of the one-link weights, the others are kept. -/
theorem list_step_apply (β : ℝ) (l : List ι) (hl : l.Nodup) (f : Fn G ι) (X : ι → G.El) :
    (l.map fun v => step G v β).prod f X =
      ∫ Y, listWeight G β l X Y * f (merge G l X Y) ∂(law G ι) := by
  induction l generalizing X with
  | nil =>
    have hm : ∀ Y : ι → G.El, merge G [] X Y = X := fun Y => by
      funext p
      simp [merge]
    simp only [List.map_nil, List.prod_nil, listWeight, hm, one_mul, integral_const]
    simp
  | cons v l ih =>
    have hv : v ∉ l := (List.nodup_cons.mp hl).1
    have hl' : l.Nodup := (List.nodup_cons.mp hl).2
    rw [List.map_cons, List.prod_cons]
    show coordStep G v β (fun Z => (l.map fun v => step G v β).prod f Z) X = _
    have hΨ : Continuous fun p : G.El × (ι → G.El) => linkWeight G β ((X v)⁻¹ * p.1) *
        (listWeight G β l X p.2 * f (merge G l (update X v p.1) p.2)) := by
      have h1 : Continuous fun p : G.El × (ι → G.El) => linkWeight G β ((X v)⁻¹ * p.1) :=
        (continuous_left G β (X v)).comp continuous_fst
      have h2 : Continuous fun p : G.El × (ι → G.El) => listWeight G β l X p.2 :=
        (continuous_listWeight_right G β l X).comp continuous_snd
      have hu : Continuous fun p : G.El × (ι → G.El) => update X v p.1 :=
        Continuous.update (f := fun _ : G.El × (ι → G.El) => X) continuous_const v continuous_fst
      have h3 : Continuous fun p : G.El × (ι → G.El) => merge G l (update X v p.1) p.2 :=
        Continuous.comp (g := fun q : (ι → G.El) × (ι → G.El) => merge G l q.1 q.2)
          (f := fun p : G.El × (ι → G.El) => (update X v p.1, p.2)) (continuous_merge G l)
          (hu.prodMk continuous_snd)
      exact h1.mul (h2.mul ((Fn.continuous G f).comp h3))
    have eL : coordStep G v β (fun Z => (l.map fun v => step G v β).prod f Z) X =
        ∫ g, ∫ Y, linkWeight G β ((X v)⁻¹ * g) *
          (listWeight G β l X Y * f (merge G l (update X v g) Y)) ∂(law G ι) ∂G.probHaar := by
      unfold coordStep
      refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
      show linkWeight G β ((X v)⁻¹ * g) * (l.map fun v => step G v β).prod f (update X v g) =
        ∫ Y, linkWeight G β ((X v)⁻¹ * g) *
          (listWeight G β l X Y * f (merge G l (update X v g) Y)) ∂(law G ι)
      rw [ih hl' (update X v g), integral_const_mul]
      simp_rw [listWeight_update_left G β hv]
    have hcR : Continuous fun Y => listWeight G β (v :: l) X Y * f (merge G (v :: l) X Y) :=
      (continuous_listWeight_right G β (v :: l) X).mul
        ((Fn.continuous G f).comp (continuous_merge_right G (v :: l) X))
    have eR : ∫ Y, listWeight G β (v :: l) X Y * f (merge G (v :: l) X Y) ∂(law G ι) =
        ∫ Y, ∫ g, linkWeight G β ((X v)⁻¹ * g) *
          (listWeight G β l X Y * f (merge G l (update X v g) Y)) ∂G.probHaar ∂(law G ι) := by
      rw [integral_resample G v hcR]
      refine integral_congr_ae (Filter.Eventually.of_forall fun Y => ?_)
      refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
      show listWeight G β (v :: l) X (update Y v g) * f (merge G (v :: l) X (update Y v g)) =
        linkWeight G β ((X v)⁻¹ * g) * (listWeight G β l X Y * f (merge G l (update X v g) Y))
      rw [listWeight_cons, update_self, listWeight_update_right G β hv, merge_cons_update G hv]
      ring
    rw [eL, eR]
    exact integral_integral_swap (integrable_compact _ hΨ)

/-- The product over all the links of the one-link weights, integrated against a function. -/
def prodStep (β : ℝ) (h : (ι → G.El) → ℝ) (X : ι → G.El) : ℝ :=
  ∫ Y, (∏ p, linkWeight G β ((X p)⁻¹ * Y p)) * h Y ∂(law G ι)

/-- The product of the steps over all the links, as an operator. -/
def prodOp (β : ℝ) : Fn G ι →L[ℝ] Fn G ι :=
  ((Finset.univ : Finset ι).toList.map fun v => step G v β).prod

/-- **The product of the steps over all the links is the integral against the product weight.** -/
theorem prodOp_apply (β : ℝ) (f : Fn G ι) (X : ι → G.El) : prodOp G β f X = prodStep G β f X := by
  unfold prodOp prodStep
  rw [list_step_apply G β _ (Finset.nodup_toList _)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun Y => ?_)
  have hm : merge G (Finset.univ : Finset ι).toList X Y = Y := by
    funext p
    simp [merge]
  show listWeight G β (Finset.univ : Finset ι).toList X Y *
    f (merge G (Finset.univ : Finset ι).toList X Y) = (∏ p, linkWeight G β ((X p)⁻¹ * Y p)) * f Y
  rw [hm]
  unfold listWeight
  rw [Finset.prod_map_toList]

lemma list_nstep (β : ℝ) (l : List ι) (f : Fn G ι) :
    (l.map fun v => nstep G v β).prod f =
      ((linkZ G β)⁻¹) ^ l.length • (l.map fun v => step G v β).prod f := by
  induction l with
  | nil => simp
  | cons v l ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, List.length_cons, pow_succ']
    show nstep G v β ((l.map fun v => nstep G v β).prod f) =
      ((linkZ G β)⁻¹ * (linkZ G β)⁻¹ ^ l.length) • step G v β ((l.map fun v => step G v β).prod f)
    rw [ih]
    unfold nstep
    rw [smul_apply, map_smul, smul_smul]

/-- **The product of the steps over all the links contracts mean-zero functions**, by the one-link constant, in
every volume: `‖P h‖ ≤ linkZ^{#links} (1 − e^{−2β}/linkZ) ‖h‖`. -/
theorem norm_prodOp_le {β : ℝ} (hβ : 0 ≤ β) (h : Fn G ι) (h0 : ∫ X, h X ∂(law G ι) = 0) :
    ‖prodOp G β h‖ ≤
      linkZ G β ^ Fintype.card ι * (1 - Real.exp (-(2 * β)) / linkZ G β) * ‖h‖ := by
  have hZ := linkZ_pos G hβ
  have hZN : 0 < linkZ G β ^ Fintype.card ι := pow_pos hZ _
  have hE : ((Finset.univ : Finset ι).toList.map (avg G)).prod h = 0 := by
    refine Fn.ext G fun X => ?_
    have h1 := prodOp_apply G 0 h X
    unfold prodOp prodStep at h1
    rw [h1]
    simp only [linkWeight_zero, Finset.prod_const_one, one_mul]
    exact h0
  have h1 := norm_list_nstep_le G hβ (Finset.univ : Finset ι).toList h hE
  rw [list_nstep, norm_smul, Finset.length_toList, Finset.card_univ, inv_pow,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hZN)] at h1
  have h2 := (inv_mul_le_iff₀ hZN).mp h1
  unfold prodOp
  linarith

/-! ## The integral of the product of the steps -/

/-- The integral of the step on a link is `linkZ` times the integral. -/
lemma integral_coordStep (v : ι) (β : ℝ) {h : (ι → G.El) → ℝ} (hh : Continuous h) :
    ∫ X, coordStep G v β h X ∂(law G ι) = linkZ G β * ∫ X, h X ∂(law G ι) := by
  rw [integral_resample G v (continuous_coordStep G v β hh), integral_resample G v hh,
    ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun X => ?_)
  show ∫ g, coordStep G v β h (update X v g) ∂G.probHaar =
    linkZ G β * ∫ g, h (update X v g) ∂G.probHaar
  simp only [coordStep_update]
  exact integral_linkStep G β (continuous_fiber G v hh X)

lemma integral_list_step (β : ℝ) (l : List ι) (f : Fn G ι) :
    ∫ X, (l.map fun v => step G v β).prod f X ∂(law G ι) =
      linkZ G β ^ l.length * ∫ X, f X ∂(law G ι) := by
  induction l with
  | nil => simp
  | cons v l ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
    show ∫ X, coordStep G v β (fun Z => (l.map fun v => step G v β).prod f Z) X ∂(law G ι) = _
    rw [integral_coordStep G v β (Fn.continuous G ((l.map fun v => step G v β).prod f)), ih, mul_assoc]

/-- **The product of the steps over all the links multiplies the integral by `linkZ^{#links}`.** -/
theorem integral_prodOp (β : ℝ) (f : Fn G ι) :
    ∫ X, prodOp G β f X ∂(law G ι) = linkZ G β ^ Fintype.card ι * ∫ X, f X ∂(law G ι) := by
  unfold prodOp
  rw [integral_list_step, Finset.length_toList, Finset.card_univ]

end YangMills.SliceTensor
