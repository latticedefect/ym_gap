import YMGap.WilsonLaw

/-!
# The submission's lattice law at `β = 0` (2026-11-14)

At `β = 0` the law `wilsonLaw g l 0 haar` is the product of `haar` over the links (`wilsonLaw_zero`). Everything is
then exact. This file proves the two statements that are the `β = 0` forms of a mass gap and of an area law.

## What is here

* `integral_mul_of_disjoint_links`: two observables that depend on disjoint sets of links are uncorrelated. The
  correlation length is zero.
* `HaarMeanZero haar`: the defining representation has mean zero under `haar`, entry by entry.
* `integral_wilsonLoop_pi_eq_zero`: if `haar` has mean zero, a Wilson loop that runs along some link exactly once
  has expectation zero.
* `integral_wilsonLoop_square_eq_zero`: in particular the elementary square, on a lattice of side at least two.

## What is not here

`HaarMeanZero` is a hypothesis. It holds for normalised Haar measure when the defining representation has no
invariant vector, which is not proved here and is not implied by the public `GaugeGroup.IsSimple`. Nothing is proved
for `β ≠ 0`.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills

open MeasureTheory Set
open scoped ENNReal BigOperators ComplexConjugate

variable {g : GaugeGroup} {l : ℕ+}

/-! ## Disjoint regions are independent -/

/-- **At `β = 0`, observables on disjoint sets of links are uncorrelated.** `F` reads only the links in `A`, `G`
only the links outside `A`. -/
theorem integral_mul_of_disjoint_links (haar : Measure g.image) [IsProbabilityMeasure haar]
    (A : Set (Site l × Axis)) [DecidablePred (· ∈ A)]
    (F : ({e : Site l × Axis // e ∈ A} → g.image) → ℂ)
    (G : ({e : Site l × Axis // ¬ e ∈ A} → g.image) → ℂ) :
    ∫ U : Configuration g l, F (fun e => U e.1) * G (fun e => U e.1) ∂wilsonLaw g l 0 haar
      = (∫ U : Configuration g l, F (fun e => U e.1) ∂wilsonLaw g l 0 haar) *
        ∫ U : Configuration g l, G (fun e => U e.1) ∂wilsonLaw g l 0 haar := by
  rw [wilsonLaw_zero]
  have hE := measurePreserving_piEquivPiSubtypeProd (fun _ : Site l × Axis => haar) (· ∈ A)
  have key : ∀ k : (({e : Site l × Axis // e ∈ A} → g.image) ×
      ({e : Site l × Axis // ¬ e ∈ A} → g.image)) → ℂ,
      ∫ U : Configuration g l, k (fun e => U e.1, fun e => U e.1)
          ∂(Measure.pi fun _ : Site l × Axis => haar)
        = ∫ z, k z ∂((Measure.pi fun _ : {e : Site l × Axis // e ∈ A} => haar).prod
            (Measure.pi fun _ : {e : Site l × Axis // ¬ e ∈ A} => haar)) :=
    fun k => hE.integral_comp' k
  rw [key (fun z => F z.1 * G z.2), key (fun z => F z.1), key (fun z => G z.2), integral_prod_mul,
    integral_fun_fst, integral_fun_snd]
  simp

/-! ## Locality of the holonomy -/

lemma holonomy_append (U : Configuration g l) (γ₁ γ₂ : List (Step l)) :
    holonomy U (γ₁ ++ γ₂) = holonomy U γ₁ * holonomy U γ₂ := by
  induction γ₁ with
  | nil => simp [holonomy]
  | cons s γ ih => simp [holonomy, ih, mul_assoc]

lemma Step.transport_congr {U V : Configuration g l} (s : Step l) (h : U s.link = V s.link) :
    s.transport U = s.transport V := by
  unfold Step.transport
  rw [h]

/-- The holonomy reads only the links its steps run along. -/
lemma holonomy_congr {U V : Configuration g l} :
    ∀ γ : List (Step l), (∀ s ∈ γ, U s.link = V s.link) → holonomy U γ = holonomy V γ
  | [], _ => rfl
  | s :: γ, h => by
      simp only [holonomy]
      rw [Step.transport_congr s (h s List.mem_cons_self),
        holonomy_congr γ fun r hr => h r (List.mem_cons_of_mem _ hr)]

/-! ## Mean zero -/

/-- The defining representation has mean zero under `haar`, entry by entry. For normalised Haar measure this says
the representation has no invariant vector. -/
def HaarMeanZero (haar : Measure g.image) : Prop :=
  ∀ j k : Fin (g.n + 1), ∫ u : g.image, u.val.val j k ∂haar = 0

lemma integrable_entry (haar : Measure g.image) [IsFiniteMeasure haar] (j k : Fin (g.n + 1)) :
    Integrable (fun u : g.image => u.val.val j k) haar := by
  have hc : Continuous fun u : g.image => u.val.val j k :=
    (continuous_subtype_val.comp continuous_subtype_val).matrix_elem j k
  exact Integrable.of_bound hc.aestronglyMeasurable 1
    (ae_of_all _ fun u => entry_norm_bound_of_unitary u.val.2 j k)

lemma integrable_inv_entry (haar : Measure g.image) [IsFiniteMeasure haar] (j k : Fin (g.n + 1)) :
    Integrable (fun u : g.image => (u⁻¹).val.val j k) haar := by
  have hc : Continuous fun u : g.image => (u⁻¹).val.val j k :=
    (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_inv)).matrix_elem j k
  exact Integrable.of_bound hc.aestronglyMeasurable 1
    (ae_of_all _ fun u => entry_norm_bound_of_unitary (u⁻¹).val.2 j k)

lemma inv_entry (u : g.image) (j k : Fin (g.n + 1)) :
    (u⁻¹).val.val j k = conj (u.val.val k j) := rfl

/-- A trace `tr (A · φ u · B)` integrates to zero when every entry of `φ` does. -/
lemma integral_trace_mul_mul_eq_zero (haar : Measure g.image)
    (A B : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ)
    (φ : g.image → Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ)
    (hi : ∀ j k, Integrable (fun u => φ u j k) haar) (h0 : ∀ j k, ∫ u, φ u j k ∂haar = 0) :
    ∫ u, (A * φ u * B).trace ∂haar = 0 := by
  have hexp : ∀ u, (A * φ u * B).trace = ∑ i, ∑ k, ∑ j, A i j * φ u j k * B k i := by
    intro u
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul]
  simp_rw [hexp]
  have hterm : ∀ i k j, Integrable (fun u => A i j * φ u j k * B k i) haar :=
    fun i k j => ((hi j k).const_mul (A i j)).mul_const (B k i)
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ =>
    integrable_finsetSum _ fun j _ => hterm i k j]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun j _ => hterm i k j]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [integral_finsetSum _ fun j _ => hterm i k j]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [integral_mul_const, integral_const_mul, h0 j k]
  ring

/-! ## Gluing one link to the rest -/

/-- A configuration from a value on the link `e` and values on the other links. -/
def glue (e : Site l × Axis)
    (z : ({i : Site l × Axis // i = e} → g.image) × ({i : Site l × Axis // ¬ i = e} → g.image)) :
    Configuration g l :=
  fun i => if h : i = e then z.1 ⟨i, h⟩ else z.2 ⟨i, h⟩

lemma glue_split (e : Site l × Axis) (U : Configuration g l) :
    glue e (fun i => U i.1, fun i => U i.1) = U := by
  funext i
  unfold glue
  split_ifs <;> rfl

lemma glue_self (e : Site l × Axis)
    (z : ({i : Site l × Axis // i = e} → g.image) × ({i : Site l × Axis // ¬ i = e} → g.image)) :
    glue e z e = z.1 ⟨e, rfl⟩ := by
  simp [glue]

lemma glue_ne (e : Site l × Axis)
    (z : ({i : Site l × Axis // i = e} → g.image) × ({i : Site l × Axis // ¬ i = e} → g.image))
    {i : Site l × Axis} (h : ¬ i = e) : glue e z i = z.2 ⟨i, h⟩ := by
  simp [glue, h]

lemma measurable_glue (e : Site l × Axis) : Measurable (glue (g := g) e) := by
  refine measurable_pi_iff.mpr fun i => ?_
  by_cases h : i = e
  · have : (fun z => glue (g := g) e z i) = fun z => z.1 ⟨i, h⟩ := by
      funext z; simp [glue, h]
    rw [this]
    exact (measurable_pi_apply _).comp measurable_fst
  · have : (fun z => glue (g := g) e z i) = fun z => z.2 ⟨i, h⟩ := by
      funext z; simp [glue, h]
    rw [this]
    exact (measurable_pi_apply _).comp measurable_snd

lemma coe_mul_mul (A M B : g.image) :
    (A * (M * B)).val.val = A.val.val * M.val.val * B.val.val := by
  rw [Matrix.mul_assoc]
  rfl

/-! ## Loops through a once-used link -/

/-- With the other links fixed, the average over the one link the step `s` runs along vanishes. -/
lemma integral_wilsonLoop_glue_eq_zero (haar : Measure g.image) [IsProbabilityMeasure haar]
    (h0 : HaarMeanZero haar) (γ₁ γ₂ : List (Step l)) (s : Step l)
    (h₁ : ∀ r ∈ γ₁, ¬ r.link = s.link) (h₂ : ∀ r ∈ γ₂, ¬ r.link = s.link)
    (y : {i : Site l × Axis // ¬ i = s.link} → g.image) :
    ∫ u : g.image, wilsonLoop (glue s.link ((fun _ => u), y)) (γ₁ ++ s :: γ₂) ∂haar = 0 := by
  let V : g.image → Configuration g l := fun u => glue s.link ((fun _ => u), y)
  have hVe : ∀ u, V u s.link = u := fun u => glue_self _ _
  have hVne : ∀ u (i : Site l × Axis) (h : ¬ i = s.link), V u i = y ⟨i, h⟩ := fun u i h => glue_ne _ _ h
  have ha : ∀ u, holonomy (V u) γ₁ = holonomy (V 1) γ₁ := fun u =>
    holonomy_congr γ₁ fun r hr => by rw [hVne u _ (h₁ r hr), hVne 1 _ (h₁ r hr)]
  have hb : ∀ u, holonomy (V u) γ₂ = holonomy (V 1) γ₂ := fun u =>
    holonomy_congr γ₂ fun r hr => by rw [hVne u _ (h₂ r hr), hVne 1 _ (h₂ r hr)]
  have hm : ∀ u, s.transport (V u) = if s.forward then u else u⁻¹ := fun u => by
    unfold Step.transport
    rw [hVe]
  have hW : ∀ u, wilsonLoop (V u) (γ₁ ++ s :: γ₂)
      = ((holonomy (V 1) γ₁).val.val * (if s.forward then u else u⁻¹ : g.image).val.val
          * (holonomy (V 1) γ₂).val.val).trace / ((g.n + 1 : ℕ) : ℂ) := by
    intro u
    unfold wilsonLoop
    rw [holonomy_append]
    simp only [holonomy]
    rw [ha u, hb u, hm u, coe_mul_mul]
  show ∫ u : g.image, wilsonLoop (V u) (γ₁ ++ s :: γ₂) ∂haar = 0
  simp_rw [hW]
  rw [integral_div]
  have hzero : ∫ u : g.image, ((holonomy (V 1) γ₁).val.val
      * (if s.forward then u else u⁻¹ : g.image).val.val * (holonomy (V 1) γ₂).val.val).trace ∂haar = 0 := by
    refine integral_trace_mul_mul_eq_zero haar _ _
      (fun u => (if s.forward then u else u⁻¹ : g.image).val.val) (fun j k => ?_) (fun j k => ?_)
    · by_cases hf : s.forward
      · simp only [hf, if_true]
        exact integrable_entry haar j k
      · simp only [hf, Bool.false_eq_true, if_false]
        exact integrable_inv_entry haar j k
    · by_cases hf : s.forward
      · simp only [hf, if_true]
        exact h0 j k
      · simp only [hf, Bool.false_eq_true, if_false]
        have : (fun u : g.image => (u⁻¹).val.val j k) = fun u => conj (u.val.val k j) :=
          funext fun u => inv_entry u j k
        rw [this, integral_conj, h0 k j, map_zero]
  rw [hzero, zero_div]

/-- The same statement for any measure that splits as the one link times the rest, with the one-link factor
carrying `haar`. Stated with plain maps so that it does not depend on how the index types are seen to be finite. -/
lemma integral_wilsonLoop_of_split (haar : Measure g.image) [IsProbabilityMeasure haar]
    (h0 : HaarMeanZero haar) (γ₁ γ₂ : List (Step l)) (s : Step l)
    (h₁ : ∀ r ∈ γ₁, ¬ r.link = s.link) (h₂ : ∀ r ∈ γ₂, ¬ r.link = s.link)
    (π : Measure (Configuration g l))
    (ν₁ : Measure ({i : Site l × Axis // i = s.link} → g.image))
    (ν₂ : Measure ({i : Site l × Axis // ¬ i = s.link} → g.image))
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (hE : MeasurePreserving
      (fun U : Configuration g l =>
        ((fun i : {i : Site l × Axis // i = s.link} => U i.1,
          fun i : {i : Site l × Axis // ¬ i = s.link} => U i.1) :
          ({i : Site l × Axis // i = s.link} → g.image) × ({i : Site l × Axis // ¬ i = s.link} → g.image)))
      π (ν₁.prod ν₂))
    (hU : MeasurePreserving
      (fun x : {i : Site l × Axis // i = s.link} → g.image => x ⟨s.link, rfl⟩) ν₁ haar) :
    ∫ U : Configuration g l, wilsonLoop U (γ₁ ++ s :: γ₂) ∂π = 0 := by
  have hk : Measurable fun z => wilsonLoop (glue (g := g) s.link z) (γ₁ ++ s :: γ₂) :=
    (continuous_wilsonLoop _).measurable.comp (measurable_glue s.link)
  -- move to the product of the one link and the rest
  have h1 : ∫ U : Configuration g l, wilsonLoop U (γ₁ ++ s :: γ₂) ∂π
      = ∫ z, wilsonLoop (glue s.link z) (γ₁ ++ s :: γ₂) ∂(ν₁.prod ν₂) := by
    rw [← hE.map_eq, integral_map hE.measurable.aemeasurable hk.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun U => ?_)
    show wilsonLoop U _ = wilsonLoop (glue s.link (fun i => U i.1, fun i => U i.1)) _
    rw [glue_split]
  have hint : Integrable (fun z => wilsonLoop (glue (g := g) s.link z) (γ₁ ++ s :: γ₂)) (ν₁.prod ν₂) :=
    Integrable.of_bound hk.aestronglyMeasurable 1 (ae_of_all _ fun z => norm_wilsonLoop_le_one _ _)
  rw [h1, integral_prod_symm _ hint]
  -- the inner integral, over the one link, vanishes for every value of the rest
  have hinner : ∀ y : {i : Site l × Axis // ¬ i = s.link} → g.image,
      ∫ x : {i : Site l × Axis // i = s.link} → g.image,
        wilsonLoop (glue s.link (x, y)) (γ₁ ++ s :: γ₂) ∂ν₁ = 0 := by
    intro y
    have hk2 : Measurable fun u : g.image =>
        wilsonLoop (glue s.link ((fun _ => u), y)) (γ₁ ++ s :: γ₂) :=
      hk.comp (Measurable.prodMk (measurable_pi_lambda _ fun _ => measurable_id) measurable_const)
    have h := integral_map hU.measurable.aemeasurable
      (hk2.aestronglyMeasurable
        (μ := Measure.map (fun x : {i : Site l × Axis // i = s.link} → g.image => x ⟨s.link, rfl⟩) ν₁))
    rw [hU.map_eq, integral_wilsonLoop_glue_eq_zero haar h0 γ₁ γ₂ s h₁ h₂ y] at h
    rw [h]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have hx : x = fun _ => x ⟨s.link, rfl⟩ :=
      funext fun i => congrArg x (Subtype.ext i.2)
    show wilsonLoop (glue s.link (x, y)) _ = wilsonLoop (glue s.link ((fun _ => x ⟨s.link, rfl⟩), y)) _
    rw [← hx]
  simp [hinner]

/-- **At `β = 0` a Wilson loop that uses some link exactly once has expectation zero**, for a `haar` of mean zero.
The loop is `γ₁`, then the step `s`, then `γ₂`, and no step of `γ₁` or `γ₂` runs along the link of `s`. -/
theorem integral_wilsonLoop_pi_eq_zero (haar : Measure g.image) [IsProbabilityMeasure haar]
    (h0 : HaarMeanZero haar) (γ₁ γ₂ : List (Step l)) (s : Step l)
    (h₁ : ∀ r ∈ γ₁, ¬ r.link = s.link) (h₂ : ∀ r ∈ γ₂, ¬ r.link = s.link) :
    ∫ U : Configuration g l, wilsonLoop U (γ₁ ++ s :: γ₂) ∂wilsonLaw g l 0 haar = 0 := by
  rw [wilsonLaw_zero]
  have hE := measurePreserving_piEquivPiSubtypeProd (fun _ : Site l × Axis => haar) (fun i => i = s.link)
  refine integral_wilsonLoop_of_split haar h0 γ₁ γ₂ s h₁ h₂ _ _ _ hE ?_
  convert measurePreserving_funUnique haar {i : Site l × Axis // i = s.link}
  rfl

/-- **At `β = 0` the elementary square has expectation zero**, on a lattice of side at least two (so that
`1 ≠ 0` in `ZMod l`) and for a `haar` of mean zero. -/
theorem integral_wilsonLoop_square_eq_zero (haar : Measure g.image) [IsProbabilityMeasure haar]
    (h0 : HaarMeanZero haar) (hl : (1 : ZMod l.val) ≠ 0) (x : Site l) {i j : Axis} (hij : i ≠ j) :
    ∫ U : Configuration g l, wilsonLoop U (square x i j) ∂wilsonLaw g l 0 haar = 0 := by
  have hsingle : (Pi.single j (1 : ZMod l.val) : Site l) ≠ 0 := by
    intro h
    exact hl (by simpa using congrFun h j)
  refine integral_wilsonLoop_pi_eq_zero haar h0 [] _ ⟨x, i, true⟩ (by simp) ?_
  intro r hr
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · simp [Step.link, hij.symm]
  · simp [Step.link, hsingle]
  · simp [Step.link, hij.symm]

end YangMills
