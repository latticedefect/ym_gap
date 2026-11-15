import YMGap.BoxPotential

/-!
# The same box in lattices of different sizes (2026-11-14)

The box `[0, R)⁴` sits inside every lattice of side at least `R`. This file proves that the expectation with only
the interior plaquettes of the box in the action is the same number in all of them, for an observable of the box.

## What is here

* `measurePreserving_comp_of_injective`: restricting a product of probability measures to a subfamily of the
  coordinates gives the product over the subfamily.
* `BoxLink R`, `boxEmb l R`: the links of the box and their position in the lattice of side `l`; `boxEmb_injective`.
* `castSite l l'`: a site read in another lattice through its coordinates; it commutes with unit steps inside the
  box.
* `boost_castSite`, `boostOn_interior_cast`: an interior plaquette, and the product over all of them, has the same
  weight in two lattices, for configurations that agree on the box.
* `boxWeight l R β`: the weight of the interior plaquettes as a function of the box configuration; `boxWeight_eq`:
  it does not depend on `l`.
* `gibbsMean_interior_cast`: **the expectation over the interior plaquettes of an observable of the box is the same
  in the lattices of sides `l` and `l'`.**
-/

set_option autoImplicit false

noncomputable section

namespace YangMills

open MeasureTheory
open scoped BigOperators

/-! ## A marginal of a product measure -/

/-- Restricting a product of copies of a probability measure along an injection of index types gives the product
over the smaller index type. -/
theorem measurePreserving_comp_of_injective {ι κ α : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (f : κ → ι) (hf : Function.Injective f) :
    MeasurePreserving (fun (U : ι → α) (k : κ) => U (f k)) (Measure.pi fun _ : ι => μ)
      (Measure.pi fun _ : κ => μ) := by
  classical
  let e : κ ⊕ ↥(Set.range f)ᶜ ≃ ι :=
    ((Equiv.ofInjective f hf).sumCongr (Equiv.refl _)).trans (Equiv.Set.sumCompl (Set.range f))
  have he : ∀ k, e (Sum.inl k) = f k := fun k => by simp [e]
  have h1 : MeasurePreserving (fun (U : ι → α) (j : κ ⊕ ↥(Set.range f)ᶜ) => U (e j))
      (Measure.pi fun _ : ι => μ) (Measure.pi fun _ : κ ⊕ ↥(Set.range f)ᶜ => μ) :=
    MeasurePreserving.symm _ (measurePreserving_piCongrLeft (fun _ : ι => μ) e)
  have h2 := measurePreserving_sumPiEquivProdPi (X := fun _ : κ ⊕ ↥(Set.range f)ᶜ => α)
    (fun _ : κ ⊕ ↥(Set.range f)ᶜ => μ)
  have h3 : MeasurePreserving (Prod.fst : (κ → α) × (↥(Set.range f)ᶜ → α) → κ → α)
      ((Measure.pi fun _ : κ => μ).prod (Measure.pi fun _ : ↥(Set.range f)ᶜ => μ))
      (Measure.pi fun _ : κ => μ) := measurePreserving_fst
  have h := h3.comp (h2.comp h1)
  have hfun : (fun (U : ι → α) (k : κ) => U (f k))
      = Prod.fst ∘ (⇑(MeasurableEquiv.sumPiEquivProdPi fun _ : κ ⊕ ↥(Set.range f)ᶜ => α)
          ∘ fun (U : ι → α) (j : κ ⊕ ↥(Set.range f)ᶜ) => U (e j)) := by
    funext U k
    show U (f k) = U (e (Sum.inl k))
    rw [he]
  rw [hfun]
  exact h

variable {g : GaugeGroup} {l l' : ℕ+} {R : ℕ}

/-! ## The box and its position in a lattice -/

/-- The links of the box `[0, R)⁴`, as an index type. -/
abbrev BoxLink (R : ℕ) : Type := (Axis → Fin R) × Axis

/-- The position of the box in the lattice of side `l`. -/
def boxEmb (l : ℕ+) (R : ℕ) (b : BoxLink R) : Site l × Axis :=
  (fun k => ((b.1 k : ℕ) : ZMod l.val), b.2)

lemma cval_boxEmb (hR : R ≤ l.val) (b : BoxLink R) (k : Axis) : cval (boxEmb l R b).1 k = b.1 k :=
  ZMod.val_natCast_of_lt (lt_of_lt_of_le (b.1 k).2 hR)

lemma boxEmb_injective (hR : R ≤ l.val) : Function.Injective (boxEmb l R) := by
  intro b b' h
  have h2 : (boxEmb l R b).2 = (boxEmb l R b').2 := by rw [h]
  refine Prod.ext (funext fun k => Fin.ext ?_) h2
  have h1 : cval (boxEmb l R b).1 k = cval (boxEmb l R b').1 k := by rw [h]
  rw [cval_boxEmb hR, cval_boxEmb hR] at h1
  exact h1

/-- A link with every coordinate below `R`, as a link of the box. -/
def toBox (R : ℕ) (e : Site l × Axis) (h : ∀ k : Axis, cval e.1 k < R) : BoxLink R :=
  (fun k => ⟨cval e.1 k, h k⟩, e.2)

lemma boxEmb_toBox (e : Site l × Axis) (h : ∀ k : Axis, cval e.1 k < R) :
    boxEmb l R (toBox R e h) = e := by
  refine Prod.ext (funext fun k => ?_) rfl
  exact ZMod.natCast_zmod_val (e.1 k)

/-! ## Reading a site in another lattice -/

/-- A site of the lattice of side `l`, read in the lattice of side `l'` through its coordinates. -/
def castSite (l l' : ℕ+) (x : Site l) : Site l' := fun k => ((cval x k : ℕ) : ZMod l'.val)

lemma cval_castSite {x : Site l} {k : Axis} (h : cval x k < l'.val) :
    cval (castSite l l' x) k = cval x k :=
  ZMod.val_natCast_of_lt h

lemma castSite_castSite (x : Site l) (h : ∀ k : Axis, cval x k < l'.val) :
    castSite l' l (castSite l l' x) = x := by
  funext k
  show ((cval (castSite l l' x) k : ℕ) : ZMod l.val) = x k
  rw [cval_castSite (h k)]
  exact ZMod.natCast_zmod_val (x k)

lemma castSite_add_single (x : Site l) (i : Axis) (h : cval x i + 1 < l.val) :
    castSite l l' (x + Pi.single i 1) = castSite l l' x + Pi.single i 1 := by
  funext k
  by_cases hk : i = k
  · subst hk
    show ((cval (x + Pi.single i 1) i : ℕ) : ZMod l'.val)
      = ((cval x i : ℕ) : ZMod l'.val) + (Pi.single i 1 : Site l') i
    rw [cval_add_single_self x i h]
    simp
  · show ((cval (x + Pi.single i 1) k : ℕ) : ZMod l'.val)
      = ((cval x k : ℕ) : ZMod l'.val) + (Pi.single i 1 : Site l') k
    rw [cval_add_single_of_ne x hk, Pi.single_eq_of_ne (Ne.symm hk), add_zero]

lemma depth_castSite (x : Site l) (h : ∀ k : Axis, cval x k < l'.val) :
    depth R (castSite l l' x) = depth R x := by
  apply le_antisymm
  · exact le_depth_iff.mpr fun k => by
      have := depth_le_tent (R := R) (castSite l l' x) k
      rwa [cval_castSite (h k)] at this
  · exact le_depth_iff.mpr fun k => by
      rw [cval_castSite (h k)]
      exact depth_le_tent x k

lemma cval_step_lt {x : Site l} (hR : R ≤ l.val) (hc : ∀ k : Axis, cval x k + 2 ≤ R) (j k : Axis) :
    cval (x + Pi.single j 1) k < R := by
  by_cases hjk : j = k
  · subst hjk
    have := hc j
    rw [cval_add_single_self x j (by omega)]
    omega
  · rw [cval_add_single_of_ne x hjk]
    have := hc k
    omega

/-! ## The weight of an interior plaquette in two lattices -/

/-- The energy of a plaquette, from its four link variables. -/
def plaqTermOf (g : GaugeGroup) (u₁ u₂ u₃ u₄ : g.image) : ℝ :=
  1 - ((u₁ * (u₂ * (u₃⁻¹ * u₄⁻¹))).val.val.trace).re / ((g.n + 1 : ℕ) : ℝ)

lemma plaqTerm_eq_plaqTermOf (U : Configuration g l) (x : Site l) (d : Directions) :
    plaqTerm U (x, d) = plaqTermOf g (U (x, d.val.1)) (U (x + Pi.single d.val.1 1, d.val.2))
      (U (x + Pi.single d.val.2 1, d.val.1)) (U (x, d.val.2)) := rfl

/-- **An interior plaquette has the same weight in two lattices**, for configurations that agree on the box. -/
lemma boost_castSite (β : ℝ) (hR : R ≤ l.val) (U : Configuration g l) (U' : Configuration g l')
    (h : ∀ b : BoxLink R, U' (boxEmb l' R b) = U (boxEmb l R b))
    (q : Site l × Directions) (hq : q ∈ interior R) :
    boost β U' (castSite l l' q.1, q.2) = boost β U q := by
  obtain ⟨x, d⟩ := q
  have hc : ∀ k : Axis, 1 ≤ cval x k ∧ cval x k + 2 ≤ R := fun k => interior_cval hq k
  have hc2 : ∀ k : Axis, cval x k + 2 ≤ R := fun k => (hc k).2
  have hlink : ∀ (y : Site l) (i : Axis), (∀ k : Axis, cval y k < R) →
      U' (castSite l l' y, i) = U (y, i) := by
    intro y i hy
    have key := h (toBox R (y, i) hy)
    rw [boxEmb_toBox (y, i) hy] at key
    exact key
  have hx : ∀ k : Axis, cval x k < R := fun k => by
    have := hc2 k
    omega
  have hcast : ∀ j : Axis, castSite l l' (x + Pi.single j 1) = castSite l l' x + Pi.single j 1 :=
    fun j => castSite_add_single x j (by
      have := hc2 j
      omega)
  show boost β U' (castSite l l' x, d) = boost β U (x, d)
  unfold boost
  rw [plaqTerm_eq_plaqTermOf, plaqTerm_eq_plaqTermOf, ← hcast, ← hcast, hlink x _ hx,
    hlink _ _ (cval_step_lt hR hc2 _), hlink _ _ (cval_step_lt hR hc2 _), hlink x _ hx]

/-- **The interior plaquettes have the same total weight in two lattices**, for configurations that agree on the
box. -/
theorem boostOn_interior_cast (β : ℝ) (hR : R ≤ l.val) (hR' : R ≤ l'.val) (U : Configuration g l)
    (U' : Configuration g l') (h : ∀ b : BoxLink R, U' (boxEmb l' R b) = U (boxEmb l R b)) :
    boostOn β (interior R) U' = boostOn β (interior R) U := by
  unfold boostOn
  refine Finset.prod_nbij' (fun q' : Site l' × Directions => (castSite l' l q'.1, q'.2))
    (fun q : Site l × Directions => (castSite l l' q.1, q.2)) ?_ ?_ ?_ ?_ ?_
  · intro q' hq'
    have hc := fun k => interior_cval hq' k
    rw [mem_interior]
    show 1 ≤ depth R (castSite l' l q'.1)
    rw [depth_castSite q'.1 fun k => by
      have := hc k
      omega]
    exact mem_interior.mp hq'
  · intro q hq
    have hc := fun k => interior_cval hq k
    rw [mem_interior]
    show 1 ≤ depth R (castSite l l' q.1)
    rw [depth_castSite q.1 fun k => by
      have := hc k
      omega]
    exact mem_interior.mp hq
  · intro q' hq'
    have hc := fun k => interior_cval hq' k
    exact Prod.ext (castSite_castSite q'.1 fun k => by
      have := hc k
      omega) rfl
  · intro q hq
    have hc := fun k => interior_cval hq k
    exact Prod.ext (castSite_castSite q.1 fun k => by
      have := hc k
      omega) rfl
  · intro q' hq'
    exact (boost_castSite β hR' U' U (fun b => (h b).symm) q' hq').symm

/-! ## The box weight -/

/-- A configuration of the box, extended by the identity outside it. -/
def boxExt (l : ℕ+) (R : ℕ) (V : BoxLink R → g.image) : Configuration g l :=
  Function.extend (boxEmb l R) V fun _ => 1

lemma boxExt_boxEmb (hR : R ≤ l.val) (V : BoxLink R → g.image) (b : BoxLink R) :
    boxExt l R V (boxEmb l R b) = V b :=
  (boxEmb_injective hR).extend_apply V _ b

lemma measurable_boxExt (hR : R ≤ l.val) : Measurable (boxExt (g := g) l R) := by
  refine measurable_pi_iff.mpr fun e => ?_
  by_cases he : ∃ b, boxEmb l R b = e
  · obtain ⟨b, rfl⟩ := he
    have hfun : (fun V : BoxLink R → g.image => boxExt l R V (boxEmb l R b)) = fun V => V b :=
      funext fun V => boxExt_boxEmb hR V b
    rw [hfun]
    exact measurable_pi_apply b
  · have hfun : (fun V : BoxLink R → g.image => boxExt l R V e) = fun _ => 1 :=
      funext fun V => Function.extend_apply' _ _ _ he
    rw [hfun]
    exact measurable_const

/-- The weight of the interior plaquettes, as a function of the configuration of the box. -/
def boxWeight (l : ℕ+) (R : ℕ) (β : ℝ) (V : BoxLink R → g.image) : ℝ :=
  boostOn β (interior R) (boxExt l R V)

lemma measurable_boxWeight (hR : R ≤ l.val) (β : ℝ) : Measurable (boxWeight (g := g) l R β) :=
  (measurable_boostOn β _).comp (measurable_boxExt hR)

/-- On the lattice, the weight of the interior plaquettes is the box weight of the restriction to the box. -/
lemma boostOn_interior_eq (β : ℝ) (hR : R ≤ l.val) (U : Configuration g l) :
    boostOn β (interior R) U = boxWeight l R β fun b => U (boxEmb l R b) := by
  unfold boxWeight
  refine boostOn_congr β _ fun p hp e he => ?_
  have hc2 : ∀ k : Axis, cval p.1 k + 2 ≤ R := fun k => (interior_cval hp k).2
  have hx : ∀ k : Axis, cval p.1 k < R := fun k => by
    have := hc2 k
    omega
  have hlt : ∀ k : Axis, cval e.1 k < R := by
    simp only [plaqLinks, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact hx
    · exact cval_step_lt hR hc2 _
    · exact cval_step_lt hR hc2 _
    · exact hx
  have key := boxExt_boxEmb hR (fun b => U (boxEmb l R b)) (toBox R e hlt)
  rw [boxEmb_toBox e hlt] at key
  exact key.symm

/-- **The box weight does not depend on the lattice.** -/
lemma boxWeight_eq (β : ℝ) (hR : R ≤ l.val) (hR' : R ≤ l'.val) (V : BoxLink R → g.image) :
    boxWeight l' R β V = boxWeight l R β V :=
  boostOn_interior_cast β hR hR' (boxExt l R V) (boxExt l' R V) fun b => by
    rw [boxExt_boxEmb hR', boxExt_boxEmb hR]

/-! ## The expectation over the interior plaquettes -/

section

variable (haar : Measure g.image) [IsProbabilityMeasure haar] (β : ℝ)

/-- The integral of a function of the box, over the configurations of the lattice. -/
lemma integral_boxed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (hR : R ≤ l.val)
    (F : (BoxLink R → g.image) → E) (hF : StronglyMeasurable F) :
    ∫ U : Configuration g l, F (fun b => U (boxEmb l R b)) ∂(Measure.pi fun _ : Site l × Axis => haar)
      = ∫ V : BoxLink R → g.image, F V ∂(Measure.pi fun _ : BoxLink R => haar) := by
  have hmp := measurePreserving_comp_of_injective haar (boxEmb l R) (boxEmb_injective hR)
  have hmap := integral_map (μ := Measure.pi fun _ : Site l × Axis => haar)
    hmp.measurable.aemeasurable hF.aestronglyMeasurable
  rw [hmp.map_eq] at hmap
  exact hmap.symm

/-- The expectation over the interior plaquettes of an observable of the box, as a ratio of integrals over the
configurations of the box. -/
theorem gibbsMean_interior_eq_box (hR : R ≤ l.val) (aB : (BoxLink R → g.image) → ℂ)
    (haB : Measurable aB) :
    gibbsMean β haar (interior R) (fun U : Configuration g l => aB fun b => U (boxEmb l R b))
      = (∫ V : BoxLink R → g.image, (boxWeight l R β V : ℂ) * aB V
            ∂(Measure.pi fun _ : BoxLink R => haar))
        / ((∫ V : BoxLink R → g.image, boxWeight l R β V ∂(Measure.pi fun _ : BoxLink R => haar) : ℝ)
            : ℂ) := by
  have h1 := integral_boxed (l := l) haar hR (fun V : BoxLink R → g.image => (boxWeight l R β V : ℂ) * aB V)
    ((Complex.measurable_ofReal.comp (measurable_boxWeight hR β)).mul haB).stronglyMeasurable
  have h2 := integral_boxed (l := l) haar hR (fun V : BoxLink R → g.image => boxWeight l R β V)
    (measurable_boxWeight hR β).stronglyMeasurable
  unfold gibbsMean partOn
  simp_rw [boostOn_interior_eq β hR]
  rw [h1, h2]

/-- **The expectation over the interior plaquettes of an observable of the box is the same in two lattices.** -/
theorem gibbsMean_interior_cast (hR : R ≤ l.val) (hR' : R ≤ l'.val)
    (aB : (BoxLink R → g.image) → ℂ) (haB : Measurable aB) :
    gibbsMean β haar (interior R) (fun U : Configuration g l' => aB fun b => U (boxEmb l' R b))
      = gibbsMean β haar (interior R) (fun U : Configuration g l => aB fun b => U (boxEmb l R b)) := by
  rw [gibbsMean_interior_eq_box haar β hR' aB haB, gibbsMean_interior_eq_box haar β hR aB haB]
  simp_rw [boxWeight_eq β hR hR']

end

end YangMills
