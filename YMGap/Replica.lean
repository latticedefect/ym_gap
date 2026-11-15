import YMGap.HalfEnergy

/-!
# Two copies of the lattice and the partial swap (2026-11-14)

The covariance of two observables is an integral over two independent copies of the configuration:
`⟨A B⟩ − ⟨A⟩⟨B⟩ = ½ ⟨⟨(A(U) − A(U'))(B(U) − B(U'))⟩⟩`. Exchanging the two copies on a set of links preserves the
doubled product measure. That symmetry is what makes the terms of the strong-coupling expansion that do not connect
the two observables vanish.

## What is here

* `Doubled g l`, `doubledPrior`: two copies, with the product of `haar` over all links of both.
* `swapOn X`: exchange the two copies on the links of `X`.
* `measurePreserving_swapOn`: it preserves `doubledPrior`.
* `DependsOn₂ X 𝒜`: a function of two copies that reads only the links of `X`.
* `apply_swapOn_of_dependsOn`, `apply_swapOn_of_disjoint`: what the partial swap does to such functions.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills

open MeasureTheory

variable {g : GaugeGroup} {l : ℕ+}

/-- Two copies of the configuration. -/
abbrev Doubled (g : GaugeGroup) (l : ℕ+) : Type := Configuration g l × Configuration g l

/-- Two independent copies of the product of `haar` over the links. -/
def doubledPrior (g : GaugeGroup) (l : ℕ+) (haar : Measure g.image) : Measure (Doubled g l) :=
  (Measure.pi fun _ : Site l × Axis => haar).prod (Measure.pi fun _ : Site l × Axis => haar)

instance instIsProbabilityMeasureDoubledPrior (haar : Measure g.image) [IsProbabilityMeasure haar] :
    IsProbabilityMeasure (doubledPrior g l haar) := by
  unfold doubledPrior
  infer_instance

/-- **The partial swap**: exchange the two copies on the links of `X`. -/
def swapOn (X : Finset (Site l × Axis)) (z : Doubled g l) : Doubled g l :=
  (fun e => if e ∈ X then z.2 e else z.1 e, fun e => if e ∈ X then z.1 e else z.2 e)

/-- The swap of the two values at one link, if the link is in `X`. -/
def swapAt (X : Finset (Site l × Axis)) (e : Site l × Axis) : g.image × g.image → g.image × g.image :=
  if e ∈ X then Prod.swap else id

lemma measurePreserving_swapAt (haar : Measure g.image) [SFinite haar] (X : Finset (Site l × Axis))
    (e : Site l × Axis) :
    MeasurePreserving (swapAt (g := g) X e) (haar.prod haar) (haar.prod haar) := by
  unfold swapAt
  split_ifs
  · exact Measure.measurePreserving_swap
  · exact MeasurePreserving.id _

/-- **The partial swap preserves the doubled product measure.** -/
theorem measurePreserving_swapOn (haar : Measure g.image) [IsProbabilityMeasure haar]
    (X : Finset (Site l × Axis)) :
    MeasurePreserving (swapOn (g := g) X) (doubledPrior g l haar) (doubledPrior g l haar) := by
  have h1 := measurePreserving_arrowProdEquivProdArrow g.image g.image (Site l × Axis)
    (fun _ => haar) (fun _ => haar)
  have h2 := measurePreserving_pi (fun _ : Site l × Axis => haar.prod haar)
    (fun _ : Site l × Axis => haar.prod haar) (f := swapAt (g := g) X)
    (fun e => measurePreserving_swapAt haar X e)
  have h := h1.comp (h2.comp (MeasurePreserving.symm _ h1))
  have hfun : swapOn (g := g) X
      = ⇑(MeasurableEquiv.arrowProdEquivProdArrow g.image g.image (Site l × Axis))
        ∘ ((fun a e => swapAt X e (a e))
          ∘ ⇑(MeasurableEquiv.arrowProdEquivProdArrow g.image g.image (Site l × Axis)).symm) := by
    funext z
    refine Prod.ext (funext fun e => ?_) (funext fun e => ?_)
    · show (if e ∈ X then z.2 e else z.1 e) = (swapAt X e (z.1 e, z.2 e)).1
      unfold swapAt
      split_ifs <;> rfl
    · show (if e ∈ X then z.1 e else z.2 e) = (swapAt X e (z.1 e, z.2 e)).2
      unfold swapAt
      split_ifs <;> rfl
  unfold doubledPrior
  rw [hfun]
  exact h

/-- A function of two copies that reads only the links of `X`, in both copies. -/
def DependsOn₂ (X : Set (Site l × Axis)) (𝒜 : Doubled g l → ℂ) : Prop :=
  ∀ z w : Doubled g l, (∀ e ∈ X, z.1 e = w.1 e ∧ z.2 e = w.2 e) → 𝒜 z = 𝒜 w

/-- On a function of the links of `X`, the partial swap on `X` is the full swap. -/
lemma apply_swapOn_of_dependsOn {X : Finset (Site l × Axis)} {𝒜 : Doubled g l → ℂ}
    (h : DependsOn₂ (↑X) 𝒜) (z : Doubled g l) : 𝒜 (swapOn X z) = 𝒜 z.swap :=
  h _ _ fun e he => by simp [swapOn, Finset.mem_coe.mp he]

/-- A function of links outside `X` does not see the partial swap on `X`. -/
lemma apply_swapOn_of_disjoint {X : Finset (Site l × Axis)} {Y : Set (Site l × Axis)}
    {ℬ : Doubled g l → ℂ} (h : DependsOn₂ Y ℬ) (hXY : ∀ e ∈ X, e ∉ Y) (z : Doubled g l) :
    ℬ (swapOn X z) = ℬ z :=
  h _ _ fun e he => by
    have hne : e ∉ X := fun hX => hXY e hX he
    simp [swapOn, hne]

end YangMills
