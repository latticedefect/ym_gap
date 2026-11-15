import YMGap.LinkClasses
import YMGap.ReflectionPositivity

/-!
# The reflection splitting preserves the product measure (2026-11-14)

Third piece of the reflection splitting. On a lattice of side `2 L`, a configuration is cut into its shared links,
its positive links, and the positive links of its reflection. This file proves that the cut carries the product of
`haar` over the links to the product of the three corresponding product measures, when `haar` is invariant under
inversion.

## What is here

* `reflectionSplit U = (U on shared links, U on positive links, reflectConfig U on positive links)`.
* `measurePreserving_reflectionSplit`: it carries `Measure.pi haar` to
  `(Measure.pi haar) ⊗ ((Measure.pi haar) ⊗ (Measure.pi haar))`.

The proof is a composition of four maps, each measure preserving: reading the configuration along the bijection
`shared ⊕ (positive ⊕ positive) ≃ links`; inverting on the reflected time links; and two passages from a product over
a sum of index types to a product of products.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills

open MeasureTheory

variable {g : GaugeGroup} {l : ℕ+} {L : ℕ}

instance instDecidablePredIsFixedLink : DecidablePred (IsFixedLink (l := l) L) := fun e => by
  unfold IsFixedLink
  infer_instance

instance instDecidablePredIsPosLink : DecidablePred (IsPosLink (l := l) L) := fun e => by
  unfold IsPosLink
  infer_instance

/-- The shared links, as an index type. -/
abbrev FixedIdx (l : ℕ+) (L : ℕ) : Type := {e : Site l × Axis // IsFixedLink L e}

/-- The positive links, as an index type. -/
abbrev PosIdx (l : ℕ+) (L : ℕ) : Type := {e : Site l × Axis // IsPosLink L e}

/-- **The splitting**: shared links, positive links, and the positive links of the reflected configuration. -/
def reflectionSplit (U : Configuration g l) :
    (FixedIdx l L → g.image) × ((PosIdx l L → g.image) × (PosIdx l L → g.image)) :=
  (fun f => U f.1, (fun p => U p.1, fun p => reflectConfig U p.1))

/-- A configuration read along the bijection with the links. -/
def reindex (U : Configuration g l) : SplitIndex l L → g.image := fun k => U (linkOf k)

/-- Inversion on the reflected time links, the identity elsewhere. -/
def twist : SplitIndex l L → g.image → g.image
  | Sum.inl _ => id
  | Sum.inr (Sum.inl _) => id
  | Sum.inr (Sum.inr p) => if p.1.2 = timeAxis then fun u => u⁻¹ else id

lemma twist_reflected (p : PosIdx l L) :
    twist (g := g) (Sum.inr (Sum.inr p)) = if p.1.2 = timeAxis then fun u => u⁻¹ else id := rfl

lemma measurePreserving_reindex (hL : l.val = 2 * L) (haar : Measure g.image) [SigmaFinite haar] :
    MeasurePreserving (reindex (g := g) (l := l) (L := L))
      (Measure.pi fun _ : Site l × Axis => haar) (Measure.pi fun _ : SplitIndex l L => haar) :=
  MeasurePreserving.symm _ (measurePreserving_piCongrLeft (fun _ : Site l × Axis => haar) (linkEquiv hL))

lemma measurePreserving_twist (haar : Measure g.image) [haar.IsInvInvariant] (k : SplitIndex l L) :
    MeasurePreserving (twist (g := g) k) haar haar := by
  rcases k with f | p | p
  · exact MeasurePreserving.id haar
  · exact MeasurePreserving.id haar
  · rw [twist_reflected]
    split_ifs
    · exact Measure.measurePreserving_inv haar
    · exact MeasurePreserving.id haar

/-- **The splitting carries the product measure to the product of the three product measures**, on a lattice of
even side and for a `haar` invariant under inversion. -/
theorem measurePreserving_reflectionSplit (hL : l.val = 2 * L) (haar : Measure g.image)
    [IsProbabilityMeasure haar] [haar.IsInvInvariant] :
    MeasurePreserving (reflectionSplit (g := g) (l := l) (L := L))
      (Measure.pi fun _ : Site l × Axis => haar)
      ((Measure.pi fun _ : FixedIdx l L => haar).prod
        ((Measure.pi fun _ : PosIdx l L => haar).prod (Measure.pi fun _ : PosIdx l L => haar))) := by
  have h1 := measurePreserving_reindex (g := g) hL haar
  have h2 := measurePreserving_pi (fun _ : SplitIndex l L => haar) (fun _ : SplitIndex l L => haar)
    (f := twist (g := g)) (fun k => measurePreserving_twist haar k)
  have h3 := measurePreserving_sumPiEquivProdPi (X := fun _ : SplitIndex l L => g.image)
    (fun _ : SplitIndex l L => haar)
  have h4 := measurePreserving_sumPiEquivProdPi (X := fun _ : PosIdx l L ⊕ PosIdx l L => g.image)
    (fun _ : PosIdx l L ⊕ PosIdx l L => haar)
  have h5 := (MeasurePreserving.id (Measure.pi fun _ : FixedIdx l L => haar)).prod h4
  have h := h5.comp (h3.comp (h2.comp h1))
  have hfun : reflectionSplit (g := g) (l := l) (L := L)
      = (Prod.map id (MeasurableEquiv.sumPiEquivProdPi fun _ : PosIdx l L ⊕ PosIdx l L => g.image))
          ∘ ((MeasurableEquiv.sumPiEquivProdPi fun _ : SplitIndex l L => g.image)
            ∘ ((fun a k => twist k (a k)) ∘ reindex)) := by
    funext U
    refine Prod.ext (funext fun f => rfl) (Prod.ext (funext fun p => rfl) (funext fun p => ?_))
    show reflectConfig U p.1 = twist (Sum.inr (Sum.inr p)) (U (reflectLink p.1))
    rw [reflectConfig_apply, twist_reflected]
    split_ifs <;> rfl
  rw [hfun]
  exact h

end YangMills
