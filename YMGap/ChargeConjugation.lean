import Mathlib
import YM.Slice.Positive
import YM.Wilson.Symmetry
import YMGap.SliceGaussLaw
import YMGap.SpecialUnitary

/-!
# Charge conjugation on the lattice (2026-11-16)

## Where this comes from

`PLAN.md` item G5 asks for "a swap of the chamber from a lattice symmetry (charge conjugation, a spatial
reflection), to instantiate `Swap`" (`YMGap/KreinPencil.lean`: a unitary involution of the physical Hilbert space
that commutes with the transfer step and fixes the vacuum).

Tom, 2026-11-16: "does the Dixon algebra, quaternion and octonions help us". The thesis's receipt
`thesis_final/09_strong_yangmills_qed_precision/review_checks_2026-10-29/sheet_swap_icosian/SHEET_SWAP_ICOSIAN_2026-10-29.md`
§7 (2026-10-30) shows that `SU(3)` is the stabiliser of a unit `e` in the automorphisms of the octonions, that every
automorphism sending `e` to `−e` normalises it and exchanges the `3` with the `3̄`, and so that every lift of the
sheet swap to the octonions is colour charge conjugation. On the lattice, charge conjugation is the entrywise complex
conjugate of every link. This file proves that it is a symmetry of the submission's lattice theory.

## What is here

* `read_map`, `travel_map`, `faceValue_map`: a group homomorphism applied to every link commutes with transport
  along a walk and with the value of a plaquette.
* `Conjugation G`: a continuous automorphism of the gauge group that preserves the plaquette price.
  **`Conjugation.preserve`**: it preserves Haar measure.
* `onConfig`, `prior_conj`, `energy_conj`, **`law_conj`**, `moment_conj`: applied to every link it preserves the
  product Haar measure, the Wilson energy and the Wilson law; expectations are unchanged.
* `onLeaf`, `onThread`, `potential_conj`, `transition_conj`, `weight_conj`, **`heat_conj`**: the potential of a
  slice, the transition between slices and the submission's transfer kernel are invariant.
  **`transfer_conj`**: the transfer operator of `YMGap/SliceGaussLaw.lean` commutes with it.
* `conjMat`, `conjU`: the entrywise complex conjugate, an automorphism of the unitary group.
  `Conjugation.ofClosed`: a gauge group closed under it has a charge conjugation; `ofClosed_invol`: it is an
  involution.
* **`unitaryConjugation`**, **`suConjugation`**: charge conjugation for `U(d)` and `SU(d)`.

## What is not here

* A `Swap` of the chamber. That is a statement about the limit theory: the conjugation has to act on the
  submission's field labels and preserve its Schwinger functions. This file gives the lattice half: the law and the
  transfer kernel are invariant at every lattice spacing and coupling. Carrying it to the limit is not done.
* Any bound. With a swap the one-scale inequality splits into a charge-odd and a charge-even sector
  (`Swap.contractsAt_iff_even_odd`); neither is proved.
* The octonion statement itself (the stabiliser and its normaliser). It is the thesis's receipt, cited above; here
  conjugation is the entrywise complex conjugate, which for `SU(3)` is that outer automorphism.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.ChargeConjugation

open MeasureTheory YM YM.Lattice YM.Wilson YM.Slice
open YangMills.SliceGaussLaw YangMills.UnitaryCommutant YangMills.SpecialUnitary

/-! ### A homomorphism applied to every link -/

section Hom

variable {R K K' : Type*} [AddCommGroup R] [One R] [Group K] [Group K'] (f : K →* K')

lemma read_map (d : Step) (U : Links R K) (x : Four R) :
    d.read (fun e => f (U e)) x = f (d.read U x) := by
  unfold Step.read
  split_ifs <;> simp

/-- Transport along a walk commutes with a homomorphism of the link group. -/
lemma travel_map (U : Links R K) (x : Four R) (w : Walk) :
    travel (fun e => f (U e)) x w = f (travel U x w) := by
  induction w generalizing x with
  | nil => simp [travel]
  | cons d w ih => simp [travel, read_map, ih]

/-- The value of a plaquette commutes with a homomorphism of the link group. -/
lemma faceValue_map (U : Links R K) (p : Face R) :
    faceValue (fun e => f (U e)) p = f (faceValue U p) :=
  travel_map f U _ _

end Hom

/-! ### A charge conjugation of a gauge group -/

/-- A charge conjugation: a continuous automorphism of the gauge group that preserves the plaquette price. -/
structure Conjugation (G : Gauge) where
  c : G.El ≃* G.El
  cont : Continuous c
  cont_symm : Continuous c.symm
  price_c : ∀ u, G.price (c u) = G.price u

namespace Conjugation

variable {G : Gauge} (σ : Conjugation G)

/-- **A charge conjugation preserves Haar measure.** -/
theorem preserve : MeasurePreserving σ.c G.probHaar G.probHaar := by
  refine ⟨σ.cont.measurable, ?_⟩
  haveI : (Measure.map σ.c G.probHaar).IsMulLeftInvariant :=
    MeasureTheory.isMulLeftInvariant_map (μ := G.probHaar) σ.c.toMonoidHom.toMulHom σ.cont.measurable
      σ.c.surjective
  haveI : IsProbabilityMeasure (Measure.map σ.c G.probHaar) :=
    Measure.isProbabilityMeasure_map σ.cont.measurable.aemeasurable
  apply Eq.symm
  refine (Measure.haarMeasure_eq_iff G.allElements (Measure.map σ.c G.probHaar)).2 ?_
  change (Measure.map σ.c G.probHaar) Set.univ = 1
  rw [Measure.map_apply σ.cont.measurable MeasurableSet.univ]
  simp

/-- The gauge group's conjugation as a homeomorphism. -/
def homeo : G.El ≃ₜ G.El where
  toEquiv := σ.c.toEquiv
  continuous_toFun := σ.cont
  continuous_invFun := σ.cont_symm

/-! ### The Wilson law -/

section Law

variable {n : Side}

/-- Charge conjugation of a configuration: every link conjugated. -/
def onConfig (U : Config G n) : Config G n := fun e => σ.c (U e)

theorem prior_conj : MeasurePreserving (σ.onConfig (n := n)) (prior G n) (prior G n) :=
  measurePreserving_pi (fun _ : Edge (Site n) => G.probHaar) (fun _ => G.probHaar)
    (f := fun _ u => σ.c u) fun _ => σ.preserve

/-- The Wilson energy is invariant. -/
theorem energy_conj (U : Config G n) : energy (σ.onConfig U) = energy U := by
  unfold energy onConfig
  refine Finset.sum_congr rfl fun p _ => ?_
  have h : faceValue (fun e => σ.c (U e)) p = σ.c (faceValue U p) := faceValue_map σ.c.toMonoidHom U p
  rw [h]
  exact σ.price_c _

/-- **The Wilson law is invariant under charge conjugation.** -/
theorem law_conj (β : ℝ) : MeasurePreserving (σ.onConfig (n := n)) (law G n β) (law G n β) :=
  law_preserved β σ.prior_conj σ.energy_conj

/-- Expectations are unchanged. -/
theorem moment_conj (β : ℝ) (F : Config G n → ℂ) (hf : Integrable F (law G n β)) :
    moment β (F ∘ σ.onConfig) = moment β F := by
  have h := σ.law_conj (n := n) β
  have hi := integral_map (μ := law G n β) (φ := σ.onConfig (n := n)) (f := F) h.aemeasurable
    (by rw [h.map_eq]; exact hf.aestronglyMeasurable)
  rw [h.map_eq] at hi
  exact hi.symm

end Law

/-! ### The transfer kernel -/

section Kernel

variable {n : Side} (a : Axis)

/-- Charge conjugation of a slice. -/
def onLeaf (X : Leaf G a n) : Leaf G a n := fun p => σ.c (X p)

/-- Charge conjugation of the temporal links of a slice. -/
def onThread (u : Thread G a n) : Thread G a n := fun x => σ.c (u x)

theorem potential_conj (X : Leaf G a n) : potential a (σ.onLeaf a X) = potential a X := by
  unfold potential
  refine Finset.sum_congr rfl fun f _ => ?_
  have h : smallLoop a (σ.onLeaf a X) f = σ.c (smallLoop a X f) := by
    simp [smallLoop, onLeaf]
  rw [h]
  exact σ.price_c _

theorem transition_conj (X Y : Leaf G a n) (u : Thread G a n) :
    transition a (σ.onLeaf a X) (σ.onLeaf a Y) (σ.onThread a u) = transition a X Y u := by
  unfold transition
  refine Finset.sum_congr rfl fun p _ => ?_
  have h : connect a (σ.onLeaf a X) (σ.onLeaf a Y) (σ.onThread a u) p = σ.c (connect a X Y u p) := by
    simp [connect, onLeaf, onThread]
  rw [h]
  exact σ.price_c _

theorem weight_conj (β : ℝ) (X Y : Leaf G a n) (u : Thread G a n) :
    Slice.weight a β (σ.onLeaf a X) (σ.onLeaf a Y) (σ.onThread a u) = Slice.weight a β X Y u := by
  unfold Slice.weight evenPart
  rw [potential_conj, potential_conj, transition_conj]

theorem threads_conj :
    MeasurePreserving (σ.onThread (n := n) a) (threads n G a) (threads n G a) := by
  unfold threads
  exact measurePreserving_pi _ _ (f := fun (_ : Row a n) (u : G.El) => σ.c u) fun _ => σ.preserve

theorem trans_conj : MeasurePreserving (σ.onLeaf (n := n) a) (trans n G a) (trans n G a) := by
  unfold YM.Slice.trans
  exact measurePreserving_pi _ _ (f := fun (_ : Tile a n) (u : G.El) => σ.c u) fun _ => σ.preserve

/-- Conjugation of the temporal links, as a homeomorphism. -/
def threadHomeo : Thread G a n ≃ₜ Thread G a n := Homeomorph.piCongrRight fun _ : Row a n => σ.homeo

lemma threadHomeo_apply (u : Thread G a n) : σ.threadHomeo a u = σ.onThread a u := rfl

/-- Conjugation of a slice, as a homeomorphism. -/
def leafHomeo : Leaf G a n ≃ₜ Leaf G a n := Homeomorph.piCongrRight fun _ : Tile a n => σ.homeo

lemma leafHomeo_apply (X : Leaf G a n) : σ.leafHomeo a X = σ.onLeaf a X := rfl

/-- **The transfer kernel is invariant under charge conjugation.** -/
theorem heat_conj (β : ℝ) (X Y : Leaf G a n) :
    heat a β (σ.onLeaf a X) (σ.onLeaf a Y) = heat a β X Y := by
  unfold heat
  have he : MeasurableEmbedding (σ.onThread (n := n) a) := by
    have h := (σ.threadHomeo (n := n) a).measurableEmbedding
    rwa [show (⇑(σ.threadHomeo (n := n) a) : Thread G a n → Thread G a n) = σ.onThread a from
      funext (σ.threadHomeo_apply a)] at h
  have h := (σ.threads_conj (n := n) a).integral_comp he
    (fun u => ((Slice.weight a β (σ.onLeaf a X) (σ.onLeaf a Y) u : ℝ) : ℂ))
  rw [← h]
  simp_rw [weight_conj]

/-- **The transfer operator commutes with charge conjugation**: conjugating the function and then applying the
operator is applying the operator and then conjugating. -/
theorem transfer_conj (β : ℝ) (F : Leaf G a n → ℂ) (X : Leaf G a n) :
    transfer a β (fun Y => F (σ.onLeaf a Y)) X = transfer a β F (σ.onLeaf a X) := by
  unfold transfer
  have he : MeasurableEmbedding (σ.onLeaf (n := n) a) := by
    have h := (σ.leafHomeo (n := n) a).measurableEmbedding
    rwa [show (⇑(σ.leafHomeo (n := n) a) : Leaf G a n → Leaf G a n) = σ.onLeaf a from
      funext (σ.leafHomeo_apply a)] at h
  have h := (σ.trans_conj (n := n) a).integral_comp he
    (fun Y => heat a β (σ.onLeaf a X) Y * F Y)
  simp only [heat_conj] at h
  exact h

end Kernel

end Conjugation

/-! ### The entrywise complex conjugate -/

section Matrix

variable {m : Type*}

/-- The entrywise complex conjugate of a matrix. -/
def conjMat (A : Matrix m m ℂ) : Matrix m m ℂ := A.map (starRingEnd ℂ)

lemma conjMat_mul [Fintype m] (A B : Matrix m m ℂ) : conjMat (A * B) = conjMat A * conjMat B :=
  Matrix.map_mul

lemma conjMat_one [DecidableEq m] : conjMat (1 : Matrix m m ℂ) = 1 := Matrix.map_one _ (map_zero _) (map_one _)

lemma conjMat_conjMat (A : Matrix m m ℂ) : conjMat (conjMat A) = A := by
  ext i j
  simp [conjMat]

lemma star_conjMat (A : Matrix m m ℂ) : star (conjMat A) = conjMat (star A) := by
  ext i j
  simp [conjMat, Matrix.star_apply]

lemma trace_conjMat [Fintype m] (A : Matrix m m ℂ) : (conjMat A).trace = (starRingEnd ℂ) A.trace := by
  simp [conjMat, Matrix.trace, map_sum]

lemma det_conjMat [Fintype m] [DecidableEq m] (A : Matrix m m ℂ) : (conjMat A).det = (starRingEnd ℂ) A.det :=
  (RingHom.map_det (starRingEnd ℂ) A).symm

lemma conjMat_mem [Fintype m] [DecidableEq m] {A : Matrix m m ℂ} (h : A ∈ Matrix.unitaryGroup m ℂ) :
    conjMat A ∈ Matrix.unitaryGroup m ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at h ⊢
  rw [star_conjMat, ← conjMat_mul, h, conjMat_one]

/-- The entrywise complex conjugate, as an automorphism of the unitary group. -/
def conjU [Fintype m] [DecidableEq m] : Matrix.unitaryGroup m ℂ ≃* Matrix.unitaryGroup m ℂ where
  toFun U := ⟨conjMat U.1, conjMat_mem U.2⟩
  invFun U := ⟨conjMat U.1, conjMat_mem U.2⟩
  left_inv _ := Subtype.ext (conjMat_conjMat _)
  right_inv _ := Subtype.ext (conjMat_conjMat _)
  map_mul' _ _ := Subtype.ext (conjMat_mul _ _)

lemma conjU_conjU [Fintype m] [DecidableEq m] (U : Matrix.unitaryGroup m ℂ) : conjU (conjU U) = U :=
  Subtype.ext (conjMat_conjMat _)

end Matrix

/-! ### Gauge groups closed under complex conjugation -/

/-- A gauge group closed under entrywise complex conjugation has a charge conjugation. -/
def Conjugation.ofClosed (G : Gauge) (h : ∀ U ∈ G.imageGroup, conjU U ∈ G.imageGroup) : Conjugation G where
  c :=
    { toFun := fun u => ⟨conjU u.1, h _ u.2⟩
      invFun := fun u => ⟨conjU u.1, h _ u.2⟩
      left_inv := fun u => Subtype.ext (conjU_conjU _)
      right_inv := fun u => Subtype.ext (conjU_conjU _)
      map_mul' := fun u v => Subtype.ext (map_mul conjU u.1 v.1) }
  cont := Continuous.subtype_mk (Continuous.subtype_mk
    ((continuous_subtype_val.comp continuous_subtype_val).matrix_map Complex.continuous_conj) _) _
  cont_symm := Continuous.subtype_mk (Continuous.subtype_mk
    ((continuous_subtype_val.comp continuous_subtype_val).matrix_map Complex.continuous_conj) _) _
  price_c := fun u => by
    show 1 - (conjMat (G.mat u)).trace.re / _ = 1 - (G.mat u).trace.re / _
    rw [trace_conjMat, Complex.conj_re]

/-- It is an involution. -/
theorem Conjugation.ofClosed_invol (G : Gauge) (h : ∀ U ∈ G.imageGroup, conjU U ∈ G.imageGroup) (u : G.El) :
    (Conjugation.ofClosed G h).c ((Conjugation.ofClosed G h).c u) = u :=
  Subtype.ext (conjU_conjU _)

/-- **Charge conjugation for `U(d)`.** -/
def unitaryConjugation (n : ℕ) : Conjugation (unitaryGauge n) :=
  Conjugation.ofClosed _ fun _ _ => Subgroup.mem_top _

/-- **Charge conjugation for `SU(d)`**: the complex conjugate of a matrix of determinant one has determinant
one. -/
def suConjugation (n : ℕ) : Conjugation (suGauge n) :=
  Conjugation.ofClosed _ fun U hU => by
    have h1 : U.1.det = 1 := (mem_suSubgroup n U).mp hU
    refine (mem_suSubgroup n _).mpr ?_
    show (conjMat U.1).det = 1
    rw [det_conjMat, h1, map_one]

/-- **The Wilson law of `SU(d)` is invariant under charge conjugation.** -/
theorem law_conj_su (d : ℕ) {n : Side} (β : ℝ) :
    MeasurePreserving ((suConjugation d).onConfig (n := n)) (law (suGauge d) n β) (law (suGauge d) n β) :=
  (suConjugation d).law_conj β

/-- **The transfer kernel of `SU(d)` is invariant under charge conjugation.** -/
theorem heat_conj_su (d : ℕ) {n : Side} (a : Axis) (β : ℝ) (X Y : Leaf (suGauge d) a n) :
    heat a β ((suConjugation d).onLeaf a X) ((suConjugation d).onLeaf a Y) = heat a β X Y :=
  (suConjugation d).heat_conj a β X Y

end YangMills.ChargeConjugation
