import Mathlib
import YM.Slice.Mirror
import YMGap.LatticeLetter

/-!
# A spatial plaquette is a letter of weight `letter⁴` (2026-11-16)

## Where this comes from

`YMGap/LatticeLetter.lean` defines the lattice letter from the one-link Wilson weight: under the one-link kinetic
step every matrix entry of a link is an eigenfunction, with eigenvalue `letter β` relative to the vacuum `linkZ β`.
`YMGap/SliceGaussLaw.lean` proves Gauss's law for the submission's transfer kernel: only gauge-invariant functions
of a slice propagate. The smallest gauge-invariant function of a slice is the trace of the holonomy of a spatial
plaquette. This file proves that it is an eigenfunction of the kinetic part of the kernel, with eigenvalue
`letter⁴`: the first letter of the lattice theory, of energy `−4 log (letter β)` per time step.

The transfer weight of `YM/Slice/Hamilton.lean` has two kinds of plaquettes with one coupling: the three spatial
orientations enter through the potential of a slice and the three temporal ones through the kinetic step
(`transition`). Here they get separate couplings (`weight2 βs βt`; the plane and its complement, as in the
two-temperature form of the 2026-11-16 jitterbug note of Chapter 4 §4.3.2: a count, `6 = 3 + 3`, and nothing more
is claimed). The statement is at `βs = 0`.

## What is here

* `kinetic_entry_inv`: the entries of the inverse of a link are eigenfunctions of the one-link step too.
* **`kinetic_monomial`**: on a product of links, the kinetic step of a product of one-link functions is the product
  of their one-link steps, times `linkZ` for every other link. `kinetic_const`: the vacuum is `linkZ ^ #links`.
* `loopTr`, `loopEntry`, `loopTr_expand`: the trace of the holonomy around four different links is a sum of
  products of one-link entries.
* **`kinetic_loop`**: for an irreducible defining representation (`ScalarCommutant`) and `β ≥ 0`, that trace is an
  eigenfunction of the kinetic step with eigenvalue `linkZ ^ #links · letter⁴`.
* `weight2`, `weight2_same`, `weight2_zero`: the transfer weight with separate couplings; the submission's at equal
  couplings; the kinetic step alone at zero spatial coupling.
* `exp_transition`, `linkWeight_connect`, `smallLoop_repaint`, `trace_smallLoop_repaint`, `forward_ne`: the kinetic
  step is a product over the links of the slice; the temporal link acts as a gauge transformation of the earlier
  slice; the trace of a spatial plaquette is gauge invariant; on a torus of side at least two its four links are
  different.
* **`kinetic_plaquette`**, `kinetic_vacuum`, `weight2_plaquette`: for every temporal gauge field,
  `∫ e^{−β·transition(X, Y, u)} tr(plaquette Y) dY = linkZ^{#links} · letter⁴ · tr(plaquette X)`.
* `kin`, **`kin_plaquette`**: the same for the kinetic kernel, the temporal gauge field integrated.

## What is not here

* The spatial coupling. With `βs > 0` the plaquette is not an exact eigenfunction; `letter⁴` is the leading term of
  its decay rate. No bound on the correction is proved.
* The use of this rate in `YMGap/TimeClustering.lean`, whose strong-coupling clustering has the cruder rate
  `63 (e^{4|β|} − 1)` per time step.
* `ScalarCommutant` for the gauge groups of the submission (`G.Simple`); it is proved in dimension one in
  `LatticeLetter.lean`.
* Larger loops and other representations (the rest of the letters), and any step on `wordLossContraction`.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.PlaquetteLetter

open MeasureTheory YM YangMills.LatticeLetter
open scoped BigOperators ComplexConjugate

variable (G : Gauge)

/-! ### One link: the inverse entries -/

/-- **The entries of the inverse of a link are eigenfunctions of the kinetic step too**, with the same
eigenvalue. -/
theorem kinetic_entry_inv (hirr : ScalarCommutant G) {β : ℝ} (hβ : 0 ≤ β) (h : G.El) (i j : Fin G.repDim) :
    ∫ g, (linkWeight G β (h * g⁻¹) : ℂ) * G.mat g⁻¹ i j ∂G.probHaar =
      ((linkZ G β * letter G β : ℝ) : ℂ) * G.mat h⁻¹ i j := by
  have e : ∀ g : G.El, G.mat g⁻¹ i j = conj (G.mat g j i) := fun g => by
    rw [Gauge.mat_inv, Matrix.star_apply]
    rfl
  have key : ∀ g : G.El, (linkWeight G β (h * g⁻¹) : ℂ) * conj (G.mat g j i) =
      conj ((linkWeight G β (h * g⁻¹) : ℂ) * G.mat g j i) := fun g => by
    rw [map_mul, Complex.conj_ofReal]
  simp_rw [e, key]
  rw [integral_conj, kinetic_entry G hirr hβ h j i, map_mul, Complex.conj_ofReal]

/-! ### Many links: the kinetic step factorises -/

section Product

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The kinetic step of a product over links is a product of one-link steps.** A function that is a product of
one-link functions `v p` over the links of `S` is sent to the product of their one-link steps, times the vacuum
weight for every other link. -/
theorem kinetic_monomial (β : ℝ) (S : Finset ι) (v : ι → G.El → ℂ) (h : ι → G.El) :
    ∫ Y : ι → G.El, (∏ p, (linkWeight G β (h p * (Y p)⁻¹) : ℂ)) * ∏ p ∈ S, v p (Y p)
        ∂(Measure.pi fun _ : ι => G.probHaar) =
      (linkZ G β : ℂ) ^ (Fintype.card ι - S.card) *
        ∏ p ∈ S, ∫ g, (linkWeight G β (h p * g⁻¹) : ℂ) * v p g ∂G.probHaar := by
  have e : ∀ Y : ι → G.El, (∏ p, (linkWeight G β (h p * (Y p)⁻¹) : ℂ)) * ∏ p ∈ S, v p (Y p) =
      ∏ p, ((linkWeight G β (h p * (Y p)⁻¹) : ℂ) * if p ∈ S then v p (Y p) else 1) := fun Y => by
    rw [Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter]
  simp_rw [e]
  rw [integral_fintype_prod_eq_prod
    (fun p g => (linkWeight G β (h p * g⁻¹) : ℂ) * if p ∈ S then v p g else 1)]
  have e2 : ∀ p, ∫ g, (linkWeight G β (h p * g⁻¹) : ℂ) * (if p ∈ S then v p g else 1) ∂G.probHaar =
      if p ∈ S then ∫ g, (linkWeight G β (h p * g⁻¹) : ℂ) * v p g ∂G.probHaar else (linkZ G β : ℂ) :=
    fun p => by
      split_ifs with hp
      · rfl
      · simp only [mul_one]
        rw [← kinetic_one G β (h p)]
        exact integral_ofReal
  simp_rw [e2]
  have hc : (Finset.univ.filter fun p => p ∉ S) = Sᶜ := by ext p; simp
  have hs : (Finset.univ.filter fun p => p ∈ S) = S := by ext p; simp
  rw [Finset.prod_ite, hs, hc, Finset.prod_const, Finset.card_compl, mul_comm]

/-- The vacuum: the kinetic step of the constant function. -/
theorem kinetic_const (β : ℝ) (h : ι → G.El) :
    ∫ Y : ι → G.El, ∏ p, (linkWeight G β (h p * (Y p)⁻¹) : ℂ) ∂(Measure.pi fun _ : ι => G.probHaar) =
      (linkZ G β : ℂ) ^ Fintype.card ι := by
  have h0 := kinetic_monomial G β (∅ : Finset ι) (fun _ _ => 1) h
  simpa using h0

/-! ### A loop of four links -/

/-- The one-link factor of the monomial of a loop `l₁ l₂ l₃⁻¹ l₄⁻¹` with matrix indices
`x = (i, l, k, j)`: the entries `ρ(g)_{ij}`, `ρ(g)_{jk}`, `ρ(g⁻¹)_{kl}`, `ρ(g⁻¹)_{li}` on the four links. -/
def loopEntry (l₁ l₂ l₃ : ι) (x : Fin G.repDim × Fin G.repDim × Fin G.repDim × Fin G.repDim) (p : ι)
    (g : G.El) : ℂ :=
  if p = l₁ then G.mat g x.1 x.2.2.2 else if p = l₂ then G.mat g x.2.2.2 x.2.2.1
  else if p = l₃ then G.mat g⁻¹ x.2.2.1 x.2.1 else G.mat g⁻¹ x.2.1 x.1

/-- The trace of the holonomy around a loop of four links. -/
def loopTr (l₁ l₂ l₃ l₄ : ι) (Y : ι → G.El) : ℂ :=
  (G.mat (Y l₁ * Y l₂ * (Y l₃)⁻¹ * (Y l₄)⁻¹)).trace

variable {l₁ l₂ l₃ l₄ : ι}

omit [Fintype ι] in
/-- **The trace of a loop of four different links is a sum of products of one-link entries.** -/
theorem loopTr_expand (h12 : l₁ ≠ l₂) (h13 : l₁ ≠ l₃) (h14 : l₁ ≠ l₄) (h23 : l₂ ≠ l₃) (h24 : l₂ ≠ l₄)
    (h34 : l₃ ≠ l₄) (Y : ι → G.El) :
    loopTr G l₁ l₂ l₃ l₄ Y =
      ∑ x : Fin G.repDim × Fin G.repDim × Fin G.repDim × Fin G.repDim,
        ∏ p ∈ ({l₁, l₂, l₃, l₄} : Finset ι), loopEntry G l₁ l₂ l₃ x p (Y p) := by
  have hprod : ∀ x : Fin G.repDim × Fin G.repDim × Fin G.repDim × Fin G.repDim,
      ∏ p ∈ ({l₁, l₂, l₃, l₄} : Finset ι), loopEntry G l₁ l₂ l₃ x p (Y p) =
        G.mat (Y l₁) x.1 x.2.2.2 * G.mat (Y l₂) x.2.2.2 x.2.2.1 * G.mat (Y l₃)⁻¹ x.2.2.1 x.2.1 *
          G.mat (Y l₄)⁻¹ x.2.1 x.1 := by
    intro x
    rw [Finset.prod_insert (by simp [h12, h13, h14]), Finset.prod_insert (by simp [h23, h24]),
      Finset.prod_insert (by simp [h34]), Finset.prod_singleton]
    simp only [loopEntry, h12.symm, h13.symm, h23.symm, h14.symm, h24.symm, h34.symm, ↓reduceIte]
    ring
  simp_rw [hprod]
  unfold loopTr
  simp only [Gauge.mat_mul, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul,
    Fintype.sum_prod_type]

omit [Fintype ι] in
lemma continuous_loopEntry (l₁ l₂ l₃ : ι) (x : Fin G.repDim × Fin G.repDim × Fin G.repDim × Fin G.repDim)
    (p : ι) : Continuous (loopEntry G l₁ l₂ l₃ x p) := by
  unfold loopEntry
  split_ifs
  · exact G.continuous_mat.matrix_elem _ _
  · exact G.continuous_mat.matrix_elem _ _
  · exact (G.continuous_mat.comp continuous_inv).matrix_elem _ _
  · exact (G.continuous_mat.comp continuous_inv).matrix_elem _ _

omit [Fintype ι] in
/-- Each one-link factor of the loop is an eigenfunction of the one-link kinetic step. -/
lemma kinetic_loopEntry (hirr : ScalarCommutant G) {β : ℝ} (hβ : 0 ≤ β) (l₁ l₂ l₃ : ι)
    (x : Fin G.repDim × Fin G.repDim × Fin G.repDim × Fin G.repDim) (p : ι) (h : G.El) :
    ∫ g, (linkWeight G β (h * g⁻¹) : ℂ) * loopEntry G l₁ l₂ l₃ x p g ∂G.probHaar =
      ((linkZ G β * letter G β : ℝ) : ℂ) * loopEntry G l₁ l₂ l₃ x p h := by
  unfold loopEntry
  split_ifs
  · exact kinetic_entry G hirr hβ h _ _
  · exact kinetic_entry G hirr hβ h _ _
  · exact kinetic_entry_inv G hirr hβ h _ _
  · exact kinetic_entry_inv G hirr hβ h _ _

/-- **The trace of a loop of four different links is an eigenfunction of the kinetic step, with eigenvalue
`letter⁴` relative to the vacuum.** -/
theorem kinetic_loop (hirr : ScalarCommutant G) {β : ℝ} (hβ : 0 ≤ β) (h12 : l₁ ≠ l₂) (h13 : l₁ ≠ l₃)
    (h14 : l₁ ≠ l₄) (h23 : l₂ ≠ l₃) (h24 : l₂ ≠ l₄) (h34 : l₃ ≠ l₄) (h : ι → G.El) :
    ∫ Y : ι → G.El, (∏ p, (linkWeight G β (h p * (Y p)⁻¹) : ℂ)) * loopTr G l₁ l₂ l₃ l₄ Y
        ∂(Measure.pi fun _ : ι => G.probHaar) =
      (linkZ G β : ℂ) ^ Fintype.card ι * (letter G β : ℂ) ^ 4 * loopTr G l₁ l₂ l₃ l₄ h := by
  have hcard : ({l₁, l₂, l₃, l₄} : Finset ι).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
      Finset.card_insert_of_notMem (by simp [h23, h24]), Finset.card_insert_of_notMem (by simp [h34]),
      Finset.card_singleton]
  have hle : 4 ≤ Fintype.card ι := hcard ▸ Finset.card_le_univ _
  have hpow : (linkZ G β : ℂ) ^ Fintype.card ι =
      (linkZ G β : ℂ) ^ (Fintype.card ι - 4) * (linkZ G β : ℂ) ^ 4 := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  simp_rw [loopTr_expand G h12 h13 h14 h23 h24 h34, Finset.mul_sum]
  rw [integral_finsetSum _ (fun x _ => ?_)]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [kinetic_monomial]
    simp_rw [kinetic_loopEntry G hirr hβ]
    rw [Finset.prod_mul_distrib, Finset.prod_const, hcard, hpow]
    push_cast
    ring
  · apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    exact (continuous_finsetProd _ fun p _ => Complex.continuous_ofReal.comp
        ((continuous_linkWeight G β).comp (continuous_const.mul (continuous_apply p).inv))).mul
      (continuous_finsetProd _ fun p _ => (continuous_loopEntry G l₁ l₂ l₃ x p).comp (continuous_apply p))

end Product

/-! ### The slice: a spatial plaquette is a letter of the kinetic step -/

section Slice

open YM.Lattice YM.Slice

variable {n : Side} (a : Axis)

/-- The transfer weight with separate couplings: `βs` for the spatial plaquettes (the potential of a slice) and
`βt` for the temporal ones (the kinetic step between slices). -/
def weight2 (βs βt : ℝ) (X Y : Leaf G a n) (u : Thread G a n) : ℝ :=
  Real.exp (-βs * potential a X / 2) * Real.exp (-βt * transition a X Y u) *
    Real.exp (-βs * potential a Y / 2)

/-- At equal couplings it is the submission's weight. -/
theorem weight2_same (β : ℝ) (X Y : Leaf G a n) (u : Thread G a n) :
    weight2 G a β β X Y u = Slice.weight a β X Y u := rfl

/-- At zero spatial coupling it is the kinetic step alone. -/
theorem weight2_zero (βt : ℝ) (X Y : Leaf G a n) (u : Thread G a n) :
    weight2 G a 0 βt X Y u = Real.exp (-βt * transition a X Y u) := by
  simp [weight2]

/-- The kinetic step is a product over the links of the slice of one-link weights. -/
lemma exp_transition (β : ℝ) (X Y : Leaf G a n) (u : Thread G a n) :
    Real.exp (-β * transition a X Y u) = ∏ p, linkWeight G β (connect a X Y u p) := by
  unfold transition linkWeight
  rw [Finset.mul_sum, Real.exp_sum]

/-- The temporal link is a gauge transformation of the earlier slice. -/
lemma linkWeight_connect (β : ℝ) (X Y : Leaf G a n) (u : Thread G a n) (p : Tile a n) :
    linkWeight G β (connect a X Y u p) = linkWeight G β (repaint a X u⁻¹ p * (Y p)⁻¹) := by
  rw [← linkWeight_conj' G β (u p.1) (connect a X Y u p)]
  congr 1
  simp only [connect, repaint, Pi.inv_apply, inv_inv]
  group

lemma forward_comm (x : Row a n) (b c : Flat a) :
    forward a (forward a x b) c = forward a (forward a x c) b := by
  unfold forward
  abel

/-- A gauge transformation conjugates the holonomy of a spatial plaquette. -/
lemma smallLoop_repaint (X : Leaf G a n) (u : Thread G a n) (f : SmallFace a n) :
    smallLoop a (repaint a X u) f = u f.1 * smallLoop a X f * (u f.1)⁻¹ := by
  obtain ⟨x, ⟨b, c⟩, hb⟩ := f
  simp [smallLoop, repaint, forward_comm a x b c, mul_assoc]

/-- The trace of a spatial plaquette is gauge invariant. -/
lemma trace_smallLoop_repaint (X : Leaf G a n) (u : Thread G a n) (f : SmallFace a n) :
    (G.mat (smallLoop a (repaint a X u) f)).trace = (G.mat (smallLoop a X f)).trace := by
  rw [smallLoop_repaint, Gauge.mat_mul, Gauge.mat_mul, Gauge.mat_inv, Matrix.trace_mul_cycle,
    Gauge.mat_star_mul, one_mul]

/-- On a torus of side at least two a step moves a site. -/
lemma forward_ne (hn : 1 < n.val) (x : Row a n) (c : Flat a) : forward a x c ≠ x := by
  haveI : Fact (1 < n.val) := ⟨hn⟩
  intro h
  have h1 := congr_fun h c
  simp [forward] at h1

/-- **A spatial plaquette is a letter of the kinetic step, of weight `letter⁴`.** On a torus of side at least two,
for an irreducible defining representation and every temporal gauge field `u`, the trace of the holonomy of a
spatial plaquette is an eigenfunction of the kinetic step, with eigenvalue `letter β ^ 4` relative to the vacuum
`linkZ β ^ #links`. -/
theorem kinetic_plaquette (hirr : ScalarCommutant G) {β : ℝ} (hβ : 0 ≤ β) (hn : 1 < n.val)
    (X : Leaf G a n) (u : Thread G a n) (f : SmallFace a n) :
    ∫ Y, (Real.exp (-β * transition a X Y u) : ℂ) * (G.mat (smallLoop a Y f)).trace ∂(trans n G a) =
      (linkZ G β : ℂ) ^ Fintype.card (Tile a n) * (letter G β : ℂ) ^ 4 *
        (G.mat (smallLoop a X f)).trace := by
  obtain ⟨x, ⟨b, c⟩, hb⟩ := f
  have hbc : b ≠ c := by
    rintro rfl
    exact lt_irrefl _ hb
  have hfb := forward_ne a hn x b
  have hfc := forward_ne a hn x c
  have key := kinetic_loop G hirr hβ (l₁ := ((x, b) : Tile a n)) (l₂ := (forward a x b, c))
    (l₃ := (forward a x c, b)) (l₄ := (x, c))
    (fun h => hbc (Prod.mk.inj h).2) (fun h => hfc (Prod.mk.inj h).1.symm) (fun h => hbc (Prod.mk.inj h).2)
    (fun h => hbc (Prod.mk.inj h).2.symm) (fun h => hfb (Prod.mk.inj h).1)
    (fun h => hbc (Prod.mk.inj h).2) (repaint a X u⁻¹)
  rw [← trace_smallLoop_repaint G a X u⁻¹ (x, ⟨(b, c), hb⟩)]
  have e : ∀ Y : Leaf G a n,
      (Real.exp (-β * transition a X Y u) : ℂ) * (G.mat (smallLoop a Y (x, ⟨(b, c), hb⟩))).trace =
        (∏ p, (linkWeight G β (repaint a X u⁻¹ p * (Y p)⁻¹) : ℂ)) *
          loopTr G ((x, b) : Tile a n) (forward a x b, c) (forward a x c, b) (x, c) Y := fun Y => by
    rw [exp_transition, Complex.ofReal_prod]
    simp_rw [linkWeight_connect]
    rfl
  simp_rw [e]
  exact key

/-- The vacuum of the kinetic step: `linkZ β ^ #links`, for every temporal gauge field. -/
theorem kinetic_vacuum (β : ℝ) (X : Leaf G a n) (u : Thread G a n) :
    ∫ Y, (Real.exp (-β * transition a X Y u) : ℂ) ∂(trans n G a) =
      (linkZ G β : ℂ) ^ Fintype.card (Tile a n) := by
  have key := kinetic_const G β (ι := Tile a n) (repaint a X u⁻¹)
  have e : ∀ Y : Leaf G a n, (Real.exp (-β * transition a X Y u) : ℂ) =
      ∏ p, (linkWeight G β (repaint a X u⁻¹ p * (Y p)⁻¹) : ℂ) := fun Y => by
    rw [exp_transition, Complex.ofReal_prod]
    simp_rw [linkWeight_connect]
  simp_rw [e]
  exact key

/-- **The same, for the transfer weight at zero spatial coupling.** -/
theorem weight2_plaquette (hirr : ScalarCommutant G) {βt : ℝ} (hβ : 0 ≤ βt) (hn : 1 < n.val)
    (X : Leaf G a n) (u : Thread G a n) (f : SmallFace a n) :
    ∫ Y, (weight2 G a 0 βt X Y u : ℂ) * (G.mat (smallLoop a Y f)).trace ∂(trans n G a) =
      (letter G βt : ℂ) ^ 4 * (G.mat (smallLoop a X f)).trace *
        ∫ Y, (weight2 G a 0 βt X Y u : ℂ) ∂(trans n G a) := by
  simp_rw [weight2_zero]
  rw [kinetic_plaquette G a hirr hβ hn, kinetic_vacuum]
  ring

/-- The kinetic kernel: the kinetic step with the temporal gauge field integrated (the submission's `heat` at zero
spatial coupling). -/
def kin (β : ℝ) (X Y : Leaf G a n) : ℂ :=
  ∫ u, (Real.exp (-β * transition a X Y u) : ℂ) ∂(threads n G a)

/-- **A spatial plaquette is a letter of the kinetic kernel, of weight `letter⁴`.** -/
theorem kin_plaquette (hirr : ScalarCommutant G) {β : ℝ} (hβ : 0 ≤ β) (hn : 1 < n.val)
    (X : Leaf G a n) (f : SmallFace a n) :
    ∫ Y, kin G a β X Y * (G.mat (smallLoop a Y f)).trace ∂(trans n G a) =
      (linkZ G β : ℂ) ^ Fintype.card (Tile a n) * (letter G β : ℂ) ^ 4 *
        (G.mat (smallLoop a X f)).trace := by
  have hT : Continuous fun p : Leaf G a n × Thread G a n => transition a X p.1 p.2 := by
    unfold transition connect
    fun_prop
  have hL : Continuous fun p : Leaf G a n × Thread G a n => (G.mat (smallLoop a p.1 f)).trace :=
    ((G.continuous_mat.comp (small_con a f)).matrix_trace).comp continuous_fst
  have hc : Continuous fun p : Leaf G a n × Thread G a n =>
      (Real.exp (-β * transition a X p.1 p.2) : ℂ) * (G.mat (smallLoop a p.1 f)).trace :=
    (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul hT))).mul hL
  have hi : Integrable (Function.uncurry fun (Y : Leaf G a n) (u : Thread G a n) =>
      (Real.exp (-β * transition a X Y u) : ℂ) * (G.mat (smallLoop a Y f)).trace)
      ((trans n G a).prod (threads n G a)) := by
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    exact hc
  calc ∫ Y, kin G a β X Y * (G.mat (smallLoop a Y f)).trace ∂(trans n G a)
      = ∫ Y, ∫ u, (Real.exp (-β * transition a X Y u) : ℂ) * (G.mat (smallLoop a Y f)).trace
          ∂(threads n G a) ∂(trans n G a) := by
        unfold kin
        simp_rw [← integral_mul_const]
    _ = ∫ u, ∫ Y, (Real.exp (-β * transition a X Y u) : ℂ) * (G.mat (smallLoop a Y f)).trace
          ∂(trans n G a) ∂(threads n G a) := integral_integral_swap hi
    _ = ∫ _u : Thread G a n, (linkZ G β : ℂ) ^ Fintype.card (Tile a n) * (letter G β : ℂ) ^ 4 *
          (G.mat (smallLoop a X f)).trace ∂(threads n G a) := by
        apply integral_congr_ae
        filter_upwards with u
        exact kinetic_plaquette G a hirr hβ hn X u f
    _ = _ := by simp

end Slice

end YangMills.PlaquetteLetter
