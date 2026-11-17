import Mathlib
import YMGap.FiniteVolumeGap

/-!
# The transfer step as a spectral triple in the vacuum's frame (2026-11-17)

Tom, on `KerrOrbits` and `BlockRoute`: "so this is like the spectral triple from connes"; "what if it was.. the same
thing"; "Yes, write it"; "we have the ref in the thesis final folder".

## Where this comes from

Read for this, in full: Connes, Consani, Moscovici, *Zeta spectral triples* (arXiv:2511.22755;
`thesis_final/Refs/_inbox/ccm2025_zeta_spectral_triples.md`), and the thesis's own two notes on the subject,
`thesis_final/05_brandt_hamiltonian/spectral_triple_propagation_2026-09-12.md` and
`thesis_final/16_riemann_hypothesis/SPECTRAL_TRIPLE_REENTRY_2026-09-12.md`.

The thesis already has the construction in the form used here. Its finite real Brandt-graph triple has algebra the
functions on the vertices, Hilbert space the functions on the vertices plus the functions on the oriented edges,
operator the incidence differential and its adjoint, and `D² = 3·1 − B₂(167)` on the vertices: the photon's
eigenvalue minus the step. Its re-entry note assembles the Weil form the same way from a positive ground state `φ`:
the shift differential `(d_u f)(w) = √(φ(w)φ(w+u)) (f(w+u) − f(w))`, the weighted jump energy `‖d_u f‖²`, and the
statement that the Riemann hypothesis is the inequality `D_Φ(f) ≥ ⅛ Var_ν(f)` (`PolyaGap`, in the rh Lean): a
Poincaré inequality for the jump energy in the measure of the ground state. In the paper the Hilbert space is the
Weil form minus its least eigenvalue, modulo the least eigenvector `ξ` (their Theorem 5.10 (i)), and the two steps
they list as missing are that `ξ` is simple and even, and a convergence.

The transfer step of a lattice gauge theory has the same three ingredients, with the vacuum as the ground state.

## What is here

**1. A finite space** (a symmetric kernel `k`, a vector `Ω` with `Σ_y k(x,y) Ω(y) = λ Ω(x)`).

* `cond k Ω x y = Ω x · k x y · Ω y`: the conductance of the pair `(x, y)`; `d f x y = f y − f x`: the incidence
  differential; `energy k Ω f = ½ Σ cond · (d f)²`: its square norm on the pairs; `form k v = Σ v k v`.
* `d_mul`: `d (a f) = a(source) · d f + d a · f(target)`: the commutator of the differential with a function is
  multiplication by its jump.
* **`energy_eq`**: `energy k Ω f = λ Σ Ω² f² − form k (f Ω)`: on the vertices, in the vacuum's frame, the square of
  the operator is `λ − (the step)`. (The thesis's `D² = 3 − B₂`.)
* `energy_nonneg`, `energy_add_const`: for `k ≥ 0`, `Ω ≥ 0` the energy is nonnegative; constants have none.
* **`gap_iff_poincare`**: for `Ω > 0`, "the form of the step is at most `κλ` on the vectors orthogonal to `Ω`" is
  the same statement as "`(1 − κ) λ Σ Ω² f² ≤ energy f` for every `f` with `Σ Ω² f = 0`".
  **`poincare_variance`**: the second form, for every `f`, with the variance in the measure `Ω²`:
  `(1 − κ) λ (Σ Ω² f² − (Σ Ω² f)² / Σ Ω²) ≤ energy f`. The shape of `PolyaGap`.

**2. Their slice** (`heat`, the measure `trans` on `Leaf`, a continuous `Ω` with `transfer Ω = λ Ω`).

* `formR`: the form of the kernel on a real function, as an integral over pairs (`formR_eq_re`: it is the real
  part of the form used in `EigenRatio` and `FiniteVolumeGap`). `sliceEnergy`: the jump energy
  `½ ∬ Ω(X) heat(X, Y) Ω(Y) (f(Y) − f(X))²`.
* `sliceEnergy_nonneg`.
* **`sliceEnergy_eq`**: `sliceEnergy Ω f = λ ∫ Ω² f² − formR (f Ω)`.
* **`slice_gap_iff_poincare`**: for `Ω > 0`, the gap of the step on the continuous functions orthogonal to `Ω`, with
  ratio `κ`, is the Poincaré inequality `(1 − κ) λ ∫ Ω² f² ≤ sliceEnergy Ω f` on the continuous `f` with
  `∫ Ω² f = 0`.

## The reading, and what is and is not established by this file

| Connes | here |
|---|---|
| algebra | the functions on a time slice, acting on the pairs by their value at the earlier slice |
| Hilbert space | functions on slices in the measure `Ω²`, plus functions on pairs of slices in the measure `cond` |
| operator | the incidence differential `d` and its adjoint; `D² = λ − (step)` on the slices (`sliceEnergy_eq`) |
| bounded commutator | `[d, a]` is the jump `a(Y) − a(X)` (`d_mul`) |
| the form minus its minimum, modulo the minimiser | `λ − (step)`, modulo the vacuum |
| "simple, even" (their first missing step) | the vacuum is a positive eigenfunction: proved in every finite volume (`FiniteVolumeGap.exists_positive_eigenfunction`) |
| the trace | `periodZ N`, the limit of `Σ λ_iᴺ` (`SliceGaussLaw.slice_spectrum`) |

Established: the two identities and the two equivalences above. The mass gap in this language is a Poincaré
inequality for the jump energy in the vacuum's measure, with a constant that does not depend on the volume; the
statement on the Riemann side has the same form with the constant `⅛`.

Not established. The equivalences are restatements: the Poincaré form is not weaker than the gap of the step.
The Hilbert space and the operator are not packaged as Lean structures, and the operator conditions of a spectral
triple (closure, compact resolvent) are not checked. The inequality in a finite volume and the join to `TimeDefectRoute.SliceRatio` are not in this file; since
2026-11-17 they are in `YMGap/TripleRatio.lean` (`slice_poincare`; `eigenvalue_le_of_poincare`,
`sliceRatio_of_quadPoincare`, where the join is made on the quadrature matrices). That the
operator of the paper (whose spectrum would be the zeros) and this one are the same operator is not a statement of
this file.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.SpectralTriple

open MeasureTheory YM YM.Lattice YM.Slice Function
open YangMills.LatticeLetter YangMills.PlaquetteLetter YangMills.PlaquetteDecay YangMills.LetterFlip
open YangMills.SliceTensor YangMills.SliceGaussLaw YangMills.KineticSlice YangMills.FirstEigenvalue
open YangMills.EigenRatio YangMills.FiniteVolumeGap

/-! ## 1. A finite space -/

section Graph

variable {ι : Type*} [Fintype ι]

/-- The conductance of the pair `(x, y)` in the frame of `Ω`. -/
def cond (k : ι → ι → ℝ) (Ω : ι → ℝ) (x y : ι) : ℝ := Ω x * k x y * Ω y

/-- The incidence differential: the jump of a function across a pair. -/
def d (f : ι → ℝ) (x y : ι) : ℝ := f y - f x

/-- The jump energy: the square norm of `d f` on the pairs, each pair counted with half its conductance. -/
def energy (k : ι → ι → ℝ) (Ω f : ι → ℝ) : ℝ := ∑ x, ∑ y, 1 / 2 * (cond k Ω x y * d f x y ^ 2)

/-- The form of the step. -/
def form (k : ι → ι → ℝ) (v : ι → ℝ) : ℝ := ∑ x, ∑ y, v x * k x y * v y

/-- **The commutator of the differential with a function is its jump**: `d (a f) = a(x) d f + (d a) f(y)`. -/
lemma d_mul (a f : ι → ℝ) (x y : ι) : d (fun z => a z * f z) x y = a x * d f x y + d a x y * f y := by
  unfold d; ring

lemma d_add_const (f : ι → ℝ) (c : ℝ) (x y : ι) : d (fun z => f z + c) x y = d f x y := by
  unfold d; ring

/-- Constants have no energy: the energy does not change when a constant is added. -/
theorem energy_add_const (k : ι → ι → ℝ) (Ω f : ι → ℝ) (c : ℝ) :
    energy k Ω (fun z => f z + c) = energy k Ω f := by
  unfold energy
  simp only [d_add_const]

/-- The energy is nonnegative for a nonnegative kernel and a nonnegative `Ω`. -/
theorem energy_nonneg {k : ι → ι → ℝ} {Ω : ι → ℝ} (hk : ∀ x y, 0 ≤ k x y) (hΩ : ∀ x, 0 ≤ Ω x) (f : ι → ℝ) :
    0 ≤ energy k Ω f := by
  unfold energy cond
  refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_
  have h1 : 0 ≤ Ω x * k x y * Ω y := mul_nonneg (mul_nonneg (hΩ x) (hk x y)) (hΩ y)
  have h2 : 0 ≤ d f x y ^ 2 := sq_nonneg _
  have := mul_nonneg h1 h2
  linarith

/-- **On the vertices, in the frame of `Ω`, the square of the operator is `λ` minus the step**:
`energy k Ω f = λ Σ Ω² f² − form k (f Ω)`. -/
theorem energy_eq {k : ι → ι → ℝ} {Ω : ι → ℝ} {lam : ℝ} (hs : ∀ x y, k x y = k y x)
    (hΩ : ∀ x, ∑ y, k x y * Ω y = lam * Ω x) (f : ι → ℝ) :
    energy k Ω f = lam * ∑ x, Ω x ^ 2 * f x ^ 2 - form k (fun x => f x * Ω x) := by
  have hA : ∑ x, ∑ y, cond k Ω x y * f x ^ 2 = lam * ∑ x, Ω x ^ 2 * f x ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have e : ∑ y, cond k Ω x y * f x ^ 2 = Ω x * f x ^ 2 * ∑ y, k x y * Ω y := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by unfold cond; ring
    rw [e, hΩ x]; ring
  have hB : ∑ x, ∑ y, cond k Ω x y * f y ^ 2 = lam * ∑ x, Ω x ^ 2 * f x ^ 2 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have e : ∑ x, cond k Ω x y * f y ^ 2 = Ω y * f y ^ 2 * ∑ x, k y x * Ω x := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by unfold cond; rw [hs x y]; ring
    rw [e, hΩ y]; ring
  have hC : form k (fun x => f x * Ω x) = ∑ x, ∑ y, cond k Ω x y * (f x * f y) := by
    unfold form cond
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  have hE : energy k Ω f =
      1 / 2 * ∑ x, ∑ y, cond k Ω x y * f x ^ 2 + 1 / 2 * ∑ x, ∑ y, cond k Ω x y * f y ^ 2 -
        ∑ x, ∑ y, cond k Ω x y * (f x * f y) := by
    have e : energy k Ω f = ∑ x, ∑ y, (1 / 2 * (cond k Ω x y * f x ^ 2) + 1 / 2 * (cond k Ω x y * f y ^ 2) -
        cond k Ω x y * (f x * f y)) := by
      unfold energy d
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    rw [e]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hE, hA, hB, hC]; ring

/-- **The gap of the step is a Poincaré inequality for the jump energy.** For `Ω > 0`: the form of the step is at
most `κλ` times the square norm on the vectors orthogonal to `Ω`, exactly when
`(1 − κ) λ Σ Ω² f² ≤ energy f` for every `f` of mean zero in the measure `Ω²`. -/
theorem gap_iff_poincare {k : ι → ι → ℝ} {Ω : ι → ℝ} {lam : ℝ} (hs : ∀ x y, k x y = k y x)
    (hpos : ∀ x, 0 < Ω x) (hΩ : ∀ x, ∑ y, k x y * Ω y = lam * Ω x) (κ : ℝ) :
    (∀ v : ι → ℝ, ∑ x, v x * Ω x = 0 → form k v ≤ κ * lam * ∑ x, v x ^ 2) ↔
      (∀ f : ι → ℝ, ∑ x, Ω x ^ 2 * f x = 0 →
        (1 - κ) * lam * ∑ x, Ω x ^ 2 * f x ^ 2 ≤ energy k Ω f) := by
  constructor
  · intro h f hf
    have h1 : ∑ x, (f x * Ω x) * Ω x = 0 := by
      rw [← hf]; exact Finset.sum_congr rfl fun x _ => by ring
    have h2 : ∑ x, (f x * Ω x) ^ 2 = ∑ x, Ω x ^ 2 * f x ^ 2 :=
      Finset.sum_congr rfl fun x _ => by ring
    have h3 := h (fun x => f x * Ω x) h1
    rw [h2] at h3
    rw [energy_eq hs hΩ f]
    linarith
  · intro h v hv
    have e : (fun x => v x / Ω x * Ω x) = v := by
      funext x; exact div_mul_cancel₀ _ (hpos x).ne'
    have h1 : ∑ x, Ω x ^ 2 * (v x / Ω x) = 0 := by
      rw [← hv]
      exact Finset.sum_congr rfl fun x _ => by
        have := (hpos x).ne'
        field_simp
    have h2 : ∑ x, Ω x ^ 2 * (v x / Ω x) ^ 2 = ∑ x, v x ^ 2 :=
      Finset.sum_congr rfl fun x _ => by
        have := (hpos x).ne'
        field_simp
    have h3 := h (fun x => v x / Ω x) h1
    rw [energy_eq hs hΩ, e, h2] at h3
    linarith

/-- **The Poincaré inequality with the variance**, for every `f`: from the form for functions of mean zero. -/
theorem poincare_variance [Nonempty ι] {k : ι → ι → ℝ} {Ω : ι → ℝ} {lam κ : ℝ} (hpos : ∀ x, 0 < Ω x)
    (h : ∀ f : ι → ℝ, ∑ x, Ω x ^ 2 * f x = 0 → (1 - κ) * lam * ∑ x, Ω x ^ 2 * f x ^ 2 ≤ energy k Ω f)
    (f : ι → ℝ) :
    (1 - κ) * lam * (∑ x, Ω x ^ 2 * f x ^ 2 - (∑ x, Ω x ^ 2 * f x) ^ 2 / ∑ x, Ω x ^ 2) ≤ energy k Ω f := by
  have hS : 0 < ∑ x, Ω x ^ 2 := Finset.sum_pos (fun x _ => pow_pos (hpos x) 2) Finset.univ_nonempty
  set S := ∑ x, Ω x ^ 2 with hSdef
  set A := ∑ x, Ω x ^ 2 * f x with hA
  set m := A / S with hm
  have e1 : ∑ x, Ω x ^ 2 * (f x + -m) = A - m * S := by
    have : ∀ x, Ω x ^ 2 * (f x + -m) = Ω x ^ 2 * f x - m * Ω x ^ 2 := fun x => by ring
    simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rfl
  have h0 : ∑ x, Ω x ^ 2 * (f x + -m) = 0 := by
    rw [e1, hm]; field_simp; ring
  have e2 : ∑ x, Ω x ^ 2 * (f x + -m) ^ 2 = ∑ x, Ω x ^ 2 * f x ^ 2 - 2 * m * A + m ^ 2 * S := by
    have : ∀ x, Ω x ^ 2 * (f x + -m) ^ 2 =
        Ω x ^ 2 * f x ^ 2 - 2 * m * (Ω x ^ 2 * f x) + m ^ 2 * Ω x ^ 2 := fun x => by ring
    simp only [this, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rfl
  have h1 := h (fun x => f x + -m) h0
  rw [energy_add_const, e2] at h1
  have e3 : ∑ x, Ω x ^ 2 * f x ^ 2 - 2 * m * A + m ^ 2 * S = ∑ x, Ω x ^ 2 * f x ^ 2 - A ^ 2 / S := by
    rw [hm]; field_simp; ring
  rw [e3] at h1
  exact h1

end Graph

/-! ## 2. Their slice -/

section Slice

variable (G : Gauge) {n : Side} (a : Axis)

/-- The form of the kernel on a real function, as an integral over pairs of slices. -/
def formR (β : ℝ) (g : Leaf G a n → ℝ) : ℝ :=
  ∫ p, g p.1 * heatR G a β p.1 p.2 * g p.2 ∂((trans n G a).prod (trans n G a))

/-- It is the real part of the form of the submission's kernel. -/
lemma formR_eq_re (β : ℝ) {g : Leaf G a n → ℝ} (hg : Continuous g) :
    (∫ X, ∫ Y, (g X : ℂ) * heat a β X Y * (g Y : ℂ) ∂(trans n G a) ∂(trans n G a)).re = formR G a β g :=
  re_form_eq G a β hg

/-- The jump energy on the slice, in the frame of `Ω`:
`½ ∬ Ω(X) heat(X, Y) Ω(Y) (f(Y) − f(X))²`. -/
def sliceEnergy (β : ℝ) (Ω f : Leaf G a n → ℝ) : ℝ :=
  ∫ p, 1 / 2 * (Ω p.1 * heatR G a β p.1 p.2 * Ω p.2 * (f p.2 - f p.1) ^ 2)
    ∂((trans n G a).prod (trans n G a))

/-- The jump energy is nonnegative for a nonnegative `Ω`. -/
theorem sliceEnergy_nonneg (β : ℝ) {Ω : Leaf G a n → ℝ} (hΩ0 : ∀ X, 0 ≤ Ω X) (f : Leaf G a n → ℝ) :
    0 ≤ sliceEnergy G a β Ω f := by
  unfold sliceEnergy
  refine integral_nonneg fun p => ?_
  have h1 : 0 ≤ Ω p.1 * heatR G a β p.1 p.2 * Ω p.2 :=
    mul_nonneg (mul_nonneg (hΩ0 _) (heatR_nonneg G a β p.1 p.2)) (hΩ0 _)
  have := mul_nonneg h1 (sq_nonneg (f p.2 - f p.1))
  show (0 : ℝ) ≤ 1 / 2 * (Ω p.1 * heatR G a β p.1 p.2 * Ω p.2 * (f p.2 - f p.1) ^ 2)
  linarith

/-- **On the slices, in the vacuum's frame, the square of the operator is `λ` minus the transfer step**:
`sliceEnergy Ω f = λ ∫ Ω² f² − formR (f Ω)`. -/
theorem sliceEnergy_eq (β : ℝ) {Ω f : Leaf G a n → ℝ} (hΩc : Continuous Ω) (hf : Continuous f) {lam : ℝ}
    (hΩ : ∀ X, transfer a β (fun Y => (Ω Y : ℂ)) X = ((lam * Ω X : ℝ) : ℂ)) :
    sliceEnergy G a β Ω f =
      lam * ∫ X, Ω X ^ 2 * f X ^ 2 ∂(trans n G a) - formR G a β (fun X => f X * Ω X) := by
  have hrow : ∀ X : Leaf G a n, ∫ Y, heatR G a β X Y * Ω Y ∂(trans n G a) = lam * Ω X := by
    intro X
    have h := hΩ X
    rw [transfer_ofReal] at h
    exact Complex.ofReal_injective h
  have cH := continuous_heatR G (n := n) a β
  have cΩ1 : Continuous fun p : Leaf G a n × Leaf G a n => Ω p.1 := hΩc.comp continuous_fst
  have cΩ2 : Continuous fun p : Leaf G a n × Leaf G a n => Ω p.2 := hΩc.comp continuous_snd
  have cf1 : Continuous fun p : Leaf G a n × Leaf G a n => f p.1 := hf.comp continuous_fst
  have cf2 : Continuous fun p : Leaf G a n × Leaf G a n => f p.2 := hf.comp continuous_snd
  have c1 : Continuous fun p : Leaf G a n × Leaf G a n =>
      Ω p.1 * heatR G a β p.1 p.2 * Ω p.2 * f p.1 ^ 2 := ((cΩ1.mul cH).mul cΩ2).mul (cf1.pow 2)
  have c2 : Continuous fun p : Leaf G a n × Leaf G a n =>
      Ω p.1 * heatR G a β p.1 p.2 * Ω p.2 * f p.2 ^ 2 := ((cΩ1.mul cH).mul cΩ2).mul (cf2.pow 2)
  have c3 : Continuous fun p : Leaf G a n × Leaf G a n =>
      f p.1 * Ω p.1 * heatR G a β p.1 p.2 * (f p.2 * Ω p.2) := ((cf1.mul cΩ1).mul cH).mul (cf2.mul cΩ2)
  have i1 := integrable_compact ((trans n G a).prod (trans n G a)) c1
  have i2 := integrable_compact ((trans n G a).prod (trans n G a)) c2
  have i3 := integrable_compact ((trans n G a).prod (trans n G a)) c3
  have e0 : sliceEnergy G a β Ω f =
      ∫ p, (1 / 2 * (Ω p.1 * heatR G a β p.1 p.2 * Ω p.2 * f p.1 ^ 2) +
          1 / 2 * (Ω p.1 * heatR G a β p.1 p.2 * Ω p.2 * f p.2 ^ 2) -
          f p.1 * Ω p.1 * heatR G a β p.1 p.2 * (f p.2 * Ω p.2))
        ∂((trans n G a).prod (trans n G a)) := by
    unfold sliceEnergy
    congr 1
    funext p
    ring
  have hA : ∫ p, Ω p.1 * heatR G a β p.1 p.2 * Ω p.2 * f p.1 ^ 2 ∂((trans n G a).prod (trans n G a)) =
      lam * ∫ X, Ω X ^ 2 * f X ^ 2 ∂(trans n G a) := by
    rw [integral_prod _ i1]
    have hx : ∀ X : Leaf G a n, ∫ Y, Ω X * heatR G a β X Y * Ω Y * f X ^ 2 ∂(trans n G a) =
        lam * (Ω X ^ 2 * f X ^ 2) := by
      intro X
      have e1 : (fun Y : Leaf G a n => Ω X * heatR G a β X Y * Ω Y * f X ^ 2) =
          fun Y => (Ω X * f X ^ 2) * (heatR G a β X Y * Ω Y) := by
        funext Y
        ring
      rw [e1, integral_const_mul, hrow X]
      ring
    simp_rw [hx]
    rw [integral_const_mul]
  have hB : ∫ p, Ω p.1 * heatR G a β p.1 p.2 * Ω p.2 * f p.2 ^ 2 ∂((trans n G a).prod (trans n G a)) =
      lam * ∫ X, Ω X ^ 2 * f X ^ 2 ∂(trans n G a) := by
    rw [integral_prod_symm _ i2]
    have hy : ∀ Y : Leaf G a n, ∫ X, Ω X * heatR G a β X Y * Ω Y * f Y ^ 2 ∂(trans n G a) =
        lam * (Ω Y ^ 2 * f Y ^ 2) := by
      intro Y
      have e1 : (fun X : Leaf G a n => Ω X * heatR G a β X Y * Ω Y * f Y ^ 2) =
          fun X => (Ω Y * f Y ^ 2) * (heatR G a β Y X * Ω X) := by
        funext X
        rw [heatR_symm G a β X Y]
        ring
      rw [e1, integral_const_mul, hrow Y]
      ring
    simp_rw [hy]
    rw [integral_const_mul]
  have j1 : Integrable (fun p : Leaf G a n × Leaf G a n =>
      1 / 2 * (Ω p.1 * heatR G a β p.1 p.2 * Ω p.2 * f p.1 ^ 2)) ((trans n G a).prod (trans n G a)) :=
    i1.const_mul _
  have j2 : Integrable (fun p : Leaf G a n × Leaf G a n =>
      1 / 2 * (Ω p.1 * heatR G a β p.1 p.2 * Ω p.2 * f p.2 ^ 2)) ((trans n G a).prod (trans n G a)) :=
    i2.const_mul _
  have j12 : Integrable (fun p : Leaf G a n × Leaf G a n =>
      1 / 2 * (Ω p.1 * heatR G a β p.1 p.2 * Ω p.2 * f p.1 ^ 2) +
        1 / 2 * (Ω p.1 * heatR G a β p.1 p.2 * Ω p.2 * f p.2 ^ 2)) ((trans n G a).prod (trans n G a)) :=
    j1.add j2
  rw [e0, integral_sub j12 i3, integral_add j1 j2, integral_const_mul, integral_const_mul, hA, hB]
  unfold formR
  ring

/-- **The gap of the transfer step is a Poincaré inequality for the jump energy in the vacuum's measure.** For a
positive continuous `Ω` with `transfer Ω = λ Ω`: the form of the kernel is at most `κλ ∫ g²` on the continuous `g`
orthogonal to `Ω`, exactly when `(1 − κ) λ ∫ Ω² f² ≤ sliceEnergy Ω f` on the continuous `f` with `∫ Ω² f = 0`. -/
theorem slice_gap_iff_poincare (β : ℝ) {Ω : Leaf G a n → ℝ} (hΩc : Continuous Ω) (hpos : ∀ X, 0 < Ω X)
    {lam : ℝ} (hΩ : ∀ X, transfer a β (fun Y => (Ω Y : ℂ)) X = ((lam * Ω X : ℝ) : ℂ)) (κ : ℝ) :
    (∀ g : Leaf G a n → ℝ, Continuous g → ∫ X, g X * Ω X ∂(trans n G a) = 0 →
        formR G a β g ≤ κ * lam * ∫ X, g X ^ 2 ∂(trans n G a)) ↔
      (∀ f : Leaf G a n → ℝ, Continuous f → ∫ X, Ω X ^ 2 * f X ∂(trans n G a) = 0 →
        (1 - κ) * lam * ∫ X, Ω X ^ 2 * f X ^ 2 ∂(trans n G a) ≤ sliceEnergy G a β Ω f) := by
  constructor
  · intro h f hf h0
    have h1 : ∫ X, (f X * Ω X) * Ω X ∂(trans n G a) = 0 := by
      rw [← h0]
      congr 1
      funext X
      ring
    have h2 : ∫ X, (f X * Ω X) ^ 2 ∂(trans n G a) = ∫ X, Ω X ^ 2 * f X ^ 2 ∂(trans n G a) := by
      congr 1
      funext X
      ring
    have h3 := h (fun X => f X * Ω X) (hf.mul hΩc) h1
    rw [h2] at h3
    rw [sliceEnergy_eq G a β hΩc hf hΩ]
    linarith
  · intro h g hg h0
    have hfc : Continuous fun X => g X / Ω X := hg.div hΩc fun X => (hpos X).ne'
    have e : (fun X => g X / Ω X * Ω X) = g := by
      funext X
      exact div_mul_cancel₀ _ (hpos X).ne'
    have h1 : ∫ X, Ω X ^ 2 * (g X / Ω X) ∂(trans n G a) = 0 := by
      rw [← h0]
      congr 1
      funext X
      have := (hpos X).ne'
      field_simp
    have h2 : ∫ X, Ω X ^ 2 * (g X / Ω X) ^ 2 ∂(trans n G a) = ∫ X, g X ^ 2 ∂(trans n G a) := by
      congr 1
      funext X
      have := (hpos X).ne'
      field_simp
    have h3 := h (fun X => g X / Ω X) hfc h1
    rw [sliceEnergy_eq G a β hΩc hfc hΩ, e, h2] at h3
    linarith

end Slice

end YangMills.SpectralTriple

#print axioms YangMills.SpectralTriple.energy_eq
#print axioms YangMills.SpectralTriple.gap_iff_poincare
#print axioms YangMills.SpectralTriple.poincare_variance
#print axioms YangMills.SpectralTriple.sliceEnergy_eq
#print axioms YangMills.SpectralTriple.slice_gap_iff_poincare
