import Mathlib
import YMGap.SpectralTriple
import YMGap.OpeningSize
import YMGap.TimeDefectRoute

/-!
# The Poincaré inequality of the transfer step: proved in finite volume, joined to the ratio (2026-11-17)

Tom, on `YMGap/SpectralTriple.lean`: "prove the inequality in finite volume and join it to the ratio".

## Where this comes from

`SpectralTriple` states the gap of the transfer step as a Poincaré inequality for the jump energy in the vacuum's
measure, on a finite space and on the slice, and leaves two things unwritten: the inequality itself in a finite
volume, and the passage from it to `TimeDefectRoute.SliceRatio` (the ratio of the eigenvalues of every family of
finite spectra whose traces converge to the Wilson partition functions), which is the statement on a route.

## What is here

**1. The inequality on the slice, in every finite volume, with no hypothesis.**

* `cross_left`, `cross_right`, `formR_sub`, `integral_sq_sub`: the form of the kernel and the square norm on
  `g − sΩ`, for an eigenfunction `Ω`.
* **`slice_poincare`**: for `β ≥ 0` there are a positive continuous `Ω` and `λ > 0` with `transfer Ω = λΩ` and
  `e^{−2β·#links} · λ ∫Ω²f² ≤ sliceEnergy Ω f` for every continuous `f` with `∫Ω²f = 0`. (From
  `FiniteVolumeGap.finite_volume_gap`: a function orthogonal to `Ω` is moved to one orthogonal to the half weight
  by subtracting a multiple of `Ω`, which costs nothing in the form.)

**2. From the Poincaré inequality to the eigenvalues of a matrix.**

* `form_le_of_poincare`: on a finite space, with `Ω ≥ 0` and the kernel vanishing where `Ω` does, the Poincaré
  inequality with ratio `κ` gives the form of the step at most `κλ` on the real vectors orthogonal to `Ω`.
* `re_form_split`, `norm_sq_split`, `re_form_le_of_real`: the same for complex vectors, for a Hermitian matrix with
  real entries.
* **`eigenvalue_le_of_poincare`**: then every eigenvalue with an index other than that of a largest one is at most
  `κ` times the largest.

**3. From a decay of the time defect to the ratio of every family of spectra.**

* **`sliceRatio_of_defect_decay`**: if `defect N ≤ C κ^{N−1}` for every `N ≥ 1`, then `SliceRatio G β n r` for every
  `r` with `κ < r ≤ 1`.
* **`sliceRatio_finite_volume`**: `SliceRatio G β n r` for every `β ≥ 0` and every `r` with
  `1 − e^{−2β·#links} < r ≤ 1`, with no hypothesis (from `OpeningSize.defect_le_ratio_pow`). The finite-volume
  ratio, in the form the route uses.

**4. The join.** `quadKernel`: the real entries of a quadrature matrix of `heat` (`sample_eq`). `QuadPoincare`: the
Poincaré inequality of the triple on that matrix, in the frame of a nonnegative eigenvector, with ratio `κ`.
`SliceQuadPoincare`: the same along the quadratures the Lean uses, eventually.
**`defect_le_of_quadPoincare`**: then `defect N ≤ 2 e^{defect 1} κ^{N−1}`.
**`sliceRatio_of_quadPoincare`**: then `SliceRatio G β n r` for `κ < r ≤ 1`.

**5. To the terminal.** `FamilyQuadPoincare` (open): along the family, at every large lattice, the Poincaré
inequality on the quadrature matrices with a ratio below `exp(−Δ a_N)`.
`familySliceGapInput_of_quadPoincare`; **`jointExistenceWithGap_of_quadPoincare`** (with T7),
`jointExistenceWithGap_of_quadPoincare_thermal` (with T7c).

## What is and is not joined

Proved with no hypothesis: the Poincaré inequality on the slice in every finite volume, with the constant
`e^{−2β·#links}`; and the ratio `1 − e^{−2β·#links}` (up to any `r` above it) for every family of spectra. They
carry the same constant. The second is not derived from the first in this file: the Lean knows the Wilson
partition functions as limits of traces of quadrature matrices, so the join (part 4) is made where the trace is
known, on those matrices, and asks the Poincaré inequality of each matrix in the frame of its own eigenvector.

**Corrected on a second reading (2026-11-17; Tom: "can you think a little more carefully").** The first version of
this paragraph said two things that do not hold up.

* It said the passage from the inequality on the slice to the quadrature matrices is "of the kind of T7a" and left
  it. It is not out of reach; `YM/Analysis/Quadrature.lean` was not read when that was written. Their quadrature is
  integration against the map `Quad.map` (each point to the tag of its cell; `Quad.count`), so a quadrature matrix
  `M` is the step with the kernel `H(map x, map y)`, uniformly close to `H`. For a real vector `w` the function
  `g_w(x) = Σ_j H(x, x_j) √m_j w_j` is continuous, `M w` is its sample, and `∫ g_w Ω = λ ⟨w, v⟩` exactly, `v` the
  sample of `Ω` (the eigenfunction equation at the tags). So for `w ⟂ v` the inequality on the slice applies to
  `g_w` and gives `⟨w, M³ w⟩ ≤ κλ ⟨w, M² w⟩ + o(1) ‖w‖²`, the errors being quadrature errors of the two fixed
  kernels `∫ H(a, x) H(x, b)` and `∬ H(a, x) H(x, y) H(y, b)`, uniform in `(a, b)`. On the span of two eigenvectors
  this bounds every eigenvalue but the largest by `κλ + o(1)`, and the largest is at least `λ − o(1)` (the Rayleigh
  quotient at `v`). **Written in `YMGap/TripleJoin.lean`** (`eventually_ratio`, `sliceRatio_of_slicePoincare`,
  `sliceRatio_of_finite_volume_poincare`): `SliceRatio` follows from the inequality on the slice, and the
  finite-volume ratio from `slice_poincare`.
* It said `QuadPoincare` could not be proved for want of Perron's theorem. That theorem is not needed: for a
  positive semidefinite matrix with nonnegative entries the entrywise absolute value of a top eigenvector is again
  a top eigenvector (its Rayleigh quotient is at least as large), and for their kernel, which is positive, it is
  positive exactly on the cells of positive mass, where the matrix does not vanish. So on these matrices
  `QuadPoincare` with ratio `κ` is equivalent to "every other eigenvalue is at most `κ` times the largest" (one
  direction is `eigenvalue_le_of_poincare`; the other is not written). `FamilyQuadPoincare` is therefore
  `FamilySliceGap` on the quadrature spectra in other words, not a different input.

The constants are those of a finite volume: `1 − e^{−2β·#links}` tends to one with the volume. Nothing here is
uniform in the volume. The Poincaré form is a restatement of the gap; what it adds is the form in which two
inequalities of the record with a constant independent of the size are stated (the thesis's Brandt-graph triple,
`D² = 3 − B₂`, whose gap `(√2 − 1)²` off the photon is the Ramanujan bound; plan Line B), so that a comparison of
energy forms with such a reference is the way it could be used. No such comparison is made here.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.TripleRatio

open YangMills.SpectralTriple

/-! ## 1. The inequality on the slice, in every finite volume -/

section Slice

open MeasureTheory YM YM.Lattice YM.Slice Function
open YangMills.LatticeLetter YangMills.PlaquetteLetter YangMills.PlaquetteDecay YangMills.LetterFlip
open YangMills.SliceTensor YangMills.SliceGaussLaw YangMills.KineticSlice YangMills.FirstEigenvalue
open YangMills.EigenRatio YangMills.FiniteVolumeGap

variable (G : Gauge) {n : Side} (a : Axis)

lemma eigen_row (β : ℝ) {Ω : Leaf G a n → ℝ} {lam : ℝ}
    (hΩ : ∀ X, transfer a β (fun Y => (Ω Y : ℂ)) X = ((lam * Ω X : ℝ) : ℂ)) (X : Leaf G a n) :
    ∫ Y, heatR G a β X Y * Ω Y ∂(trans n G a) = lam * Ω X := by
  have h := hΩ X
  rw [transfer_ofReal] at h
  exact Complex.ofReal_injective h

/-- The form between `g` and the eigenfunction, the eigenfunction on the right. -/
lemma cross_left (β : ℝ) {Ω g : Leaf G a n → ℝ} (hΩc : Continuous Ω) (hg : Continuous g) {lam : ℝ}
    (hΩ : ∀ X, transfer a β (fun Y => (Ω Y : ℂ)) X = ((lam * Ω X : ℝ) : ℂ)) :
    ∫ p, g p.1 * heatR G a β p.1 p.2 * Ω p.2 ∂((trans n G a).prod (trans n G a)) =
      lam * ∫ X, g X * Ω X ∂(trans n G a) := by
  have cH := continuous_heatR G (n := n) a β
  have c : Continuous fun p : Leaf G a n × Leaf G a n => g p.1 * heatR G a β p.1 p.2 * Ω p.2 :=
    ((hg.comp continuous_fst).mul cH).mul (hΩc.comp continuous_snd)
  rw [integral_prod _ (integrable_compact _ c)]
  have hx : ∀ X : Leaf G a n, ∫ Y, g X * heatR G a β X Y * Ω Y ∂(trans n G a) = lam * (g X * Ω X) := by
    intro X
    have e1 : (fun Y : Leaf G a n => g X * heatR G a β X Y * Ω Y) =
        fun Y => g X * (heatR G a β X Y * Ω Y) := by
      funext Y
      ring
    rw [e1, integral_const_mul, eigen_row G a β hΩ X]
    ring
  simp_rw [hx]
  rw [integral_const_mul]

/-- The form between the eigenfunction and `g`, the eigenfunction on the left. -/
lemma cross_right (β : ℝ) {Ω g : Leaf G a n → ℝ} (hΩc : Continuous Ω) (hg : Continuous g) {lam : ℝ}
    (hΩ : ∀ X, transfer a β (fun Y => (Ω Y : ℂ)) X = ((lam * Ω X : ℝ) : ℂ)) :
    ∫ p, Ω p.1 * heatR G a β p.1 p.2 * g p.2 ∂((trans n G a).prod (trans n G a)) =
      lam * ∫ X, g X * Ω X ∂(trans n G a) := by
  have cH := continuous_heatR G (n := n) a β
  have c : Continuous fun p : Leaf G a n × Leaf G a n => Ω p.1 * heatR G a β p.1 p.2 * g p.2 :=
    ((hΩc.comp continuous_fst).mul cH).mul (hg.comp continuous_snd)
  rw [integral_prod_symm _ (integrable_compact _ c)]
  have hy : ∀ Y : Leaf G a n, ∫ X, Ω X * heatR G a β X Y * g Y ∂(trans n G a) = lam * (g Y * Ω Y) := by
    intro Y
    have e1 : (fun X : Leaf G a n => Ω X * heatR G a β X Y * g Y) =
        fun X => g Y * (heatR G a β Y X * Ω X) := by
      funext X
      rw [heatR_symm G a β X Y]
      ring
    rw [e1, integral_const_mul, eigen_row G a β hΩ Y]
    ring
  simp_rw [hy]
  rw [integral_const_mul]

/-- **The form on `g − sΩ`**: `formR (g − sΩ) = formR g − 2sλ∫gΩ + s²λ∫Ω²`. -/
lemma formR_sub (β : ℝ) {Ω g : Leaf G a n → ℝ} (hΩc : Continuous Ω) (hg : Continuous g) {lam : ℝ}
    (hΩ : ∀ X, transfer a β (fun Y => (Ω Y : ℂ)) X = ((lam * Ω X : ℝ) : ℂ)) (s : ℝ) :
    formR G a β (fun X => g X - s * Ω X) =
      formR G a β g - 2 * s * (lam * ∫ X, g X * Ω X ∂(trans n G a)) +
        s ^ 2 * (lam * ∫ X, Ω X ^ 2 ∂(trans n G a)) := by
  have cH := continuous_heatR G (n := n) a β
  have cg1 : Continuous fun p : Leaf G a n × Leaf G a n => g p.1 := hg.comp continuous_fst
  have cg2 : Continuous fun p : Leaf G a n × Leaf G a n => g p.2 := hg.comp continuous_snd
  have cΩ1 : Continuous fun p : Leaf G a n × Leaf G a n => Ω p.1 := hΩc.comp continuous_fst
  have cΩ2 : Continuous fun p : Leaf G a n × Leaf G a n => Ω p.2 := hΩc.comp continuous_snd
  have iA : Integrable (fun p : Leaf G a n × Leaf G a n => g p.1 * heatR G a β p.1 p.2 * g p.2) ((trans n G a).prod (trans n G a)) :=
    integrable_compact _ ((cg1.mul cH).mul cg2)
  have iB : Integrable (fun p : Leaf G a n × Leaf G a n => g p.1 * heatR G a β p.1 p.2 * Ω p.2) ((trans n G a).prod (trans n G a)) :=
    integrable_compact _ ((cg1.mul cH).mul cΩ2)
  have iC : Integrable (fun p : Leaf G a n × Leaf G a n => Ω p.1 * heatR G a β p.1 p.2 * g p.2) ((trans n G a).prod (trans n G a)) :=
    integrable_compact _ ((cΩ1.mul cH).mul cg2)
  have iD : Integrable (fun p : Leaf G a n × Leaf G a n => Ω p.1 * heatR G a β p.1 p.2 * Ω p.2) ((trans n G a).prod (trans n G a)) :=
    integrable_compact _ ((cΩ1.mul cH).mul cΩ2)
  have jB : Integrable (fun p : Leaf G a n × Leaf G a n => -s * (g p.1 * heatR G a β p.1 p.2 * Ω p.2))
      ((trans n G a).prod (trans n G a)) := iB.const_mul _
  have jC : Integrable (fun p : Leaf G a n × Leaf G a n => -s * (Ω p.1 * heatR G a β p.1 p.2 * g p.2))
      ((trans n G a).prod (trans n G a)) := iC.const_mul _
  have jD : Integrable (fun p : Leaf G a n × Leaf G a n => s ^ 2 * (Ω p.1 * heatR G a β p.1 p.2 * Ω p.2))
      ((trans n G a).prod (trans n G a)) := iD.const_mul _
  have jAB : Integrable (fun p : Leaf G a n × Leaf G a n =>
      g p.1 * heatR G a β p.1 p.2 * g p.2 + -s * (g p.1 * heatR G a β p.1 p.2 * Ω p.2))
      ((trans n G a).prod (trans n G a)) := iA.add jB
  have jCD : Integrable (fun p : Leaf G a n × Leaf G a n =>
      -s * (Ω p.1 * heatR G a β p.1 p.2 * g p.2) + s ^ 2 * (Ω p.1 * heatR G a β p.1 p.2 * Ω p.2))
      ((trans n G a).prod (trans n G a)) := jC.add jD
  have e0 : formR G a β (fun X => g X - s * Ω X) =
      ∫ p, ((g p.1 * heatR G a β p.1 p.2 * g p.2 + -s * (g p.1 * heatR G a β p.1 p.2 * Ω p.2)) +
          (-s * (Ω p.1 * heatR G a β p.1 p.2 * g p.2) + s ^ 2 * (Ω p.1 * heatR G a β p.1 p.2 * Ω p.2)))
        ∂((trans n G a).prod (trans n G a)) := by
    unfold formR
    congr 1
    funext p
    ring
  have hD : ∫ p, Ω p.1 * heatR G a β p.1 p.2 * Ω p.2 ∂((trans n G a).prod (trans n G a)) =
      lam * ∫ X, Ω X ^ 2 ∂(trans n G a) := by
    have e : (fun X : Leaf G a n => Ω X * Ω X) = fun X => Ω X ^ 2 := by
      funext X
      ring
    rw [cross_left G a β hΩc hΩc hΩ, e]
  rw [e0, integral_add jAB jCD, integral_add iA jB, integral_add jC jD, integral_const_mul,
    integral_const_mul, integral_const_mul, cross_left G a β hΩc hg hΩ, cross_right G a β hΩc hg hΩ, hD]
  unfold formR
  ring

/-- The square norm of `g − sΩ`. -/
lemma integral_sq_sub {Ω g : Leaf G a n → ℝ} (hΩc : Continuous Ω) (hg : Continuous g) (s : ℝ) :
    ∫ X, (g X - s * Ω X) ^ 2 ∂(trans n G a) =
      ∫ X, g X ^ 2 ∂(trans n G a) - 2 * s * ∫ X, g X * Ω X ∂(trans n G a) +
        s ^ 2 * ∫ X, Ω X ^ 2 ∂(trans n G a) := by
  have iA : Integrable (fun X : Leaf G a n => g X ^ 2) (trans n G a) :=
    integrable_compact _ (hg.pow 2)
  have iB : Integrable (fun X : Leaf G a n => g X * Ω X) (trans n G a) :=
    integrable_compact _ (hg.mul hΩc)
  have iD : Integrable (fun X : Leaf G a n => Ω X ^ 2) (trans n G a) :=
    integrable_compact _ (hΩc.pow 2)
  have jB : Integrable (fun X : Leaf G a n => -(2 * s) * (g X * Ω X)) (trans n G a) := iB.const_mul _
  have jD : Integrable (fun X : Leaf G a n => s ^ 2 * Ω X ^ 2) (trans n G a) := iD.const_mul _
  have jAB : Integrable (fun X : Leaf G a n => g X ^ 2 + -(2 * s) * (g X * Ω X)) (trans n G a) :=
    iA.add jB
  have e : (fun X : Leaf G a n => (g X - s * Ω X) ^ 2) =
      fun X => (g X ^ 2 + -(2 * s) * (g X * Ω X)) + s ^ 2 * Ω X ^ 2 := by
    funext X
    ring
  rw [e, integral_add jAB jD, integral_add iA jB, integral_const_mul, integral_const_mul]
  ring

/-- **The Poincaré inequality of the transfer step in a finite volume.** For `β ≥ 0`, over every spatial torus:
there are a positive continuous `Ω` and `λ > 0` with `transfer Ω = λ Ω` such that
`e^{−2β·#links} · λ ∫ Ω² f² ≤ sliceEnergy Ω f` for every continuous `f` with `∫ Ω² f = 0`. -/
theorem slice_poincare {β : ℝ} (hβ : 0 ≤ β) :
    ∃ (Ω : Leaf G a n → ℝ) (lam : ℝ), Continuous Ω ∧ (∀ X, 0 < Ω X) ∧ 0 < lam ∧
      (∀ X, transfer a β (fun Y => (Ω Y : ℂ)) X = ((lam * Ω X : ℝ) : ℂ)) ∧
      ∀ f : Leaf G a n → ℝ, Continuous f → ∫ X, Ω X ^ 2 * f X ∂(trans n G a) = 0 →
        Real.exp (-(2 * β * Fintype.card (Tile a n))) * lam * ∫ X, Ω X ^ 2 * f X ^ 2 ∂(trans n G a) ≤
          sliceEnergy G a β Ω f := by
  obtain ⟨Ω, lam, hΩc, hΩpos, hlam, hΩ, -, -, hgap⟩ := finite_volume_gap G (n := n) a hβ
  refine ⟨Ω, lam, hΩc, hΩpos, hlam, hΩ, ?_⟩
  have hc0 : 0 < Real.exp (-(2 * β * Fintype.card (Tile a n))) := Real.exp_pos _
  have key : ∀ g : Leaf G a n → ℝ, Continuous g → ∫ X, g X * Ω X ∂(trans n G a) = 0 →
      formR G a β g ≤ (1 - Real.exp (-(2 * β * Fintype.card (Tile a n)))) * lam *
        ∫ X, g X ^ 2 ∂(trans n G a) := by
    intro g hg h0
    have cD := continuous_evenPart G (n := n) a β
    have q0 : 0 < ∫ X, evenPart a β X * Ω X ∂(trans n G a) :=
      PositiveEigenfunction.integral_pos_of_pos (trans n G a) (cD.mul hΩc)
        fun X => mul_pos (evenPart_pos G a β X) (hΩpos X)
    obtain ⟨s, hs⟩ : ∃ s : ℝ, ∫ X, evenPart a β X * g X ∂(trans n G a) -
        s * ∫ X, evenPart a β X * Ω X ∂(trans n G a) = 0 :=
      ⟨(∫ X, evenPart a β X * g X ∂(trans n G a)) / ∫ X, evenPart a β X * Ω X ∂(trans n G a), by
        rw [div_mul_cancel₀ _ q0.ne', sub_self]⟩
    have hw : Continuous fun X => g X - s * Ω X := hg.sub (continuous_const.mul hΩc)
    have horth : ∫ X, evenPart a β X * (g X - s * Ω X) ∂(trans n G a) = 0 := by
      have e : (fun X : Leaf G a n => evenPart a β X * (g X - s * Ω X)) =
          fun X => evenPart a β X * g X + -s * (evenPart a β X * Ω X) := by
        funext X
        ring
      have jΩ0 : Integrable (fun X : Leaf G a n => evenPart a β X * Ω X) (trans n G a) :=
        integrable_compact _ (cD.mul hΩc)
      have jΩ : Integrable (fun X : Leaf G a n => -s * (evenPart a β X * Ω X)) (trans n G a) :=
        jΩ0.const_mul _
      have jg : Integrable (fun X : Leaf G a n => evenPart a β X * g X) (trans n G a) :=
        integrable_compact _ (cD.mul hg)
      rw [e, integral_add jg jΩ, integral_const_mul]
      linarith
    have h1 : formR G a β (fun X => g X - s * Ω X) ≤
        (1 - Real.exp (-(2 * β * Fintype.card (Tile a n)))) * lam *
          ∫ X, (g X - s * Ω X) ^ 2 ∂(trans n G a) :=
      (formR_eq_re G a β hw).symm.trans_le (hgap _ hw horth)
    rw [formR_sub G a β hΩc hg hΩ s, integral_sq_sub G a hΩc hg s, h0] at h1
    have hΩ2 : 0 ≤ ∫ X, Ω X ^ 2 ∂(trans n G a) := integral_nonneg fun X => sq_nonneg _
    have hpen : 0 ≤ Real.exp (-(2 * β * Fintype.card (Tile a n))) * lam *
        (s ^ 2 * ∫ X, Ω X ^ 2 ∂(trans n G a)) :=
      mul_nonneg (mul_nonneg hc0.le hlam.le) (mul_nonneg (sq_nonneg s) hΩ2)
    nlinarith
  intro f hf hf0
  have h := (slice_gap_iff_poincare G a β hΩc hΩpos hΩ
    (1 - Real.exp (-(2 * β * Fintype.card (Tile a n))))).mp key f hf hf0
  have e : 1 - (1 - Real.exp (-(2 * β * Fintype.card (Tile a n)))) =
      Real.exp (-(2 * β * Fintype.card (Tile a n))) := by ring
  rw [e] at h
  exact h

end Slice

/-! ## 2. From the Poincaré inequality to the eigenvalues of a matrix -/

section Matrix

open Matrix
open scoped InnerProductSpace ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The Poincaré inequality gives the gap of the form**, for `Ω ≥ 0` and a kernel that vanishes where `Ω`
does: the form of the step is at most `κλ Σv²` on the real vectors orthogonal to `Ω`. -/
theorem form_le_of_poincare {k : ι → ι → ℝ} {Ω : ι → ℝ} {lam κ : ℝ} (hs : ∀ x y, k x y = k y x)
    (hz : ∀ x y, Ω x = 0 → k x y = 0) (hΩ : ∀ x, ∑ y, k x y * Ω y = lam * Ω x) (hκ : 0 ≤ κ * lam)
    (h : ∀ f : ι → ℝ, ∑ x, Ω x ^ 2 * f x = 0 → (1 - κ) * lam * ∑ x, Ω x ^ 2 * f x ^ 2 ≤ energy k Ω f)
    (v : ι → ℝ) (hv : ∑ x, v x * Ω x = 0) : form k v ≤ κ * lam * ∑ x, v x ^ 2 := by
  have hu : ∀ x, v x / Ω x * Ω x = if Ω x = 0 then 0 else v x := by
    intro x
    by_cases h0 : Ω x = 0
    · rw [if_pos h0, h0, mul_zero]
    · rw [if_neg h0]
      exact div_mul_cancel₀ _ h0
  have h1 : ∑ x, Ω x ^ 2 * (v x / Ω x) = 0 := by
    rw [← hv]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h0 : Ω x = 0
    · rw [h0]; ring
    · field_simp
  have h2 : ∑ x, Ω x ^ 2 * (v x / Ω x) ^ 2 ≤ ∑ x, v x ^ 2 := by
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases h0 : Ω x = 0
    · have e : Ω x ^ 2 * (v x / Ω x) ^ 2 = 0 := by rw [h0]; ring
      rw [e]
      positivity
    · have e : Ω x ^ 2 * (v x / Ω x) ^ 2 = v x ^ 2 := by field_simp
      rw [e]
  have h3 : form k (fun x => v x / Ω x * Ω x) = form k v := by
    unfold form
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    simp only [hu]
    by_cases hx : Ω x = 0
    · rw [if_pos hx, hz x y hx]; ring
    · by_cases hy : Ω y = 0
      · rw [if_pos hy, hs x y, hz y x hy]; ring
      · rw [if_neg hx, if_neg hy]
  have h4 := h (fun x => v x / Ω x) h1
  rw [YangMills.SpectralTriple.energy_eq hs hΩ, h3] at h4
  have h5 := mul_le_mul_of_nonneg_left h2 hκ
  nlinarith

variable {A : Matrix ι ι ℂ} (hA : A.IsHermitian)

/-- The form of a matrix with real entries on a complex vector is the sum of the forms on its real and imaginary
parts. -/
lemma re_form_split (s : ι → ι → ℝ) (hAs : ∀ a b, A a b = (s a b : ℂ)) (w : EuclideanSpace ℂ ι) :
    (⟪w, toEuclideanLin A w⟫_ℂ).re =
      form s (fun x => (w.ofLp x).re) + form s (fun x => (w.ofLp x).im) := by
  rw [OpeningSize.form_expand, Complex.re_sum]
  unfold form
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Complex.re_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hAs]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im]
  ring

omit [DecidableEq ι] in
lemma norm_sq_split (w : EuclideanSpace ℂ ι) :
    ‖w‖ ^ 2 = ∑ x, (w.ofLp x).re ^ 2 + ∑ x, (w.ofLp x).im ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

/-- A gap of the form on the real vectors orthogonal to a real `Ω` is a gap on the complex ones. -/
theorem re_form_le_of_real (s : ι → ι → ℝ) (hAs : ∀ a b, A a b = (s a b : ℂ)) (Ω : ι → ℝ) {R : ℝ}
    (hR : ∀ v : ι → ℝ, ∑ x, v x * Ω x = 0 → form s v ≤ R * ∑ x, v x ^ 2)
    (w : EuclideanSpace ℂ ι) (hw : ⟪WithLp.toLp 2 (fun a => (Ω a : ℂ)), w⟫_ℂ = 0) :
    (⟪w, toEuclideanLin A w⟫_ℂ).re ≤ R * ‖w‖ ^ 2 := by
  have hΩX : ∑ b, (Ω b : ℂ) * w.ofLp b = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hw
    rw [← hw]
    simp [dotProduct, mul_comm]
  have hre : ∑ x, (w.ofLp x).re * Ω x = 0 := by
    have h := congrArg Complex.re hΩX
    rw [Complex.re_sum, Complex.zero_re] at h
    rw [← h]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Complex.re_ofReal_mul]
    ring
  have him : ∑ x, (w.ofLp x).im * Ω x = 0 := by
    have h := congrArg Complex.im hΩX
    rw [Complex.im_sum, Complex.zero_im] at h
    rw [← h]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Complex.im_ofReal_mul]
    ring
  rw [re_form_split s hAs w, norm_sq_split w, mul_add]
  exact add_le_add (hR _ hre) (hR _ him)

/-- **The Poincaré inequality of the triple gives the ratio of the eigenvalues.** Let `A` be a Hermitian matrix
with real symmetric entries `s`, `Ω ≥ 0` not zero with `s Ω = λ Ω` (`λ ≥ 0`), `s` vanishing where `Ω` does, and
`(1 − κ) λ ΣΩ²f² ≤ energy s Ω f` for every `f` with `ΣΩ²f = 0` (`κ ≥ 0`). Then every eigenvalue with an index other
than that of a largest one is at most `κ` times the largest. -/
theorem eigenvalue_le_of_poincare (s : ι → ι → ℝ) (hAs : ∀ a b, A a b = (s a b : ℂ))
    (hs : ∀ x y, s x y = s y x) {Ω : ι → ℝ} {lam κ : ℝ} (hΩ0 : ∀ x, 0 ≤ Ω x)
    (hz : ∀ x y, Ω x = 0 → s x y = 0) (hΩ : ∀ x, ∑ y, s x y * Ω y = lam * Ω x) (hne : ∃ x, Ω x ≠ 0)
    (hκ0 : 0 ≤ κ) (hlam : 0 ≤ lam)
    (hP : ∀ f : ι → ℝ, ∑ x, Ω x ^ 2 * f x = 0 → (1 - κ) * lam * ∑ x, Ω x ^ 2 * f x ^ 2 ≤ energy s Ω f)
    {t : ι} (ht : ∀ j, hA.eigenvalues j ≤ hA.eigenvalues t) {j : ι} (hjt : j ≠ t) :
    hA.eigenvalues j ≤ κ * hA.eigenvalues t := by
  have hreal := form_le_of_poincare hs hz hΩ (mul_nonneg hκ0 hlam) hP
  have h1 : hA.eigenvalues j ≤ κ * lam :=
    OpeningSize.eigenvalue_le_of_form hA (WithLp.toLp 2 fun a => (Ω a : ℂ))
      (fun w hw => re_form_le_of_real s hAs Ω hreal w hw) hjt (ht j)
  -- `λ` is at most the largest eigenvalue: the Rayleigh quotient at `Ω`
  have hS : 0 < ∑ x, Ω x ^ 2 := by
    obtain ⟨x, hx⟩ := hne
    exact Finset.sum_pos' (fun i _ => sq_nonneg _)
      ⟨x, Finset.mem_univ _, pow_pos (lt_of_le_of_ne (hΩ0 x) (Ne.symm hx)) 2⟩
  have hformΩ : form s Ω = lam * ∑ x, Ω x ^ 2 := by
    unfold form
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have e : ∑ y, Ω x * s x y * Ω y = Ω x * ∑ y, s x y * Ω y := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [e, hΩ x]
    ring
  have e1 : (fun x => ((WithLp.toLp 2 fun a => (Ω a : ℂ) : EuclideanSpace ℂ ι).ofLp x).re) = Ω := by
    funext x
    simp
  have e2 : (fun x => ((WithLp.toLp 2 fun a => (Ω a : ℂ) : EuclideanSpace ℂ ι).ofLp x).im) = fun _ => 0 := by
    funext x
    simp
  have hz0 : form s (fun _ : ι => (0 : ℝ)) = 0 := by simp [form]
  have hn : ‖(WithLp.toLp 2 fun a => (Ω a : ℂ) : EuclideanSpace ℂ ι)‖ ^ 2 = ∑ x, Ω x ^ 2 := by
    rw [norm_sq_split]
    simp
  have hray := OpeningSize.re_form_le hA ht (WithLp.toLp 2 fun a => (Ω a : ℂ))
  rw [re_form_split s hAs, e1, e2, hformΩ, hz0, add_zero, hn] at hray
  have h2 : lam ≤ hA.eigenvalues t := le_of_mul_le_mul_right hray hS
  exact h1.trans (mul_le_mul_of_nonneg_left h2 hκ0)

end Matrix

/-! ## 3. From a decay of the time defect to the ratio of every family of spectra -/

section Decay

open MeasureTheory Filter
open YM YM.Lattice YM.Slice
open YangMills.SliceGaussLaw YangMills.TraceConcentration
open scoped Topology

/-- **A geometric decay of the time defect gives the ratio of every family of spectra.** If
`defect N ≤ C κ^{N−1}` for every `N ≥ 1` (`0 ≤ κ`), then for every `r` with `κ < r ≤ 1` and every family of finite
spectra whose traces converge to the Wilson partition functions, every non-top eigenvalue is eventually at most
`r` times the top one. -/
theorem sliceRatio_of_defect_decay {G : Gauge} {n : Side} {β : ℝ} (hβ : 0 ≤ β) {C κ r : ℝ} (hκ0 : 0 ≤ κ)
    (hκr : κ < r) (hr1 : r ≤ 1)
    (hdec : ∀ N, 0 < N → SliceDoubling.defect (G := G) (n := n) YM.timeAxis β N ≤ C * κ ^ (N - 1)) :
    TimeDefectRoute.SliceRatio G β n r := by
  have hr0 : 0 < r := lt_of_le_of_lt hκ0 hκr
  have hC'0 : 0 < max C 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hρ1 : κ / r < 1 := (div_lt_one hr0).mpr hκr
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show 0 < r / (4 * max C 1) by positivity) hρ1
  have hN0 : 0 < m + 1 := Nat.succ_pos m
  have hδ : SliceDoubling.defect (G := G) (n := n) YM.timeAxis β (m + 1) < r ^ (m + 1) / 4 := by
    have h1 := hdec (m + 1) hN0
    rw [Nat.add_sub_cancel] at h1
    have h2 : C * κ ^ m ≤ max C 1 * κ ^ m :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hκ0 m)
    have h3 : κ ^ m = (κ / r) ^ m * r ^ m := by
      rw [div_pow, div_mul_cancel₀ _ (pow_pos hr0 m).ne']
    have hrm : 0 < r ^ m := pow_pos hr0 m
    have h5 : max C 1 * (κ / r) ^ m < r / 4 := by
      have h6 := mul_lt_mul_of_pos_left hm hC'0
      have e : max C 1 * (r / (4 * max C 1)) = r / 4 := by field_simp
      linarith
    have h7 := mul_lt_mul_of_pos_right h5 hrm
    have h8 : max C 1 * κ ^ m < r ^ (m + 1) / 4 := by
      rw [h3, pow_succ]
      nlinarith
    linarith
  intro d S hS
  have hpos1 := SliceDoubling.periodZ_pos (G := G) (n := n) YM.timeAxis β hβ hN0
  have hpos2 := SliceDoubling.periodZ_pos (G := G) (n := n) YM.timeAxis β hβ (show 0 < 2 * (m + 1) by omega)
  have hl1 := (hS (m + 1) hN0).log hpos1.ne'
  have hl2 := (hS (2 * (m + 1)) (by omega)).log hpos2.ne'
  have hp : Tendsto (fun j => (S j).p (m + 1)) atTop
      (𝓝 (SliceDoubling.defect (G := G) (n := n) YM.timeAxis β (m + 1))) := by
    have := (hl1.const_mul 2).sub hl2
    simpa [Spectrum.p, SliceDoubling.defect] using this
  filter_upwards [hp.eventually (gt_mem_nhds hδ)] with j hj i hi
  have hrN : r ^ (m + 1) ≤ 1 := pow_le_one₀ hr0.le hr1
  have hrN0 : 0 < r ^ (m + 1) := pow_pos hr0 _
  have hj4 : (S j).p (m + 1) ≤ 1 / 4 := by linarith
  have hr' := (S j).ratio_pow_le (m + 1) hj4 i hi
  have hx0 : 0 ≤ (S j).lam i / (S j).lam (S j).top := div_nonneg ((S j).nonneg i) (S j).top_pos.le
  have h1 : ((S j).lam i / (S j).lam (S j).top) ^ (m + 1) ≤ r ^ (m + 1) := by linarith
  exact (pow_le_pow_iff_left₀ hx0 hr0.le hN0.ne').mp h1

/-- **The finite-volume ratio, for every family of spectra, with no hypothesis.** For `β ≥ 0` and every `r` with
`1 − e^{−2β·#links} < r ≤ 1`. -/
theorem sliceRatio_finite_volume {G : Gauge} {n : Side} {β : ℝ} (hβ : 0 ≤ β) {r : ℝ}
    (hr : OpeningSize.ratioR (n := n) YM.timeAxis β < r) (hr1 : r ≤ 1) :
    TimeDefectRoute.SliceRatio G β n r :=
  sliceRatio_of_defect_decay hβ (OpeningSize.ratioR_nonneg (n := n) YM.timeAxis hβ) hr hr1
    fun _ hN => OpeningSize.defect_le_ratio_pow (G := G) (n := n) YM.timeAxis β hβ hN

end Decay

/-! ## 4. The join: the Poincaré inequality on the quadrature matrices -/

section Quad

open MeasureTheory Filter
open YM YM.Lattice YM.Wilson YM.Slice YM.Slice.Time YM.TimeKernel YM.Analysis
open YangMills.LetterFlip YangMills.SliceGaussLaw YangMills.EigenRatio YangMills.TraceConcentration
open Matrix
open scoped Topology InnerProductSpace ComplexOrder

variable {G : Gauge} {n : Side} (a : Axis)

/-- The real entries of the quadrature matrix of `heat` on the quadrature `Q`. -/
def quadKernel (β : ℝ) (Q : Quad (Leaf G a n)) (i k : Fin Q.size) : ℝ :=
  Real.sqrt (Q.mass (trans n G a) i) * heatR G a β (Q.tag i) (Q.tag k) * Real.sqrt (Q.mass (trans n G a) k)

lemma sample_eq (β : ℝ) (Q : Quad (Leaf G a n)) (i k : Fin Q.size) :
    sample (trans n G a) Q (heat (G := G) (n := n) a β) i k = ((quadKernel a β Q i k : ℝ) : ℂ) := by
  simp only [sample, piece, Matrix.of_apply, heat_eq_ofReal G a β, quadKernel]
  push_cast
  ring

lemma quadKernel_symm (β : ℝ) (Q : Quad (Leaf G a n)) (i k : Fin Q.size) :
    quadKernel a β Q i k = quadKernel a β Q k i := by
  unfold quadKernel
  rw [heatR_symm G a β (Q.tag i) (Q.tag k)]
  ring

/-- **The Poincaré inequality of the triple on a quadrature matrix**, with ratio `κ`: a nonnegative eigenvector
`Ω`, not zero, with eigenvalue `λ ≥ 0`, the matrix vanishing where `Ω` does, and
`(1 − κ) λ ΣΩ²f² ≤ energy` for every `f` with `ΣΩ²f = 0`. -/
def QuadPoincare (β κ : ℝ) (Q : Quad (Leaf G a n)) : Prop :=
  ∃ (Ω : Fin Q.size → ℝ) (lam : ℝ), (∀ x, 0 ≤ Ω x) ∧ (∃ x, Ω x ≠ 0) ∧ 0 ≤ lam ∧
    (∀ x y, Ω x = 0 → quadKernel a β Q x y = 0) ∧
    (∀ x, ∑ y, quadKernel a β Q x y * Ω y = lam * Ω x) ∧
    ∀ f : Fin Q.size → ℝ, ∑ x, Ω x ^ 2 * f x = 0 →
      (1 - κ) * lam * ∑ x, Ω x ^ 2 * f x ^ 2 ≤ energy (quadKernel a β Q) Ω f

open scoped Matrix.Norms.Frobenius in
/-- The Poincaré inequality with ratio `κ` on the quadrature matrices the Lean uses for the slice (the shrinking
quadratures of `SliceGaussLaw`), eventually. -/
def ShrinkPoincare (β κ : ℝ) : Prop := by
  letI : @BorelSpace (Leaf G a n) (MetricSpace.toPseudoMetricSpace (α := Leaf G a n)).toUniformSpace.toTopologicalSpace (inferInstance : MeasurableSpace _) := instBorelSpaceLeaf _
  letI : @SecondCountableTopology (Leaf G a n) (MetricSpace.toPseudoMetricSpace (α := Leaf G a n)).toUniformSpace.toTopologicalSpace := instSecondCountableTopologyLeaf _
  letI : @CompactSpace (Leaf G a n) (MetricSpace.toPseudoMetricSpace (α := Leaf G a n)).toUniformSpace.toTopologicalSpace := (inferInstance : CompactSpace (Leaf G a n))
  exact ∀ᶠ k in atTop, QuadPoincare (G := G) (n := n) a β κ (Quad.shrink (Leaf G a n) k)

private lemma heat_cont' (β : ℝ) : Continuous (Function.uncurry (heat (G := G) (n := n) a β)) :=
  heat_cont a β

open scoped Matrix.Norms.Frobenius in
/-- **The time defect decays at the rate of the Poincaré ratio.** If the quadrature matrices of `heat` eventually
satisfy the Poincaré inequality with ratio `κ ≥ 0`, then `defect N ≤ 2 e^{defect 1} κ^{N−1}` for `N ≥ 1`. -/
theorem defect_le_of_quadPoincare (β : ℝ) (hβ : 0 ≤ β) {κ : ℝ} (hκ0 : 0 ≤ κ)
    (hP : ShrinkPoincare (G := G) (n := n) a β κ) {N : ℕ} (hN : 0 < N) :
    SliceDoubling.defect (G := G) (n := n) a β N ≤
      2 * Real.exp (SliceDoubling.defect (G := G) (n := n) a β 1) * κ ^ (N - 1) := by
  letI : @BorelSpace (Leaf G a n) (MetricSpace.toPseudoMetricSpace (α := Leaf G a n)).toUniformSpace.toTopologicalSpace (inferInstance : MeasurableSpace _) := instBorelSpaceLeaf _
  letI : @SecondCountableTopology (Leaf G a n) (MetricSpace.toPseudoMetricSpace (α := Leaf G a n)).toUniformSpace.toTopologicalSpace := instSecondCountableTopologyLeaf _
  letI : @CompactSpace (Leaf G a n) (MetricSpace.toPseudoMetricSpace (α := Leaf G a n)).toUniformSpace.toTopologicalSpace := (inferInstance : CompactSpace (Leaf G a n))
  have hP' : ∀ᶠ k in atTop, QuadPoincare (G := G) (n := n) a β κ (Quad.shrink (Leaf G a n) k) := hP
  have hpos := step_positive a (G := G) (n := n) hβ
  have hl : ∀ M, 0 < M → Tendsto (fun k => Real.log (quadZ (trans n G a) _ hpos k M)) atTop
      (𝓝 (Real.log (periodZ (G := G) (n := n) a β M).re)) := fun M hM =>
    (quadZ_tendsto (trans n G a) _ hpos (heat_cont' a β) hM).log
      (SliceDoubling.periodZ_pos (G := G) (n := n) a β hβ hM).ne'
  have hpN := ((hl N hN).const_mul 2).sub (hl (2 * N) (by omega))
  have hp1 := ((hl 1 one_pos).const_mul 2).sub (hl (2 * 1) (by omega))
  have hb := ((((Real.continuous_exp.tendsto _).comp hp1).const_mul 2).mul_const (κ ^ (N - 1)))
  refine le_of_tendsto_of_tendsto hpN hb ?_
  have hZ : closed (trans n G a) (List.replicate n.val (heat (G := G) (n := n) a β)) ≠ 0 := by
    rw [partition_seen (a := a) β]
    exact_mod_cast (partition_pos (G := G) (n := n) β).ne'
  filter_upwards [(quad_trace_tendsto (trans n G a) _ (heat_cont' a β) n.pos).eventually_ne hZ, hP']
    with k hk hPk
  obtain ⟨S, hS, hSZ'⟩ := exists_spectrum (safe (trans n G a) (Quad.shrink (Leaf G a n) k) _ hpos) n.pos hk
  have hSZ : ∀ M, S.Z M = quadZ (trans n G a) _ hpos k M := fun M => by
    have h1 := hSZ' M
    rw [← quadZ_eq (trans n G a) _ hpos k M] at h1
    exact_mod_cast h1
  obtain ⟨Ω, lam, hΩ0, hne, hlam, hz, hΩ, hPo⟩ := hPk
  have hr : ∀ i, i ≠ S.top → S.lam i ≤ κ * S.lam S.top := fun i hi => by
    have ht : ∀ j, (safe (trans n G a) (Quad.shrink (Leaf G a n) k) _ hpos).isHermitian.eigenvalues j ≤
        (safe (trans n G a) (Quad.shrink (Leaf G a n) k) _ hpos).isHermitian.eigenvalues S.top := by
      intro j; rw [← hS]; exact S.le_top j
    have := eigenvalue_le_of_poincare
      (safe (trans n G a) (Quad.shrink (Leaf G a n) k) _ hpos).isHermitian
      (quadKernel a β (Quad.shrink (Leaf G a n) k)) (sample_eq a β _) (quadKernel_symm a β _)
      hΩ0 hz hΩ hne hκ0 hlam hPo ht hi
    rwa [← hS] at this
  have := OpeningSize.p_le_of_ratio S hκ0 hr hN
  unfold Spectrum.p at this
  simp only [hSZ] at this
  simpa [Function.comp, SliceDoubling.defect] using this

/-- `ShrinkPoincare` in the time direction, for the slice of side `n`. -/
def SliceQuadPoincare (G : Gauge) (n : Side) (β κ : ℝ) : Prop :=
  ShrinkPoincare (G := G) (n := n) YM.timeAxis β κ

/-- **The join.** The Poincaré inequality of the triple on the quadrature matrices, with ratio `κ`, gives the ratio
of every family of spectra whose traces converge to the Wilson partition functions, for every `r` with
`κ < r ≤ 1`. -/
theorem sliceRatio_of_quadPoincare {G : Gauge} {n : Side} {β : ℝ} (hβ : 0 ≤ β) {κ r : ℝ} (hκ0 : 0 ≤ κ)
    (hκr : κ < r) (hr1 : r ≤ 1) (hP : SliceQuadPoincare G n β κ) :
    TimeDefectRoute.SliceRatio G β n r :=
  sliceRatio_of_defect_decay hβ hκ0 hκr hr1
    fun _ hN => defect_le_of_quadPoincare (G := G) (n := n) YM.timeAxis β hβ hκ0 hP hN

end Quad

end YangMills.TripleRatio

/-! ## 5. Along the family, to the terminal -/

namespace YangMills

open YM YM.Spec YM.OPE YM.OPE.Orbits YM.Boundary
open MeasureTheory Filter
open scoped Topology NNReal

namespace TripleRatio

/-- **The Poincaré inequality of the triple along the family (open).** For every family carrying their history and
every `Final` on it, a gap `Δ > 0` such that at all large lattices of the order the quadrature matrices of the
transfer step, at the family's coupling and side, satisfy the Poincaré inequality with a ratio below
`exp(−Δ a_N)`. -/
def FamilyQuadPoincare : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∀ C : YM.Family g.core, C.Makes →
    ∀ (o : Extraction.Order) (S : Table C.book), Final C o S → ∃ Δ : ℝ, 0 < Δ ∧
      ∀ᶠ x in o.fuse, ∃ κ : ℝ, 0 ≤ κ ∧ κ < Real.exp (-(Δ * C.S.a x.1)) ∧
        SliceQuadPoincare g.core (C.side x.1 x.2) (C.beta x.1 x.2) κ

/-- **The Poincaré inequality along the family gives the gap of the spectra along the family.** -/
theorem familySliceGapInput_of_quadPoincare (h : FamilyQuadPoincare) : TimeDefectRoute.FamilySliceGapInput := by
  intro g hg C hm o S F
  obtain ⟨Δ, hΔ, hev⟩ := h g hg C hm o S F
  refine ⟨Δ, hΔ, hev.mono fun x hx => ?_⟩
  obtain ⟨κ, hκ0, hκ, hP⟩ := hx
  have hr1 : Real.exp (-(Δ * C.S.a x.1)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have := mul_pos hΔ (C.S.a_pos x.1)
    linarith
  exact sliceRatio_of_quadPoincare (TimeDefectRoute.beta_nonneg hm x.1 x.2) hκ0 hκ hr1 hP

end TripleRatio

open TripleRatio TimeDefectRoute

/-- **The terminal from the Poincaré inequality of the triple along the family and T7.** -/
theorem jointExistenceWithGap_of_quadPoincare (hA : FamilyQuadPoincare) (hB : SliceTransferBridge) :
    JointExistenceWithGap :=
  jointExistenceWithGap_of_sliceGap (familySliceGapInput_of_quadPoincare hA) hB

/-- **The terminal from the Poincaré inequality of the triple along the family and T7c.** -/
theorem jointExistenceWithGap_of_quadPoincare_thermal (hA : FamilyQuadPoincare) (hC : ThermalVanishes) :
    JointExistenceWithGap :=
  jointExistenceWithGap_of_quadPoincare hA (sliceTransferBridge_of_thermalVanishes hC)

end YangMills

#print axioms YangMills.TripleRatio.slice_poincare
#print axioms YangMills.TripleRatio.eigenvalue_le_of_poincare
#print axioms YangMills.TripleRatio.sliceRatio_of_defect_decay
#print axioms YangMills.TripleRatio.sliceRatio_finite_volume
#print axioms YangMills.TripleRatio.defect_le_of_quadPoincare
#print axioms YangMills.TripleRatio.sliceRatio_of_quadPoincare
#print axioms YangMills.TripleRatio.familySliceGapInput_of_quadPoincare
#print axioms YangMills.jointExistenceWithGap_of_quadPoincare
#print axioms YangMills.jointExistenceWithGap_of_quadPoincare_thermal
