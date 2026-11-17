import Mathlib
import YMGap.PlaquetteLetter
import YMGap.KineticDoeblin

/-!
# The numerators: the letter of every irreducible representation (2026-11-17)

Tom, on the kinetic contraction with the Doeblin constant: "that's cause you only have the denominators not the
numerators". The Doeblin constant `1 − e^{−2β}/linkZ` is built from the floor of the one-link weight and the vacuum
weight `linkZ`; it never looks at the weighted character integrals. `YMGap/LatticeLetter.lean` has one of them, for
the defining representation (`letter = num / linkZ`). This file has all of them.

## What is here

For a finite-dimensional unitary representation `R` of the gauge group, given by continuous matrix entries (`Rep`):

* `repMatrix R β = ∫ w_β(g) R(g) dg`, and `repMatrix_comm`: it commutes with the representation, because the
  one-link weight is a class function.
* `numC R β = tr (repMatrix R β) / d`: **the numerator of `R`**, the weighted normalised character
  `∫ w_β(g) tr R(g) / d dg`. `numC_conj`: it is real.
* `Irreducible R`: only the scalars commute with `R` (Schur's lemma, as a hypothesis on `R`).
  **`repMatrix_eq`**: for irreducible `R`, `repMatrix R β = numC R β · 1`.
* **`kinetic_rep_entry`**: every matrix entry of an irreducible `R` is an eigenfunction of the one-link kinetic
  step, with eigenvalue `numC R β`: `∫ w_β(h g⁻¹) R(g)_{ij} dg = numC R β · R(h)_{ij}`. Relative to the vacuum the
  eigenvalue is `numC R β / linkZ β`: numerator over denominator.
* `defining`, `numC_defining`: the defining representation, whose numerator is `linkZ · letter`.
* **`kinetic_rep_monomial`**: on a family of links, a product of entries of irreducible representations, one on
  each link of a set `S`, is an eigenfunction of the kinetic step (before the average over the temporal gauge
  field), with eigenvalue `linkZ^{#links − #S} · ∏_{p ∈ S} numC (R p) β`: the numerators multiply over the links.

* `num R β`, `numC_eq_ofReal`: the numerator as a real number.
* `numC_zero_of_nontrivial`: at `β = 0` the numerator of a nontrivial irreducible representation vanishes (its
  entries have Haar mean zero).
* **`abs_num_le_doeblin`**: for `β ≥ 0`, every nontrivial irreducible numerator satisfies
  `|num R β| ≤ linkZ β − e^{−2β}`. So the Doeblin constant `1 − e^{−2β}/linkZ` of `YMGap/KineticDoeblin.lean`, built
  from the denominator alone, is an upper bound for every letter `num R β / linkZ β`: the denominators bound the
  numerators, and the numerators are the exact values.

## What is not here

* Completeness. That the entries of the irreducible representations span the square-integrable functions
  (Peter–Weyl) is not in Mathlib and not proved here, so this file gives eigenvalues of the kinetic step, not the
  statement that there are no others.
* The representations themselves. `Rep` is a structure; the defining representation is the only instance built.
* The potential. These are numerators of the kinetic step. The eigenvalues of the full step `D K D` are not
  products of one-link numbers, and nothing here bounds them.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.RepLetter

open MeasureTheory YM YangMills.LatticeLetter YangMills.PlaquetteLetter YangMills.KineticDoeblin
open scoped BigOperators ComplexConjugate

variable (G : Gauge)

/-- A finite-dimensional unitary representation of the gauge group, with continuous matrix entries. -/
structure Rep (d : ℕ) where
  mat : G.El → Matrix (Fin d) (Fin d) ℂ
  map_one : mat 1 = 1
  map_mul : ∀ u v, mat (u * v) = mat u * mat v
  map_inv : ∀ u, mat u⁻¹ = star (mat u)
  continuous_entry : ∀ i j, Continuous fun u => mat u i j

variable {G} {d : ℕ} (R : Rep G d)

lemma continuous_weight_entry (β : ℝ) (i j : Fin d) :
    Continuous fun g => (linkWeight G β g : ℂ) * R.mat g i j :=
  (Complex.continuous_ofReal.comp (continuous_linkWeight G β)).mul (R.continuous_entry i j)

lemma integrable_weight_entry (β : ℝ) (i j : Fin d) :
    Integrable (fun g => (linkWeight G β g : ℂ) * R.mat g i j) G.probHaar :=
  integrable_of_continuousC G (continuous_weight_entry R β i j)

/-- The one-link matrix of a representation: `∫ w_β(g) R(g) dg`, entry by entry. -/
def repMatrix (β : ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j => ∫ g, (linkWeight G β g : ℂ) * R.mat g i j ∂G.probHaar

lemma mul_repMatrix_apply (β : ℝ) (h : G.El) (i j : Fin d) :
    (R.mat h * repMatrix R β) i j =
      ∫ g, (linkWeight G β g : ℂ) * R.mat (h * g) i j ∂G.probHaar := by
  calc (R.mat h * repMatrix R β) i j
      = ∑ k, R.mat h i k * ∫ g, (linkWeight G β g : ℂ) * R.mat g k j ∂G.probHaar := by
        simp [Matrix.mul_apply, repMatrix]
    _ = ∑ k, ∫ g, R.mat h i k * ((linkWeight G β g : ℂ) * R.mat g k j) ∂G.probHaar :=
        Finset.sum_congr rfl fun k _ => (integral_const_mul _ _).symm
    _ = ∫ g, ∑ k, R.mat h i k * ((linkWeight G β g : ℂ) * R.mat g k j) ∂G.probHaar :=
        (integral_finsetSum _ fun k _ => (integrable_weight_entry R β k j).const_mul _).symm
    _ = ∫ g, (linkWeight G β g : ℂ) * R.mat (h * g) i j ∂G.probHaar := by
        congr 1
        funext g
        rw [R.map_mul, Matrix.mul_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring

lemma repMatrix_mul_apply (β : ℝ) (h : G.El) (i j : Fin d) :
    (repMatrix R β * R.mat h) i j =
      ∫ g, (linkWeight G β g : ℂ) * R.mat (g * h) i j ∂G.probHaar := by
  calc (repMatrix R β * R.mat h) i j
      = ∑ k, (∫ g, (linkWeight G β g : ℂ) * R.mat g i k ∂G.probHaar) * R.mat h k j := by
        simp [Matrix.mul_apply, repMatrix]
    _ = ∑ k, ∫ g, (linkWeight G β g : ℂ) * R.mat g i k * R.mat h k j ∂G.probHaar :=
        Finset.sum_congr rfl fun k _ => (integral_mul_const _ _).symm
    _ = ∫ g, ∑ k, (linkWeight G β g : ℂ) * R.mat g i k * R.mat h k j ∂G.probHaar :=
        (integral_finsetSum _ fun k _ => (integrable_weight_entry R β i k).mul_const _).symm
    _ = ∫ g, (linkWeight G β g : ℂ) * R.mat (g * h) i j ∂G.probHaar := by
        congr 1
        funext g
        rw [R.map_mul, Matrix.mul_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring

/-- **The one-link matrix commutes with the representation**: the one-link weight is a class function. -/
theorem repMatrix_comm (β : ℝ) (h : G.El) : R.mat h * repMatrix R β = repMatrix R β * R.mat h := by
  ext i j
  rw [mul_repMatrix_apply, repMatrix_mul_apply,
    ← integral_mul_left_eq_self (μ := G.probHaar)
      (fun g => (linkWeight G β g : ℂ) * R.mat (h * g) i j) h⁻¹,
    ← integral_mul_right_eq_self (μ := G.probHaar)
      (fun g => (linkWeight G β (h⁻¹ * g) : ℂ) * R.mat (h * (h⁻¹ * g)) i j) h]
  apply integral_congr_ae
  filter_upwards with g
  rw [linkWeight_conj', mul_inv_cancel_left]

/-- **The numerator of a representation**: the weighted normalised character `∫ w_β(g) tr R(g) / d dg`. -/
def numC (β : ℝ) : ℂ := (repMatrix R β).trace / d

/-- Only the scalars commute with the representation (Schur's lemma, for an irreducible one). -/
def Irreducible : Prop :=
  ∀ A : Matrix (Fin d) (Fin d) ℂ, (∀ h : G.El, R.mat h * A = A * R.mat h) →
    ∃ c : ℂ, A = c • (1 : Matrix (Fin d) (Fin d) ℂ)

/-- **For an irreducible representation the one-link matrix is its numerator times the identity.** -/
theorem repMatrix_eq (hd : d ≠ 0) (hirr : Irreducible R) (β : ℝ) :
    repMatrix R β = numC R β • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  obtain ⟨c, hc⟩ := hirr (repMatrix R β) (repMatrix_comm R β)
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  have ht : (repMatrix R β).trace = c * d := by
    rw [hc, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  have hcval : c = numC R β := by
    unfold numC
    rw [ht, mul_div_cancel_right₀ _ hdC]
  rw [hc, hcval]

/-- **Every matrix entry of an irreducible representation is an eigenfunction of the one-link kinetic step, with
its numerator as eigenvalue.** -/
theorem kinetic_rep_entry (hd : d ≠ 0) (hirr : Irreducible R) (β : ℝ) (h : G.El) (i j : Fin d) :
    ∫ g, (linkWeight G β (h * g⁻¹) : ℂ) * R.mat g i j ∂G.probHaar = numC R β * R.mat h i j := by
  have s1 := integral_inv_eq_self (fun g => (linkWeight G β (h * g⁻¹) : ℂ) * R.mat g i j) G.probHaar
  have s2 := integral_mul_left_eq_self (μ := G.probHaar)
    (fun g => (linkWeight G β (h * g) : ℂ) * R.mat g⁻¹ i j) h⁻¹
  have s3 := integral_inv_eq_self (fun g => (linkWeight G β g : ℂ) * R.mat (g * h) i j) G.probHaar
  simp only [inv_inv] at s1
  simp only [mul_inv_cancel_left, mul_inv_rev, inv_inv] at s2
  simp only [linkWeight_inv] at s3
  rw [← s1, ← s2, s3, ← repMatrix_mul_apply, repMatrix_eq R hd hirr β]
  simp

/-- The trace of the one-link matrix is the integral of the weighted character. -/
lemma trace_repMatrix (β : ℝ) :
    (repMatrix R β).trace = ∫ g, (linkWeight G β g : ℂ) * (R.mat g).trace ∂G.probHaar := by
  calc (repMatrix R β).trace
      = ∑ i, ∫ g, (linkWeight G β g : ℂ) * R.mat g i i ∂G.probHaar := by
        simp [Matrix.trace, repMatrix]
    _ = ∫ g, ∑ i, (linkWeight G β g : ℂ) * R.mat g i i ∂G.probHaar :=
        (integral_finsetSum _ fun i _ => integrable_weight_entry R β i i).symm
    _ = _ := by
        congr 1
        funext g
        rw [Matrix.trace, Finset.mul_sum]
        rfl

/-- **The numerator is real**: the weight is invariant under inversion and the representation is unitary. -/
theorem numC_conj (β : ℝ) : conj (numC R β) = numC R β := by
  have h1 : conj ((repMatrix R β).trace) = (repMatrix R β).trace := by
    rw [trace_repMatrix, ← integral_conj]
    have h := integral_inv_eq_self (fun g => (linkWeight G β g : ℂ) * (R.mat g).trace) G.probHaar
    rw [← h]
    apply integral_congr_ae
    filter_upwards with g
    rw [linkWeight_inv, R.map_inv, Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose, map_mul,
      Complex.conj_ofReal]
    rfl
  unfold numC
  rw [map_div₀, h1, Complex.conj_natCast]

/-! ### The defining representation -/

/-- The defining representation of the gauge group. -/
def defining : Rep G G.repDim where
  mat := G.mat
  map_one := Gauge.mat_one G
  map_mul u v := Gauge.mat_mul G u v
  map_inv u := Gauge.mat_inv G u
  continuous_entry i j := G.continuous_mat.matrix_elem i j

/-- The numerator of the defining representation is `linkZ · letter`. -/
theorem numC_defining {β : ℝ} (hβ : 0 ≤ β) :
    numC (defining (G := G)) β = ((linkZ G β * letter G β : ℝ) : ℂ) := by
  have hdC : ((G.repDim : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr G.dimPos.ne'
  have h : repMatrix (defining (G := G)) β = linkMatrix G β := rfl
  unfold numC
  rw [h, trace_linkMatrix G hβ]
  push_cast
  field_simp

/-! ### The numerators multiply over the links -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The numerators multiply over the links.** On a family of links, a product of matrix entries of irreducible
representations, one on each link of `S`, is carried by the kinetic step to itself times the product of the
numerators, with the vacuum weight on every other link. -/
theorem kinetic_rep_monomial (β : ℝ) (S : Finset ι) (dim : ι → ℕ) (hdim : ∀ p, dim p ≠ 0)
    (R : ∀ p, Rep G (dim p)) (hirr : ∀ p, Irreducible (R p)) (i j : ∀ p, Fin (dim p))
    (h : ι → G.El) :
    ∫ Y : ι → G.El, (∏ p, (linkWeight G β (h p * (Y p)⁻¹) : ℂ)) * ∏ p ∈ S, (R p).mat (Y p) (i p) (j p)
        ∂(Measure.pi fun _ : ι => G.probHaar) =
      (linkZ G β : ℂ) ^ (Fintype.card ι - S.card) * (∏ p ∈ S, numC (R p) β) *
        ∏ p ∈ S, (R p).mat (h p) (i p) (j p) := by
  rw [kinetic_monomial G β S (fun p g => (R p).mat g (i p) (j p)) h]
  have e : ∀ p, ∫ g, (linkWeight G β (h p * g⁻¹) : ℂ) * (R p).mat g (i p) (j p) ∂G.probHaar =
      numC (R p) β * (R p).mat (h p) (i p) (j p) := fun p =>
    kinetic_rep_entry (R p) (hdim p) (hirr p) β (h p) (i p) (j p)
  simp_rw [e]
  rw [Finset.prod_mul_distrib]
  ring

/-! ### The numerator as a real number, and the Doeblin bound on every numerator -/

variable {d : ℕ} (R : Rep G d)

/-- The numerator as a real number. -/
def num (β : ℝ) : ℝ := (numC R β).re

lemma numC_eq_ofReal (β : ℝ) : numC R β = ((num R β : ℝ) : ℂ) :=
  (Complex.conj_eq_iff_re.mp (numC_conj R β)).symm

/-- **At `β = 0` the numerator of a nontrivial irreducible representation vanishes.** -/
theorem numC_zero_of_nontrivial (hd : d ≠ 0) (hirr : Irreducible R) {h₀ : G.El} (hne : R.mat h₀ ≠ 1) :
    numC R 0 = 0 := by
  by_contra hc
  have hM := repMatrix_eq R hd hirr 0
  -- the Haar average of the representation is fixed by left multiplication
  have hfix : R.mat h₀ * repMatrix R 0 = repMatrix R 0 := by
    ext i j
    rw [mul_repMatrix_apply]
    have e := integral_mul_left_eq_self (μ := G.probHaar)
      (fun g => (linkWeight G 0 g : ℂ) * R.mat g i j) h₀
    simp only [linkWeight_zero] at e ⊢
    rw [e]
    simp [repMatrix]
  rw [hM, Matrix.mul_smul, mul_one] at hfix
  have h1 : R.mat h₀ = 1 := by
    have := congrArg (fun A : Matrix (Fin d) (Fin d) ℂ => (numC R 0)⁻¹ • A) hfix
    simpa [smul_smul, inv_mul_cancel₀ hc] using this
  exact hne h1

lemma linkWeight_mul_inv' (β : ℝ) (g y : G.El) :
    linkWeight G β (g * y⁻¹) = linkWeight G β (g⁻¹ * y) := by
  rw [← linkWeight_inv G β (g * y⁻¹), ← linkWeight_conj G β g (g⁻¹ * y)]
  congr 1
  group

/-- The real part of an entry of an irreducible representation is an eigenfunction of the one-link step. -/
lemma linkStep_re_entry (hd : d ≠ 0) (hirr : Irreducible R) (β : ℝ) (i j : Fin d) (x : G.El) :
    linkStep G β (fun g => (R.mat g i j).re) x = num R β * (R.mat x i j).re := by
  have h := kinetic_rep_entry R hd hirr β x i j
  have hint : Integrable (fun g => (linkWeight G β (x * g⁻¹) : ℂ) * R.mat g i j) G.probHaar :=
    integrable_of_continuousC G ((Complex.continuous_ofReal.comp
      ((continuous_linkWeight G β).comp (continuous_const.mul continuous_inv))).mul
        (R.continuous_entry i j))
  have hre := Complex.reCLM.integral_comp_comm hint
  simp only [Complex.reCLM_apply] at hre
  rw [h, numC_eq_ofReal, Complex.re_ofReal_mul] at hre
  rw [← hre]
  unfold linkStep
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  show linkWeight G β (x⁻¹ * g) * (R.mat g i j).re = ((linkWeight G β (x * g⁻¹) : ℂ) * R.mat g i j).re
  rw [Complex.re_ofReal_mul, linkWeight_mul_inv']

/-- The imaginary part of an entry of an irreducible representation is an eigenfunction of the one-link step. -/
lemma linkStep_im_entry (hd : d ≠ 0) (hirr : Irreducible R) (β : ℝ) (i j : Fin d) (x : G.El) :
    linkStep G β (fun g => (R.mat g i j).im) x = num R β * (R.mat x i j).im := by
  have h := kinetic_rep_entry R hd hirr β x i j
  have hint : Integrable (fun g => (linkWeight G β (x * g⁻¹) : ℂ) * R.mat g i j) G.probHaar :=
    integrable_of_continuousC G ((Complex.continuous_ofReal.comp
      ((continuous_linkWeight G β).comp (continuous_const.mul continuous_inv))).mul
        (R.continuous_entry i j))
  have him := Complex.imCLM.integral_comp_comm hint
  simp only [Complex.imCLM_apply] at him
  rw [h, numC_eq_ofReal, Complex.im_ofReal_mul] at him
  rw [← him]
  unfold linkStep
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  show linkWeight G β (x⁻¹ * g) * (R.mat g i j).im = ((linkWeight G β (x * g⁻¹) : ℂ) * R.mat g i j).im
  rw [Complex.im_ofReal_mul, linkWeight_mul_inv']

/-- The entries of a nontrivial irreducible representation have Haar mean zero. -/
lemma integral_entry_eq_zero (hd : d ≠ 0) (hirr : Irreducible R) {h₀ : G.El} (hne : R.mat h₀ ≠ 1)
    (i j : Fin d) : ∫ g, R.mat g i j ∂G.probHaar = 0 := by
  have hM := repMatrix_eq R hd hirr 0
  rw [numC_zero_of_nontrivial R hd hirr hne, zero_smul] at hM
  have h := congrFun (congrFun hM i) j
  simpa [repMatrix] using h

/-- The squares of the real and imaginary parts of the entries of a unitary matrix add up to the dimension. -/
lemma sum_sq_entries (g : G.El) :
    ∑ i, ∑ j, ((R.mat g i j).re ^ 2 + (R.mat g i j).im ^ 2) = d := by
  have hu : R.mat g * star (R.mat g) = 1 := by
    rw [← R.map_inv, ← R.map_mul, mul_inv_cancel, R.map_one]
  have ht := congrArg Matrix.trace hu
  rw [Matrix.trace_one, Fintype.card_fin] at ht
  have e : (R.mat g * star (R.mat g)).trace =
      ((∑ i, ∑ j, ((R.mat g i j).re ^ 2 + (R.mat g i j).im ^ 2) : ℝ) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.star_apply]
    push_cast
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_apply]
    push_cast
    ring
  rw [e] at ht
  exact_mod_cast ht

/-- **Every nontrivial irreducible numerator is below the Doeblin bound.** For `β ≥ 0`,
`|num R β| ≤ linkZ β − e^{−2β}`: the bound built from the denominator alone holds for every letter. -/
theorem abs_num_le_doeblin (hd : d ≠ 0) (hirr : Irreducible R) {h₀ : G.El} (hne : R.mat h₀ ≠ 1)
    {β : ℝ} (hβ : 0 ≤ β) : |num R β| ≤ linkZ G β - Real.exp (-(2 * β)) := by
  have cre : ∀ i j, Continuous fun g => (R.mat g i j).re := fun i j =>
    Complex.continuous_re.comp (R.continuous_entry i j)
  have cim : ∀ i j, Continuous fun g => (R.mat g i j).im := fun i j =>
    Complex.continuous_im.comp (R.continuous_entry i j)
  have hintC : ∀ i j, Integrable (fun g => R.mat g i j) G.probHaar := fun i j =>
    integrable_of_continuousC G (R.continuous_entry i j)
  have mre : ∀ i j, ∫ g, (R.mat g i j).re ∂G.probHaar = 0 := fun i j => by
    have h := Complex.reCLM.integral_comp_comm (hintC i j)
    simp only [Complex.reCLM_apply] at h
    rw [h, integral_entry_eq_zero R hd hirr hne i j, Complex.zero_re]
  have mim : ∀ i j, ∫ g, (R.mat g i j).im ∂G.probHaar = 0 := fun i j => by
    have h := Complex.imCLM.integral_comp_comm (hintC i j)
    simp only [Complex.imCLM_apply] at h
    rw [h, integral_entry_eq_zero R hd hirr hne i j, Complex.zero_im]
  -- the Doeblin inequality on each real and imaginary part
  have bre : ∀ i j, num R β ^ 2 * ∫ g, (R.mat g i j).re ^ 2 ∂G.probHaar ≤
      (linkZ G β - Real.exp (-(2 * β))) ^ 2 * ∫ g, (R.mat g i j).re ^ 2 ∂G.probHaar := fun i j => by
    have h := linkStep_sq_le G hβ (cre i j) (mre i j)
    simp_rw [linkStep_re_entry R hd hirr β i j, mul_pow] at h
    rw [integral_const_mul] at h
    exact h
  have bim : ∀ i j, num R β ^ 2 * ∫ g, (R.mat g i j).im ^ 2 ∂G.probHaar ≤
      (linkZ G β - Real.exp (-(2 * β))) ^ 2 * ∫ g, (R.mat g i j).im ^ 2 ∂G.probHaar := fun i j => by
    have h := linkStep_sq_le G hβ (cim i j) (mim i j)
    simp_rw [linkStep_im_entry R hd hirr β i j, mul_pow] at h
    rw [integral_const_mul] at h
    exact h
  -- the total square norm of the entries is the dimension
  have ire : ∀ i j, Integrable (fun g => (R.mat g i j).re ^ 2) G.probHaar := fun i j =>
    integrable_of_continuous G ((cre i j).pow 2)
  have iim : ∀ i j, Integrable (fun g => (R.mat g i j).im ^ 2) G.probHaar := fun i j =>
    integrable_of_continuous G ((cim i j).pow 2)
  have htot : ∑ i, ∑ j, (∫ g, (R.mat g i j).re ^ 2 ∂G.probHaar + ∫ g, (R.mat g i j).im ^ 2 ∂G.probHaar) =
      d := by
    have h1 : ∫ g, ∑ i, ∑ j, ((R.mat g i j).re ^ 2 + (R.mat g i j).im ^ 2) ∂G.probHaar = d := by
      simp_rw [sum_sq_entries R]
      simp
    have iadd : ∀ i j, Integrable (fun g => (R.mat g i j).re ^ 2 + (R.mat g i j).im ^ 2) G.probHaar :=
      fun i j => (ire i j).add (iim i j)
    have isum : ∀ i, Integrable
        (fun g => ∑ j, ((R.mat g i j).re ^ 2 + (R.mat g i j).im ^ 2)) G.probHaar :=
      fun i => integrable_finsetSum _ fun j _ => iadd i j
    calc ∑ i, ∑ j, (∫ g, (R.mat g i j).re ^ 2 ∂G.probHaar + ∫ g, (R.mat g i j).im ^ 2 ∂G.probHaar)
        = ∑ i, ∑ j, ∫ g, ((R.mat g i j).re ^ 2 + (R.mat g i j).im ^ 2) ∂G.probHaar :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
            (integral_add (ire i j) (iim i j)).symm
      _ = ∑ i, ∫ g, ∑ j, ((R.mat g i j).re ^ 2 + (R.mat g i j).im ^ 2) ∂G.probHaar :=
          Finset.sum_congr rfl fun i _ => (integral_finsetSum _ fun j _ => iadd i j).symm
      _ = ∫ g, ∑ i, ∑ j, ((R.mat g i j).re ^ 2 + (R.mat g i j).im ^ 2) ∂G.probHaar :=
          (integral_finsetSum _ fun i _ => isum i).symm
      _ = d := h1
  have hsum : num R β ^ 2 * d ≤ (linkZ G β - Real.exp (-(2 * β))) ^ 2 * d := by
    rw [← htot, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [mul_add, mul_add]
    exact add_le_add (bre i j) (bim i j)
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
  have hsq : num R β ^ 2 ≤ (linkZ G β - Real.exp (-(2 * β))) ^ 2 := le_of_mul_le_mul_right hsum hdpos
  exact abs_le_of_sq_le_sq hsq (sub_nonneg.mpr (exp_le_linkZ G hβ))

end YangMills.RepLetter
