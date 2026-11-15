import YMGap.HalfEnergy

/-!
# Squares: the Wilson energy, and the reflection form as a difference of two squares (2026-11-15)

Two elementary identities on the submission's lattice, stated because the rest of the project keeps using their
shape.

## The Wilson energy is a sum of squares

For a unitary matrix `M` of size `N`, `Σ_{ij} |δ_{ij} − M_{ij}|² = 2N − 2 Re tr M`. So each plaquette term of
`wilsonEnergy` is a square, `1 − Re tr U_p / N = ‖1 − U_p‖² / (2N)` with the Frobenius norm, and the lattice law is
`exp(−β · Σ_p ‖1 − U_p‖²/(2N))`: one coupling in front of a sum of squares of the lattice curvature.

* `sum_normSq_one_sub_of_unitary`, **`wilsonEnergy_eq_sum_sq`**.

## The reflection form is a difference of two squares

For complex numbers, `4 Re(a b̄) = |a + b|² − |a − b|²`. With `a` an observable on the positive half and `b` the
same observable on the reflected half, the reflection form is the square of the part even under the reflection
minus the square of the part odd under it. The space of all square-integrable observables with this form is
indefinite, with the reflection as its fundamental symmetry; reflection positivity says that on observables of the
positive half the odd part is dominated by the even part.

* `four_re_mul_conj`.
* **`WilsonReflection.odd_le_even`**: for a bounded measurable observable `φ` of the shared and positive links,
  `∫ |φ(positive) − φ(negative)|² ≤ ∫ |φ(positive) + φ(negative)|²` under `wilsonLaw`, at every real `β`.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills

open MeasureTheory
open scoped BigOperators ComplexConjugate

/-! ## The Wilson energy is a sum of squares -/

/-- For a unitary matrix, `Σ_{ij} |δ_{ij} − M_{ij}|² = 2N − 2 Re tr M`. -/
lemma sum_normSq_one_sub_of_unitary {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ)
    (hM : M ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    ∑ i, ∑ j, Complex.normSq ((1 : Matrix (Fin N) (Fin N) ℂ) i j - M i j)
      = 2 * (N : ℝ) - 2 * M.trace.re := by
  have hrow : ∀ i, ∑ j, Complex.normSq (M i j) = 1 := by
    intro i
    have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp hM) i) i
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
    have h' : ∑ j, ((Complex.normSq (M i j) : ℝ) : ℂ) = 1 := by
      rw [← h]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.star_apply, Complex.star_def, Complex.mul_conj]
    exact_mod_cast h'
  have h1 : ∀ i, ∑ j, Complex.normSq ((1 : Matrix (Fin N) (Fin N) ℂ) i j) = 1 := by
    intro i
    simp [Matrix.one_apply]
  have h2 : ∀ i, ∑ j, ((1 : Matrix (Fin N) (Fin N) ℂ) i j * conj (M i j)).re = (M i i).re := by
    intro i
    rw [Finset.sum_eq_single i]
    · rw [Matrix.one_apply_eq, one_mul, Complex.conj_re]
    · intro j _ hji
      rw [Matrix.one_apply_ne (Ne.symm hji), zero_mul, Complex.zero_re]
    · intro h
      exact absurd (Finset.mem_univ i) h
  have hterm : ∀ i, ∑ j, Complex.normSq ((1 : Matrix (Fin N) (Fin N) ℂ) i j - M i j)
      = 2 - 2 * (M i i).re := by
    intro i
    simp_rw [Complex.normSq_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [h1, hrow, h2]
    ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [Matrix.trace, Complex.re_sum]
  simp
  ring

/-- **The Wilson energy is a sum of squares**: each plaquette term is `‖1 − U_p‖² / (2N)`, with the Frobenius
norm and `N` the size of the matrices. -/
theorem wilsonEnergy_eq_sum_sq {g : GaugeGroup} {l : ℕ+} (U : Configuration g l) :
    wilsonEnergy U = ∑ p : Site l × Directions,
      (∑ i, ∑ j, Complex.normSq ((1 : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) i j
        - (plaquette U p.1 p.2.val.1 p.2.val.2).val.val i j)) / (2 * ((g.n + 1 : ℕ) : ℝ)) := by
  unfold wilsonEnergy
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [sum_normSq_one_sub_of_unitary _ (plaquette U p.1 p.2.val.1 p.2.val.2).val.2]
  have hN : ((g.n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

/-! ## The reflection form is a difference of two squares -/

/-- `4 Re(a b̄) = |a + b|² − |a − b|²`. -/
lemma four_re_mul_conj (a b : ℂ) : 4 * (a * conj b).re = ‖a + b‖ ^ 2 - ‖a - b‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im]
  ring

variable {g : GaugeGroup} {l : ℕ+}

namespace WilsonReflection

variable {haar : Measure g.image} (R : WilsonReflection g l haar)

/-- **On observables of the positive half, the part odd under the reflection is dominated by the even part.**
This is reflection positivity written as a difference of two squares. -/
theorem odd_le_even [IsProbabilityMeasure haar] (β : ℝ) (φ : R.Shared × R.Half → ℂ) (hφ : Measurable φ)
    (C : ℝ) (hC : ∀ z, ‖φ z‖ ≤ C) :
    ∫ U : Configuration g l, ‖φ (R.pos U) - φ (R.neg U)‖ ^ 2 ∂wilsonLaw g l β haar
      ≤ ∫ U : Configuration g l, ‖φ (R.pos U) + φ (R.neg U)‖ ^ 2 ∂wilsonLaw g l β haar := by
  haveI : IsProbabilityMeasure (wilsonLaw g l β haar) := isProbabilityMeasure_wilsonLaw β haar
  obtain ⟨r, hr0, hr⟩ := R.reflection_positive β φ hφ C hC
  have hsplit : Measurable R.split := R.measurePreserving.measurable
  have hpos : Measurable fun U : Configuration g l => φ (R.pos U) :=
    hφ.comp (hsplit.fst.prodMk hsplit.snd.fst)
  have hneg : Measurable fun U : Configuration g l => φ (R.neg U) :=
    hφ.comp (hsplit.fst.prodMk hsplit.snd.snd)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC (R.pos (fun _ => 1)))
  have hprod : Integrable (fun U : Configuration g l => φ (R.pos U) * conj (φ (R.neg U)))
      (wilsonLaw g l β haar) := by
    refine Integrable.of_bound (hpos.mul (Complex.continuous_conj.measurable.comp hneg)).aestronglyMeasurable (C * C)
      (ae_of_all _ fun U => ?_)
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul (hC _) (hC _) (norm_nonneg _) hC0
  have hplus : Integrable (fun U : Configuration g l => ‖φ (R.pos U) + φ (R.neg U)‖ ^ 2)
      (wilsonLaw g l β haar) := by
    refine Integrable.of_bound ((hpos.add hneg).norm.pow_const 2).aestronglyMeasurable ((C + C) ^ 2)
      (ae_of_all _ fun U => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans (add_le_add (hC _) (hC _))) 2
  have hminus : Integrable (fun U : Configuration g l => ‖φ (R.pos U) - φ (R.neg U)‖ ^ 2)
      (wilsonLaw g l β haar) := by
    refine Integrable.of_bound ((hpos.sub hneg).norm.pow_const 2).aestronglyMeasurable ((C + C) ^ 2)
      (ae_of_all _ fun U => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add (hC _) (hC _))) 2
  have hre : ∫ U : Configuration g l, (φ (R.pos U) * conj (φ (R.neg U))).re ∂wilsonLaw g l β haar = r := by
    have h := integral_re hprod
    rw [hr] at h
    simpa using h
  have hdiff : ∫ U : Configuration g l, ‖φ (R.pos U) + φ (R.neg U)‖ ^ 2 ∂wilsonLaw g l β haar
      - ∫ U : Configuration g l, ‖φ (R.pos U) - φ (R.neg U)‖ ^ 2 ∂wilsonLaw g l β haar = 4 * r := by
    rw [← integral_sub hplus hminus, ← hre, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun U => ?_)
    exact (four_re_mul_conj _ _).symm
  linarith

end WilsonReflection

end YangMills
