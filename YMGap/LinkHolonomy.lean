import YMGap.PolyakovClasses

/-!
# Link holonomies on a walk: flat links are extremal, and the index pair (2026-11-16)

## Where this comes from

The thesis's Chapter 10 §10.1.3b puts `U(1)` link phases on the edges of the isogeny graph,
`(B_A)ᵢⱼ = Bᵢⱼ e^{iAᵢⱼ}`, and finds: the one-Grassmann determinant `det(1 − B_A/z)` has
`−log det = Σ_k Tr B_Aᵏ/(k zᵏ)`, each closed walk weighted by its Wilson loop, so flat links maximise it; adding
a charged boson with kernel `r − B_A` gives the link potential
`Σ_k (r⁻ᵏ − z⁻ᵏ)/k · [Tr Bᵏ − Tr B_Aᵏ] ≥ 0`, zero at `r = z`. Read against *The Hawking–Page transition at weak
coupling* (hexagon:2611.00175v1) in Chapter 5 §5.5.5 item (xxx): the Grassmann sign is the periodic (index)
fermion, the pair is "boson minus fermion per winding", and the boson's condition `r > q + 1` is the existence
condition of the link model (the pole at hopping `1/(q + 1)`).

This file proves those statements for any nonnegative matrix and any reversible walk.

## What is here

* `phased B A`, `norm_phased`, **`norm_phased_pow_le`**: with link phases, every entry of the `k`-th power is at
  most the entry without them, `‖(B_Aᵏ)ᵢⱼ‖ ≤ (Bᵏ)ᵢⱼ`: a sum over walks, each with a phase of modulus one.
* **`re_trace_phased_pow_le`**: `Re Tr B_Aᵏ ≤ Tr Bᵏ`: flat links maximise every closed-walk sum.
* **`index_pair_term_nonneg`**, `index_pair_term_eq_zero`: for `0 < r ≤ z` each term
  `(r⁻ᵏ − z⁻ᵏ)(Tr Bᵏ − Re Tr B_Aᵏ)` of the link potential is nonnegative, and at `r = z` it vanishes for every
  link field: the boson and the Grassmann multiplet cancel exactly.
* `Walk.linkEnergy`: the hopping term of a charged field in polar form,
  `Σ cᵢⱼ rᵢ rⱼ cos(χᵢ − χⱼ − Aᵢⱼ)`.
* **`Walk.linkEnergy_le_flat`**, **`Walk.linkEnergy_le_norm`**: for every link field it is at most its value at
  flat links and aligned phases, which is at most `Σ πᵢ rᵢ²` (the diamagnetic inequality for the walk).
* **`Walk.boson_form_ge`**: the charged boson's form `ρ Σ πᵢ rᵢ² − linkEnergy` is at least `(ρ − 1) Σ πᵢ rᵢ²` for
  every link field. For a family the walk is `B_q/(q + 1)`, so `ρ > 1` is `r > q + 1`.
* `Walk.linkEnergy_gauge`: a change of site phases with the matching change of the link field changes nothing.
* `Walk.linkEnergy_unit`: at unit modulus and flat links it is minus the Polyakov coupling of
  `YMGap/PolyakovClasses.lean`.

## What is not here

The determinant identities themselves (the logarithm series), a measure on the link field, a plaquette term, and
any non-abelian link. The links are abelian phases on a finite graph. Nothing here is a step on
`WordLossContraction`.
-/

set_option autoImplicit false

namespace YangMills

open Finset

section Matrices

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **A matrix with link phases**: `(B_A)ᵢⱼ = Bᵢⱼ e^{iAᵢⱼ}`. -/
noncomputable def phased (B : Matrix ι ι ℝ) (A : ι → ι → ℝ) : Matrix ι ι ℂ :=
  fun i j => (B i j : ℂ) * Complex.exp ((A i j : ℂ) * Complex.I)

omit [Fintype ι] [DecidableEq ι] in
lemma norm_phased (B : Matrix ι ι ℝ) (hB : ∀ i j, 0 ≤ B i j) (A : ι → ι → ℝ) (i j : ι) :
    ‖phased B A i j‖ = B i j := by
  rw [phased, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (hB i j)]

/-- **Every walk sum is largest at flat links**: `‖(B_Aᵏ)ᵢⱼ‖ ≤ (Bᵏ)ᵢⱼ`. -/
theorem norm_phased_pow_le (B : Matrix ι ι ℝ) (hB : ∀ i j, 0 ≤ B i j) (A : ι → ι → ℝ) (k : ℕ) (i j : ι) :
    ‖(phased B A ^ k) i j‖ ≤ (B ^ k) i j := by
  induction k generalizing i j with
  | zero =>
    rw [pow_zero, pow_zero, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  | succ k ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    calc ‖∑ l, (phased B A ^ k) i l * phased B A l j‖
        ≤ ∑ l, ‖(phased B A ^ k) i l * phased B A l j‖ := norm_sum_le _ _
      _ = ∑ l, ‖(phased B A ^ k) i l‖ * B l j :=
          Finset.sum_congr rfl fun l _ => by rw [norm_mul, norm_phased B hB]
      _ ≤ ∑ l, (B ^ k) i l * B l j :=
          Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_right (ih i l) (hB l j)

/-- **Flat links maximise every closed-walk sum**: `Re Tr B_Aᵏ ≤ Tr Bᵏ`. Each closed walk carries its Wilson
loop, a phase of modulus one. -/
theorem re_trace_phased_pow_le (B : Matrix ι ι ℝ) (hB : ∀ i j, 0 ≤ B i j) (A : ι → ι → ℝ) (k : ℕ) :
    (Matrix.trace (phased B A ^ k)).re ≤ Matrix.trace (B ^ k) := by
  unfold Matrix.trace
  rw [Complex.re_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.diag_apply]
  exact (Complex.re_le_norm _).trans (norm_phased_pow_le B hB A k i i)

/-- **The index pair, term by term.** A charged boson at weight `1/r` and a Grassmann multiplet at weight `1/z`
with `0 < r ≤ z`: every term `(r⁻ᵏ − z⁻ᵏ)(Tr Bᵏ − Re Tr B_Aᵏ)` of the link potential is nonnegative, so flat
links are its minimum. -/
theorem index_pair_term_nonneg (B : Matrix ι ι ℝ) (hB : ∀ i j, 0 ≤ B i j) (A : ι → ι → ℝ) {r z : ℝ}
    (hr : 0 < r) (hrz : r ≤ z) (k : ℕ) :
    0 ≤ (r⁻¹ ^ k - z⁻¹ ^ k) * (Matrix.trace (B ^ k) - (Matrix.trace (phased B A ^ k)).re) := by
  have hz : 0 < z := lt_of_lt_of_le hr hrz
  have h1 : z⁻¹ ^ k ≤ r⁻¹ ^ k :=
    pow_le_pow_left₀ (inv_nonneg.mpr hz.le) (inv_anti₀ hr hrz) k
  exact mul_nonneg (by linarith) (by linarith [re_trace_phased_pow_le B hB A k])

/-- **At equal weights the pair cancels**: the term vanishes for every link field. -/
theorem index_pair_term_eq_zero (B : Matrix ι ι ℝ) (A : ι → ι → ℝ) (z : ℝ) (k : ℕ) :
    (z⁻¹ ^ k - z⁻¹ ^ k) * (Matrix.trace (B ^ k) - (Matrix.trace (phased B A ^ k)).re) = 0 := by
  rw [sub_self, zero_mul]

end Matrices

namespace Walk

variable {ι : Type*} [Fintype ι] (w : Walk ι)

/-- **The hopping term of a charged field** `φᵢ = rᵢ e^{iχᵢ}` in a link field `A`:
`Re Σ cᵢⱼ φ̄ᵢ e^{iAᵢⱼ} φⱼ = Σ cᵢⱼ rᵢ rⱼ cos(χᵢ − χⱼ − Aᵢⱼ)`. -/
noncomputable def linkEnergy (A : ι → ι → ℝ) (r χ : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, w.c i j * (r i * r j * Real.cos (χ i - χ j - A i j))

/-- **Flat links and aligned phases maximise the hopping.** -/
theorem linkEnergy_le_flat (A : ι → ι → ℝ) (r χ : ι → ℝ) (hr : ∀ i, 0 ≤ r i) :
    w.linkEnergy A r χ ≤ ∑ i, ∑ j, w.c i j * (r i * r j) := by
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (mul_nonneg (hr i) (hr j)) (Real.cos_le_one _)) (w.c_nonneg i j)

/-- The flat hopping is at most the norm: `Σ cᵢⱼ rᵢ rⱼ ≤ Σ πᵢ rᵢ²`. -/
theorem flat_le_norm (r : ι → ℝ) : ∑ i, ∑ j, w.c i j * (r i * r j) ≤ ∑ i, w.π i * r i ^ 2 := by
  have h := w.loss_nonneg r
  rw [w.loss_eq] at h
  have e : ∑ i, w.π i * (r i * w.step r i) = ∑ i, ∑ j, w.c i j * (r i * r j) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Walk.step, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by simp only [Walk.c]; ring
  linarith

/-- **The diamagnetic inequality for the walk**: in any link field the hopping term is at most `Σ πᵢ rᵢ²`. -/
theorem linkEnergy_le_norm (A : ι → ι → ℝ) (r χ : ι → ℝ) (hr : ∀ i, 0 ≤ r i) :
    w.linkEnergy A r χ ≤ ∑ i, w.π i * r i ^ 2 :=
  (w.linkEnergy_le_flat A r χ hr).trans (w.flat_le_norm r)

/-- **The charged boson's kernel is positive in every link field.** For `ρ > 1` the form
`ρ Σ πᵢ rᵢ² − linkEnergy` is at least `(ρ − 1) Σ πᵢ rᵢ²`. For a family of lattice classes the walk is
`B_q/(q + 1)`, so this is the kernel `r − B_A` with `r = ρ (q + 1) > q + 1`. -/
theorem boson_form_ge (A : ι → ι → ℝ) (r χ : ι → ℝ) (hr : ∀ i, 0 ≤ r i) (ρ : ℝ) :
    (ρ - 1) * ∑ i, w.π i * r i ^ 2 ≤ ρ * ∑ i, w.π i * r i ^ 2 - w.linkEnergy A r χ := by
  have h := w.linkEnergy_le_norm A r χ hr
  linarith

/-- **Gauge invariance**: changing the site phases by `θ` and the link field by `θᵢ − θⱼ` changes nothing. -/
theorem linkEnergy_gauge (A : ι → ι → ℝ) (r χ θ : ι → ℝ) :
    w.linkEnergy (fun i j => A i j + θ i - θ j) r (fun i => χ i + θ i) = w.linkEnergy A r χ := by
  unfold linkEnergy
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have e : χ i + θ i - (χ j + θ j) - (A i j + θ i - θ j) = χ i - χ j - A i j := by ring
  rw [e]

/-- At unit modulus and flat links the hopping term is minus the Polyakov coupling. -/
theorem linkEnergy_unit (χ : ι → ℝ) :
    w.linkEnergy (fun _ _ => 0) (fun _ => 1) χ = -w.phaseEnergy χ := by
  unfold linkEnergy phaseEnergy
  simp

end Walk

end YangMills
