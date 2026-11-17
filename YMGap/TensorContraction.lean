import Mathlib

/-!
# A contraction on each link is a contraction on the slice (2026-11-16)

The kinetic step of the Wilson theory is a product over the links of a slice of one-link operators. Each one-link
operator fixes the functions that do not depend on its link and contracts the functions with zero average over
its link (for the Wilson weight, by the Doeblin constant `1 − e^{−2β}/linkZ`, or by the largest nontrivial letter).
This file proves, in a Hilbert space and with no measure theory, that the product then contracts everything
orthogonal to the functions that depend on no link, by the same constant. It is the tensorisation step behind
`YangMills.LetterFlip.KineticContraction`.

## What is here

For a family of commuting operators `K v` and commuting self-adjoint idempotents `E v` (the average over the link
`v`), with `K v` a contraction that commutes with every `E w`, fixes the range of `E v`, and contracts the kernel of
`E v` by `ℓ`:

* `norm_list_prod_le`: a product of contractions is a contraction.
* **`form_list_prod_le`**: for every list `l` of links and every `h`,
  `⟪h, (∏_{v ∈ l} K v) h⟫ ≤ ℓ ‖h‖² + (1 − ℓ) ‖(∏_{v ∈ l} E v) h‖²`. By induction on the list: split `h` into its
  average over the first link and the rest; the average is handled by the shorter list, the rest by the contraction
  on that link, and the cross terms vanish.
* **`form_le_of_average_eq_zero`**: if the full average of `h` vanishes, `⟪h, K h⟫ ≤ ℓ ‖h‖²`.
* **`normSq_list_prod_le`**, `norm_le_of_average_eq_zero`: the norm version,
  `‖(∏ K v) h‖² ≤ ℓ² ‖h‖² + (1 − ℓ²) ‖(∏ E v) h‖²`, hence `‖K h‖ ≤ ℓ ‖h‖` at zero full average.
* **`form_gauge_le`**: the same with a further self-adjoint idempotent contraction `A` (the average over gauge
  transformations) that commutes with the product and does not change the full average:
  `⟪h, K (A h)⟫ ≤ ℓ ‖h‖²` for `h` of zero full average, `0 ≤ ℓ`.

## What is not here

The operators themselves. The one-link contraction (Doeblin) is `YMGap/KineticDoeblin.lean`; the one-link step and
the averages as operators on the continuous functions of a family of links, with the `L²` form, are
`YMGap/SliceTensor.lean`; the identification of the product with gauge average with `PlaquetteLetter.kin`, which
concludes `KineticContraction`, is `YMGap/KineticSlice.lean`.
-/

set_option autoImplicit false

namespace YangMills.TensorContraction

variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : Type*}

/-- A product of contractions is a contraction. -/
lemma norm_list_prod_le (K : ι → H →L[ℝ] H) (hK : ∀ v x, ‖K v x‖ ≤ ‖x‖) (l : List ι) (x : H) :
    ‖(l.map K).prod x‖ ≤ ‖x‖ := by
  induction l generalizing x with
  | nil => simp
  | cons v l ih =>
    rw [List.map_cons, List.prod_cons, mul_apply_eq_comp]
    exact (hK v _).trans (ih x)

/-- Pointwise form of commutation. -/
lemma commute_apply {S T : H →L[ℝ] H} (h : Commute S T) (x : H) : S (T x) = T (S x) := by
  have := congrArg (fun U : H →L[ℝ] H => U x) h.eq
  simpa [mul_apply_eq_comp] using this

/-- **A contraction on each link is a contraction on the slice.** -/
theorem form_list_prod_le (K E : ι → H →L[ℝ] H) (ℓ : ℝ)
    (hE_idem : ∀ v x, E v (E v x) = E v x)
    (hE_sa : ∀ v x y, inner ℝ (E v x) y = inner ℝ x (E v y))
    (hEE : ∀ v w, Commute (E v) (E w))
    (hKE : ∀ v w, Commute (K v) (E w))
    (hKK : ∀ v w, Commute (K v) (K w))
    (hK_le : ∀ v x, ‖K v x‖ ≤ ‖x‖)
    (hK_fix : ∀ v x, K v (E v x) = E v x)
    (hK_contr : ∀ v x, E v x = 0 → ‖K v x‖ ≤ ℓ * ‖x‖)
    (l : List ι) (h : H) :
    inner ℝ h ((l.map K).prod h) ≤ ℓ * ‖h‖ ^ 2 + (1 - ℓ) * ‖(l.map E).prod h‖ ^ 2 := by
  induction l generalizing h with
  | nil =>
    simp only [List.map_nil, List.prod_nil, one_apply_eq_self, real_inner_self_eq_norm_sq]
    exact le_of_eq (by ring)
  | cons v l ih =>
    simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp]
    -- the products over the shorter list commute with the operators of the first link
    have cK'E : ∀ x, (l.map K).prod (E v x) = E v ((l.map K).prod x) := fun x =>
      commute_apply (Commute.list_prod_left _ _ fun T hT => by
        obtain ⟨w, _, rfl⟩ := List.mem_map.mp hT
        exact hKE w v) x
    have cE'E : ∀ x, (l.map E).prod (E v x) = E v ((l.map E).prod x) := fun x =>
      commute_apply (Commute.list_prod_left _ _ fun T hT => by
        obtain ⟨w, _, rfl⟩ := List.mem_map.mp hT
        exact hEE w v) x
    have cKvK' : ∀ x, K v ((l.map K).prod x) = (l.map K).prod (K v x) := fun x =>
      commute_apply (Commute.list_prod_right _ _ fun T hT => by
        obtain ⟨w, _, rfl⟩ := List.mem_map.mp hT
        exact hKK v w) x
    have cKvE : ∀ x, K v (E v x) = E v (K v x) := fun x => commute_apply (hKE v v) x
    have hK'n : ∀ x, ‖(l.map K).prod x‖ ≤ ‖x‖ := norm_list_prod_le K hK_le l
    -- split `h` into its average over the first link and the rest
    have hEg : E v (h - E v h) = 0 := by rw [map_sub, hE_idem, sub_self]
    have hsplit : h = E v h + (h - E v h) := by abel
    have horth : inner ℝ (E v h) (h - E v h) = 0 := by rw [hE_sa, hEg, inner_zero_right]
    have hpyth : ‖h‖ ^ 2 = ‖E v h‖ ^ 2 + ‖h - E v h‖ ^ 2 := by
      have h1 := norm_add_sq_real (E v h) (h - E v h)
      rw [← hsplit, horth] at h1
      linarith
    -- the image of `h`, in two pieces
    have e1 : K v ((l.map K).prod h) =
        (l.map K).prod (E v h) + (l.map K).prod (K v (h - E v h)) := by
      have h2 : K v ((l.map K).prod h) =
          K v ((l.map K).prod (E v h)) + K v ((l.map K).prod (h - E v h)) := by
        rw [← map_add, ← map_add, add_sub_cancel]
      rw [h2, cKvK' (E v h), hK_fix, cKvK' (h - E v h)]
    -- the first piece lies in the range of the average, the second in its kernel
    have r1 : (l.map K).prod (E v h) = E v ((l.map K).prod (E v h)) := by rw [← cK'E, hE_idem]
    have r2 : E v ((l.map K).prod (K v (h - E v h))) = 0 := by
      rw [← cK'E, ← cKvE, hEg, map_zero, map_zero]
    have t1 : inner ℝ h ((l.map K).prod (E v h)) = inner ℝ (E v h) ((l.map K).prod (E v h)) := by
      conv_lhs => rw [r1]
      rw [← hE_sa]
    have t2 : inner ℝ h ((l.map K).prod (K v (h - E v h))) =
        inner ℝ (h - E v h) ((l.map K).prod (K v (h - E v h))) := by
      have h3 : inner ℝ (E v h) ((l.map K).prod (K v (h - E v h))) = 0 := by
        rw [hE_sa, r2, inner_zero_right]
      have h8 : inner ℝ h ((l.map K).prod (K v (h - E v h))) =
          inner ℝ (E v h) ((l.map K).prod (K v (h - E v h))) +
            inner ℝ (h - E v h) ((l.map K).prod (K v (h - E v h))) := by
        rw [← inner_add_left, add_sub_cancel]
      rw [h8, h3, zero_add]
    -- bound the two pieces
    have b1 := ih (E v h)
    have b2 : inner ℝ (h - E v h) ((l.map K).prod (K v (h - E v h))) ≤ ℓ * ‖h - E v h‖ ^ 2 := by
      have h4 := real_inner_le_norm (h - E v h) ((l.map K).prod (K v (h - E v h)))
      have h5 := hK'n (K v (h - E v h))
      have h6 := hK_contr v (h - E v h) hEg
      have h7 : ‖h - E v h‖ * ‖(l.map K).prod (K v (h - E v h))‖ ≤ ‖h - E v h‖ * (ℓ * ‖h - E v h‖) :=
        mul_le_mul_of_nonneg_left (h5.trans h6) (norm_nonneg _)
      nlinarith [h4, h7]
    have hEl : E v ((l.map E).prod h) = (l.map E).prod (E v h) := (cE'E h).symm
    rw [e1, inner_add_right, t1, t2, hEl, hpyth]
    nlinarith [b1, b2]

/-- **With zero full average the product contracts by `ℓ`.** -/
theorem form_le_of_average_eq_zero (K E : ι → H →L[ℝ] H) (ℓ : ℝ)
    (hE_idem : ∀ v x, E v (E v x) = E v x)
    (hE_sa : ∀ v x y, inner ℝ (E v x) y = inner ℝ x (E v y))
    (hEE : ∀ v w, Commute (E v) (E w))
    (hKE : ∀ v w, Commute (K v) (E w))
    (hKK : ∀ v w, Commute (K v) (K w))
    (hK_le : ∀ v x, ‖K v x‖ ≤ ‖x‖)
    (hK_fix : ∀ v x, K v (E v x) = E v x)
    (hK_contr : ∀ v x, E v x = 0 → ‖K v x‖ ≤ ℓ * ‖x‖)
    (l : List ι) (h : H) (h0 : (l.map E).prod h = 0) :
    inner ℝ h ((l.map K).prod h) ≤ ℓ * ‖h‖ ^ 2 := by
  have := form_list_prod_le K E ℓ hE_idem hE_sa hEE hKE hKK hK_le hK_fix hK_contr l h
  rw [h0, norm_zero] at this
  linarith

/-- **The norm version.** Under the same hypotheses,
`‖(∏ K v) h‖² ≤ ℓ² ‖h‖² + (1 − ℓ²) ‖(∏ E v) h‖²`: the two pieces of the image are orthogonal, the first is handled
by the shorter list and the second by the contraction on the first link. -/
theorem normSq_list_prod_le (K E : ι → H →L[ℝ] H) (ℓ : ℝ)
    (hE_idem : ∀ v x, E v (E v x) = E v x)
    (hE_sa : ∀ v x y, inner ℝ (E v x) y = inner ℝ x (E v y))
    (hEE : ∀ v w, Commute (E v) (E w))
    (hKE : ∀ v w, Commute (K v) (E w))
    (hKK : ∀ v w, Commute (K v) (K w))
    (hK_le : ∀ v x, ‖K v x‖ ≤ ‖x‖)
    (hK_fix : ∀ v x, K v (E v x) = E v x)
    (hK_contr : ∀ v x, E v x = 0 → ‖K v x‖ ≤ ℓ * ‖x‖)
    (l : List ι) (h : H) :
    ‖(l.map K).prod h‖ ^ 2 ≤ ℓ ^ 2 * ‖h‖ ^ 2 + (1 - ℓ ^ 2) * ‖(l.map E).prod h‖ ^ 2 := by
  induction l generalizing h with
  | nil =>
    simp only [List.map_nil, List.prod_nil, one_apply_eq_self]
    exact le_of_eq (by ring)
  | cons v l ih =>
    simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp]
    have cK'E : ∀ x, (l.map K).prod (E v x) = E v ((l.map K).prod x) := fun x =>
      commute_apply (Commute.list_prod_left _ _ fun T hT => by
        obtain ⟨w, _, rfl⟩ := List.mem_map.mp hT
        exact hKE w v) x
    have cE'E : ∀ x, (l.map E).prod (E v x) = E v ((l.map E).prod x) := fun x =>
      commute_apply (Commute.list_prod_left _ _ fun T hT => by
        obtain ⟨w, _, rfl⟩ := List.mem_map.mp hT
        exact hEE w v) x
    have cKvK' : ∀ x, K v ((l.map K).prod x) = (l.map K).prod (K v x) := fun x =>
      commute_apply (Commute.list_prod_right _ _ fun T hT => by
        obtain ⟨w, _, rfl⟩ := List.mem_map.mp hT
        exact hKK v w) x
    have cKvE : ∀ x, K v (E v x) = E v (K v x) := fun x => commute_apply (hKE v v) x
    have hK'n : ∀ x, ‖(l.map K).prod x‖ ≤ ‖x‖ := norm_list_prod_le K hK_le l
    have hEg : E v (h - E v h) = 0 := by rw [map_sub, hE_idem, sub_self]
    have hsplit : h = E v h + (h - E v h) := by abel
    have horth : inner ℝ (E v h) (h - E v h) = 0 := by rw [hE_sa, hEg, inner_zero_right]
    have hpyth : ‖h‖ ^ 2 = ‖E v h‖ ^ 2 + ‖h - E v h‖ ^ 2 := by
      have h1 := norm_add_sq_real (E v h) (h - E v h)
      rw [← hsplit, horth] at h1
      linarith
    have e1 : K v ((l.map K).prod h) =
        (l.map K).prod (E v h) + (l.map K).prod (K v (h - E v h)) := by
      have h2 : K v ((l.map K).prod h) =
          K v ((l.map K).prod (E v h)) + K v ((l.map K).prod (h - E v h)) := by
        rw [← map_add, ← map_add, add_sub_cancel]
      rw [h2, cKvK' (E v h), hK_fix, cKvK' (h - E v h)]
    have r1 : (l.map K).prod (E v h) = E v ((l.map K).prod (E v h)) := by rw [← cK'E, hE_idem]
    have r2 : E v ((l.map K).prod (K v (h - E v h))) = 0 := by
      rw [← cK'E, ← cKvE, hEg, map_zero, map_zero]
    -- the two pieces are orthogonal
    have hcross : inner ℝ ((l.map K).prod (E v h)) ((l.map K).prod (K v (h - E v h))) = 0 := by
      rw [r1, hE_sa, r2, inner_zero_right]
    have hsum : ‖(l.map K).prod (E v h) + (l.map K).prod (K v (h - E v h))‖ ^ 2 =
        ‖(l.map K).prod (E v h)‖ ^ 2 + ‖(l.map K).prod (K v (h - E v h))‖ ^ 2 := by
      have h1 := norm_add_sq_real ((l.map K).prod (E v h)) ((l.map K).prod (K v (h - E v h)))
      rw [hcross] at h1
      linarith
    have b1 := ih (E v h)
    have b2 : ‖(l.map K).prod (K v (h - E v h))‖ ^ 2 ≤ ℓ ^ 2 * ‖h - E v h‖ ^ 2 := by
      have h5 := (hK'n (K v (h - E v h))).trans (hK_contr v (h - E v h) hEg)
      have h6 := pow_le_pow_left₀ (norm_nonneg _) h5 2
      rw [mul_pow] at h6
      exact h6
    have hEl : E v ((l.map E).prod h) = (l.map E).prod (E v h) := (cE'E h).symm
    rw [e1, hsum, hEl, hpyth]
    nlinarith [b1, b2]

/-- **With zero full average the product contracts by `ℓ` in norm.** -/
theorem norm_le_of_average_eq_zero (K E : ι → H →L[ℝ] H) (ℓ : ℝ) (hℓ : 0 ≤ ℓ)
    (hE_idem : ∀ v x, E v (E v x) = E v x)
    (hE_sa : ∀ v x y, inner ℝ (E v x) y = inner ℝ x (E v y))
    (hEE : ∀ v w, Commute (E v) (E w))
    (hKE : ∀ v w, Commute (K v) (E w))
    (hKK : ∀ v w, Commute (K v) (K w))
    (hK_le : ∀ v x, ‖K v x‖ ≤ ‖x‖)
    (hK_fix : ∀ v x, K v (E v x) = E v x)
    (hK_contr : ∀ v x, E v x = 0 → ‖K v x‖ ≤ ℓ * ‖x‖)
    (l : List ι) (h : H) (h0 : (l.map E).prod h = 0) :
    ‖(l.map K).prod h‖ ≤ ℓ * ‖h‖ := by
  have := normSq_list_prod_le K E ℓ hE_idem hE_sa hEE hKE hKK hK_le hK_fix hK_contr l h
  rw [h0, norm_zero] at this
  refine le_of_sq_le_sq ?_ (mul_nonneg hℓ (norm_nonneg _))
  rw [mul_pow]
  linarith

/-- **The same with a gauge average.** `A` is a self-adjoint idempotent contraction that commutes with the product
of the `K v` and does not change the full average. Then `⟪h, K (A h)⟫ ≤ ℓ ‖h‖²` for `h` of zero full average. -/
theorem form_gauge_le (K E : ι → H →L[ℝ] H) (A : H →L[ℝ] H) (ℓ : ℝ) (hℓ : 0 ≤ ℓ)
    (hE_idem : ∀ v x, E v (E v x) = E v x)
    (hE_sa : ∀ v x y, inner ℝ (E v x) y = inner ℝ x (E v y))
    (hEE : ∀ v w, Commute (E v) (E w))
    (hKE : ∀ v w, Commute (K v) (E w))
    (hKK : ∀ v w, Commute (K v) (K w))
    (hK_le : ∀ v x, ‖K v x‖ ≤ ‖x‖)
    (hK_fix : ∀ v x, K v (E v x) = E v x)
    (hK_contr : ∀ v x, E v x = 0 → ‖K v x‖ ≤ ℓ * ‖x‖)
    (l : List ι)
    (hA_idem : ∀ x, A (A x) = A x)
    (hA_sa : ∀ x y, inner ℝ (A x) y = inner ℝ x (A y))
    (hA_le : ∀ x, ‖A x‖ ≤ ‖x‖)
    (hAK : ∀ x, (l.map K).prod (A x) = A ((l.map K).prod x))
    (hAE : ∀ x, (l.map E).prod (A x) = (l.map E).prod x)
    (h : H) (h0 : (l.map E).prod h = 0) :
    inner ℝ h ((l.map K).prod (A h)) ≤ ℓ * ‖h‖ ^ 2 := by
  have e1 : (l.map K).prod (A h) = A ((l.map K).prod (A h)) := by rw [← hAK, hA_idem]
  have e2 : inner ℝ h ((l.map K).prod (A h)) = inner ℝ (A h) ((l.map K).prod (A h)) := by
    conv_lhs => rw [e1]
    rw [← hA_sa]
  have h1 := form_le_of_average_eq_zero K E ℓ hE_idem hE_sa hEE hKE hKK hK_le hK_fix hK_contr l (A h)
    (by rw [hAE, h0])
  have h2 : ‖A h‖ ^ 2 ≤ ‖h‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hA_le h) 2
  rw [e2]
  nlinarith [mul_le_mul_of_nonneg_left h2 hℓ]

end YangMills.TensorContraction
