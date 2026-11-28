import YMGap.ClassCount

set_option autoImplicit false

noncomputable section

open Matrix Finset
open scoped InnerProductSpace ComplexOrder

namespace YangMills.ClassCount

open YangMills.InertiaFlow YangMills.TraceConcentration YangMills.Ramanujan167

/-! ### The gap is the difference: the degree minus the bound of Ramanujan -/

section Gap

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (F : HalfStepFamily ι)

/-- **The Hamiltonian of the class walk** in the frame of the masses: `H = (q + 1) − T_q`, that is `(q + 1)(1 − S)`
(the thesis's `H = 3I − B` at `q = 2`). -/
def ham : Matrix ι ι ℂ := ((((F.q : ℝ) + 1 : ℝ)) : ℂ) • (1 - sym F)

lemma op_ham (x : EuclideanSpace ℂ ι) :
    op (ham F) x = ((((F.q : ℝ) + 1 : ℝ)) : ℂ) • (x - op (sym F) x) := by
  simp only [ham, op, map_smul, map_sub, map_one]
  rfl

/-- **The vacuum has energy `0`.** -/
theorem ham_vac : op (ham F) (vac F) = 0 := by
  rw [op_ham, op_sym_vac, sub_self, smul_zero]

/-- `H` maps everything orthogonal to the vacuum. -/
lemma inner_vac_ham (x : EuclideanSpace ℂ ι) : ⟪vac F, op (ham F) x⟫_ℂ = 0 := by
  rw [op_ham, inner_smul_right, inner_sub_right]
  have hs : ⟪op (sym F) (vac F), x⟫_ℂ = ⟪vac F, op (sym F) x⟫_ℂ :=
    (op_isSymmetric (sym_hermitian F)) (vac F) x
  rw [← hs, op_sym_vac, sub_self, mul_zero]

/-- The energy form: `Re ⟪x, H x⟫ = (q + 1)(‖x‖² − Re ⟪x, S x⟫)`. -/
lemma inner_ham (x : EuclideanSpace ℂ ι) :
    (⟪x, op (ham F) x⟫_ℂ).re = ((F.q : ℝ) + 1) * (‖x‖ ^ 2 - (⟪x, op (sym F) x⟫_ℂ).re) := by
  rw [op_ham, inner_smul_right, inner_sub_right, inner_self_eq_norm_sq_to_K, Complex.re_ofReal_mul,
    Complex.sub_re]
  norm_cast

/-- **The gap is the difference of the degree and the bound of Ramanujan**: `(q + 1) − 2√q = (√q − 1)²`. -/
theorem gap_eq_sq (q : ℕ) : (q : ℝ) + 1 - 2 * Real.sqrt q = (Real.sqrt q - 1) ^ 2 := by
  rw [sub_sq, Real.sq_sqrt (Nat.cast_nonneg q)]
  ring

lemma kappa_eq_sq : F.kappa = (2 * Real.sqrt F.q / ((F.q : ℝ) + 1)) ^ 2 := by
  rw [HalfStepFamily.kappa, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  ring

lemma sym_norm_le (hR : F.Ramanujan) (x : EuclideanSpace ℂ ι) (hx : ⟪vac F, x⟫_ℂ = 0) :
    ‖op (sym F) x‖ ≤ 2 * Real.sqrt F.q / ((F.q : ℝ) + 1) * ‖x‖ := by
  have hs := sym_contracts F hR x hx
  rw [kappa_eq_sq, ← mul_pow] at hs
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hs

/-- **The mass gap of the class walk**: off the vacuum, `Re ⟪x, H x⟫ ≥ ((q + 1) − 2√q) ‖x‖²`. -/
theorem ham_gap (hR : F.Ramanujan) (x : EuclideanSpace ℂ ι) (hx : ⟪vac F, x⟫_ℂ = 0) :
    ((F.q : ℝ) + 1 - 2 * Real.sqrt F.q) * ‖x‖ ^ 2 ≤ (⟪x, op (ham F) x⟫_ℂ).re := by
  rw [inner_ham]
  have hq : (0 : ℝ) < (F.q : ℝ) + 1 := by positivity
  have h1 : (⟪x, op (sym F) x⟫_ℂ).re ≤ ‖x‖ * ‖op (sym F) x‖ :=
    (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  have h2 := mul_le_mul_of_nonneg_left (sym_norm_le F hR x hx) (norm_nonneg x)
  have e : ((F.q : ℝ) + 1 - 2 * Real.sqrt F.q) * ‖x‖ ^ 2
      = ((F.q : ℝ) + 1) * (‖x‖ ^ 2 - ‖x‖ * (2 * Real.sqrt F.q / ((F.q : ℝ) + 1) * ‖x‖)) := by
    field_simp
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_left (by linarith) hq.le

/-- **Every energy is the vacuum's `0` or at least the gap** `(q + 1) − 2√q = (√q − 1)²`. -/
theorem energy_zero_or_ge (hR : F.Ramanujan) {E : ℝ} {x : EuclideanSpace ℂ ι} (hx0 : x ≠ 0)
    (hE : op (ham F) x = (E : ℂ) • x) : E = 0 ∨ (Real.sqrt F.q - 1) ^ 2 ≤ E := by
  by_cases hE0 : E = 0
  · exact Or.inl hE0
  right
  have horth : ⟪vac F, x⟫_ℂ = 0 := by
    have h := inner_vac_ham F x
    rw [hE, inner_smul_right] at h
    exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast hE0)
  have hg := ham_gap F hR x horth
  rw [hE, inner_smul_right, inner_self_eq_norm_sq_to_K, gap_eq_sq] at hg
  have hre : ((E : ℂ) * ((‖x‖ : ℂ)) ^ 2).re = E * ‖x‖ ^ 2 := by
    rw [← Complex.ofReal_pow, Complex.re_ofReal_mul, Complex.ofReal_re]
  rw [hre] at hg
  have hpos : 0 < ‖x‖ ^ 2 := by positivity
  exact le_of_mul_le_mul_right hg hpos

/-- **The vacuum is unique**: away from `q = 1`, the energy `0` is only the multiples of `√m`. -/
theorem ham_kernel (hR : F.Ramanujan) (hq : F.q ≠ 1) [Nonempty ι] {x : EuclideanSpace ℂ ι}
    (hx : op (ham F) x = 0) : ∃ c : ℂ, x = c • vac F := by
  have hv : vac F ≠ 0 := vac_ne_zero F
  have hvv : (⟪vac F, vac F⟫_ℂ) ≠ 0 := inner_self_ne_zero.mpr hv
  set c : ℂ := ⟪vac F, x⟫_ℂ / ⟪vac F, vac F⟫_ℂ
  set y : EuclideanSpace ℂ ι := x - c • vac F with hy
  have hyo : ⟪vac F, y⟫_ℂ = 0 := by
    rw [hy, inner_sub_right, inner_smul_right]
    field_simp
    ring
  have hHy : op (ham F) y = 0 := by
    rw [hy, map_sub, map_smul, hx, ham_vac, smul_zero, sub_zero]
  have hg := ham_gap F hR y hyo
  rw [hHy, inner_zero_right, Complex.zero_re, gap_eq_sq] at hg
  have hs : Real.sqrt F.q - 1 ≠ 0 := by
    intro h
    have h1 : Real.sqrt F.q = 1 := by linarith
    rw [Real.sqrt_eq_one] at h1
    exact hq (by exact_mod_cast h1)
  have hpos : 0 < (Real.sqrt F.q - 1) ^ 2 := by positivity
  have hy0 : ‖y‖ ^ 2 ≤ 0 := by
    by_contra hc
    push Not at hc
    nlinarith
  have : y = 0 := by
    have : ‖y‖ = 0 := by nlinarith [norm_nonneg y]
    exact norm_eq_zero.mp this
  exact ⟨c, by rw [← sub_eq_zero]; exact this⟩

end Gap

/-! ### At level 167: the degree minus the bound -/

/-- **Strong** (`q = 3`, degree 4): the gap is at least `4 − 2√3 = (√3 − 1)²`. -/
theorem strong_gap (x : EuclideanSpace ℂ (Fin 15)) (hx : ⟪vac level167_three, x⟫_ℂ = 0) :
    (4 - 2 * Real.sqrt 3) * ‖x‖ ^ 2 ≤ (⟪x, op (ham level167_three) x⟫_ℂ).re := by
  have h := ham_gap level167_three level167_three_ramanujan x hx
  have e : ((level167_three.q : ℝ) + 1 - 2 * Real.sqrt level167_three.q) = 4 - 2 * Real.sqrt 3 := by
    norm_num [level167_three]
  rwa [e] at h

/-- **Weak** (`q = 5`, degree 6): the gap is at least `6 − 2√5 = (√5 − 1)²`. -/
theorem weak_gap (x : EuclideanSpace ℂ (Fin 15)) (hx : ⟪vac level167q5, x⟫_ℂ = 0) :
    (6 - 2 * Real.sqrt 5) * ‖x‖ ^ 2 ≤ (⟪x, op (ham level167q5) x⟫_ℂ).re := by
  have h := ham_gap level167q5 level167q5_ramanujan x hx
  have e : ((level167q5.q : ℝ) + 1 - 2 * Real.sqrt level167q5.q) = 6 - 2 * Real.sqrt 5 := by
    norm_num [level167q5]
  rwa [e] at h

theorem strong_gap_eq : 4 - 2 * Real.sqrt 3 = (Real.sqrt 3 - 1) ^ 2 := by
  have := gap_eq_sq 3
  norm_num at this
  linarith

/-- The weak gap is the golden one: `6 − 2√5 = (√5 − 1)² = 4/φ²`. -/
theorem weak_gap_golden : 6 - 2 * Real.sqrt 5 = 4 / Real.goldenRatio ^ 2 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < 1 + Real.sqrt 5 := by positivity
  rw [Real.goldenRatio, div_pow, eq_div_iff (by positivity)]
  nlinarith

/-- **From 3 to 5 the gap grows**: `(√3 − 1)² < (√5 − 1)²`. -/
theorem gap_grows : 4 - 2 * Real.sqrt 3 < 6 - 2 * Real.sqrt 5 := by
  have h3 : Real.sqrt 3 < 1 + Real.sqrt 5 / 1 := by
    have : Real.sqrt 3 < Real.sqrt 5 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have : (0 : ℝ) < 1 := one_pos
    linarith
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h3p : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg _
  have h5p : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg _
  nlinarith

/-- **The composite `T₁₅ = T₃ T₅`, degree `4 · 6 = 24`**: off the vacuum its energy form is at least
`24 − 2√3 · 2√5 = 24 − 4√15`, the degree minus the product of the bounds. -/
theorem composite_gap (x : EuclideanSpace ℂ (Fin 15)) (hx : ⟪vac level167_three, x⟫_ℂ = 0) :
    (24 - 4 * Real.sqrt 15) * ‖x‖ ^ 2 ≤
      24 * (‖x‖ ^ 2 - (⟪x, op (sym level167_three) (op (sym level167q5) x)⟫_ℂ).re) := by
  set P := op (sym level167_three) (op (sym level167q5) x)
  have hc := strong_weak_composite x hx
  have h15 : (Real.sqrt 15 / 6) ^ 2 = 5 / 12 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hP : ‖P‖ ≤ Real.sqrt 15 / 6 * ‖x‖ := by
    rw [← h15, ← mul_pow] at hc
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hc
  have h1 : (⟪x, P⟫_ℂ).re ≤ ‖x‖ * ‖P‖ := (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  have h2 := mul_le_mul_of_nonneg_left hP (norm_nonneg x)
  nlinarith [norm_nonneg x]

end YangMills.ClassCount
