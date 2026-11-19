import YMGap.TwoSidedWard

/-!
# The mixed Ward identity in four functions, and the second response of a family (2026-11-18)

Tom, 2026-11-18: "Yes, the family" (their `rotation_family_bound`, for the two-sided twist).

## Their family bound, and its three parts

`rotation_family_bound` (`RotationInequality.lean`) bounds below the second response to the commutator form of a
family, `Q = Σ_i Q(f_i, f̄_i)` with complex `f_i = a_i + i b_i` (so `Q` is `−i Σ_i cross(a_i, b_i)`). It is put
together from three statements:

1. `complexMixedResponse_ward` and `complexMixedResponse_paired`: the Ward identity in four functions, and its
   form for two complex functions. They turn `S(Q_i, Q̄_j)` into a mixed fourth response of the gradients plus
   the second response of the commutator form of the pair `(f_i, f_j)`.
2. `fourth_family_lower` (`FamilyLower.lean`): a direct lower bound on the sum of the mixed fourth responses of
   the family, `−(6β² + 4β√β + β)` times the Hilbert–Schmidt square of the gradients. It is an estimate of the
   naive observable, term by term, not a Ward identity.
3. `commutatorForm_bound` for every pair.

## What is proved here (part 1, and the assembly up to part 2)

* Section 1: `alt_quadratic`, the alternating sum over four signs of a quadratic form at a combination of four
  vectors is `32` times two values of its polar form.
* Section 2: the first and second derivatives of the energy of a corner twist along one axis are a linear and
  a symmetric bilinear form of the speeds (`Lg`, `Bg`, `axE_one_Lg`, `axE_two_Bg`); `secondBil`, the second
  response as a symmetric bilinear form (`secondResp_eq_bil`, `secondBil_add_left`, `secondBil_smul_left`,
  `secondBil_symm`, `secondBil_sum_left`, `secondBil_sum_right`).
* Section 3: `FR2`, the fourth response to the naive two-sided twist of `f A + h B`; **`mixedR`**, the mixed
  fourth response in four functions: the coefficient of `s₁ t₁ s₂ t₂` in the fourth response of
  `(s₁ f + s₂ h) A + (t₁ g + t₂ k) B`, written as the alternating sum over the signs divided by `4! · 2⁴`.
  **`mixed_ward`** (their `mixedResponse_ward`), in the plane of a triple, with `C = [A, B]`:

    `4 · mixedR f g h k = secondBil (cross f g) (cross h k) + secondBil (cross f k) (cross h g)`.

  `mixedR_diag` (their `mixedResponse_diagonal`): `2 · mixedR f g f g = secondResp (cross f g)`.
* Section 4: **`mixed_paired`** (their `complexMixedResponse_paired`, written with real and imaginary parts): for
  two pairs of functions `(a, b)`, `(c, d)`,

    `secondBil (cross a b) (cross c d) = mixedC a b c d + ¼ (secondResp (cross a c − cross b d) + secondResp (cross a d + cross b c))`,

  `mixedC` the real part of the mixed response of `a + i b` and `c + i d`. **`family_split`**: the second
  response to the commutator form of a family is the sum over the pairs of the family of `mixedC` plus a quarter
  of the two second responses of the pair. **`family_lower_of_mixed`**: with the bound of `CommutatorBound.lean`
  on the pair terms, for `β ≥ 0` and `C` in the Lie algebra,

    `−secondResp (Σ_i cross a_i b_i) ≤ −Σ_{i,j} mixedC + ¼ β ‖C‖² Σ_{i,j} (‖re_ij‖² + ‖im_ij‖²) · Z`.

## What is not here

* **Part 2, their `fourth_family_lower`**: the lower bound on `Σ_{i,j} mixedC (a_i, b_i, a_j, b_j)` by the
  Hilbert–Schmidt square of the gradients. The family bound is reduced to it and not closed.
* The trade for the pair terms (the minimum of their `commutatorForm_bound`, with complex profiles): the pair
  terms are bounded here by `secondResp_lower` alone.
* That a gauge group of the public specification has a triple; the gain. `FamilyBlockStart` is not reduced. No
  door uses this file.
-/

namespace YangMills

namespace MixedWard

open MeasureTheory

noncomputable section

/-! ### 1. Four signs, and the alternating sum of a quadratic form -/

section signs

/-- A sign. -/
def sg : Bool → ℝ
  | true => 1
  | false => -1

@[simp] lemma sg_true : sg true = 1 := rfl

@[simp] lemma sg_false : sg false = -1 := rfl

/-- Four signs. -/
abbrev T4 := Bool × Bool × Bool × Bool

/-- Their product. -/
def sgn (s : T4) : ℝ := sg s.1 * sg s.2.1 * sg s.2.2.1 * sg s.2.2.2

variable {M : Type*} [AddCommGroup M] [Module ℝ M]

/-- The combination of four vectors that the cross form of `ε₁ f + ε₂ h` and `ε₃ g + ε₄ k` is. -/
def comb (s : T4) (a b c d : M) : M :=
  (sg s.1 * sg s.2.2.1) • a + (sg s.1 * sg s.2.2.2) • b + (sg s.2.1 * sg s.2.2.1) • c
    + (sg s.2.1 * sg s.2.2.2) • d

/-- **The alternating sum of a quadratic form.** For a linear form `L` and a symmetric bilinear form `Q`, the sum
over four signs, with the product of the signs, of `−β Q(u, u) + β² L(u)²` at `u = comb` is `32` times the
polar form at `(a, d)` and at `(b, c)`. -/
theorem alt_quadratic (L : M →ₗ[ℝ] ℝ) (Q : M →ₗ[ℝ] M →ₗ[ℝ] ℝ) (hQ : ∀ x y, Q x y = Q y x) (β : ℝ)
    (a b c d : M) :
    ∑ s : T4, sgn s * (-β * Q (comb s a b c d) (comb s a b c d) + β ^ 2 * L (comb s a b c d) ^ 2)
      = 32 * ((-β * Q a d + β ^ 2 * (L a * L d)) + (-β * Q b c + β ^ 2 * (L b * L c))) := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, sgn, comb, sg_true, sg_false]
  simp only [mul_one, one_mul, mul_neg, neg_neg, one_smul, neg_smul, map_add, map_neg,
    LinearMap.add_apply, LinearMap.neg_apply]
  rw [hQ b a, hQ c a, hQ d a, hQ c b, hQ d b, hQ d c]
  ring

end signs

/-! ### 2. The first and second derivatives as forms of the speeds; the second response as a bilinear form -/

section forms

open scoped Matrix.Norms.L2Operator
open TwistCalculus CornerTwist PinnedStiffness CommutatorForm FourthWard CommutatorBound TwoSidedWard

variable {g : GaugeGroup} {l : ℕ+}

/-- The speeds of a corner twist: a real number at each corner of each plaquette. -/
abbrev Sp (l : ℕ+) := Site l × Directions → Fin 4 → ℝ

variable (C : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ)

/-- The first derivative on one plaquette: `C` at one corner, with the speed there. -/
def ln (U : Fin 4 → Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) (u : Fin 4 → ℝ) : ℝ :=
  u 0 * q4 U C 1 1 1 + u 1 * q4 U 1 C 1 1 + u 2 * q4 U 1 1 C 1 + u 3 * q4 U 1 1 1 C

/-- The second derivative on one plaquette, as a bilinear form of two sets of speeds: `C²` at one corner, or `C`
at two corners. -/
def bl (U : Fin 4 → Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) (u v : Fin 4 → ℝ) : ℝ :=
  u 0 * v 0 * q4 U (C * C) 1 1 1 + u 1 * v 1 * q4 U 1 (C * C) 1 1 + u 2 * v 2 * q4 U 1 1 (C * C) 1
    + u 3 * v 3 * q4 U 1 1 1 (C * C)
    + (u 0 * v 1 + u 1 * v 0) * q4 U C C 1 1 + (u 0 * v 2 + u 2 * v 0) * q4 U C 1 C 1
    + (u 0 * v 3 + u 3 * v 0) * q4 U C 1 1 C + (u 1 * v 2 + u 2 * v 1) * q4 U 1 C C 1
    + (u 1 * v 3 + u 3 * v 1) * q4 U 1 C 1 C + (u 2 * v 3 + u 3 * v 2) * q4 U 1 1 C C

lemma sing_ln (U : Fin 4 → Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) (u : Fin 4 → ℝ) :
    sing U (fun i => u i • C) = ln C U u := by
  unfold sing ln
  simp only [q4_smul0, q4_smul1, q4_smul2, q4_smul3]

lemma quad_bl (U : Fin 4 → Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) (u : Fin 4 → ℝ) :
    sing U (fun i => (u i • C) ^ 2) + 2 * pairs U (fun i => u i • C) = bl C U u u := by
  unfold sing pairs bl
  simp only [pow_two, smul_mul_assoc, mul_smul_comm, q4_smul0, q4_smul1, q4_smul2, q4_smul3]
  ring

/-- **The first derivative of the energy of a corner twist, as a form of the speeds.** -/
def Lg (W : Configuration g l) (u : Sp l) : ℝ :=
  -∑ p : Site l × Directions, ln C (matsN W p) (u p) / ((g.n + 1 : ℕ) : ℝ)

/-- **The second derivative, as a bilinear form of the speeds.** -/
def Bg (W : Configuration g l) (u v : Sp l) : ℝ :=
  -∑ p : Site l × Directions, bl C (matsN W p) (u p) (v p) / ((g.n + 1 : ℕ) : ℝ)

lemma axE_one_Lg (u : Sp l) (W : Configuration g l) : axE C u 1 0 W = Lg C W u := by
  rw [axE_one_eq]
  unfold Lg gensC
  simp only [sing_ln]

lemma axE_two_Bg (u : Sp l) (W : Configuration g l) : axE C u 2 0 W = Bg C W u u := by
  rw [axE_two_eq]
  unfold Bg gensC
  simp only [quad_bl]

lemma Lg_add (W : Configuration g l) (u v : Sp l) : Lg C W (u + v) = Lg C W u + Lg C W v := by
  unfold Lg
  rw [← neg_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold ln
  simp only [Pi.add_apply]
  ring

lemma Lg_smul (W : Configuration g l) (r : ℝ) (u : Sp l) : Lg C W (r • u) = r * Lg C W u := by
  unfold Lg
  rw [mul_neg, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold ln
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

lemma Bg_add_left (W : Configuration g l) (u u' v : Sp l) :
    Bg C W (u + u') v = Bg C W u v + Bg C W u' v := by
  unfold Bg
  rw [← neg_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold bl
  simp only [Pi.add_apply]
  ring

lemma Bg_smul_left (W : Configuration g l) (r : ℝ) (u v : Sp l) :
    Bg C W (r • u) v = r * Bg C W u v := by
  unfold Bg
  rw [mul_neg, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold bl
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

lemma Bg_symm (W : Configuration g l) (u v : Sp l) : Bg C W u v = Bg C W v u := by
  unfold Bg
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold bl
  ring

/-- The first derivative as a linear map of the speeds. -/
def LgLin (W : Configuration g l) : Sp l →ₗ[ℝ] ℝ where
  toFun := Lg C W
  map_add' := Lg_add C W
  map_smul' := fun r u => by
    rw [RingHom.id_apply, smul_eq_mul]
    exact Lg_smul C W r u

/-- The second derivative as a bilinear map of the speeds. -/
def BgLin (W : Configuration g l) : Sp l →ₗ[ℝ] Sp l →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (Bg C W) (Bg_add_left C W)
    (fun r u v => by
      rw [smul_eq_mul]
      exact Bg_smul_left C W r u v)
    (fun u v v' => by
      rw [Bg_symm C W u (v + v'), Bg_add_left, Bg_symm C W v u, Bg_symm C W v' u])
    (fun r u v => by
      rw [Bg_symm C W u (r • v), Bg_smul_left, Bg_symm C W v u, smul_eq_mul])

lemma LgLin_apply (W : Configuration g l) (u : Sp l) : LgLin C W u = Lg C W u := rfl

lemma BgLin_apply (W : Configuration g l) (u v : Sp l) : BgLin C W u v = Bg C W u v := rfl

lemma Bg_polar (W : Configuration g l) (u v : Sp l) :
    Bg C W u v = (Bg C W (u + v) (u + v) - Bg C W (u - v) (u - v)) / 4 := by
  have h : BgLin C W (u + v) (u + v) - BgLin C W (u - v) (u - v) = 4 * BgLin C W u v := by
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
    rw [show BgLin C W v u = BgLin C W u v from Bg_symm C W v u]
    ring
  simp only [BgLin_apply] at h
  rw [h]
  ring

/-- **The second response as a bilinear form of two sets of speeds.** -/
def secondBil (β : ℝ) (ν : Measure (Configuration g l)) (u v : Sp l) : ℝ :=
  ∫ W, (-β * Bg C W u v + β ^ 2 * (Lg C W u * Lg C W v)) * Real.exp (-β * wilsonEnergy W) ∂ν

/-- On the diagonal it is the second response of `CommutatorBound.lean`. -/
lemma secondResp_eq_bil (β : ℝ) (ν : Measure (Configuration g l)) (u : Sp l) :
    secondResp C β ν u = secondBil C β ν u u := by
  unfold secondResp secondBil
  refine integral_congr_ae (ae_of_all _ fun W => ?_)
  show (-β * axE C u 2 0 W + β ^ 2 * axE C u 1 0 W ^ 2) * Real.exp (-β * wilsonEnergy W)
    = (-β * Bg C W u u + β ^ 2 * (Lg C W u * Lg C W u)) * Real.exp (-β * wilsonEnergy W)
  rw [axE_one_Lg, axE_two_Bg]
  ring

lemma integrable_bil (β : ℝ) (ν : Measure (Configuration g l)) [IsFiniteMeasure ν] (u v : Sp l) :
    Integrable (fun W : Configuration g l =>
      (-β * Bg C W u v + β ^ 2 * (Lg C W u * Lg C W v)) * Real.exp (-β * wilsonEnergy W)) ν := by
  have hcL : ∀ x : Sp l, Continuous fun W : Configuration g l => Lg C W x := fun x => by
    have h := continuous_axE C x 1 0
    simpa only [axE_one_Lg] using h
  have hcB : ∀ x : Sp l, Continuous fun W : Configuration g l => Bg C W x x := fun x => by
    have h := continuous_axE C x 2 0
    simpa only [axE_two_Bg] using h
  have hcBuv : Continuous fun W : Configuration g l => Bg C W u v := by
    have h := ((hcB (u + v)).sub (hcB (u - v))).div_const 4
    have e : (fun W : Configuration g l => Bg C W u v)
        = fun W => (Bg C W (u + v) (u + v) - Bg C W (u - v) (u - v)) / 4 :=
      funext fun W => Bg_polar C W u v
    rw [e]
    exact h
  have hbL : ∀ (x : Sp l) (W : Configuration g l), |Lg C W x| ≤ ‖C‖ * speedSum x := fun x W => by
    rw [← axE_one_Lg]
    exact abs_axE_one_le C x W
  have hbB : ∀ (x : Sp l) (W : Configuration g l), |Bg C W x x| ≤ ‖C‖ ^ 2 * speedSq x := fun x W => by
    rw [← axE_two_Bg]
    exact abs_axE_two_le C x W
  have hcont : Continuous fun W : Configuration g l =>
      (-β * Bg C W u v + β ^ 2 * (Lg C W u * Lg C W v)) * Real.exp (-β * wilsonEnergy W) :=
    ((continuous_const.mul hcBuv).add (continuous_const.mul ((hcL u).mul (hcL v)))).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_wilsonEnergy))
  refine Integrable.mono' ((integrable_wilson β ν).const_mul
    (|β| * ((‖C‖ ^ 2 * speedSq (u + v) + ‖C‖ ^ 2 * speedSq (u - v)) / 4)
      + β ^ 2 * ((‖C‖ * speedSum u) * (‖C‖ * speedSum v))))
    hcont.measurable.aestronglyMeasurable (ae_of_all _ fun W => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  have h1 : |Bg C W u v| ≤ (‖C‖ ^ 2 * speedSq (u + v) + ‖C‖ ^ 2 * speedSq (u - v)) / 4 := by
    rw [Bg_polar C W u v, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add (hbB _ W) (hbB _ W)))
      (by norm_num)
  have h2 : |Lg C W u * Lg C W v| ≤ (‖C‖ * speedSum u) * (‖C‖ * speedSum v) := by
    rw [abs_mul]
    exact mul_le_mul (hbL u W) (hbL v W) (abs_nonneg _) ((abs_nonneg _).trans (hbL u W))
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_left h1 (abs_nonneg β)
  · rw [abs_mul, abs_of_nonneg (sq_nonneg β)]
    exact mul_le_mul_of_nonneg_left h2 (sq_nonneg β)

variable (β : ℝ) (ν : Measure (Configuration g l)) [IsFiniteMeasure ν]

omit [IsFiniteMeasure ν] in
lemma secondBil_symm (u v : Sp l) : secondBil C β ν u v = secondBil C β ν v u := by
  unfold secondBil
  refine integral_congr_ae (ae_of_all _ fun W => ?_)
  show (-β * Bg C W u v + β ^ 2 * (Lg C W u * Lg C W v)) * Real.exp (-β * wilsonEnergy W)
    = (-β * Bg C W v u + β ^ 2 * (Lg C W v * Lg C W u)) * Real.exp (-β * wilsonEnergy W)
  rw [Bg_symm C W u v]
  ring

lemma secondBil_add_left (u u' v : Sp l) :
    secondBil C β ν (u + u') v = secondBil C β ν u v + secondBil C β ν u' v := by
  unfold secondBil
  rw [← integral_add (integrable_bil C β ν u v) (integrable_bil C β ν u' v)]
  refine integral_congr_ae (ae_of_all _ fun W => ?_)
  show (-β * Bg C W (u + u') v + β ^ 2 * (Lg C W (u + u') * Lg C W v))
      * Real.exp (-β * wilsonEnergy W)
    = (-β * Bg C W u v + β ^ 2 * (Lg C W u * Lg C W v)) * Real.exp (-β * wilsonEnergy W)
      + (-β * Bg C W u' v + β ^ 2 * (Lg C W u' * Lg C W v)) * Real.exp (-β * wilsonEnergy W)
  rw [Bg_add_left, Lg_add]
  ring

omit [IsFiniteMeasure ν] in
lemma secondBil_smul_left (r : ℝ) (u v : Sp l) :
    secondBil C β ν (r • u) v = r * secondBil C β ν u v := by
  unfold secondBil
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun W => ?_)
  show (-β * Bg C W (r • u) v + β ^ 2 * (Lg C W (r • u) * Lg C W v))
      * Real.exp (-β * wilsonEnergy W)
    = r * ((-β * Bg C W u v + β ^ 2 * (Lg C W u * Lg C W v)) * Real.exp (-β * wilsonEnergy W))
  rw [Bg_smul_left, Lg_smul]
  ring

lemma secondBil_add_right (u v v' : Sp l) :
    secondBil C β ν u (v + v') = secondBil C β ν u v + secondBil C β ν u v' := by
  rw [secondBil_symm C β ν u (v + v'), secondBil_add_left, secondBil_symm C β ν v u,
    secondBil_symm C β ν v' u]

omit [IsFiniteMeasure ν] in
lemma secondBil_smul_right (r : ℝ) (u v : Sp l) :
    secondBil C β ν u (r • v) = r * secondBil C β ν u v := by
  rw [secondBil_symm C β ν u (r • v), secondBil_smul_left, secondBil_symm C β ν v u]

omit [IsFiniteMeasure ν] in
lemma secondBil_neg_left (u v : Sp l) : secondBil C β ν (-u) v = -secondBil C β ν u v := by
  have h := secondBil_smul_left C β ν (-1) u v
  rwa [neg_one_smul, neg_one_mul] at h

omit [IsFiniteMeasure ν] in
lemma secondBil_neg_right (u v : Sp l) : secondBil C β ν u (-v) = -secondBil C β ν u v := by
  have h := secondBil_smul_right C β ν (-1) u v
  rwa [neg_one_smul, neg_one_mul] at h

omit [IsFiniteMeasure ν] in
lemma secondBil_zero_left (v : Sp l) : secondBil C β ν 0 v = 0 := by
  have h := secondBil_smul_left C β ν 0 (0 : Sp l) v
  rwa [zero_smul, zero_mul] at h

omit [IsFiniteMeasure ν] in
lemma secondBil_zero_right (u : Sp l) : secondBil C β ν u 0 = 0 := by
  rw [secondBil_symm, secondBil_zero_left]

end forms

/-! ### 3. The mixed fourth response in four functions, and the Ward identity -/

section mixed

open scoped Matrix.Norms.L2Operator
open TwistCalculus CornerTwist PinnedStiffness CommutatorForm FourthWard CommutatorBound TwoSidedWard

variable {g : GaugeGroup} {l : ℕ+}

/-- **The fourth response to the naive two-sided twist of `f A + h B`.** -/
def FR2 (A B : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) (Λ : Set (Site l × Axis))
    [DecidablePred (· ∈ Λ)] (β : ℝ) (haar : Measure g.image) (V : Configuration g l)
    (f h : Site l × Axis → ℝ) : ℝ :=
  ∫ W, fourthObs2 (planeF A B f h) β W * Real.exp (-β * wilsonEnergy W) ∂pinnedLaw Λ haar V

/-- A combination of two functions on the links. -/
def mix (r₁ r₂ : ℝ) (f h : Site l × Axis → ℝ) : Site l × Axis → ℝ := fun e => r₁ * f e + r₂ * h e

/-- The first function of the plane with the signs `s`: `ε₁ f + ε₂ h`. -/
def fS (f h : Site l × Axis → ℝ) (s : T4) : Site l × Axis → ℝ := mix (sg s.1) (sg s.2.1) f h

/-- The second: `ε₃ g + ε₄ k`. -/
def gS (g k : Site l × Axis → ℝ) (s : T4) : Site l × Axis → ℝ := mix (sg s.2.2.1) (sg s.2.2.2) g k

/-- **The mixed fourth response in four functions**: the coefficient of `s₁ t₁ s₂ t₂` in the fourth response to
the naive two-sided twist of `(s₁ f + s₂ h) A + (t₁ g + t₂ k) B`, as the alternating sum over four signs of the
fourth responses, divided by `4! · 2⁴ = 384`. -/
def mixedR (A B : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) (Λ : Set (Site l × Axis))
    [DecidablePred (· ∈ Λ)] (β : ℝ) (haar : Measure g.image) (V : Configuration g l)
    (f gg h k : Site l × Axis → ℝ) : ℝ :=
  (1 / 384) * ∑ s : T4, sgn s * FR2 A B Λ β haar V (fS f h s) (gS gg k s)

lemma mix_zero {Λ : Set (Site l × Axis)} (f h : Site l × Axis → ℝ) (r₁ r₂ : ℝ)
    (hf : ∀ e, e ∉ Λ → f e = 0) (hh : ∀ e, e ∉ Λ → h e = 0) : ∀ e, e ∉ Λ → mix r₁ r₂ f h e = 0 :=
  fun e he => by
    unfold mix
    rw [hf e he, hh e he]
    ring

/-- The cross form of two combinations is the combination of the four cross forms. -/
lemma crossSp_fS (f gg h k : Site l × Axis → ℝ) (s : T4) :
    crossSp (fS f h s) (gS gg k s)
      = comb s (crossSp f gg) (crossSp f k) (crossSp h gg) (crossSp h k) := by
  funext p i
  simp only [comb, fS, gS, crossSp_eq, mix, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The speeds of the term odd in the second function: the cross form times the quadratic form. -/
def oddSp (κ₁ κ₂ : ℝ) (f h : Site l × Axis → ℝ) : Sp l :=
  fun p i => crossSp f h p i * quadC κ₁ κ₂ f h p i

variable (C : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ)

/-- The odd terms cancel in the alternating sum. -/
lemma odd_cancel (f gg h k : Site l × Axis → ℝ) (κ₁ κ₂ : ℝ) (W : Configuration g l) :
    ∑ s : T4, sgn s * Lg C W (oddSp κ₁ κ₂ (fS f h s) (gS gg k s)) = 0 := by
  have hz : (∑ s : T4, sgn s • oddSp κ₁ κ₂ (fS f h s) (gS gg k s) : Sp l) = 0 := by
    funext p i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Fintype.sum_prod_type,
      Fintype.sum_bool, sgn, sg_true, sg_false, oddSp, crossSp_eq, quadC, fS, gS, mix]
    ring
  have hl : ∑ s : T4, sgn s * Lg C W (oddSp κ₁ κ₂ (fS f h s) (gS gg k s))
      = LgLin C W (∑ s : T4, sgn s • oddSp κ₁ κ₂ (fS f h s) (gS gg k s)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_smul, smul_eq_mul]
    rfl
  rw [hl, hz, map_zero]

/-- The alternating sum of the integrands of the sixteen fourth responses, at one configuration. -/
lemma alt_pointwise (f gg h k : Site l × Axis → ℝ) (κ₁ κ₂ β : ℝ) (W : Configuration g l) :
    ∑ s : T4, sgn s * ((3 * (-β * Bg C W (crossSp (fS f h s) (gS gg k s))
            (crossSp (fS f h s) (gS gg k s))
          + β ^ 2 * Lg C W (crossSp (fS f h s) (gS gg k s)) ^ 2)
        + β * Lg C W (oddSp κ₁ κ₂ (fS f h s) (gS gg k s))) * Real.exp (-β * wilsonEnergy W))
      = 96 * ((-β * Bg C W (crossSp f gg) (crossSp h k)
            + β ^ 2 * (Lg C W (crossSp f gg) * Lg C W (crossSp h k)))
              * Real.exp (-β * wilsonEnergy W)
          + (-β * Bg C W (crossSp f k) (crossSp h gg)
            + β ^ 2 * (Lg C W (crossSp f k) * Lg C W (crossSp h gg)))
              * Real.exp (-β * wilsonEnergy W)) := by
  have h1 := alt_quadratic (LgLin C W) (BgLin C W) (fun x y => Bg_symm C W x y) β (crossSp f gg)
    (crossSp f k) (crossSp h gg) (crossSp h k)
  simp only [BgLin_apply, LgLin_apply] at h1
  have h2 := odd_cancel C f gg h k κ₁ κ₂ W
  have hsplit : ∑ s : T4, sgn s * ((3 * (-β * Bg C W (crossSp (fS f h s) (gS gg k s))
            (crossSp (fS f h s) (gS gg k s))
          + β ^ 2 * Lg C W (crossSp (fS f h s) (gS gg k s)) ^ 2)
        + β * Lg C W (oddSp κ₁ κ₂ (fS f h s) (gS gg k s))) * Real.exp (-β * wilsonEnergy W))
      = (3 * ∑ s : T4, sgn s * (-β * Bg C W
              (comb s (crossSp f gg) (crossSp f k) (crossSp h gg) (crossSp h k))
              (comb s (crossSp f gg) (crossSp f k) (crossSp h gg) (crossSp h k))
            + β ^ 2 * Lg C W (comb s (crossSp f gg) (crossSp f k) (crossSp h gg) (crossSp h k)) ^ 2)
          + β * ∑ s : T4, sgn s * Lg C W (oddSp κ₁ κ₂ (fS f h s) (gS gg k s)))
        * Real.exp (-β * wilsonEnergy W) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [crossSp_fS]
    ring
  rw [hsplit, h1, h2]
  ring

/-- **The Ward identity in four functions** (their `mixedResponse_ward`), for the two-sided twist in the plane
of a triple. With `C = [A, B]` and `f`, `g`, `h`, `k` zero off the free links:

  `4 · mixedR f g h k = secondBil (cross f g) (cross h k) + secondBil (cross f k) (cross h g)`. -/
theorem mixed_ward (A B : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ)
    (f gg h k : Site l × Axis → ℝ) (Λ : Set (Site l × Axis)) [DecidablePred (· ∈ Λ)] (β : ℝ)
    (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsMulLeftInvariant]
    [haar.IsMulRightInvariant] (hA : A ∈ g.lieAlgebra) (hB : B ∈ g.lieAlgebra) {κ₁ κ₂ : ℝ}
    (hT : Triple A B κ₁ κ₂) (hf : ∀ e, e ∉ Λ → f e = 0) (hg : ∀ e, e ∉ Λ → gg e = 0)
    (hh : ∀ e, e ∉ Λ → h e = 0) (hk : ∀ e, e ∉ Λ → k e = 0) (V : Configuration g l) :
    4 * mixedR A B Λ β haar V f gg h k
      = secondBil (br A B) β (pinnedLaw Λ haar V) (crossSp f gg) (crossSp h k)
        + secondBil (br A B) β (pinnedLaw Λ haar V) (crossSp f k) (crossSp h gg) := by
  have hI : ∀ s : T4, FR2 A B Λ β haar V (fS f h s) (gS gg k s)
      = ∫ W, (3 * (-β * Bg (br A B) W (crossSp (fS f h s) (gS gg k s))
              (crossSp (fS f h s) (gS gg k s))
            + β ^ 2 * Lg (br A B) W (crossSp (fS f h s) (gS gg k s)) ^ 2)
          + β * Lg (br A B) W (oddSp κ₁ κ₂ (fS f h s) (gS gg k s)))
          * Real.exp (-β * wilsonEnergy W) ∂pinnedLaw Λ haar V := by
    intro s
    unfold FR2
    rw [fourth_two_plane A B (fS f h s) (gS gg k s) Λ β haar hA hB hT (mix_zero f h _ _ hf hh)
      (mix_zero gg k _ _ hg hk) V]
    refine integral_congr_ae (ae_of_all _ fun W => ?_)
    simp only [axE_one_Lg, axE_two_Bg]
    rfl
  have hint : ∀ s : T4, Integrable (fun W : Configuration g l =>
      (3 * (-β * Bg (br A B) W (crossSp (fS f h s) (gS gg k s)) (crossSp (fS f h s) (gS gg k s))
            + β ^ 2 * Lg (br A B) W (crossSp (fS f h s) (gS gg k s)) ^ 2)
          + β * Lg (br A B) W (oddSp κ₁ κ₂ (fS f h s) (gS gg k s)))
          * Real.exp (-β * wilsonEnergy W)) (pinnedLaw Λ haar V) := by
    intro s
    have h0 := integrable_two_plane A B (fS f h s) (gS gg k s) Λ β haar hA hB hT V
    refine h0.congr (ae_of_all _ fun W => ?_)
    simp only [axE_one_Lg, axE_two_Bg]
    rfl
  have hsum : ∑ s : T4, sgn s * ∫ W, (3 * (-β * Bg (br A B) W (crossSp (fS f h s) (gS gg k s))
              (crossSp (fS f h s) (gS gg k s))
            + β ^ 2 * Lg (br A B) W (crossSp (fS f h s) (gS gg k s)) ^ 2)
          + β * Lg (br A B) W (oddSp κ₁ κ₂ (fS f h s) (gS gg k s)))
          * Real.exp (-β * wilsonEnergy W) ∂pinnedLaw Λ haar V
      = ∫ W, 96 * ((-β * Bg (br A B) W (crossSp f gg) (crossSp h k)
            + β ^ 2 * (Lg (br A B) W (crossSp f gg) * Lg (br A B) W (crossSp h k)))
              * Real.exp (-β * wilsonEnergy W)
          + (-β * Bg (br A B) W (crossSp f k) (crossSp h gg)
            + β ^ 2 * (Lg (br A B) W (crossSp f k) * Lg (br A B) W (crossSp h gg)))
              * Real.exp (-β * wilsonEnergy W)) ∂pinnedLaw Λ haar V := by
    simp only [← integral_const_mul]
    rw [← integral_finsetSum _ (fun s _ => (hint s).const_mul (sgn s))]
    exact integral_congr_ae (ae_of_all _ fun W => alt_pointwise (br A B) f gg h k κ₁ κ₂ β W)
  unfold mixedR
  simp only [hI]
  rw [hsum, integral_const_mul,
    integral_add (integrable_bil (br A B) β (pinnedLaw Λ haar V) (crossSp f gg) (crossSp h k))
      (integrable_bil (br A B) β (pinnedLaw Λ haar V) (crossSp f k) (crossSp h gg))]
  unfold secondBil
  ring

/-- **On the diagonal** (their `mixedResponse_diagonal`): twice the mixed response of `(f, g, f, g)` is the
second response to the cross form of `f` and `g`. -/
theorem mixedR_diag (A B : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) (f gg : Site l × Axis → ℝ)
    (Λ : Set (Site l × Axis)) [DecidablePred (· ∈ Λ)] (β : ℝ) (haar : Measure g.image)
    [IsProbabilityMeasure haar] [haar.IsMulLeftInvariant] [haar.IsMulRightInvariant]
    (hA : A ∈ g.lieAlgebra) (hB : B ∈ g.lieAlgebra) {κ₁ κ₂ : ℝ} (hT : Triple A B κ₁ κ₂)
    (hf : ∀ e, e ∉ Λ → f e = 0) (hg : ∀ e, e ∉ Λ → gg e = 0) (V : Configuration g l) :
    2 * mixedR A B Λ β haar V f gg f gg
      = secondResp (br A B) β (pinnedLaw Λ haar V) (crossSp f gg) := by
  have h := mixed_ward A B f gg f gg Λ β haar hA hB hT hf hg hf hg V
  rw [secondResp_eq_bil]
  linarith

end mixed

/-! ### 4. Two pairs of functions, and a family -/

section family

open scoped Matrix.Norms.L2Operator
open TwistCalculus CornerTwist PinnedStiffness CommutatorForm FourthWard CommutatorBound TwoSidedWard

variable {g : GaugeGroup} {l : ℕ+}

lemma crossSp_self (x : Site l × Axis → ℝ) : crossSp x x = 0 := by
  funext p i
  rw [crossSp_eq]
  show _ = (0 : ℝ)
  ring

lemma crossSp_swap (x y : Site l × Axis → ℝ) : crossSp x y = -crossSp y x := by
  funext p i
  rw [crossSp_eq]
  show _ = -crossSp y x p i
  rw [crossSp_eq]
  ring

/-- **The real part of the mixed response of `a + i b` and `c + i d`** (their
`complexMixedResponse (df) (conj df) (conj dg) (dg)` with `f = a + i b`, `g = c + i d`). -/
def mixedC (A B : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) (Λ : Set (Site l × Axis))
    [DecidablePred (· ∈ Λ)] (β : ℝ) (haar : Measure g.image) (V : Configuration g l)
    (a b c d : Site l × Axis → ℝ) : ℝ :=
  mixedR A B Λ β haar V a a c c + mixedR A B Λ β haar V b b c c + mixedR A B Λ β haar V a a d d
    + mixedR A B Λ β haar V b b d d + mixedR A B Λ β haar V b a d c - mixedR A B Λ β haar V b a c d
    - mixedR A B Λ β haar V a b d c + mixedR A B Λ β haar V a b c d

/-- **The paired identity** (their `complexMixedResponse_paired`, with real and imaginary parts). For two
pairs of functions `(a, b)` and `(c, d)`, zero off the free links, in the plane of a triple:

  `secondBil (cross a b) (cross c d)
     = mixedC a b c d + ¼ (secondResp (cross a c − cross b d) + secondResp (cross a d + cross b c))`.

`cross a c − cross b d` and `cross a d + cross b c` are the real and imaginary parts of the cross form of
`a + i b` and `c + i d`. -/
theorem mixed_paired (A B : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ)
    (a b c d : Site l × Axis → ℝ) (Λ : Set (Site l × Axis)) [DecidablePred (· ∈ Λ)] (β : ℝ)
    (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsMulLeftInvariant]
    [haar.IsMulRightInvariant] (hA : A ∈ g.lieAlgebra) (hB : B ∈ g.lieAlgebra) {κ₁ κ₂ : ℝ}
    (hT : Triple A B κ₁ κ₂) (ha : ∀ e, e ∉ Λ → a e = 0) (hb : ∀ e, e ∉ Λ → b e = 0)
    (hc : ∀ e, e ∉ Λ → c e = 0) (hd : ∀ e, e ∉ Λ → d e = 0) (V : Configuration g l) :
    secondBil (br A B) β (pinnedLaw Λ haar V) (crossSp a b) (crossSp c d)
      = mixedC A B Λ β haar V a b c d
        + (1 / 4) * (secondResp (br A B) β (pinnedLaw Λ haar V) (crossSp a c - crossSp b d)
          + secondResp (br A B) β (pinnedLaw Λ haar V) (crossSp a d + crossSp b c)) := by
  have h1 := mixed_ward A B a a c c Λ β haar hA hB hT ha ha hc hc V
  have h2 := mixed_ward A B b b c c Λ β haar hA hB hT hb hb hc hc V
  have h3 := mixed_ward A B a a d d Λ β haar hA hB hT ha ha hd hd V
  have h4 := mixed_ward A B b b d d Λ β haar hA hB hT hb hb hd hd V
  have h5 := mixed_ward A B b a d c Λ β haar hA hB hT hb ha hd hc V
  have h6 := mixed_ward A B b a c d Λ β haar hA hB hT hb ha hc hd V
  have h7 := mixed_ward A B a b d c Λ β haar hA hB hT ha hb hd hc V
  have h8 := mixed_ward A B a b c d Λ β haar hA hB hT ha hb hc hd V
  rw [secondResp_eq_bil, secondResp_eq_bil]
  simp only [sub_eq_add_neg, crossSp_self, crossSp_swap b a, crossSp_swap c a, crossSp_swap d a,
    crossSp_swap c b, crossSp_swap d b, crossSp_swap d c, secondBil_zero_right,
    secondBil_add_left, secondBil_add_right, secondBil_neg_left, secondBil_neg_right, neg_neg,
    zero_add,
    secondBil_symm (br A B) β (pinnedLaw Λ haar V) (crossSp b c) (crossSp a d),
    secondBil_symm (br A B) β (pinnedLaw Λ haar V) (crossSp b d) (crossSp a c)]
    at h1 h2 h3 h4 h5 h6 h7 h8 ⊢
  unfold mixedC
  linarith

/-- The second response is additive over a finite sum in its first argument. -/
lemma secondBil_sum_left {ι : Type*} (C : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) (β : ℝ)
    (ν : Measure (Configuration g l)) [IsFiniteMeasure ν] (s : Finset ι) (u : ι → Sp l) (v : Sp l) :
    secondBil C β ν (∑ i ∈ s, u i) v = ∑ i ∈ s, secondBil C β ν (u i) v := by
  classical
  refine Finset.induction_on s ?_ (fun i s hi ih => ?_)
  · rw [Finset.sum_empty, Finset.sum_empty, secondBil_zero_left]
  · rw [Finset.sum_insert hi, Finset.sum_insert hi, secondBil_add_left, ih]

lemma secondBil_sum_right {ι : Type*} (C : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) (β : ℝ)
    (ν : Measure (Configuration g l)) [IsFiniteMeasure ν] (s : Finset ι) (u : ι → Sp l) (v : Sp l) :
    secondBil C β ν v (∑ i ∈ s, u i) = ∑ i ∈ s, secondBil C β ν v (u i) := by
  rw [secondBil_symm, secondBil_sum_left]
  exact Finset.sum_congr rfl fun i _ => secondBil_symm C β ν (u i) v

/-- **The second response of a family** (their `hsum` and `hid` in `rotation_family_bound`). For a finite
family of pairs `(a_i, b_i)`, zero off the free links, in the plane of a triple: the second response to the sum
of the cross forms is the sum, over the pairs of the family, of `mixedC` and a quarter of the second responses
of the real and imaginary parts of the cross form of the pair. -/
theorem family_split {ι : Type*} [Fintype ι] (A B : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ)
    (a b : ι → Site l × Axis → ℝ) (Λ : Set (Site l × Axis)) [DecidablePred (· ∈ Λ)] (β : ℝ)
    (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsMulLeftInvariant]
    [haar.IsMulRightInvariant] (hA : A ∈ g.lieAlgebra) (hB : B ∈ g.lieAlgebra) {κ₁ κ₂ : ℝ}
    (hT : Triple A B κ₁ κ₂) (ha : ∀ i e, e ∉ Λ → a i e = 0) (hb : ∀ i e, e ∉ Λ → b i e = 0)
    (V : Configuration g l) :
    secondResp (br A B) β (pinnedLaw Λ haar V) (∑ i, crossSp (a i) (b i))
      = ∑ i, ∑ j, (mixedC A B Λ β haar V (a i) (b i) (a j) (b j)
          + (1 / 4) * (secondResp (br A B) β (pinnedLaw Λ haar V)
                (crossSp (a i) (a j) - crossSp (b i) (b j))
            + secondResp (br A B) β (pinnedLaw Λ haar V)
                (crossSp (a i) (b j) + crossSp (b i) (a j)))) := by
  rw [secondResp_eq_bil, secondBil_sum_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [secondBil_sum_right]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact mixed_paired A B (a i) (b i) (a j) (b j) Λ β haar hA hB hT (ha i) (hb i) (ha j) (hb j) V

/-- **The family bound, up to the lower bound on the mixed responses.** For `β ≥ 0`: minus the second response
of the family is at most the sum over the pairs of minus `mixedC` plus a quarter of
`β ‖[A, B]‖² (‖re‖² + ‖im‖²) · Z`, the pair terms bounded by `CommutatorBound.secondResp_lower`. What is left
for their `rotation_family_bound` is the lower bound on the sum of the `mixedC` (their `fourth_family_lower`). -/
theorem family_lower_of_mixed {ι : Type*} [Fintype ι]
    (A B : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) (a b : ι → Site l × Axis → ℝ)
    (Λ : Set (Site l × Axis)) [DecidablePred (· ∈ Λ)] {β : ℝ} (hβ : 0 ≤ β) (haar : Measure g.image)
    [IsProbabilityMeasure haar] [haar.IsMulLeftInvariant] [haar.IsMulRightInvariant]
    (hA : A ∈ g.lieAlgebra) (hB : B ∈ g.lieAlgebra) {κ₁ κ₂ : ℝ} (hT : Triple A B κ₁ κ₂)
    (ha : ∀ i e, e ∉ Λ → a i e = 0) (hb : ∀ i e, e ∉ Λ → b i e = 0) (V : Configuration g l) :
    -secondResp (br A B) β (pinnedLaw Λ haar V) (∑ i, crossSp (a i) (b i))
      ≤ ∑ i, ∑ j, (-mixedC A B Λ β haar V (a i) (b i) (a j) (b j)
          + (1 / 4) * (β * ‖br A B‖ ^ 2
              * (speedSq (crossSp (a i) (a j) - crossSp (b i) (b j))
                + speedSq (crossSp (a i) (b j) + crossSp (b i) (a j)))
              * ∫ W, Real.exp (-β * wilsonEnergy W) ∂pinnedLaw Λ haar V)) := by
  rw [family_split A B a b Λ β haar hA hB hT ha hb V, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have h1 := secondResp_lower (br A B) hβ (pinnedLaw Λ haar V)
    (crossSp (a i) (a j) - crossSp (b i) (b j))
  have h2 := secondResp_lower (br A B) hβ (pinnedLaw Λ haar V)
    (crossSp (a i) (b j) + crossSp (b i) (a j))
  have e : β * ‖br A B‖ ^ 2
      * (speedSq (crossSp (a i) (a j) - crossSp (b i) (b j))
        + speedSq (crossSp (a i) (b j) + crossSp (b i) (a j)))
      * ∫ W, Real.exp (-β * wilsonEnergy W) ∂pinnedLaw Λ haar V
      = β * ‖br A B‖ ^ 2 * speedSq (crossSp (a i) (a j) - crossSp (b i) (b j))
          * ∫ W, Real.exp (-β * wilsonEnergy W) ∂pinnedLaw Λ haar V
        + β * ‖br A B‖ ^ 2 * speedSq (crossSp (a i) (b j) + crossSp (b i) (a j))
          * ∫ W, Real.exp (-β * wilsonEnergy W) ∂pinnedLaw Λ haar V := by
    ring
  rw [e]
  linarith

end family

end

end MixedWard

end YangMills
