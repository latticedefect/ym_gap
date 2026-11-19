import YMGap.CommutatorBound

/-!
# The fourth-order identity of the two-sided twist (2026-11-18)

Tom, 2026-11-18: "Yes, two-sided" (the fourth-order identity for the twist under which `CommutatorBound.lean`
holds with the minimum).

## The two-sided twist

`FourthWard.lean` twists every link on the left, `U_e ↦ e^{tF_e} U_e`. A constant left twist is not a symmetry of
the energy. The twist of this file conjugates every link by its own element,

  `U_e ↦ e^{tF_e} U_e e^{−tF_e}`,

which for constant `F` is the global rotation that leaves every plaquette trace unchanged: the counterpart of the
rotation of the spins in their model. With the links of a plaquette numbered `1, 2, 3, 4` in the order of its
word, a corner sits between two consecutive links (`prevL`, `nextL`: `4, 1`; `1, 2`; `2, 3`; `3, 4`).

* The naive gradient twist has `exp(t (F_next − F_prev))` at every corner (`gensN2`, `naiveE2`): a difference at
  each of the four corners.
* Moved by the link twist `exp(−tF)` on both sides (`move_naive2`) it becomes the twist with the word
  `exp(t F_prev) exp(t (F_next − F_prev)) exp(−t F_next)` at every corner (`jetG`, `imgE2`): twelve exponentials
  on a plaquette. Each of the four words is `1` to first order and `[F_prev, F_next]` at second order.

## What is proved

* Section 1: the count of the terms. `iter_one_eq`, `iter_two_eq` (first and second derivative of a word with four
  places); `iter_four_of_first_zero`: when every place has no first-order term, the fourth derivative is the sum
  of the fourth-order terms of the places plus six times the products of the second-order terms of two places.
* Section 2: `q4` (the trace of a plaquette with a matrix at each corner), `sing`, `pairs`; `tj` (three
  exponentials side by side and all their derivatives, their `tripleJet`), `tj_zero` (at no twist it is the moment
  `tm` of `FourthWard.lean`), `jwordm` (a word with a function of the parameter and its derivatives at each of
  four places).
* **`fourth_two_sided`** (section 3; their `fourthResponse_gauge`, for the two-sided twist). For `F` on the links
  with values in the Lie algebra, zero off the free links, under the law of the pinned cell:

    fourth response to the naive two-sided twist = mean of `β · J4T + 3 β² · K2T²`,

  `K2T` the sum over the plaquettes and their four corners of `Re tr([F_prev, F_next] at the corner)/N`, `J4T`
  the same with the fourth moment at a corner, plus six times the pairs of commutators at two corners.
* **`fourth_two_axis`**: along one axis the fourth response vanishes.
* **`fourth_two_plane`**, **`fourth_two_plane_even`** (section 4; their `fourthResponse_plane_even`). In the plane
  of a triple (`FourthWard.Triple`), with `C = [A, B]`:

    fourth response of `(f, h)` + of `(f, −h)` = `6 · secondResp C (crossSp f h)` = `24 · secondResp C (commSp f h)`:

  the second response to the commutator form at every corner, the form of `CommutatorBound.lean`.
* **`fourth_two_plane_even_lower`**: joined to `CommutatorBound.comm_bound`. For `β ≥ 0`, `C` in the Lie algebra,
  `|f| ≤ F`, `|h| ≤ H`, both zero off the free links:

    `−(fourth response of (f, h) + of (f, −h)) ≤ 24 β ‖C‖² · min(F² Σ_p (Σ_corners |dh|)², H² Σ_p (Σ_corners |df|)²) · Z`.

  This is their `mixedResponse_diagonal` with `commutatorForm_bound`: the even fourth response to a gradient twist
  in a plane is bounded below by the smaller of the two products of a sup norm and a gradient norm.

## What is not here

* The symmetric mixed response as an observable of its own and its polarisation in four functions (their
  `mixedResponse_ward`); complex profiles; the bound for a family (their `rotation_family_bound`). (Same day,
  `MixedWard.lean`: the mixed response in four functions and its Ward identity, the paired identity, and the
  family bound reduced to the lower bound on the mixed responses of the family.)
* That a gauge group of the public specification has a triple, and that `[A, B]` of a triple is in the Lie
  algebra (a hypothesis of the bound).
* The gain; a lower bound on the stiffness; decorrelation and the doubling bound. `FamilyBlockStart` is not
  reduced. No door uses this file (since: by `dag/graph.jsonl` eleven of its lemmas, among them `axE_one_eq`,
  `iter_word_one` and `q4_smul0`, are used by the door `StiffnessIteration.jointExistenceWithGap_of_iterationByGroup`).
-/

namespace YangMills

namespace TwoSidedWard

open MeasureTheory

noncomputable section

/-! ### 1. The count of the terms of a derivative of a word with four places -/

section combinatorics

open TwistCalculus FourthWard

/-- The first derivative: one more at one place. -/
lemma iter_one_eq (m : ℕ → ℕ → ℕ → ℕ → ℝ → ℝ) (t : ℝ) :
    iter ones m 1 0 0 0 0 t = m 1 0 0 0 t + m 0 1 0 0 t + m 0 0 1 0 t + m 0 0 0 1 t := by
  simp only [iter, ones, one_mul, zero_add]

/-- The second derivative: two at one place, or one at each of two places, twice. -/
lemma iter_two_eq (m : ℕ → ℕ → ℕ → ℕ → ℝ → ℝ) (t : ℝ) :
    iter ones m 2 0 0 0 0 t
      = m 2 0 0 0 t + m 0 2 0 0 t + m 0 0 2 0 t + m 0 0 0 2 t
        + 2 * (m 1 1 0 0 t + m 1 0 1 0 t + m 1 0 0 1 t + m 0 1 1 0 t + m 0 1 0 1 t + m 0 0 1 1 t) := by
  simp only [iter, ones, one_mul, zero_add, Nat.reduceAdd]
  ring

variable (m : ℕ → ℕ → ℕ → ℕ → ℝ → ℝ) (t : ℝ)
  (h : ∀ a b c d, (a = 1 ∨ b = 1 ∨ c = 1 ∨ d = 1) → m a b c d t = 0)

include h in
lemma iter_one_of_first_zero : iter ones m 1 0 0 0 0 t = 0 := by
  rw [iter_one_eq, h 1 0 0 0 (Or.inl rfl), h 0 1 0 0 (Or.inr (Or.inl rfl)),
    h 0 0 1 0 (Or.inr (Or.inr (Or.inl rfl))), h 0 0 0 1 (Or.inr (Or.inr (Or.inr rfl)))]
  ring

include h in
lemma iter_two_of_first_zero :
    iter ones m 2 0 0 0 0 t = m 2 0 0 0 t + m 0 2 0 0 t + m 0 0 2 0 t + m 0 0 0 2 t := by
  rw [iter_two_eq, h 1 1 0 0 (Or.inl rfl), h 1 0 1 0 (Or.inl rfl), h 1 0 0 1 (Or.inl rfl),
    h 0 1 1 0 (Or.inr (Or.inl rfl)), h 0 1 0 1 (Or.inr (Or.inl rfl)),
    h 0 0 1 1 (Or.inr (Or.inr (Or.inl rfl)))]
  ring

include h in
/-- **The fourth derivative when no place has a first-order term**: four at one place, or two at each of two
places, six times. -/
theorem iter_four_of_first_zero :
    iter ones m 4 0 0 0 0 t
      = m 4 0 0 0 t + m 0 4 0 0 t + m 0 0 4 0 t + m 0 0 0 4 t
        + 6 * (m 2 2 0 0 t + m 2 0 2 0 t + m 2 0 0 2 t + m 0 2 2 0 t + m 0 2 0 2 t + m 0 0 2 2 t) := by
  simp only [iter, ones, one_mul, zero_add, Nat.reduceAdd]
  simp [h]
  ring

end combinatorics

/-! ### 2. A plaquette with a matrix at each corner; three exponentials side by side; the word of jets -/

section matrices

open scoped Matrix.Norms.L2Operator
open TwistCalculus CommutatorForm FourthWard

variable {n : ℕ}

/-- **The real trace of a plaquette with a matrix at each of its four corners.** -/
def q4 (U : Fin 4 → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (M0 M1 M2 M3 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) : ℝ :=
  tr6 (M0 * U 0 * M1 * U 1 * M2 * U 2 * M3 * U 3)

variable (U : Fin 4 → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
  (M0 M1 M2 M3 N0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)

lemma q4_smul0 (r : ℝ) : q4 U (r • M0) M1 M2 M3 = r * q4 U M0 M1 M2 M3 := by
  unfold q4
  simp only [smul_mul_assoc, tr6_smul]

lemma q4_smul1 (r : ℝ) : q4 U M0 (r • M1) M2 M3 = r * q4 U M0 M1 M2 M3 := by
  unfold q4
  simp only [smul_mul_assoc, mul_smul_comm, tr6_smul]

lemma q4_smul2 (r : ℝ) : q4 U M0 M1 (r • M2) M3 = r * q4 U M0 M1 M2 M3 := by
  unfold q4
  simp only [smul_mul_assoc, mul_smul_comm, tr6_smul]

lemma q4_smul3 (r : ℝ) : q4 U M0 M1 M2 (r • M3) = r * q4 U M0 M1 M2 M3 := by
  unfold q4
  simp only [smul_mul_assoc, mul_smul_comm, tr6_smul]

lemma q4_sub0 : q4 U (M0 - N0) M1 M2 M3 = q4 U M0 M1 M2 M3 - q4 U N0 M1 M2 M3 := by
  unfold q4
  simp only [sub_mul, tr6_sub]

lemma q4_sub1 : q4 U M0 (M1 - N0) M2 M3 = q4 U M0 M1 M2 M3 - q4 U M0 N0 M2 M3 := by
  unfold q4
  simp only [sub_mul, mul_sub, tr6_sub]

lemma q4_sub2 : q4 U M0 M1 (M2 - N0) M3 = q4 U M0 M1 M2 M3 - q4 U M0 M1 N0 M3 := by
  unfold q4
  simp only [sub_mul, mul_sub, tr6_sub]

lemma q4_sub3 : q4 U M0 M1 M2 (M3 - N0) = q4 U M0 M1 M2 M3 - q4 U M0 M1 M2 N0 := by
  unfold q4
  simp only [sub_mul, mul_sub, tr6_sub]

lemma q4_zero0 : q4 U 0 M1 M2 M3 = 0 := by
  unfold q4
  simp only [zero_mul, tr6_zero]

lemma q4_zero1 : q4 U M0 0 M2 M3 = 0 := by
  unfold q4
  simp only [mul_zero, zero_mul, tr6_zero]

lemma q4_zero2 : q4 U M0 M1 0 M3 = 0 := by
  unfold q4
  simp only [mul_zero, zero_mul, tr6_zero]

lemma q4_zero3 : q4 U M0 M1 M2 0 = 0 := by
  unfold q4
  simp only [mul_zero, zero_mul, tr6_zero]

/-- A matrix at one corner, summed over the four corners. -/
def sing (M : Fin 4 → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) : ℝ :=
  q4 U (M 0) 1 1 1 + q4 U 1 (M 1) 1 1 + q4 U 1 1 (M 2) 1 + q4 U 1 1 1 (M 3)

/-- Matrices at two corners, summed over the six pairs of corners. -/
def pairs (M : Fin 4 → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) : ℝ :=
  q4 U (M 0) (M 1) 1 1 + q4 U (M 0) 1 (M 2) 1 + q4 U (M 0) 1 1 (M 3) + q4 U 1 (M 1) (M 2) 1
    + q4 U 1 (M 1) 1 (M 3) + q4 U 1 1 (M 2) (M 3)

lemma sing_smul (r : ℝ) (M : Fin 4 → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    sing U (fun i => r • M i) = r * sing U M := by
  unfold sing
  simp only [q4_smul0, q4_smul1, q4_smul2, q4_smul3]
  ring

lemma sing_sub (M M' : Fin 4 → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    sing U (fun i => M i - M' i) = sing U M - sing U M' := by
  unfold sing
  simp only [q4_sub0, q4_sub1, q4_sub2, q4_sub3]
  ring

lemma pairs_smul (r : ℝ) (M : Fin 4 → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    pairs U (fun i => r • M i) = r ^ 2 * pairs U M := by
  unfold pairs
  simp only [q4_smul0, q4_smul1, q4_smul2, q4_smul3]
  ring

lemma sing_zero : sing U (fun _ => (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) = 0 := by
  unfold sing
  simp only [q4_zero0, q4_zero1, q4_zero2, q4_zero3, add_zero]

lemma pairs_zero : pairs U (fun _ => (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) = 0 := by
  unfold pairs
  simp only [q4_zero0, q4_zero1, q4_zero2, add_zero]

/-- The word of `FourthWard.lean` at no twist, as a plaquette with the powers of the axes at its corners. -/
lemma wordm_zero' (X : Fin 4 → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (a b c d : ℕ) :
    wordm X U a b c d 0 = q4 U (X 0 ^ a) (X 1 ^ b) (X 2 ^ c) (X 3 ^ d) :=
  wordm_zero X U a b c d

/-- The first derivative of a word at no twist: its axes, one corner at a time. -/
lemma iter_word_one (X : Fin 4 → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    iter ones (wordm X U) 1 0 0 0 0 0 = sing U X := by
  rw [iter_one_eq]
  simp only [wordm_zero', pow_zero, pow_one]
  rfl

/-- The second derivative of a word at no twist: the squares of its axes one corner at a time, and twice its
axes at two corners. -/
lemma iter_word_two (X : Fin 4 → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    iter ones (wordm X U) 2 0 0 0 0 0 = sing U (fun i => X i ^ 2) + 2 * pairs U X := by
  rw [iter_two_eq]
  simp only [wordm_zero', pow_zero, pow_one]
  rfl

/-! #### Three exponentials side by side -/

/-- **Three exponentials side by side and all their derivatives** (their `tripleJet`): `tj k a b c` is the
`k`-th derivative of `X₀^a e^{zX₀} X₁^b e^{zX₁} X₂^c e^{zX₂}`. -/
def tj (X0 X1 X2 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    ℕ → ℕ → ℕ → ℕ → ℂ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ
  | 0, a, b, c, z => Pf X0 1 a z * Pf X1 1 b z * Pf X2 1 c z
  | k + 1, a, b, c, z =>
      tj X0 X1 X2 k (a + 1) b c z + tj X0 X1 X2 k a (b + 1) c z + tj X0 X1 X2 k a b (c + 1) z

variable (X0 X1 X2 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)

theorem hasDerivAt_tj : ∀ (k a b c : ℕ) (z : ℂ),
    HasDerivAt (tj X0 X1 X2 k a b c) (tj X0 X1 X2 (k + 1) a b c z) z
  | 0, a, b, c, z => by
      have h := ((hasDerivAt_Pf X0 1 a z).mul (hasDerivAt_Pf X1 1 b z)).mul (hasDerivAt_Pf X2 1 c z)
      refine HasDerivAt.congr_deriv (f := tj X0 X1 X2 0 a b c) h ?_
      show _ = Pf X0 1 (a + 1) z * Pf X1 1 b z * Pf X2 1 c z
        + Pf X0 1 a z * Pf X1 1 (b + 1) z * Pf X2 1 c z
        + Pf X0 1 a z * Pf X1 1 b z * Pf X2 1 (c + 1) z
      simp only [add_mul, Pi.mul_apply, Complex.ofReal_one, one_smul]
  | k + 1, a, b, c, z =>
      ((hasDerivAt_tj k (a + 1) b c z).add (hasDerivAt_tj k a (b + 1) c z)).add
        (hasDerivAt_tj k a b (c + 1) z)

/-- At no twist the derivatives are the moments of `FourthWard.lean`. -/
lemma tj_zero : ∀ k a b c : ℕ, tj X0 X1 X2 k a b c ((0 : ℝ) : ℂ) = tm X0 X1 X2 k a b c
  | 0, a, b, c => by
      show Pf X0 1 a ((0 : ℝ) : ℂ) * Pf X1 1 b ((0 : ℝ) : ℂ) * Pf X2 1 c ((0 : ℝ) : ℂ)
        = X0 ^ a * X1 ^ b * X2 ^ c
      rw [Pf_real_zero, Pf_real_zero, Pf_real_zero]
  | k + 1, a, b, c => by
      show tj X0 X1 X2 k (a + 1) b c ((0 : ℝ) : ℂ) + tj X0 X1 X2 k a (b + 1) c ((0 : ℝ) : ℂ)
          + tj X0 X1 X2 k a b (c + 1) ((0 : ℝ) : ℂ)
        = tm X0 X1 X2 k (a + 1) b c + tm X0 X1 X2 k a (b + 1) c + tm X0 X1 X2 k a b (c + 1)
      rw [tj_zero k (a + 1) b c, tj_zero k a (b + 1) c, tj_zero k a b (c + 1)]

/-- The derivatives of three exponentials are bounded, uniformly in the parameter. -/
lemma norm_tj_le (h0 : ∀ s : ℝ, ‖NormedSpace.exp ((s : ℂ) • X0)‖ ≤ 1)
    (h1 : ∀ s : ℝ, ‖NormedSpace.exp ((s : ℂ) • X1)‖ ≤ 1)
    (h2 : ∀ s : ℝ, ‖NormedSpace.exp ((s : ℂ) • X2)‖ ≤ 1) {ρ : ℝ} (hρ0 : ‖X0‖ ≤ ρ) (hρ1 : ‖X1‖ ≤ ρ)
    (hρ2 : ‖X2‖ ≤ ρ) (t : ℝ) :
    ∀ k a b c : ℕ, ‖tj X0 X1 X2 k a b c (t : ℂ)‖ ≤ ρ ^ (a + b + c) * (3 * ρ) ^ k
  | 0, a, b, c => by
      have hP0 := (TwoAxis.norm_Pf_le X0 h0 1 a t).trans (pow_le_pow_left₀ (norm_nonneg _) hρ0 a)
      have hP1 := (TwoAxis.norm_Pf_le X1 h1 1 b t).trans (pow_le_pow_left₀ (norm_nonneg _) hρ1 b)
      have hP2 := (TwoAxis.norm_Pf_le X2 h2 1 c t).trans (pow_le_pow_left₀ (norm_nonneg _) hρ2 c)
      have h := norm_mul_le_of_le (norm_mul_le_of_le hP0 hP1) hP2
      show ‖Pf X0 1 a (t : ℂ) * Pf X1 1 b (t : ℂ) * Pf X2 1 c (t : ℂ)‖ ≤ _
      refine h.trans (le_of_eq ?_)
      rw [pow_zero, mul_one, pow_add, pow_add]
  | k + 1, a, b, c => by
      have ha := norm_tj_le h0 h1 h2 hρ0 hρ1 hρ2 t k (a + 1) b c
      have hb := norm_tj_le h0 h1 h2 hρ0 hρ1 hρ2 t k a (b + 1) c
      have hc := norm_tj_le h0 h1 h2 hρ0 hρ1 hρ2 t k a b (c + 1)
      show ‖tj X0 X1 X2 k (a + 1) b c (t : ℂ) + tj X0 X1 X2 k a (b + 1) c (t : ℂ)
        + tj X0 X1 X2 k a b (c + 1) (t : ℂ)‖ ≤ _
      refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add ha hb))
        hc).trans (le_of_eq ?_))
      ring

/-! #### The word of jets -/

/-- **A word with a function of the parameter and its derivatives at each of four places**: `G i a` is the
`a`-th derivative of the function at the place `i`. -/
def jwordM (G : Fin 4 → ℕ → ℂ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (U : Fin 4 → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (a b c d : ℕ) (z : ℂ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  G 0 a z * U 0 * G 1 b z * U 1 * G 2 c z * U 2 * G 3 d z * U 3

variable (G : Fin 4 → ℕ → ℂ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)

lemma hasDerivAt_jwordM (hG : ∀ i a z, HasDerivAt (G i a) (G i (a + 1) z) z) (a b c d : ℕ) (z : ℂ) :
    HasDerivAt (jwordM G U a b c d)
      (jwordM G U (a + 1) b c d z + jwordM G U a (b + 1) c d z + jwordM G U a b (c + 1) d z
        + jwordM G U a b c (d + 1) z) z := by
  have h := (((((((hG 0 a z).mul_const (U 0)).mul (hG 1 b z)).mul_const (U 1)).mul
    (hG 2 c z)).mul_const (U 2)).mul (hG 3 d z)).mul_const (U 3)
  refine HasDerivAt.congr_deriv (f := jwordM G U a b c d) h ?_
  simp only [jwordM, add_mul, Pi.mul_apply]

/-- The real part of the trace of the word of jets, at a real parameter. -/
def jwordm (a b c d : ℕ) (t : ℝ) : ℝ := ((jwordM G U a b c d (t : ℂ)).trace).re

lemma hasDerivAt_jwordm (hG : ∀ i a z, HasDerivAt (G i a) (G i (a + 1) z) z) (a b c d : ℕ) (t : ℝ) :
    HasDerivAt (jwordm U G a b c d)
      (1 * jwordm U G (a + 1) b c d t + 1 * jwordm U G a (b + 1) c d t
        + 1 * jwordm U G a b (c + 1) d t + 1 * jwordm U G a b c (d + 1) t) t := by
  have hT : HasDerivAt (fun z : ℂ => (jwordM G U a b c d z).trace)
      ((jwordM G U (a + 1) b c d (t : ℂ)).trace + (jwordM G U a (b + 1) c d (t : ℂ)).trace
        + (jwordM G U a b (c + 1) d (t : ℂ)).trace + (jwordM G U a b c (d + 1) (t : ℂ)).trace)
      (t : ℂ) := by
    have h := (traceCLM (n := n)).hasFDerivAt.comp_hasDerivAt (t : ℂ)
      (hasDerivAt_jwordM U G hG a b c d (t : ℂ))
    refine HasDerivAt.congr_deriv (f := fun z : ℂ => (jwordM G U a b c d z).trace) h ?_
    simp only [map_add, traceCLM_apply]
  have h := hT.real_of_complex
  refine HasDerivAt.congr_deriv (f := jwordm U G a b c d) h ?_
  simp only [jwordm, Complex.add_re, one_mul]

lemma abs_jwordm_le {ρ : ℝ} (t : ℝ) (hb : ∀ i a, ‖G i a (t : ℂ)‖ ≤ ρ ^ a) (hU : ∀ i, ‖U i‖ ≤ 1)
    (a b c d : ℕ) : |jwordm U G a b c d t| ≤ ‖traceCLM (n := n)‖ * ρ ^ (a + b + c + d) := by
  have hM : ‖jwordM G U a b c d (t : ℂ)‖ ≤ ρ ^ (a + b + c + d) := by
    unfold jwordM
    have h := norm_mul_le_of_le (norm_mul_le_of_le (norm_mul_le_of_le (norm_mul_le_of_le
      (norm_mul_le_of_le (norm_mul_le_of_le (norm_mul_le_of_le (hb 0 a) (hU 0)) (hb 1 b)) (hU 1))
      (hb 2 c)) (hU 2)) (hb 3 d)) (hU 3)
    refine h.trans (le_of_eq ?_)
    rw [pow_add, pow_add, pow_add]
    ring
  unfold jwordm
  calc |((jwordM G U a b c d (t : ℂ)).trace).re| ≤ ‖(jwordM G U a b c d (t : ℂ)).trace‖ :=
        Complex.abs_re_le_norm _
    _ = ‖traceCLM (jwordM G U a b c d (t : ℂ))‖ := rfl
    _ ≤ ‖traceCLM (n := n)‖ * ‖jwordM G U a b c d (t : ℂ)‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖traceCLM (n := n)‖ * ρ ^ (a + b + c + d) :=
        mul_le_mul_of_nonneg_left hM (ContinuousLinearMap.opNorm_nonneg _)

lemma abs_iter_jwordm_le {ρ : ℝ} (hb : ∀ (t : ℝ) i a, ‖G i a (t : ℂ)‖ ≤ ρ ^ a) (hU : ∀ i, ‖U i‖ ≤ 1)
    (k : ℕ) (t : ℝ) :
    |iter ones (jwordm U G) k 0 0 0 0 t| ≤ (4 : ℝ) ^ k * (‖traceCLM (n := n)‖ * ρ ^ k) := by
  have hρ : 0 ≤ ρ := by
    have h1 := hb 0 0 1
    rw [pow_one] at h1
    exact (norm_nonneg _).trans h1
  have h := abs_iter_le ones (jwordm U G) (K := ‖traceCLM (n := n)‖) (r := ρ)
    (ContinuousLinearMap.opNorm_nonneg _) hρ
    (fun a b c d s => abs_jwordm_le U G s (hb s) hU a b c d) k 0 0 0 0 t
  have h4 : (∑ i : Fin 4, |ones i|) = 4 := by
    simp [ones]
  rw [h4] at h
  simpa using h

lemma continuous_jwordm {α : Type*} [TopologicalSpace α]
    (Um : α → Fin 4 → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hUm : ∀ k, Continuous fun x => Um x k)
    (a b c d : ℕ) (t : ℝ) : Continuous fun x => jwordm (Um x) G a b c d t := by
  have ha : Continuous fun x => G 0 a (t : ℂ) * Um x 0 := continuous_const.mul (hUm 0)
  have hb : Continuous fun x => G 0 a (t : ℂ) * Um x 0 * G 1 b (t : ℂ) := ha.mul continuous_const
  have hc : Continuous fun x => G 0 a (t : ℂ) * Um x 0 * G 1 b (t : ℂ) * Um x 1 := hb.mul (hUm 1)
  have hd : Continuous fun x => G 0 a (t : ℂ) * Um x 0 * G 1 b (t : ℂ) * Um x 1 * G 2 c (t : ℂ) :=
    hc.mul continuous_const
  have he : Continuous fun x =>
      G 0 a (t : ℂ) * Um x 0 * G 1 b (t : ℂ) * Um x 1 * G 2 c (t : ℂ) * Um x 2 := hd.mul (hUm 2)
  have hf : Continuous fun x =>
      G 0 a (t : ℂ) * Um x 0 * G 1 b (t : ℂ) * Um x 1 * G 2 c (t : ℂ) * Um x 2 * G 3 d (t : ℂ) :=
    he.mul continuous_const
  have hg : Continuous fun x => jwordM G (Um x) a b c d (t : ℂ) := hf.mul (hUm 3)
  exact Complex.continuous_re.comp ((traceCLM (n := n)).continuous.comp hg)

/-- The word of jets at no twist. -/
lemma jwordm_zero (a b c d : ℕ) :
    jwordm U G a b c d 0
      = q4 U (G 0 a ((0 : ℝ) : ℂ)) (G 1 b ((0 : ℝ) : ℂ)) (G 2 c ((0 : ℝ) : ℂ)) (G 3 d ((0 : ℝ) : ℂ)) :=
  rfl

variable (h0 : ∀ i, G i 0 ((0 : ℝ) : ℂ) = 1) (h1 : ∀ i, G i 1 ((0 : ℝ) : ℂ) = 0)

include h1 in
lemma jwordm_first_zero (a b c d : ℕ) (hx : a = 1 ∨ b = 1 ∨ c = 1 ∨ d = 1) :
    jwordm U G a b c d 0 = 0 := by
  rw [jwordm_zero]
  rcases hx with rfl | rfl | rfl | rfl
  · rw [h1, q4_zero0]
  · rw [h1, q4_zero1]
  · rw [h1, q4_zero2]
  · rw [h1, q4_zero3]

include h1 in
/-- When every jet is `1` to first order, the first derivative of the word vanishes at no twist. -/
lemma iter_jet_one : iter ones (jwordm U G) 1 0 0 0 0 0 = 0 :=
  iter_one_of_first_zero _ 0 (jwordm_first_zero U G h1)

include h0 h1 in
/-- The second derivative: the second-order terms of the jets, one corner at a time. -/
lemma iter_jet_two :
    iter ones (jwordm U G) 2 0 0 0 0 0 = sing U (fun i => G i 2 ((0 : ℝ) : ℂ)) := by
  rw [iter_two_of_first_zero _ 0 (jwordm_first_zero U G h1)]
  simp only [jwordm_zero, h0]
  rfl

include h0 h1 in
/-- **The fourth derivative**: the fourth-order terms of the jets one corner at a time, and six times the
second-order terms at two corners. -/
theorem iter_jet_four :
    iter ones (jwordm U G) 4 0 0 0 0 0
      = sing U (fun i => G i 4 ((0 : ℝ) : ℂ)) + 6 * pairs U (fun i => G i 2 ((0 : ℝ) : ℂ)) := by
  rw [iter_four_of_first_zero _ 0 (jwordm_first_zero U G h1)]
  simp only [jwordm_zero, h0]
  rfl

end matrices

/-! ### 3. The cell: the naive two-sided twist and its image -/

section cell

open scoped Matrix.Norms.L2Operator
open TwistCalculus CornerTwist PinnedStiffness CommutatorForm FourthWard CommutatorBound

variable {g : GaugeGroup} {l : ℕ+}

/-- The link before each corner of a plaquette, in the order of its word: `4, 1, 2, 3`. -/
def prevL (p : Site l × Directions) : Fin 4 → Site l × Axis :=
  ![(p.1, p.2.val.2), (p.1, p.2.val.1), (p.1 + Pi.single p.2.val.1 1, p.2.val.2),
    (p.1 + Pi.single p.2.val.2 1, p.2.val.1)]

/-- The link after each corner: `1, 2, 3, 4`. -/
def nextL (p : Site l × Directions) : Fin 4 → Site l × Axis :=
  ![(p.1, p.2.val.1), (p.1 + Pi.single p.2.val.1 1, p.2.val.2),
    (p.1 + Pi.single p.2.val.2 1, p.2.val.1), (p.1, p.2.val.2)]

/-- **The energy of a family of words of jets, one for each plaquette, and its derivatives.** -/
def jgenE (G : Site l × Directions → Fin 4 → ℕ → ℂ → Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ)
    (k : ℕ) (t : ℝ) (W : Configuration g l) : ℝ :=
  (if k = 0 then (Fintype.card (Site l × Directions) : ℝ) else 0)
    - ∑ p : Site l × Directions,
        iter ones (jwordm (matsN W p) (G p)) k 0 0 0 0 t / ((g.n + 1 : ℕ) : ℝ)

lemma hasDerivAt_jgenE
    (G : Site l × Directions → Fin 4 → ℕ → ℂ → Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ)
    (hG : ∀ p i a z, HasDerivAt (G p i a) (G p i (a + 1) z) z) (k : ℕ) (t : ℝ)
    (W : Configuration g l) :
    HasDerivAt (fun s => jgenE G k s W) (jgenE G (k + 1) t W) t := by
  have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Site l × Directions)))
    (A := fun p s => iter ones (jwordm (matsN W p) (G p)) k 0 0 0 0 s / ((g.n + 1 : ℕ) : ℝ))
    (A' := fun p => iter ones (jwordm (matsN W p) (G p)) (k + 1) 0 0 0 0 t / ((g.n + 1 : ℕ) : ℝ))
    (x := t)
    (fun p _ => (hasDerivAt_iter ones (jwordm (matsN W p) (G p))
      (fun a b c d s => hasDerivAt_jwordm (matsN W p) (G p) (hG p) a b c d s) k 0 0 0 0 t).div_const _)
  have h2 := hsum.const_sub (if k = 0 then (Fintype.card (Site l × Directions) : ℝ) else 0)
  refine HasDerivAt.congr_deriv (f := fun s => jgenE G k s W) h2 ?_
  unfold jgenE
  rw [if_neg (by omega), zero_sub]

/-- The bound used for the energy of a family of words of jets and its first four derivatives. -/
def jBound (g : GaugeGroup) (l : ℕ+) (ρ : Site l × Directions → ℝ) : ℝ :=
  (Fintype.card (Site l × Directions) : ℝ)
    + ∑ p : Site l × Directions, ∑ k ∈ Finset.range 5,
        (4 : ℝ) ^ k * (‖traceCLM (n := g.n)‖ * ρ p ^ k)

lemma abs_jgenE_le
    (G : Site l × Directions → Fin 4 → ℕ → ℂ → Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ)
    {ρ : Site l × Directions → ℝ} (hb : ∀ p (t : ℝ) i a, ‖G p i a (t : ℂ)‖ ≤ ρ p ^ a) {k : ℕ}
    (hk : k ≤ 4) (t : ℝ) (W : Configuration g l) : |jgenE G k t W| ≤ jBound g l ρ := by
  unfold jgenE jBound
  have h1 : |(if k = 0 then (Fintype.card (Site l × Directions) : ℝ) else 0)|
      ≤ (Fintype.card (Site l × Directions) : ℝ) := by
    split_ifs
    · rw [abs_of_nonneg (Nat.cast_nonneg _)]
    · rw [abs_zero]
      exact Nat.cast_nonneg _
  have hρ : ∀ p, 0 ≤ ρ p := fun p => by
    have h := hb p 0 0 1
    rw [pow_one] at h
    exact (norm_nonneg _).trans h
  have h2 : |∑ p : Site l × Directions,
      iter ones (jwordm (matsN W p) (G p)) k 0 0 0 0 t / ((g.n + 1 : ℕ) : ℝ)|
      ≤ ∑ p : Site l × Directions, ∑ j ∈ Finset.range 5,
          (4 : ℝ) ^ j * (‖traceCLM (n := g.n)‖ * ρ p ^ j) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
    refine ((abs_div_card_le _).trans (abs_iter_jwordm_le (matsN W p) (G p) (hb p)
      (fun i => norm_mats_le W _ _ _ i) k t)).trans ?_
    exact Finset.single_le_sum
      (f := fun j => (4 : ℝ) ^ j * (‖traceCLM (n := g.n)‖ * ρ p ^ j))
      (fun j _ => mul_nonneg (pow_nonneg (by norm_num) _)
        (mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) (pow_nonneg (hρ p) _)))
      (Finset.mem_range.mpr (by omega))
  exact (abs_sub _ _).trans (add_le_add h1 h2)

lemma continuous_jgenE
    (G : Site l × Directions → Fin 4 → ℕ → ℂ → Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ)
    (k : ℕ) (t : ℝ) : Continuous fun W : Configuration g l => jgenE G k t W :=
  continuous_const.sub (continuous_finsetSum _ fun p _ =>
    (continuous_iter ones (fun W => jwordm (matsN W p) (G p)) t
      (fun a b c d => continuous_jwordm (G p) (fun W => matsN W p)
        (fun i => TwoAxis.continuous_mats _ _ _ i) a b c d t) k 0 0 0 0).div_const _)

/-! #### The two families -/

variable (F : Site l × Axis → Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ)

/-- **The axes of the naive two-sided twist**: at every corner the difference of `F` between the link after
and the link before. -/
def gensN2 (p : Site l × Directions) : Fin 4 → Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ :=
  fun i => F (nextL p i) - F (prevL p i)

/-- **The energy of the naive two-sided twist and its derivatives.** -/
def naiveE2 (k : ℕ) (t : ℝ) (W : Configuration g l) : ℝ := genE (gensN2 F) matsN k t W

/-- **The jet at a corner**: `exp(z F_prev) exp(z (F_next − F_prev)) exp(−z F_next)` and its derivatives. -/
def jetG (p : Site l × Directions) :
    Fin 4 → ℕ → ℂ → Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ :=
  fun i a z => tj (F (prevL p i)) (F (nextL p i) - F (prevL p i)) (-F (nextL p i)) a 0 0 0 z

/-- **The energy of the image of the naive twist and its derivatives.** -/
def imgE2 (k : ℕ) (t : ℝ) (W : Configuration g l) : ℝ := jgenE (jetG F) k t W

/-- The size used to bound the jets of a plaquette. -/
def jetRho (p : Site l × Directions) : ℝ :=
  3 * ∑ i : Fin 4, (‖F (prevL p i)‖ + ‖F (nextL p i)‖)

lemma norm_jetG_le (hF : ∀ e, F e ∈ g.lieAlgebra) (p : Site l × Directions) (t : ℝ) (i : Fin 4)
    (a : ℕ) : ‖jetG F p i a (t : ℂ)‖ ≤ jetRho F p ^ a := by
  have hs : ‖F (prevL p i)‖ + ‖F (nextL p i)‖
      ≤ ∑ j : Fin 4, (‖F (prevL p j)‖ + ‖F (nextL p j)‖) :=
    Finset.single_le_sum (f := fun j => ‖F (prevL p j)‖ + ‖F (nextL p j)‖)
      (fun j _ => add_nonneg (norm_nonneg _) (norm_nonneg _)) (Finset.mem_univ i)
  have h := norm_tj_le (F (prevL p i)) (F (nextL p i) - F (prevL p i)) (-F (nextL p i))
    (norm_exp_le _ (hF _)) (norm_exp_le _ (g.lieAlgebra.sub_mem (hF _) (hF _)))
    (norm_exp_le _ (g.lieAlgebra.neg_mem (hF _)))
    (ρ := ∑ j : Fin 4, (‖F (prevL p j)‖ + ‖F (nextL p j)‖))
    ((le_add_of_nonneg_right (norm_nonneg _)).trans hs)
    (((norm_sub_le _ _).trans_eq (add_comm _ _)).trans hs)
    (by rw [norm_neg]; exact (le_add_of_nonneg_left (norm_nonneg _)).trans hs) t a 0 0 0
  unfold jetG jetRho
  simpa using h

lemma naive2_family (hF : ∀ e, F e ∈ g.lieAlgebra) :
    Family (fun k t (W : Configuration g l) => naiveE2 F k t W) (genBound (gensN2 F)) where
  deriv := fun k W t => hasDerivAt_genE (gensN2 F) matsN k t W
  bound := fun _ hk t W => abs_genE_le (gensN2 F) matsN
    (fun _ _ s => norm_exp_le _ (g.lieAlgebra.sub_mem (hF _) (hF _)) s)
    (fun W _ i => norm_mats_le W _ _ _ i) hk t W
  meas := fun k _ t =>
    (continuous_genE (gensN2 F) matsN (fun _ i => TwoAxis.continuous_mats _ _ _ i) k t).measurable

lemma img2_family (hF : ∀ e, F e ∈ g.lieAlgebra) :
    Family (fun k t (W : Configuration g l) => imgE2 F k t W) (jBound g l (jetRho F)) where
  deriv := fun k W t =>
    hasDerivAt_jgenE (jetG F) (fun _ _ a z => hasDerivAt_tj _ _ _ a 0 0 0 z) k t W
  bound := fun _ hk t W => abs_jgenE_le (jetG F) (fun p t i a => norm_jetG_le F hF p t i a) hk t W
  meas := fun k _ t => (continuous_jgenE (jetG F) k t).measurable

/-! #### The naive twist is its image moved by the links, on both sides -/

/-- The naive two-sided twist at a corner: `exp(t (F_next − F_prev))`. -/
def cornerN2 (hF : ∀ e, F e ∈ g.lieAlgebra) (t : ℝ) (p : Site l × Directions) (i : Fin 4) : g.image :=
  expAt (F (nextL p i) - F (prevL p i)) (g.lieAlgebra.sub_mem (hF _) (hF _)) t

/-- Its image at a corner: `exp(t F_prev) exp(t (F_next − F_prev)) exp(−t F_next)`. -/
def cornerR2 (hF : ∀ e, F e ∈ g.lieAlgebra) (t : ℝ) (p : Site l × Directions) (i : Fin 4) : g.image :=
  expAt (F (prevL p i)) (hF _) t
    * expAt (F (nextL p i) - F (prevL p i)) (g.lieAlgebra.sub_mem (hF _) (hF _)) t
    * expAt (F (nextL p i)) (hF _) (-t)

def cornersN2 (hF : ∀ e, F e ∈ g.lieAlgebra) (t : ℝ) (p : Site l × Directions) : Corners g :=
  ⟨cornerN2 F hF t p 0, cornerN2 F hF t p 1, cornerN2 F hF t p 2, cornerN2 F hF t p 3⟩

def cornersR2 (hF : ∀ e, F e ∈ g.lieAlgebra) (t : ℝ) (p : Site l × Directions) : Corners g :=
  ⟨cornerR2 F hF t p 0, cornerR2 F hF t p 1, cornerR2 F hF t p 2, cornerR2 F hF t p 3⟩

lemma corner_move (hF : ∀ e, F e ∈ g.lieAlgebra) (t : ℝ) (p : Site l × Directions) (i : Fin 4) :
    (expAt (F (prevL p i)) (hF _) (-t))⁻¹ * cornerN2 F hF t p i * expAt (F (nextL p i)) (hF _) (-t)
      = cornerR2 F hF t p i := by
  unfold cornerN2 cornerR2
  rw [expAt_neg (F (prevL p i)) (hF _) t, inv_inv]

/-- **The naive two-sided twist, moved by the link twist `exp(−tF)` on both sides, is its image.** -/
lemma move_naive2 (hF : ∀ e, F e ∈ g.lieAlgebra) (t : ℝ) (p : Site l × Directions) :
    (cornersN2 F hF t p).move (linkTw F hF t) (linkTw F hF t) p.1 p.2.val.1 p.2.val.2
      = cornersR2 F hF t p := by
  refine Corners.ext ?_ ?_ ?_ ?_
  · exact corner_move F hF t p 0
  · exact corner_move F hF t p 1
  · exact corner_move F hF t p 2
  · exact corner_move F hF t p 3

lemma cornerN2_val (hF : ∀ e, F e ∈ g.lieAlgebra) (t : ℝ) (p : Site l × Directions) (i : Fin 4) :
    (cornerN2 F hF t p i).val.val = Pf (gensN2 F p i) 1 0 (t : ℂ) :=
  expAt_Pf _ _ _

lemma cornerR2_val (hF : ∀ e, F e ∈ g.lieAlgebra) (t : ℝ) (p : Site l × Directions) (i : Fin 4) :
    (cornerR2 F hF t p i).val.val = jetG F p i 0 (t : ℂ) := by
  show (expAt (F (prevL p i)) (hF _) t).val.val
      * (expAt (F (nextL p i) - F (prevL p i)) (g.lieAlgebra.sub_mem (hF _) (hF _)) t).val.val
      * (expAt (F (nextL p i)) (hF _) (-t)).val.val
    = Pf (F (prevL p i)) 1 0 (t : ℂ) * Pf (F (nextL p i) - F (prevL p i)) 1 0 (t : ℂ)
      * Pf (-F (nextL p i)) 1 0 (t : ℂ)
  rw [expAt_neg_Pf, expAt_Pf, expAt_Pf]

lemma rtr_naive2 (hF : ∀ e, F e ∈ g.lieAlgebra) (t : ℝ) (W : Configuration g l)
    (p : Site l × Directions) :
    rtr (cornerPlaquette (cornersN2 F hF t p) W p.1 p.2.val.1 p.2.val.2)
      = iter ones (wordm (gensN2 F p) (matsN W p)) 0 0 0 0 0 t / ((g.n + 1 : ℕ) : ℝ) := by
  have hmat : (cornerPlaquette (cornersN2 F hF t p) W p.1 p.2.val.1 p.2.val.2).val.val
      = wordM (gensN2 F p) (matsN W p) 0 0 0 0 (t : ℂ) := by
    have e : (cornerPlaquette (cornersN2 F hF t p) W p.1 p.2.val.1 p.2.val.2).val.val
        = (cornerN2 F hF t p 0).val.val * mats W p.1 p.2.val.1 p.2.val.2 0
          * (cornerN2 F hF t p 1).val.val * mats W p.1 p.2.val.1 p.2.val.2 1
          * (cornerN2 F hF t p 2).val.val * mats W p.1 p.2.val.1 p.2.val.2 2
          * (cornerN2 F hF t p 3).val.val * mats W p.1 p.2.val.1 p.2.val.2 3 := rfl
    rw [e, cornerN2_val, cornerN2_val, cornerN2_val, cornerN2_val]
    rfl
  unfold rtr
  rw [hmat]
  rfl

lemma rtr_img2 (hF : ∀ e, F e ∈ g.lieAlgebra) (t : ℝ) (W : Configuration g l)
    (p : Site l × Directions) :
    rtr (cornerPlaquette (cornersR2 F hF t p) W p.1 p.2.val.1 p.2.val.2)
      = iter ones (jwordm (matsN W p) (jetG F p)) 0 0 0 0 0 t / ((g.n + 1 : ℕ) : ℝ) := by
  have hmat : (cornerPlaquette (cornersR2 F hF t p) W p.1 p.2.val.1 p.2.val.2).val.val
      = jwordM (jetG F p) (matsN W p) 0 0 0 0 (t : ℂ) := by
    have e : (cornerPlaquette (cornersR2 F hF t p) W p.1 p.2.val.1 p.2.val.2).val.val
        = (cornerR2 F hF t p 0).val.val * mats W p.1 p.2.val.1 p.2.val.2 0
          * (cornerR2 F hF t p 1).val.val * mats W p.1 p.2.val.1 p.2.val.2 1
          * (cornerR2 F hF t p 2).val.val * mats W p.1 p.2.val.1 p.2.val.2 2
          * (cornerR2 F hF t p 3).val.val * mats W p.1 p.2.val.1 p.2.val.2 3 := rfl
    rw [e, cornerR2_val, cornerR2_val, cornerR2_val, cornerR2_val]
    rfl
  unfold rtr
  rw [hmat]
  rfl

lemma naiveE2_eq (hF : ∀ e, F e ∈ g.lieAlgebra) (t : ℝ) (W : Configuration g l) :
    naiveE2 F 0 t W = cornerEnergy (cornersN2 F hF t) W := by
  unfold naiveE2 genE cornerEnergy
  rw [if_pos rfl]
  simp only [rtr_naive2 F hF]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

lemma imgE2_eq (hF : ∀ e, F e ∈ g.lieAlgebra) (t : ℝ) (W : Configuration g l) :
    imgE2 F 0 t W = cornerEnergy (cornersR2 F hF t) W := by
  unfold imgE2 jgenE cornerEnergy
  rw [if_pos rfl]
  simp only [rtr_img2 F hF]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

/-- **The naive two-sided twist and its image have the same partition function**, at every value of the
parameter. -/
theorem Z_naive2_eq_img (Λ : Set (Site l × Axis)) [DecidablePred (· ∈ Λ)] (β : ℝ)
    (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsMulLeftInvariant]
    [haar.IsMulRightInvariant] (hF : ∀ e, F e ∈ g.lieAlgebra) (hF0 : ∀ e, e ∉ Λ → F e = 0)
    (V : Configuration g l) (t : ℝ) :
    ∫ W, Real.exp (-β * naiveE2 F 0 t W) ∂pinnedLaw Λ haar V
      = ∫ W, Real.exp (-β * imgE2 F 0 t W) ∂pinnedLaw Λ haar V := by
  have hγ := linkTw_one F hF Λ hF0 t
  have h := cornerZ_free Λ β haar (γ := linkTw F hF t) (δ := linkTw F hF t) hγ hγ V
    (cornersN2 F hF t)
  have hm : (fun p : Site l × Directions =>
      (cornersN2 F hF t p).move (linkTw F hF t) (linkTw F hF t) p.1 p.2.val.1 p.2.val.2)
        = cornersR2 F hF t := funext (move_naive2 F hF t)
  rw [hm] at h
  unfold cornerZ at h
  simp only [naiveE2_eq F hF, imgE2_eq F hF]
  exact h.symm

/-! #### The derivatives of the image at no twist -/

lemma jetG_zero (p : Site l × Directions) (i : Fin 4) (a : ℕ) :
    jetG F p i a ((0 : ℝ) : ℂ)
      = tm (F (prevL p i)) (F (nextL p i) - F (prevL p i)) (-F (nextL p i)) a 0 0 0 :=
  tj_zero _ _ _ a 0 0 0

lemma jetG_zero_zero (p : Site l × Directions) (i : Fin 4) : jetG F p i 0 ((0 : ℝ) : ℂ) = 1 := by
  rw [jetG_zero]
  simp [tm]

lemma jetG_zero_one (p : Site l × Directions) (i : Fin 4) : jetG F p i 1 ((0 : ℝ) : ℂ) = 0 := by
  rw [jetG_zero]
  exact tm_one _ _

lemma jetG_zero_two (p : Site l × Directions) (i : Fin 4) :
    jetG F p i 2 ((0 : ℝ) : ℂ) = br (F (prevL p i)) (F (nextL p i)) := by
  rw [jetG_zero]
  exact tm_two _ _

lemma imgE2_zero (W : Configuration g l) : imgE2 F 0 0 W = wilsonEnergy W := by
  have hp : ∀ p : Site l × Directions, iter ones (jwordm (matsN W p) (jetG F p)) 0 0 0 0 0 0
      = ((plaquette W p.1 p.2.val.1 p.2.val.2).val.val.trace).re := by
    intro p
    show jwordm (matsN W p) (jetG F p) 0 0 0 0 0 = _
    rw [jwordm_zero]
    simp only [jetG_zero_zero]
    unfold q4
    simp only [one_mul, mul_assoc]
    rfl
  unfold imgE2 jgenE wilsonEnergy
  rw [if_pos rfl, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  simp only [hp]

/-- The commutator at a corner: `[F_prev, F_next]`. -/
def comm2 (p : Site l × Directions) (i : Fin 4) : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ :=
  br (F (prevL p i)) (F (nextL p i))

/-- The fourth moment at a corner. -/
def jet4 (p : Site l × Directions) (i : Fin 4) : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ :=
  tm (F (prevL p i)) (F (nextL p i) - F (prevL p i)) (-F (nextL p i)) 4 0 0 0

/-- **The commutators at the corners**, summed over the corners and the plaquettes. -/
def K2T (W : Configuration g l) : ℝ :=
  ∑ p : Site l × Directions, sing (matsN W p) (comm2 F p) / ((g.n + 1 : ℕ) : ℝ)

/-- **The fourth moments at the corners, and six times the commutators at two corners.** -/
def J4T (W : Configuration g l) : ℝ :=
  ∑ p : Site l × Directions,
    (sing (matsN W p) (jet4 F p) + 6 * pairs (matsN W p) (comm2 F p)) / ((g.n + 1 : ℕ) : ℝ)

lemma imgE2_one (W : Configuration g l) : imgE2 F 1 0 W = 0 := by
  have hp : ∀ p : Site l × Directions,
      iter ones (jwordm (matsN W p) (jetG F p)) 1 0 0 0 0 0 = 0 :=
    fun p => iter_jet_one _ _ (jetG_zero_one F p)
  unfold imgE2 jgenE
  rw [if_neg (by norm_num), zero_sub]
  simp only [hp, zero_div, Finset.sum_const_zero, neg_zero]

lemma imgE2_two (W : Configuration g l) : imgE2 F 2 0 W = -K2T F W := by
  have hp : ∀ p : Site l × Directions,
      iter ones (jwordm (matsN W p) (jetG F p)) 2 0 0 0 0 0 = sing (matsN W p) (comm2 F p) := by
    intro p
    rw [iter_jet_two _ _ (jetG_zero_zero F p) (jetG_zero_one F p)]
    simp only [jetG_zero_two]
    rfl
  unfold imgE2 jgenE K2T
  rw [if_neg (by norm_num), zero_sub]
  simp only [hp]

lemma imgE2_four (W : Configuration g l) : imgE2 F 4 0 W = -J4T F W := by
  have hp : ∀ p : Site l × Directions,
      iter ones (jwordm (matsN W p) (jetG F p)) 4 0 0 0 0 0
        = sing (matsN W p) (jet4 F p) + 6 * pairs (matsN W p) (comm2 F p) := by
    intro p
    rw [iter_jet_four _ _ (jetG_zero_zero F p) (jetG_zero_one F p)]
    simp only [jetG_zero_two]
    simp only [jetG_zero]
    rfl
  unfold imgE2 jgenE J4T
  rw [if_neg (by norm_num), zero_sub]
  simp only [hp]

/-- **The fourth derivative of the weight along the naive two-sided twist**, divided by the weight, at no
twist. Its mean is the fourth response to the naive two-sided twist. -/
def fourthObs2 (β : ℝ) (W : Configuration g l) : ℝ :=
  -β * naiveE2 F 4 0 W + β ^ 2 * (4 * (naiveE2 F 1 0 W * naiveE2 F 3 0 W) + 3 * naiveE2 F 2 0 W ^ 2)
    - 6 * β ^ 3 * (naiveE2 F 1 0 W ^ 2 * naiveE2 F 2 0 W) + β ^ 4 * naiveE2 F 1 0 W ^ 4

lemma wt_naive2_four (β : ℝ) (W : Configuration g l) :
    wt β (fun k t (W : Configuration g l) => naiveE2 F k t W) 4 0 W
      = fourthObs2 F β W * Real.exp (-β * wilsonEnergy W) := by
  show (-β * naiveE2 F 4 0 W
      + β ^ 2 * (4 * (naiveE2 F 1 0 W * naiveE2 F 3 0 W) + 3 * naiveE2 F 2 0 W ^ 2)
      - 6 * β ^ 3 * (naiveE2 F 1 0 W ^ 2 * naiveE2 F 2 0 W) + β ^ 4 * naiveE2 F 1 0 W ^ 4)
      * Real.exp (-β * naiveE2 F 0 0 W) = _
  rw [show naiveE2 F 0 0 W = wilsonEnergy W from genE_zero _ W]
  rfl

lemma wt_img2_four (β : ℝ) (W : Configuration g l) :
    wt β (fun k t (W : Configuration g l) => imgE2 F k t W) 4 0 W
      = (β * J4T F W + 3 * β ^ 2 * K2T F W ^ 2) * Real.exp (-β * wilsonEnergy W) := by
  show (-β * imgE2 F 4 0 W + β ^ 2 * (4 * (imgE2 F 1 0 W * imgE2 F 3 0 W) + 3 * imgE2 F 2 0 W ^ 2)
      - 6 * β ^ 3 * (imgE2 F 1 0 W ^ 2 * imgE2 F 2 0 W) + β ^ 4 * imgE2 F 1 0 W ^ 4)
      * Real.exp (-β * imgE2 F 0 0 W) = _
  rw [imgE2_zero, imgE2_one, imgE2_two, imgE2_four]
  ring

/-- **The fourth-order identity of the two-sided twist** (their `fourthResponse_gauge`). For `F` on the links
with values in the Lie algebra, zero off the free links, and a measure on the group invariant on both sides:
under the law of the pinned cell, the mean of the fourth derivative of the weight along the naive two-sided
twist is the mean of `β · J4T + 3 β² · K2T²`. -/
theorem fourth_two_sided (Λ : Set (Site l × Axis)) [DecidablePred (· ∈ Λ)] (β : ℝ)
    (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsMulLeftInvariant]
    [haar.IsMulRightInvariant] (hF : ∀ e, F e ∈ g.lieAlgebra) (hF0 : ∀ e, e ∉ Λ → F e = 0)
    (V : Configuration g l) :
    ∫ W, fourthObs2 F β W * Real.exp (-β * wilsonEnergy W) ∂pinnedLaw Λ haar V
      = ∫ W, (β * J4T F W + 3 * β ^ 2 * K2T F W ^ 2) * Real.exp (-β * wilsonEnergy W)
          ∂pinnedLaw Λ haar V := by
  have h := Gint_eq_of_eq (pinnedLaw Λ haar V) (naive2_family F hF) (img2_family F hF) (β := β)
    (fun t => Z_naive2_eq_img F Λ β haar hF hF0 V t) 4 le_rfl 0
  unfold Gint at h
  simp only [wt_naive2_four, wt_img2_four] at h
  exact h

end cell

/-! ### 4. One axis, and the plane of a triple -/

section plane

open scoped Matrix.Norms.L2Operator
open TwistCalculus CornerTwist PinnedStiffness CommutatorForm FourthWard CommutatorBound

variable {g : GaugeGroup} {l : ℕ+}

variable (C : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ)

/-- The first derivative, at no twist, of the energy of a corner twist along `C`. -/
lemma axE_one_eq (u : Site l × Directions → Fin 4 → ℝ) (W : Configuration g l) :
    axE C u 1 0 W
      = -∑ p : Site l × Directions, sing (matsN W p) (gensC C u p) / ((g.n + 1 : ℕ) : ℝ) := by
  unfold axE genE
  rw [if_neg (by norm_num), zero_sub]
  simp only [iter_word_one]

/-- The second derivative, at no twist, of the energy of a corner twist along `C`. -/
lemma axE_two_eq (u : Site l × Directions → Fin 4 → ℝ) (W : Configuration g l) :
    axE C u 2 0 W
      = -∑ p : Site l × Directions,
          (sing (matsN W p) (fun i => gensC C u p i ^ 2) + 2 * pairs (matsN W p) (gensC C u p))
            / ((g.n + 1 : ℕ) : ℝ) := by
  unfold axE genE
  rw [if_neg (by norm_num), zero_sub]
  simp only [iter_word_two]

lemma gensC_smul (r : ℝ) (u : Site l × Directions → Fin 4 → ℝ) (p : Site l × Directions) :
    gensC C (fun p i => r * u p i) p = fun i => r • gensC C u p i := by
  funext i
  exact mul_smul r (u p i) C

lemma axE_one_smul (r : ℝ) (u : Site l × Directions → Fin 4 → ℝ) (W : Configuration g l) :
    axE C (fun p i => r * u p i) 1 0 W = r * axE C u 1 0 W := by
  rw [axE_one_eq, axE_one_eq]
  simp only [gensC_smul, sing_smul]
  rw [mul_neg, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  ring

lemma axE_two_smul (r : ℝ) (u : Site l × Directions → Fin 4 → ℝ) (W : Configuration g l) :
    axE C (fun p i => r * u p i) 2 0 W = r ^ 2 * axE C u 2 0 W := by
  rw [axE_two_eq, axE_two_eq]
  simp only [gensC_smul, smul_pow, sing_smul, pairs_smul]
  rw [mul_neg, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  ring

/-- The second response is quadratic in the speeds. -/
lemma secondResp_smul (r β : ℝ) (ν : Measure (Configuration g l))
    (u : Site l × Directions → Fin 4 → ℝ) :
    secondResp C β ν (fun p i => r * u p i) = r ^ 2 * secondResp C β ν u := by
  unfold secondResp
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun W => ?_)
  show (-β * axE C (fun p i => r * u p i) 2 0 W + β ^ 2 * axE C (fun p i => r * u p i) 1 0 W ^ 2)
      * Real.exp (-β * wilsonEnergy W)
    = r ^ 2 * ((-β * axE C u 2 0 W + β ^ 2 * axE C u 1 0 W ^ 2) * Real.exp (-β * wilsonEnergy W))
  rw [axE_one_smul, axE_two_smul]
  ring

variable (A B : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) (f h : Site l × Axis → ℝ)

/-- **Along one axis the fourth response to the two-sided twist vanishes.** -/
theorem fourth_two_axis (Λ : Set (Site l × Axis)) [DecidablePred (· ∈ Λ)] (β : ℝ)
    (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsMulLeftInvariant]
    [haar.IsMulRightInvariant] (hA : A ∈ g.lieAlgebra) (hf : ∀ e, e ∉ Λ → f e = 0)
    (V : Configuration g l) :
    ∫ W, fourthObs2 (fun e => f e • A) β W * Real.exp (-β * wilsonEnergy W) ∂pinnedLaw Λ haar V
      = 0 := by
  rw [fourth_two_sided (fun e => f e • A) Λ β haar (fun e => g.lieAlgebra.smul_mem _ hA)
    (fun e he => by rw [hf e he, zero_smul]) V]
  have h2 : ∀ p : Site l × Directions, comm2 (fun e : Site l × Axis => f e • A) p = fun _ => 0 :=
    fun p => funext fun i => br_axis A _ _
  have h4 : ∀ p : Site l × Directions, jet4 (fun e : Site l × Axis => f e • A) p = fun _ => 0 :=
    fun p => funext fun i => tm_four_of_comm _ _ (br_axis A _ _)
  have hK : ∀ W : Configuration g l, K2T (fun e : Site l × Axis => f e • A) W = 0 := fun W => by
    unfold K2T
    simp only [h2, sing_zero, zero_div, Finset.sum_const_zero]
  have hJ : ∀ W : Configuration g l, J4T (fun e : Site l × Axis => f e • A) W = 0 := fun W => by
    unfold J4T
    simp only [h2, h4, sing_zero, pairs_zero, mul_zero, add_zero, zero_div, Finset.sum_const_zero]
  simp only [hK, hJ]
  simp

/-- The cross form of `CommutatorBound.lean` at a corner, in the links before and after it. -/
lemma crossSp_eq (p : Site l × Directions) (i : Fin 4) :
    crossSp f h p i = f (prevL p i) * h (nextL p i) - h (prevL p i) * f (nextL p i) := by
  fin_cases i <;> rfl

/-- The quadratic form of `f` and `h` on the two links at a corner that the nested brackets leave. -/
def quadC (κ₁ κ₂ : ℝ) (f h : Site l × Axis → ℝ) (p : Site l × Directions) (i : Fin 4) : ℝ :=
  κ₁ * (f (prevL p i) ^ 2 + f (prevL p i) * f (nextL p i) + f (nextL p i) ^ 2)
    + κ₂ * (h (prevL p i) ^ 2 + h (prevL p i) * h (nextL p i) + h (nextL p i) ^ 2)

/-- In the plane the commutator at a corner is the cross form times `[A, B]`. -/
lemma comm2_plane (p : Site l × Directions) :
    comm2 (planeF A B f h) p = gensC (br A B) (crossSp f h) p := by
  funext i
  simp only [comm2, planeF, gensC]
  rw [br_plane, crossSp_eq]

/-- In the plane of a triple the fourth moment at a corner is three times the square of the commutator there,
minus a multiple of `[A, B]`. -/
lemma jet4_plane {κ₁ κ₂ : ℝ} (hT : Triple A B κ₁ κ₂) (p : Site l × Directions) (i : Fin 4) :
    jet4 (planeF A B f h) p i
      = (3 : ℝ) • gensC (br A B) (crossSp f h) p i ^ 2
        - gensC (br A B) (fun p i => crossSp f h p i * quadC κ₁ κ₂ f h p i) p i := by
  simp only [jet4, planeF, gensC]
  rw [tm_four_plane hT, crossSp_eq, smul_pow, pow_two (br A B), smul_smul]
  rfl

lemma K2T_plane (W : Configuration g l) :
    K2T (planeF A B f h) W = -axE (br A B) (crossSp f h) 1 0 W := by
  rw [axE_one_eq, neg_neg]
  unfold K2T
  simp only [comm2_plane]

lemma J4T_plane {κ₁ κ₂ : ℝ} (hT : Triple A B κ₁ κ₂) (W : Configuration g l) :
    J4T (planeF A B f h) W
      = -3 * axE (br A B) (crossSp f h) 2 0 W
        + axE (br A B) (fun p i => crossSp f h p i * quadC κ₁ κ₂ f h p i) 1 0 W := by
  rw [axE_one_eq, axE_two_eq]
  have hp : ∀ p : Site l × Directions,
      (sing (matsN W p) (jet4 (planeF A B f h) p) + 6 * pairs (matsN W p) (comm2 (planeF A B f h) p))
          / ((g.n + 1 : ℕ) : ℝ)
        = 3 * ((sing (matsN W p) (fun i => gensC (br A B) (crossSp f h) p i ^ 2)
            + 2 * pairs (matsN W p) (gensC (br A B) (crossSp f h) p)) / ((g.n + 1 : ℕ) : ℝ))
          - sing (matsN W p)
              (gensC (br A B) (fun p i => crossSp f h p i * quadC κ₁ κ₂ f h p i) p)
            / ((g.n + 1 : ℕ) : ℝ) := by
    intro p
    have hj : jet4 (planeF A B f h) p = fun i => (3 : ℝ) • gensC (br A B) (crossSp f h) p i ^ 2
        - gensC (br A B) (fun p i => crossSp f h p i * quadC κ₁ κ₂ f h p i) p i :=
      funext (jet4_plane A B f h hT p)
    rw [hj, comm2_plane, sing_sub, sing_smul]
    ring
  unfold J4T
  simp only [hp]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

/-- **The fourth response to the two-sided twist in the plane of a triple.** -/
theorem fourth_two_plane (Λ : Set (Site l × Axis)) [DecidablePred (· ∈ Λ)] (β : ℝ)
    (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsMulLeftInvariant]
    [haar.IsMulRightInvariant] (hA : A ∈ g.lieAlgebra) (hB : B ∈ g.lieAlgebra) {κ₁ κ₂ : ℝ}
    (hT : Triple A B κ₁ κ₂) (hf : ∀ e, e ∉ Λ → f e = 0) (hh : ∀ e, e ∉ Λ → h e = 0)
    (V : Configuration g l) :
    ∫ W, fourthObs2 (planeF A B f h) β W * Real.exp (-β * wilsonEnergy W) ∂pinnedLaw Λ haar V
      = ∫ W, (3 * (-β * axE (br A B) (crossSp f h) 2 0 W
              + β ^ 2 * axE (br A B) (crossSp f h) 1 0 W ^ 2)
            + β * axE (br A B) (fun p i => crossSp f h p i * quadC κ₁ κ₂ f h p i) 1 0 W)
          * Real.exp (-β * wilsonEnergy W) ∂pinnedLaw Λ haar V := by
  rw [fourth_two_sided (planeF A B f h) Λ β haar (planeF_mem A B f h hA hB)
    (planeF_zero A B f h hf hh) V]
  refine integral_congr_ae (ae_of_all _ fun W => ?_)
  show (β * J4T (planeF A B f h) W + 3 * β ^ 2 * K2T (planeF A B f h) W ^ 2)
      * Real.exp (-β * wilsonEnergy W) = _
  rw [K2T_plane, J4T_plane A B f h hT]
  ring

lemma integrable_two_plane (Λ : Set (Site l × Axis)) [DecidablePred (· ∈ Λ)] (β : ℝ)
    (haar : Measure g.image) [IsProbabilityMeasure haar] (hA : A ∈ g.lieAlgebra)
    (hB : B ∈ g.lieAlgebra) {κ₁ κ₂ : ℝ} (hT : Triple A B κ₁ κ₂) (V : Configuration g l) :
    Integrable (fun W => (3 * (-β * axE (br A B) (crossSp f h) 2 0 W
          + β ^ 2 * axE (br A B) (crossSp f h) 1 0 W ^ 2)
        + β * axE (br A B) (fun p i => crossSp f h p i * quadC κ₁ κ₂ f h p i) 1 0 W)
      * Real.exp (-β * wilsonEnergy W)) (pinnedLaw Λ haar V) := by
  have hi := integrable_wt (pinnedLaw Λ haar V)
    (img2_family (planeF A B f h) (planeF_mem A B f h hA hB)) β 4 0
  refine hi.congr (ae_of_all _ fun W => ?_)
  show wt β (fun k t (W : Configuration g l) => imgE2 (planeF A B f h) k t W) 4 0 W = _
  rw [wt_img2_four, K2T_plane, J4T_plane A B f h hT]
  ring

lemma crossSp_neg (p : Site l × Directions) (i : Fin 4) :
    crossSp f (fun e => -h e) p i = -crossSp f h p i := by
  rw [crossSp_eq, crossSp_eq]
  ring

lemma quadC_neg (κ₁ κ₂ : ℝ) (p : Site l × Directions) (i : Fin 4) :
    quadC κ₁ κ₂ f (fun e => -h e) p i = quadC κ₁ κ₂ f h p i := by
  unfold quadC
  ring

/-- **The fourth-order identity of the two-sided twist in the plane of a triple** (their
`fourthResponse_plane_even`). The fourth response to the naive two-sided twist of `f A + h B`, added to that of
`f A − h B`, is six times the second response to the cross form of `f` and `h` at every corner, along
`[A, B]`. -/
theorem fourth_two_plane_even (Λ : Set (Site l × Axis)) [DecidablePred (· ∈ Λ)] (β : ℝ)
    (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsMulLeftInvariant]
    [haar.IsMulRightInvariant] (hA : A ∈ g.lieAlgebra) (hB : B ∈ g.lieAlgebra) {κ₁ κ₂ : ℝ}
    (hT : Triple A B κ₁ κ₂) (hf : ∀ e, e ∉ Λ → f e = 0) (hh : ∀ e, e ∉ Λ → h e = 0)
    (V : Configuration g l) :
    ∫ W, fourthObs2 (planeF A B f h) β W * Real.exp (-β * wilsonEnergy W) ∂pinnedLaw Λ haar V
        + ∫ W, fourthObs2 (planeF A B f (fun e => -h e)) β W * Real.exp (-β * wilsonEnergy W)
            ∂pinnedLaw Λ haar V
      = 6 * secondResp (br A B) β (pinnedLaw Λ haar V) (crossSp f h) := by
  have hh' : ∀ e, e ∉ Λ → (fun e => -h e) e = 0 := fun e he => by
    show -h e = 0
    rw [hh e he, neg_zero]
  have hc : crossSp f (fun e => -h e) = fun p i => (-1) * crossSp f h p i :=
    funext fun p => funext fun i => by
      rw [crossSp_neg]
      ring
  have hcq : (fun p i => crossSp f (fun e => -h e) p i * quadC κ₁ κ₂ f (fun e => -h e) p i)
      = fun p i => (-1) * (crossSp f h p i * quadC κ₁ κ₂ f h p i) :=
    funext fun p => funext fun i => by
      rw [crossSp_neg, quadC_neg]
      ring
  rw [fourth_two_plane A B f h Λ β haar hA hB hT hf hh V,
    fourth_two_plane A B f (fun e => -h e) Λ β haar hA hB hT hf hh' V,
    ← integral_add (integrable_two_plane A B f h Λ β haar hA hB hT V)
      (integrable_two_plane A B f (fun e => -h e) Λ β haar hA hB hT V)]
  unfold secondResp
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun W => ?_)
  show (3 * (-β * axE (br A B) (crossSp f h) 2 0 W + β ^ 2 * axE (br A B) (crossSp f h) 1 0 W ^ 2)
          + β * axE (br A B) (fun p i => crossSp f h p i * quadC κ₁ κ₂ f h p i) 1 0 W)
        * Real.exp (-β * wilsonEnergy W)
      + (3 * (-β * axE (br A B) (crossSp f (fun e => -h e)) 2 0 W
            + β ^ 2 * axE (br A B) (crossSp f (fun e => -h e)) 1 0 W ^ 2)
          + β * axE (br A B) (fun p i => crossSp f (fun e => -h e) p i
              * quadC κ₁ κ₂ f (fun e => -h e) p i) 1 0 W) * Real.exp (-β * wilsonEnergy W)
    = 6 * ((-β * axE (br A B) (crossSp f h) 2 0 W + β ^ 2 * axE (br A B) (crossSp f h) 1 0 W ^ 2)
        * Real.exp (-β * wilsonEnergy W))
  rw [hcq, hc, axE_one_smul (br A B) (-1) (crossSp f h) W,
    axE_two_smul (br A B) (-1) (crossSp f h) W,
    axE_one_smul (br A B) (-1) (fun p i => crossSp f h p i * quadC κ₁ κ₂ f h p i) W]
  ring

/-- The commutator form of `CommutatorBound.lean` is half the cross form. -/
lemma commSp_eq_smul : commSp f h = fun p i => (1 / 2) * crossSp f h p i :=
  funext fun p => funext fun i => by
    unfold commSp
    ring

/-- The same with the commutator form: twenty-four times its second response. -/
theorem fourth_two_plane_even_comm (Λ : Set (Site l × Axis)) [DecidablePred (· ∈ Λ)] (β : ℝ)
    (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsMulLeftInvariant]
    [haar.IsMulRightInvariant] (hA : A ∈ g.lieAlgebra) (hB : B ∈ g.lieAlgebra) {κ₁ κ₂ : ℝ}
    (hT : Triple A B κ₁ κ₂) (hf : ∀ e, e ∉ Λ → f e = 0) (hh : ∀ e, e ∉ Λ → h e = 0)
    (V : Configuration g l) :
    ∫ W, fourthObs2 (planeF A B f h) β W * Real.exp (-β * wilsonEnergy W) ∂pinnedLaw Λ haar V
        + ∫ W, fourthObs2 (planeF A B f (fun e => -h e)) β W * Real.exp (-β * wilsonEnergy W)
            ∂pinnedLaw Λ haar V
      = 24 * secondResp (br A B) β (pinnedLaw Λ haar V) (commSp f h) := by
  rw [fourth_two_plane_even A B f h Λ β haar hA hB hT hf hh V, commSp_eq_smul, secondResp_smul]
  ring

/-- **The even fourth response to a gradient twist in the plane of a triple is bounded below by the smaller of
the two products** (their `mixedResponse_diagonal` with `commutatorForm_bound`). For `β ≥ 0`, `[A, B]` in the
Lie algebra, `f` and `h` zero off the free links with `|f| ≤ F`, `|h| ≤ H`:

  `−(fourth response of (f, h) + of (f, −h))
      ≤ 24 β ‖[A, B]‖² · min(F² Σ_p (Σ_corners |dh|)², H² Σ_p (Σ_corners |df|)²) · Z`. -/
theorem fourth_two_plane_even_lower (Λ : Set (Site l × Axis)) [DecidablePred (· ∈ Λ)] {β : ℝ}
    (hβ : 0 ≤ β) (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsMulLeftInvariant]
    [haar.IsMulRightInvariant] (hA : A ∈ g.lieAlgebra) (hB : B ∈ g.lieAlgebra)
    (hC : br A B ∈ g.lieAlgebra) {κ₁ κ₂ : ℝ} (hT : Triple A B κ₁ κ₂) (hf : ∀ e, e ∉ Λ → f e = 0)
    (hh : ∀ e, e ∉ Λ → h e = 0) {F H : ℝ} (hF : ∀ e, |f e| ≤ F) (hH : ∀ e, |h e| ≤ H)
    (V : Configuration g l) :
    -(∫ W, fourthObs2 (planeF A B f h) β W * Real.exp (-β * wilsonEnergy W) ∂pinnedLaw Λ haar V
        + ∫ W, fourthObs2 (planeF A B f (fun e => -h e)) β W * Real.exp (-β * wilsonEnergy W)
            ∂pinnedLaw Λ haar V)
      ≤ 24 * (β * ‖br A B‖ ^ 2
          * min (F ^ 2 * speedSq (exactSp h h)) (H ^ 2 * speedSq (exactSp f f))
          * ∫ W, Real.exp (-β * wilsonEnergy W) ∂pinnedLaw Λ haar V) := by
  rw [fourth_two_plane_even_comm A B f h Λ β haar hA hB hT hf hh V, ← mul_neg]
  exact mul_le_mul_of_nonneg_left (comm_bound (br A B) f h Λ hβ haar hC hf hh hF hH V) (by norm_num)

end plane

end

end TwoSidedWard

end YangMills
