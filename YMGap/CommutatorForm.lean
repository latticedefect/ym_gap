import YMGap.TwoAxis

/-!
# The commutator form at the base corner: the wedge of two functions on the links (2026-11-17)

Tom, 2026-11-17: "Yes, reorganise it" (the mixed derivatives of `TwoAxis.lean`, into commutator forms).

## What the commutator form is here

In OpenAI's O(n) Lean the commutator form of two functions on the sites is half their cross form on the bonds,
`½ (f(x) g(y) − g(x) f(y))` (`crossForm`, `commutatorForm`): it is what the exact twist `exp(−P_x) exp(P_y)`
has beyond the naive gradient `exp(P_y − P_x)`. On the lattice law sites are links and bonds are plaquettes. The
exact twist of the links `exp(s f A) exp(t h B)` moves the trivial corner twist to one whose base corner is
`e^{−t h₄ B} e^{s (f₁ − f₄) A} e^{t h₁ B}` (`TwoAxis.move_two`), where `1 = (x, i)` and `4 = (x, j)` are the two
links that leave the base point `x` of the plaquette. The naive gradient twist has `e^{s (f₁ − f₄) A}` and
`e^{t (h₁ − h₄) B}` there, in a symmetric order. Moving `B` across `A` at the base corner leaves `[A, B]` there,
and what is left over, after the part that is itself exact, is

  the **wedge** `(f ∧ h)(x; i, j) = f(x,i) h(x,j) − f(x,j) h(x,i)`, times `[A, B]` at the base point, times `½`.

So the commutator form of two functions on the links is half their wedge at the base point of each plaquette.

## What is proved

* `T2_zero`, `plaqm_zero`: the words at zero twist, as traces of the plaquette with powers of `A` and `B` at
  their places. `I_one_one`, `I_one_zero`, `I_zero_one`: the first and mixed second derivatives written out.
* **`I11_shift`**: moving the second axis across the first at the base corner leaves the commutator there.
  **`I11_swap`**: exchanging the two axes leaves `[A, B]` at the base corner, the second corner and the fourth,
  with the speeds of the product `f h`. `I10_eq`, `I01_eq`: the first derivatives do not depend on the order.
* `symE`: the naive mixed second derivative of the energy (gradients of `f` along `A` and of `h` along `B` at the
  corners, the two axes entering symmetrically). `wedge`, `commBase`, `wedgeE`: the commutator form
  `Σ_p (f ∧ h)(p) · Re tr([A, B] · plaquette_p) / N`.
* **`ward_wedge`** (the commutator form at second order). Under the law of the pinned cell with the Wilson
  weight (`twoE_zero`):

    mean of [ naive mixed second derivative − β · (first derivative along `A`) · (first derivative along `B`) ]
      = ½ · mean of the commutator form.

  The left side is the mixed second response of the naive gradient twists; it would vanish if `A` and `B`
  commuted (`TwistCalculus.ward_axis`). The right side is the first response to `[A, B]` along `f ∧ h`.
* **`ward_commutator`**: the first Ward identity holds along `[A, B]`, for the one-axis twist with the product
  `f · h`: the mean of its first derivative vanishes. `[A, B]` is not assumed to be in the Lie algebra; the
  identity comes from the two orders of the two-axis twist.

## What is not here

* **Fourth order.** Their `mixedResponse_ward` is the fourth-order statement: a fourth response to gradients is a
  *second* response to commutator forms. Here the commutator form is identified and the identity is proved at
  second order, where the commutator enters through its first response. At fourth order, for a general Lie
  algebra, the brackets `[A, [A, B]]` and `[B, [A, B]]` enter as well (in theirs the three axes close under the
  bracket); that reorganisation of `TwoAxis.ward_two_axis` is not done. (2026-11-18: the fourth-order identity is
  proved in `FourthWard.lean`, by their route through the base corner and not from `ward_two_axis`: for a general
  twist of the links, and in the plane of two axes whose brackets close.)
* **The inequality** on commutator forms, hence the gain; a lower bound on the stiffness; the passage from a small
  stiffness to decorrelation and the doubling bound. `FamilyBlockStart` is not reduced. No door uses this file
  (since: by `dag/graph.jsonl` one of its lemmas, `Pf_real_zero`, is used by the door
  `StiffnessIteration.jointExistenceWithGap_of_iterationByGroup`).
-/

set_option autoImplicit false

noncomputable section

namespace YangMills

namespace CommutatorForm

open MeasureTheory TwistCalculus TwoAxis
open scoped Matrix.Norms.L2Operator

/-! ### 1. The word at zero twist -/

section word

variable {n : ℕ} (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (u v : Fin 4 → ℝ)
  (U : Fin 4 → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)

/-- The real part of the trace. -/
def tr6 (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) : ℝ := (M.trace).re

lemma tr6_sub (M N : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) : tr6 (M - N) = tr6 M - tr6 N := by
  unfold tr6
  rw [Matrix.trace_sub, Complex.sub_re]

lemma Pf_real_zero (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (w : ℝ) (a : ℕ) :
    Pf X w a ((0 : ℝ) : ℂ) = X ^ a := by
  unfold Pf
  simp

/-- **The two-axis word at zero twist**: the trace of the plaquette with the powers of `A` and `B` at their
places, read from the last `B`-place (the trace is cyclic). -/
lemma T2_zero (a0 a1 a2 a3 b0 b1 b2 b3 : ℕ) :
    T2 A B u v U a0 a1 a2 a3 b0 b1 b2 b3 0 0
      = tr6 (B ^ b3 * (A ^ a0 * (B ^ b0 * (U 0 * (A ^ a1 * (B ^ b1 * (U 1 * (A ^ a2 * (U 2
          * (B ^ b2 * (A ^ a3 * U 3))))))))))) := by
  have e : plaqM A u (Ut B v U b0 b1 b2 b3 0) a0 a1 a2 a3 ((0 : ℝ) : ℂ)
      = (A ^ a0 * (B ^ b0 * (U 0 * (A ^ a1 * (B ^ b1 * (U 1 * (A ^ a2 * (U 2
          * (B ^ b2 * (A ^ a3 * U 3)))))))))) * B ^ b3 := by
    show Pf A (u 0) a0 ((0 : ℝ) : ℂ) * (Pf B (v 0) b0 ((0 : ℝ) : ℂ) * U 0)
        * Pf A (u 1) a1 ((0 : ℝ) : ℂ) * (Pf B (v 1) b1 ((0 : ℝ) : ℂ) * U 1)
        * Pf A (u 2) a2 ((0 : ℝ) : ℂ) * (U 2 * Pf B (v 2) b2 ((0 : ℝ) : ℂ))
        * Pf A (u 3) a3 ((0 : ℝ) : ℂ) * (U 3 * Pf B (v 3) b3 ((0 : ℝ) : ℂ)) = _
    simp only [Pf_real_zero, mul_assoc]
  unfold T2 plaqm plaqT tr6
  rw [e, Matrix.trace_mul_comm]

/-- The mixed second derivative, written out. -/
lemma I_one_one (s t : ℝ) :
    I A B u v U 1 1 0 0 0 0 0 0 0 0 s t
      = u 0 * (v 0 * T2 A B u v U 1 0 0 0 1 0 0 0 s t + v 1 * T2 A B u v U 1 0 0 0 0 1 0 0 s t + v 2 * T2 A B u v U 1 0 0 0 0 0 1 0 s t + v 3 * T2 A B u v U 1 0 0 0 0 0 0 1 s t)
        + u 1 * (v 0 * T2 A B u v U 0 1 0 0 1 0 0 0 s t + v 1 * T2 A B u v U 0 1 0 0 0 1 0 0 s t + v 2 * T2 A B u v U 0 1 0 0 0 0 1 0 s t + v 3 * T2 A B u v U 0 1 0 0 0 0 0 1 s t)
        + u 2 * (v 0 * T2 A B u v U 0 0 1 0 1 0 0 0 s t + v 1 * T2 A B u v U 0 0 1 0 0 1 0 0 s t + v 2 * T2 A B u v U 0 0 1 0 0 0 1 0 s t + v 3 * T2 A B u v U 0 0 1 0 0 0 0 1 s t)
        + u 3 * (v 0 * T2 A B u v U 0 0 0 1 1 0 0 0 s t + v 1 * T2 A B u v U 0 0 0 1 0 1 0 0 s t + v 2 * T2 A B u v U 0 0 0 1 0 0 1 0 s t + v 3 * T2 A B u v U 0 0 0 1 0 0 0 1 s t) := rfl

lemma I_one_zero (s t : ℝ) :
    I A B u v U 1 0 0 0 0 0 0 0 0 0 s t
      = u 0 * T2 A B u v U 1 0 0 0 0 0 0 0 s t + u 1 * T2 A B u v U 0 1 0 0 0 0 0 0 s t + u 2 * T2 A B u v U 0 0 1 0 0 0 0 0 s t + u 3 * T2 A B u v U 0 0 0 1 0 0 0 0 s t := rfl

lemma I_zero_one (s t : ℝ) :
    I A B u v U 0 1 0 0 0 0 0 0 0 0 s t
      = v 0 * T2 A B u v U 0 0 0 0 1 0 0 0 s t + v 1 * T2 A B u v U 0 0 0 0 0 1 0 0 s t + v 2 * T2 A B u v U 0 0 0 0 0 0 1 0 s t + v 3 * T2 A B u v U 0 0 0 0 0 0 0 1 s t := rfl

/-- **Moving the second axis across the first at the base corner leaves the commutator there.** Two families of
speeds of the second axis that agree away from the base corner and have the same total there: the mixed second
derivatives at zero twist differ by the speed of the first axis at the base corner, times the speed moved across,
times the trace of the plaquette with `[A, B]` at its base point. -/
theorem I11_shift (v' : Fin 4 → ℝ) (h1 : v 1 = v' 1) (h2 : v 2 = v' 2) (h03 : v 0 + v 3 = v' 0 + v' 3) :
    I A B u v U 1 1 0 0 0 0 0 0 0 0 0 0 - I A B u v' U 1 1 0 0 0 0 0 0 0 0 0 0
      = u 0 * (v 0 - v' 0) * tr6 ((A * B - B * A) * (U 0 * (U 1 * (U 2 * U 3)))) := by
  have h3 : v 3 = v' 0 + v' 3 - v 0 := by linarith
  rw [I_one_one, I_one_one]
  simp only [T2_zero, pow_zero, pow_one, one_mul, tr6_sub, Matrix.sub_mul, mul_assoc]
  rw [h1, h2, h3]
  ring

/-- **The first derivative along the first axis does not depend on the order of the two axes**: read in the
word with the axes exchanged, where it is the derivative along the second. -/
lemma I10_eq (w z w' z' : Fin 4 → ℝ) (h0 : w 0 = z' 0 + z' 3) (h1 : w 1 = z' 1) (h2 : w 2 = 0)
    (h3 : w 3 = z' 2) :
    I A B w z U 1 0 0 0 0 0 0 0 0 0 0 0 = I B A w' z' U 0 1 0 0 0 0 0 0 0 0 0 0 := by
  rw [I_one_zero, I_zero_one]
  simp only [T2_zero, pow_zero, pow_one, one_mul]
  rw [h0, h1, h2, h3]
  ring

lemma I01_eq (w z w' z' : Fin 4 → ℝ) (h0 : w' 0 = z 0 + z 3) (h1 : w' 1 = z 1) (h2 : w' 2 = 0)
    (h3 : w' 3 = z 2) :
    I A B w z U 0 1 0 0 0 0 0 0 0 0 0 0 = I B A w' z' U 1 0 0 0 0 0 0 0 0 0 0 0 := by
  rw [I_zero_one, I_one_zero]
  simp only [T2_zero, pow_zero, pow_one, one_mul]
  rw [h0, h1, h2, h3]
  ring

/-- The one-axis word at zero twist. -/
lemma plaqm_zero (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (w : Fin 4 → ℝ) (a b c d : ℕ) :
    plaqm X w U a b c d 0
      = tr6 (X ^ a * (U 0 * (X ^ b * (U 1 * (X ^ c * (U 2 * (X ^ d * U 3))))))) := by
  unfold plaqm plaqT tr6
  have e : plaqM X w U a b c d ((0 : ℝ) : ℂ)
      = X ^ a * (U 0 * (X ^ b * (U 1 * (X ^ c * (U 2 * (X ^ d * U 3)))))) := by
    show Pf X (w 0) a ((0 : ℝ) : ℂ) * U 0 * Pf X (w 1) b ((0 : ℝ) : ℂ) * U 1
        * Pf X (w 2) c ((0 : ℝ) : ℂ) * U 2 * Pf X (w 3) d ((0 : ℝ) : ℂ) * U 3 = _
    simp only [Pf_real_zero, mul_assoc]
  rw [e]

lemma iter_one (w : Fin 4 → ℝ) (m : ℕ → ℕ → ℕ → ℕ → ℝ → ℝ) (t : ℝ) :
    iter w m 1 0 0 0 0 t = w 0 * m 1 0 0 0 t + w 1 * m 0 1 0 0 t + w 2 * m 0 0 1 0 t + w 3 * m 0 0 0 1 t :=
  rfl

/-- **Exchanging the two axes leaves the commutator at each corner.** With the speeds of the two exact orders
(`A` then `B` on each link, and `B` then `A`), the mixed second derivatives at zero twist differ by the plaquette
with `[A, B]` at the base corner, at the second corner and at the fourth, with the speeds of the product of the
two functions. -/
theorem I11_swap (f1 f2 f3 f4 h1 h2 h3 h4 : ℝ) (w z w' z' : Fin 4 → ℝ)
    (hw0 : w 0 = f1 - f4) (hw1 : w 1 = f2) (hw2 : w 2 = 0) (hw3 : w 3 = -f3)
    (hz0 : z 0 = h1) (hz1 : z 1 = h2) (hz2 : z 2 = -h3) (hz3 : z 3 = -h4)
    (hw0' : w' 0 = h1 - h4) (hw1' : w' 1 = h2) (hw2' : w' 2 = 0) (hw3' : w' 3 = -h3)
    (hz0' : z' 0 = f1) (hz1' : z' 1 = f2) (hz2' : z' 2 = -f3) (hz3' : z' 3 = -f4) :
    I A B w z U 1 1 0 0 0 0 0 0 0 0 0 0 - I B A w' z' U 1 1 0 0 0 0 0 0 0 0 0 0
      = (f1 * h1 - f4 * h4) * tr6 ((A * B - B * A) * (U 0 * (U 1 * (U 2 * U 3))))
        + f2 * h2 * tr6 (U 0 * ((A * B - B * A) * (U 1 * (U 2 * U 3))))
        - f3 * h3 * tr6 (U 0 * (U 1 * (U 2 * ((A * B - B * A) * U 3)))) := by
  rw [I_one_one, I_one_one]
  simp only [T2_zero, pow_zero, pow_one, one_mul, tr6_sub, Matrix.sub_mul, Matrix.mul_sub, mul_assoc]
  rw [hw0, hw1, hw2, hw3, hz0, hz1, hz2, hz3, hw0', hw1', hw2', hw3', hz0', hz1', hz2', hz3']
  ring

lemma I00_eq (w z w' z' : Fin 4 → ℝ) :
    I A B w z U 0 0 0 0 0 0 0 0 0 0 0 0 = I B A w' z' U 0 0 0 0 0 0 0 0 0 0 0 0 := by
  show T2 A B w z U 0 0 0 0 0 0 0 0 0 0 = T2 B A w' z' U 0 0 0 0 0 0 0 0 0 0
  rw [T2_zero, T2_zero]
  simp only [pow_zero, one_mul]

end word

/-! ### 2. On the pinned cell: the naive mixed derivative, the wedge, and the identity -/

section cell

open CornerTwist PinnedStiffness

variable {g : GaugeGroup} {l : ℕ+}
variable (A B : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) (f h : Site l × Axis → ℝ)

/-- The speeds of the second axis for the **naive** twist: at the base corner the gradient `h₁ − h₄`, half before
and half after the first axis, so that the two axes enter symmetrically there. -/
def speedsS (h : Site l × Axis → ℝ) (x : Site l) (i j : Axis) : Fin 4 → ℝ :=
  ![(h (x, i) - h (x, j)) / 2, h (x + Pi.single i 1, j), -h (x + Pi.single j 1, i),
    (h (x, i) - h (x, j)) / 2]

/-- The mixed second derivative, at zero twist, of the plaquette with the naive corner twists. -/
def plaqN (W : Configuration g l) (p : Site l × Directions) : ℝ :=
  I A B (speeds f p.1 p.2.val.1 p.2.val.2) (speedsS h p.1 p.2.val.1 p.2.val.2)
    (mats W p.1 p.2.val.1 p.2.val.2) 1 1 0 0 0 0 0 0 0 0 0 0

/-- **The naive mixed second derivative of the energy**: gradients of `f` along `A` and of `h` along `B` at the
corners, the two axes entering symmetrically (the mean of the two orders of the word). -/
def symE (W : Configuration g l) : ℝ :=
  -∑ p : Site l × Directions,
    (plaqN A B f h W p + plaqN B A h f W p) / 2 / ((g.n + 1 : ℕ) : ℝ)

/-- **The wedge of two functions on the links** at the base point of a plaquette:
`f(x,i) h(x,j) − f(x,j) h(x,i)`. -/
def wedge (f h : Site l × Axis → ℝ) (p : Site l × Directions) : ℝ :=
  f (p.1, p.2.val.1) * h (p.1, p.2.val.2) - f (p.1, p.2.val.2) * h (p.1, p.2.val.1)

/-- The real trace of the plaquette with the commutator `[A, B]` at its base point. -/
def commBase (W : Configuration g l) (p : Site l × Directions) : ℝ :=
  tr6 ((A * B - B * A) * (mats W p.1 p.2.val.1 p.2.val.2 0 * (mats W p.1 p.2.val.1 p.2.val.2 1
    * (mats W p.1 p.2.val.1 p.2.val.2 2 * mats W p.1 p.2.val.1 p.2.val.2 3))))

/-- **The commutator form**: the wedge of `f` and `h` times the commutator at the base point, summed over the
plaquettes. -/
def wedgeE (W : Configuration g l) : ℝ :=
  ∑ p : Site l × Directions, wedge f h p * commBase A B W p / ((g.n + 1 : ℕ) : ℝ)

lemma commBase_swap (W : Configuration g l) (p : Site l × Directions) :
    commBase B A W p = -commBase A B W p := by
  unfold commBase tr6
  rw [show B * A - A * B = -(A * B - B * A) from (neg_sub _ _).symm, neg_mul, Matrix.trace_neg,
    Complex.neg_re]

/-- **At one plaquette**: the two exact orders together are the two naive orders together plus the wedge times
the commutator at the base point. -/
lemma plaq_wedge (W : Configuration g l) (p : Site l × Directions) :
    plaqI A B f h 1 1 0 0 W p + plaqI B A h f 1 1 0 0 W p
      = plaqN A B f h W p + plaqN B A h f W p + wedge f h p * commBase A B W p := by
  have e1 : plaqI A B f h 1 1 0 0 W p - plaqN A B f h W p
      = (f (p.1, p.2.val.1) - f (p.1, p.2.val.2))
        * (h (p.1, p.2.val.1) - (h (p.1, p.2.val.1) - h (p.1, p.2.val.2)) / 2) * commBase A B W p :=
    I11_shift A B (speeds f p.1 p.2.val.1 p.2.val.2) (speedsB h p.1 p.2.val.1 p.2.val.2)
      (mats W p.1 p.2.val.1 p.2.val.2) (speedsS h p.1 p.2.val.1 p.2.val.2) rfl rfl (by
        show h (p.1, p.2.val.1) + -h (p.1, p.2.val.2)
          = (h (p.1, p.2.val.1) - h (p.1, p.2.val.2)) / 2 + (h (p.1, p.2.val.1) - h (p.1, p.2.val.2)) / 2
        ring)
  have e2 : plaqI B A h f 1 1 0 0 W p - plaqN B A h f W p
      = (h (p.1, p.2.val.1) - h (p.1, p.2.val.2))
        * (f (p.1, p.2.val.1) - (f (p.1, p.2.val.1) - f (p.1, p.2.val.2)) / 2) * commBase B A W p :=
    I11_shift B A (speeds h p.1 p.2.val.1 p.2.val.2) (speedsB f p.1 p.2.val.1 p.2.val.2)
      (mats W p.1 p.2.val.1 p.2.val.2) (speedsS f p.1 p.2.val.1 p.2.val.2) rfl rfl (by
        show f (p.1, p.2.val.1) + -f (p.1, p.2.val.2)
          = (f (p.1, p.2.val.1) - f (p.1, p.2.val.2)) / 2 + (f (p.1, p.2.val.1) - f (p.1, p.2.val.2)) / 2
        ring)
  rw [commBase_swap] at e2
  unfold wedge
  linear_combination e1 + e2

lemma twoE_sum (W : Configuration g l) :
    twoE A B f h 1 1 0 0 W + twoE B A h f 1 1 0 0 W = 2 * symE A B f h W - wedgeE A B f h W := by
  have hp : ∀ p : Site l × Directions,
      plaqI A B f h 1 1 0 0 W p / ((g.n + 1 : ℕ) : ℝ) + plaqI B A h f 1 1 0 0 W p / ((g.n + 1 : ℕ) : ℝ)
        = 2 * ((plaqN A B f h W p + plaqN B A h f W p) / 2 / ((g.n + 1 : ℕ) : ℝ))
          + wedge f h p * commBase A B W p / ((g.n + 1 : ℕ) : ℝ) := by
    intro p
    rw [← add_div, plaq_wedge A B f h W p]
    ring
  unfold twoE symE wedgeE
  rw [if_neg (by norm_num), zero_sub, zero_sub, ← neg_add,
    ← Finset.sum_add_distrib, Finset.sum_congr rfl (fun p _ => hp p), Finset.sum_add_distrib,
    ← Finset.mul_sum]
  ring

lemma twoE_10 (W : Configuration g l) :
    twoE B A h f 0 1 0 0 W = twoE A B f h 1 0 0 0 W := by
  have hp : ∀ p : Site l × Directions, plaqI B A h f 0 1 0 0 W p = plaqI A B f h 1 0 0 0 W p :=
    fun p => (I10_eq A B (mats W p.1 p.2.val.1 p.2.val.2) (speeds f p.1 p.2.val.1 p.2.val.2)
      (speedsB h p.1 p.2.val.1 p.2.val.2) (speeds h p.1 p.2.val.1 p.2.val.2)
      (speedsB f p.1 p.2.val.1 p.2.val.2) (by
        show f (p.1, p.2.val.1) - f (p.1, p.2.val.2) = f (p.1, p.2.val.1) + -f (p.1, p.2.val.2)
        ring) rfl rfl rfl).symm
  unfold twoE
  rw [if_neg (by norm_num), if_neg (by norm_num)]
  simp only [hp]

lemma twoE_01 (W : Configuration g l) :
    twoE B A h f 1 0 0 0 W = twoE A B f h 0 1 0 0 W := by
  have hp : ∀ p : Site l × Directions, plaqI B A h f 1 0 0 0 W p = plaqI A B f h 0 1 0 0 W p :=
    fun p => (I01_eq A B (mats W p.1 p.2.val.1 p.2.val.2) (speeds f p.1 p.2.val.1 p.2.val.2)
      (speedsB h p.1 p.2.val.1 p.2.val.2) (speeds h p.1 p.2.val.1 p.2.val.2)
      (speedsB f p.1 p.2.val.1 p.2.val.2) (by
        show h (p.1, p.2.val.1) - h (p.1, p.2.val.2) = h (p.1, p.2.val.1) + -h (p.1, p.2.val.2)
        ring) rfl rfl rfl).symm
  unfold twoE
  rw [if_neg (by norm_num), if_neg (by norm_num)]
  simp only [hp]

lemma twoE_00 (W : Configuration g l) :
    twoE B A h f 0 0 0 0 W = twoE A B f h 0 0 0 0 W := by
  have hp : ∀ p : Site l × Directions, plaqI B A h f 0 0 0 0 W p = plaqI A B f h 0 0 0 0 W p :=
    fun p => I00_eq B A (mats W p.1 p.2.val.1 p.2.val.2) _ _ _ _
  unfold twoE
  simp only [hp]

/-- The integrand of the mixed second-order identity is integrable. -/
lemma integrable_mixed (Λ : Set (Site l × Axis)) [DecidablePred (· ∈ Λ)] (haar : Measure g.image)
    [IsProbabilityMeasure haar] (hA : A ∈ g.lieAlgebra) (hB : B ∈ g.lieAlgebra) (V : Configuration g l)
    (β : ℝ) :
    Integrable (fun W => (twoE A B f h 1 1 0 0 W - β * (twoE A B f h 1 0 0 0 W * twoE A B f h 0 1 0 0 W))
      * Real.exp (-β * twoE A B f h 0 0 0 0 W)) (pinnedLaw Λ haar V) := by
  obtain ⟨C, hC⟩ := exists_bound_cont (k := 4)
    (fun x => (x 0 - β * (x 1 * x 2)) * Real.exp (-β * x 3)) (by fun_prop) (twoBound A B f h)
  have hc : Continuous fun W : Configuration g l =>
      (twoE A B f h 1 1 0 0 W - β * (twoE A B f h 1 0 0 0 W * twoE A B f h 0 1 0 0 W))
        * Real.exp (-β * twoE A B f h 0 0 0 0 W) :=
    ((continuous_twoE A B f h 1 1 0 0).sub (continuous_const.mul
      ((continuous_twoE A B f h 1 0 0 0).mul (continuous_twoE A B f h 0 1 0 0)))).mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_twoE A B f h 0 0 0 0)))
  refine Integrable.of_bound hc.aestronglyMeasurable C (ae_of_all _ fun W => ?_)
  rw [Real.norm_eq_abs]
  exact hC ![twoE A B f h 1 1 0 0 W, twoE A B f h 1 0 0 0 W, twoE A B f h 0 1 0 0 W,
    twoE A B f h 0 0 0 0 W] (fun i => by
      fin_cases i <;> exact abs_twoE_le A B f h hA hB (by norm_num) (by norm_num) 0 0 W)

/-- **The commutator form at second order.** For `A`, `B` in the Lie algebra, `f`, `h` functions on the links
that vanish off the free links, `β ≠ 0`, and a measure on the group invariant on both sides: under the law of the
pinned cell with weight `exp(−β · energy)`,

  mean of [ naive mixed second derivative − β · (first derivative along `A`) · (first derivative along `B`) ]
    = half the mean of the commutator form `Σ_p (f ∧ h)(p) · Re tr([A, B] · plaquette_p) / N`.

The left side is the mixed second response of the naive gradient twists, which would vanish if the two axes
commuted; the right side is the first response to the commutator along the wedge of the two functions. -/
theorem ward_wedge (Λ : Set (Site l × Axis)) [DecidablePred (· ∈ Λ)] {β : ℝ} (hβ : β ≠ 0)
    (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsMulLeftInvariant]
    [haar.IsMulRightInvariant] (hA : A ∈ g.lieAlgebra) (hB : B ∈ g.lieAlgebra)
    (hf : ∀ e, e ∉ Λ → f e = 0) (hh : ∀ e, e ∉ Λ → h e = 0) (V : Configuration g l) :
    ∫ W, (symE A B f h W - β * (twoE A B f h 1 0 0 0 W * twoE A B f h 0 1 0 0 W)
        - wedgeE A B f h W / 2) * Real.exp (-β * twoE A B f h 0 0 0 0 W) ∂pinnedLaw Λ haar V = 0 := by
  have h1 := (ward_two_axis A B f h Λ hβ haar hA hB hf hh V).1
  have h2 := (ward_two_axis B A h f Λ hβ haar hB hA hh hf V).1
  have e : (fun W => (symE A B f h W - β * (twoE A B f h 1 0 0 0 W * twoE A B f h 0 1 0 0 W)
        - wedgeE A B f h W / 2) * Real.exp (-β * twoE A B f h 0 0 0 0 W))
      = fun W => (1 / 2 : ℝ) * ((twoE A B f h 1 1 0 0 W
            - β * (twoE A B f h 1 0 0 0 W * twoE A B f h 0 1 0 0 W))
            * Real.exp (-β * twoE A B f h 0 0 0 0 W))
          + (1 / 2 : ℝ) * ((twoE B A h f 1 1 0 0 W
            - β * (twoE B A h f 1 0 0 0 W * twoE B A h f 0 1 0 0 W))
            * Real.exp (-β * twoE B A h f 0 0 0 0 W)) := by
    funext W
    have hs := twoE_sum A B f h W
    rw [twoE_01 A B f h W, twoE_10 A B f h W, twoE_00 A B f h W]
    linear_combination (-(1 / 2 : ℝ) * Real.exp (-β * twoE A B f h 0 0 0 0 W)) * hs
  rw [e, integral_add ((integrable_mixed A B f h Λ haar hA hB V β).const_mul _)
    ((integrable_mixed B A h f Λ haar hB hA V β).const_mul _), integral_const_mul, integral_const_mul,
    h1, h2]
  ring

/-- **At one plaquette**: the two exact orders differ by the first derivative, along `[A, B]`, of the one-axis
twist with the product of the two functions. -/
lemma plaq_comm (W : Configuration g l) (p : Site l × Directions) :
    plaqI A B f h 1 1 0 0 W p - plaqI B A h f 1 1 0 0 W p
      = plaqIter (A * B - B * A) (fun e => f e * h e) 1 0 W p := by
  have e1 := I11_swap A B (mats W p.1 p.2.val.1 p.2.val.2)
    (f (p.1, p.2.val.1)) (f (p.1 + Pi.single p.2.val.1 1, p.2.val.2))
    (f (p.1 + Pi.single p.2.val.2 1, p.2.val.1)) (f (p.1, p.2.val.2))
    (h (p.1, p.2.val.1)) (h (p.1 + Pi.single p.2.val.1 1, p.2.val.2))
    (h (p.1 + Pi.single p.2.val.2 1, p.2.val.1)) (h (p.1, p.2.val.2))
    (speeds f p.1 p.2.val.1 p.2.val.2) (speedsB h p.1 p.2.val.1 p.2.val.2)
    (speeds h p.1 p.2.val.1 p.2.val.2) (speedsB f p.1 p.2.val.1 p.2.val.2)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have e2 : plaqIter (A * B - B * A) (fun e => f e * h e) 1 0 W p
      = (f (p.1, p.2.val.1) * h (p.1, p.2.val.1) - f (p.1, p.2.val.2) * h (p.1, p.2.val.2))
          * tr6 ((A * B - B * A) * (mats W p.1 p.2.val.1 p.2.val.2 0 * (mats W p.1 p.2.val.1 p.2.val.2 1
            * (mats W p.1 p.2.val.1 p.2.val.2 2 * mats W p.1 p.2.val.1 p.2.val.2 3))))
        + f (p.1 + Pi.single p.2.val.1 1, p.2.val.2) * h (p.1 + Pi.single p.2.val.1 1, p.2.val.2)
          * tr6 (mats W p.1 p.2.val.1 p.2.val.2 0 * ((A * B - B * A) * (mats W p.1 p.2.val.1 p.2.val.2 1
            * (mats W p.1 p.2.val.1 p.2.val.2 2 * mats W p.1 p.2.val.1 p.2.val.2 3))))
        - f (p.1 + Pi.single p.2.val.2 1, p.2.val.1) * h (p.1 + Pi.single p.2.val.2 1, p.2.val.1)
          * tr6 (mats W p.1 p.2.val.1 p.2.val.2 0 * (mats W p.1 p.2.val.1 p.2.val.2 1
            * (mats W p.1 p.2.val.1 p.2.val.2 2 * ((A * B - B * A) * mats W p.1 p.2.val.1 p.2.val.2 3)))) := by
    unfold plaqIter
    rw [iter_one]
    simp only [plaqm_zero, pow_zero, pow_one, one_mul]
    show (f (p.1, p.2.val.1) * h (p.1, p.2.val.1) - f (p.1, p.2.val.2) * h (p.1, p.2.val.2)) * _
        + f (p.1 + Pi.single p.2.val.1 1, p.2.val.2) * h (p.1 + Pi.single p.2.val.1 1, p.2.val.2) * _
        + 0 * _
        + -(f (p.1 + Pi.single p.2.val.2 1, p.2.val.1) * h (p.1 + Pi.single p.2.val.2 1, p.2.val.1)) * _
      = _
    ring
  rw [e2]
  exact e1

lemma twoE_diff (W : Configuration g l) :
    twoE A B f h 1 1 0 0 W - twoE B A h f 1 1 0 0 W
      = axisE (A * B - B * A) (fun e => f e * h e) 1 0 W := by
  have hp : ∀ p : Site l × Directions,
      plaqI A B f h 1 1 0 0 W p / ((g.n + 1 : ℕ) : ℝ) - plaqI B A h f 1 1 0 0 W p / ((g.n + 1 : ℕ) : ℝ)
        = plaqIter (A * B - B * A) (fun e => f e * h e) 1 0 W p / ((g.n + 1 : ℕ) : ℝ) := by
    intro p
    rw [← sub_div, plaq_comm A B f h W p]
  unfold twoE axisE
  rw [if_neg (by norm_num), zero_sub, zero_sub, ← Finset.sum_congr rfl (fun p _ => hp p),
    Finset.sum_sub_distrib]
  ring

/-- At zero twist the energy is the Wilson energy. -/
lemma twoE_zero (W : Configuration g l) : twoE A B f h 0 0 0 0 W = wilsonEnergy W := by
  have hp : ∀ p : Site l × Directions, plaqI A B f h 0 0 0 0 W p
      = ((plaquette W p.1 p.2.val.1 p.2.val.2).val.val.trace).re := by
    intro p
    show T2 A B _ _ (mats W p.1 p.2.val.1 p.2.val.2) 0 0 0 0 0 0 0 0 0 0 = _
    rw [T2_zero]
    simp only [pow_zero, one_mul]
    rfl
  unfold twoE wilsonEnergy
  rw [if_pos ⟨rfl, rfl⟩, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one]
  simp only [hp]

/-- **The first Ward identity holds along the commutator.** For `A`, `B` in the Lie algebra and `f`, `h`
vanishing off the free links: the mean of the first derivative of the energy along `[A, B]`, for the one-axis
twist with the product `f · h`, vanishes. `[A, B]` is not assumed to be in the Lie algebra: the identity comes
from the two orders of the two-axis twist. -/
theorem ward_commutator (Λ : Set (Site l × Axis)) [DecidablePred (· ∈ Λ)] {β : ℝ} (hβ : β ≠ 0)
    (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsMulLeftInvariant]
    [haar.IsMulRightInvariant] (hA : A ∈ g.lieAlgebra) (hB : B ∈ g.lieAlgebra)
    (hf : ∀ e, e ∉ Λ → f e = 0) (hh : ∀ e, e ∉ Λ → h e = 0) (V : Configuration g l) :
    ∫ W, axisE (A * B - B * A) (fun e => f e * h e) 1 0 W * Real.exp (-β * wilsonEnergy W)
      ∂pinnedLaw Λ haar V = 0 := by
  have h1 := (ward_two_axis A B f h Λ hβ haar hA hB hf hh V).1
  have h2 := (ward_two_axis B A h f Λ hβ haar hB hA hh hf V).1
  have e : (fun W => axisE (A * B - B * A) (fun e => f e * h e) 1 0 W * Real.exp (-β * wilsonEnergy W))
      = fun W => (twoE A B f h 1 1 0 0 W - β * (twoE A B f h 1 0 0 0 W * twoE A B f h 0 1 0 0 W))
            * Real.exp (-β * twoE A B f h 0 0 0 0 W)
          - (twoE B A h f 1 1 0 0 W - β * (twoE B A h f 1 0 0 0 W * twoE B A h f 0 1 0 0 W))
            * Real.exp (-β * twoE B A h f 0 0 0 0 W) := by
    funext W
    rw [twoE_01 A B f h W, twoE_10 A B f h W, twoE_00 A B f h W, ← twoE_diff A B f h W,
      twoE_zero A B f h W]
    ring
  rw [e, integral_sub (integrable_mixed A B f h Λ haar hA hB V β)
    (integrable_mixed B A h f Λ haar hB hA V β), h1, h2, sub_zero]

end cell

end CommutatorForm

end YangMills
