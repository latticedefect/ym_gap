import YMGap.CommutatorForm

/-!
# The fourth-order identity of a twist of the links, and the plane of an su(2) triple (2026-11-18)

Tom, 2026-11-18: "Yes, su(2) triple" (the fourth-order identity that `CommutatorForm.lean` left open, for two
axes whose brackets close).

## Their route, and the same route here

In `openai-math/lean/OAI/Probability/ClassicalON/` the fourth-order statement is reached in three steps.

* `fourth_noncommuting_identity`, `fourthResponse_gauge` (`FiniteVolume.lean`): for a function `F` on the sites
  with values in the Lie algebra, the fourth response to the naive gradient twist `exp(t (F_y − F_x))` of the
  bonds is the mean of `E₄ + 3 E₂²`, where `E_k` is the `k`-th derivative at `0` of the energy of the bond twist
  `exp(t F_x) exp(t (F_y − F_x)) exp(−t F_y)`. That twist is the gauge image of the naive one; it is `1` to first
  order and `[F_x, F_y]` at second order.
* `gaugeJet_plane_four_even`: for `F = f A + g B` in the plane of two rotation axes, the fourth derivative of that
  word, added to the one for `(f, −g)`, is `6 (f_x g_y − g_x f_y)² C²`, `C = [A, B]`. It is checked on the
  3 × 3 matrices entry by entry.
* `fourthResponse_plane_even` (`RotationWork.lean`): the two together. The fourth response of the plane twist
  plus that of `(f, −g)` is six times the second response along `C` of the cross form.

On the lattice law sites are links and bonds are plaquettes (`CornerTwist.lean`). A function `F` on the links
with values in the Lie algebra gives the link twist `exp(t F)`. The naive gradient twist of a plaquette has
`exp(t (F₁ − F₄))` at the base corner, `exp(t F₂)` at the second and `exp(−t F₃)` at the fourth, where `1, 4`
are the two links that leave the base point and `2, 3` the two that reach the far corner. Moving it by the link
twist `exp(−t F)` (`CornerTwist.cornerZ_free`) leaves one twist, at the base corner:

  `exp(t F₄) exp(t (F₁ − F₄)) exp(−t F₁)`,

the same word as theirs with `F₄` for the left site and `F₁` for the right. The other corners are untwisted.

## What is proved

* `Gint_eq_of_eq` (section 1): two families of energies with the same partition function at every value of the
  parameter have the same first four derivatives of it, each written as an integral (`hasDerivAt_Gint`).
* `wordM`, `wordm`, `hasDerivAt_wordm` (section 2): a word with its own axis at each of four places, and its
  derivatives of every order through `TwistCalculus.iter`. `iter_base`: when only three adjacent places carry an
  axis, the `k`-th derivative at `0` is the trace of the moment `tm` against what follows them.
* `tm_one`, `tm_two`, **`tm_four`** (section 3, in any ring): the moments of `e^{tP} e^{t(Q−P)} e^{−tQ}` are

    `0`,   `[P, Q]`,   `3 [P, Q]² + [P, [P, [P, Q]]] + [P, [Q, [P, Q]]] + [Q, [Q, [P, Q]]]`.

* **`tm_four_plane`**: for `A`, `B` with `[A, [A, B]] = −κ₁ B` and `[B, [A, B]] = κ₂ A` (`Triple`; an su(2)
  triple has `κ₁ = κ₂`), and `P = x A + y B`, `Q = x' A + y' B`, every nested bracket is a multiple of
  `C = [A, B]`, and the fourth moment is

    `3 c² C² − c (κ₁ (x² + x x' + x'²) + κ₂ (y² + y y' + y'²)) C`,   `c = x y' − y x'`.

  It holds in every representation: it is read off `tm_four`, not checked on matrices of one size.
  `su2_triple`: the generators `−(i/2) σ₁`, `−(i/2) σ₂` of su(2) are a triple with `κ₁ = κ₂ = 1`.
* **`fourth_noncommuting`** (section 4; the counterpart of their `fourthResponse_gauge`). For `F` on the links
  with values in the Lie algebra, zero off the free links, under the law of the pinned cell: the mean of the
  fourth derivative of the weight along the naive gradient twist (`fourthObs`) is the mean of

    `β · Σ_p Re tr(J₄(F₄, F₁) · plaquette_p) / N + 3 β² (Σ_p Re tr([F₄, F₁] · plaquette_p) / N)²`.

* **`fourth_axis`** (their `fourthResponse_axisGradient`): along one axis the fourth response vanishes.
* **`fourth_plane`**: in the plane of a triple, with `w = f ∧ h` the wedge of `CommutatorForm.lean`,

    fourth response = mean of `3 β · wedgeE2 + β · oddE + 3 β² · wedgeE²`,

  where `wedgeE = Σ_p w_p Re tr(C · plaquette_p) / N` is the commutator form, `wedgeE2` has `w_p²` and `C²`,
  and `oddE` has `w_p` times a quadratic form in `f`, `h` on the two links at the base point.
* **`fourth_plane_even`** (their `fourthResponse_plane_even`): the term `oddE` is odd in `h`, so

    fourth response of `(f, h)` + fourth response of `(f, −h)` = 6 · mean of `β · wedgeE2 + β² · wedgeE²`.

  The right side is six times the second derivative, at no twist, of the weight twisted by `exp(r w_p C)` at the
  base corner of every plaquette: the second response to the commutator form.
* `naive_response_deriv`, `naive_response_zero`: `fourthObs` is what its name says. The integrals `Gint` of the
  naive family are the successive derivatives of the partition function of the naive corner twist `cornersN`.

## What is not here

* **The symmetric mixed response.** Their `mixedResponse` is the coefficient of `s² t²` in the response to
  `exp(s u A + t v B)`, written as a polynomial in symmetrised products, and `mixedResponse_diagonal` is
  `fourthResponse_plane_even` minus the two one-axis responses (`fourthObservable_even`, an identity of
  polynomials). Here the two one-axis responses vanish (`fourth_axis`), so the left side of `fourth_plane_even`
  is twelve times that coefficient; the coefficient is not written as a separate observable, and the
  polarisation in four functions (`mixedResponse_ward`) is not written.
* **The inequality.** Their `commutatorForm_bound` and `rotation_family_bound` bound the second response to the
  commutator form by `β` times norms of the gradients. Nothing of that kind is here. (Same day,
  `CommutatorBound.lean`: the bound for the form at the base corner, with both terms; their bound with the
  minimum holds for the commutator form at every corner, which is the form of the two-sided twist, not of the
  left twist of this file.)
* **A triple in a given gauge group.** `Triple A B κ₁ κ₂` is a hypothesis on two elements of the Lie algebra.
  That a non-abelian gauge group of the public specification has one is not proved.
* No door uses this file (since: by `dag/graph.jsonl` four of its lemmas, `continuous_genE`, `continuous_wordm`,
  `tr6_smul` and `wordm_zero`, are used by the door `StiffnessIteration.jointExistenceWithGap_of_iterationByGroup`).
  The block start (`FamilyBlockStart`) is open.
-/

namespace YangMills

namespace FourthWard

open MeasureTheory

noncomputable section

/-! ### 1. Two families of energies with the same partition function -/

section abstract

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The energy and its first four derivatives, as a vector. -/
def vec5 (E : ℕ → ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) : Fin 5 → ℝ :=
  ![E 0 t ω, E 1 t ω, E 2 t ω, E 3 t ω, E 4 t ω]

/-- The prefactor of the `k`-th derivative of the weight `exp(−β E)`: the Bell polynomial in the derivatives of
`−β E`. -/
def Qw (β : ℝ) : ℕ → (Fin 5 → ℝ) → ℝ
  | 0, _ => 1
  | 1, x => -β * x 1
  | 2, x => -β * x 2 + β ^ 2 * x 1 ^ 2
  | 3, x => -β * x 3 + 3 * β ^ 2 * (x 1 * x 2) - β ^ 3 * x 1 ^ 3
  | 4, x => -β * x 4 + β ^ 2 * (4 * (x 1 * x 3) + 3 * x 2 ^ 2) - 6 * β ^ 3 * (x 1 ^ 2 * x 2)
      + β ^ 4 * x 1 ^ 4
  | _ + 5, _ => 0

lemma continuous_Qw (β : ℝ) : ∀ k, Continuous (Qw β k)
  | 0 => by
      show Continuous fun _ : Fin 5 → ℝ => (1 : ℝ)
      exact continuous_const
  | 1 => by
      show Continuous fun x : Fin 5 → ℝ => -β * x 1
      fun_prop
  | 2 => by
      show Continuous fun x : Fin 5 → ℝ => -β * x 2 + β ^ 2 * x 1 ^ 2
      fun_prop
  | 3 => by
      show Continuous fun x : Fin 5 → ℝ => -β * x 3 + 3 * β ^ 2 * (x 1 * x 2) - β ^ 3 * x 1 ^ 3
      fun_prop
  | 4 => by
      show Continuous fun x : Fin 5 → ℝ => -β * x 4 + β ^ 2 * (4 * (x 1 * x 3) + 3 * x 2 ^ 2)
        - 6 * β ^ 3 * (x 1 ^ 2 * x 2) + β ^ 4 * x 1 ^ 4
      fun_prop
  | _ + 5 => by
      show Continuous fun _ : Fin 5 → ℝ => (0 : ℝ)
      exact continuous_const

/-- A family of energies in one parameter: `E k` is the `k`-th derivative of `E 0`; the first five are bounded
and measurable. -/
structure Family (E : ℕ → ℝ → Ω → ℝ) (B : ℝ) : Prop where
  deriv : ∀ k ω t, HasDerivAt (fun s => E k s ω) (E (k + 1) t ω) t
  bound : ∀ k, k ≤ 4 → ∀ t ω, |E k t ω| ≤ B
  meas : ∀ k, k ≤ 4 → ∀ t, Measurable (E k t)

/-- The `k`-th derivative of the weight. -/
def wt (β : ℝ) (E : ℕ → ℝ → Ω → ℝ) (k : ℕ) (t : ℝ) (ω : Ω) : ℝ :=
  Qw β k (vec5 E t ω) * Real.exp (-β * E 0 t ω)

variable {E : ℕ → ℝ → Ω → ℝ} {B : ℝ}

lemma hasDerivAt_wt {β : ℝ} (hE : Family E B) {k : ℕ} (hk : k < 4) (ω : Ω) (t : ℝ) :
    HasDerivAt (fun s => wt β E k s ω) (wt β E (k + 1) t ω) t := by
  have hw : HasDerivAt (fun s => Real.exp (-β * E 0 s ω))
      (-β * E 1 t ω * Real.exp (-β * E 0 t ω)) t := by
    have h := ((hE.deriv 0 ω t).const_mul (-β)).exp
    refine h.congr_deriv ?_
    ring
  interval_cases k
  · show HasDerivAt (fun s => 1 * Real.exp (-β * E 0 s ω))
      (-β * E 1 t ω * Real.exp (-β * E 0 t ω)) t
    refine (hw.const_mul 1).congr_deriv ?_
    ring
  · show HasDerivAt (fun s => -β * E 1 s ω * Real.exp (-β * E 0 s ω))
      ((-β * E 2 t ω + β ^ 2 * E 1 t ω ^ 2) * Real.exp (-β * E 0 t ω)) t
    have hq := (hE.deriv 1 ω t).const_mul (-β)
    refine (TwoAxis.hasDerivAt_mul_weight hq hw).congr_deriv ?_
    ring
  · show HasDerivAt (fun s => (-β * E 2 s ω + β ^ 2 * E 1 s ω ^ 2) * Real.exp (-β * E 0 s ω))
      ((-β * E 3 t ω + 3 * β ^ 2 * (E 1 t ω * E 2 t ω) - β ^ 3 * E 1 t ω ^ 3)
        * Real.exp (-β * E 0 t ω)) t
    have hq := ((hE.deriv 2 ω t).const_mul (-β)).add (((hE.deriv 1 ω t).pow 2).const_mul (β ^ 2))
    refine (TwoAxis.hasDerivAt_mul_weight hq hw).congr_deriv ?_
    show (-β * E 3 t ω + β ^ 2 * ((2 : ℕ) * E 1 t ω ^ (2 - 1) * E 2 t ω)
        - β * E 1 t ω * (-β * E 2 t ω + β ^ 2 * E 1 t ω ^ 2)) * Real.exp (-β * E 0 t ω)
      = (-β * E 3 t ω + 3 * β ^ 2 * (E 1 t ω * E 2 t ω) - β ^ 3 * E 1 t ω ^ 3)
        * Real.exp (-β * E 0 t ω)
    push_cast
    ring
  · show HasDerivAt (fun s => (-β * E 3 s ω + 3 * β ^ 2 * (E 1 s ω * E 2 s ω) - β ^ 3 * E 1 s ω ^ 3)
        * Real.exp (-β * E 0 s ω))
      ((-β * E 4 t ω + β ^ 2 * (4 * (E 1 t ω * E 3 t ω) + 3 * E 2 t ω ^ 2)
        - 6 * β ^ 3 * (E 1 t ω ^ 2 * E 2 t ω) + β ^ 4 * E 1 t ω ^ 4) * Real.exp (-β * E 0 t ω)) t
    have hq := (((hE.deriv 3 ω t).const_mul (-β)).add
      (((hE.deriv 1 ω t).mul (hE.deriv 2 ω t)).const_mul (3 * β ^ 2))).sub
      (((hE.deriv 1 ω t).pow 3).const_mul (β ^ 3))
    refine (TwoAxis.hasDerivAt_mul_weight hq hw).congr_deriv ?_
    show (-β * E 4 t ω + 3 * β ^ 2 * (E 2 t ω * E 2 t ω + E 1 t ω * E 3 t ω)
        - β ^ 3 * ((3 : ℕ) * E 1 t ω ^ (3 - 1) * E 2 t ω)
        - β * E 1 t ω * (-β * E 3 t ω + 3 * β ^ 2 * (E 1 t ω * E 2 t ω) - β ^ 3 * E 1 t ω ^ 3))
          * Real.exp (-β * E 0 t ω)
      = (-β * E 4 t ω + β ^ 2 * (4 * (E 1 t ω * E 3 t ω) + 3 * E 2 t ω ^ 2)
        - 6 * β ^ 3 * (E 1 t ω ^ 2 * E 2 t ω) + β ^ 4 * E 1 t ω ^ 4) * Real.exp (-β * E 0 t ω)
    push_cast
    ring

lemma abs_vec5_le (hE : Family E B) (t : ℝ) (ω : Ω) (i : Fin 5) : |vec5 E t ω i| ≤ |B| := by
  fin_cases i <;> exact (hE.bound _ (by norm_num) t ω).trans (le_abs_self B)

lemma measurable_vec5 (hE : Family E B) (t : ℝ) (i : Fin 5) : Measurable fun ω => vec5 E t ω i := by
  fin_cases i <;> exact hE.meas _ (by norm_num) t

lemma exp_le (hE : Family E B) (β t : ℝ) (ω : Ω) :
    Real.exp (-β * E 0 t ω) ≤ Real.exp (|β| * |B|) := by
  apply Real.exp_le_exp.mpr
  calc -β * E 0 t ω ≤ |-β * E 0 t ω| := le_abs_self _
    _ = |β| * |E 0 t ω| := by rw [abs_mul, abs_neg]
    _ ≤ |β| * |B| := mul_le_mul_of_nonneg_left
        ((hE.bound 0 (by norm_num) t ω).trans (le_abs_self B)) (abs_nonneg β)

lemma abs_wt_le (hE : Family E B) (β : ℝ) (k : ℕ) : ∃ C : ℝ, ∀ t ω, |wt β E k t ω| ≤ C := by
  obtain ⟨C, hC⟩ := TwoAxis.exists_bound_cont (Qw β k) (continuous_Qw β k) |B|
  refine ⟨|C| * Real.exp (|β| * |B|), fun t ω => ?_⟩
  unfold wt
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul ((hC _ (abs_vec5_le hE t ω)).trans (le_abs_self C)) (exp_le hE β t ω)
    (Real.exp_pos _).le (abs_nonneg C)

lemma measurable_wt (hE : Family E B) (β : ℝ) (k : ℕ) (t : ℝ) : Measurable (wt β E k t) :=
  ((continuous_Qw β k).measurable.comp (measurable_pi_lambda _ (measurable_vec5 hE t))).mul
    (Real.measurable_exp.comp ((hE.meas 0 (by norm_num) t).const_mul (-β)))

variable (μ : Measure Ω) [IsFiniteMeasure μ]

/-- The integral of the `k`-th derivative of the weight. -/
def Gint (β : ℝ) (E : ℕ → ℝ → Ω → ℝ) (k : ℕ) (t : ℝ) : ℝ := ∫ ω, wt β E k t ω ∂μ

lemma integrable_wt (hE : Family E B) (β : ℝ) (k : ℕ) (t : ℝ) : Integrable (wt β E k t) μ := by
  obtain ⟨C, hC⟩ := abs_wt_le hE β k
  exact Integrable.of_bound (measurable_wt hE β k t).aestronglyMeasurable C
    (ae_of_all _ fun ω => hC t ω)

/-- **The integrals of the derivatives of the weight are the derivatives of the partition function**, up to the
fourth. -/
theorem hasDerivAt_Gint (hE : Family E B) (β : ℝ) {k : ℕ} (hk : k < 4) (t : ℝ) :
    HasDerivAt (Gint μ β E k) (Gint μ β E (k + 1) t) t := by
  obtain ⟨C', hC'⟩ := abs_wt_le hE β (k + 1)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := fun s ω => wt β E k s ω)
    (F' := fun s ω => wt β E (k + 1) s ω) (x₀ := t) (s := Set.univ) (bound := fun _ => C')
    Filter.univ_mem (Filter.Eventually.of_forall fun s => (measurable_wt hE β k s).aestronglyMeasurable)
    (integrable_wt μ hE β k t) (measurable_wt hE β (k + 1) t).aestronglyMeasurable
    (ae_of_all _ fun ω s _ => hC' s ω) (integrable_const _)
    (ae_of_all _ fun ω s _ => hasDerivAt_wt hE hk ω s)).2

/-- **Two families with the same partition function have the same first four derivatives of it.** -/
theorem Gint_eq_of_eq {F : ℕ → ℝ → Ω → ℝ} {B' : ℝ} (hE : Family E B) (hF : Family F B') {β : ℝ}
    (hZ : ∀ t, ∫ ω, Real.exp (-β * E 0 t ω) ∂μ = ∫ ω, Real.exp (-β * F 0 t ω) ∂μ) :
    ∀ k, k ≤ 4 → ∀ t, Gint μ β E k t = Gint μ β F k t
  | 0, _, t => by
      show ∫ ω, 1 * Real.exp (-β * E 0 t ω) ∂μ = ∫ ω, 1 * Real.exp (-β * F 0 t ω) ∂μ
      simpa using hZ t
  | k + 1, hk, t => by
      have ih := Gint_eq_of_eq hE hF hZ k (by omega)
      have hfun : Gint μ β E k = Gint μ β F k := funext ih
      have h1 := hasDerivAt_Gint μ hE β (k := k) (by omega) t
      have h2 := hasDerivAt_Gint μ hF β (k := k) (by omega) t
      rw [hfun] at h1
      exact h1.unique h2

end abstract

/-! ### 2. A word with its own axis at each of four places -/

section matrices

open scoped Matrix.Norms.L2Operator
open TwistCalculus CommutatorForm

variable {n : ℕ}

/-- Speed one at every place. -/
abbrev ones : Fin 4 → ℝ := fun _ => 1

/-- **The word** `X₀^a e^{zX₀} U₀ X₁^b e^{zX₁} U₁ X₂^c e^{zX₂} U₂ X₃^d e^{zX₃} U₃`: an axis of its own at each of
the four places, between the matrices `U`. -/
def wordM (X U : Fin 4 → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (a b c d : ℕ) (z : ℂ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Pf (X 0) 1 a z * U 0 * Pf (X 1) 1 b z * U 1 * Pf (X 2) 1 c z * U 2 * Pf (X 3) 1 d z * U 3

lemma hasDerivAt_wordM (X U : Fin 4 → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (a b c d : ℕ) (z : ℂ) :
    HasDerivAt (wordM X U a b c d)
      (wordM X U (a + 1) b c d z + wordM X U a (b + 1) c d z + wordM X U a b (c + 1) d z
        + wordM X U a b c (d + 1) z) z := by
  have h0 := hasDerivAt_Pf (X 0) 1 a z
  have h1 := hasDerivAt_Pf (X 1) 1 b z
  have h2 := hasDerivAt_Pf (X 2) 1 c z
  have h3 := hasDerivAt_Pf (X 3) 1 d z
  have h := ((((((h0.mul_const (U 0)).mul h1).mul_const (U 1)).mul h2).mul_const (U 2)).mul
    h3).mul_const (U 3)
  refine HasDerivAt.congr_deriv (f := wordM X U a b c d) h ?_
  simp only [wordM, add_mul, Pi.mul_apply, Complex.ofReal_one, one_smul]

/-- The real part of the trace of the word, at a real parameter. -/
def wordm (X U : Fin 4 → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (a b c d : ℕ) (t : ℝ) : ℝ :=
  ((wordM X U a b c d (t : ℂ)).trace).re

lemma hasDerivAt_wordm (X U : Fin 4 → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (a b c d : ℕ) (t : ℝ) :
    HasDerivAt (wordm X U a b c d)
      (1 * wordm X U (a + 1) b c d t + 1 * wordm X U a (b + 1) c d t + 1 * wordm X U a b (c + 1) d t
        + 1 * wordm X U a b c (d + 1) t) t := by
  have hT : HasDerivAt (fun z : ℂ => (wordM X U a b c d z).trace)
      ((wordM X U (a + 1) b c d (t : ℂ)).trace + (wordM X U a (b + 1) c d (t : ℂ)).trace
        + (wordM X U a b (c + 1) d (t : ℂ)).trace + (wordM X U a b c (d + 1) (t : ℂ)).trace) (t : ℂ) := by
    have h := (traceCLM (n := n)).hasFDerivAt.comp_hasDerivAt (t : ℂ)
      (hasDerivAt_wordM X U a b c d (t : ℂ))
    refine HasDerivAt.congr_deriv (f := fun z : ℂ => (wordM X U a b c d z).trace) h ?_
    simp only [map_add, traceCLM_apply]
  have h := hT.real_of_complex
  refine HasDerivAt.congr_deriv (f := wordm X U a b c d) h ?_
  simp only [wordm, Complex.add_re, one_mul]

/-- The word is bounded, uniformly in the parameter. -/
lemma abs_wordm_le (X U : Fin 4 → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hX : ∀ k (s : ℝ), ‖NormedSpace.exp ((s : ℂ) • X k)‖ ≤ 1) (hU : ∀ i, ‖U i‖ ≤ 1) {ρ : ℝ}
    (hρ : ∀ k, ‖X k‖ ≤ ρ) (a b c d : ℕ) (t : ℝ) :
    |wordm X U a b c d t| ≤ ‖traceCLM (n := n)‖ * ρ ^ (a + b + c + d) := by
  have hP : ∀ (k : Fin 4) (e : ℕ), ‖Pf (X k) 1 e (t : ℂ)‖ ≤ ρ ^ e := fun k e =>
    (TwoAxis.norm_Pf_le (X k) (hX k) 1 e t).trans (pow_le_pow_left₀ (norm_nonneg _) (hρ k) e)
  have hM : ‖wordM X U a b c d (t : ℂ)‖ ≤ ρ ^ (a + b + c + d) := by
    unfold wordM
    have h := norm_mul_le_of_le (norm_mul_le_of_le (norm_mul_le_of_le (norm_mul_le_of_le
      (norm_mul_le_of_le (norm_mul_le_of_le (norm_mul_le_of_le (hP 0 a) (hU 0)) (hP 1 b)) (hU 1))
      (hP 2 c)) (hU 2)) (hP 3 d)) (hU 3)
    refine h.trans (le_of_eq ?_)
    rw [pow_add, pow_add, pow_add]
    ring
  unfold wordm
  calc |((wordM X U a b c d (t : ℂ)).trace).re| ≤ ‖(wordM X U a b c d (t : ℂ)).trace‖ :=
        Complex.abs_re_le_norm _
    _ = ‖traceCLM (wordM X U a b c d (t : ℂ))‖ := rfl
    _ ≤ ‖traceCLM (n := n)‖ * ‖wordM X U a b c d (t : ℂ)‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖traceCLM (n := n)‖ * ρ ^ (a + b + c + d) :=
        mul_le_mul_of_nonneg_left hM (ContinuousLinearMap.opNorm_nonneg _)

/-- The bound on every derivative of the word. -/
lemma abs_iter_wordm_le (X U : Fin 4 → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hX : ∀ k (s : ℝ), ‖NormedSpace.exp ((s : ℂ) • X k)‖ ≤ 1) (hU : ∀ i, ‖U i‖ ≤ 1) (k : ℕ) (t : ℝ) :
    |iter ones (wordm X U) k 0 0 0 0 t|
      ≤ (4 : ℝ) ^ k * (‖traceCLM (n := n)‖ * (∑ i, ‖X i‖) ^ k) := by
  have h := abs_iter_le ones (wordm X U) (K := ‖traceCLM (n := n)‖) (r := ∑ i, ‖X i‖)
    (ContinuousLinearMap.opNorm_nonneg _) (Finset.sum_nonneg fun i _ => norm_nonneg _)
    (fun a b c d s => abs_wordm_le X U hX hU
      (fun i => Finset.single_le_sum (f := fun i => ‖X i‖) (fun i _ => norm_nonneg _)
        (Finset.mem_univ i)) a b c d s) k 0 0 0 0 t
  have h4 : (∑ i : Fin 4, |ones i|) = 4 := by
    simp [ones]
  rw [h4] at h
  simpa using h

/-- The word is continuous in whatever its matrices depend on continuously. -/
lemma continuous_wordm {α : Type*} [TopologicalSpace α] (X : Fin 4 → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (Um : α → Fin 4 → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hUm : ∀ k, Continuous fun x => Um x k)
    (a b c d : ℕ) (t : ℝ) : Continuous fun x => wordm X (Um x) a b c d t := by
  have ha : Continuous fun x => Pf (X 0) 1 a (t : ℂ) * Um x 0 := continuous_const.mul (hUm 0)
  have hb : Continuous fun x => Pf (X 0) 1 a (t : ℂ) * Um x 0 * Pf (X 1) 1 b (t : ℂ) :=
    ha.mul continuous_const
  have hc : Continuous fun x => Pf (X 0) 1 a (t : ℂ) * Um x 0 * Pf (X 1) 1 b (t : ℂ) * Um x 1 :=
    hb.mul (hUm 1)
  have hd : Continuous fun x =>
      Pf (X 0) 1 a (t : ℂ) * Um x 0 * Pf (X 1) 1 b (t : ℂ) * Um x 1 * Pf (X 2) 1 c (t : ℂ) :=
    hc.mul continuous_const
  have he : Continuous fun x =>
      Pf (X 0) 1 a (t : ℂ) * Um x 0 * Pf (X 1) 1 b (t : ℂ) * Um x 1 * Pf (X 2) 1 c (t : ℂ) * Um x 2 :=
    hd.mul (hUm 2)
  have hf : Continuous fun x =>
      Pf (X 0) 1 a (t : ℂ) * Um x 0 * Pf (X 1) 1 b (t : ℂ) * Um x 1 * Pf (X 2) 1 c (t : ℂ) * Um x 2
        * Pf (X 3) 1 d (t : ℂ) := he.mul continuous_const
  have hg : Continuous fun x => wordM X (Um x) a b c d (t : ℂ) := hf.mul (hUm 3)
  exact Complex.continuous_re.comp ((traceCLM (n := n)).continuous.comp hg)

lemma tr6_add (M N : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) : tr6 (M + N) = tr6 M + tr6 N := by
  unfold tr6
  rw [Matrix.trace_add, Complex.add_re]

lemma tr6_smul (c : ℝ) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) : tr6 (c • M) = c * tr6 M := by
  unfold tr6
  rw [Matrix.trace_smul, Complex.smul_re, smul_eq_mul]

lemma tr6_zero : tr6 (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) = 0 := by
  unfold tr6
  simp

/-- The word at no twist: the trace of the powers of the axes at their places. -/
lemma wordm_zero (X U : Fin 4 → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (a b c d : ℕ) :
    wordm X U a b c d 0 = tr6 (X 0 ^ a * U 0 * X 1 ^ b * U 1 * X 2 ^ c * U 2 * X 3 ^ d * U 3) := by
  unfold wordm wordM tr6
  simp only [Pf_real_zero]

end matrices

/-! ### 3. The moments of `e^{tP} e^{t(Q−P)} e^{−tQ}`, and the plane of a triple -/

section algebra

variable {R : Type*} [Ring R]

/-- The commutator. -/
def br (x y : R) : R := x * y - y * x

/-- **The moments of three exponentials side by side**: `tm k a b c` is the `k`-th derivative at `0` of
`X₀^a e^{tX₀} X₁^b e^{tX₁} X₂^c e^{tX₂}`. (Their `tripleMoment`.) -/
def tm (X0 X1 X2 : R) : ℕ → ℕ → ℕ → ℕ → R
  | 0, a, b, c => X0 ^ a * X1 ^ b * X2 ^ c
  | k + 1, a, b, c =>
      tm X0 X1 X2 k (a + 1) b c + tm X0 X1 X2 k a (b + 1) c + tm X0 X1 X2 k a b (c + 1)

/-- To first order the word `e^{tP} e^{t(Q−P)} e^{−tQ}` is `1`. -/
theorem tm_one (P Q : R) : tm P (Q - P) (-Q) 1 0 0 0 = 0 := by
  simp only [tm]
  noncomm_ring

/-- At second order it is the commutator. -/
theorem tm_two (P Q : R) : tm P (Q - P) (-Q) 2 0 0 0 = br P Q := by
  simp only [tm, br]
  noncomm_ring

/-- **At fourth order**: three times the square of the commutator, and the three nested brackets of degree
four. -/
theorem tm_four (P Q : R) :
    tm P (Q - P) (-Q) 4 0 0 0
      = 3 • (br P Q * br P Q) + br P (br P (br P Q)) + br P (br Q (br P Q)) + br Q (br Q (br P Q)) := by
  simp only [tm, br]
  noncomm_ring

lemma br_zero (X : R) : br X 0 = 0 := by
  simp [br]

/-- When `P` and `Q` commute every moment of positive order used here vanishes. -/
theorem tm_four_of_comm (P Q : R) (h : br P Q = 0) : tm P (Q - P) (-Q) 4 0 0 0 = 0 := by
  rw [tm_four, h]
  simp [br_zero]

variable [Algebra ℝ R]

lemma br_smul (X Y : R) (c : ℝ) : br X (c • Y) = c • br X Y := by
  simp only [br, mul_smul_comm, smul_mul_assoc, smul_sub]

lemma br_left (A B Z : R) (x y : ℝ) : br (x • A + y • B) Z = x • br A Z + y • br B Z := by
  simp only [br, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_sub]
  abel

/-- The commutator of two elements of the plane of `A` and `B` is the determinant times `[A, B]`. -/
lemma br_plane (A B : R) (x y x' y' : ℝ) :
    br (x • A + y • B) (x' • A + y' • B) = (x * y' - y * x') • br A B := by
  simp only [br, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_sub, sub_smul]
  module

lemma br_axis (A : R) (x x' : ℝ) : br (x • A) (x' • A) = 0 := by
  simp only [br, smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm x x', sub_self]

/-- **Two axes whose brackets close.** With `C = [A, B]`: `[A, C] = −κ₁ B` and `[B, C] = κ₂ A`. An su(2) triple
`[T₁, T₂] = T₃`, `[T₂, T₃] = T₁`, `[T₃, T₁] = T₂` has `κ₁ = κ₂ = 1`; rescaling one of the two axes makes the two
constants differ. -/
structure Triple (A B : R) (κ₁ κ₂ : ℝ) : Prop where
  left : br A (br A B) = -(κ₁ • B)
  right : br B (br A B) = κ₂ • A

variable {A B : R} {κ₁ κ₂ : ℝ}

lemma br_plane_comm (hT : Triple A B κ₁ κ₂) (x y : ℝ) :
    br (x • A + y • B) (br A B) = (κ₂ * y) • A + (-(κ₁ * x)) • B := by
  rw [br_left, hT.left, hT.right]
  module

/-- In the plane of a triple a double bracket with `[A, B]` is a multiple of `[A, B]`. -/
lemma br_plane_two (hT : Triple A B κ₁ κ₂) (x y x' y' : ℝ) :
    br (x' • A + y' • B) (br (x • A + y • B) (br A B))
      = (-(κ₁ * x * x' + κ₂ * y * y')) • br A B := by
  rw [br_plane_comm hT, br_plane]
  congr 1
  ring

/-- **The fourth moment in the plane of a triple.** -/
theorem tm_four_plane (hT : Triple A B κ₁ κ₂) (x y x' y' : ℝ) :
    tm (x • A + y • B) (x' • A + y' • B - (x • A + y • B)) (-(x' • A + y' • B)) 4 0 0 0
      = (3 * (x * y' - y * x') ^ 2) • (br A B * br A B)
        - ((x * y' - y * x')
            * (κ₁ * (x ^ 2 + x * x' + x' ^ 2) + κ₂ * (y ^ 2 + y * y' + y' ^ 2))) • br A B := by
  rw [tm_four]
  simp only [br_plane, br_smul, br_plane_two hT, smul_mul_assoc, mul_smul_comm, smul_smul]
  module

/-- The su(2) generator `T₁ = −(i/2) σ₁`, as a 2 × 2 matrix. -/
def su2A : Matrix (Fin 2) (Fin 2) ℂ := !![0, -(Complex.I / 2); -(Complex.I / 2), 0]

/-- The su(2) generator `T₂ = −(i/2) σ₂`. -/
def su2B : Matrix (Fin 2) (Fin 2) ℂ := !![0, -(1 / 2); 1 / 2, 0]

/-- Their commutator is `T₃ = −(i/2) σ₃`. -/
lemma su2_comm : br su2A su2B = !![-(Complex.I / 2), 0; 0, Complex.I / 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [br, su2A, su2B] <;> ring

/-- **The su(2) generators are a triple with both constants `1`**: the hypothesis `Triple` is met. -/
theorem su2_triple : Triple su2A su2B 1 1 := by
  constructor
  · rw [su2_comm]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [br, su2A, su2B] <;> ring_nf <;> norm_num
  · rw [su2_comm]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [br, su2A, su2B] <;> ring_nf

end algebra

/-! ### 4. The moments as the derivatives of the word at no twist -/

section moments

open scoped Matrix.Norms.L2Operator
open TwistCalculus CommutatorForm

variable {n : ℕ}

/-- With no axis at the fourth place, a derivative that puts a power there vanishes at no twist. -/
lemma iter_base_succ (X U : Fin 4 → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (h3 : X 3 = 0) :
    ∀ k a b c d, iter ones (wordm X U) k a b c (d + 1) 0 = 0
  | 0, a, b, c, d => by
      show wordm X U a b c (d + 1) 0 = 0
      rw [wordm_zero, h3]
      simp [tr6]
  | k + 1, a, b, c, d => by
      show ones 0 * iter ones (wordm X U) k (a + 1) b c (d + 1) 0
          + ones 1 * iter ones (wordm X U) k a (b + 1) c (d + 1) 0
          + ones 2 * iter ones (wordm X U) k a b (c + 1) (d + 1) 0
          + ones 3 * iter ones (wordm X U) k a b c (d + 1 + 1) 0 = 0
      rw [iter_base_succ X U h3 k (a + 1) b c d, iter_base_succ X U h3 k a (b + 1) c d,
        iter_base_succ X U h3 k a b (c + 1) d, iter_base_succ X U h3 k a b c (d + 1)]
      simp

/-- **Three axes side by side, then the rest.** When the first two matrices and the last are `1` and the fourth
place has no axis, the `k`-th derivative of the word at no twist is the trace of the moment against the third
matrix. -/
lemma iter_base (X U : Fin 4 → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (h3 : X 3 = 0) (h0 : U 0 = 1)
    (h1 : U 1 = 1) (hU3 : U 3 = 1) :
    ∀ k a b c, iter ones (wordm X U) k a b c 0 0 = tr6 (tm (X 0) (X 1) (X 2) k a b c * U 2)
  | 0, a, b, c => by
      show wordm X U a b c 0 0 = tr6 (X 0 ^ a * X 1 ^ b * X 2 ^ c * U 2)
      rw [wordm_zero, h0, h1, hU3, h3]
      simp only [pow_zero, mul_one]
  | k + 1, a, b, c => by
      show ones 0 * iter ones (wordm X U) k (a + 1) b c 0 0
          + ones 1 * iter ones (wordm X U) k a (b + 1) c 0 0
          + ones 2 * iter ones (wordm X U) k a b (c + 1) 0 0
          + ones 3 * iter ones (wordm X U) k a b c (0 + 1) 0
        = tr6 ((tm (X 0) (X 1) (X 2) k (a + 1) b c + tm (X 0) (X 1) (X 2) k a (b + 1) c
            + tm (X 0) (X 1) (X 2) k a b (c + 1)) * U 2)
      rw [iter_base X U h3 h0 h1 hU3 k (a + 1) b c, iter_base X U h3 h0 h1 hU3 k a (b + 1) c,
        iter_base X U h3 h0 h1 hU3 k a b (c + 1), iter_base_succ X U h3 k a b c 0, add_mul, add_mul,
        tr6_add, tr6_add]
      simp [ones]

lemma Pf_gen_zero (z : ℂ) : Pf (0 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) 1 0 z = 1 := by
  unfold Pf
  simp

end moments

/-! ### 5. The cell: the naive gradient twist and its image at the base corner -/

section cell

open scoped Matrix.Norms.L2Operator
open TwistCalculus CornerTwist PinnedStiffness CommutatorForm

variable {g : GaugeGroup} {l : ℕ+}

/-- **The energy of a family of words, one for each plaquette, and its derivatives**: `genE k` is the `k`-th
derivative in the parameter; `genE 0` is the energy. -/
def genE (X : Site l × Directions → Fin 4 → Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ)
    (U : Configuration g l → Site l × Directions → Fin 4 → Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ)
    (k : ℕ) (t : ℝ) (W : Configuration g l) : ℝ :=
  (if k = 0 then (Fintype.card (Site l × Directions) : ℝ) else 0)
    - ∑ p : Site l × Directions, iter ones (wordm (X p) (U W p)) k 0 0 0 0 t / ((g.n + 1 : ℕ) : ℝ)

lemma hasDerivAt_genE (X : Site l × Directions → Fin 4 → Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ)
    (U : Configuration g l → Site l × Directions → Fin 4 → Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ)
    (k : ℕ) (t : ℝ) (W : Configuration g l) :
    HasDerivAt (fun s => genE X U k s W) (genE X U (k + 1) t W) t := by
  have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Site l × Directions)))
    (A := fun p s => iter ones (wordm (X p) (U W p)) k 0 0 0 0 s / ((g.n + 1 : ℕ) : ℝ))
    (A' := fun p => iter ones (wordm (X p) (U W p)) (k + 1) 0 0 0 0 t / ((g.n + 1 : ℕ) : ℝ)) (x := t)
    (fun p _ => (hasDerivAt_iter ones (wordm (X p) (U W p))
      (fun a b c d s => hasDerivAt_wordm (X p) (U W p) a b c d s) k 0 0 0 0 t).div_const _)
  have h2 := hsum.const_sub (if k = 0 then (Fintype.card (Site l × Directions) : ℝ) else 0)
  refine HasDerivAt.congr_deriv (f := fun s => genE X U k s W) h2 ?_
  unfold genE
  rw [if_neg (by omega), zero_sub]

/-- The bound used for the energy of a family of words and its first four derivatives. -/
def genBound (X : Site l × Directions → Fin 4 → Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) : ℝ :=
  (Fintype.card (Site l × Directions) : ℝ)
    + ∑ p : Site l × Directions, ∑ k ∈ Finset.range 5,
        (4 : ℝ) ^ k * (‖traceCLM (n := g.n)‖ * (∑ i, ‖X p i‖) ^ k)

lemma abs_genE_le (X : Site l × Directions → Fin 4 → Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ)
    (U : Configuration g l → Site l × Directions → Fin 4 → Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ)
    (hX : ∀ p i (s : ℝ), ‖NormedSpace.exp ((s : ℂ) • X p i)‖ ≤ 1) (hU : ∀ W p i, ‖U W p i‖ ≤ 1)
    {k : ℕ} (hk : k ≤ 4) (t : ℝ) (W : Configuration g l) : |genE X U k t W| ≤ genBound X := by
  unfold genE genBound
  have h1 : |(if k = 0 then (Fintype.card (Site l × Directions) : ℝ) else 0)|
      ≤ (Fintype.card (Site l × Directions) : ℝ) := by
    split_ifs
    · rw [abs_of_nonneg (Nat.cast_nonneg _)]
    · rw [abs_zero]
      exact Nat.cast_nonneg _
  have h2 : |∑ p : Site l × Directions, iter ones (wordm (X p) (U W p)) k 0 0 0 0 t / ((g.n + 1 : ℕ) : ℝ)|
      ≤ ∑ p : Site l × Directions, ∑ j ∈ Finset.range 5,
          (4 : ℝ) ^ j * (‖traceCLM (n := g.n)‖ * (∑ i, ‖X p i‖) ^ j) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
    refine ((abs_div_card_le _).trans (abs_iter_wordm_le (X p) (U W p) (hX p) (hU W p) k t)).trans ?_
    exact Finset.single_le_sum
      (f := fun j => (4 : ℝ) ^ j * (‖traceCLM (n := g.n)‖ * (∑ i, ‖X p i‖) ^ j))
      (fun j _ => mul_nonneg (pow_nonneg (by norm_num) _)
        (mul_nonneg (ContinuousLinearMap.opNorm_nonneg _)
          (pow_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg _) _)))
      (Finset.mem_range.mpr (by omega))
  exact (abs_sub _ _).trans (add_le_add h1 h2)

lemma continuous_genE (X : Site l × Directions → Fin 4 → Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ)
    (U : Configuration g l → Site l × Directions → Fin 4 → Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ)
    (hU : ∀ p i, Continuous fun W => U W p i) (k : ℕ) (t : ℝ) :
    Continuous fun W : Configuration g l => genE X U k t W :=
  continuous_const.sub (continuous_finsetSum _ fun p _ =>
    (continuous_iter ones (fun W => wordm (X p) (U W p)) t
      (fun a b c d => continuous_wordm (X p) (fun W => U W p) (hU p) a b c d t) k 0 0 0 0).div_const _)

/-! #### The two families -/

variable (F : Site l × Axis → Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ)

/-- **The axes of the naive gradient twist** at the four corners of a plaquette: `F₁ − F₄`, `F₂`, none, `−F₃`. The
counterpart of `TwistCalculus.speeds`, with an element of the Lie algebra on each link. -/
def gensN (p : Site l × Directions) : Fin 4 → Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ :=
  ![F (p.1, p.2.val.1) - F (p.1, p.2.val.2), F (p.1 + Pi.single p.2.val.1 1, p.2.val.2), 0,
    -F (p.1 + Pi.single p.2.val.2 1, p.2.val.1)]

/-- **The three axes of the word at the base corner**: `F₄`, `F₁ − F₄`, `−F₁`. -/
def gensR (p : Site l × Directions) : Fin 4 → Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ :=
  ![F (p.1, p.2.val.2), F (p.1, p.2.val.1) - F (p.1, p.2.val.2), -F (p.1, p.2.val.1), 0]

/-- The plaquette, as a matrix. -/
def plaqMat (W : Configuration g l) (p : Site l × Directions) : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ :=
  mats W p.1 p.2.val.1 p.2.val.2 0 * (mats W p.1 p.2.val.1 p.2.val.2 1
    * (mats W p.1 p.2.val.1 p.2.val.2 2 * mats W p.1 p.2.val.1 p.2.val.2 3))

/-- The matrices between the corners, for the naive twist: the four links. -/
def matsN (W : Configuration g l) (p : Site l × Directions) :
    Fin 4 → Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ := mats W p.1 p.2.val.1 p.2.val.2

/-- The matrices for the word at the base corner: the whole plaquette after the three axes. -/
def matsR (W : Configuration g l) (p : Site l × Directions) :
    Fin 4 → Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ := ![1, 1, plaqMat W p, 1]

/-- **The energy of the naive gradient twist `exp(t dF)` and its derivatives in `t`.** -/
def naiveE (k : ℕ) (t : ℝ) (W : Configuration g l) : ℝ := genE (gensN F) matsN k t W

/-- **The energy of the twist `exp(t F₄) exp(t (F₁ − F₄)) exp(−t F₁)` at the base corner, and its derivatives.** -/
def baseE (k : ℕ) (t : ℝ) (W : Configuration g l) : ℝ := genE (gensR F) matsR k t W

lemma gensN_mem (hF : ∀ e, F e ∈ g.lieAlgebra) (p : Site l × Directions) (i : Fin 4) :
    gensN F p i ∈ g.lieAlgebra := by
  fin_cases i
  · exact g.lieAlgebra.sub_mem (hF _) (hF _)
  · exact hF _
  · exact g.lieAlgebra.zero_mem
  · exact g.lieAlgebra.neg_mem (hF _)

lemma gensR_mem (hF : ∀ e, F e ∈ g.lieAlgebra) (p : Site l × Directions) (i : Fin 4) :
    gensR F p i ∈ g.lieAlgebra := by
  fin_cases i
  · exact hF _
  · exact g.lieAlgebra.sub_mem (hF _) (hF _)
  · exact g.lieAlgebra.neg_mem (hF _)
  · exact g.lieAlgebra.zero_mem

lemma norm_plaqMat_le (W : Configuration g l) (p : Site l × Directions) : ‖plaqMat W p‖ ≤ 1 := by
  unfold plaqMat
  have h := norm_mul_le_of_le (norm_mats_le W p.1 p.2.val.1 p.2.val.2 0)
    (norm_mul_le_of_le (norm_mats_le W p.1 p.2.val.1 p.2.val.2 1)
      (norm_mul_le_of_le (norm_mats_le W p.1 p.2.val.1 p.2.val.2 2)
        (norm_mats_le W p.1 p.2.val.1 p.2.val.2 3)))
  simpa using h

lemma norm_matsR_le (W : Configuration g l) (p : Site l × Directions) (i : Fin 4) :
    ‖matsR W p i‖ ≤ 1 := by
  fin_cases i
  · show ‖(1 : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ)‖ ≤ 1
    exact norm_one.le
  · show ‖(1 : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ)‖ ≤ 1
    exact norm_one.le
  · exact norm_plaqMat_le W p
  · show ‖(1 : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ)‖ ≤ 1
    exact norm_one.le

lemma continuous_plaqMat (p : Site l × Directions) :
    Continuous fun W : Configuration g l => plaqMat W p :=
  (TwoAxis.continuous_mats _ _ _ 0).mul ((TwoAxis.continuous_mats _ _ _ 1).mul
    ((TwoAxis.continuous_mats _ _ _ 2).mul (TwoAxis.continuous_mats _ _ _ 3)))

lemma continuous_matsR (p : Site l × Directions) (i : Fin 4) :
    Continuous fun W : Configuration g l => matsR W p i := by
  fin_cases i
  · show Continuous fun _ : Configuration g l => (1 : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ)
    exact continuous_const
  · show Continuous fun _ : Configuration g l => (1 : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ)
    exact continuous_const
  · exact continuous_plaqMat p
  · show Continuous fun _ : Configuration g l => (1 : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ)
    exact continuous_const

lemma naive_family (hF : ∀ e, F e ∈ g.lieAlgebra) :
    Family (fun k t (W : Configuration g l) => naiveE F k t W) (genBound (gensN F)) where
  deriv := fun k W t => hasDerivAt_genE (gensN F) matsN k t W
  bound := fun _ hk t W => abs_genE_le (gensN F) matsN
    (fun p i s => norm_exp_le _ (gensN_mem F hF p i) s) (fun W _ i => norm_mats_le W _ _ _ i) hk t W
  meas := fun k _ t =>
    (continuous_genE (gensN F) matsN (fun _ i => TwoAxis.continuous_mats _ _ _ i) k t).measurable

lemma base_family (hF : ∀ e, F e ∈ g.lieAlgebra) :
    Family (fun k t (W : Configuration g l) => baseE F k t W) (genBound (gensR F)) where
  deriv := fun k W t => hasDerivAt_genE (gensR F) matsR k t W
  bound := fun _ hk t W => abs_genE_le (gensR F) matsR
    (fun p i s => norm_exp_le _ (gensR_mem F hF p i) s) (fun W p i => norm_matsR_le W p i) hk t W
  meas := fun k _ t => (continuous_genE (gensR F) matsR (fun p i => continuous_matsR p i) k t).measurable

/-! #### The naive twist is the base-corner twist moved by the links -/

/-- **The naive gradient twist** `exp(t (F₁ − F₄))`, `exp(t F₂)`, none, `exp(−t F₃)` at the four corners. -/
def cornersN (hF : ∀ e, F e ∈ g.lieAlgebra) (t : ℝ) (p : Site l × Directions) : Corners g :=
  ⟨expAt (F (p.1, p.2.val.1) - F (p.1, p.2.val.2)) (g.lieAlgebra.sub_mem (hF _) (hF _)) t,
    expAt (F (p.1 + Pi.single p.2.val.1 1, p.2.val.2)) (hF _) t, 1,
    expAt (F (p.1 + Pi.single p.2.val.2 1, p.2.val.1)) (hF _) (-t)⟩

/-- **Its image**: `exp(t F₄) exp(t (F₁ − F₄)) exp(−t F₁)` at the base corner, nothing elsewhere. -/
def cornersR (hF : ∀ e, F e ∈ g.lieAlgebra) (t : ℝ) (p : Site l × Directions) : Corners g :=
  Corners.base (expAt (F (p.1, p.2.val.2)) (hF _) t
    * expAt (F (p.1, p.2.val.1) - F (p.1, p.2.val.2)) (g.lieAlgebra.sub_mem (hF _) (hF _)) t
    * expAt (F (p.1, p.2.val.1)) (hF _) (-t))

/-- The twist of the links that carries one to the other: `exp(−t F)`. -/
def linkTw (hF : ∀ e, F e ∈ g.lieAlgebra) (t : ℝ) : Site l × Axis → g.image :=
  fun e => expAt (F e) (hF e) (-t)

lemma move_naive (hF : ∀ e, F e ∈ g.lieAlgebra) (t : ℝ) (p : Site l × Directions) :
    (cornersN F hF t p).move (linkTw F hF t) (fun _ => 1) p.1 p.2.val.1 p.2.val.2
      = cornersR F hF t p := by
  refine Corners.ext ?_ ?_ ?_ ?_
  · show (expAt (F (p.1, p.2.val.2)) (hF _) (-t))⁻¹
        * expAt (F (p.1, p.2.val.1) - F (p.1, p.2.val.2)) (g.lieAlgebra.sub_mem (hF _) (hF _)) t
        * expAt (F (p.1, p.2.val.1)) (hF _) (-t)
      = expAt (F (p.1, p.2.val.2)) (hF _) t
        * expAt (F (p.1, p.2.val.1) - F (p.1, p.2.val.2)) (g.lieAlgebra.sub_mem (hF _) (hF _)) t
        * expAt (F (p.1, p.2.val.1)) (hF _) (-t)
    rw [expAt_neg (F (p.1, p.2.val.2)) (hF _) t, inv_inv]
  · show (1 : g.image)⁻¹ * expAt (F (p.1 + Pi.single p.2.val.1 1, p.2.val.2)) (hF _) t
        * expAt (F (p.1 + Pi.single p.2.val.1 1, p.2.val.2)) (hF _) (-t) = 1
    rw [inv_one, one_mul, ← expAt_add, add_neg_cancel, expAt_zero]
  · show (1 : g.image)⁻¹ * 1 * 1 = 1
    rw [inv_one, one_mul, one_mul]
  · show (expAt (F (p.1 + Pi.single p.2.val.2 1, p.2.val.1)) (hF _) (-t))⁻¹
        * expAt (F (p.1 + Pi.single p.2.val.2 1, p.2.val.1)) (hF _) (-t) * 1 = 1
    rw [mul_one, inv_mul_cancel]

lemma linkTw_one (hF : ∀ e, F e ∈ g.lieAlgebra) (Λ : Set (Site l × Axis))
    (hF0 : ∀ e, e ∉ Λ → F e = 0) (t : ℝ) : ∀ e, e ∉ Λ → linkTw F hF t e = 1 := by
  intro e he
  apply image_ext
  show (expAt (F e) (hF e) (-t)).val.val = (1 : g.image).val.val
  rw [expAt_val, hF0 e he, smul_zero, NormedSpace.exp_zero]
  rfl

lemma expAt_Pf (X : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) (hX : X ∈ g.lieAlgebra) (t : ℝ) :
    (expAt X hX t).val.val = Pf X 1 0 (t : ℂ) := by
  rw [expAt_val]
  unfold Pf
  rw [pow_zero, one_mul, Complex.ofReal_one, mul_one]

lemma expAt_neg_Pf (X : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) (hX : X ∈ g.lieAlgebra) (t : ℝ) :
    (expAt X hX (-t)).val.val = Pf (-X) 1 0 (t : ℂ) := by
  rw [expAt_val]
  unfold Pf
  rw [pow_zero, one_mul, Complex.ofReal_one, mul_one, Complex.ofReal_neg, neg_smul, smul_neg]

/-- The plaquette with the naive twist at its corners is the word with the axes of the naive twist. -/
lemma rtr_naive (hF : ∀ e, F e ∈ g.lieAlgebra) (t : ℝ) (W : Configuration g l)
    (p : Site l × Directions) :
    rtr (cornerPlaquette (cornersN F hF t p) W p.1 p.2.val.1 p.2.val.2)
      = iter ones (wordm (gensN F p) (matsN W p)) 0 0 0 0 0 t / ((g.n + 1 : ℕ) : ℝ) := by
  have hmat : (cornerPlaquette (cornersN F hF t p) W p.1 p.2.val.1 p.2.val.2).val.val
      = wordM (gensN F p) (matsN W p) 0 0 0 0 (t : ℂ) := by
    have e : (cornerPlaquette (cornersN F hF t p) W p.1 p.2.val.1 p.2.val.2).val.val
        = (expAt (F (p.1, p.2.val.1) - F (p.1, p.2.val.2))
              (g.lieAlgebra.sub_mem (hF _) (hF _)) t).val.val
          * mats W p.1 p.2.val.1 p.2.val.2 0
          * (expAt (F (p.1 + Pi.single p.2.val.1 1, p.2.val.2)) (hF _) t).val.val
          * mats W p.1 p.2.val.1 p.2.val.2 1
          * (1 : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ)
          * mats W p.1 p.2.val.1 p.2.val.2 2
          * (expAt (F (p.1 + Pi.single p.2.val.2 1, p.2.val.1)) (hF _) (-t)).val.val
          * mats W p.1 p.2.val.1 p.2.val.2 3 := rfl
    rw [e]
    simp only [expAt_neg_Pf]
    simp only [expAt_Pf]
    show _ = Pf (F (p.1, p.2.val.1) - F (p.1, p.2.val.2)) 1 0 (t : ℂ) * mats W p.1 p.2.val.1 p.2.val.2 0
        * Pf (F (p.1 + Pi.single p.2.val.1 1, p.2.val.2)) 1 0 (t : ℂ) * mats W p.1 p.2.val.1 p.2.val.2 1
        * Pf 0 1 0 (t : ℂ) * mats W p.1 p.2.val.1 p.2.val.2 2
        * Pf (-F (p.1 + Pi.single p.2.val.2 1, p.2.val.1)) 1 0 (t : ℂ) * mats W p.1 p.2.val.1 p.2.val.2 3
    rw [Pf_gen_zero]
  unfold rtr
  rw [hmat]
  rfl

/-- The plaquette with the three exponentials at its base corner is the word with the three axes side by
side. -/
lemma rtr_base (hF : ∀ e, F e ∈ g.lieAlgebra) (t : ℝ) (W : Configuration g l)
    (p : Site l × Directions) :
    rtr (cornerPlaquette (cornersR F hF t p) W p.1 p.2.val.1 p.2.val.2)
      = iter ones (wordm (gensR F p) (matsR W p)) 0 0 0 0 0 t / ((g.n + 1 : ℕ) : ℝ) := by
  have hmat : (cornerPlaquette (cornersR F hF t p) W p.1 p.2.val.1 p.2.val.2).val.val
      = wordM (gensR F p) (matsR W p) 0 0 0 0 (t : ℂ) := by
    have e : (cornerPlaquette (cornersR F hF t p) W p.1 p.2.val.1 p.2.val.2).val.val
        = ((expAt (F (p.1, p.2.val.2)) (hF _) t).val.val
            * (expAt (F (p.1, p.2.val.1) - F (p.1, p.2.val.2))
                (g.lieAlgebra.sub_mem (hF _) (hF _)) t).val.val
            * (expAt (F (p.1, p.2.val.1)) (hF _) (-t)).val.val)
          * mats W p.1 p.2.val.1 p.2.val.2 0
          * (1 : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ)
          * mats W p.1 p.2.val.1 p.2.val.2 1
          * (1 : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ)
          * mats W p.1 p.2.val.1 p.2.val.2 2
          * (1 : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ)
          * mats W p.1 p.2.val.1 p.2.val.2 3 := rfl
    rw [e]
    simp only [expAt_neg_Pf]
    simp only [expAt_Pf]
    show _ = Pf (F (p.1, p.2.val.2)) 1 0 (t : ℂ) * 1
        * Pf (F (p.1, p.2.val.1) - F (p.1, p.2.val.2)) 1 0 (t : ℂ) * 1
        * Pf (-F (p.1, p.2.val.1)) 1 0 (t : ℂ) * plaqMat W p * Pf 0 1 0 (t : ℂ) * 1
    rw [Pf_gen_zero]
    unfold plaqMat
    simp only [mul_one, mul_assoc]
  unfold rtr
  rw [hmat]
  rfl

lemma naiveE_eq (hF : ∀ e, F e ∈ g.lieAlgebra) (t : ℝ) (W : Configuration g l) :
    naiveE F 0 t W = cornerEnergy (cornersN F hF t) W := by
  unfold naiveE genE cornerEnergy
  rw [if_pos rfl]
  simp only [rtr_naive F hF]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

lemma baseE_eq (hF : ∀ e, F e ∈ g.lieAlgebra) (t : ℝ) (W : Configuration g l) :
    baseE F 0 t W = cornerEnergy (cornersR F hF t) W := by
  unfold baseE genE cornerEnergy
  rw [if_pos rfl]
  simp only [rtr_base F hF]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

/-- At no twist the energy of the naive twist is the Wilson energy. -/
lemma naiveE_zero (hF : ∀ e, F e ∈ g.lieAlgebra) (W : Configuration g l) :
    naiveE F 0 0 W = wilsonEnergy W := by
  rw [naiveE_eq F hF, ← twistEnergy_one, ← cornerEnergy_base]
  congr 1
  funext p
  unfold cornersN Corners.base
  simp only [neg_zero, expAt_zero]

lemma baseE_zero (hF : ∀ e, F e ∈ g.lieAlgebra) (W : Configuration g l) :
    baseE F 0 0 W = wilsonEnergy W := by
  rw [baseE_eq F hF, ← twistEnergy_one, ← cornerEnergy_base]
  congr 1
  funext p
  unfold cornersR
  simp only [neg_zero, expAt_zero, mul_one]

/-- **The naive gradient twist and the twist at the base corner have the same partition function**, at every
value of the parameter: one is the other moved by a twist of the free links (`CornerTwist.cornerZ_free`). -/
theorem Z_naive_eq_base (Λ : Set (Site l × Axis)) [DecidablePred (· ∈ Λ)] (β : ℝ)
    (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsMulLeftInvariant]
    [haar.IsMulRightInvariant] (hF : ∀ e, F e ∈ g.lieAlgebra) (hF0 : ∀ e, e ∉ Λ → F e = 0)
    (V : Configuration g l) (t : ℝ) :
    ∫ W, Real.exp (-β * naiveE F 0 t W) ∂pinnedLaw Λ haar V
      = ∫ W, Real.exp (-β * baseE F 0 t W) ∂pinnedLaw Λ haar V := by
  have h := cornerZ_free Λ β haar (γ := linkTw F hF t) (δ := fun _ => 1) (linkTw_one F hF Λ hF0 t)
    (fun _ _ => rfl) V (cornersN F hF t)
  have hm : (fun p : Site l × Directions =>
      (cornersN F hF t p).move (linkTw F hF t) (fun _ => 1) p.1 p.2.val.1 p.2.val.2)
        = cornersR F hF t := funext (move_naive F hF t)
  rw [hm] at h
  unfold cornerZ at h
  simp only [naiveE_eq F hF, baseE_eq F hF]
  exact h.symm

/-! #### The derivatives at the base corner, at no twist -/

/-- The real trace of a matrix at the base point of every plaquette, summed over the plaquettes. -/
def baseTr (M : Site l × Directions → Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ)
    (W : Configuration g l) : ℝ :=
  ∑ p : Site l × Directions, tr6 (M p * plaqMat W p) / ((g.n + 1 : ℕ) : ℝ)

/-- **The `k`-th moment of the word at the base corner** of a plaquette: `tm` with `P = F₄`, `Q = F₁`. -/
def jet (k : ℕ) (p : Site l × Directions) : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ :=
  tm (F (p.1, p.2.val.2)) (F (p.1, p.2.val.1) - F (p.1, p.2.val.2)) (-F (p.1, p.2.val.1)) k 0 0 0

lemma baseE_pos {k : ℕ} (hk : k ≠ 0) (W : Configuration g l) :
    baseE F k 0 W = -baseTr (jet F k) W := by
  unfold baseE genE baseTr
  rw [if_neg hk, zero_sub]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [iter_base (gensR F p) (matsR W p) rfl rfl rfl rfl k 0 0 0]
  rfl

lemma jet_one (p : Site l × Directions) : jet F 1 p = 0 := tm_one _ _

lemma jet_two (p : Site l × Directions) :
    jet F 2 p = br (F (p.1, p.2.val.2)) (F (p.1, p.2.val.1)) := tm_two _ _

lemma baseTr_zero (W : Configuration g l) :
    baseTr (fun _ : Site l × Directions => (0 : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ)) W = 0 := by
  simp [baseTr, tr6_zero]

/-- **The fourth derivative of the weight along the naive gradient twist**, divided by the weight, at no twist:
the Bell polynomial in the derivatives of `−β · energy`. Its mean is the fourth response to the naive twist. -/
def fourthObs (β : ℝ) (W : Configuration g l) : ℝ :=
  -β * naiveE F 4 0 W + β ^ 2 * (4 * (naiveE F 1 0 W * naiveE F 3 0 W) + 3 * naiveE F 2 0 W ^ 2)
    - 6 * β ^ 3 * (naiveE F 1 0 W ^ 2 * naiveE F 2 0 W) + β ^ 4 * naiveE F 1 0 W ^ 4

lemma wt_naive_four (hF : ∀ e, F e ∈ g.lieAlgebra) (β : ℝ) (W : Configuration g l) :
    wt β (fun k t (W : Configuration g l) => naiveE F k t W) 4 0 W
      = fourthObs F β W * Real.exp (-β * wilsonEnergy W) := by
  show (-β * naiveE F 4 0 W + β ^ 2 * (4 * (naiveE F 1 0 W * naiveE F 3 0 W) + 3 * naiveE F 2 0 W ^ 2)
    - 6 * β ^ 3 * (naiveE F 1 0 W ^ 2 * naiveE F 2 0 W) + β ^ 4 * naiveE F 1 0 W ^ 4)
      * Real.exp (-β * naiveE F 0 0 W) = _
  rw [naiveE_zero F hF]
  rfl

lemma wt_base_four (hF : ∀ e, F e ∈ g.lieAlgebra) (β : ℝ) (W : Configuration g l) :
    wt β (fun k t (W : Configuration g l) => baseE F k t W) 4 0 W
      = (β * baseTr (jet F 4) W + 3 * β ^ 2 * baseTr (jet F 2) W ^ 2)
          * Real.exp (-β * wilsonEnergy W) := by
  show (-β * baseE F 4 0 W + β ^ 2 * (4 * (baseE F 1 0 W * baseE F 3 0 W) + 3 * baseE F 2 0 W ^ 2)
    - 6 * β ^ 3 * (baseE F 1 0 W ^ 2 * baseE F 2 0 W) + β ^ 4 * baseE F 1 0 W ^ 4)
      * Real.exp (-β * baseE F 0 0 W) = _
  have hj1 : baseTr (jet F 1) W = 0 := by
    have hj : jet F 1 = fun _ => 0 := funext (jet_one F)
    rw [hj, baseTr_zero]
  rw [baseE_zero F hF, baseE_pos F (by norm_num : (1 : ℕ) ≠ 0) W,
    baseE_pos F (by norm_num : (2 : ℕ) ≠ 0) W, baseE_pos F (by norm_num : (3 : ℕ) ≠ 0) W,
    baseE_pos F (by norm_num : (4 : ℕ) ≠ 0) W, hj1]
  ring

/-- **The fourth-order identity of a twist of the links** (the counterpart of their `fourthResponse_gauge`).
For `F` on the links with values in the Lie algebra, zero off the free links, and a measure on the group
invariant on both sides: under the law of the pinned cell, the mean of the fourth derivative of the weight along
the naive gradient twist is the mean of `β` times the fourth moment at the base corner plus `3 β²` times the
square of the commutator `[F₄, F₁]` at the base corner. -/
theorem fourth_noncommuting (Λ : Set (Site l × Axis)) [DecidablePred (· ∈ Λ)] (β : ℝ)
    (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsMulLeftInvariant]
    [haar.IsMulRightInvariant] (hF : ∀ e, F e ∈ g.lieAlgebra) (hF0 : ∀ e, e ∉ Λ → F e = 0)
    (V : Configuration g l) :
    ∫ W, fourthObs F β W * Real.exp (-β * wilsonEnergy W) ∂pinnedLaw Λ haar V
      = ∫ W, (β * baseTr (jet F 4) W + 3 * β ^ 2 * baseTr (jet F 2) W ^ 2)
          * Real.exp (-β * wilsonEnergy W) ∂pinnedLaw Λ haar V := by
  have h := Gint_eq_of_eq (pinnedLaw Λ haar V) (naive_family F hF) (base_family F hF) (β := β)
    (fun t => Z_naive_eq_base F Λ β haar hF hF0 V t) 4 le_rfl 0
  unfold Gint at h
  simp only [wt_naive_four F hF, wt_base_four F hF] at h
  exact h

/-- The integrals of the naive family are the successive derivatives of the partition function of the naive
twist. -/
theorem naive_response_deriv (Λ : Set (Site l × Axis)) [DecidablePred (· ∈ Λ)] (β : ℝ)
    (haar : Measure g.image) [IsProbabilityMeasure haar] (hF : ∀ e, F e ∈ g.lieAlgebra)
    (V : Configuration g l) {k : ℕ} (hk : k < 4) (t : ℝ) :
    HasDerivAt (Gint (pinnedLaw Λ haar V) β (fun k t (W : Configuration g l) => naiveE F k t W) k)
      (Gint (pinnedLaw Λ haar V) β (fun k t (W : Configuration g l) => naiveE F k t W) (k + 1) t) t :=
  hasDerivAt_Gint _ (naive_family F hF) β hk t

/-- The first of them is the partition function of the naive corner twist. -/
theorem naive_response_zero (Λ : Set (Site l × Axis)) [DecidablePred (· ∈ Λ)] (β : ℝ)
    (haar : Measure g.image) [IsProbabilityMeasure haar] (hF : ∀ e, F e ∈ g.lieAlgebra)
    (V : Configuration g l) (t : ℝ) :
    Gint (pinnedLaw Λ haar V) β (fun k t (W : Configuration g l) => naiveE F k t W) 0 t
      = cornerZ β (pinnedLaw Λ haar V) (cornersN F hF t) := by
  unfold Gint cornerZ
  refine integral_congr_ae (ae_of_all _ fun W => ?_)
  show 1 * Real.exp (-β * naiveE F 0 t W) = Real.exp (-β * cornerEnergy (cornersN F hF t) W)
  rw [one_mul, naiveE_eq F hF]

/-- The fifth is the mean of `fourthObs`: the fourth response. -/
theorem naive_response_four (Λ : Set (Site l × Axis)) [DecidablePred (· ∈ Λ)] (β : ℝ)
    (haar : Measure g.image) [IsProbabilityMeasure haar] (hF : ∀ e, F e ∈ g.lieAlgebra)
    (V : Configuration g l) :
    Gint (pinnedLaw Λ haar V) β (fun k t (W : Configuration g l) => naiveE F k t W) 4 0
      = ∫ W, fourthObs F β W * Real.exp (-β * wilsonEnergy W) ∂pinnedLaw Λ haar V := by
  unfold Gint
  simp only [wt_naive_four F hF]

/-! #### One axis, and the plane of a triple -/

variable (A B : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) (f h : Site l × Axis → ℝ)

/-- **Along one axis the fourth response vanishes** (their `fourthResponse_axisGradient`). -/
theorem fourth_axis (Λ : Set (Site l × Axis)) [DecidablePred (· ∈ Λ)] (β : ℝ)
    (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsMulLeftInvariant]
    [haar.IsMulRightInvariant] (hA : A ∈ g.lieAlgebra) (hf : ∀ e, e ∉ Λ → f e = 0)
    (V : Configuration g l) :
    ∫ W, fourthObs (fun e => f e • A) β W * Real.exp (-β * wilsonEnergy W) ∂pinnedLaw Λ haar V = 0 := by
  rw [fourth_noncommuting (fun e => f e • A) Λ β haar (fun e => g.lieAlgebra.smul_mem _ hA)
    (fun e he => by rw [hf e he, zero_smul]) V]
  have h2 : jet (fun e : Site l × Axis => f e • A) 2 = fun _ => 0 := funext fun p => by
    rw [jet_two]
    exact br_axis A _ _
  have h4 : jet (fun e : Site l × Axis => f e • A) 4 = fun _ => 0 := funext fun p =>
    tm_four_of_comm _ _ (br_axis A _ _)
  rw [h2, h4]
  simp [baseTr_zero]

/-- A function on the links with values in the plane of `A` and `B`: `f A + h B`. -/
def planeF : Site l × Axis → Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ := fun e => f e • A + h e • B

lemma planeF_mem (hA : A ∈ g.lieAlgebra) (hB : B ∈ g.lieAlgebra) (e : Site l × Axis) :
    planeF A B f h e ∈ g.lieAlgebra :=
  g.lieAlgebra.add_mem (g.lieAlgebra.smul_mem _ hA) (g.lieAlgebra.smul_mem _ hB)

lemma planeF_zero {Λ : Set (Site l × Axis)} (hf : ∀ e, e ∉ Λ → f e = 0) (hh : ∀ e, e ∉ Λ → h e = 0)
    (e : Site l × Axis) (he : e ∉ Λ) : planeF A B f h e = 0 := by
  unfold planeF
  rw [hf e he, hh e he, zero_smul, zero_smul, add_zero]

/-- The quadratic form of `f` and `h` on the two links at the base point that the nested brackets leave. -/
def quad (κ₁ κ₂ : ℝ) (f h : Site l × Axis → ℝ) (p : Site l × Directions) : ℝ :=
  κ₁ * (f (p.1, p.2.val.2) ^ 2 + f (p.1, p.2.val.2) * f (p.1, p.2.val.1) + f (p.1, p.2.val.1) ^ 2)
    + κ₂ * (h (p.1, p.2.val.2) ^ 2 + h (p.1, p.2.val.2) * h (p.1, p.2.val.1) + h (p.1, p.2.val.1) ^ 2)

/-- **The commutator form with the square of the wedge and the square of the commutator**:
`Σ_p (f ∧ h)(p)² · Re tr([A, B]² · plaquette_p) / N`. -/
def wedgeE2 (W : Configuration g l) : ℝ :=
  ∑ p : Site l × Directions,
    wedge f h p ^ 2 * tr6 (br A B * br A B * plaqMat W p) / ((g.n + 1 : ℕ) : ℝ)

/-- The term odd in `h`: the wedge times the quadratic form, against the commutator at the base point. -/
def oddE (κ₁ κ₂ : ℝ) (W : Configuration g l) : ℝ :=
  ∑ p : Site l × Directions,
    wedge f h p * quad κ₁ κ₂ f h p * commBase A B W p / ((g.n + 1 : ℕ) : ℝ)

lemma jet_two_plane (p : Site l × Directions) :
    jet (planeF A B f h) 2 p = (-wedge f h p) • br A B := by
  rw [jet_two]
  unfold planeF
  rw [br_plane]
  congr 1
  unfold wedge
  ring

lemma jet_four_plane {κ₁ κ₂ : ℝ} (hT : Triple A B κ₁ κ₂) (p : Site l × Directions) :
    jet (planeF A B f h) 4 p
      = (3 * wedge f h p ^ 2) • (br A B * br A B) + (wedge f h p * quad κ₁ κ₂ f h p) • br A B := by
  unfold jet planeF
  rw [tm_four_plane hT]
  unfold wedge quad
  module

lemma baseTr_two_plane (W : Configuration g l) :
    baseTr (jet (planeF A B f h) 2) W = -wedgeE A B f h W := by
  unfold baseTr wedgeE
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [jet_two_plane, smul_mul_assoc, tr6_smul]
  show -wedge f h p * tr6 (br A B * plaqMat W p) / ((g.n + 1 : ℕ) : ℝ)
    = -(wedge f h p * tr6 (br A B * plaqMat W p) / ((g.n + 1 : ℕ) : ℝ))
  ring

lemma baseTr_four_plane {κ₁ κ₂ : ℝ} (hT : Triple A B κ₁ κ₂) (W : Configuration g l) :
    baseTr (jet (planeF A B f h) 4) W = 3 * wedgeE2 A B f h W + oddE A B f h κ₁ κ₂ W := by
  unfold baseTr wedgeE2 oddE
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [jet_four_plane A B f h hT, add_mul, smul_mul_assoc, smul_mul_assoc, tr6_add, tr6_smul, tr6_smul]
  show (3 * wedge f h p ^ 2 * tr6 (br A B * br A B * plaqMat W p)
      + wedge f h p * quad κ₁ κ₂ f h p * tr6 (br A B * plaqMat W p)) / ((g.n + 1 : ℕ) : ℝ)
    = 3 * (wedge f h p ^ 2 * tr6 (br A B * br A B * plaqMat W p) / ((g.n + 1 : ℕ) : ℝ))
      + wedge f h p * quad κ₁ κ₂ f h p * tr6 (br A B * plaqMat W p) / ((g.n + 1 : ℕ) : ℝ)
  ring

/-- **The fourth response in the plane of a triple.** -/
theorem fourth_plane (Λ : Set (Site l × Axis)) [DecidablePred (· ∈ Λ)] (β : ℝ)
    (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsMulLeftInvariant]
    [haar.IsMulRightInvariant] (hA : A ∈ g.lieAlgebra) (hB : B ∈ g.lieAlgebra) {κ₁ κ₂ : ℝ}
    (hT : Triple A B κ₁ κ₂) (hf : ∀ e, e ∉ Λ → f e = 0) (hh : ∀ e, e ∉ Λ → h e = 0)
    (V : Configuration g l) :
    ∫ W, fourthObs (planeF A B f h) β W * Real.exp (-β * wilsonEnergy W) ∂pinnedLaw Λ haar V
      = ∫ W, (3 * β * wedgeE2 A B f h W + β * oddE A B f h κ₁ κ₂ W + 3 * β ^ 2 * wedgeE A B f h W ^ 2)
          * Real.exp (-β * wilsonEnergy W) ∂pinnedLaw Λ haar V := by
  rw [fourth_noncommuting (planeF A B f h) Λ β haar (planeF_mem A B f h hA hB)
    (planeF_zero A B f h hf hh) V]
  refine integral_congr_ae (ae_of_all _ fun W => ?_)
  show (β * baseTr (jet (planeF A B f h) 4) W + 3 * β ^ 2 * baseTr (jet (planeF A B f h) 2) W ^ 2)
      * Real.exp (-β * wilsonEnergy W)
    = (3 * β * wedgeE2 A B f h W + β * oddE A B f h κ₁ κ₂ W + 3 * β ^ 2 * wedgeE A B f h W ^ 2)
      * Real.exp (-β * wilsonEnergy W)
  rw [baseTr_two_plane, baseTr_four_plane A B f h hT]
  ring

lemma integrable_plane (Λ : Set (Site l × Axis)) [DecidablePred (· ∈ Λ)] (β : ℝ)
    (haar : Measure g.image) [IsProbabilityMeasure haar] (hA : A ∈ g.lieAlgebra) (hB : B ∈ g.lieAlgebra)
    {κ₁ κ₂ : ℝ} (hT : Triple A B κ₁ κ₂) (V : Configuration g l) :
    Integrable (fun W => (3 * β * wedgeE2 A B f h W + β * oddE A B f h κ₁ κ₂ W
        + 3 * β ^ 2 * wedgeE A B f h W ^ 2) * Real.exp (-β * wilsonEnergy W))
      (pinnedLaw Λ haar V) := by
  have hi := integrable_wt (pinnedLaw Λ haar V)
    (base_family (planeF A B f h) (planeF_mem A B f h hA hB)) β 4 0
  refine hi.congr (ae_of_all _ fun W => ?_)
  show wt β (fun k t (W : Configuration g l) => baseE (planeF A B f h) k t W) 4 0 W
    = (3 * β * wedgeE2 A B f h W + β * oddE A B f h κ₁ κ₂ W + 3 * β ^ 2 * wedgeE A B f h W ^ 2)
      * Real.exp (-β * wilsonEnergy W)
  rw [wt_base_four (planeF A B f h) (planeF_mem A B f h hA hB), baseTr_two_plane,
    baseTr_four_plane A B f h hT]
  ring

lemma wedge_neg (p : Site l × Directions) : wedge f (fun e => -h e) p = -wedge f h p := by
  unfold wedge
  ring

lemma quad_neg (κ₁ κ₂ : ℝ) (p : Site l × Directions) :
    quad κ₁ κ₂ f (fun e => -h e) p = quad κ₁ κ₂ f h p := by
  unfold quad
  ring

lemma wedgeE_neg (W : Configuration g l) : wedgeE A B f (fun e => -h e) W = -wedgeE A B f h W := by
  unfold wedgeE
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [wedge_neg]
  ring

lemma wedgeE2_neg (W : Configuration g l) : wedgeE2 A B f (fun e => -h e) W = wedgeE2 A B f h W := by
  unfold wedgeE2
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [wedge_neg, neg_sq]

lemma oddE_neg (κ₁ κ₂ : ℝ) (W : Configuration g l) :
    oddE A B f (fun e => -h e) κ₁ κ₂ W = -oddE A B f h κ₁ κ₂ W := by
  unfold oddE
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [wedge_neg, quad_neg]
  ring

/-- **The fourth-order identity in the plane of a triple** (the counterpart of their
`fourthResponse_plane_even`). The fourth response to the naive twist of `f A + h B`, added to that of
`f A − h B`, is six times the second response to the commutator form: the wedge `f ∧ h` times `[A, B]` at the
base corner of every plaquette. -/
theorem fourth_plane_even (Λ : Set (Site l × Axis)) [DecidablePred (· ∈ Λ)] (β : ℝ)
    (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsMulLeftInvariant]
    [haar.IsMulRightInvariant] (hA : A ∈ g.lieAlgebra) (hB : B ∈ g.lieAlgebra) {κ₁ κ₂ : ℝ}
    (hT : Triple A B κ₁ κ₂) (hf : ∀ e, e ∉ Λ → f e = 0) (hh : ∀ e, e ∉ Λ → h e = 0)
    (V : Configuration g l) :
    ∫ W, fourthObs (planeF A B f h) β W * Real.exp (-β * wilsonEnergy W) ∂pinnedLaw Λ haar V
        + ∫ W, fourthObs (planeF A B f (fun e => -h e)) β W * Real.exp (-β * wilsonEnergy W)
            ∂pinnedLaw Λ haar V
      = 6 * ∫ W, (β * wedgeE2 A B f h W + β ^ 2 * wedgeE A B f h W ^ 2)
          * Real.exp (-β * wilsonEnergy W) ∂pinnedLaw Λ haar V := by
  have hh' : ∀ e, e ∉ Λ → (fun e => -h e) e = 0 := fun e he => by
    show -h e = 0
    rw [hh e he, neg_zero]
  rw [fourth_plane A B f h Λ β haar hA hB hT hf hh V,
    fourth_plane A B f (fun e => -h e) Λ β haar hA hB hT hf hh' V,
    ← integral_add (integrable_plane A B f h Λ β haar hA hB hT V)
      (integrable_plane A B f (fun e => -h e) Λ β haar hA hB hT V),
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun W => ?_)
  show (3 * β * wedgeE2 A B f h W + β * oddE A B f h κ₁ κ₂ W + 3 * β ^ 2 * wedgeE A B f h W ^ 2)
        * Real.exp (-β * wilsonEnergy W)
      + (3 * β * wedgeE2 A B f (fun e => -h e) W + β * oddE A B f (fun e => -h e) κ₁ κ₂ W
          + 3 * β ^ 2 * wedgeE A B f (fun e => -h e) W ^ 2) * Real.exp (-β * wilsonEnergy W)
    = 6 * ((β * wedgeE2 A B f h W + β ^ 2 * wedgeE A B f h W ^ 2) * Real.exp (-β * wilsonEnergy W))
  rw [wedgeE2_neg, oddE_neg, wedgeE_neg]
  ring

end cell

end

end FourthWard

end YangMills
