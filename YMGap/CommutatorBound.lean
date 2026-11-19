import YMGap.FourthWard

/-!
# The bound on the second response to a commutator form (2026-11-18)

Tom, 2026-11-18: "Yes, the bound" (their `commutatorForm_bound`, carried over to the corner twists of the lattice
law).

## Their bound, in three steps

In `openai-math/lean/OAI/Probability/ClassicalON/` (`SecondBound.lean`, `SecondGauge.lean`):

* `complexSecondResponse_upper`: the second response along the third axis `C` to any profile `u` on the bonds is
  bounded below, `−S(u, u) ≤ β Σ_e |u_e|²`. The square of the first derivative is dropped; the second derivative
  is bounded term by term.
* `secondAxisResponse_gradient_diag`: adding the gradient of a function on the sites to the profile does not
  change the second response, `S(u + dφ, u + dφ) = S(u, u)`, because twists along one axis commute and the
  gradient is exact (`Z_axis_add_gradient`).
* `commutatorForm_adjust`: the commutator form `½ (f_x g_y − g_x f_y)` plus the gradient of `½ f g` is the mean
  of `f` over the bond times the gradient of `g`.

Together (`commutatorForm_bound_left`): `−S(Q, Q) ≤ β ‖f‖² Σ |dg|²`, and with `f`, `g` exchanged the minimum of
the two (`commutatorForm_bound`).

## What carries over, and where

A corner twist along one axis `C` is a real number at each corner of each plaquette (`axE`: the energy of the
twist `exp(t u C)` and its derivatives; `secondResp`: the second derivative of the partition function at no
twist).

* **The first step carries over as it stands** (`secondResp_lower`): for `β ≥ 0`,
  `−S(u) ≤ β ‖C‖² Σ_p (Σ_corners |u|)² · Z`, with no hypothesis on `C`. The constant uses
  `|Re tr M| ≤ N ‖M‖` (`abs_tr6_le`).
* **The second step carries over as it stands** (`secondResp_add_exact`), for `C` in the Lie algebra: the speeds
  of an exact twist are `exactSp φ ψ = (φ₁ − φ₄, φ₂ − ψ₁, ψ₃ − ψ₂, ψ₄ − φ₃)` for a twist `exp(tφC)` of the links
  on the left and `exp(tψC)` on the right (`move_axis_two`), and adding them does not change the second response.
* **The third step needs the commutator form at every corner.** With `φ = ψ = ½ f h` the exact speeds are the
  differences of `½ f h` between the two links that meet at each corner, in the order of the plaquette. For the
  cross form of `f` and `h` between those two links (`crossSp`, `commSp = ½ crossSp`) the identity is theirs
  (`comm_adjust`): commutator form + exact = (mean of `f` at the corner) × (difference of `h` at the corner). So
  **`comm_bound`** (their `commutatorForm_bound`):

    `−S(commSp f h) ≤ β ‖C‖² · min(F² Σ_p (Σ_corners |dh|)², H² Σ_p (Σ_corners |df|)²) · Z`

  for `|f| ≤ F`, `|h| ≤ H`, both zero off the free links.

## The form at the base corner alone

`FourthWard.lean` twists the links on the left only; the fourth response it computes is the second response to
the wedge `f ∧ h` at the base corner of each plaquette and nothing at the other three
(`secondResp_wedge`: the right side of `fourth_plane_even` is `6 · secondResp` of `baseSp (wedge f h)`).

* The first step gives a bound (`fourth_plane_even_lower`, `sum_wedge_sq_le`):

    `−(fourth response of (f, h) + of (f, −h)) ≤ 6 β ‖[A, B]‖² Σ_p (f ∧ h)(p)² · Z`,
    `Σ_p (f ∧ h)(p)² ≤ 2 (H² Σ_p (f₁ − f₄)² + F² Σ_p (h₁ − h₄)²)`:

  both terms, not the smaller of the two.
* The trade of one term for the other is not available there: **`exact_base_only`**, an exact twist whose
  speeds vanish at the second, third and fourth corner of every plaquette vanishes at the base corner too. The
  minimum needs the two-sided twist (each link conjugated by its own element, `γ = δ`), whose naive twist has a
  difference at every corner and whose commutator form is `commSp`.

## What is not here

* **The fourth-order identity of the two-sided twist.** `fourth_noncommuting` is written for the left twist. For
  the twist `U_e ↦ e^{tF_e} U_e e^{−tF_e}` the image has the word `e^{tF_prev} e^{t(F_next − F_prev)} e^{−tF_next}`
  at each of the four corners (twelve exponentials); its fourth response is not written, so `commSp` is not yet
  joined to a fourth response. (Same day, `TwoSidedWard.lean`: written; the even fourth response of the two-sided
  twist in the plane of a triple is `24 · secondResp` of `commSp`, and `comm_bound` bounds it below.)
* Complex profiles (theirs are complex, for the modes of `rotation_family_bound`) and the bound for a family.
* The gain; a lower bound on the stiffness; decorrelation and the doubling bound. `FamilyBlockStart` is not
  reduced. No door uses this file (since: by `dag/graph.jsonl` twelve of its lemmas, among them `abs_tr6_le`,
  `continuous_axE`, `integrable_wilson` and `norm_trace_le_opNorm`, are used by the door
  `StiffnessIteration.jointExistenceWithGap_of_iterationByGroup`).
-/

namespace YangMills

namespace CommutatorBound

open MeasureTheory

noncomputable section

/-! ### 1. The trace against the operator norm; the word at no twist -/

section matrices

open scoped Matrix.Norms.L2Operator
open TwistCalculus CommutatorForm FourthWard

variable {n : ℕ}

/-- An entry of a matrix is at most its operator norm. -/
lemma norm_entry_le_opNorm (M : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) : ‖M i j‖ ≤ ‖M‖ := by
  have h := Matrix.l2_opNorm_mulVec M (EuclideanSpace.single j (1 : ℂ))
  have hx : ‖(EuclideanSpace.single j (1 : ℂ) : EuclideanSpace ℂ (Fin n))‖ = 1 := by simp
  rw [hx, mul_one] at h
  have h2 := PiLp.norm_apply_le
    ((EuclideanSpace.equiv (Fin n) ℂ).symm (M.mulVec (EuclideanSpace.single j (1 : ℂ)).ofLp)) i
  refine le_trans (le_of_eq ?_) (h2.trans h)
  simp

/-- The trace is at most the size times the operator norm. -/
lemma norm_trace_le_opNorm (M : Matrix (Fin n) (Fin n) ℂ) : ‖M.trace‖ ≤ (n : ℝ) * ‖M‖ := by
  calc ‖M.trace‖ = ‖∑ i, M i i‖ := rfl
    _ ≤ ∑ i, ‖M i i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin n, ‖M‖ := Finset.sum_le_sum fun i _ => norm_entry_le_opNorm M i i
    _ = (n : ℝ) * ‖M‖ := by simp

lemma abs_tr6_le (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) : |tr6 M| ≤ ((n + 1 : ℕ) : ℝ) * ‖M‖ :=
  (Complex.abs_re_le_norm _).trans (norm_trace_le_opNorm M)

/-- The word at no twist is bounded by the norms of the axes, each at its own place. -/
lemma abs_wordm_zero_le (X U : Fin 4 → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (hU : ∀ i, ‖U i‖ ≤ 1)
    (a b c d : ℕ) :
    |wordm X U a b c d 0|
      ≤ ((n + 1 : ℕ) : ℝ) * (‖X 0‖ ^ a * ‖X 1‖ ^ b * ‖X 2‖ ^ c * ‖X 3‖ ^ d) := by
  rw [wordm_zero]
  refine (abs_tr6_le _).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  have h := norm_mul_le_of_le (norm_mul_le_of_le (norm_mul_le_of_le (norm_mul_le_of_le
    (norm_mul_le_of_le (norm_mul_le_of_le (norm_mul_le_of_le (norm_pow_le (X 0) a) (hU 0))
      (norm_pow_le (X 1) b)) (hU 1)) (norm_pow_le (X 2) c)) (hU 2)) (norm_pow_le (X 3) d)) (hU 3)
  refine h.trans (le_of_eq ?_)
  ring

/-- **A bound on every derivative with the size of each place kept apart**: the `k`-th derivative is at most the
`k`-th power of the sum of the sizes. -/
theorem abs_iter_ones_le (m : ℕ → ℕ → ℕ → ℕ → ℝ → ℝ) (t : ℝ) {K x0 x1 x2 x3 : ℝ}
    (hm : ∀ a b c d, |m a b c d t| ≤ K * (x0 ^ a * x1 ^ b * x2 ^ c * x3 ^ d)) :
    ∀ k a b c d, |iter ones m k a b c d t|
      ≤ K * (x0 ^ a * x1 ^ b * x2 ^ c * x3 ^ d) * (x0 + x1 + x2 + x3) ^ k
  | 0, a, b, c, d => by
      show |m a b c d t| ≤ _
      rw [pow_zero, mul_one]
      exact hm a b c d
  | k + 1, a, b, c, d => by
      have ha := abs_iter_ones_le m t hm k (a + 1) b c d
      have hb := abs_iter_ones_le m t hm k a (b + 1) c d
      have hc := abs_iter_ones_le m t hm k a b (c + 1) d
      have hd := abs_iter_ones_le m t hm k a b c (d + 1)
      have hs : |iter ones m (k + 1) a b c d t|
          ≤ |iter ones m k (a + 1) b c d t| + |iter ones m k a (b + 1) c d t|
            + |iter ones m k a b (c + 1) d t| + |iter ones m k a b c (d + 1) t| := by
        show |ones 0 * iter ones m k (a + 1) b c d t + ones 1 * iter ones m k a (b + 1) c d t
          + ones 2 * iter ones m k a b (c + 1) d t + ones 3 * iter ones m k a b c (d + 1) t| ≤ _
        rw [show ones 0 = 1 from rfl]
        simp only [one_mul]
        exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
          (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
      refine hs.trans ((add_le_add (add_le_add (add_le_add ha hb) hc) hd).trans (le_of_eq ?_))
      ring

lemma abs_iter_wordm_zero_le (X U : Fin 4 → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hU : ∀ i, ‖U i‖ ≤ 1) (k : ℕ) :
    |iter ones (wordm X U) k 0 0 0 0 0|
      ≤ ((n + 1 : ℕ) : ℝ) * (‖X 0‖ + ‖X 1‖ + ‖X 2‖ + ‖X 3‖) ^ k := by
  have h := abs_iter_ones_le (wordm X U) 0 (fun a b c d => abs_wordm_zero_le X U hU a b c d) k 0 0 0 0
  simpa using h

/-- With an axis at the first place only, the first derivative at no twist. -/
lemma iter_one_single (X U : Fin 4 → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (h1 : X 1 = 0)
    (h2 : X 2 = 0) (h3 : X 3 = 0) :
    iter ones (wordm X U) 1 0 0 0 0 0 = tr6 (X 0 * (U 0 * (U 1 * (U 2 * U 3)))) := by
  simp only [iter, wordm_zero, h1, h2, h3]
  simp [tr6_zero, mul_assoc]

/-- With an axis at the first place only, the second derivative at no twist. -/
lemma iter_two_single (X U : Fin 4 → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (h1 : X 1 = 0)
    (h2 : X 2 = 0) (h3 : X 3 = 0) :
    iter ones (wordm X U) 2 0 0 0 0 0 = tr6 (X 0 ^ 2 * (U 0 * (U 1 * (U 2 * U 3)))) := by
  simp only [iter, wordm_zero, h1, h2, h3]
  simp [tr6_zero, mul_assoc]

end matrices

/-! ### 2. Corner twists along one axis, and their second response -/

section cell

open scoped Matrix.Norms.L2Operator
open TwistCalculus CornerTwist PinnedStiffness CommutatorForm FourthWard

variable {g : GaugeGroup} {l : ℕ+}

/-- At no twist the energy of any family of words between the four links is the Wilson energy. -/
lemma genE_zero (X : Site l × Directions → Fin 4 → Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ)
    (W : Configuration g l) : genE X matsN 0 0 W = wilsonEnergy W := by
  have hp : ∀ p : Site l × Directions, iter ones (wordm (X p) (matsN W p)) 0 0 0 0 0 0
      = ((plaquette W p.1 p.2.val.1 p.2.val.2).val.val.trace).re := by
    intro p
    show wordm (X p) (matsN W p) 0 0 0 0 0 = _
    rw [wordm_zero]
    simp only [pow_zero, one_mul, mul_assoc]
    rfl
  unfold genE wilsonEnergy
  rw [if_pos rfl, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  simp only [hp]

lemma continuous_wilsonEnergy : Continuous fun W : Configuration g l => wilsonEnergy W := by
  have h := continuous_twistEnergy (g := g) (l := l) (fun _ => (1 : g.image))
  simpa only [twistEnergy_one] using h

lemma wilsonEnergy_nonneg (W : Configuration g l) : 0 ≤ wilsonEnergy W := by
  have h := twistEnergy_nonneg (fun _ => (1 : g.image)) W
  rwa [twistEnergy_one] at h

lemma integrable_wilson (β : ℝ) (ν : Measure (Configuration g l)) [IsFiniteMeasure ν] :
    Integrable (fun W : Configuration g l => Real.exp (-β * wilsonEnergy W)) ν := by
  have h := integrable_weight β ν (fun _ => (1 : g.image))
  simpa only [twistEnergy_one] using h

variable (C : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ)

/-- The axes of the corner twist along `C` with the speeds `u`: `u C` at each corner. -/
def gensC (u : Site l × Directions → Fin 4 → ℝ) (p : Site l × Directions) :
    Fin 4 → Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ := fun i => u p i • C

/-- **The energy of the corner twist `exp(t u C)` and its derivatives in `t`**: a real speed at each corner of
each plaquette, one axis. -/
def axE (u : Site l × Directions → Fin 4 → ℝ) (k : ℕ) (t : ℝ) (W : Configuration g l) : ℝ :=
  genE (gensC C u) matsN k t W

lemma axE_zero (u : Site l × Directions → Fin 4 → ℝ) (W : Configuration g l) :
    axE C u 0 0 W = wilsonEnergy W := genE_zero _ W

lemma continuous_axE (u : Site l × Directions → Fin 4 → ℝ) (k : ℕ) (t : ℝ) :
    Continuous fun W : Configuration g l => axE C u k t W :=
  continuous_genE _ _ (fun _ i => TwoAxis.continuous_mats _ _ _ i) k t

/-- The sum of the speeds, and the sum over the plaquettes of the square of the sum at its corners. -/
def speedSum (u : Site l × Directions → Fin 4 → ℝ) : ℝ := ∑ p : Site l × Directions, ∑ i, |u p i|

def speedSq (u : Site l × Directions → Fin 4 → ℝ) : ℝ :=
  ∑ p : Site l × Directions, (∑ i, |u p i|) ^ 2

lemma norm_real_smul (c : ℝ) : ‖c • C‖ = |c| * ‖C‖ := by
  rw [real_smul_eq, norm_smul, Complex.norm_real, Real.norm_eq_abs]

lemma abs_axE_one_le (u : Site l × Directions → Fin 4 → ℝ) (W : Configuration g l) :
    |axE C u 1 0 W| ≤ ‖C‖ * speedSum u := by
  unfold axE genE speedSum
  rw [if_neg (by norm_num), zero_sub, abs_neg, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  have h := abs_iter_wordm_zero_le (gensC C u p) (matsN W p) (fun i => norm_mats_le W _ _ _ i) 1
  have hN : (0 : ℝ) < ((g.n + 1 : ℕ) : ℝ) := by positivity
  rw [abs_div, abs_of_pos hN, div_le_iff₀ hN]
  refine h.trans (le_of_eq ?_)
  show ((g.n + 1 : ℕ) : ℝ) * (‖u p 0 • C‖ + ‖u p 1 • C‖ + ‖u p 2 • C‖ + ‖u p 3 • C‖) ^ 1
    = ‖C‖ * (∑ i, |u p i|) * ((g.n + 1 : ℕ) : ℝ)
  rw [norm_real_smul, norm_real_smul, norm_real_smul, norm_real_smul, Fin.sum_univ_four]
  ring

/-- **The second derivative of the energy at no twist** is at most `‖C‖²` times the squares of the speeds. -/
lemma abs_axE_two_le (u : Site l × Directions → Fin 4 → ℝ) (W : Configuration g l) :
    |axE C u 2 0 W| ≤ ‖C‖ ^ 2 * speedSq u := by
  unfold axE genE speedSq
  rw [if_neg (by norm_num), zero_sub, abs_neg, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  have h := abs_iter_wordm_zero_le (gensC C u p) (matsN W p) (fun i => norm_mats_le W _ _ _ i) 2
  have hN : (0 : ℝ) < ((g.n + 1 : ℕ) : ℝ) := by positivity
  rw [abs_div, abs_of_pos hN, div_le_iff₀ hN]
  refine h.trans (le_of_eq ?_)
  show ((g.n + 1 : ℕ) : ℝ) * (‖u p 0 • C‖ + ‖u p 1 • C‖ + ‖u p 2 • C‖ + ‖u p 3 • C‖) ^ 2
    = ‖C‖ ^ 2 * (∑ i, |u p i|) ^ 2 * ((g.n + 1 : ℕ) : ℝ)
  rw [norm_real_smul, norm_real_smul, norm_real_smul, norm_real_smul, Fin.sum_univ_four]
  ring

/-- **The second response to the corner twist along `C` with the speeds `u`**: the second derivative, at no
twist, of the partition function of the twist `exp(t u C)` (`secondResp_eq_Gint`). -/
def secondResp (β : ℝ) (ν : Measure (Configuration g l)) (u : Site l × Directions → Fin 4 → ℝ) : ℝ :=
  ∫ W, (-β * axE C u 2 0 W + β ^ 2 * axE C u 1 0 W ^ 2) * Real.exp (-β * wilsonEnergy W) ∂ν

lemma integrable_secondResp {β : ℝ} (hβ : 0 ≤ β) (ν : Measure (Configuration g l)) [IsFiniteMeasure ν]
    (u : Site l × Directions → Fin 4 → ℝ) :
    Integrable (fun W : Configuration g l =>
      (-β * axE C u 2 0 W + β ^ 2 * axE C u 1 0 W ^ 2) * Real.exp (-β * wilsonEnergy W)) ν := by
  have hc : Continuous fun W : Configuration g l =>
      (-β * axE C u 2 0 W + β ^ 2 * axE C u 1 0 W ^ 2) * Real.exp (-β * wilsonEnergy W) :=
    ((continuous_const.mul (continuous_axE C u 2 0)).add
      (continuous_const.mul ((continuous_axE C u 1 0).pow 2))).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_wilsonEnergy))
  refine Integrable.of_bound hc.measurable.aestronglyMeasurable
    (β * (‖C‖ ^ 2 * speedSq u) + β ^ 2 * (‖C‖ * speedSum u) ^ 2) (ae_of_all _ fun W => ?_)
  have h1 := abs_axE_one_le C u W
  have h2 := abs_axE_two_le C u W
  have hw : Real.exp (-β * wilsonEnergy W) ≤ 1 := by
    rw [← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    have := wilsonEnergy_nonneg W
    nlinarith
  have hpre : |-β * axE C u 2 0 W + β ^ 2 * axE C u 1 0 W ^ 2|
      ≤ β * (‖C‖ ^ 2 * speedSq u) + β ^ 2 * (‖C‖ * speedSum u) ^ 2 := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_neg, abs_of_nonneg hβ]
      exact mul_le_mul_of_nonneg_left h2 hβ
    · rw [abs_mul, abs_of_nonneg (sq_nonneg β), abs_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h1 2) (sq_nonneg β)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc |-β * axE C u 2 0 W + β ^ 2 * axE C u 1 0 W ^ 2| * Real.exp (-β * wilsonEnergy W)
      ≤ (β * (‖C‖ ^ 2 * speedSq u) + β ^ 2 * (‖C‖ * speedSum u) ^ 2) * 1 :=
        mul_le_mul hpre hw (Real.exp_pos _).le ((abs_nonneg _).trans hpre)
    _ = _ := mul_one _

/-- **The second response is bounded below** (their `complexSecondResponse_upper`). For `β ≥ 0`:
`−S(u) ≤ β ‖C‖² Σ_p (Σ_corners |u|)² · Z`. The square of the first derivative is dropped and the second
derivative is bounded plaquette by plaquette. -/
theorem secondResp_lower {β : ℝ} (hβ : 0 ≤ β) (ν : Measure (Configuration g l)) [IsFiniteMeasure ν]
    (u : Site l × Directions → Fin 4 → ℝ) :
    -secondResp C β ν u
      ≤ β * ‖C‖ ^ 2 * speedSq u * ∫ W, Real.exp (-β * wilsonEnergy W) ∂ν := by
  unfold secondResp
  rw [← integral_neg, ← integral_const_mul]
  refine integral_mono (integrable_secondResp C hβ ν u).neg ((integrable_wilson β ν).const_mul _)
    fun W => ?_
  show -((-β * axE C u 2 0 W + β ^ 2 * axE C u 1 0 W ^ 2) * Real.exp (-β * wilsonEnergy W))
    ≤ β * ‖C‖ ^ 2 * speedSq u * Real.exp (-β * wilsonEnergy W)
  have h2 := (abs_le.mp (abs_axE_two_le C u W)).2
  have hsq : 0 ≤ β ^ 2 * axE C u 1 0 W ^ 2 := by positivity
  have h3 : -(-β * axE C u 2 0 W + β ^ 2 * axE C u 1 0 W ^ 2) ≤ β * ‖C‖ ^ 2 * speedSq u := by
    have := mul_le_mul_of_nonneg_left h2 hβ
    linarith
  calc -((-β * axE C u 2 0 W + β ^ 2 * axE C u 1 0 W ^ 2) * Real.exp (-β * wilsonEnergy W))
      = -(-β * axE C u 2 0 W + β ^ 2 * axE C u 1 0 W ^ 2) * Real.exp (-β * wilsonEnergy W) := by ring
    _ ≤ β * ‖C‖ ^ 2 * speedSq u * Real.exp (-β * wilsonEnergy W) :=
        mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le

/-! #### Exact twists along the axis -/

/-- **The speeds of an exact twist**: the links twisted on the left by `exp(t φ C)` and on the right by
`exp(t ψ C)` move the corners by `φ₁ − φ₄`, `φ₂ − ψ₁`, `ψ₃ − ψ₂`, `ψ₄ − φ₃`. With `φ = ψ` these are the
differences between the two links that meet at each corner. -/
def exactSp (φ ψ : Site l × Axis → ℝ) (p : Site l × Directions) : Fin 4 → ℝ :=
  ![φ (p.1, p.2.val.1) - φ (p.1, p.2.val.2),
    φ (p.1 + Pi.single p.2.val.1 1, p.2.val.2) - ψ (p.1, p.2.val.1),
    ψ (p.1 + Pi.single p.2.val.2 1, p.2.val.1) - ψ (p.1 + Pi.single p.2.val.1 1, p.2.val.2),
    ψ (p.1, p.2.val.2) - φ (p.1 + Pi.single p.2.val.2 1, p.2.val.1)]

/-- Twists along one axis commute: an exact twist adds its speeds to the speeds of a corner twist. -/
lemma move_axis_two (hC : C ∈ g.lieAlgebra) (u : Site l × Directions → Fin 4 → ℝ)
    (φ ψ : Site l × Axis → ℝ) (t : ℝ) (p : Site l × Directions) :
    (axisCorners C hC (u p) t).move (fun e => expAt C hC (t * φ e)) (fun e => expAt C hC (t * ψ e))
        p.1 p.2.val.1 p.2.val.2
      = axisCorners C hC (fun i => u p i + exactSp φ ψ p i) t := by
  refine Corners.ext ?_ ?_ ?_ ?_
  · show (expAt C hC (t * φ (p.1, p.2.val.2)))⁻¹ * expAt C hC (t * u p 0)
        * expAt C hC (t * φ (p.1, p.2.val.1))
      = expAt C hC (t * (u p 0 + (φ (p.1, p.2.val.1) - φ (p.1, p.2.val.2))))
    rw [← expAt_neg, ← expAt_add, ← expAt_add]
    congr 1
    ring
  · show (expAt C hC (t * ψ (p.1, p.2.val.1)))⁻¹ * expAt C hC (t * u p 1)
        * expAt C hC (t * φ (p.1 + Pi.single p.2.val.1 1, p.2.val.2))
      = expAt C hC (t * (u p 1 + (φ (p.1 + Pi.single p.2.val.1 1, p.2.val.2) - ψ (p.1, p.2.val.1))))
    rw [← expAt_neg, ← expAt_add, ← expAt_add]
    congr 1
    ring
  · show (expAt C hC (t * ψ (p.1 + Pi.single p.2.val.1 1, p.2.val.2)))⁻¹ * expAt C hC (t * u p 2)
        * expAt C hC (t * ψ (p.1 + Pi.single p.2.val.2 1, p.2.val.1))
      = expAt C hC (t * (u p 2 + (ψ (p.1 + Pi.single p.2.val.2 1, p.2.val.1)
          - ψ (p.1 + Pi.single p.2.val.1 1, p.2.val.2))))
    rw [← expAt_neg, ← expAt_add, ← expAt_add]
    congr 1
    ring
  · show (expAt C hC (t * φ (p.1 + Pi.single p.2.val.2 1, p.2.val.1)))⁻¹ * expAt C hC (t * u p 3)
        * expAt C hC (t * ψ (p.1, p.2.val.2))
      = expAt C hC (t * (u p 3 + (ψ (p.1, p.2.val.2) - φ (p.1 + Pi.single p.2.val.2 1, p.2.val.1))))
    rw [← expAt_neg, ← expAt_add, ← expAt_add]
    congr 1
    ring

lemma Pf_speed (w : ℝ) (z : ℂ) : Pf (w • C) 1 0 z = Pf C w 0 z := by
  unfold Pf
  rw [pow_zero, pow_zero, Complex.ofReal_one, mul_one, real_smul_eq, smul_smul]

/-- The plaquette with a twist along `C` at its corners is the word with the axes `u C`. -/
lemma rtr_axisC (hC : C ∈ g.lieAlgebra) (u : Fin 4 → ℝ) (t : ℝ) (W : Configuration g l)
    (p : Site l × Directions) :
    rtr (cornerPlaquette (axisCorners C hC u t) W p.1 p.2.val.1 p.2.val.2)
      = iter ones (wordm (fun i => u i • C) (matsN W p)) 0 0 0 0 0 t / ((g.n + 1 : ℕ) : ℝ) := by
  have hw : wordm (fun i => u i • C) (matsN W p) 0 0 0 0 t
      = plaqm C u (mats W p.1 p.2.val.1 p.2.val.2) 0 0 0 0 t := by
    unfold plaqm plaqT plaqM wordm wordM matsN
    simp only [Pf_speed]
  rw [rtr_axis]
  show plaqm C u (mats W p.1 p.2.val.1 p.2.val.2) 0 0 0 0 t / ((g.n + 1 : ℕ) : ℝ)
    = wordm (fun i => u i • C) (matsN W p) 0 0 0 0 t / ((g.n + 1 : ℕ) : ℝ)
  rw [hw]

lemma axE_eq (hC : C ∈ g.lieAlgebra) (u : Site l × Directions → Fin 4 → ℝ) (t : ℝ)
    (W : Configuration g l) :
    axE C u 0 t W = cornerEnergy (fun p => axisCorners C hC (u p) t) W := by
  unfold axE genE cornerEnergy
  rw [if_pos rfl]
  simp only [rtr_axisC C hC]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rfl

/-- **Adding an exact twist along the axis does not change the partition function**, at every value of the
parameter (their `Z_axis_add_gradient`). -/
theorem Z_axis_add_exact (Λ : Set (Site l × Axis)) [DecidablePred (· ∈ Λ)] (β : ℝ)
    (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsMulLeftInvariant]
    [haar.IsMulRightInvariant] (hC : C ∈ g.lieAlgebra) (u : Site l × Directions → Fin 4 → ℝ)
    (φ ψ : Site l × Axis → ℝ) (hφ : ∀ e, e ∉ Λ → φ e = 0) (hψ : ∀ e, e ∉ Λ → ψ e = 0)
    (V : Configuration g l) (t : ℝ) :
    ∫ W, Real.exp (-β * axE C (fun p i => u p i + exactSp φ ψ p i) 0 t W) ∂pinnedLaw Λ haar V
      = ∫ W, Real.exp (-β * axE C u 0 t W) ∂pinnedLaw Λ haar V := by
  have hγ : ∀ e, e ∉ Λ → expAt C hC (t * φ e) = 1 := fun e he => by
    rw [hφ e he, mul_zero, expAt_zero]
  have hδ : ∀ e, e ∉ Λ → expAt C hC (t * ψ e) = 1 := fun e he => by
    rw [hψ e he, mul_zero, expAt_zero]
  have h := cornerZ_free Λ β haar (γ := fun e => expAt C hC (t * φ e))
    (δ := fun e => expAt C hC (t * ψ e)) hγ hδ V (fun p => axisCorners C hC (u p) t)
  have hm : (fun p : Site l × Directions =>
      (axisCorners C hC (u p) t).move (fun e => expAt C hC (t * φ e))
        (fun e => expAt C hC (t * ψ e)) p.1 p.2.val.1 p.2.val.2)
        = fun p => axisCorners C hC (fun i => u p i + exactSp φ ψ p i) t :=
    funext (move_axis_two C hC u φ ψ t)
  rw [hm] at h
  unfold cornerZ at h
  simp only [axE_eq C hC]
  exact h

lemma axis_family (hC : C ∈ g.lieAlgebra) (u : Site l × Directions → Fin 4 → ℝ) :
    Family (fun k t (W : Configuration g l) => axE C u k t W) (genBound (gensC C u)) where
  deriv := fun k W t => hasDerivAt_genE (gensC C u) matsN k t W
  bound := fun _ hk t W => abs_genE_le (gensC C u) matsN
    (fun p i s => norm_exp_le _ (g.lieAlgebra.smul_mem (u p i) hC) s)
    (fun W _ i => norm_mats_le W _ _ _ i) hk t W
  meas := fun k _ t => (continuous_axE C u k t).measurable

lemma wt_axis_two (β : ℝ) (u : Site l × Directions → Fin 4 → ℝ) (W : Configuration g l) :
    wt β (fun k t (W : Configuration g l) => axE C u k t W) 2 0 W
      = (-β * axE C u 2 0 W + β ^ 2 * axE C u 1 0 W ^ 2) * Real.exp (-β * wilsonEnergy W) := by
  show (-β * axE C u 2 0 W + β ^ 2 * axE C u 1 0 W ^ 2) * Real.exp (-β * axE C u 0 0 W) = _
  rw [axE_zero]

/-- The second response is the third of the integrals of the family: the second derivative of the partition
function of the twist. -/
theorem secondResp_eq_Gint (β : ℝ) (ν : Measure (Configuration g l))
    (u : Site l × Directions → Fin 4 → ℝ) :
    secondResp C β ν u = Gint ν β (fun k t (W : Configuration g l) => axE C u k t W) 2 0 := by
  unfold secondResp Gint
  simp only [wt_axis_two]

/-- **Adding an exact twist does not change the second response** (their
`secondAxisResponse_gradient_diag`). -/
theorem secondResp_add_exact (Λ : Set (Site l × Axis)) [DecidablePred (· ∈ Λ)] (β : ℝ)
    (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsMulLeftInvariant]
    [haar.IsMulRightInvariant] (hC : C ∈ g.lieAlgebra) (u : Site l × Directions → Fin 4 → ℝ)
    (φ ψ : Site l × Axis → ℝ) (hφ : ∀ e, e ∉ Λ → φ e = 0) (hψ : ∀ e, e ∉ Λ → ψ e = 0)
    (V : Configuration g l) :
    secondResp C β (pinnedLaw Λ haar V) (fun p i => u p i + exactSp φ ψ p i)
      = secondResp C β (pinnedLaw Λ haar V) u := by
  rw [secondResp_eq_Gint, secondResp_eq_Gint]
  exact Gint_eq_of_eq (pinnedLaw Λ haar V) (axis_family C hC (fun p i => u p i + exactSp φ ψ p i))
    (axis_family C hC u) (β := β)
    (fun t => Z_axis_add_exact C Λ β haar hC u φ ψ hφ hψ V t) 2 (by norm_num) 0

/-- **No exact twist lives at the base corner alone.** If the speeds of an exact twist vanish at the second,
third and fourth corner of every plaquette, they vanish at the base corner too. -/
theorem exact_base_only (φ ψ : Site l × Axis → ℝ)
    (hb : ∀ p : Site l × Directions, exactSp φ ψ p 1 = 0)
    (hc : ∀ p : Site l × Directions, exactSp φ ψ p 2 = 0)
    (hd : ∀ p : Site l × Directions, exactSp φ ψ p 3 = 0) :
    ∀ p : Site l × Directions, exactSp φ ψ p 0 = 0 := by
  rintro ⟨x, d⟩
  have h1 := hb (x - Pi.single d.val.1 1, d)
  have h2 := hd (x - Pi.single d.val.2 1, d)
  have h3 := hc (x - Pi.single d.val.1 1 - Pi.single d.val.2 1, d)
  change φ (x - Pi.single d.val.1 1 + Pi.single d.val.1 1, d.val.2)
    - ψ (x - Pi.single d.val.1 1, d.val.1) = 0 at h1
  change ψ (x - Pi.single d.val.2 1, d.val.2)
    - φ (x - Pi.single d.val.2 1 + Pi.single d.val.2 1, d.val.1) = 0 at h2
  change ψ (x - Pi.single d.val.1 1 - Pi.single d.val.2 1 + Pi.single d.val.2 1, d.val.1)
    - ψ (x - Pi.single d.val.1 1 - Pi.single d.val.2 1 + Pi.single d.val.1 1, d.val.2) = 0 at h3
  have e3 : x - Pi.single d.val.1 1 - Pi.single d.val.2 1 + Pi.single d.val.1 1
      = x - Pi.single d.val.2 1 := by abel
  rw [sub_add_cancel] at h1 h2 h3
  rw [e3] at h3
  show φ (x, d.val.1) - φ (x, d.val.2) = 0
  linarith

/-! #### The form at the base corner: the wedge of `FourthWard.lean` -/

/-- Speeds at the base corner only. -/
def baseSp (w : Site l × Directions → ℝ) : Site l × Directions → Fin 4 → ℝ :=
  fun p => ![w p, 0, 0, 0]

lemma speedSq_base (w : Site l × Directions → ℝ) :
    speedSq (baseSp w) = ∑ p : Site l × Directions, w p ^ 2 := by
  unfold speedSq
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Fin.sum_univ_four]
  show (|w p| + |(0 : ℝ)| + |(0 : ℝ)| + |(0 : ℝ)|) ^ 2 = w p ^ 2
  rw [abs_zero, add_zero, add_zero, add_zero, sq_abs]

lemma axE_base_one (w : Site l × Directions → ℝ) (W : Configuration g l) :
    axE C (baseSp w) 1 0 W
      = -∑ p : Site l × Directions, w p * tr6 (C * plaqMat W p) / ((g.n + 1 : ℕ) : ℝ) := by
  unfold axE genE
  rw [if_neg (by norm_num), zero_sub]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [iter_one_single (gensC C (baseSp w) p) (matsN W p) (zero_smul ℝ C) (zero_smul ℝ C)
    (zero_smul ℝ C)]
  show tr6 (w p • C * plaqMat W p) / ((g.n + 1 : ℕ) : ℝ)
    = w p * tr6 (C * plaqMat W p) / ((g.n + 1 : ℕ) : ℝ)
  rw [smul_mul_assoc, tr6_smul]

lemma axE_base_two (w : Site l × Directions → ℝ) (W : Configuration g l) :
    axE C (baseSp w) 2 0 W
      = -∑ p : Site l × Directions, w p ^ 2 * tr6 (C * C * plaqMat W p) / ((g.n + 1 : ℕ) : ℝ) := by
  unfold axE genE
  rw [if_neg (by norm_num), zero_sub]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [iter_two_single (gensC C (baseSp w) p) (matsN W p) (zero_smul ℝ C) (zero_smul ℝ C)
    (zero_smul ℝ C)]
  show tr6 ((w p • C) ^ 2 * plaqMat W p) / ((g.n + 1 : ℕ) : ℝ)
    = w p ^ 2 * tr6 (C * C * plaqMat W p) / ((g.n + 1 : ℕ) : ℝ)
  rw [smul_pow, smul_mul_assoc, tr6_smul, pow_two C]

variable (A B : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) (f h : Site l × Axis → ℝ)

/-- **The right side of `FourthWard.fourth_plane_even` is the second response to the wedge at the base
corner.** -/
theorem secondResp_wedge (β : ℝ) (ν : Measure (Configuration g l)) :
    secondResp (br A B) β ν (baseSp (wedge f h))
      = ∫ W, (β * wedgeE2 A B f h W + β ^ 2 * wedgeE A B f h W ^ 2)
          * Real.exp (-β * wilsonEnergy W) ∂ν := by
  unfold secondResp
  refine integral_congr_ae (ae_of_all _ fun W => ?_)
  show (-β * axE (br A B) (baseSp (wedge f h)) 2 0 W
      + β ^ 2 * axE (br A B) (baseSp (wedge f h)) 1 0 W ^ 2) * Real.exp (-β * wilsonEnergy W)
    = (β * wedgeE2 A B f h W + β ^ 2 * wedgeE A B f h W ^ 2) * Real.exp (-β * wilsonEnergy W)
  rw [axE_base_one, axE_base_two]
  show (-β * -wedgeE2 A B f h W + β ^ 2 * (-wedgeE A B f h W) ^ 2) * Real.exp (-β * wilsonEnergy W)
    = (β * wedgeE2 A B f h W + β ^ 2 * wedgeE A B f h W ^ 2) * Real.exp (-β * wilsonEnergy W)
  ring

/-- **The fourth response in the plane of a triple is bounded below.** For `β ≥ 0`, the fourth response of
`f A + h B` plus that of `f A − h B` is at least `−6 β ‖[A, B]‖² Σ_p (f ∧ h)(p)² · Z`. -/
theorem fourth_plane_even_lower (Λ : Set (Site l × Axis)) [DecidablePred (· ∈ Λ)] {β : ℝ} (hβ : 0 ≤ β)
    (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsMulLeftInvariant]
    [haar.IsMulRightInvariant] (hA : A ∈ g.lieAlgebra) (hB : B ∈ g.lieAlgebra) {κ₁ κ₂ : ℝ}
    (hT : Triple A B κ₁ κ₂) (hf : ∀ e, e ∉ Λ → f e = 0) (hh : ∀ e, e ∉ Λ → h e = 0)
    (V : Configuration g l) :
    -(∫ W, fourthObs (planeF A B f h) β W * Real.exp (-β * wilsonEnergy W) ∂pinnedLaw Λ haar V
        + ∫ W, fourthObs (planeF A B f (fun e => -h e)) β W * Real.exp (-β * wilsonEnergy W)
            ∂pinnedLaw Λ haar V)
      ≤ 6 * (β * ‖br A B‖ ^ 2 * (∑ p : Site l × Directions, wedge f h p ^ 2)
          * ∫ W, Real.exp (-β * wilsonEnergy W) ∂pinnedLaw Λ haar V) := by
  rw [fourth_plane_even A B f h Λ β haar hA hB hT hf hh V, ← secondResp_wedge, ← mul_neg]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hl := secondResp_lower (br A B) hβ (pinnedLaw Λ haar V) (baseSp (wedge f h))
  rwa [speedSq_base] at hl

/-- The wedge at a plaquette is bounded by both terms: `h` times the difference of `f` between the two links at
the base point, and `f` times the difference of `h`. -/
lemma wedge_sq_le {F H : ℝ} (hF : ∀ e, |f e| ≤ F) (hH : ∀ e, |h e| ≤ H) (p : Site l × Directions) :
    wedge f h p ^ 2
      ≤ 2 * (H ^ 2 * (f (p.1, p.2.val.1) - f (p.1, p.2.val.2)) ^ 2
          + F ^ 2 * (h (p.1, p.2.val.1) - h (p.1, p.2.val.2)) ^ 2) := by
  have e : wedge f h p = h (p.1, p.2.val.2) * (f (p.1, p.2.val.1) - f (p.1, p.2.val.2))
      - f (p.1, p.2.val.2) * (h (p.1, p.2.val.1) - h (p.1, p.2.val.2)) := by
    unfold wedge
    ring
  have hh2 : h (p.1, p.2.val.2) ^ 2 ≤ H ^ 2 := sq_le_sq' (abs_le.mp (hH _)).1 (abs_le.mp (hH _)).2
  have hf2 : f (p.1, p.2.val.2) ^ 2 ≤ F ^ 2 := sq_le_sq' (abs_le.mp (hF _)).1 (abs_le.mp (hF _)).2
  have h1 : (h (p.1, p.2.val.2) * (f (p.1, p.2.val.1) - f (p.1, p.2.val.2))) ^ 2
      ≤ H ^ 2 * (f (p.1, p.2.val.1) - f (p.1, p.2.val.2)) ^ 2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hh2 (sq_nonneg _)
  have h2 : (f (p.1, p.2.val.2) * (h (p.1, p.2.val.1) - h (p.1, p.2.val.2))) ^ 2
      ≤ F ^ 2 * (h (p.1, p.2.val.1) - h (p.1, p.2.val.2)) ^ 2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hf2 (sq_nonneg _)
  rw [e]
  nlinarith [sq_nonneg (h (p.1, p.2.val.2) * (f (p.1, p.2.val.1) - f (p.1, p.2.val.2))
    + f (p.1, p.2.val.2) * (h (p.1, p.2.val.1) - h (p.1, p.2.val.2)))]

lemma sum_wedge_sq_le {F H : ℝ} (hF : ∀ e, |f e| ≤ F) (hH : ∀ e, |h e| ≤ H) :
    ∑ p : Site l × Directions, wedge f h p ^ 2
      ≤ 2 * (H ^ 2 * ∑ p : Site l × Directions, (f (p.1, p.2.val.1) - f (p.1, p.2.val.2)) ^ 2
          + F ^ 2 * ∑ p : Site l × Directions, (h (p.1, p.2.val.1) - h (p.1, p.2.val.2)) ^ 2) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_le_sum fun p _ => wedge_sq_le f h hF hH p

/-! #### The commutator form at every corner, and their bound -/

/-- **The cross form of two functions on the links, at the four corners of a plaquette**: at each corner, between
the link that arrives and the link that leaves in the order of the plaquette (`4, 1`; `1, 2`; `2, 3`; `3, 4`),
`f_prev h_next − h_prev f_next`. -/
def crossSp (f h : Site l × Axis → ℝ) (p : Site l × Directions) : Fin 4 → ℝ :=
  ![f (p.1, p.2.val.2) * h (p.1, p.2.val.1) - h (p.1, p.2.val.2) * f (p.1, p.2.val.1),
    f (p.1, p.2.val.1) * h (p.1 + Pi.single p.2.val.1 1, p.2.val.2)
      - h (p.1, p.2.val.1) * f (p.1 + Pi.single p.2.val.1 1, p.2.val.2),
    f (p.1 + Pi.single p.2.val.1 1, p.2.val.2) * h (p.1 + Pi.single p.2.val.2 1, p.2.val.1)
      - h (p.1 + Pi.single p.2.val.1 1, p.2.val.2) * f (p.1 + Pi.single p.2.val.2 1, p.2.val.1),
    f (p.1 + Pi.single p.2.val.2 1, p.2.val.1) * h (p.1, p.2.val.2)
      - h (p.1 + Pi.single p.2.val.2 1, p.2.val.1) * f (p.1, p.2.val.2)]

/-- **The commutator form at every corner**: half the cross form (their `commutatorForm`). -/
def commSp (f h : Site l × Axis → ℝ) (p : Site l × Directions) : Fin 4 → ℝ :=
  fun i => crossSp f h p i / 2

/-- The mean of a function on the two links that meet at each corner. -/
def cornerAvg (f : Site l × Axis → ℝ) (p : Site l × Directions) : Fin 4 → ℝ :=
  ![(f (p.1, p.2.val.2) + f (p.1, p.2.val.1)) / 2,
    (f (p.1, p.2.val.1) + f (p.1 + Pi.single p.2.val.1 1, p.2.val.2)) / 2,
    (f (p.1 + Pi.single p.2.val.1 1, p.2.val.2) + f (p.1 + Pi.single p.2.val.2 1, p.2.val.1)) / 2,
    (f (p.1 + Pi.single p.2.val.2 1, p.2.val.1) + f (p.1, p.2.val.2)) / 2]

/-- **The commutator form plus the exact twist of `½ f h` is the mean of `f` times the difference of `h`**, at
every corner (their `commutatorForm_adjust`). The difference of `h` at the corners is `exactSp h h`. -/
lemma comm_adjust (p : Site l × Directions) (i : Fin 4) :
    commSp f h p i + exactSp (fun e => f e * h e / 2) (fun e => f e * h e / 2) p i
      = cornerAvg f p i * exactSp h h p i := by
  fin_cases i <;> simp [commSp, crossSp, exactSp, cornerAvg] <;> ring

/-- The same with the two functions exchanged: minus the exact twist of `½ f h` leaves the mean of `h` times
the difference of `f`. -/
lemma comm_adjust' (p : Site l × Directions) (i : Fin 4) :
    commSp f h p i + exactSp (fun e => -(f e * h e / 2)) (fun e => -(f e * h e / 2)) p i
      = -(cornerAvg h p i * exactSp f f p i) := by
  fin_cases i <;> simp [commSp, crossSp, exactSp, cornerAvg] <;> ring

lemma abs_cornerAvg_le {F : ℝ} (hF : ∀ e, |f e| ≤ F) (p : Site l × Directions) (i : Fin 4) :
    |cornerAvg f p i| ≤ F := by
  have key : ∀ x y : ℝ, |x| ≤ F → |y| ≤ F → |(x + y) / 2| ≤ F := by
    intro x y hx hy
    have hx' := abs_le.mp hx
    have hy' := abs_le.mp hy
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  fin_cases i <;> exact key _ _ (hF _) (hF _)

lemma speedSq_avg_le {F : ℝ} (hF : ∀ e, |f e| ≤ F) (v : Site l × Directions → Fin 4 → ℝ) :
    speedSq (fun p i => cornerAvg f p i * v p i) ≤ F ^ 2 * speedSq v := by
  unfold speedSq
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  have h1 : ∑ i, |cornerAvg f p i * v p i| ≤ F * ∑ i, |v p i| := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_cornerAvg_le f hF p i) (abs_nonneg _)
  have h0 : 0 ≤ ∑ i, |cornerAvg f p i * v p i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  calc (∑ i, |cornerAvg f p i * v p i|) ^ 2 ≤ (F * ∑ i, |v p i|) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ = F ^ 2 * (∑ i, |v p i|) ^ 2 := mul_pow _ _ _

lemma speedSq_neg (v : Site l × Directions → Fin 4 → ℝ) : speedSq (fun p i => -v p i) = speedSq v := by
  unfold speedSq
  simp only [abs_neg]

/-- **Their bound, with the first function kept** (`commutatorForm_bound_left`). For `C` in the Lie algebra,
`β ≥ 0`, `f` zero off the free links and `|f| ≤ F`: the second response to the commutator form of `f` and `h` at
every corner is at least `−β ‖C‖² F² Σ_p (Σ_corners |dh|)² · Z`. -/
theorem comm_bound_left (Λ : Set (Site l × Axis)) [DecidablePred (· ∈ Λ)] {β : ℝ} (hβ : 0 ≤ β)
    (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsMulLeftInvariant]
    [haar.IsMulRightInvariant] (hC : C ∈ g.lieAlgebra) (hf : ∀ e, e ∉ Λ → f e = 0) {F : ℝ}
    (hF : ∀ e, |f e| ≤ F) (V : Configuration g l) :
    -secondResp C β (pinnedLaw Λ haar V) (commSp f h)
      ≤ β * ‖C‖ ^ 2 * (F ^ 2 * speedSq (exactSp h h))
          * ∫ W, Real.exp (-β * wilsonEnergy W) ∂pinnedLaw Λ haar V := by
  have hφ : ∀ e, e ∉ Λ → f e * h e / 2 = 0 := fun e he => by
    rw [hf e he]
    ring
  have hinv := secondResp_add_exact C Λ β haar hC (commSp f h) (fun e => f e * h e / 2)
    (fun e => f e * h e / 2) hφ hφ V
  have hfun : (fun p i => commSp f h p i
      + exactSp (fun e => f e * h e / 2) (fun e => f e * h e / 2) p i)
        = fun p i => cornerAvg f p i * exactSp h h p i :=
    funext fun p => funext fun i => comm_adjust f h p i
  rw [hfun] at hinv
  rw [← hinv]
  refine (secondResp_lower C hβ _ _).trans ?_
  have hZ : 0 ≤ ∫ W, Real.exp (-β * wilsonEnergy W) ∂pinnedLaw Λ haar V :=
    integral_nonneg fun W => (Real.exp_pos _).le
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (speedSq_avg_le f hF _)
    (mul_nonneg hβ (sq_nonneg _))) hZ

/-- **Their bound, with the second function kept** (`commutatorForm_bound_right`). -/
theorem comm_bound_right (Λ : Set (Site l × Axis)) [DecidablePred (· ∈ Λ)] {β : ℝ} (hβ : 0 ≤ β)
    (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsMulLeftInvariant]
    [haar.IsMulRightInvariant] (hC : C ∈ g.lieAlgebra) (hh : ∀ e, e ∉ Λ → h e = 0) {H : ℝ}
    (hH : ∀ e, |h e| ≤ H) (V : Configuration g l) :
    -secondResp C β (pinnedLaw Λ haar V) (commSp f h)
      ≤ β * ‖C‖ ^ 2 * (H ^ 2 * speedSq (exactSp f f))
          * ∫ W, Real.exp (-β * wilsonEnergy W) ∂pinnedLaw Λ haar V := by
  have hφ : ∀ e, e ∉ Λ → -(f e * h e / 2) = 0 := fun e he => by
    rw [hh e he]
    ring
  have hinv := secondResp_add_exact C Λ β haar hC (commSp f h) (fun e => -(f e * h e / 2))
    (fun e => -(f e * h e / 2)) hφ hφ V
  have hfun : (fun p i => commSp f h p i
      + exactSp (fun e => -(f e * h e / 2)) (fun e => -(f e * h e / 2)) p i)
        = fun p i => -(cornerAvg h p i * exactSp f f p i) :=
    funext fun p => funext fun i => comm_adjust' f h p i
  rw [hfun] at hinv
  rw [← hinv]
  refine (secondResp_lower C hβ _ _).trans ?_
  have hZ : 0 ≤ ∫ W, Real.exp (-β * wilsonEnergy W) ∂pinnedLaw Λ haar V :=
    integral_nonneg fun W => (Real.exp_pos _).le
  rw [speedSq_neg]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (speedSq_avg_le h hH _)
    (mul_nonneg hβ (sq_nonneg _))) hZ

/-- **Their bound on the commutator form** (`commutatorForm_bound`), for the commutator form at every corner.
For `C` in the Lie algebra, `β ≥ 0`, `f` and `h` zero off the free links with `|f| ≤ F`, `|h| ≤ H`:

  `−S(commSp f h) ≤ β ‖C‖² · min(F² Σ_p (Σ_corners |dh|)², H² Σ_p (Σ_corners |df|)²) · Z`. -/
theorem comm_bound (Λ : Set (Site l × Axis)) [DecidablePred (· ∈ Λ)] {β : ℝ} (hβ : 0 ≤ β)
    (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsMulLeftInvariant]
    [haar.IsMulRightInvariant] (hC : C ∈ g.lieAlgebra) (hf : ∀ e, e ∉ Λ → f e = 0)
    (hh : ∀ e, e ∉ Λ → h e = 0) {F H : ℝ} (hF : ∀ e, |f e| ≤ F) (hH : ∀ e, |h e| ≤ H)
    (V : Configuration g l) :
    -secondResp C β (pinnedLaw Λ haar V) (commSp f h)
      ≤ β * ‖C‖ ^ 2 * min (F ^ 2 * speedSq (exactSp h h)) (H ^ 2 * speedSq (exactSp f f))
          * ∫ W, Real.exp (-β * wilsonEnergy W) ∂pinnedLaw Λ haar V := by
  rcases min_choice (F ^ 2 * speedSq (exactSp h h)) (H ^ 2 * speedSq (exactSp f f)) with hm | hm
  · rw [hm]
    exact comm_bound_left C f h Λ hβ haar hC hf hF V
  · rw [hm]
    exact comm_bound_right C f h Λ hβ haar hC hh hH V

end cell

end

end CommutatorBound

end YangMills
