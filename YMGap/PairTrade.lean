import YMGap.RemainderBound

/-!
# The trade for the pair terms (2026-11-18)

Tom, 2026-11-18: "yes the trade" (the pair terms of `RemainderBound.family_response_lower`, put in the form with
the minimum of their `commutatorForm_bound`).

## The trade, for a complex pair

In `openai-math/lean/OAI/Probability/ClassicalON/` the pair terms of `rotation_family_bound` are bounded by
`commutatorForm_bound` for complex profiles: the second response to the commutator form of `f` and `g` is at least
`−β min(‖f‖² Σ |dg|², ‖g‖² Σ |df|²)`. The proof (`commutatorForm_bound_left`) adds the gradient of `½ f g`, which
changes nothing, and is left with the mean of `f` over the bond times the gradient of `g`.

Here the pair `(i, j)` of `MixedWard.family_split` is `f = a + i b`, `g = c + i d` with `(a, b) = (a_i, b_i)` and
`(c, d) = (a_j, b_j)`, and the pair term is `¼` of the second responses of the real and imaginary parts of the cross
form. Halved, those are

  `reC = commSp a c − commSp b d`,   `imC = commSp a d + commSp b c`

(`quarter_pair`). The trade is that of `CommutatorBound.comm_adjust`, at every corner, for the real and the
imaginary part of `½ f g`:

* `reC + exact(½(ac − bd)) = avg(a) · dc − avg(b) · dd` and `imC + exact(½(ad + bc)) = avg(a) · dd + avg(b) · dc`
  (`reC_adjust`, `imC_adjust`): the real and imaginary parts of `avg(f) · dg`;
* with `−½ f g`: `−avg(c) · da + avg(d) · db` and `−avg(d) · da − avg(c) · db` (`reC_adjust'`, `imC_adjust'`), the
  parts of `−avg(g) · df`.

Adding an exact twist does not change the second response (`CommutatorBound.secondResp_add_exact`, which needs
the axis in the Lie algebra), and `secondResp_lower` bounds what is left.

## What is proved

* **`pair_bound`** (their `commutatorForm_bound`, for a complex pair): for `β ≥ 0`, `C` in the Lie algebra, `a` and
  `b` zero off the free links (the exact twists are products with `a` or `b`, so `c` and `d` need not be),
  `|a|, |b| ≤ F` and `|c|, |d| ≤ G`,

    `−(secondResp reC + secondResp imC) ≤ 2 β ‖C‖² · min(F² · gS c d, G² · gS a b) · Z`,

  with `gS x y = Σ_p (Σ_corners (|dx| + |dy|))²` the size of the differences of a pair of functions on the
  plaquettes.
* **`family_response_min`** (their `rotation_family_bound`, with the pair terms traded): in the plane of a triple
  with `‖A‖, ‖B‖ ≤ 1` and `[A, B]` in the Lie algebra, for a family of pairs `(a_i, b_i)` zero off the free links
  with `|a_i|, |b_i| ≤ F_i`,

    `−secondResp(Σ_i cross a_i b_i) ≤ (32 β² + 6 β) · famSize · Z
        + Σ_{i,j} 2 β ‖[A, B]‖² · min(F_i² · gS a_j b_j, F_j² · gS a_i b_i) · Z`.

## Where it differs from theirs

* The factor `2`: on a corner the real and imaginary parts are each bounded by the sup times `|dx| + |dy|`, and
  `speedSq` is a square of a sum over the four corners, so the two parts are bounded one at a time.
* `gS` has `|dx| + |dy|` where theirs has the modulus of the complex gradient, `√(dx² + dy²)`; the two agree up
  to `√2`.

## What is not here

* The size of the kernel of a family of modes and of the minimum terms in terms of the family (their `ModeCosts`:
  `modes_HS_bound`, `modes_min_bound`), and the identification of the commutator form of their family of modes with
  a multiple of the profile (`system_modes_commutator`, `response_imaginary_multiple`).
* That a gauge group of the public specification has a triple of norm at most one with `[A, B]` in the Lie
  algebra.
* The gain: their `profile_response_bound` (`AnnulusResponse.lean`), the `1/k` decay of the second response of the
  profile on a box of side `k`, and its use in the iteration. (Same day, `ModeGain.lean`: the part that holds for
  any family, `gain_of_family`; their family of modes gives no gain in four dimensions, by its scale count.) `FamilyBlockStart` is not reduced. No door uses this
  file.
-/

namespace YangMills

namespace PairTrade

open MeasureTheory

noncomputable section

section pair

open scoped Matrix.Norms.L2Operator
open TwistCalculus CornerTwist PinnedStiffness CommutatorForm FourthWard CommutatorBound TwoSidedWard
open MixedWard

variable {g : GaugeGroup} {l : ℕ+}

/-- **The size of the differences of a pair of functions on the plaquettes**: the sum over the plaquettes of the
square of the sum over the corners of `|dx| + |dy|`. -/
def gS (x y : Site l × Axis → ℝ) : ℝ :=
  ∑ p : Site l × Directions, (∑ i, (|exactSp x x p i| + |exactSp y y p i|)) ^ 2

lemma gS_nonneg (x y : Site l × Axis → ℝ) : 0 ≤ gS x y := Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Half the real part of the cross form of `a + i b` and `c + i d`. -/
def reC (a b c d : Site l × Axis → ℝ) : Sp l := fun p i => commSp a c p i - commSp b d p i

/-- Half its imaginary part. -/
def imC (a b c d : Site l × Axis → ℝ) : Sp l := fun p i => commSp a d p i + commSp b c p i

variable (a b c d : Site l × Axis → ℝ)

/-- The real part, plus the exact twist of the real part of `½ f g`: the real part of `avg(f) · dg`. -/
lemma reC_adjust (p : Site l × Directions) (i : Fin 4) :
    reC a b c d p i + exactSp (fun e => (a e * c e - b e * d e) / 2) (fun e => (a e * c e - b e * d e) / 2) p i
      = cornerAvg a p i * exactSp c c p i - cornerAvg b p i * exactSp d d p i := by
  fin_cases i <;> simp [reC, commSp, crossSp, exactSp, cornerAvg] <;> ring

/-- The imaginary part, plus the exact twist of the imaginary part of `½ f g`. -/
lemma imC_adjust (p : Site l × Directions) (i : Fin 4) :
    imC a b c d p i + exactSp (fun e => (a e * d e + b e * c e) / 2) (fun e => (a e * d e + b e * c e) / 2) p i
      = cornerAvg a p i * exactSp d d p i + cornerAvg b p i * exactSp c c p i := by
  fin_cases i <;> simp [imC, commSp, crossSp, exactSp, cornerAvg] <;> ring

/-- The real part, minus the exact twist of the real part of `½ f g`: the real part of `−avg(g) · df`. -/
lemma reC_adjust' (p : Site l × Directions) (i : Fin 4) :
    reC a b c d p i
        + exactSp (fun e => -((a e * c e - b e * d e) / 2)) (fun e => -((a e * c e - b e * d e) / 2)) p i
      = -(cornerAvg c p i * exactSp a a p i) + cornerAvg d p i * exactSp b b p i := by
  fin_cases i <;> simp [reC, commSp, crossSp, exactSp, cornerAvg] <;> ring

/-- The imaginary part, minus the exact twist of the imaginary part of `½ f g`. -/
lemma imC_adjust' (p : Site l × Directions) (i : Fin 4) :
    imC a b c d p i
        + exactSp (fun e => -((a e * d e + b e * c e) / 2)) (fun e => -((a e * d e + b e * c e) / 2)) p i
      = -(cornerAvg d p i * exactSp a a p i) - cornerAvg c p i * exactSp b b p i := by
  fin_cases i <;> simp [imC, commSp, crossSp, exactSp, cornerAvg] <;> ring

omit a b c d in
/-- A speed bounded at every corner by `F` times a nonnegative function. -/
lemma speedSq_le_of {F : ℝ} (w s : Sp l) (hw : ∀ p i, |w p i| ≤ F * s p i) :
    speedSq w ≤ F ^ 2 * ∑ p : Site l × Directions, (∑ i, s p i) ^ 2 := by
  unfold speedSq
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  have h1 : ∑ i, |w p i| ≤ F * ∑ i, s p i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hw p i
  have h0 : 0 ≤ ∑ i, |w p i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  calc (∑ i, |w p i|) ^ 2 ≤ (F * ∑ i, s p i) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ = F ^ 2 * (∑ i, s p i) ^ 2 := mul_pow _ _ _

/-- `|u v − w z| ≤ F (|v| + |z|)` for `|u|, |w| ≤ F`. -/
lemma abs_comb_sub {F u v w z : ℝ} (hu : |u| ≤ F) (hw : |w| ≤ F) : |u * v - w * z| ≤ F * (|v| + |z|) := by
  calc |u * v - w * z| ≤ |u * v| + |w * z| := abs_sub _ _
    _ = |u| * |v| + |w| * |z| := by rw [abs_mul, abs_mul]
    _ ≤ F * |v| + F * |z| :=
        add_le_add (mul_le_mul_of_nonneg_right hu (abs_nonneg _)) (mul_le_mul_of_nonneg_right hw (abs_nonneg _))
    _ = F * (|v| + |z|) := by ring

/-- `|u v + w z| ≤ F (|v| + |z|)` for `|u|, |w| ≤ F`. -/
lemma abs_comb_add {F u v w z : ℝ} (hu : |u| ≤ F) (hw : |w| ≤ F) : |u * v + w * z| ≤ F * (|v| + |z|) := by
  calc |u * v + w * z| ≤ |u * v| + |w * z| := abs_add_le _ _
    _ = |u| * |v| + |w| * |z| := by rw [abs_mul, abs_mul]
    _ ≤ F * |v| + F * |z| :=
        add_le_add (mul_le_mul_of_nonneg_right hu (abs_nonneg _)) (mul_le_mul_of_nonneg_right hw (abs_nonneg _))
    _ = F * (|v| + |z|) := by ring

variable (C : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) (Λ : Set (Site l × Axis)) [DecidablePred (· ∈ Λ)]
  {β : ℝ} (hβ : 0 ≤ β) (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsMulLeftInvariant]
  [haar.IsMulRightInvariant] (hC : C ∈ g.lieAlgebra)
  (ha0 : ∀ e, e ∉ Λ → a e = 0) (hb0 : ∀ e, e ∉ Λ → b e = 0)

include hβ hC ha0 hb0 in
/-- **The trade with the first pair kept**: for `|a|, |b| ≤ F`,
`−(secondResp reC + secondResp imC) ≤ 2 β ‖C‖² F² · gS c d · Z`. -/
theorem pair_bound_left {F : ℝ} (haF : ∀ e, |a e| ≤ F) (hbF : ∀ e, |b e| ≤ F) (V : Configuration g l) :
    -(secondResp C β (pinnedLaw Λ haar V) (reC a b c d) + secondResp C β (pinnedLaw Λ haar V) (imC a b c d))
      ≤ 2 * β * ‖C‖ ^ 2 * (F ^ 2 * gS c d) * ∫ W, Real.exp (-β * wilsonEnergy W) ∂pinnedLaw Λ haar V := by
  have hZ : 0 ≤ ∫ W, Real.exp (-β * wilsonEnergy W) ∂pinnedLaw Λ haar V :=
    integral_nonneg fun W => (Real.exp_pos _).le
  -- the real part
  have hz1 : ∀ e, e ∉ Λ → (a e * c e - b e * d e) / 2 = 0 := fun e he => by
    rw [ha0 e he, hb0 e he]
    ring
  have hre := secondResp_add_exact C Λ β haar hC (reC a b c d) _ _ hz1 hz1 V
  rw [show (fun p i => reC a b c d p i + exactSp (fun e => (a e * c e - b e * d e) / 2)
      (fun e => (a e * c e - b e * d e) / 2) p i)
      = fun p i => cornerAvg a p i * exactSp c c p i - cornerAvg b p i * exactSp d d p i from
    funext fun p => funext fun i => reC_adjust a b c d p i] at hre
  have lre := secondResp_lower C hβ (pinnedLaw Λ haar V)
    (fun p i => cornerAvg a p i * exactSp c c p i - cornerAvg b p i * exactSp d d p i)
  rw [hre] at lre
  have sre := speedSq_le_of
    (fun p i => cornerAvg a p i * exactSp c c p i - cornerAvg b p i * exactSp d d p i)
    (fun p i => |exactSp c c p i| + |exactSp d d p i|)
    (fun p i => abs_comb_sub (abs_cornerAvg_le a haF p i) (abs_cornerAvg_le b hbF p i))
  -- the imaginary part
  have hz2 : ∀ e, e ∉ Λ → (a e * d e + b e * c e) / 2 = 0 := fun e he => by
    rw [ha0 e he, hb0 e he]
    ring
  have him := secondResp_add_exact C Λ β haar hC (imC a b c d) _ _ hz2 hz2 V
  rw [show (fun p i => imC a b c d p i + exactSp (fun e => (a e * d e + b e * c e) / 2)
      (fun e => (a e * d e + b e * c e) / 2) p i)
      = fun p i => cornerAvg a p i * exactSp d d p i + cornerAvg b p i * exactSp c c p i from
    funext fun p => funext fun i => imC_adjust a b c d p i] at him
  have lim := secondResp_lower C hβ (pinnedLaw Λ haar V)
    (fun p i => cornerAvg a p i * exactSp d d p i + cornerAvg b p i * exactSp c c p i)
  rw [him] at lim
  have sim := speedSq_le_of
    (fun p i => cornerAvg a p i * exactSp d d p i + cornerAvg b p i * exactSp c c p i)
    (fun p i => |exactSp c c p i| + |exactSp d d p i|)
    (fun p i => (abs_comb_add (abs_cornerAvg_le a haF p i) (abs_cornerAvg_le b hbF p i)).trans_eq
      (by ring))
  -- together
  have hk : 0 ≤ β * ‖C‖ ^ 2 := mul_nonneg hβ (sq_nonneg _)
  have e1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left sre hk) hZ
  have e2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left sim hk) hZ
  unfold gS
  nlinarith [e1, e2, lre, lim]

include hβ hC ha0 hb0 in
/-- **The trade with the second pair kept**: for `|c|, |d| ≤ G`,
`−(secondResp reC + secondResp imC) ≤ 2 β ‖C‖² G² · gS a b · Z`. -/
theorem pair_bound_right {G : ℝ} (hcG : ∀ e, |c e| ≤ G) (hdG : ∀ e, |d e| ≤ G) (V : Configuration g l) :
    -(secondResp C β (pinnedLaw Λ haar V) (reC a b c d) + secondResp C β (pinnedLaw Λ haar V) (imC a b c d))
      ≤ 2 * β * ‖C‖ ^ 2 * (G ^ 2 * gS a b) * ∫ W, Real.exp (-β * wilsonEnergy W) ∂pinnedLaw Λ haar V := by
  have hZ : 0 ≤ ∫ W, Real.exp (-β * wilsonEnergy W) ∂pinnedLaw Λ haar V :=
    integral_nonneg fun W => (Real.exp_pos _).le
  -- the real part
  have hz1 : ∀ e, e ∉ Λ → -((a e * c e - b e * d e) / 2) = 0 := fun e he => by
    rw [ha0 e he, hb0 e he]
    ring
  have hre := secondResp_add_exact C Λ β haar hC (reC a b c d) _ _ hz1 hz1 V
  rw [show (fun p i => reC a b c d p i + exactSp (fun e => -((a e * c e - b e * d e) / 2))
      (fun e => -((a e * c e - b e * d e) / 2)) p i)
      = fun p i => -(cornerAvg c p i * exactSp a a p i) + cornerAvg d p i * exactSp b b p i from
    funext fun p => funext fun i => reC_adjust' a b c d p i] at hre
  have lre := secondResp_lower C hβ (pinnedLaw Λ haar V)
    (fun p i => -(cornerAvg c p i * exactSp a a p i) + cornerAvg d p i * exactSp b b p i)
  rw [hre] at lre
  have sre := speedSq_le_of
    (fun p i => -(cornerAvg c p i * exactSp a a p i) + cornerAvg d p i * exactSp b b p i)
    (fun p i => |exactSp a a p i| + |exactSp b b p i|)
    (fun p i => by
      have h := abs_comb_sub (v := exactSp a a p i) (z := exactSp b b p i) (abs_cornerAvg_le c hcG p i)
        (abs_cornerAvg_le d hdG p i)
      rw [show -(cornerAvg c p i * exactSp a a p i) + cornerAvg d p i * exactSp b b p i
          = -(cornerAvg c p i * exactSp a a p i - cornerAvg d p i * exactSp b b p i) by ring, abs_neg]
      exact h)
  -- the imaginary part
  have hz2 : ∀ e, e ∉ Λ → -((a e * d e + b e * c e) / 2) = 0 := fun e he => by
    rw [ha0 e he, hb0 e he]
    ring
  have him := secondResp_add_exact C Λ β haar hC (imC a b c d) _ _ hz2 hz2 V
  rw [show (fun p i => imC a b c d p i + exactSp (fun e => -((a e * d e + b e * c e) / 2))
      (fun e => -((a e * d e + b e * c e) / 2)) p i)
      = fun p i => -(cornerAvg d p i * exactSp a a p i) - cornerAvg c p i * exactSp b b p i from
    funext fun p => funext fun i => imC_adjust' a b c d p i] at him
  have lim := secondResp_lower C hβ (pinnedLaw Λ haar V)
    (fun p i => -(cornerAvg d p i * exactSp a a p i) - cornerAvg c p i * exactSp b b p i)
  rw [him] at lim
  have sim := speedSq_le_of
    (fun p i => -(cornerAvg d p i * exactSp a a p i) - cornerAvg c p i * exactSp b b p i)
    (fun p i => |exactSp a a p i| + |exactSp b b p i|)
    (fun p i => by
      have h := abs_comb_add (v := exactSp a a p i) (z := exactSp b b p i) (abs_cornerAvg_le d hdG p i)
        (abs_cornerAvg_le c hcG p i)
      rw [show -(cornerAvg d p i * exactSp a a p i) - cornerAvg c p i * exactSp b b p i
          = -(cornerAvg d p i * exactSp a a p i + cornerAvg c p i * exactSp b b p i) by ring, abs_neg]
      exact h)
  -- together
  have hk : 0 ≤ β * ‖C‖ ^ 2 := mul_nonneg hβ (sq_nonneg _)
  have e1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left sre hk) hZ
  have e2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left sim hk) hZ
  unfold gS
  nlinarith [e1, e2, lre, lim]

include hβ hC ha0 hb0 in
/-- **The trade for a complex pair** (their `commutatorForm_bound`, for `f = a + i b` and `g = c + i d`). -/
theorem pair_bound {F G : ℝ} (haF : ∀ e, |a e| ≤ F) (hbF : ∀ e, |b e| ≤ F) (hcG : ∀ e, |c e| ≤ G)
    (hdG : ∀ e, |d e| ≤ G) (V : Configuration g l) :
    -(secondResp C β (pinnedLaw Λ haar V) (reC a b c d) + secondResp C β (pinnedLaw Λ haar V) (imC a b c d))
      ≤ 2 * β * ‖C‖ ^ 2 * min (F ^ 2 * gS c d) (G ^ 2 * gS a b)
          * ∫ W, Real.exp (-β * wilsonEnergy W) ∂pinnedLaw Λ haar V := by
  rcases min_choice (F ^ 2 * gS c d) (G ^ 2 * gS a b) with hm | hm
  · rw [hm]
    exact pair_bound_left a b c d C Λ hβ haar hC ha0 hb0 haF hbF V
  · rw [hm]
    exact pair_bound_right a b c d C Λ hβ haar hC ha0 hb0 hcG hdG V

omit [DecidablePred (· ∈ Λ)] [IsProbabilityMeasure haar] [haar.IsMulLeftInvariant]
  [haar.IsMulRightInvariant] in
/-- The pair term of `MixedWard.family_split` is the second response of the halved real and imaginary parts. -/
lemma quarter_pair (ν : Measure (Configuration g l)) :
    (1 / 4) * (secondResp C β ν (crossSp a c - crossSp b d) + secondResp C β ν (crossSp a d + crossSp b c))
      = secondResp C β ν (reC a b c d) + secondResp C β ν (imC a b c d) := by
  have h1 : reC a b c d = fun p i => (1 / 2) * (crossSp a c - crossSp b d) p i := by
    funext p i
    simp only [reC, commSp, Pi.sub_apply]
    ring
  have h2 : imC a b c d = fun p i => (1 / 2) * (crossSp a d + crossSp b c) p i := by
    funext p i
    simp only [imC, commSp, Pi.add_apply]
    ring
  rw [h1, h2, secondResp_smul, secondResp_smul]
  ring

end pair

/-! ### The family -/

section family

open scoped Matrix.Norms.L2Operator
open TwistCalculus CornerTwist PinnedStiffness CommutatorForm FourthWard CommutatorBound TwoSidedWard
open MixedWard RemainderBound

variable {g : GaugeGroup} {l : ℕ+} {ι : Type*} [Fintype ι]

/-- **The bound on the second response of a family, with the pair terms traded** (their `rotation_family_bound`).
In the plane of a triple with `‖A‖, ‖B‖ ≤ 1` and `[A, B]` in the Lie algebra, for `β ≥ 0` and a family of pairs
`(a_i, b_i)` zero off the free links with `|a_i|, |b_i| ≤ F_i`: minus the second response along `[A, B]` to the sum of
the cross forms of the family is at most `(32 β² + 6 β)` times the size of the kernel of the family, plus
`2 β ‖[A, B]‖²` times the sum over the pairs of the family of the smaller of `F_i² gS a_j b_j` and `F_j² gS a_i b_i`,
all times the partition function. -/
theorem family_response_min (Λ : Set (Site l × Axis)) [DecidablePred (· ∈ Λ)] (haar : Measure g.image)
    [IsProbabilityMeasure haar] [haar.IsMulLeftInvariant] [haar.IsMulRightInvariant] {β : ℝ} (hβ : 0 ≤ β)
    {A B : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ} (hA : A ∈ g.lieAlgebra) (hB : B ∈ g.lieAlgebra)
    (hA1 : ‖A‖ ≤ 1) (hB1 : ‖B‖ ≤ 1) (hC : br A B ∈ g.lieAlgebra) {κ₁ κ₂ : ℝ} (hT : Triple A B κ₁ κ₂)
    (a b : ι → Site l × Axis → ℝ) (ha : ∀ i x, x ∉ Λ → a i x = 0) (hb : ∀ i x, x ∉ Λ → b i x = 0)
    (F : ι → ℝ) (haF : ∀ i e, |a i e| ≤ F i) (hbF : ∀ i e, |b i e| ≤ F i) (V : Configuration g l) :
    -secondResp (br A B) β (pinnedLaw Λ haar V) (∑ i, crossSp (a i) (b i))
      ≤ (32 * β ^ 2 + 6 * β) * famSize a b * ∫ W, Real.exp (-β * wilsonEnergy W) ∂pinnedLaw Λ haar V
        + ∑ i, ∑ j, 2 * β * ‖br A B‖ ^ 2 * min (F i ^ 2 * gS (a j) (b j)) (F j ^ 2 * gS (a i) (b i))
            * ∫ W, Real.exp (-β * wilsonEnergy W) ∂pinnedLaw Λ haar V := by
  rw [family_split A B a b Λ β haar hA hB hT ha hb V]
  have hl := fourth_family_lower Λ haar hβ hA hB hA1 hB1 a b ha hb V
  have hp : ∀ i j, -((1 / 4) * (secondResp (br A B) β (pinnedLaw Λ haar V)
        (crossSp (a i) (a j) - crossSp (b i) (b j))
      + secondResp (br A B) β (pinnedLaw Λ haar V) (crossSp (a i) (b j) + crossSp (b i) (a j))))
      ≤ 2 * β * ‖br A B‖ ^ 2 * min (F i ^ 2 * gS (a j) (b j)) (F j ^ 2 * gS (a i) (b i))
          * ∫ W, Real.exp (-β * wilsonEnergy W) ∂pinnedLaw Λ haar V := by
    intro i j
    rw [quarter_pair (a i) (b i) (a j) (b j) (br A B)]
    exact pair_bound (a i) (b i) (a j) (b j) (br A B) Λ hβ haar hC (ha i) (hb i)
      (haF i) (hbF i) (haF j) (hbF j) V
  have hq := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset ι)) =>
    Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset ι)) => hp i j
  simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib] at hq ⊢
  linarith

end family

end

end PairTrade

end YangMills
