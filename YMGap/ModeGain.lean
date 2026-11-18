import YMGap.PairTrade

/-!
# The gain from a family of modes, and why their modes give none in four dimensions (2026-11-18)

Tom, 2026-11-18: "Yes, the modes" (the family of modes of their `profile_response_bound`).

## What any family gives

Their `profile_response_bound` (`openai-math/lean/OAI/Probability/ClassicalON/AnnulusResponse.lean`) has two parts.
The first holds for any family: if the commutator forms of a family add up to `r` times a profile `Π`
(`system_modes_commutator`, with `r = λ_k`), the second response is quadratic (`response_imaginary_multiple`), so
the bound on the family (`rotation_family_bound`) divided by `r²` bounds the second response to `Π`. Here:

* **`gain_of_family`**: if `Σ_i cross a_i b_i = r · P` with `r > 0`, then
  `−secondResp P ≤ familyCost / r²`, with `familyCost` the right side of `PairTrade.family_response_min`.

The second part is the family itself, and the two counts `familyHSSquare ≤ 48 a⁴ k`, `Σ min ≤ 576 C² a² k`
(`ModeCosts.lean`) against `λ_k ≥ k / 2` (`dyadicLambda_lower`). Then the bound is `O((β² + β) / k)`, where the
trivial bound (`CommutatorBound.secondResp_lower`) is `O(β)`: that is the gain.

## Their modes, counted in `d` dimensions

Their modes (`LatticeModes.latticeMode`) are plane waves times a smooth profile on a box of side `L = 2^k`:
at scale `j < k` there are about `2^{dj}` frequencies of size `2^j / L`, each with weight `w_j`, `W_j = w_j²`. On the
lattice law the same modes are slowly varying functions on the links (a two-sided twist by them is a gauge
transformation up to its gradient, `TwoSidedWard`). The orders of the three quantities, from the shell sums
(the kernel of a shell is concentrated on distances `L / 2^j`, with height `2^{dj}`):

* the commutator forms add up to `Σ_j W_j 2^{dj} 2^j / L` at each corner, so the trivial bound on their second
  response is `β L^{d−2} (Σ_j W_j 2^{(d+1)j})²`;
* the Hilbert–Schmidt square of the kernel of the differences is at least its diagonal in the scales (each shell is
  a Gram kernel, so the cross terms are not negative): `L^{2d−4} Σ_j W_j² 2^{(d+4)j}`; it enters the cost with `β²`.

The ratio of the cost to the trivial bound is therefore at least

  `β L^{d−2} Σ_j W_j² 2^{(d+4)j} / (Σ_j W_j 2^{(d+1)j})²  ≥  β L^{d−2} / Σ_{j<k} 2^{(d−2)j}`

for every choice of weights (Cauchy–Schwarz, `W_j 2^{(d+1)j} = (W_j 2^{(d+4)j/2}) · 2^{(d−2)j/2}`).

* `d = 2`: the right side is `β / k`, attained at `W_j = 2^{−3j}`, their weights (`dyadicWeight_sq`). The count gives
  their three numbers: `λ_k ~ k`, the kernel `~ k`, the minimum terms `~ k`.
* `d = 4`: the right side is `β L² / Σ_{j<k} 4^j ≥ 3β/4`. **No choice of weights gives a gain**: the best is the
  trivial bound up to a constant.

This is the count of a `d`-dimensional spin model, the logarithmic capacity of the plane that the scouting record
already names as two-dimensional (`SCOUT_2026-11-18.md`, S6: "The rate source of their Lean O(n) proof is
two-dimensional"). The count is a count of orders, not a theorem of this file.

## What is not here

* A family with a gain in four dimensions. The scouting record (S7) points to the O(3) paper's stiffness iteration
  instead (`preliminary.tex`, Lemma "Stiffness iteration", its gain from each scale contributing `O(1)` to the
  variance of the current), with the twist of the plaquettes, whose spreading is scale invariant in four dimensions,
  in place of the rotation of the sites.
* `FamilyBlockStart` is not reduced. No door uses this file.
-/

namespace YangMills

namespace ModeGain

open MeasureTheory

noncomputable section

open scoped Matrix.Norms.L2Operator
open TwistCalculus CornerTwist PinnedStiffness CommutatorForm FourthWard CommutatorBound TwoSidedWard
open MixedWard RemainderBound PairTrade

variable {g : GaugeGroup} {l : ℕ+} {ι : Type*} [Fintype ι]

/-- **The cost of a family**: the right side of `PairTrade.family_response_min`. -/
def familyCost (Λ : Set (Site l × Axis)) [DecidablePred (· ∈ Λ)] (haar : Measure g.image) (β : ℝ)
    (A B : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) (a b : ι → Site l × Axis → ℝ) (F : ι → ℝ)
    (V : Configuration g l) : ℝ :=
  (32 * β ^ 2 + 6 * β) * famSize a b * ∫ W, Real.exp (-β * wilsonEnergy W) ∂pinnedLaw Λ haar V
    + ∑ i, ∑ j, 2 * β * ‖br A B‖ ^ 2 * min (F i ^ 2 * PairTrade.gS (a j) (b j)) (F j ^ 2 * PairTrade.gS (a i) (b i))
        * ∫ W, Real.exp (-β * wilsonEnergy W) ∂pinnedLaw Λ haar V

/-- **The gain from a family** (the family-independent part of their `profile_response_bound`). In the plane of a
triple with `‖A‖, ‖B‖ ≤ 1` and `[A, B]` in the Lie algebra, for `β ≥ 0`: if the cross forms of a family of pairs
`(a_i, b_i)`, zero off the free links with `|a_i|, |b_i| ≤ F_i`, add up to `r · P` with `r > 0`, then minus the
second response along `[A, B]` to the profile `P` is at most the cost of the family divided by `r²`. -/
theorem gain_of_family (Λ : Set (Site l × Axis)) [DecidablePred (· ∈ Λ)] (haar : Measure g.image)
    [IsProbabilityMeasure haar] [haar.IsMulLeftInvariant] [haar.IsMulRightInvariant] {β : ℝ} (hβ : 0 ≤ β)
    {A B : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ} (hA : A ∈ g.lieAlgebra) (hB : B ∈ g.lieAlgebra)
    (hA1 : ‖A‖ ≤ 1) (hB1 : ‖B‖ ≤ 1) (hC : br A B ∈ g.lieAlgebra) {κ₁ κ₂ : ℝ} (hT : Triple A B κ₁ κ₂)
    (a b : ι → Site l × Axis → ℝ) (ha : ∀ i x, x ∉ Λ → a i x = 0) (hb : ∀ i x, x ∉ Λ → b i x = 0)
    (F : ι → ℝ) (haF : ∀ i e, |a i e| ≤ F i) (hbF : ∀ i e, |b i e| ≤ F i) (V : Configuration g l)
    (P : Sp l) {r : ℝ} (hr : 0 < r) (hsum : ∑ i, crossSp (a i) (b i) = fun p c => r * P p c) :
    -secondResp (br A B) β (pinnedLaw Λ haar V) P ≤ familyCost Λ haar β A B a b F V / r ^ 2 := by
  have h := family_response_min Λ haar hβ hA hB hA1 hB1 hC hT a b ha hb F haF hbF V
  rw [hsum, secondResp_smul] at h
  rw [le_div_iff₀ (pow_pos hr 2)]
  unfold familyCost
  linarith

end

end ModeGain

end YangMills
