import YMGap.FamilyContraction
import YMGap.CurrentMoment

/-!
# The eleven bounds, and the lower bound for a family (2026-11-18)

Tom, 2026-11-18: "Yes, the bounds" (the third of the three pieces that the lower bound on the mixed fourth
responses of a family needs; `FamilyContraction.lean`, "What is not here").

## Their bounds

`norm_familyRemainder_le` (`openai-math/lean/OAI/Probability/ClassicalON/FamilyLower.lean`) bounds the mean of
each of the eleven sums of the remainder. A coefficient on a bond is at most `β`; the current of a row of the
kernel has second moment at most `β` times the square of the row, because the row is a gradient
(`row_current_moment`); the Cauchy–Schwarz inequality for the mean does the rest. The total is
`(6 β² + 4 β √β + β)` times the Hilbert–Schmidt square of the kernel. With the square of the paired current
dropped this is `fourth_family_lower`, and with the Ward identity in four functions and the bound on the pair
terms it is `rotation_family_bound`.

## The same on the lattice

The coefficient tensors of a configuration are the forms of the energy on the unit speeds
(`FamilyContraction.latC`), so each of the eleven sums is a form of the energy evaluated on vectors made of the
kernel: on the currents of its rows, on the currents of its columns, and on its rows themselves
(`r1_form`, …, `r11_form`). A form is bounded by `β` times the sum over the plaquettes of the product of the
sizes of its speeds there (`abs_g2_le`, `abs_g3_le`, `abs_g4_le`, from `MixedObservable.abs_ordE_le`), and the
size of a unit speed is one on its own plaquette and zero elsewhere (`bs_unit`): this is where the coefficients
vanish off a plaquette.

* Section 1: `bs` (the size of a speed on a plaquette: the sum of its absolute values at the four corners),
  `entryNorm_fld`, `abs_S2_le`, `abs_S3_le`, `abs_S4_le`, `abs_g2_le`, `abs_g3_le`, `abs_g4_le` (for axes of
  norm at most one), `bs_unit`, `sum_bs_unit`, `sum_fst`, `sum_same`.
* Section 2: `Xr`, `Yc` (the currents of the rows of the kernel along `B` and of its columns along `A`);
  `r1_form`, …, `r11_form`.
* Section 3: `rsq`, `rowSq`, `colSq` (the squares of the sizes of the rows and of the columns, summed);
  `abs_r1_le`, …, `abs_r11_le`; `remBd`;

  **`abs_remK_le`**, at every configuration, for `β ≥ 0` and `‖A‖, ‖B‖ ≤ 1`:

    `|remK C K K| ≤ 24 β (Σ_e X_e² + Σ_e Y_e²) + (8 β² + 6 β) · rowSq K`.

* Section 4: `g1_eq_Lg` (the form in one speed is `−β` times the current of `MixedWard.lean`); `IsExact` (a
  speed that is the differences of a function vanishing off the free links);
  **`moment_g1`** (their `row_current_moment`, from `CurrentMoment.current_moment`): the mean of the square of
  the form on an exact speed is at most `β` times the square of its size; `integral_remBd_le`;

  **`remK_mean_le`** (their `norm_familyRemainder_le`): for a kernel with exact rows and exact columns,

    `|mean of remK C K K| ≤ (32 β² + 6 β) (rowSq K + colSq K) · Z`.

* Section 5: the rows and the columns of the real and imaginary parts of the kernel of a family are exact
  (`kRe_row`, `kRe_col`, `kIm_row`, `kIm_col`); `famSize`;

  **`fourth_family_lower`** (their `fourth_family_lower`): the sum over the pairs of the family of
  `MixedWard.mixedC` is at least `−(32 β² + 6 β) · famSize · Z`;

  **`family_response_lower`** (their `rotation_family_bound`): in the plane of a triple, minus the second
  response along `[A, B]` to the sum of the cross forms of the family is at most
  `(32 β² + 6 β) · famSize · Z` plus a quarter of `β ‖[A, B]‖²` times the squares of the cross forms of the
  pairs of the family, times `Z`.

## Where it differs from theirs

* The constant is `32 β² + 6 β`, with no `β √β`: a product of two factors is bounded here by half the sum of
  their squares at every configuration, where they use the Cauchy–Schwarz inequality for the mean. The two have
  the same orders in `β`, at `0` and at infinity.
* The size of the kernel is in the sizes of its rows and columns on the plaquettes (`rowSq`, `colSq`), not the
  Hilbert–Schmidt square. Each is at most four times the Hilbert–Schmidt square (`rsq_le`).
* The pair terms of `family_response_lower` are bounded by `CommutatorBound.secondResp_lower`
  (`MixedWard.family_lower_of_mixed`): the trade that gives the minimum of their `commutatorForm_bound` is not
  applied to them.

## What is not here

* The trade for the pair terms. (Same day, `PairTrade.lean`: `pair_bound`, `family_response_min`.)
* The size of the kernel of a family of modes in terms of the family (their `ModeCosts`:
  `familyHSSquare (modeDifferences) ≤ 48 a⁴ k`).
* That a gauge group of the public specification has a triple of norm at most one, with `[A, B]` in the Lie
  algebra.
* The gain: the use of this bound in the iteration of the stiffness (their `AnnulusResponse`, `PinnedBlocks`).
  `FamilyBlockStart` is not reduced. No door uses this file.
-/

namespace YangMills

namespace RemainderBound

open MeasureTheory

noncomputable section

/-! ### 1. The forms of the energy are bounded by the sizes of the speeds on the plaquettes -/

section forms

open scoped Matrix.Norms.L2Operator
open TwistCalculus CornerTwist PinnedStiffness CommutatorForm FourthWard CommutatorBound TwoSidedWard
open MixedWard MixedObservable FamilyContraction

variable {g : GaugeGroup} {l : ℕ+}

/-- **The size of a speed on a plaquette**: the sum of its absolute values at the four corners. -/
def bs (u : Cn l → ℝ) (p : Site l × Directions) : ℝ := ∑ c : Fin 4, |u (p, c)|

lemma bs_nonneg (u : Cn l → ℝ) (p : Site l × Directions) : 0 ≤ bs u p :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma entryNorm_fld (u : Cn l → ℝ) (C : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) (p : Site l × Directions) :
    entryNorm (fld u C p) = bs u p * ‖C‖ := by
  unfold entryNorm fld bs
  rw [Fin.sum_univ_four]
  simp only [norm_real_smul]
  ring

lemma bs_mul_norm_le {C : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ} (hC : ‖C‖ ≤ 1) (u : Cn l → ℝ) (p : Site l × Directions) :
    bs u p * ‖C‖ ≤ bs u p :=
  mul_le_of_le_one_right (bs_nonneg u p) hC

variable (W : Configuration g l)

lemma abs_ordE2_le (D0 D1 : Site l × Directions → Fin 4 → Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) :
    |ordE [D0, D1] W| ≤ ∑ p, entryNorm (D0 p) * entryNorm (D1 p) := by
  have h := abs_ordE_le W [D0, D1]
  simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] using h

lemma abs_ordE3_le (D0 D1 D2 : Site l × Directions → Fin 4 → Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) :
    |ordE [D0, D1, D2] W| ≤ ∑ p, entryNorm (D0 p) * (entryNorm (D1 p) * entryNorm (D2 p)) := by
  have h := abs_ordE_le W [D0, D1, D2]
  simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] using h

lemma abs_ordE4_le (D0 D1 D2 D3 : Site l × Directions → Fin 4 → Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) :
    |ordE [D0, D1, D2, D3] W|
      ≤ ∑ p, entryNorm (D0 p) * (entryNorm (D1 p) * (entryNorm (D2 p) * entryNorm (D3 p))) := by
  have h := abs_ordE_le W [D0, D1, D2, D3]
  simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] using h

lemma abs_S2_le (E0 E1 : Site l × Directions → Fin 4 → Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) :
    |S2 W E0 E1| ≤ ∑ p, entryNorm (E0 p) * entryNorm (E1 p) := by
  obtain ⟨Bd, hBd⟩ : ∃ Bd : ℝ, Bd = ∑ p, entryNorm (E0 p) * entryNorm (E1 p) := ⟨_, rfl⟩
  have h0 : -Bd ≤ ordE [E0, E1] W ∧ ordE [E0, E1] W ≤ Bd := abs_le.mp (by
    rw [hBd]
    exact abs_ordE2_le W E0 E1)
  have h1 : -Bd ≤ ordE [E1, E0] W ∧ ordE [E1, E0] W ≤ Bd := abs_le.mp (by
    rw [hBd]
    exact (abs_ordE2_le W E1 E0).trans_eq (Finset.sum_congr rfl fun p _ => by ring))
  rw [← hBd]
  unfold S2
  rw [abs_le]
  constructor <;> linarith [h0.1, h0.2, h1.1, h1.2]

lemma abs_S3_le (E0 E1 E2 : Site l × Directions → Fin 4 → Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) :
    |S3 W E0 E1 E2| ≤ ∑ p, entryNorm (E0 p) * (entryNorm (E1 p) * entryNorm (E2 p)) := by
  obtain ⟨Bd, hBd⟩ : ∃ Bd : ℝ, Bd = ∑ p, entryNorm (E0 p) * (entryNorm (E1 p) * entryNorm (E2 p)) := ⟨_, rfl⟩
  have h0 : -Bd ≤ ordE [E0, E1, E2] W ∧ ordE [E0, E1, E2] W ≤ Bd := abs_le.mp (by
    rw [hBd]
    exact (abs_ordE3_le W E0 E1 E2).trans_eq (Finset.sum_congr rfl fun p _ => by ring))
  have h1 : -Bd ≤ ordE [E0, E2, E1] W ∧ ordE [E0, E2, E1] W ≤ Bd := abs_le.mp (by
    rw [hBd]
    exact (abs_ordE3_le W E0 E2 E1).trans_eq (Finset.sum_congr rfl fun p _ => by ring))
  have h2 : -Bd ≤ ordE [E1, E0, E2] W ∧ ordE [E1, E0, E2] W ≤ Bd := abs_le.mp (by
    rw [hBd]
    exact (abs_ordE3_le W E1 E0 E2).trans_eq (Finset.sum_congr rfl fun p _ => by ring))
  have h3 : -Bd ≤ ordE [E1, E2, E0] W ∧ ordE [E1, E2, E0] W ≤ Bd := abs_le.mp (by
    rw [hBd]
    exact (abs_ordE3_le W E1 E2 E0).trans_eq (Finset.sum_congr rfl fun p _ => by ring))
  have h4 : -Bd ≤ ordE [E2, E0, E1] W ∧ ordE [E2, E0, E1] W ≤ Bd := abs_le.mp (by
    rw [hBd]
    exact (abs_ordE3_le W E2 E0 E1).trans_eq (Finset.sum_congr rfl fun p _ => by ring))
  have h5 : -Bd ≤ ordE [E2, E1, E0] W ∧ ordE [E2, E1, E0] W ≤ Bd := abs_le.mp (by
    rw [hBd]
    exact (abs_ordE3_le W E2 E1 E0).trans_eq (Finset.sum_congr rfl fun p _ => by ring))
  rw [← hBd]
  unfold S3
  rw [abs_le]
  constructor <;> linarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2]

lemma abs_S4_le (E0 E1 E2 E3 : Site l × Directions → Fin 4 → Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) :
    |S4 W E0 E1 E2 E3| ≤ ∑ p, entryNorm (E0 p) * (entryNorm (E1 p) * (entryNorm (E2 p) * entryNorm (E3 p))) := by
  obtain ⟨Bd, hBd⟩ : ∃ Bd : ℝ, Bd = ∑ p, entryNorm (E0 p) * (entryNorm (E1 p) * (entryNorm (E2 p) * entryNorm (E3 p))) := ⟨_, rfl⟩
  have h0 : -Bd ≤ ordE [E0, E1, E2, E3] W ∧ ordE [E0, E1, E2, E3] W ≤ Bd := abs_le.mp (by
    rw [hBd]
    exact (abs_ordE4_le W E0 E1 E2 E3).trans_eq (Finset.sum_congr rfl fun p _ => by ring))
  have h1 : -Bd ≤ ordE [E0, E1, E3, E2] W ∧ ordE [E0, E1, E3, E2] W ≤ Bd := abs_le.mp (by
    rw [hBd]
    exact (abs_ordE4_le W E0 E1 E3 E2).trans_eq (Finset.sum_congr rfl fun p _ => by ring))
  have h2 : -Bd ≤ ordE [E0, E2, E1, E3] W ∧ ordE [E0, E2, E1, E3] W ≤ Bd := abs_le.mp (by
    rw [hBd]
    exact (abs_ordE4_le W E0 E2 E1 E3).trans_eq (Finset.sum_congr rfl fun p _ => by ring))
  have h3 : -Bd ≤ ordE [E0, E2, E3, E1] W ∧ ordE [E0, E2, E3, E1] W ≤ Bd := abs_le.mp (by
    rw [hBd]
    exact (abs_ordE4_le W E0 E2 E3 E1).trans_eq (Finset.sum_congr rfl fun p _ => by ring))
  have h4 : -Bd ≤ ordE [E0, E3, E1, E2] W ∧ ordE [E0, E3, E1, E2] W ≤ Bd := abs_le.mp (by
    rw [hBd]
    exact (abs_ordE4_le W E0 E3 E1 E2).trans_eq (Finset.sum_congr rfl fun p _ => by ring))
  have h5 : -Bd ≤ ordE [E0, E3, E2, E1] W ∧ ordE [E0, E3, E2, E1] W ≤ Bd := abs_le.mp (by
    rw [hBd]
    exact (abs_ordE4_le W E0 E3 E2 E1).trans_eq (Finset.sum_congr rfl fun p _ => by ring))
  have h6 : -Bd ≤ ordE [E1, E0, E2, E3] W ∧ ordE [E1, E0, E2, E3] W ≤ Bd := abs_le.mp (by
    rw [hBd]
    exact (abs_ordE4_le W E1 E0 E2 E3).trans_eq (Finset.sum_congr rfl fun p _ => by ring))
  have h7 : -Bd ≤ ordE [E1, E0, E3, E2] W ∧ ordE [E1, E0, E3, E2] W ≤ Bd := abs_le.mp (by
    rw [hBd]
    exact (abs_ordE4_le W E1 E0 E3 E2).trans_eq (Finset.sum_congr rfl fun p _ => by ring))
  have h8 : -Bd ≤ ordE [E1, E2, E0, E3] W ∧ ordE [E1, E2, E0, E3] W ≤ Bd := abs_le.mp (by
    rw [hBd]
    exact (abs_ordE4_le W E1 E2 E0 E3).trans_eq (Finset.sum_congr rfl fun p _ => by ring))
  have h9 : -Bd ≤ ordE [E1, E2, E3, E0] W ∧ ordE [E1, E2, E3, E0] W ≤ Bd := abs_le.mp (by
    rw [hBd]
    exact (abs_ordE4_le W E1 E2 E3 E0).trans_eq (Finset.sum_congr rfl fun p _ => by ring))
  have h10 : -Bd ≤ ordE [E1, E3, E0, E2] W ∧ ordE [E1, E3, E0, E2] W ≤ Bd := abs_le.mp (by
    rw [hBd]
    exact (abs_ordE4_le W E1 E3 E0 E2).trans_eq (Finset.sum_congr rfl fun p _ => by ring))
  have h11 : -Bd ≤ ordE [E1, E3, E2, E0] W ∧ ordE [E1, E3, E2, E0] W ≤ Bd := abs_le.mp (by
    rw [hBd]
    exact (abs_ordE4_le W E1 E3 E2 E0).trans_eq (Finset.sum_congr rfl fun p _ => by ring))
  have h12 : -Bd ≤ ordE [E2, E0, E1, E3] W ∧ ordE [E2, E0, E1, E3] W ≤ Bd := abs_le.mp (by
    rw [hBd]
    exact (abs_ordE4_le W E2 E0 E1 E3).trans_eq (Finset.sum_congr rfl fun p _ => by ring))
  have h13 : -Bd ≤ ordE [E2, E0, E3, E1] W ∧ ordE [E2, E0, E3, E1] W ≤ Bd := abs_le.mp (by
    rw [hBd]
    exact (abs_ordE4_le W E2 E0 E3 E1).trans_eq (Finset.sum_congr rfl fun p _ => by ring))
  have h14 : -Bd ≤ ordE [E2, E1, E0, E3] W ∧ ordE [E2, E1, E0, E3] W ≤ Bd := abs_le.mp (by
    rw [hBd]
    exact (abs_ordE4_le W E2 E1 E0 E3).trans_eq (Finset.sum_congr rfl fun p _ => by ring))
  have h15 : -Bd ≤ ordE [E2, E1, E3, E0] W ∧ ordE [E2, E1, E3, E0] W ≤ Bd := abs_le.mp (by
    rw [hBd]
    exact (abs_ordE4_le W E2 E1 E3 E0).trans_eq (Finset.sum_congr rfl fun p _ => by ring))
  have h16 : -Bd ≤ ordE [E2, E3, E0, E1] W ∧ ordE [E2, E3, E0, E1] W ≤ Bd := abs_le.mp (by
    rw [hBd]
    exact (abs_ordE4_le W E2 E3 E0 E1).trans_eq (Finset.sum_congr rfl fun p _ => by ring))
  have h17 : -Bd ≤ ordE [E2, E3, E1, E0] W ∧ ordE [E2, E3, E1, E0] W ≤ Bd := abs_le.mp (by
    rw [hBd]
    exact (abs_ordE4_le W E2 E3 E1 E0).trans_eq (Finset.sum_congr rfl fun p _ => by ring))
  have h18 : -Bd ≤ ordE [E3, E0, E1, E2] W ∧ ordE [E3, E0, E1, E2] W ≤ Bd := abs_le.mp (by
    rw [hBd]
    exact (abs_ordE4_le W E3 E0 E1 E2).trans_eq (Finset.sum_congr rfl fun p _ => by ring))
  have h19 : -Bd ≤ ordE [E3, E0, E2, E1] W ∧ ordE [E3, E0, E2, E1] W ≤ Bd := abs_le.mp (by
    rw [hBd]
    exact (abs_ordE4_le W E3 E0 E2 E1).trans_eq (Finset.sum_congr rfl fun p _ => by ring))
  have h20 : -Bd ≤ ordE [E3, E1, E0, E2] W ∧ ordE [E3, E1, E0, E2] W ≤ Bd := abs_le.mp (by
    rw [hBd]
    exact (abs_ordE4_le W E3 E1 E0 E2).trans_eq (Finset.sum_congr rfl fun p _ => by ring))
  have h21 : -Bd ≤ ordE [E3, E1, E2, E0] W ∧ ordE [E3, E1, E2, E0] W ≤ Bd := abs_le.mp (by
    rw [hBd]
    exact (abs_ordE4_le W E3 E1 E2 E0).trans_eq (Finset.sum_congr rfl fun p _ => by ring))
  have h22 : -Bd ≤ ordE [E3, E2, E0, E1] W ∧ ordE [E3, E2, E0, E1] W ≤ Bd := abs_le.mp (by
    rw [hBd]
    exact (abs_ordE4_le W E3 E2 E0 E1).trans_eq (Finset.sum_congr rfl fun p _ => by ring))
  have h23 : -Bd ≤ ordE [E3, E2, E1, E0] W ∧ ordE [E3, E2, E1, E0] W ≤ Bd := abs_le.mp (by
    rw [hBd]
    exact (abs_ordE4_le W E3 E2 E1 E0).trans_eq (Finset.sum_congr rfl fun p _ => by ring))
  rw [← hBd]
  unfold S4
  rw [abs_le]
  constructor <;> linarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2, h6.1,
    h6.2, h7.1, h7.2, h8.1, h8.2, h9.1, h9.2, h10.1, h10.2, h11.1, h11.2, h12.1, h12.2, h13.1, h13.2,
    h14.1, h14.2, h15.1, h15.2, h16.1, h16.2, h17.1, h17.2, h18.1, h18.2, h19.1, h19.2, h20.1, h20.2,
    h21.1, h21.2, h22.1, h22.2, h23.1, h23.2]

/-! #### The forms of the energy in two, three and four speeds -/

variable {β : ℝ} (hβ : 0 ≤ β) {C1 C2 C3 C4 : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ}

include hβ in
/-- **The form in two speeds is bounded**, for axes of norm at most one: by `β` times the sum over the
plaquettes of the product of the sizes of the two speeds there. -/
theorem abs_g2_le (h1 : ‖C1‖ ≤ 1) (h2 : ‖C2‖ ≤ 1) (u1 u2 : Cn l → ℝ) :
    |g2 β C1 C2 W u1 u2| ≤ β * ∑ p, bs u1 p * bs u2 p := by
  unfold g2
  rw [abs_mul, abs_neg, abs_of_nonneg hβ]
  refine mul_le_mul_of_nonneg_left ((abs_S2_le W _ _).trans (Finset.sum_le_sum fun p _ => ?_)) hβ
  rw [entryNorm_fld, entryNorm_fld]
  exact mul_le_mul (bs_mul_norm_le h1 u1 p) (bs_mul_norm_le h2 u2 p)
    (mul_nonneg (bs_nonneg _ _) (norm_nonneg _)) (bs_nonneg _ _)

include hβ in
/-- In three speeds. -/
theorem abs_g3_le (h1 : ‖C1‖ ≤ 1) (h2 : ‖C2‖ ≤ 1) (h3 : ‖C3‖ ≤ 1) (u1 u2 u3 : Cn l → ℝ) :
    |g3 β C1 C2 C3 W u1 u2 u3| ≤ β * ∑ p, bs u1 p * (bs u2 p * bs u3 p) := by
  unfold g3
  rw [abs_mul, abs_neg, abs_of_nonneg hβ]
  refine mul_le_mul_of_nonneg_left ((abs_S3_le W _ _ _).trans (Finset.sum_le_sum fun p _ => ?_)) hβ
  rw [entryNorm_fld, entryNorm_fld, entryNorm_fld]
  have n2 := mul_nonneg (bs_nonneg u2 p) (norm_nonneg C2)
  have n3 := mul_nonneg (bs_nonneg u3 p) (norm_nonneg C3)
  exact mul_le_mul (bs_mul_norm_le h1 u1 p)
    (mul_le_mul (bs_mul_norm_le h2 u2 p) (bs_mul_norm_le h3 u3 p) n3 (bs_nonneg _ _))
    (mul_nonneg n2 n3) (bs_nonneg _ _)

include hβ in
/-- In four speeds. -/
theorem abs_g4_le (h1 : ‖C1‖ ≤ 1) (h2 : ‖C2‖ ≤ 1) (h3 : ‖C3‖ ≤ 1) (h4 : ‖C4‖ ≤ 1)
    (u1 u2 u3 u4 : Cn l → ℝ) :
    |g4 β C1 C2 C3 C4 W u1 u2 u3 u4| ≤ β * ∑ p, bs u1 p * (bs u2 p * (bs u3 p * bs u4 p)) := by
  unfold g4
  rw [abs_mul, abs_neg, abs_of_nonneg hβ]
  refine mul_le_mul_of_nonneg_left ((abs_S4_le W _ _ _ _).trans (Finset.sum_le_sum fun p _ => ?_)) hβ
  rw [entryNorm_fld, entryNorm_fld, entryNorm_fld, entryNorm_fld]
  have n2 := mul_nonneg (bs_nonneg u2 p) (norm_nonneg C2)
  have n3 := mul_nonneg (bs_nonneg u3 p) (norm_nonneg C3)
  have n4 := mul_nonneg (bs_nonneg u4 p) (norm_nonneg C4)
  exact mul_le_mul (bs_mul_norm_le h1 u1 p)
    (mul_le_mul (bs_mul_norm_le h2 u2 p)
      (mul_le_mul (bs_mul_norm_le h3 u3 p) (bs_mul_norm_le h4 u4 p) n4 (bs_nonneg _ _))
      (mul_nonneg n3 n4) (bs_nonneg _ _))
    (mul_nonneg n2 (mul_nonneg n3 n4)) (bs_nonneg _ _)

/-! #### The unit speeds -/

omit W in
/-- The size of a unit speed on a plaquette: one on its own plaquette, zero elsewhere. -/
lemma bs_unit (e : Cn l) (p : Site l × Directions) :
    bs (unitE e) p = if p = e.1 then 1 else 0 := by
  obtain ⟨p0, c0⟩ := e
  unfold bs unitE
  by_cases hp : p = p0
  · subst hp
    rw [if_pos rfl]
    have hc : ∀ c : Fin 4, |(if (p, c0) = (p, c) then (1 : ℝ) else 0)| = if c = c0 then 1 else 0 := by
      intro c
      by_cases h : c = c0
      · subst h
        simp
      · rw [if_neg h, if_neg (fun h' => h (Prod.mk.inj h').2.symm), abs_zero]
    simp only [hc, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  · rw [if_neg hp]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [if_neg (fun h' => hp (Prod.mk.inj h').1.symm), abs_zero]

omit W in
lemma sum_bs_unit (e : Cn l) (F : Site l × Directions → ℝ) :
    ∑ p, bs (unitE e) p * F p = F e.1 := by
  simp only [bs_unit, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

omit W in
lemma sum_bs_unit2 (e e' : Cn l) (F : Site l × Directions → ℝ) :
    ∑ p, bs (unitE e) p * (bs (unitE e') p * F p) = if e.1 = e'.1 then F e.1 else 0 := by
  rw [sum_bs_unit e (fun p => bs (unitE e') p * F p)]
  simp only [bs_unit, ite_mul, one_mul, zero_mul]

omit W in
/-- A sum over the corners of a function of the plaquette is four times the sum over the plaquettes. -/
lemma sum_fst (F : Site l × Directions → ℝ) : ∑ e : Cn l, F e.1 = 4 * ∑ p, F p := by
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp

omit W in
/-- A plaquette has four corners. -/
lemma sum_same (q : Site l × Directions) :
    ∑ e : Cn l, (if q = e.1 then (1 : ℝ) else 0) = 4 := by
  rw [sum_fst (fun p => if q = p then (1 : ℝ) else 0)]
  simp

end forms

/-! ### 2. The eleven sums as forms on the currents of the rows and columns of the kernel -/

section terms

open scoped Matrix.Norms.L2Operator
open TwistCalculus CornerTwist PinnedStiffness CommutatorForm FourthWard CommutatorBound TwoSidedWard
open MixedWard MixedObservable FamilyContraction

variable {g : GaugeGroup} {l : ℕ+}
variable (W : Configuration g l) (β : ℝ) (A B : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ)
  (K : Cn l → Cn l → ℝ)

/-- **The currents of the rows of the kernel**, along `B`: the form `b` on each row. -/
def Xr : Cn l → ℝ := fun e => g1 β B W (K e)

/-- **The currents of the columns of the kernel**, along `A`: the form `a` on each column. -/
def Yc : Cn l → ℝ := fun e' => g1 β A W (fun e => K e e')

lemma lin1_ab_row (e : Cn l) (v : Cn l → ℝ) :
    lin1 ((latC W β A B).ab e) v = g2 β A B W (unitE e) v :=
  (expand1 (g2 β A B W (unitE e)) (g2_add2 W β A B (unitE e)) (g2_smul2 W β A B (unitE e)) v).symm

lemma lin2_aab_row (e : Cn l) (w v : Cn l → ℝ) :
    lin2 ((latC W β A B).aab e) w v = g3 β A A B W (unitE e) w v :=
  (expand2 (g3 β A A B W (unitE e)) (g3_add2 W β A A B (unitE e)) (g3_smul2 W β A A B (unitE e))
    (g3_add3 W β A A B (unitE e)) (g3_smul3 W β A A B (unitE e)) w v).symm

lemma lin2_abb_row (e : Cn l) (v z : Cn l → ℝ) :
    lin2 ((latC W β A B).abb e) v z = g3 β A B B W (unitE e) v z :=
  (expand2 (g3 β A B B W (unitE e)) (g3_add2 W β A B B (unitE e)) (g3_smul2 W β A B B (unitE e))
    (g3_add3 W β A B B (unitE e)) (g3_smul3 W β A B B (unitE e)) v z).symm

lemma lin2_aab_mid (e' : Cn l) (u v : Cn l → ℝ) :
    lin2 (fun e e'' => (latC W β A B).aab e e' e'') u v = g3 β A A B W u (unitE e') v :=
  (expand2 (fun u v => g3 β A A B W u (unitE e') v)
    (fun x y w => g3_add1 W β A A B x y (unitE e') w)
    (fun c x w => g3_smul1 W β A A B c x (unitE e') w)
    (fun u x y => g3_add3 W β A A B u (unitE e') x y)
    (fun u c x => g3_smul3 W β A A B u (unitE e') c x) u v).symm

lemma lin2_aabb_row (e e' : Cn l) (v z : Cn l → ℝ) :
    lin2 ((latC W β A B).aabb e e') v z = g4 β A A B B W (unitE e) (unitE e') v z :=
  (expand2 (g4 β A A B B W (unitE e) (unitE e')) (g4_add3 W β A A B B (unitE e) (unitE e'))
    (g4_smul3 W β A A B B (unitE e) (unitE e')) (g4_add4 W β A A B B (unitE e) (unitE e'))
    (g4_smul4 W β A A B B (unitE e) (unitE e')) v z).symm

lemma r1_form : r1 (latC W β A B) K K = g2 β A A W (Xr W β B K) (Xr W β B K) := by
  rw [← lin2_aa W β A B]
  unfold r1 lin2 Xr
  simp only [lin1_b]

lemma r2_form : r2 (latC W β A B) K K = g2 β A B W (Xr W β B K) (Yc W β A K) := by
  rw [← lin2_ab W β A B]
  unfold r2 lin2 Xr Yc
  simp only [lin1_a, lin1_b]

lemma r3_form : r3 (latC W β A B) K K = g2 β A B W (Xr W β B K) (Yc W β A K) := by
  rw [← lin2_ab W β A B]
  unfold r3 lin2 Xr Yc
  simp only [lin1_a, lin1_b]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun e' _ => ?_
  ring

lemma r4_form : r4 (latC W β A B) K K = g2 β B B W (Yc W β A K) (Yc W β A K) := by
  rw [← lin2_bb W β A B]
  unfold r4 lin2 Yc
  simp only [lin1_a]

lemma r5_form :
    r5 (latC W β A B) K K = ∑ e, ∑ e', (latC W β A B).aa e e' * g2 β B B W (K e) (K e') := by
  unfold r5
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun e' _ => ?_
  rw [← lin2_bb W β A B (K e) (K e')]
  unfold lin2
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  ring

lemma r6_form :
    r6 (latC W β A B) K K
      = ∑ e, ∑ e', g2 β A B W (unitE e) (K e') * g2 β A B W (unitE e') (K e) := by
  unfold r6
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e' _ => ?_
  rw [← lin1_ab_row W β A B e (K e'), ← lin1_ab_row W β A B e' (K e)]
  unfold lin1
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  ring

lemma r7_form :
    r7 (latC W β A B) K K = ∑ e, g3 β A A B W (unitE e) (Xr W β B K) (K e) := by
  unfold r7
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← lin2_aab_row W β A B e]
  unfold lin2 Xr
  simp only [lin1_b]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  ring

lemma r8_form :
    r8 (latC W β A B) K K = ∑ e, g3 β A B B W (unitE e) (K e) (Yc W β A K) := by
  unfold r8
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← lin2_abb_row W β A B e]
  unfold lin2 Yc
  simp only [lin1_a]

lemma r9_form :
    r9 (latC W β A B) K K = ∑ e', g3 β A A B W (Xr W β B K) (unitE e') (K e') := by
  unfold r9
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e' _ => ?_
  rw [← lin2_aab_mid W β A B e']
  unfold lin2 Xr
  simp only [lin1_b]

lemma r10_form :
    r10 (latC W β A B) K K = ∑ e', g3 β A B B W (unitE e') (Yc W β A K) (K e') := by
  unfold r10
  refine Finset.sum_congr rfl fun e' _ => ?_
  rw [← lin2_abb_row W β A B e']
  unfold lin2 Yc
  simp only [lin1_a]

lemma r11_form :
    r11 (latC W β A B) K K
      = ∑ e, ∑ e', g4 β A A B B W (unitE e) (unitE e') (K e) (K e') := by
  unfold r11
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun e' _ => ?_
  rw [← lin2_aabb_row W β A B e e']
  rfl

end terms

/-! ### 3. The eleven bounds, at every configuration -/

section bounds

open scoped Matrix.Norms.L2Operator
open TwistCalculus CornerTwist PinnedStiffness CommutatorForm FourthWard CommutatorBound TwoSidedWard
open MixedWard MixedObservable FamilyContraction

variable {g : GaugeGroup} {l : ℕ+}

lemma mul_le_half_sq (x y : ℝ) : x * y ≤ (x ^ 2 + y ^ 2) / 2 := by
  nlinarith [sq_nonneg (x - y)]

/-- **The square of the size of a speed**, summed over the plaquettes. -/
def rsq (u : Cn l → ℝ) : ℝ := ∑ p, bs u p ^ 2

lemma rsq_nonneg (u : Cn l → ℝ) : 0 ≤ rsq u := Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma single_le_rsq (u : Cn l → ℝ) (p : Site l × Directions) : bs u p ^ 2 ≤ rsq u :=
  Finset.single_le_sum (f := fun p => bs u p ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ p)

/-- The square of the size on the plaquettes is at most four times the sum of the squares. -/
lemma rsq_le (u : Cn l → ℝ) : rsq u ≤ 4 * ∑ e, u e ^ 2 := by
  have e : ∑ e : Cn l, u e ^ 2 = ∑ p, ∑ c, u (p, c) ^ 2 := Fintype.sum_prod_type _
  rw [e, Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin 4))) (f := fun c => |u (p, c)|)
  simp only [Finset.card_univ, Fintype.card_fin, sq_abs, Nat.cast_ofNat] at h
  exact h

/-- **The row size of a kernel**: the sum over its rows of the squares of their sizes on the plaquettes. -/
def rowSq (K : Cn l → Cn l → ℝ) : ℝ := ∑ e, rsq (K e)

/-- **The column size of a kernel.** -/
def colSq (K : Cn l → Cn l → ℝ) : ℝ := ∑ e', rsq (fun e => K e e')

lemma rowSq_nonneg (K : Cn l → Cn l → ℝ) : 0 ≤ rowSq K := Finset.sum_nonneg fun _ _ => rsq_nonneg _

lemma colSq_nonneg (K : Cn l → Cn l → ℝ) : 0 ≤ colSq K := Finset.sum_nonneg fun _ _ => rsq_nonneg _

/-- Two corners of the same plaquette. -/
def ind (e e' : Cn l) : ℝ := if e.1 = e'.1 then 1 else 0

lemma ind_nonneg (e e' : Cn l) : 0 ≤ ind e e' := by
  unfold ind
  split_ifs <;> norm_num

lemma sum_ind_right (e : Cn l) : ∑ e' : Cn l, ind e e' = 4 := sum_same e.1

lemma sum_ind_left (e' : Cn l) : ∑ e : Cn l, ind e e' = 4 := by
  rw [← sum_same e'.1]
  exact Finset.sum_congr rfl fun e _ => if_congr eq_comm rfl rfl

lemma ind_sum (R : Cn l → ℝ) :
    ∑ e : Cn l, ∑ e' : Cn l, ind e e' * ((R e + R e') / 2) = 4 * ∑ e, R e := by
  have h1 : ∑ e : Cn l, ∑ e' : Cn l, ind e e' * (R e / 2) = 2 * ∑ e, R e := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← Finset.sum_mul, sum_ind_right]
    ring
  have h2 : ∑ e : Cn l, ∑ e' : Cn l, ind e e' * (R e' / 2) = 2 * ∑ e, R e := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e' _ => ?_
    rw [← Finset.sum_mul, sum_ind_left]
    ring
  calc ∑ e : Cn l, ∑ e' : Cn l, ind e e' * ((R e + R e') / 2)
      = ∑ e : Cn l, ∑ e' : Cn l, (ind e e' * (R e / 2) + ind e e' * (R e' / 2)) :=
        Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun e' _ => by ring
    _ = (∑ e : Cn l, ∑ e' : Cn l, ind e e' * (R e / 2))
          + ∑ e : Cn l, ∑ e' : Cn l, ind e e' * (R e' / 2) := by
        simp only [Finset.sum_add_distrib]
    _ = 4 * ∑ e, R e := by
        rw [h1, h2]
        ring

lemma sum_bs_unit_pair (e e' : Cn l) : ∑ p, bs (unitE e) p * bs (unitE e') p = ind e e' := by
  have h := sum_bs_unit2 e e' (fun _ => (1 : ℝ))
  simp only [mul_one] at h
  exact h

variable (W : Configuration g l) {β : ℝ} (hβ : 0 ≤ β) {A B : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ}
  (hA1 : ‖A‖ ≤ 1) (hB1 : ‖B‖ ≤ 1) (K : Cn l → Cn l → ℝ)

include hβ in
/-- The form in two speeds, by the squares of their sizes. -/
lemma abs_g2_half {C1 C2 : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ} (h1 : ‖C1‖ ≤ 1) (h2 : ‖C2‖ ≤ 1)
    (u1 u2 : Cn l → ℝ) : |g2 β C1 C2 W u1 u2| ≤ β * ((rsq u1 + rsq u2) / 2) := by
  refine (abs_g2_le W hβ h1 h2 u1 u2).trans (mul_le_mul_of_nonneg_left ?_ hβ)
  refine (Finset.sum_le_sum fun p _ => mul_le_half_sq (bs u1 p) (bs u2 p)).trans_eq ?_
  unfold rsq
  rw [← Finset.sum_div, Finset.sum_add_distrib]

include hβ in
/-- The form in two speeds, by the sums of their squares. -/
lemma abs_g2_sq {C1 C2 : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ} (h1 : ‖C1‖ ≤ 1) (h2 : ‖C2‖ ≤ 1)
    (u1 u2 : Cn l → ℝ) :
    |g2 β C1 C2 W u1 u2| ≤ 2 * β * (∑ e, u1 e ^ 2 + ∑ e, u2 e ^ 2) := by
  refine (abs_g2_half W hβ h1 h2 u1 u2).trans ?_
  have hx := rsq_le u1
  have hy := rsq_le u2
  calc β * ((rsq u1 + rsq u2) / 2) ≤ β * ((4 * ∑ e, u1 e ^ 2 + 4 * ∑ e, u2 e ^ 2) / 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hβ
    _ = 2 * β * (∑ e, u1 e ^ 2 + ∑ e, u2 e ^ 2) := by ring

include hβ hA1 in
lemma abs_r1_le : |r1 (latC W β A B) K K| ≤ 4 * β * ∑ e, Xr W β B K e ^ 2 := by
  rw [r1_form]
  refine (abs_g2_sq W hβ hA1 hA1 _ _).trans_eq ?_
  ring

include hβ hA1 hB1 in
lemma abs_r2_le :
    |r2 (latC W β A B) K K| ≤ 2 * β * (∑ e, Xr W β B K e ^ 2 + ∑ e, Yc W β A K e ^ 2) := by
  rw [r2_form]
  exact abs_g2_sq W hβ hA1 hB1 _ _

include hβ hA1 hB1 in
lemma abs_r3_le :
    |r3 (latC W β A B) K K| ≤ 2 * β * (∑ e, Xr W β B K e ^ 2 + ∑ e, Yc W β A K e ^ 2) := by
  rw [r3_form]
  exact abs_g2_sq W hβ hA1 hB1 _ _

include hβ hB1 in
lemma abs_r4_le : |r4 (latC W β A B) K K| ≤ 4 * β * ∑ e, Yc W β A K e ^ 2 := by
  rw [r4_form]
  refine (abs_g2_sq W hβ hB1 hB1 _ _).trans_eq ?_
  ring

include hβ hA1 in
/-- The coefficient of two `A` slots is at most `β`, and vanishes off a plaquette. -/
lemma abs_aa_le (e e' : Cn l) : |(latC W β A B).aa e e'| ≤ β * ind e e' := by
  show |g2 β A A W (unitE e) (unitE e')| ≤ β * ind e e'
  refine (abs_g2_le W hβ hA1 hA1 (unitE e) (unitE e')).trans_eq ?_
  rw [sum_bs_unit_pair]

include hβ hA1 hB1 in
lemma abs_r5_le : |r5 (latC W β A B) K K| ≤ 4 * β ^ 2 * rowSq K := by
  rw [r5_form]
  have hterm : ∀ e e' : Cn l, |(latC W β A B).aa e e' * g2 β B B W (K e) (K e')|
      ≤ β ^ 2 * (ind e e' * ((rsq (K e) + rsq (K e')) / 2)) := by
    intro e e'
    rw [abs_mul]
    have h1 := abs_aa_le W hβ hA1 (B := B) e e'
    have h2 := abs_g2_half W hβ hB1 hB1 (K e) (K e')
    calc |(latC W β A B).aa e e'| * |g2 β B B W (K e) (K e')|
        ≤ β * ind e e' * (β * ((rsq (K e) + rsq (K e')) / 2)) :=
          mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg hβ (ind_nonneg _ _))
      _ = β ^ 2 * (ind e e' * ((rsq (K e) + rsq (K e')) / 2)) := by ring
  calc |∑ e, ∑ e', (latC W β A B).aa e e' * g2 β B B W (K e) (K e')|
      ≤ ∑ e, ∑ e', |(latC W β A B).aa e e' * g2 β B B W (K e) (K e')| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun e _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ e : Cn l, ∑ e' : Cn l, β ^ 2 * (ind e e' * ((rsq (K e) + rsq (K e')) / 2)) :=
        Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun e' _ => hterm e e'
    _ = 4 * β ^ 2 * rowSq K := by
        simp only [← Finset.mul_sum]
        rw [ind_sum (fun e => rsq (K e))]
        unfold rowSq
        ring

include hβ hA1 hB1 in
lemma abs_r6_le : |r6 (latC W β A B) K K| ≤ 4 * β ^ 2 * rowSq K := by
  rw [r6_form]
  have hu : ∀ (e : Cn l) (v : Cn l → ℝ), |g2 β A B W (unitE e) v| ≤ β * bs v e.1 := fun e v =>
    (abs_g2_le W hβ hA1 hB1 (unitE e) v).trans_eq (by rw [sum_bs_unit])
  have hterm : ∀ e e' : Cn l, |g2 β A B W (unitE e) (K e') * g2 β A B W (unitE e') (K e)|
      ≤ β ^ 2 * ((bs (K e') e.1 ^ 2 + bs (K e) e'.1 ^ 2) / 2) := by
    intro e e'
    rw [abs_mul]
    calc |g2 β A B W (unitE e) (K e')| * |g2 β A B W (unitE e') (K e)|
        ≤ β * bs (K e') e.1 * (β * bs (K e) e'.1) :=
          mul_le_mul (hu e (K e')) (hu e' (K e)) (abs_nonneg _) (mul_nonneg hβ (bs_nonneg _ _))
      _ = β ^ 2 * (bs (K e') e.1 * bs (K e) e'.1) := by ring
      _ ≤ β ^ 2 * ((bs (K e') e.1 ^ 2 + bs (K e) e'.1 ^ 2) / 2) :=
          mul_le_mul_of_nonneg_left (mul_le_half_sq _ _) (sq_nonneg β)
  have s1 : ∑ e : Cn l, ∑ e' : Cn l, bs (K e') e.1 ^ 2 = 4 * rowSq K := by
    rw [Finset.sum_comm]
    unfold rowSq rsq
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun e' _ => sum_fst (fun p => bs (K e') p ^ 2)
  have s2 : ∑ e : Cn l, ∑ e' : Cn l, bs (K e) e'.1 ^ 2 = 4 * rowSq K := by
    unfold rowSq rsq
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => sum_fst (fun p => bs (K e) p ^ 2)
  have s3 : ∑ e : Cn l, ∑ e' : Cn l, β ^ 2 * ((bs (K e') e.1 ^ 2 + bs (K e) e'.1 ^ 2) / 2)
      = β ^ 2 / 2 * (∑ e : Cn l, ∑ e' : Cn l, bs (K e') e.1 ^ 2
          + ∑ e : Cn l, ∑ e' : Cn l, bs (K e) e'.1 ^ 2) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e' _ => ?_
    ring
  calc |∑ e, ∑ e', g2 β A B W (unitE e) (K e') * g2 β A B W (unitE e') (K e)|
      ≤ ∑ e, ∑ e', |g2 β A B W (unitE e) (K e') * g2 β A B W (unitE e') (K e)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun e _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ e : Cn l, ∑ e' : Cn l, β ^ 2 * ((bs (K e') e.1 ^ 2 + bs (K e) e'.1 ^ 2) / 2) :=
        Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun e' _ => hterm e e'
    _ = 4 * β ^ 2 * rowSq K := by
        rw [s3, s1, s2]
        ring

include hβ in
/-- The sum over the corners of the size of a speed on the plaquette of the corner times the size of the row
of the corner there. -/
lemma sum_cross_le (X : Cn l → ℝ) :
    ∑ e : Cn l, β * (bs X e.1 * bs (K e) e.1) ≤ β * (8 * ∑ e, X e ^ 2 + rowSq K / 2) := by
  have hterm : ∀ e : Cn l, β * (bs X e.1 * bs (K e) e.1) ≤ β * ((bs X e.1 ^ 2 + rsq (K e)) / 2) := by
    intro e
    refine mul_le_mul_of_nonneg_left ?_ hβ
    have h1 := mul_le_half_sq (bs X e.1) (bs (K e) e.1)
    have h2 := single_le_rsq (K e) e.1
    linarith
  have hs : ∑ e : Cn l, β * ((bs X e.1 ^ 2 + rsq (K e)) / 2) = β * ((4 * rsq X + rowSq K) / 2) := by
    rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib, sum_fst (fun p => bs X p ^ 2)]
    rfl
  calc ∑ e : Cn l, β * (bs X e.1 * bs (K e) e.1)
      ≤ ∑ e : Cn l, β * ((bs X e.1 ^ 2 + rsq (K e)) / 2) := Finset.sum_le_sum fun e _ => hterm e
    _ = β * ((4 * rsq X + rowSq K) / 2) := hs
    _ ≤ β * (8 * ∑ e, X e ^ 2 + rowSq K / 2) := by
        have h := rsq_le X
        refine mul_le_mul_of_nonneg_left ?_ hβ
        linarith

include hβ hA1 hB1 in
lemma abs_r7_le :
    |r7 (latC W β A B) K K| ≤ β * (8 * ∑ e, Xr W β B K e ^ 2 + rowSq K / 2) := by
  rw [r7_form]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun e _ => ?_).trans
    (sum_cross_le hβ K (Xr W β B K)))
  refine (abs_g3_le W hβ hA1 hA1 hB1 (unitE e) (Xr W β B K) (K e)).trans_eq ?_
  rw [sum_bs_unit e (fun p => bs (Xr W β B K) p * bs (K e) p)]

include hβ hA1 hB1 in
lemma abs_r8_le :
    |r8 (latC W β A B) K K| ≤ β * (8 * ∑ e, Yc W β A K e ^ 2 + rowSq K / 2) := by
  rw [r8_form]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun e _ => ?_).trans
    (sum_cross_le hβ K (Yc W β A K)))
  refine (abs_g3_le W hβ hA1 hB1 hB1 (unitE e) (K e) (Yc W β A K)).trans_eq ?_
  rw [sum_bs_unit e (fun p => bs (K e) p * bs (Yc W β A K) p)]
  ring

include hβ hA1 hB1 in
lemma abs_r9_le :
    |r9 (latC W β A B) K K| ≤ β * (8 * ∑ e, Xr W β B K e ^ 2 + rowSq K / 2) := by
  rw [r9_form]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun e _ => ?_).trans
    (sum_cross_le hβ K (Xr W β B K)))
  refine (abs_g3_le W hβ hA1 hA1 hB1 (Xr W β B K) (unitE e) (K e)).trans_eq ?_
  have hc : ∑ p, bs (Xr W β B K) p * (bs (unitE e) p * bs (K e) p)
      = ∑ p, bs (unitE e) p * (bs (Xr W β B K) p * bs (K e) p) :=
    Finset.sum_congr rfl fun p _ => by ring
  rw [hc, sum_bs_unit e (fun p => bs (Xr W β B K) p * bs (K e) p)]

include hβ hA1 hB1 in
lemma abs_r10_le :
    |r10 (latC W β A B) K K| ≤ β * (8 * ∑ e, Yc W β A K e ^ 2 + rowSq K / 2) := by
  rw [r10_form]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun e _ => ?_).trans
    (sum_cross_le hβ K (Yc W β A K)))
  refine (abs_g3_le W hβ hA1 hB1 hB1 (unitE e) (Yc W β A K) (K e)).trans_eq ?_
  rw [sum_bs_unit e (fun p => bs (Yc W β A K) p * bs (K e) p)]

include hβ hA1 hB1 in
lemma abs_r11_le : |r11 (latC W β A B) K K| ≤ 4 * β * rowSq K := by
  rw [r11_form]
  have hterm : ∀ e e' : Cn l, |g4 β A A B B W (unitE e) (unitE e') (K e) (K e')|
      ≤ β * (ind e e' * ((rsq (K e) + rsq (K e')) / 2)) := by
    intro e e'
    refine (abs_g4_le W hβ hA1 hA1 hB1 hB1 _ _ _ _).trans (mul_le_mul_of_nonneg_left ?_ hβ)
    rw [sum_bs_unit2 e e' (fun p => bs (K e) p * bs (K e') p)]
    have h1 := mul_le_half_sq (bs (K e) e.1) (bs (K e') e.1)
    have h2 := single_le_rsq (K e) e.1
    have h3 := single_le_rsq (K e') e.1
    have h4 := rsq_nonneg (K e)
    have h5 := rsq_nonneg (K e')
    unfold ind
    split_ifs
    · linarith
    · linarith
  calc |∑ e, ∑ e', g4 β A A B B W (unitE e) (unitE e') (K e) (K e')|
      ≤ ∑ e, ∑ e', |g4 β A A B B W (unitE e) (unitE e') (K e) (K e')| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun e _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ e : Cn l, ∑ e' : Cn l, β * (ind e e' * ((rsq (K e) + rsq (K e')) / 2)) :=
        Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun e' _ => hterm e e'
    _ = 4 * β * rowSq K := by
        simp only [← Finset.mul_sum]
        rw [ind_sum (fun e => rsq (K e))]
        unfold rowSq
        ring

/-- **The bound on the eleven sums**, as a function of the configuration: the squares of the currents of the
rows and of the columns of the kernel, and its row size. -/
def remBd (W : Configuration g l) (β : ℝ) (A B : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ)
    (K : Cn l → Cn l → ℝ) : ℝ :=
  24 * β * (∑ e, Xr W β B K e ^ 2 + ∑ e, Yc W β A K e ^ 2) + (8 * β ^ 2 + 6 * β) * rowSq K

include hβ hA1 hB1 in
/-- **The eleven bounds, at every configuration** (the pointwise form of their `norm_familyRemainder_le`). For
`β ≥ 0` and axes of norm at most one, the eleven sums on a kernel are bounded by `24 β` times the squares of the
currents of its rows and of its columns, plus `(8 β² + 6 β)` times its row size. -/
theorem abs_remK_le : |remK (latC W β A B) K K| ≤ remBd W β A B K := by
  have h1 := abs_le.mp (abs_r1_le W hβ hA1 (B := B) K)
  have h2 := abs_le.mp (abs_r2_le W hβ hA1 hB1 K)
  have h3 := abs_le.mp (abs_r3_le W hβ hA1 hB1 K)
  have h4 := abs_le.mp (abs_r4_le W hβ hB1 (A := A) K)
  have h5 := abs_le.mp (abs_r5_le W hβ hA1 hB1 K)
  have h6 := abs_le.mp (abs_r6_le W hβ hA1 hB1 K)
  have h7 := abs_le.mp (abs_r7_le W hβ hA1 hB1 K)
  have h8 := abs_le.mp (abs_r8_le W hβ hA1 hB1 K)
  have h9 := abs_le.mp (abs_r9_le W hβ hA1 hB1 K)
  have h10 := abs_le.mp (abs_r10_le W hβ hA1 hB1 K)
  have h11 := abs_le.mp (abs_r11_le W hβ hA1 hB1 K)
  unfold remBd remK
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2, h6.1, h6.2,
    h7.1, h7.2, h8.1, h8.2, h9.1, h9.2, h10.1, h10.2, h11.1, h11.2]

end bounds

/-! ### 4. The means: the Ward moment of the currents, and the bound on the mean of the eleven sums -/

section means

open scoped Matrix.Norms.L2Operator
open TwistCalculus CornerTwist PinnedStiffness CommutatorForm FourthWard CommutatorBound TwoSidedWard
open MixedWard MixedObservable FamilyContraction

variable {g : GaugeGroup} {l : ℕ+}

/-- The form in one speed is `−β` times the current of `MixedWard.lean`. -/
lemma g1_eq_Lg (β : ℝ) (C : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) (W : Configuration g l)
    (u : Cn l → ℝ) : g1 β C W u = -β * Lg C W (fun p i => u (p, i)) := by
  unfold g1 ordE Lg
  congr 2
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  show ordw (matsN W p) [fld u C p] 1 1 1 1 = ln C (matsN W p) (fun i => u (p, i))
  unfold ln
  simp only [ordw, one_mul, fld, q4_smul0, q4_smul1, q4_smul2, q4_smul3]

/-- The square of the form in one speed against the Wilson weight is integrable. -/
lemma integrable_g1_sq (β : ℝ) (C : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) (u : Cn l → ℝ)
    (ν : Measure (Configuration g l)) [IsFiniteMeasure ν] :
    Integrable (fun W : Configuration g l => g1 β C W u ^ 2 * Real.exp (-β * wilsonEnergy W)) ν := by
  have hc : Continuous fun W : Configuration g l => g1 β C W u ^ 2 := by
    have h : Continuous fun W : Configuration g l => (-β * Lg C W (fun p i => u (p, i))) ^ 2 :=
      ((continuous_const (y := -β)).mul (CurrentMoment.continuous_Lg C (fun p i => u (p, i)))).pow 2
    simpa only [g1_eq_Lg] using h
  refine CurrentMoment.integrable_cont_bdd β ν _ hc
    (c := (|β| * (‖C‖ * speedSum (fun p i => u (p, i)))) ^ 2) fun W => ?_
  rw [abs_pow, g1_eq_Lg, abs_mul, abs_neg]
  exact pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (CurrentMoment.abs_Lg_le C _ W) (abs_nonneg β)) 2

lemma dS_curry (φ : Site l × Axis → ℝ) : (fun p i => dS φ (p, i)) = exactSp φ φ := by
  funext p i
  exact (exactSp_self φ p i).symm

lemma speedSq_dS (φ : Site l × Axis → ℝ) : speedSq (exactSp φ φ) = rsq (dS φ) := by
  rw [← dS_curry]
  rfl

/-- **An exact speed**: the differences, at the corners, of a function on the links that vanishes off the
free links. -/
def IsExact (Λ : Set (Site l × Axis)) (u : Cn l → ℝ) : Prop :=
  ∃ φ : Site l × Axis → ℝ, (∀ x, x ∉ Λ → φ x = 0) ∧ u = dS φ

lemma dS_add (φ ψ : Site l × Axis → ℝ) : dS (φ + ψ) = dS φ + dS ψ := by
  funext e
  simp only [dS, Pi.add_apply]
  ring

lemma dS_sub (φ ψ : Site l × Axis → ℝ) : dS (φ - ψ) = dS φ - dS ψ := by
  funext e
  simp only [dS, Pi.sub_apply]
  ring

lemma dS_smul (c : ℝ) (φ : Site l × Axis → ℝ) : dS (c • φ) = c • dS φ := by
  funext e
  simp only [dS, Pi.smul_apply, smul_eq_mul]
  ring

lemma dS_zero : dS (0 : Site l × Axis → ℝ) = 0 := by
  funext e
  simp [dS]

variable {Λ : Set (Site l × Axis)}

lemma isExact_dS (φ : Site l × Axis → ℝ) (hφ : ∀ x, x ∉ Λ → φ x = 0) : IsExact Λ (dS φ) :=
  ⟨φ, hφ, rfl⟩

lemma isExact_zero : IsExact Λ (0 : Cn l → ℝ) := ⟨0, fun _ _ => rfl, dS_zero.symm⟩

lemma IsExact.add {u v : Cn l → ℝ} (hu : IsExact Λ u) (hv : IsExact Λ v) : IsExact Λ (u + v) := by
  obtain ⟨φ, hφ, rfl⟩ := hu
  obtain ⟨ψ, hψ, rfl⟩ := hv
  exact ⟨φ + ψ, fun x hx => by rw [Pi.add_apply, hφ x hx, hψ x hx, add_zero], (dS_add φ ψ).symm⟩

lemma IsExact.sub {u v : Cn l → ℝ} (hu : IsExact Λ u) (hv : IsExact Λ v) : IsExact Λ (u - v) := by
  obtain ⟨φ, hφ, rfl⟩ := hu
  obtain ⟨ψ, hψ, rfl⟩ := hv
  exact ⟨φ - ψ, fun x hx => by rw [Pi.sub_apply, hφ x hx, hψ x hx, sub_zero], (dS_sub φ ψ).symm⟩

lemma IsExact.smul {u : Cn l → ℝ} (hu : IsExact Λ u) (c : ℝ) : IsExact Λ (c • u) := by
  obtain ⟨φ, hφ, rfl⟩ := hu
  exact ⟨c • φ, fun x hx => by rw [Pi.smul_apply, hφ x hx, smul_zero], (dS_smul c φ).symm⟩

lemma isExact_sum {ι : Type*} (s : Finset ι) (u : ι → Cn l → ℝ) (h : ∀ i, IsExact Λ (u i)) :
    IsExact Λ (∑ i ∈ s, u i) := by
  classical
  refine Finset.induction_on s ?_ (fun i s hi ih => ?_)
  · rw [Finset.sum_empty]
    exact isExact_zero
  · rw [Finset.sum_insert hi]
    exact (h i).add ih

/-- **The Ward moment of the current of an exact speed** (their `row_current_moment`, for the form `g1`). For
`β ≥ 0`, an axis in the Lie algebra of norm at most one, and an exact speed `u`: the mean of the square of the
form on `u` is at most `β` times the square of the size of `u`, times the partition function. -/
theorem moment_g1 (Λ : Set (Site l × Axis)) [DecidablePred (· ∈ Λ)] (haar : Measure g.image)
    [IsProbabilityMeasure haar] [haar.IsMulLeftInvariant] [haar.IsMulRightInvariant] {β : ℝ}
    (hβ : 0 ≤ β) {C : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ} (hC : C ∈ g.lieAlgebra)
    (hC1 : ‖C‖ ≤ 1) {u : Cn l → ℝ} (hu : IsExact Λ u) (V : Configuration g l) :
    ∫ W, g1 β C W u ^ 2 * Real.exp (-β * wilsonEnergy W) ∂pinnedLaw Λ haar V
      ≤ β * rsq u * ∫ W, Real.exp (-β * wilsonEnergy W) ∂pinnedLaw Λ haar V := by
  obtain ⟨φ, hφ, rfl⟩ := hu
  have hm := CurrentMoment.current_moment C Λ haar hβ hC φ φ hφ hφ V
  rw [speedSq_dS] at hm
  have e : (fun W : Configuration g l => g1 β C W (dS φ) ^ 2 * Real.exp (-β * wilsonEnergy W))
      = fun W => β ^ 2 * (Lg C W (exactSp φ φ) ^ 2 * Real.exp (-β * wilsonEnergy W)) := by
    funext W
    rw [g1_eq_Lg, dS_curry]
    ring
  rw [e, integral_const_mul]
  have hZ : 0 ≤ ∫ W, Real.exp (-β * wilsonEnergy W) ∂pinnedLaw Λ haar V :=
    integral_nonneg fun W => (Real.exp_pos _).le
  have hC2 : ‖C‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hC1
  calc β ^ 2 * ∫ W, Lg C W (exactSp φ φ) ^ 2 * Real.exp (-β * wilsonEnergy W) ∂pinnedLaw Λ haar V
      = β * (β * ∫ W, Lg C W (exactSp φ φ) ^ 2 * Real.exp (-β * wilsonEnergy W)
          ∂pinnedLaw Λ haar V) := by ring
    _ ≤ β * (‖C‖ ^ 2 * rsq (dS φ)
          * ∫ W, Real.exp (-β * wilsonEnergy W) ∂pinnedLaw Λ haar V) :=
        mul_le_mul_of_nonneg_left hm hβ
    _ ≤ β * (1 * rsq (dS φ) * ∫ W, Real.exp (-β * wilsonEnergy W) ∂pinnedLaw Λ haar V) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hC2 (rsq_nonneg _)) hZ) hβ
    _ = β * rsq (dS φ) * ∫ W, Real.exp (-β * wilsonEnergy W) ∂pinnedLaw Λ haar V := by ring

/-- The bound on the eleven sums against the Wilson weight is integrable. -/
lemma integrable_remBd (β : ℝ) (A B : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ)
    (K : Cn l → Cn l → ℝ) (ν : Measure (Configuration g l)) [IsFiniteMeasure ν] :
    Integrable (fun W : Configuration g l => remBd W β A B K * Real.exp (-β * wilsonEnergy W)) ν := by
  have IX : ∀ e : Cn l, Integrable (fun W : Configuration g l =>
      Xr W β B K e ^ 2 * Real.exp (-β * wilsonEnergy W)) ν := fun e => integrable_g1_sq β B (K e) ν
  have IY : ∀ e' : Cn l, Integrable (fun W : Configuration g l =>
      Yc W β A K e' ^ 2 * Real.exp (-β * wilsonEnergy W)) ν :=
    fun e' => integrable_g1_sq β A (fun e => K e e') ν
  have h := (((integrable_finsetSum Finset.univ fun e _ => IX e).add
    (integrable_finsetSum Finset.univ fun e _ => IY e)).const_mul (24 * β)).add
    ((integrable_wilson β ν).const_mul ((8 * β ^ 2 + 6 * β) * rowSq K))
  refine h.congr (ae_of_all _ fun W => ?_)
  simp only [Pi.add_apply]
  unfold remBd
  rw [← Finset.sum_mul, ← Finset.sum_mul]
  ring

/-- **The mean of the bound**: for a kernel with exact rows and exact columns. -/
theorem integral_remBd_le (Λ : Set (Site l × Axis)) [DecidablePred (· ∈ Λ)] (haar : Measure g.image)
    [IsProbabilityMeasure haar] [haar.IsMulLeftInvariant] [haar.IsMulRightInvariant] {β : ℝ}
    (hβ : 0 ≤ β) {A B : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ} (hA : A ∈ g.lieAlgebra)
    (hB : B ∈ g.lieAlgebra) (hA1 : ‖A‖ ≤ 1) (hB1 : ‖B‖ ≤ 1) (K : Cn l → Cn l → ℝ)
    (hrow : ∀ e, IsExact Λ (K e)) (hcol : ∀ e', IsExact Λ (fun e => K e e')) (V : Configuration g l) :
    ∫ W, remBd W β A B K * Real.exp (-β * wilsonEnergy W) ∂pinnedLaw Λ haar V
      ≤ (32 * β ^ 2 + 6 * β) * (rowSq K + colSq K)
          * ∫ W, Real.exp (-β * wilsonEnergy W) ∂pinnedLaw Λ haar V := by
  obtain ⟨Z, hZdef⟩ : ∃ Z : ℝ, Z = ∫ W, Real.exp (-β * wilsonEnergy W) ∂pinnedLaw Λ haar V :=
    ⟨_, rfl⟩
  have hZ : 0 ≤ Z := by
    rw [hZdef]
    exact integral_nonneg fun W => (Real.exp_pos _).le
  have IX : ∀ e : Cn l, Integrable (fun W : Configuration g l =>
      Xr W β B K e ^ 2 * Real.exp (-β * wilsonEnergy W)) (pinnedLaw Λ haar V) :=
    fun e => integrable_g1_sq β B (K e) _
  have IY : ∀ e' : Cn l, Integrable (fun W : Configuration g l =>
      Yc W β A K e' ^ 2 * Real.exp (-β * wilsonEnergy W)) (pinnedLaw Λ haar V) :=
    fun e' => integrable_g1_sq β A (fun e => K e e') _
  have hX : ∀ e : Cn l, ∫ W, Xr W β B K e ^ 2 * Real.exp (-β * wilsonEnergy W) ∂pinnedLaw Λ haar V
      ≤ β * rsq (K e) * Z := fun e => by
    rw [hZdef]
    exact moment_g1 Λ haar hβ hB hB1 (hrow e) V
  have hY : ∀ e' : Cn l, ∫ W, Yc W β A K e' ^ 2 * Real.exp (-β * wilsonEnergy W) ∂pinnedLaw Λ haar V
      ≤ β * rsq (fun e => K e e') * Z := fun e' => by
    rw [hZdef]
    exact moment_g1 Λ haar hβ hA hA1 (hcol e') V
  have I1 : Integrable (fun W : Configuration g l =>
      ∑ e, Xr W β B K e ^ 2 * Real.exp (-β * wilsonEnergy W)) (pinnedLaw Λ haar V) :=
    integrable_finsetSum _ fun e _ => IX e
  have I2 : Integrable (fun W : Configuration g l =>
      ∑ e, Yc W β A K e ^ 2 * Real.exp (-β * wilsonEnergy W)) (pinnedLaw Λ haar V) :=
    integrable_finsetSum _ fun e _ => IY e
  have J12 : Integrable (fun W : Configuration g l =>
      24 * β * (∑ e, Xr W β B K e ^ 2 * Real.exp (-β * wilsonEnergy W))
        + 24 * β * (∑ e, Yc W β A K e ^ 2 * Real.exp (-β * wilsonEnergy W)))
      (pinnedLaw Λ haar V) := (I1.const_mul _).add (I2.const_mul _)
  have I3 : Integrable (fun W : Configuration g l =>
      (8 * β ^ 2 + 6 * β) * rowSq K * Real.exp (-β * wilsonEnergy W)) (pinnedLaw Λ haar V) :=
    (integrable_wilson β _).const_mul _
  have e : (fun W : Configuration g l => remBd W β A B K * Real.exp (-β * wilsonEnergy W))
      = fun W => 24 * β * (∑ e, Xr W β B K e ^ 2 * Real.exp (-β * wilsonEnergy W))
          + 24 * β * (∑ e, Yc W β A K e ^ 2 * Real.exp (-β * wilsonEnergy W))
          + (8 * β ^ 2 + 6 * β) * rowSq K * Real.exp (-β * wilsonEnergy W) := by
    funext W
    unfold remBd
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    ring
  rw [e, integral_add J12 I3, integral_add (I1.const_mul _) (I2.const_mul _), integral_const_mul,
    integral_const_mul, integral_const_mul, integral_finsetSum _ (fun e _ => IX e),
    integral_finsetSum _ (fun e _ => IY e), ← hZdef]
  have sX : ∑ e : Cn l, ∫ W, Xr W β B K e ^ 2 * Real.exp (-β * wilsonEnergy W) ∂pinnedLaw Λ haar V
      ≤ β * rowSq K * Z := by
    refine (Finset.sum_le_sum fun e _ => hX e).trans_eq ?_
    unfold rowSq
    rw [← Finset.sum_mul, ← Finset.mul_sum]
  have sY : ∑ e : Cn l, ∫ W, Yc W β A K e ^ 2 * Real.exp (-β * wilsonEnergy W) ∂pinnedLaw Λ haar V
      ≤ β * colSq K * Z := by
    refine (Finset.sum_le_sum fun e _ => hY e).trans_eq ?_
    unfold colSq
    rw [← Finset.sum_mul, ← Finset.mul_sum]
  have h1 := mul_le_mul_of_nonneg_left sX (by positivity : (0 : ℝ) ≤ 24 * β)
  have h2 := mul_le_mul_of_nonneg_left sY (by positivity : (0 : ℝ) ≤ 24 * β)
  have h3 : 0 ≤ β ^ 2 * colSq K * Z := mul_nonneg (mul_nonneg (sq_nonneg β) (colSq_nonneg K)) hZ
  have h4 : 0 ≤ β * colSq K * Z := mul_nonneg (mul_nonneg hβ (colSq_nonneg K)) hZ
  nlinarith [h1, h2, h3, h4]

/-- **The eleven bounds** (their `norm_familyRemainder_le`). For `β ≥ 0`, `A` and `B` in the Lie algebra of norm
at most one, and a kernel on the corners of the plaquettes whose rows and columns are exact: the mean of the
eleven sums against the Wilson weight is at most `(32 β² + 6 β)` times the row size plus the column size of the
kernel, times the partition function. -/
theorem remK_mean_le (Λ : Set (Site l × Axis)) [DecidablePred (· ∈ Λ)] (haar : Measure g.image)
    [IsProbabilityMeasure haar] [haar.IsMulLeftInvariant] [haar.IsMulRightInvariant] {β : ℝ}
    (hβ : 0 ≤ β) {A B : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ} (hA : A ∈ g.lieAlgebra)
    (hB : B ∈ g.lieAlgebra) (hA1 : ‖A‖ ≤ 1) (hB1 : ‖B‖ ≤ 1) (K : Cn l → Cn l → ℝ)
    (hrow : ∀ e, IsExact Λ (K e)) (hcol : ∀ e', IsExact Λ (fun e => K e e')) (V : Configuration g l) :
    |∫ W, remK (latC W β A B) K K * Real.exp (-β * wilsonEnergy W) ∂pinnedLaw Λ haar V|
      ≤ (32 * β ^ 2 + 6 * β) * (rowSq K + colSq K)
          * ∫ W, Real.exp (-β * wilsonEnergy W) ∂pinnedLaw Λ haar V := by
  have hpt : ∀ W : Configuration g l,
      ‖remK (latC W β A B) K K * Real.exp (-β * wilsonEnergy W)‖
        ≤ remBd W β A B K * Real.exp (-β * wilsonEnergy W) := by
    intro W
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (abs_remK_le W hβ hA1 hB1 K) (Real.exp_pos _).le
  have h := norm_integral_le_of_norm_le (integrable_remBd β A B K (pinnedLaw Λ haar V))
    (ae_of_all _ hpt)
  rw [Real.norm_eq_abs] at h
  exact h.trans (integral_remBd_le Λ haar hβ hA hB hA1 hB1 K hrow hcol V)

end means

/-! ### 5. The family: the lower bound on its mixed fourth responses, and on its second response -/

section family

open scoped Matrix.Norms.L2Operator
open TwistCalculus CornerTwist PinnedStiffness CommutatorForm FourthWard CommutatorBound TwoSidedWard
open MixedWard MixedObservable FamilyContraction

variable {g : GaugeGroup} {l : ℕ+} {ι : Type*} [Fintype ι]

/-- A row of the kernel of a family is a combination of the second functions. -/
lemma famKernel_row (p q : ι → Cn l → ℝ) (e : Cn l) : famKernel p q e = ∑ i, p i e • q i := by
  funext e'
  simp only [famKernel, outer, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- A column is a combination of the first functions. -/
lemma famKernel_col (p q : ι → Cn l → ℝ) (e' : Cn l) :
    (fun e => famKernel p q e e') = ∑ i, q i e' • p i := by
  funext e
  simp only [famKernel, outer, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

variable {Λ : Set (Site l × Axis)} (a b : ι → Site l × Axis → ℝ)
  (ha : ∀ i x, x ∉ Λ → a i x = 0) (hb : ∀ i x, x ∉ Λ → b i x = 0)

include ha hb in
/-- The rows of the real part of the kernel of the family are exact. -/
lemma kRe_row (e : Cn l) : IsExact Λ (kRe a b e) := by
  have h : kRe a b e = famKernel (fun i => dS (a i)) (fun i => dS (a i)) e
      + famKernel (fun i => dS (b i)) (fun i => dS (b i)) e := rfl
  rw [h, famKernel_row, famKernel_row]
  exact (isExact_sum _ _ fun i => (isExact_dS (a i) (ha i)).smul _).add
    (isExact_sum _ _ fun i => (isExact_dS (b i) (hb i)).smul _)

include ha hb in
lemma kRe_col (e' : Cn l) : IsExact Λ (fun e => kRe a b e e') := by
  have h : (fun e => kRe a b e e') = (fun e => famKernel (fun i => dS (a i)) (fun i => dS (a i)) e e')
      + fun e => famKernel (fun i => dS (b i)) (fun i => dS (b i)) e e' := rfl
  rw [h, famKernel_col, famKernel_col]
  exact (isExact_sum _ _ fun i => (isExact_dS (a i) (ha i)).smul _).add
    (isExact_sum _ _ fun i => (isExact_dS (b i) (hb i)).smul _)

include ha hb in
/-- The rows of the imaginary part are exact. -/
lemma kIm_row (e : Cn l) : IsExact Λ (kIm a b e) := by
  have h : kIm a b e = famKernel (fun i => dS (b i)) (fun i => dS (a i)) e
      - famKernel (fun i => dS (a i)) (fun i => dS (b i)) e := rfl
  rw [h, famKernel_row, famKernel_row]
  exact (isExact_sum _ _ fun i => (isExact_dS (a i) (ha i)).smul _).sub
    (isExact_sum _ _ fun i => (isExact_dS (b i) (hb i)).smul _)

include ha hb in
lemma kIm_col (e' : Cn l) : IsExact Λ (fun e => kIm a b e e') := by
  have h : (fun e => kIm a b e e') = (fun e => famKernel (fun i => dS (b i)) (fun i => dS (a i)) e e')
      - fun e => famKernel (fun i => dS (a i)) (fun i => dS (b i)) e e' := rfl
  rw [h, famKernel_col, famKernel_col]
  exact (isExact_sum _ _ fun i => (isExact_dS (b i) (hb i)).smul _).sub
    (isExact_sum _ _ fun i => (isExact_dS (a i) (ha i)).smul _)

/-- **The size of the kernel of a family**: the row and column sizes of its real and imaginary parts. -/
def famSize (a b : ι → Site l × Axis → ℝ) : ℝ :=
  rowSq (kRe a b) + colSq (kRe a b) + (rowSq (kIm a b) + colSq (kIm a b))

/-- **The lower bound on the mixed fourth responses of a family** (their `fourth_family_lower`). For `β ≥ 0`,
`A` and `B` in the Lie algebra of norm at most one, and a family of pairs of functions on the links that vanish
off the free links: the sum over the pairs of the family of `MixedWard.mixedC` is at least
`−(32 β² + 6 β)` times the size of the kernel of the family, times the partition function. -/
theorem fourth_family_lower (Λ : Set (Site l × Axis)) [DecidablePred (· ∈ Λ)] (haar : Measure g.image)
    [IsProbabilityMeasure haar] [haar.IsMulLeftInvariant] [haar.IsMulRightInvariant] {β : ℝ}
    (hβ : 0 ≤ β) {A B : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ} (hA : A ∈ g.lieAlgebra)
    (hB : B ∈ g.lieAlgebra) (hA1 : ‖A‖ ≤ 1) (hB1 : ‖B‖ ≤ 1) (a b : ι → Site l × Axis → ℝ)
    (ha : ∀ i x, x ∉ Λ → a i x = 0) (hb : ∀ i x, x ∉ Λ → b i x = 0) (V : Configuration g l) :
    -((32 * β ^ 2 + 6 * β) * famSize a b
        * ∫ W, Real.exp (-β * wilsonEnergy W) ∂pinnedLaw Λ haar V)
      ≤ ∑ i, ∑ j, mixedC A B Λ β haar V (a i) (b i) (a j) (b j) := by
  rw [family_mean A B Λ β haar hA hB V a b]
  have hI1 := integrable_remBd β A B (kRe a b) (pinnedLaw Λ haar V)
  have hI2 := integrable_remBd β A B (kIm a b) (pinnedLaw Λ haar V)
  have hF : Integrable (fun W : Configuration g l =>
      (pRe A B a b β W ^ 2 + pIm A B a b β W ^ 2 + remK (latC W β A B) (kRe a b) (kRe a b)
          + remK (latC W β A B) (kIm a b) (kIm a b)) * Real.exp (-β * wilsonEnergy W))
      (pinnedLaw Λ haar V) := by
    have h := integrable_finsetSum (Finset.univ : Finset ι) fun i _ =>
      integrable_finsetSum (Finset.univ : Finset ι) fun j _ =>
        integrable_mixedCObs A B Λ β haar hA hB V (a i) (b i) (a j) (b j)
    refine h.congr (ae_of_all _ fun W => ?_)
    show ∑ i, ∑ j, mixedCObs A B (a i) (b i) (a j) (b j) β W * Real.exp (-β * wilsonEnergy W)
      = (pRe A B a b β W ^ 2 + pIm A B a b β W ^ 2 + remK (latC W β A B) (kRe a b) (kRe a b)
          + remK (latC W β A B) (kIm a b) (kIm a b)) * Real.exp (-β * wilsonEnergy W)
    rw [← family_contraction A B β a b W]
    simp only [Finset.sum_mul]
  have hneg : Integrable (fun W : Configuration g l =>
      -(remBd W β A B (kRe a b) * Real.exp (-β * wilsonEnergy W)
        + remBd W β A B (kIm a b) * Real.exp (-β * wilsonEnergy W))) (pinnedLaw Λ haar V) :=
    (hI1.add hI2).neg
  have hmono := integral_mono hneg hF (fun W => by
    have h1 := abs_le.mp (abs_remK_le W hβ hA1 hB1 (kRe a b))
    have h2 := abs_le.mp (abs_remK_le W hβ hA1 hB1 (kIm a b))
    have hw := Real.exp_pos (-β * wilsonEnergy W)
    have hp : -(remBd W β A B (kRe a b) + remBd W β A B (kIm a b))
        ≤ pRe A B a b β W ^ 2 + pIm A B a b β W ^ 2 + remK (latC W β A B) (kRe a b) (kRe a b)
          + remK (latC W β A B) (kIm a b) (kIm a b) := by
      nlinarith [sq_nonneg (pRe A B a b β W), sq_nonneg (pIm A B a b β W), h1.1, h2.1]
    calc -(remBd W β A B (kRe a b) * Real.exp (-β * wilsonEnergy W)
          + remBd W β A B (kIm a b) * Real.exp (-β * wilsonEnergy W))
        = -(remBd W β A B (kRe a b) + remBd W β A B (kIm a b))
            * Real.exp (-β * wilsonEnergy W) := by ring
      _ ≤ (pRe A B a b β W ^ 2 + pIm A B a b β W ^ 2 + remK (latC W β A B) (kRe a b) (kRe a b)
            + remK (latC W β A B) (kIm a b) (kIm a b)) * Real.exp (-β * wilsonEnergy W) :=
          mul_le_mul_of_nonneg_right hp hw.le)
  rw [integral_neg, integral_add hI1 hI2] at hmono
  have b1 := integral_remBd_le Λ haar hβ hA hB hA1 hB1 (kRe a b) (kRe_row a b ha hb)
    (kRe_col a b ha hb) V
  have b2 := integral_remBd_le Λ haar hβ hA hB hA1 hB1 (kIm a b) (kIm_row a b ha hb)
    (kIm_col a b ha hb) V
  unfold famSize
  linarith

/-- **The bound on the second response of a family** (their `rotation_family_bound`). In the plane of a triple
with `A`, `B` of norm at most one, for `β ≥ 0` and a family of pairs `(a_i, b_i)` vanishing off the free links:
minus the second response, along `[A, B]`, to the sum of the cross forms of the family is at most
`(32 β² + 6 β)` times the size of the kernel of the family, plus a quarter of `β ‖[A, B]‖²` times the squares of
the cross forms of the pairs of the family, all times the partition function. -/
theorem family_response_lower (Λ : Set (Site l × Axis)) [DecidablePred (· ∈ Λ)]
    (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsMulLeftInvariant]
    [haar.IsMulRightInvariant] {β : ℝ} (hβ : 0 ≤ β)
    {A B : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ} (hA : A ∈ g.lieAlgebra)
    (hB : B ∈ g.lieAlgebra) (hA1 : ‖A‖ ≤ 1) (hB1 : ‖B‖ ≤ 1) {κ₁ κ₂ : ℝ} (hT : Triple A B κ₁ κ₂)
    (a b : ι → Site l × Axis → ℝ) (ha : ∀ i x, x ∉ Λ → a i x = 0)
    (hb : ∀ i x, x ∉ Λ → b i x = 0) (V : Configuration g l) :
    -secondResp (br A B) β (pinnedLaw Λ haar V) (∑ i, crossSp (a i) (b i))
      ≤ (32 * β ^ 2 + 6 * β) * famSize a b
            * ∫ W, Real.exp (-β * wilsonEnergy W) ∂pinnedLaw Λ haar V
        + ∑ i, ∑ j, 1 / 4 * (β * ‖br A B‖ ^ 2
            * (speedSq (crossSp (a i) (a j) - crossSp (b i) (b j))
              + speedSq (crossSp (a i) (b j) + crossSp (b i) (a j)))
            * ∫ W, Real.exp (-β * wilsonEnergy W) ∂pinnedLaw Λ haar V) := by
  have h := family_lower_of_mixed A B a b Λ hβ haar hA hB hT ha hb V
  have hl := fourth_family_lower Λ haar hβ hA hB hA1 hB1 a b ha hb V
  simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib] at h
  linarith

end family

end

end RemainderBound

end YangMills
