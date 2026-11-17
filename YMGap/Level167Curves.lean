import YMGap.Level23
import YMGap.Flip167

/-!
# The fifteen supersingular curves mod 167 (2026-11-17)

Tom: "Yes, port 167", after the three curves at 23 (`Level23.lean`).

## Where it comes from

rh-lean `Vendor/Nov01/Brandt167Isogeny.lean` (intake `plans_2026-11-01/flt167/Brandt167Isogeny.lean`) with its frozen
definitions `Definitions/Def_RH_Thesis_FLT167.lean` (`F167`, `ssJ`, `isoNbr`). The changes at this pin: the table
is ym_gap's own `brandt167` (`LatticeClasses.lean`, naturals), not rh-lean's integer copy, and the check
`brandt167_eq_card_isoNbr` says the two agree row by row; `Φ₂`, `fibrePoly` and the Vieta lemmas are `Level23.lean`'s.
Not ported: rh-lean's `veluQuotient2_j_count` (it needs FLT's Vélu quotients, not a dependency here).

The flip and its odd plane are `Flip167.lean`'s (`flip167`, `FlipOdd`, `golden_two`, `odd_two_contracts`, and the
same at norm 3), built from Sage's `B(167)` on the tables. New here: that flip is Frobenius on the fifteen `j`'s, by
the kernel (`flip167_is_frobenius`; rh-lean has Frobenius at 83, not at 167). Receipts: `scratch_level167/`
(`level167.sage`, `level167.out`; `axioms.lean`, `axioms.out`).

## What is here

* **The field.** `F167 = 𝔽₁₆₇[i]`, `i² = −1`, Mathlib's `QuadraticAlgebra` (a field as `−1` is not a square mod 167):
  a computable model of `𝔽₁₆₇²`.
* **The invariants.** `ssJ167`: the fifteen supersingular `j`-invariants mod 167 (Sage,
  `supersingular_j_polynomial(167)` over `GF(167²)`, with `0` and `1728`), in the row order of `brandt167`;
  `ssJ167_zero` (`j = 1728`), `ssJ167_eleven` (`j = 0`), `ssJ167_injective`. Eleven lie in `𝔽₁₆₇`; the other four
  are the two conjugate pairs `88 ± 22i` and `79 ± 27i`.
* **The table is the 2-isogeny correspondence.** **`fibrePoly_phiTwo_ssJ167`**: over `𝔽₁₆₇[i]`,
  `Φ₂(jᵢ, Y) = ∏ⱼ (Y − jⱼ)^{B₂(167) i j}`, with ym_gap's `brandt167`. So the fifteen classes of `level167_two` are
  the supersingular curves, and its half-steps are their 2-isogenies.
* **The flip is Frobenius.** **`flip167_is_frobenius`**: `j_{flip167 i} = jᵢ^{167}` for all fifteen, with
  `Flip167.flip167 = (4 6)(7 8)`; `flip167_fixed_iff`: the flip fixes a class exactly when its `j` lies in `𝔽₁₆₇`
  (eleven classes, `Flip167.flip167_fixed`). 167 is not a Monster prime, so the flip is not trivial. This settles
  half of the first item of `Flip167.lean`'s "What is not here": the flip is the Frobenius on the supersingular
  curves; that it is the Brandt operator `B(167)` is still Sage's.
* **So the golden plane is the Frobenius-odd plane.** The observables odd under Frobenius are `Flip167.lean`'s plane,
  where `9 P² u + 3 P u = u` (`golden_two`) and one half-step contracts by `(φ/3)² = (3 + √5)/18`
  (`odd_two_contracts`), the rate of the whole part off the constants at 23. **`level167_two_flipOdd_iterate`**: `k`
  half-steps by `((φ/3)²)^k`. On the flip-even part off the constants the largest eigenvalue of `B₂` is `2.63933`
  (`scratch_level167/level167.out`), so there the rate is `(2.63933/3)² ≈ 0.774`; the bound gives `8/9`
  (`level167_two_ramanujan`, `LatticeClasses.lean`).
* **The doors.** `ClassTimeInput167`, `classTimeInput_of_level167`, **`jointExistenceWithGap_of_classTime167`**;
  `ClassBlockInput167`, `classBlockInput_of_level167`, **`jointExistenceWithGap_of_classBlock167`**: the clock
  models of `ClassClock.lean` on the fifteen curves, the bound and `κ < 1` supplied.

## What is not here

* Supersingularity of the fifteen `j`'s and Deuring's correspondence in Lean (as at 23).
* That `flip167` is the Brandt operator `B(167)` (Sage's `hecke_matrix(167)`).
* The Vélu count of the 2-isogenies (rh-lean `veluQuotient2_j_count`, on FLT).
* The norm 3 (`level167_three`) as the `Φ₃`-correspondence: FLT has `phiThree`, not ported.
* The map from their `ℤ⁴` to the fifteen curves: both models stay open.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.Level167

open Polynomial Finset
open YangMills.Level23 (phiTwo fibrePoly phiTwoC2 phiTwoC1 phiTwoC0 eval₂_phiTwoC2 eval₂_phiTwoC1 eval₂_phiTwoC0
  cubic_eq_prod_of_vieta prod_pow_card_fiber fibrePoly_phiTwo_eq rate23)
open YangMills.Flip167 (flip167 FlipOdd flipOdd_step_two odd_two_contracts)

/-! ### The field `𝔽₁₆₇² = 𝔽₁₆₇[i]` -/

instance fact167 : Fact (Nat.Prime 167) := ⟨by norm_num⟩

/-- `−1` is not a square mod 167, so `𝔽₁₆₇[i]` is a field (Mathlib's `QuadraticAlgebra` instance). -/
instance factNotSquare : Fact (∀ r : ZMod 167, r ^ 2 ≠ -1 + 0 * r) := ⟨by decide +kernel⟩

/-- `𝔽₁₆₇[i]`, `i² = −1`: a computable model of `𝔽₁₆₇²`. -/
abbrev F167 := QuadraticAlgebra (ZMod 167) (-1) 0

example : Field F167 := inferInstance

/-! ### The supersingular `j`'s mod 167 and their 2-isogenies -/

/-- **The fifteen supersingular `j`-invariants mod 167**, as `⟨a, b⟩ = a + b i`, in the row order of `brandt167`. -/
def ssJ167 : Fin 15 → F167 := ![⟨58, 0⟩, ⟨89, 0⟩, ⟨59, 0⟩, ⟨131, 0⟩, ⟨88, 22⟩, ⟨30, 0⟩, ⟨88, 145⟩, ⟨79, 140⟩,
  ⟨79, 27⟩, ⟨112, 0⟩, ⟨15, 0⟩, ⟨0, 0⟩, ⟨132, 0⟩, ⟨27, 0⟩, ⟨151, 0⟩]

theorem ssJ167_zero : ssJ167 0 = 1728 := by decide +kernel

theorem ssJ167_eleven : ssJ167 11 = 0 := by decide +kernel

theorem ssJ167_injective : Function.Injective ssJ167 := by decide +kernel

/-- The three `Φ₂`-neighbours of `ssJ167 i`, with multiplicity, as indices. -/
def isoNbr167 : Fin 15 → Fin 3 → Fin 15 := ![![0, 1, 1], ![0, 2, 3], ![1, 9, 11], ![1, 4, 6], ![3, 5, 8],
  ![4, 6, 10], ![3, 5, 7], ![6, 8, 13], ![4, 7, 13], ![2, 10, 12], ![5, 9, 14], ![2, 2, 2], ![9, 12, 12],
  ![7, 8, 14], ![10, 13, 14]]

/-- **ym_gap's `brandt167` counts the neighbour lists**: row `i` is the multiset of the classes of the three
neighbours of `ssJ167 i`. -/
theorem brandt167_eq_card_isoNbr :
    ∀ i j, brandt167 i j = (univ.filter fun l => isoNbr167 i l = j).card := by
  decide +kernel

/-- The raw kernel check of Vieta, on the explicit coefficient formulas, in `𝔽₁₆₇[i]`. -/
theorem ssJ167_vieta_raw : ∀ i : Fin 15,
    ssJ167 (isoNbr167 i 0) + ssJ167 (isoNbr167 i 1) + ssJ167 (isoNbr167 i 2)
        = -(-ssJ167 i ^ 2 + 1488 * ssJ167 i - 162000) ∧
      ssJ167 (isoNbr167 i 0) * ssJ167 (isoNbr167 i 1) + ssJ167 (isoNbr167 i 0) * ssJ167 (isoNbr167 i 2)
          + ssJ167 (isoNbr167 i 1) * ssJ167 (isoNbr167 i 2)
        = 1488 * ssJ167 i ^ 2 + 40773375 * ssJ167 i + 8748000000 ∧
      ssJ167 (isoNbr167 i 0) * ssJ167 (isoNbr167 i 1) * ssJ167 (isoNbr167 i 2)
        = -(ssJ167 i ^ 3 - 162000 * ssJ167 i ^ 2 + 8748000000 * ssJ167 i - 157464000000000) := by
  decide +kernel

/-- **`B₂(167)` is the `Φ₂`-correspondence on the fifteen supersingular `j`'s.** Over `𝔽₁₆₇[i]`,
`Φ₂(ssJ167 i, Y) = ∏ⱼ (Y − ssJ167 j) ^ (B₂(167) i j)`: the half-steps of `level167_two` are the 2-isogenies between
the fifteen curves. -/
theorem fibrePoly_phiTwo_ssJ167 (i : Fin 15) :
    fibrePoly phiTwo (ssJ167 i) = ∏ j, (X - C (ssJ167 j)) ^ brandt167 i j := by
  simp only [brandt167_eq_card_isoNbr i]
  rw [prod_pow_card_fiber, fibrePoly_phiTwo_eq, Fin.prod_univ_three]
  obtain ⟨h2, h1, h0⟩ := ssJ167_vieta_raw i
  rw [← eval₂_phiTwoC2 (k := F167)] at h2
  rw [← eval₂_phiTwoC1 (k := F167)] at h1
  rw [← eval₂_phiTwoC0 (k := F167)] at h0
  exact cubic_eq_prod_of_vieta _ _ _ _ _ _ h2 h1 h0

/-! ### The flip is Frobenius -/

/-- **`Flip167.lean`'s flip is Frobenius `j ↦ j^167`** on the fifteen supersingular `j`'s. -/
theorem flip167_is_frobenius : ∀ i, ssJ167 (flip167 i) = ssJ167 i ^ 167 := by
  decide +kernel

/-- The flip fixes a class exactly when its curve is defined over `𝔽₁₆₇`. -/
theorem flip167_fixed_iff : ∀ i, flip167 i = i ↔ (ssJ167 i).im = 0 := by
  decide +kernel

/-! ### The Frobenius-odd plane -/

/-- **On the observables odd under Frobenius, `k` half-steps contract by `((φ/3)²)^k`** (one step:
`Flip167.odd_two_contracts`). -/
theorem level167_two_flipOdd_iterate {u : Fin 15 → ℝ} (hu : FlipOdd u) (k : ℕ) :
    level167_two.walk.ip (level167_two.walk.step^[k] u) (level167_two.walk.step^[k] u)
      ≤ rate23 ^ k * level167_two.walk.ip u u := by
  have hodd : ∀ k, FlipOdd (level167_two.walk.step^[k] u) := by
    intro k
    induction k with
    | zero => exact hu
    | succ k ih => rw [Function.iterate_succ_apply']; exact flipOdd_step_two ih
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ]
    have h1 := odd_two_contracts (hodd k)
    have h0 : 0 ≤ rate23 := by
      unfold rate23
      positivity
    calc _ ≤ rate23 * level167_two.walk.ip (level167_two.walk.step^[k] u) (level167_two.walk.step^[k] u) := h1
      _ ≤ rate23 * (rate23 ^ k * level167_two.walk.ip u u) := mul_le_mul_of_nonneg_left ih h0
      _ = _ := by ring

theorem level167_two_kappa_lt : level167_two.kappa < 1 := by
  unfold HalfStepFamily.kappa
  simp [level167_two]
  norm_num

end YangMills.Level167

/-! ### The doors at level 167 -/

namespace YangMills

open ClassClock Level167

/-- **Reading A at level 167 (open).** Every family with their history and reference coupling above `6.5·10⁵` has a
class model of its reference-level theory on the fifteen supersingular curves mod 167. -/
def ClassTimeInput167 : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∀ C : YM.Family g.core, C.Makes →
    (650000 : ℝ) < C.path.levels.clock.bar → Nonempty (ClassTimeModel C.path level167_two)

/-- At level 167 the bound and `κ < 1` are proved, so a model there is reading A. -/
theorem classTimeInput_of_level167 (h : ClassTimeInput167) : ClassTimeInput :=
  fun g hg C hm hbar =>
    ⟨Fin 15, inferInstance, level167_two, level167_two_ramanujan, level167_two_kappa_lt, h g hg C hm hbar⟩

/-- **The terminal from reading A at level 167** and the two decay statements of the descent. -/
theorem jointExistenceWithGap_of_classTime167 (h : ClassTimeInput167) (h1 : ProjectedInputRef)
    (h2 : ConditionalInput) : JointExistenceWithGap :=
  jointExistenceWithGap_of_classTime (classTimeInput_of_level167 h) h1 h2

/-- **Reading B at level 167 (open).** Every family with their history has a class model of its descent on the
fifteen supersingular curves mod 167, with a linear clock. -/
def ClassBlockInput167 : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∀ C : YM.Family g.core, C.Makes → Nonempty (ClassBlockModel C level167_two)

/-- At level 167 the bound and `κ < 1` are proved, so a model there is reading B. -/
theorem classBlockInput_of_level167 (h : ClassBlockInput167) : ClassBlockInput :=
  fun g hg C hm =>
    ⟨Fin 15, inferInstance, level167_two, level167_two_ramanujan, level167_two_kappa_lt, h g hg C hm⟩

/-- **The terminal from reading B at level 167.** -/
theorem jointExistenceWithGap_of_classBlock167 (h : ClassBlockInput167) : JointExistenceWithGap :=
  jointExistenceWithGap_of_classBlock (classBlockInput_of_level167 h)

end YangMills
