import Mathlib
import YMGap.Level23

/-!
# The flip of the fifteen classes at 167, and its golden plane (2026-11-17)

Tom, 2026-11-17: "Trust it for now.. we can build the model and see if its close and then chase that in lean";
to "Chase the flip and its golden plane in Lean first?": "Yes, the flip first".

## Where it comes from

The model of `scratch_lmfdb/model.sage`: the half-steps of norm `l` between the fifteen lattice classes at level
167 (the tables `brandt167`, `brandt167_three` of `YMGap/LatticeClasses.lean`) and the level's own operator
`B₁₆₇`. In Sage `BrandtModule(167).hecke_matrix(167)` is a permutation matrix; in the ordering of the Lean
tables it exchanges the classes `4, 6` and the classes `7, 8` and fixes the other eleven. With LMFDB taken as
given (`scratch_lmfdb/hecke_167.json`, `model_receipt.txt`): the flip is `−1` on the two eigenvectors of the
newform `167.2.a.a` (Hecke field `ℚ(√5)`, `T₂` and `T₃` both with `x² + x − 1`, Fricke sign `+1`, analytic rank
1) and `+1` on the other twelve and on the constants; and the walk with the flip's eigenvalue as the sign of the
functional equation gives the zeros of the fourteen L-functions as LMFDB has them. The two L-functions that
vanish at the centre are the two on which the flip is `−1`.

## What is proved here, on the tables

* `flip167`, **`flip167_involutive`**, `flip167_fixed` (eleven fixed classes), `flip167_pairs`, `mass167_flip`.
* **`brandt167_flip`**, **`brandt167_three_flip`**: the tables of norm 2 and norm 3 are unchanged when both
  classes are flipped. **`step_two_flip`**, **`step_three_flip`**: the averaged half-steps commute with the flip.
* `FlipOdd u`: the observable changes sign under the flip. `flipOdd_fixed`: it vanishes on the eleven fixed
  classes, so the odd observables are a plane (the values at `4` and `7`). `flipOdd_wsum`: weighted sum zero.
  `flipOdd_step_two`, `flipOdd_step_three`: the half-steps keep the plane.
* **`golden_two`**: on the odd plane `9 P₂² u + 3 P₂ u = u`, that is `B₂² + B₂ = 1`.
  **`golden_three`**: `16 P₃² u + 4 P₃ u = u`, that is `B₃² + B₃ = 1`.
  **`two_three_conjugate`**: `3 P₂ u + 4 P₃ u + u = 0`, that is `B₃ = −1 − B₂`: on the plane the half-steps of
  norm 2 and norm 3 are the two roots of `x² + x − 1`, one each way round.
* **`odd_two_contracts`**: on the odd plane one half-step of norm 2 contracts the square norm by
  `(3 + √5)/18 = (φ/3)²`, the rate `rate23` that `YMGap/Level23.lean` proves for the three classes at 23.
  **`odd_three_contracts`**: of norm 3, by `(3 + √5)/32 = (φ/4)²` (`rate_three_eq`).

The integer identities are checked by the kernel on the tables (`decide +kernel`); the rest is algebra.

## What is not here

* **That `flip167` is the operator of the level.** It is a table, like the Brandt tables: nothing in Lean says
  it is the Frobenius on the supersingular curves or the Brandt matrix `B(167)`. It was read off Sage.
* **The other twelve eigenvectors**, and the statement that the odd plane is all of the newform `167.2.a.a`.
  The plane has dimension two and the form has two embeddings; that they are the same is LMFDB's and Sage's.
* **Anything about L-functions.** That the flip's sign is the sign of a functional equation, and that the two
  L-functions of the plane vanish at the centre, are taken from LMFDB and the numerical run; no L-function is
  defined here.
* The bound of Ramanujan at other norms; the polynomials of the tables at other primes.
* A gauge field, the gap, `WordLossContraction`.
-/

namespace YangMills.Flip167

open Finset
open YangMills.Level23

/-! ### The flip -/

/-- **The flip of the fifteen classes at 167**: the classes `4, 6` change places, the classes `7, 8` change
places, the other eleven stay. -/
def flip167 : Fin 15 → Fin 15 := ![0, 1, 2, 3, 6, 5, 4, 8, 7, 9, 10, 11, 12, 13, 14]

theorem flip167_flip : ∀ i, flip167 (flip167 i) = i := by decide +kernel

/-- The flip is an involution. -/
theorem flip167_involutive : Function.Involutive flip167 := flip167_flip

/-- Eleven classes are fixed. -/
theorem flip167_fixed : (univ.filter fun i => flip167 i = i).card = 11 := by decide +kernel

/-- The two pairs. -/
theorem flip167_pairs : flip167 4 = 6 ∧ flip167 6 = 4 ∧ flip167 7 = 8 ∧ flip167 8 = 7 := by decide +kernel

/-- The flip keeps the masses. -/
theorem mass167_flip : ∀ i, mass167 (flip167 i) = mass167 i := by decide +kernel

/-- **The table of norm 2 is unchanged when both classes are flipped.** -/
theorem brandt167_flip : ∀ i j, brandt167 (flip167 i) (flip167 j) = brandt167 i j := by decide +kernel

/-- **The table of norm 3 is unchanged when both classes are flipped.** -/
theorem brandt167_three_flip : ∀ i j, brandt167_three (flip167 i) (flip167 j) = brandt167_three i j := by
  decide +kernel

/-- The entries of `B² + B − 1`. -/
def golden (B : Fin 15 → Fin 15 → ℕ) (i j : Fin 15) : ℤ :=
  ∑ k, (B i k : ℤ) * (B k j : ℤ) + (B i j : ℤ) - (if i = j then 1 else 0)

/-- `B₂² + B₂ − 1` does not see the flip of its second class. -/
theorem golden_two_flip : ∀ i j, golden brandt167 i (flip167 j) = golden brandt167 i j := by decide +kernel

/-- `B₃² + B₃ − 1` does not see the flip of its second class. -/
theorem golden_three_flip : ∀ i j, golden brandt167_three i (flip167 j) = golden brandt167_three i j := by
  decide +kernel

/-- The entries of `B₂ + B₃ + 1`. -/
def cross (i j : Fin 15) : ℤ := (brandt167 i j : ℤ) + (brandt167_three i j : ℤ) + (if i = j then 1 else 0)

/-- `B₂ + B₃ + 1` does not see the flip of its second class. -/
theorem cross_flip : ∀ i j, cross i (flip167 j) = cross i j := by decide +kernel

/-! ### Odd observables -/

/-- An observable of the classes that changes sign under the flip. -/
def FlipOdd (u : Fin 15 → ℝ) : Prop := ∀ i, u (flip167 i) = -u i

/-- A sum against coefficients that do not see the flip kills an odd observable. -/
lemma sum_mul_odd (c u : Fin 15 → ℝ) (hc : ∀ j, c (flip167 j) = c j) (hu : FlipOdd u) :
    ∑ j, c j * u j = 0 := by
  have h := Equiv.sum_comp (flip167_involutive.toPerm flip167) (fun j => c j * u j)
  simp only [Function.Involutive.coe_toPerm] at h
  have e : ∀ j, c (flip167 j) * u (flip167 j) = -(c j * u j) := fun j => by
    rw [hc, hu]
    ring
  rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_neg_distrib] at h
  linarith

/-- An odd observable vanishes on the fixed classes. -/
lemma flipOdd_fixed {u : Fin 15 → ℝ} (hu : FlipOdd u) {i : Fin 15} (hi : flip167 i = i) : u i = 0 := by
  have h := hu i
  rw [hi] at h
  linarith

/-- An odd observable has weighted sum zero. -/
lemma flipOdd_wsum {u : Fin 15 → ℝ} (hu : FlipOdd u) : level167_two.walk.wsum u = 0 := by
  have e : level167_two.walk.wsum u = ∑ i, (mass167 i : ℝ) * u i := rfl
  rw [e]
  exact sum_mul_odd (fun i => (mass167 i : ℝ)) u (fun j => by rw [mass167_flip]) hu

/-! ### The half-steps and the flip -/

lemma step_two (u : Fin 15 → ℝ) (i : Fin 15) :
    level167_two.walk.step u i = (∑ j, (brandt167 i j : ℝ) * u j) / 3 := by
  have e : level167_two.walk.step u i
      = ∑ j, (level167_two.count i j : ℝ) / ((level167_two.q : ℝ) + 1) * u j := rfl
  rw [e, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [level167_two]
  norm_num
  ring

lemma step_three (u : Fin 15 → ℝ) (i : Fin 15) :
    level167_three.walk.step u i = (∑ j, (brandt167_three i j : ℝ) * u j) / 4 := by
  have e : level167_three.walk.step u i
      = ∑ j, (level167_three.count i j : ℝ) / ((level167_three.q : ℝ) + 1) * u j := rfl
  rw [e, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [level167_three]
  norm_num
  ring

/-- A table that is unchanged when both classes are flipped, summed against a flipped observable. -/
lemma sum_table_flip (B : Fin 15 → Fin 15 → ℕ) (hB : ∀ i j, B (flip167 i) (flip167 j) = B i j)
    (u : Fin 15 → ℝ) (i : Fin 15) :
    ∑ j, (B i j : ℝ) * u (flip167 j) = ∑ j, (B (flip167 i) j : ℝ) * u j := by
  have h := Equiv.sum_comp (flip167_involutive.toPerm flip167) (fun j => (B (flip167 i) j : ℝ) * u j)
  simp only [Function.Involutive.coe_toPerm] at h
  rw [← h]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hB]

/-- **The half-step of norm 2 commutes with the flip.** -/
theorem step_two_flip (u : Fin 15 → ℝ) (i : Fin 15) :
    level167_two.walk.step (fun j => u (flip167 j)) i = level167_two.walk.step u (flip167 i) := by
  rw [step_two, step_two, sum_table_flip brandt167 brandt167_flip]

/-- **The half-step of norm 3 commutes with the flip.** -/
theorem step_three_flip (u : Fin 15 → ℝ) (i : Fin 15) :
    level167_three.walk.step (fun j => u (flip167 j)) i = level167_three.walk.step u (flip167 i) := by
  rw [step_three, step_three, sum_table_flip brandt167_three brandt167_three_flip]

/-- The half-step of norm 2 keeps the odd plane. -/
theorem flipOdd_step_two {u : Fin 15 → ℝ} (hu : FlipOdd u) : FlipOdd (level167_two.walk.step u) := by
  intro i
  rw [← step_two_flip, show (fun j => u (flip167 j)) = fun j => -u j from funext hu, step_two, step_two]
  simp only [mul_neg, Finset.sum_neg_distrib, neg_div]

/-- The half-step of norm 3 keeps the odd plane. -/
theorem flipOdd_step_three {u : Fin 15 → ℝ} (hu : FlipOdd u) : FlipOdd (level167_three.walk.step u) := by
  intro i
  rw [← step_three_flip, show (fun j => u (flip167 j)) = fun j => -u j from funext hu, step_three,
    step_three]
  simp only [mul_neg, Finset.sum_neg_distrib, neg_div]

/-! ### The golden plane -/

/-- `B² + B − 1` on an observable, in sums. -/
lemma golden_sum (B : Fin 15 → Fin 15 → ℕ) (u : Fin 15 → ℝ) (i : Fin 15) :
    ∑ j, (golden B i j : ℝ) * u j
      = (∑ k, (B i k : ℝ) * ∑ j, (B k j : ℝ) * u j) + (∑ j, (B i j : ℝ) * u j) - u i := by
  simp only [golden]
  push_cast
  simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_mul, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  congr 2
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **On the odd plane `B₂² + B₂ = 1`**: `9 P² u + 3 P u = u` for the averaged half-step of norm 2. -/
theorem golden_two {u : Fin 15 → ℝ} (hu : FlipOdd u) (i : Fin 15) :
    level167_two.walk.step (level167_two.walk.step u) i = (u i - 3 * level167_two.walk.step u i) / 9 := by
  have h0 := sum_mul_odd (fun j => (golden brandt167 i j : ℝ)) u
    (fun j => by rw [golden_two_flip]) hu
  rw [golden_sum] at h0
  rw [step_two (level167_two.walk.step u) i]
  simp only [step_two]
  have e : ∑ k, (brandt167 i k : ℝ) * ((∑ j, (brandt167 k j : ℝ) * u j) / 3)
      = (∑ k, (brandt167 i k : ℝ) * ∑ j, (brandt167 k j : ℝ) * u j) / 3 := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [e]
  linarith

/-- **On the odd plane `B₃² + B₃ = 1`**: `16 P² u + 4 P u = u` for the averaged half-step of norm 3. -/
theorem golden_three {u : Fin 15 → ℝ} (hu : FlipOdd u) (i : Fin 15) :
    level167_three.walk.step (level167_three.walk.step u) i
      = (u i - 4 * level167_three.walk.step u i) / 16 := by
  have h0 := sum_mul_odd (fun j => (golden brandt167_three i j : ℝ)) u
    (fun j => by rw [golden_three_flip]) hu
  rw [golden_sum] at h0
  rw [step_three (level167_three.walk.step u) i]
  simp only [step_three]
  have e : ∑ k, (brandt167_three i k : ℝ) * ((∑ j, (brandt167_three k j : ℝ) * u j) / 4)
      = (∑ k, (brandt167_three i k : ℝ) * ∑ j, (brandt167_three k j : ℝ) * u j) / 4 := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [e]
  linarith

/-- **On the odd plane the half-steps of norm 2 and norm 3 are conjugate**: `B₃ = −1 − B₂`, that is
`3 P₂ u + 4 P₃ u + u = 0`. -/
theorem two_three_conjugate {u : Fin 15 → ℝ} (hu : FlipOdd u) (i : Fin 15) :
    3 * level167_two.walk.step u i + 4 * level167_three.walk.step u i + u i = 0 := by
  have h0 := sum_mul_odd (fun j => (cross i j : ℝ)) u (fun j => by rw [cross_flip]) hu
  have e : ∑ j, (cross i j : ℝ) * u j
      = (∑ j, (brandt167 i j : ℝ) * u j) + (∑ j, (brandt167_three i j : ℝ) * u j) + u i := by
    simp only [cross]
    push_cast
    simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
  rw [e] at h0
  rw [step_two, step_three]
  linarith

/-! ### The rates on the plane -/

/-- **On the odd plane one half-step of norm 2 contracts the square norm by `(3 + √5)/18 = (φ/3)²`**, the rate
of the three classes at 23 (`Level23.rate23`). -/
theorem odd_two_contracts {u : Fin 15 → ℝ} (hu : FlipOdd u) :
    level167_two.walk.ip (level167_two.walk.step u) (level167_two.walk.step u)
      ≤ rate23 * level167_two.walk.ip u u := by
  set w := level167_two.walk
  have hP : w.step (w.step u) = fun i => (u i - 3 * w.step u i) / 9 := funext (golden_two hu)
  have hx : w.ip (w.step u) (w.step u) = (w.ip u u - 3 * w.ip u (w.step u)) / 9 := by
    rw [w.ip_step_left u (w.step u), hP]
    unfold Walk.ip
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  exact golden_bound (w.ip_self_nonneg u) (by rw [hx]; ring) (w.ip_sq_le u (w.step u))

/-- The rate of norm 3 on the plane: `(3 + √5)/32`. -/
noncomputable def rateThree : ℝ := (3 + Real.sqrt 5) / 32

/-- **It is `(φ/4)²`**, `φ` the golden ratio. -/
theorem rate_three_eq : rateThree = (Real.goldenRatio / 4) ^ 2 := by
  rw [div_pow, Real.goldenRatio_sq, rateThree, Real.goldenRatio]
  ring

/-- The algebra of the golden bound at norm 3: `16 x = n − 4 c` and `c² ≤ n x` give `x ≤ (3 + √5)/32 · n`. -/
lemma golden_bound_three {n x c : ℝ} (hn : 0 ≤ n) (h16 : 16 * x = n - 4 * c) (hcs : c ^ 2 ≤ n * x) :
    x ≤ rateThree * n := by
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg _
  unfold rateThree
  by_contra hlt
  have h1 : 0 < x - (3 + Real.sqrt 5) / 32 * n := by linarith [not_le.mp hlt]
  have h2 : 0 < x - (3 - Real.sqrt 5) / 32 * n := by nlinarith
  have h3 : (x - (3 + Real.sqrt 5) / 32 * n) * (x - (3 - Real.sqrt 5) / 32 * n)
      = (256 * x ^ 2 - 48 * n * x + n ^ 2) / 256 := by
    linear_combination (-(n ^ 2) / 1024) * hs
  have e : (16 * x - n) ^ 2 = 16 * c ^ 2 := by
    rw [show 16 * x - n = -4 * c by linarith]
    ring
  have h4 : 256 * x ^ 2 - 48 * n * x + n ^ 2 ≤ 0 := by nlinarith
  have h5 := mul_pos h1 h2
  rw [h3] at h5
  linarith

/-- **On the odd plane one half-step of norm 3 contracts the square norm by `(3 + √5)/32 = (φ/4)²`.** -/
theorem odd_three_contracts {u : Fin 15 → ℝ} (hu : FlipOdd u) :
    level167_three.walk.ip (level167_three.walk.step u) (level167_three.walk.step u)
      ≤ rateThree * level167_three.walk.ip u u := by
  set w := level167_three.walk
  have hP : w.step (w.step u) = fun i => (u i - 4 * w.step u i) / 16 := funext (golden_three hu)
  have hx : w.ip (w.step u) (w.step u) = (w.ip u u - 4 * w.ip u (w.step u)) / 16 := by
    rw [w.ip_step_left u (w.step u), hP]
    unfold Walk.ip
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  exact golden_bound_three (w.ip_self_nonneg u) (by rw [hx]; ring) (w.ip_sq_le u (w.step u))

end YangMills.Flip167
