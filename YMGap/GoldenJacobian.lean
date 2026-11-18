import Mathlib
import YMGap.GoldenCurve
import YMGap.Ramanujan167a

/-!
# The Jacobian of the golden plane: its reduction at 167, and its Frobenius at 5, 7, 11, 13 (2026-11-17)

Tom, on `GoldenCurve.lean`: "so why aren't you proving the rest in lean and looking what else to do that we have
the jacobian". This file does two things with the curve of `GoldenCurve.lean`
(`y² + (x³ + x + 1) y = x⁵ − x² − x − 1`, LMFDB `27889.a.27889.1`).

## 1. What the curve is at 167

Its discriminant is `167²`, so `167` is the one prime where it degenerates. Completing the square,
`(2y + h)² = 4f + h²`, and over `𝔽₁₆₇`:

* **`sextic_factor`**: `4f + h² = (x − 6)² (x − 24)² (x² + 64x + 149)`.
* **`singular_eq`**, `singular_167`, `singular_at`: the curve over `𝔽₁₆₇` has exactly two singular points, over `x = 6` and
  `x = 24`: two nodes on a curve of genus zero (the conic `w² = x² + 64x + 149`).
* **`nodes_nonsplit`**: the values `68`, `90` of the quadratic at the two nodes are not squares in `𝔽₁₆₇`: at each
  node the two branches are exchanged by Frobenius. `no_branch`: the quadratic has no root.
* **`points_167`**: `168` solutions, so `170 = 167 + 1 + 2` points with the two at infinity: the line's `168`,
  and one more for each node whose branches are not rational. `bad_trace`: `q + 1 − points = −2`, the trace of
  Frobenius on the two-dimensional lattice of the nodes, where it is `−1`: LMFDB's factor at 167 is `(1 + T)²`.

Against the fifteen classes (`Flip167.lean`, `Level167Curves.lean`: the flip is Frobenius on the fifteen
supersingular curves; it fixes eleven and exchanges two pairs):

* **`flipOdd_iff`**: an observable is odd under the flip exactly when it vanishes on the eleven fixed classes and
  takes opposite values on each exchanged pair: the odd plane has one coordinate for each exchanged pair, two in
  all. `moved_card`: four classes are moved.
* **`nodes_eq_pairs`**: the number of nodes of the curve at 167 is the number of exchanged pairs, and it is the
  genus, `2`. On both sides Frobenius acts by `−1`: on the odd plane by definition, on the nodes by
  `nodes_nonsplit`.

So the plane on which the half-steps satisfy `B² + B = 1` has the shape of the lattice of nodes of this curve at
167: two generators, exchanged-branch sign `−1`.

## 2. The Frobenius join at more primes

`GoldenCurve.lean` joined the half-steps of norm 2 and 3 on the odd plane to the curve's points over `𝔽₂`, `𝔽₄`,
`𝔽₃`, `𝔽₉`. Here the same at `5, 7, 11, 13`, with the tables of `Ramanujan167a.lean`.

* `eltsP`, `eltsQ`: the elements of `𝔽_p` and of `𝔽_{p²}` (`eltsP_complete`, `eltsQ_complete`); the quadratic
  fields are `i² = 2` at `5` and `13`, `i² = −1` at `7` and `11`.
* **`traces_five`, `traces_seven`, `traces_eleven`, `traces_thirteen`**: from the numbers of points (`8, 44`;
  `13, 63`; `12, 166`; `19, 207`, by the kernel), the two Frobenius traces have sum and product `(−2, 1)`,
  `(−5, 5)`, `(0, 0)`, `(−5, 5)`.
* `act`, `quad`, `quad_sum`, **`frobenius_of_quad`**: if the table `B² − sB + π` does not see the flip of its second
  class, then `B²u − sBu + πu = 0` for every observable `u` odd under the flip.
* **`walk_five_frobenius`, `walk_seven_frobenius`, `walk_eleven_frobenius`, `walk_thirteen_frobenius`**: the
  half-step of norm `p` on the odd plane satisfies the equation of the Frobenius traces of the curve over `𝔽_p`,
  with the coefficients computed from the points.

With `GoldenCurve.walk_two_frobenius`, `walk_three_frobenius`: at each of the primes `2, 3, 5, 7, 11, 13`, the
eigenvalues of the walk on the golden plane are the Frobenius traces of this curve.

## What is and is not established

Proved: every statement above, by the kernel where it is a count.

Classical, not proved here. That the curve is the quotient of the modular curve of level 167 by its involution,
that the lattice of its nodes at 167 is the odd plane with the half-steps acting on it (Deligne and Rapoport;
Ribet), and that the agreement at every prime follows (Eichler and Shimura). What is proved is the agreement of
the two sides in number and sign at 167, and of the equations at six primes. Which node belongs to which pair of
classes is not determined (it needs the map to the `j`-line). Weil's bound: `GoldenCurve.golden_weil` is the
inequality for the numbers at `2`; here the pairs `(−2, 1)`, `(−5, 5)`, `(0, 0)` satisfy it by inspection
(`weil_checked`). The primes above 13 (each needs a count over `𝔽_{p²}`). Not on a route.
-/

set_option autoImplicit false

namespace YangMills.GoldenJacobian

open Finset YangMills.Flip167 YangMills.GoldenCurve YangMills.Ramanujan167

/-! ## 1. The curve over the field of 167 elements -/

/-- **The sextic of the curve over `𝔽₁₆₇` has two double roots**:
`4f + h² = (x − 6)² (x − 24)² (x² + 64x + 149)`. -/
theorem sextic_factor : ∀ x : ZMod 167,
    4 * (x ^ 5 - x ^ 2 - x - 1) + (x ^ 3 + x + 1) ^ 2 =
      (x - 6) ^ 2 * (x - 24) ^ 2 * (x ^ 2 + 64 * x + 149) := by
  decide +kernel

/-- The remaining quadratic has no root in `𝔽₁₆₇`. -/
theorem no_branch : ∀ x : ZMod 167, x ^ 2 + 64 * x + 149 ≠ 0 := by decide +kernel

/-- **The two nodes are not split**: the values of the quadratic at `6` and at `24` are not squares. -/
theorem nodes_nonsplit :
    (∀ r : ZMod 167, r ^ 2 ≠ 6 ^ 2 + 64 * 6 + 149) ∧ (∀ r : ZMod 167, r ^ 2 ≠ 24 ^ 2 + 64 * 24 + 149) := by
  decide +kernel

/-- The singular points of the curve over `𝔽₁₆₇`: on the curve, with both partial derivatives zero. -/
def singular : Finset (ZMod 167 × ZMod 167) :=
  univ.filter fun p =>
    p.2 ^ 2 + (p.1 ^ 3 + p.1 + 1) * p.2 = p.1 ^ 5 - p.1 ^ 2 - p.1 - 1 ∧
    2 * p.2 + (p.1 ^ 3 + p.1 + 1) = 0 ∧
    (3 * p.1 ^ 2 + 1) * p.2 = 5 * p.1 ^ 4 - 2 * p.1 - 1

/-- The singular points are `(6, 139)` and `(24, 6)`. -/
theorem singular_eq : singular = {((6 : ZMod 167), (139 : ZMod 167)), (24, 6)} := by decide +kernel

/-- **Exactly two singular points.** -/
theorem singular_167 : singular.card = 2 := by
  rw [singular_eq]
  decide +kernel

/-- They lie over `x = 6` and `x = 24`. -/
theorem singular_at : ∀ p ∈ singular, p.1 = 6 ∨ p.1 = 24 := by
  rw [singular_eq]
  decide +kernel

/-- **The curve has `168` solutions over `𝔽₁₆₇`.** -/
theorem points_167 :
    ((univ : Finset (ZMod 167 × ZMod 167)).filter fun p =>
      p.2 ^ 2 + (p.1 ^ 3 + p.1 + 1) * p.2 = p.1 ^ 5 - p.1 ^ 2 - p.1 - 1).card = 168 := by
  decide +kernel

/-- With the two points at infinity: `170 = 167 + 1 + 2`, so the trace `q + 1 − points` is `−2`. -/
theorem bad_trace : (167 : ℤ) + 1 - (168 + 2) = -2 := by norm_num

/-- Every class is fixed by the flip or is one of `4, 6, 7, 8`. -/
theorem cases_flip : ∀ i : Fin 15, flip167 i = i ∨ i = 4 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by decide +kernel

/-- Four classes are moved by the flip: two exchanged pairs. -/
theorem moved_card : (univ.filter fun i : Fin 15 => flip167 i ≠ i).card = 2 * 2 := by decide +kernel

/-- **The plane odd under the flip has one coordinate for each exchanged pair**: an observable is odd exactly
when it vanishes on the fixed classes and takes opposite values on each pair. -/
theorem flipOdd_iff (u : Fin 15 → ℝ) :
    FlipOdd u ↔ (∀ i, flip167 i = i → u i = 0) ∧ u 6 = -u 4 ∧ u 8 = -u 7 := by
  obtain ⟨p46, p64, p78, p87⟩ := flip167_pairs
  constructor
  · intro hu
    refine ⟨fun i hi => flipOdd_fixed hu hi, ?_, ?_⟩
    · have h := hu 4
      rwa [p46] at h
    · have h := hu 7
      rwa [p78] at h
  · rintro ⟨hfix, h46, h78⟩ i
    rcases cases_flip i with hi | rfl | rfl | rfl | rfl
    · rw [hi, hfix i hi]
      simp
    · rw [p46]
      exact h46
    · rw [p64]
      linarith
    · rw [p78]
      exact h78
    · rw [p87]
      linarith

/-- **The nodes of the curve at 167 are as many as the exchanged pairs of classes**: two, the genus. -/
theorem nodes_eq_pairs : 2 * singular.card = (univ.filter fun i : Fin 15 => flip167 i ≠ i).card := by
  rw [singular_167, moved_card]

/-! ## 2. The Frobenius join at 5, 7, 11, 13 -/

/-- The elements of the field of `p` elements. -/
def eltsP (p : ℕ) : List (ZMod p) := (List.range p).map fun n : ℕ => (n : ZMod p)

/-- The elements of the quadratic extension `i² = a + b·i` of the field of `p` elements. -/
def eltsQ (p : ℕ) (a b : ZMod p) : List (QuadraticAlgebra (ZMod p) a b) :=
  (List.range p).flatMap fun r : ℕ => (List.range p).map fun i : ℕ => ⟨(r : ZMod p), (i : ZMod p)⟩

theorem eltsP_complete (p : ℕ) [NeZero p] (z : ZMod p) : z ∈ eltsP p := by
  unfold eltsP
  rw [List.mem_map]
  exact ⟨z.val, List.mem_range.mpr (ZMod.val_lt z), ZMod.natCast_zmod_val z⟩

theorem eltsQ_complete (p : ℕ) [NeZero p] (a b : ZMod p) (z : QuadraticAlgebra (ZMod p) a b) :
    z ∈ eltsQ p a b := by
  obtain ⟨r, i⟩ := z
  unfold eltsQ
  rw [List.mem_flatMap]
  refine ⟨r.val, List.mem_range.mpr (ZMod.val_lt r), ?_⟩
  rw [List.mem_map]
  refine ⟨i.val, List.mem_range.mpr (ZMod.val_lt i), ?_⟩
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

/-- The sum of the two Frobenius traces of the curve at `p`. -/
def sumAt (p : ℕ) : ℤ := traceSum p (pointsC (eltsP p))

/-- The product of the two Frobenius traces of the curve at `p`, with the quadratic extension `i² = a + b·i`. -/
def prodAt (p : ℕ) (a b : ZMod p) : ℤ := traceProd p (pointsC (eltsP p)) (pointsC (eltsQ p a b))

theorem points_five : pointsC (eltsP 5) = 8 := by decide +kernel

theorem points_five_sq : pointsC (eltsQ 5 2 0) = 44 := by decide +kernel

theorem points_seven : pointsC (eltsP 7) = 13 := by decide +kernel

theorem points_seven_sq : pointsC (eltsQ 7 (-1) 0) = 63 := by decide +kernel

theorem points_eleven : pointsC (eltsP 11) = 12 := by decide +kernel

theorem points_eleven_sq : pointsC (eltsQ 11 (-1) 0) = 166 := by decide +kernel

theorem points_thirteen : pointsC (eltsP 13) = 19 := by decide +kernel

theorem points_thirteen_sq : pointsC (eltsQ 13 2 0) = 207 := by decide +kernel

/-- The numbers of points at `5, 7, 11, 13`, over the field and over its quadratic extension. -/
theorem points_more :
    pointsC (eltsP 5) = 8 ∧ pointsC (eltsQ 5 2 0) = 44 ∧
    pointsC (eltsP 7) = 13 ∧ pointsC (eltsQ 7 (-1) 0) = 63 ∧
    pointsC (eltsP 11) = 12 ∧ pointsC (eltsQ 11 (-1) 0) = 166 ∧
    pointsC (eltsP 13) = 19 ∧ pointsC (eltsQ 13 2 0) = 207 :=
  ⟨points_five, points_five_sq, points_seven, points_seven_sq, points_eleven, points_eleven_sq,
    points_thirteen, points_thirteen_sq⟩

/-- At `5`: the traces have sum `−2` and product `1`. -/
theorem traces_five : sumAt 5 = -2 ∧ prodAt 5 2 0 = 1 := by
  unfold sumAt prodAt
  rw [points_five, points_five_sq]
  decide

/-- At `7`: sum `−5`, product `5`. -/
theorem traces_seven : sumAt 7 = -5 ∧ prodAt 7 (-1) 0 = 5 := by
  unfold sumAt prodAt
  rw [points_seven, points_seven_sq]
  decide

/-- At `11`: sum `0`, product `0`. -/
theorem traces_eleven : sumAt 11 = 0 ∧ prodAt 11 (-1) 0 = 0 := by
  unfold sumAt prodAt
  rw [points_eleven, points_eleven_sq]
  decide

/-- At `13`: sum `−5`, product `5`. -/
theorem traces_thirteen : sumAt 13 = -5 ∧ prodAt 13 2 0 = 5 := by
  unfold sumAt prodAt
  rw [points_thirteen, points_thirteen_sq]
  decide

/-- The pairs found satisfy Weil's bound: both roots of `x² − sx + π` have square at most `4p`. -/
theorem weil_checked :
    ((-1 : ℝ)) ^ 2 ≤ 4 * 5 ∧ (∀ a : ℝ, a ^ 2 + 5 * a + 5 = 0 → a ^ 2 ≤ 4 * 7) ∧ ((0 : ℝ)) ^ 2 ≤ 4 * 11 := by
  refine ⟨by norm_num, fun a h => ?_, by norm_num⟩
  have h1 : a ^ 2 = -5 * a - 5 := by linarith
  have h2 : -5 ≤ a := by nlinarith [sq_nonneg (a + 5)]
  linarith

/-- The action of a table on an observable of the fifteen classes. -/
def act (B : Fin 15 → Fin 15 → ℕ) (u : Fin 15 → ℝ) (i : Fin 15) : ℝ := ∑ j, (B i j : ℝ) * u j

/-- The entries of `B² − sB + π`. -/
def quad (B : Fin 15 → Fin 15 → ℕ) (s π : ℤ) (i j : Fin 15) : ℤ :=
  ∑ k, (B i k : ℤ) * (B k j : ℤ) - s * (B i j : ℤ) + π * (if i = j then 1 else 0)

lemma quad_sum (B : Fin 15 → Fin 15 → ℕ) (s π : ℤ) (u : Fin 15 → ℝ) (i : Fin 15) :
    ∑ j, (quad B s π i j : ℝ) * u j = act B (act B u) i - (s : ℝ) * act B u i + (π : ℝ) * u i := by
  have h1 : ∑ j, (∑ k, (B i k : ℝ) * (B k j : ℝ)) * u j = act B (act B u) i := by
    unfold act
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
  have h2 : ∑ j, ((s : ℝ) * (B i j : ℝ)) * u j = (s : ℝ) * act B u i := by
    unfold act
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h3 : ∑ j, ((π : ℝ) * (if i = j then (1 : ℝ) else 0)) * u j = (π : ℝ) * u i := by
    simp
  have h : ∀ j, (quad B s π i j : ℝ) * u j =
      (∑ k, (B i k : ℝ) * (B k j : ℝ)) * u j - ((s : ℝ) * (B i j : ℝ)) * u j
        + ((π : ℝ) * (if i = j then (1 : ℝ) else 0)) * u j := by
    intro j
    unfold quad
    push_cast
    ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, h1, h2, h3]

/-- **If `B² − sB + π` does not see the flip of its second class, it vanishes on the odd plane.** -/
theorem frobenius_of_quad (B : Fin 15 → Fin 15 → ℕ) (s π : ℤ)
    (hq : ∀ i j, quad B s π i (flip167 j) = quad B s π i j) {u : Fin 15 → ℝ} (hu : FlipOdd u) (i : Fin 15) :
    act B (act B u) i - (s : ℝ) * act B u i + (π : ℝ) * u i = 0 := by
  rw [← quad_sum]
  exact sum_mul_odd (fun j => (quad B s π i j : ℝ)) u (fun j => by rw [hq]) hu

theorem quad_five : ∀ i j, quad brandt167q5 (-2) 1 i (flip167 j) = quad brandt167q5 (-2) 1 i j := by
  decide +kernel

theorem quad_seven : ∀ i j, quad brandt167q7 (-5) 5 i (flip167 j) = quad brandt167q7 (-5) 5 i j := by
  decide +kernel

theorem quad_eleven : ∀ i j, quad brandt167q11 0 0 i (flip167 j) = quad brandt167q11 0 0 i j := by
  decide +kernel

theorem quad_thirteen : ∀ i j, quad brandt167q13 (-5) 5 i (flip167 j) = quad brandt167q13 (-5) 5 i j := by
  decide +kernel

/-- **The half-step of norm 5 on the odd plane satisfies the equation of the Frobenius traces of the curve
over `𝔽₅`.** -/
theorem walk_five_frobenius {u : Fin 15 → ℝ} (hu : FlipOdd u) (i : Fin 15) :
    act brandt167q5 (act brandt167q5 u) i - (sumAt 5 : ℝ) * act brandt167q5 u i
      + (prodAt 5 2 0 : ℝ) * u i = 0 := by
  rw [traces_five.1, traces_five.2]
  exact frobenius_of_quad brandt167q5 (-2) 1 quad_five hu i

/-- **The same at 7.** -/
theorem walk_seven_frobenius {u : Fin 15 → ℝ} (hu : FlipOdd u) (i : Fin 15) :
    act brandt167q7 (act brandt167q7 u) i - (sumAt 7 : ℝ) * act brandt167q7 u i
      + (prodAt 7 (-1) 0 : ℝ) * u i = 0 := by
  rw [traces_seven.1, traces_seven.2]
  exact frobenius_of_quad brandt167q7 (-5) 5 quad_seven hu i

/-- **The same at 11**, where both traces are zero. -/
theorem walk_eleven_frobenius {u : Fin 15 → ℝ} (hu : FlipOdd u) (i : Fin 15) :
    act brandt167q11 (act brandt167q11 u) i - (sumAt 11 : ℝ) * act brandt167q11 u i
      + (prodAt 11 (-1) 0 : ℝ) * u i = 0 := by
  rw [traces_eleven.1, traces_eleven.2]
  exact frobenius_of_quad brandt167q11 0 0 quad_eleven hu i

/-- **The same at 13.** -/
theorem walk_thirteen_frobenius {u : Fin 15 → ℝ} (hu : FlipOdd u) (i : Fin 15) :
    act brandt167q13 (act brandt167q13 u) i - (sumAt 13 : ℝ) * act brandt167q13 u i
      + (prodAt 13 2 0 : ℝ) * u i = 0 := by
  rw [traces_thirteen.1, traces_thirteen.2]
  exact frobenius_of_quad brandt167q13 (-5) 5 quad_thirteen hu i

end YangMills.GoldenJacobian

#print axioms YangMills.GoldenJacobian.sextic_factor
#print axioms YangMills.GoldenJacobian.singular_eq
#print axioms YangMills.GoldenJacobian.points_167
#print axioms YangMills.GoldenJacobian.flipOdd_iff
#print axioms YangMills.GoldenJacobian.points_more
#print axioms YangMills.GoldenJacobian.frobenius_of_quad
#print axioms YangMills.GoldenJacobian.walk_five_frobenius
#print axioms YangMills.GoldenJacobian.walk_seven_frobenius
#print axioms YangMills.GoldenJacobian.walk_eleven_frobenius
#print axioms YangMills.GoldenJacobian.walk_thirteen_frobenius
