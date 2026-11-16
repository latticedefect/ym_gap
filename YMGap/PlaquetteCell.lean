import Mathlib
import YM.Slice.Hamilton

/-!
# Plaquettes, the three planes and the Fano plane: counts (2026-11-16)

## Where this comes from

Tom, 2026-11-16: "a plaquette is the Myers–Perry black hole at d = 8? 7/2 which is 3.5 and the number of spin axes
is its holonomy", and "two plaquettes is the Fano plane".

The thesis has the cell as an extremal equal-spin eight-dimensional Myers–Perry hole
(`thesis_final/lean/Framework/Riemann/ExtremalityHalf.lean`, `mpSpinCount d = ⌊(d − 1)/2⌋`, so three rotation
planes at `d = 8`; `Framework/Substrate/SpinAxisTimeGeometry.lean`: the seven spatial directions are three rotation
planes and one leftover line, `7 = 1 + 2 + 2 + 2`), and the Fano plane as the projection of that cell along the
leftover (time) axis (`Framework/Substrate/FanoKerrProjection.lean`: 7 points, 3 points on a line, 21 incidences,
3 lines through the centre and 4 not). The thesis does not say that a plaquette is the cell. This file records what
of that reading is a count on the submission's lattice. The counts are proved; the identification is Tom's
proposal and is not a theorem here.

## What is here

**Three planes and one line** (the lattice of `YM/Slice/`, time axis `a`).

* `card_axis`, `card_flat`, `card_pair`: four axes; three transverse to the time axis; three pairs of transverse
  axes, the orientations of a spatial plaquette at a site of a slice.
* `mpSpinCount`, `mpSpinCount_eight`, **`card_pair_eq_spinCount`**, **`card_axis_eq`**, `spatial_split`: the number
  of spatial plaquette planes is the spin count of the eight-dimensional cell, `⌊7/2⌋ = 3`; the axes are those
  three and one more, the time axis, along which the holonomy (the temporal link, `Thread`) runs; and
  `7 = 1 + 2·3`.

**Two plaquettes.**

* `card_union_two_plaquettes`: two four-element sets with one common element have seven elements: two plaquettes
  glued along a link have seven links.

**The Fano plane on seven points** (`fanoLine i = {i, i+1, i+3}` in `Fin 7`).

* `fanoLine_card`, `lines_through`, `two_points_one_line`, `flags`: 3 points on each line, 3 lines through each
  point, exactly one line through two points, 21 incidences.
* `lines_through_centre`, `lines_off_centre`: 3 lines through the point `0` and 4 not.
* `mirror`: the involution exchanging the two other points of each line through `0` (pairs `{1,3}`, `{2,6}`,
  `{4,5}`); `mirror_line_through`: it fixes the three lines through `0`, so `7 = 1 + 2 + 2 + 2`.
* **`one_of_two_plaquettes_is_a_line`**: take the centre as the shared link and the three pairs as the
  corresponding links of the two plaquettes. A choice of one link from each pair and the complementary choice are
  the three own links of the two plaquettes. Exactly one of the two is a Fano line, for every choice.

**The doubling.**

* `code`: the index of each of the seven points as an imaginary octonion unit in the Cayley–Dickson doubling
  `𝕆 = ℍ ⊕ ℍℓ`, up to sign (the quaternion unit and whether it carries `ℓ`).
* **`line_iff_sum`**: three points are on a Fano line exactly when their indices add to zero: the lines are the
  products of units. `code_centre`, `code_mirror`: the shared link is `ℓ` and the mirror is multiplication by `ℓ`.
* **`quaternion_is_line`**, **`doubled_is_not_line`**, `doubled_product`: the three own links of the first
  plaquette are `i, j, k`, a line (a quaternion); those of the second are `iℓ, jℓ, kℓ`, not a line, and the product
  of two of them is back in the first plaquette.

## What the last statement says

With the shared link as the centre, the three lines through the centre pair the links of one plaquette with those of
the other, and that part is symmetric in the two plaquettes. The four other lines are not: of the two plaquettes,
exactly one has its three own links on a Fano line. So the seven links of two glued plaquettes carry a Fano plane
only together with a choice of which plaquette is the line: an orientation. In the doubling that choice is which
copy is `ℍ`: one plaquette is a quaternion (four links: the real unit and `i, j, k`; three planes and one line), two
glued plaquettes are an octonion with the shared link as `ℓ`, and the lattice form of the gluing is
`E₈ ⊃ D₄ ⊕ D₄` (`240 = 48 + 192`; not proved here).

## What is not here

* That the four links of a lattice plaquette are distinct and that two neighbouring plaquettes share exactly one
  link (true for side at least three; `YMGap/PlaquetteCount.lean` has the upper bounds 6 and 21, and `21` is also
  the number of incidences of the Fano plane).
* Any statement that the transfer kernel or the letter (`YMGap/LatticeLetter.lean`) sees the Fano structure.
-/

set_option autoImplicit false

namespace YangMills.PlaquetteCell

open YM YM.Lattice YM.Slice

/-! ### Three planes and one line -/

/-- The lattice has four axes. -/
theorem card_axis : Fintype.card Axis = 4 := by decide

/-- Three axes are transverse to the time axis. -/
theorem card_flat (a : Axis) : Fintype.card (Flat a) = 3 := by revert a; decide

/-- A spatial plaquette at a site of a slice has three orientations. -/
theorem card_pair (a : Axis) : Fintype.card (Pair a) = 3 := by revert a; decide

/-- The number of independent rotation planes of a Myers–Perry black hole in `d` dimensions (the thesis's
`Framework.Riemann.Extremality.mpSpinCount`). -/
def mpSpinCount (d : ℕ) : ℕ := (d - 1) / 2

/-- `⌊7/2⌋ = 3`. -/
theorem mpSpinCount_eight : mpSpinCount 8 = 3 := by decide

/-- **The spatial plaquette planes are as many as the rotation planes of the eight-dimensional cell.** -/
theorem card_pair_eq_spinCount (a : Axis) : Fintype.card (Pair a) = mpSpinCount 8 := by
  rw [card_pair, mpSpinCount_eight]

/-- **Three planes and one line**: the axes are the three transverse ones and the time axis, along which the
holonomy runs. -/
theorem card_axis_eq (a : Axis) : Fintype.card Axis = Fintype.card (Flat a) + 1 := by
  rw [card_axis, card_flat]

/-- The seven spatial directions of the eight-dimensional cell: one line and three planes. -/
theorem spatial_split : 8 - 1 = 1 + 2 * mpSpinCount 8 := by decide

/-! ### Two plaquettes glued along a link -/

/-- **Two plaquettes glued along a link have seven links.** -/
theorem card_union_two_plaquettes {α : Type*} [DecidableEq α] (A B : Finset α) (hA : A.card = 4)
    (hB : B.card = 4) (hAB : (A ∩ B).card = 1) : (A ∪ B).card = 7 := by
  have h := Finset.card_union_add_card_inter A B
  omega

/-! ### The Fano plane -/

/-- The lines of the Fano plane on `Fin 7`. -/
def fanoLine (i : Fin 7) : Finset (Fin 7) := {i, i + 1, i + 3}

theorem fanoLine_card : ∀ i, (fanoLine i).card = 3 := by decide

theorem lines_through : ∀ p : Fin 7, (Finset.univ.filter fun i => p ∈ fanoLine i).card = 3 := by decide

theorem two_points_one_line :
    ∀ p q : Fin 7, p ≠ q → (Finset.univ.filter fun i => p ∈ fanoLine i ∧ q ∈ fanoLine i).card = 1 := by
  decide

/-- The Fano plane has 21 incidences. -/
theorem flags : (Finset.univ.filter fun x : Fin 7 × Fin 7 => x.1 ∈ fanoLine x.2).card = 21 := by decide

theorem lines_through_centre : (Finset.univ.filter fun i => (0 : Fin 7) ∈ fanoLine i).card = 3 := by decide

theorem lines_off_centre : (Finset.univ.filter fun i => (0 : Fin 7) ∉ fanoLine i).card = 4 := by decide

/-- The involution that exchanges the two other points of each line through `0`. -/
def mirror : Fin 7 → Fin 7 := ![0, 3, 6, 1, 5, 4, 2]

theorem mirror_mirror : ∀ p, mirror (mirror p) = p := by decide

/-- The mirror fixes each line through the centre: `7 = 1 + 2 + 2 + 2`. -/
theorem mirror_line_through : ∀ i, (0 : Fin 7) ∈ fanoLine i → (fanoLine i).image mirror = fanoLine i := by
  decide

/-- The mirror of a line off the centre is not a line. -/
theorem mirror_not_line : ∀ i, (0 : Fin 7) ∉ fanoLine i → ∀ j, fanoLine j ≠ (fanoLine i).image mirror := by
  decide

/-- One link from each of the three pairs `{1,3}`, `{2,6}`, `{4,5}`. -/
def choice (x y z : Bool) : Finset (Fin 7) :=
  {if x then 1 else 3, if y then 2 else 6, if z then 4 else 5}

/-- The complementary choice is the mirror image. -/
theorem choice_not : ∀ x y z : Bool, choice (!x) (!y) (!z) = (choice x y z).image mirror := by decide

/-- **Of two plaquettes glued along a link, exactly one is a Fano line.** With the shared link as the centre and
the corresponding links of the two plaquettes as the three pairs, the three own links of one plaquette are
`choice x y z` and those of the other are `choice (!x) (!y) (!z)`. -/
theorem one_of_two_plaquettes_is_a_line : ∀ x y z : Bool,
    ((∃ i, fanoLine i = choice x y z) ∧ ¬ ∃ j, fanoLine j = choice (!x) (!y) (!z)) ∨
      ((¬ ∃ i, fanoLine i = choice x y z) ∧ ∃ j, fanoLine j = choice (!x) (!y) (!z)) := by
  decide

/-! ### The doubling: one plaquette is a quaternion, two are an octonion -/

/-- The index of an imaginary octonion unit in the Cayley–Dickson doubling `𝕆 = ℍ ⊕ ℍℓ`, up to sign: the first two
bits are the quaternion unit (`i = (1,0)`, `j = (0,1)`, `k = (1,1)`, and `(0,0)` for the real unit), the third bit
says whether it is multiplied by `ℓ`. Units multiply, up to sign, by adding indices.

  `0 ↦ ℓ`,  `1 ↦ i`,  `2 ↦ j`,  `4 ↦ k`,  `3 ↦ iℓ`,  `6 ↦ jℓ`,  `5 ↦ kℓ`. -/
def code : Fin 7 → Fin 2 × Fin 2 × Fin 2 :=
  ![(0, 0, 1), (1, 0, 0), (0, 1, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1), (0, 1, 1)]

theorem code_injective : ∀ p q, code p = code q → p = q := by decide

theorem code_ne_zero : ∀ p, code p ≠ 0 := by decide

/-- **The Fano lines are the products of units**: three points are on a line exactly when their indices add to
zero, that is when the product of two of the units is the third up to sign. -/
theorem line_iff_sum : ∀ p q r : Fin 7, p ≠ q → q ≠ r → p ≠ r →
    ((∃ i, fanoLine i = {p, q, r}) ↔ code p + code q + code r = 0) := by decide

/-- The centre, the shared link, is the doubling unit `ℓ`. -/
theorem code_centre : code 0 = (0, 0, 1) := by decide

/-- The mirror is multiplication by `ℓ`: it exchanges `e` and `eℓ`. -/
theorem code_mirror : ∀ p, p ≠ 0 → code (mirror p) = code p + (0, 0, 1) := by decide

/-- The units without `ℓ` are `i, j, k`: the three own links of the first plaquette. -/
theorem quaternion_units : ∀ p, (code p).2.2 = 0 ↔ p ∈ ({1, 2, 4} : Finset (Fin 7)) := by decide

/-- **The first plaquette is a quaternion**: `{i, j, k}` is a Fano line, closed under the product. -/
theorem quaternion_is_line : ∃ i, fanoLine i = {1, 2, 4} := by decide

/-- **The second plaquette is not**: `{iℓ, jℓ, kℓ}` is not a line; the product of two of them is in the first
plaquette. -/
theorem doubled_is_not_line : ¬ ∃ i, fanoLine i = {3, 5, 6} := by decide

/-- The product of two units of the second plaquette has no `ℓ`. -/
theorem doubled_product : ∀ p q, p ≠ 0 → q ≠ 0 → (code p).2.2 = 1 → (code q).2.2 = 1 →
    (code p + code q).2.2 = 0 := by decide

end YangMills.PlaquetteCell
