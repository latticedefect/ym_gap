import Mathlib
import YMGap.E8Block
import YMGap.HalfStepPairs

/-!
# The projected areas of a coarse plaquette: seven is two for each pair of planes and one more; a root gives eight (2026-11-17)

Tom, 2026-11-17, on the pair count for the other half-steps: "the projected area should give 8 in d8 e8 it should
be 2Xeach gauge field plus ergent time fwd and back".

The two sides `a = α e_μ`, `b = α e_ν` of a coarse plaquette of the half-step by `α` have a wedge `a ∧ b`; its
components are the areas of the projections of the plaquette on the coordinate planes. For the half-steps
counted in `YMGap/HalfStepPairs.lean` their absolute values add to the size of the smallest closed set. This file
records where those areas sit.

## Four dimensions: the three pairs of complementary planes

The six coordinate planes of `ℤ⁴` are three pairs of complementary planes: `(0,1), (2,3)`; `(0,2), (1,3)`;
`(0,3), (1,2)` (`dual`).

* **`seven_is_six_and_one`**: for `1 + i + j` (norm 3), in each of the six coarse planes, the projected area is
  `1` on every coordinate plane except one, where it is `2`; and that one is the plane of the coarse plaquette
  or its complement. **`seven_by_pairs`**: so each of the three pairs of complementary planes carries `2`, and
  the pair of the coarse plaquette carries one more: `7 = 2 · 3 + 1`.
* **`root_two_pairs`**, **`root_area`**: for `1 + i + j + k` (norm 4; a root of `D₄` in doubled coordinates), in
  each coarse plane, the projected area is `2` on four coordinate planes, which are two of the three pairs, and
  `0` on the third pair; the pair without area is never the pair of the coarse plaquette: `8 = (2 + 2) + (2 + 2)`.

## Eight dimensions: the octonion half-step by a root of `E₈`

On `ℤ⁸` with the octonion product of `YMGap/E8Block.lean`. `roots`: the 224 octonions with four entries `±1` on
one of fourteen sets of four axes (`supports`); in doubled coordinates these are the unit octavians that are not
`±eₖ` (rh-lean `connect_groups/Octavians.lean`, `Omega`; the list of supports is the one that file's closure
gives, by `scratch_closed_set/eight.py`). `kind α μ ν`: for the coarse plane `(μ, ν)`, the sum of the 28 projected
areas, the number of axes common to the two sides, the number of coordinate planes with area `2`, and with
area `1`.

* `roots_length`, `roots_norm`: 224 octonions, of norm `4`.
* **`root_kinds`**: in every one of the `224 · 28` cases the kind is one of three:
  `8` (the two sides have the same four axes; four planes of area `2`),
  `14` (two common axes; one plane of area `2`, twelve of area `1`),
  `16` (no common axis; sixteen planes of area `1`).
  **`kinds_occur`**: each occurs.
* By the script, not in Lean: `1152`, `3072` and `2048` cases; 96 roots have eight in twelve of the 28 planes and
  sixteen in the other sixteen, 128 roots have fourteen in twenty-four planes and sixteen in four.
* The check is arranged for the kernel (`forceList`, `mulZ`, `rootOK`, `rootOK_iff`), one lemma for each set of
  axes.

So for a root of `E₈` the projected area is eight exactly when the coarse plaquette lies in the four-dimensional
coordinate space of the two sides, and then it is four planes of area two, as for `1 + i + j + k` on `ℤ⁴`.

## What is not here

* **The split Tom states.** He reads the eight as two for each gauge field and time forwards and back,
  `2 · 3 + 2`. What is proved: for norm 3 the seven is `2 · 3 + 1` over the three pairs of complementary planes;
  for a root the eight is `2 + 2 + 2 + 2` on four planes that are two of the three pairs, the third pair having
  none. No statement here says which planes are gauge fields and which is time, and nothing in these counts
  singles one plane out. In four dimensions the three pairs of complementary planes are the natural three; in
  eight dimensions there are 28 planes and no complements, and the three are not identified.
* **The lattice.** These are projections on the coordinate planes of the cubic lattices `ℤ⁴` and `ℤ⁸`, with the
  half-step given by a quaternion or an octonion. The lattices `D₈` and `E₈` with their own links (their roots)
  and their own plaquettes are not set up; if "in d8 e8" means that, it is not what is counted here.
* **Closed sets in eight dimensions.** Only projected areas. The smallest closed set is not searched on `ℤ⁸`; on
  `ℤ⁴` for `1 + i + j + k` it is ten (script), not the eight of the projected areas.
* Norm 2 and norm 3 octonions (by the script: `2` or `4`; `7` or `9`) are not in Lean.
* The reading beside the thesis is Tom's.
-/

namespace YangMills.ProjectedAreas

open YangMills.HalfBlock YangMills.SpatialClosedSet YangMills.CoarseLoopPairs YangMills.HalfStepPairs
open YangMills.E8Block

/-! ### Four dimensions -/

/-- The complementary coordinate plane: `(0,1) ↔ (2,3)`, `(0,2) ↔ (1,3)`, `(0,3) ↔ (1,2)`. -/
def dual : Fin 6 → Fin 6
  | 0 => 5 | 1 => 4 | 2 => 3 | 3 => 2 | 4 => 1 | 5 => 0

/-- The projected area on the coordinate plane `c` of the coarse plaquette of the half-step by `α` in the
plane `k`. -/
def areaAt (α : Q4) (k c : Fin 6) : ℕ :=
  (wedge (mul α (e (plane k).1)) (mul α (e (plane k).2)) c).natAbs

set_option maxRecDepth 100000 in
/-- **For `1 + i + j`: one on every coordinate plane, and two on the plane of the coarse plaquette or on its
complement.** -/
theorem seven_is_six_and_one : ∀ k : Fin 6, ∃ c : Fin 6,
    (c = k ∨ c = dual k) ∧ areaAt α₃ k c = 2 ∧ ∀ c' : Fin 6, c' ≠ c → areaAt α₃ k c' = 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- **`7 = 2 · 3 + 1`**: each pair of complementary planes carries two, the pair of the coarse plaquette
three. -/
theorem seven_by_pairs : ∀ k c : Fin 6,
    areaAt α₃ k c + areaAt α₃ k (dual c) = if c = k ∨ c = dual k then 3 else 2 := by
  decide +kernel

/-- `1 + i + j + k`, of norm 4: twice a unit of the Hurwitz order, a root of `D₄` in doubled coordinates. -/
def α₄ : Q4 := (1, 1, 1, 1)

set_option maxRecDepth 100000 in
/-- **For `1 + i + j + k`: two on four coordinate planes, which are two pairs of complementary planes; none on
the third pair, which is not the pair of the coarse plaquette.** -/
theorem root_two_pairs : ∀ k : Fin 6, ∃ c : Fin 6,
    c ≠ k ∧ c ≠ dual k ∧ areaAt α₄ k c = 0 ∧ areaAt α₄ k (dual c) = 0
      ∧ ∀ c' : Fin 6, c' ≠ c → c' ≠ dual c → areaAt α₄ k c' = 2 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- **For `1 + i + j + k` the projected areas add to eight, on four planes**, in each coarse plane. -/
theorem root_area : ∀ k : Fin 6, areaOf α₄ k = 8 ∧ planesOf α₄ k = 4 := by
  decide +kernel

/-! ### Eight dimensions -/

/-- The coordinates of an octonion, in order. -/
def vec8 (x : Oct ℤ) : List ℤ := [x.x0, x.x1, x.x2, x.x3, x.x4, x.x5, x.x6, x.x7]

/-- The octonion with the given coordinates. -/
def ofFn8 (f : Fin 8 → ℤ) : Oct ℤ := ⟨f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7⟩

/-- The unit octonion `e_μ`. -/
def unit8 (μ : Fin 8) : Oct ℤ := ofFn8 fun i => if i = μ then 1 else 0

/-- The components `a_i b_j − a_j b_i`, `i < j`, of the wedge of two vectors. -/
def wedges : List ℤ → List ℤ → List ℤ
  | x :: a, y :: b => List.zipWith (fun aj bj => x * bj - aj * y) a b ++ wedges a b
  | _, _ => []

/-- The sum of the projected areas. -/
def area8 (a b : Oct ℤ) : ℕ := ((wedges (vec8 a) (vec8 b)).map Int.natAbs).sum

/-- The number of coordinate planes with projected area `n`. -/
def planes8 (a b : Oct ℤ) (n : ℕ) : ℕ :=
  ((wedges (vec8 a) (vec8 b)).filter fun c => c.natAbs == n).length

/-- The number of axes along which both vectors have a component. -/
def common8 (a b : Oct ℤ) : ℕ :=
  ((List.zipWith (fun x y => decide (x ≠ 0) && decide (y ≠ 0)) (vec8 a) (vec8 b)).filter id).length

/-- The fourteen sets of four axes that carry the unit octavians with four entries `±½` (rh-lean
`Octavians.lean`, `Omega`). -/
def supports : List (List (Fin 8)) :=
  [[0, 1, 2, 4], [0, 1, 3, 5], [0, 1, 6, 7], [0, 2, 3, 6], [0, 2, 5, 7], [0, 3, 4, 7], [0, 4, 5, 6],
    [1, 2, 3, 7], [1, 2, 5, 6], [1, 3, 4, 6], [1, 4, 5, 7], [2, 3, 4, 5], [2, 4, 6, 7], [3, 5, 6, 7]]

/-- `1` or `−1`. -/
def sgn (n : ℕ) : ℤ := if n % 2 = 0 then 1 else -1

/-- The octonion with entries `±1` on the four axes of `S`, the signs read off the binary digits of `n`. -/
def rootOf (S : List (Fin 8)) (n : ℕ) : Oct ℤ :=
  ofFn8 fun i =>
    if S.getD 0 0 = i then sgn n else if S.getD 1 0 = i then sgn (n / 2)
    else if S.getD 2 0 = i then sgn (n / 4) else if S.getD 3 0 = i then sgn (n / 8) else 0

/-- **The 224 roots**: the unit octavians other than `±eₖ`, in doubled coordinates. -/
def roots : List (Oct ℤ) := supports.flatMap fun S => (List.range 16).map (rootOf S)

/-- The sum of the projected areas, the number of common axes, the number of coordinate planes of area `2`
and of area `1`, for two vectors given by their coordinates. -/
def kindOn (a b : List ℤ) : ℕ × ℕ × ℕ × ℕ :=
  (((wedges a b).map Int.natAbs).sum,
    ((List.zipWith (fun x y => decide (x ≠ 0) && decide (y ≠ 0)) a b).filter id).length,
    ((wedges a b).filter fun c => c.natAbs == 2).length, ((wedges a b).filter fun c => c.natAbs == 1).length)

/-- The side `α e_μ` of a coarse plaquette of the half-step by `α`, by its coordinates. -/
def side (α : Oct ℤ) (μ : Fin 8) : List ℤ := vec8 (Oct.mul α (unit8 μ))

/-- **The kind of a coarse plaquette**: for the half-step by `α` and the coarse plane `(μ, ν)`, the sum of the 28
projected areas, the number of axes common to the two sides, the number of coordinate planes of area `2`, of
area `1`. -/
def kind (α : Oct ℤ) (μ ν : Fin 8) : ℕ × ℕ × ℕ × ℕ := kindOn (side α μ) (side α ν)

/-- The three kinds that occur for a root. -/
def kinds : List (ℕ × ℕ × ℕ × ℕ) := [(8, 4, 4, 0), (14, 2, 1, 12), (16, 0, 0, 16)]

/-- The 28 coarse planes `μ < ν`. -/
def planes28 : List (Fin 8 × Fin 8) :=
  (List.finRange 8).flatMap fun μ => ((List.finRange 8).filter fun ν => decide (μ < ν)).map fun ν => (μ, ν)

lemma mem_planes28 {μ ν : Fin 8} (h : μ < ν) : (μ, ν) ∈ planes28 := by
  simp [planes28, h]

/-! #### The computation, arranged for the kernel

The kernel substitutes arguments unevaluated and reduces them again at every use, so the coordinates of a root
and of a side are evaluated once (`forceList`) before they are used, and the product is written with the
arithmetic of `ℤ` itself (`mulZ`): through the ring structure of a general `R` every product costs the kernel
thousands of steps (the first version of this check took 28 GB and did not finish). -/

/-- `k n`, with `n` evaluated first. -/
def forceNat {β : Type} (n : ℕ) (k : ℕ → β) : β :=
  match n with
  | 0 => k 0
  | m + 1 => k (m + 1)

lemma forceNat_eq {β : Type} (n : ℕ) (k : ℕ → β) : forceNat n k = k n := by
  cases n <;> rfl

/-- `k a`, with `a` evaluated first. -/
def forceInt {β : Type} (a : ℤ) (k : ℤ → β) : β :=
  match a with
  | Int.ofNat n => forceNat n fun n' => k (Int.ofNat n')
  | Int.negSucc n => forceNat n fun n' => k (Int.negSucc n')

lemma forceInt_eq {β : Type} (a : ℤ) (k : ℤ → β) : forceInt a k = k a := by
  cases a <;> simp [forceInt, forceNat_eq]

/-- `k l`, with the entries of `l` evaluated first. -/
def forceList {β : Type} : List ℤ → (List ℤ → β) → β
  | [], k => k []
  | x :: l, k => forceInt x fun x' => forceList l fun l' => k (x' :: l')

lemma forceList_eq {β : Type} (l : List ℤ) (k : List ℤ → β) : forceList l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons x l ih => simp [forceList, forceInt_eq, ih]

/-- The octonion with the coordinates of a list. -/
def ofList8 (l : List ℤ) : Oct ℤ :=
  ⟨l.getD 0 0, l.getD 1 0, l.getD 2 0, l.getD 3 0, l.getD 4 0, l.getD 5 0, l.getD 6 0, l.getD 7 0⟩

/-- The octonion product on integer coordinates, written with the arithmetic of `ℤ`. It is `Oct.mul`. -/
def mulZ (x y : Oct ℤ) : Oct ℤ :=
  ⟨x.x0 * y.x0 - x.x1 * y.x1 - x.x2 * y.x2 - x.x3 * y.x3 - x.x4 * y.x4 - x.x5 * y.x5 - x.x6 * y.x6
      - x.x7 * y.x7,
    x.x0 * y.x1 + y.x0 * x.x1
      + (x.x2 * y.x3 - x.x3 * y.x2 + x.x4 * y.x5 - x.x5 * y.x4 - x.x6 * y.x7 + x.x7 * y.x6),
    x.x0 * y.x2 + y.x0 * x.x2
      + (- x.x1 * y.x3 + x.x3 * y.x1 + x.x4 * y.x6 - x.x6 * y.x4 + x.x5 * y.x7 - x.x7 * y.x5),
    x.x0 * y.x3 + y.x0 * x.x3
      + (x.x1 * y.x2 - x.x2 * y.x1 + x.x4 * y.x7 - x.x7 * y.x4 - x.x5 * y.x6 + x.x6 * y.x5),
    x.x0 * y.x4 + y.x0 * x.x4
      + (- x.x1 * y.x5 + x.x5 * y.x1 - x.x2 * y.x6 + x.x6 * y.x2 - x.x3 * y.x7 + x.x7 * y.x3),
    x.x0 * y.x5 + y.x0 * x.x5
      + (x.x1 * y.x4 - x.x4 * y.x1 - x.x2 * y.x7 + x.x7 * y.x2 + x.x3 * y.x6 - x.x6 * y.x3),
    x.x0 * y.x6 + y.x0 * x.x6
      + (x.x1 * y.x7 - x.x7 * y.x1 + x.x2 * y.x4 - x.x4 * y.x2 - x.x3 * y.x5 + x.x5 * y.x3),
    x.x0 * y.x7 + y.x0 * x.x7
      + (- x.x1 * y.x6 + x.x6 * y.x1 + x.x2 * y.x5 - x.x5 * y.x2 + x.x3 * y.x4 - x.x4 * y.x3)⟩

theorem mulZ_eq (x y : Oct ℤ) : mulZ x y = Oct.mul x y := rfl

/-- The side, from the coordinates of the root. -/
def sideZ (αl : List ℤ) (μ : Fin 8) : List ℤ := vec8 (mulZ (ofList8 αl) (unit8 μ))

lemma sideZ_vec8 (α : Oct ℤ) (μ : Fin 8) : sideZ (vec8 α) μ = side α μ := rfl

/-- The check for one root: in every coarse plane the kind is one of the three. -/
def rootOK (α : Oct ℤ) : Bool :=
  forceList (vec8 α) fun αl => planes28.all fun p =>
    forceList (sideZ αl p.1) fun a => forceList (sideZ αl p.2) fun b => decide (kindOn a b ∈ kinds)

lemma rootOK_iff (α : Oct ℤ) : rootOK α = true ↔ ∀ p ∈ planes28, kind α p.1 p.2 ∈ kinds := by
  unfold rootOK
  simp only [forceList_eq, List.all_eq_true, decide_eq_true_eq, sideZ_vec8]
  rfl

/-! #### The fourteen sets of axes, one at a time -/

set_option maxRecDepth 1000000 in
lemma ok_0 : ∀ n ∈ List.range 16, rootOK (rootOf [0, 1, 2, 4] n) = true := by decide +kernel
set_option maxRecDepth 1000000 in
lemma ok_1 : ∀ n ∈ List.range 16, rootOK (rootOf [0, 1, 3, 5] n) = true := by decide +kernel
set_option maxRecDepth 1000000 in
lemma ok_2 : ∀ n ∈ List.range 16, rootOK (rootOf [0, 1, 6, 7] n) = true := by decide +kernel
set_option maxRecDepth 1000000 in
lemma ok_3 : ∀ n ∈ List.range 16, rootOK (rootOf [0, 2, 3, 6] n) = true := by decide +kernel
set_option maxRecDepth 1000000 in
lemma ok_4 : ∀ n ∈ List.range 16, rootOK (rootOf [0, 2, 5, 7] n) = true := by decide +kernel
set_option maxRecDepth 1000000 in
lemma ok_5 : ∀ n ∈ List.range 16, rootOK (rootOf [0, 3, 4, 7] n) = true := by decide +kernel
set_option maxRecDepth 1000000 in
lemma ok_6 : ∀ n ∈ List.range 16, rootOK (rootOf [0, 4, 5, 6] n) = true := by decide +kernel
set_option maxRecDepth 1000000 in
lemma ok_7 : ∀ n ∈ List.range 16, rootOK (rootOf [1, 2, 3, 7] n) = true := by decide +kernel
set_option maxRecDepth 1000000 in
lemma ok_8 : ∀ n ∈ List.range 16, rootOK (rootOf [1, 2, 5, 6] n) = true := by decide +kernel
set_option maxRecDepth 1000000 in
lemma ok_9 : ∀ n ∈ List.range 16, rootOK (rootOf [1, 3, 4, 6] n) = true := by decide +kernel
set_option maxRecDepth 1000000 in
lemma ok_10 : ∀ n ∈ List.range 16, rootOK (rootOf [1, 4, 5, 7] n) = true := by decide +kernel
set_option maxRecDepth 1000000 in
lemma ok_11 : ∀ n ∈ List.range 16, rootOK (rootOf [2, 3, 4, 5] n) = true := by decide +kernel
set_option maxRecDepth 1000000 in
lemma ok_12 : ∀ n ∈ List.range 16, rootOK (rootOf [2, 4, 6, 7] n) = true := by decide +kernel
set_option maxRecDepth 1000000 in
lemma ok_13 : ∀ n ∈ List.range 16, rootOK (rootOf [3, 5, 6, 7] n) = true := by decide +kernel

/-- Every root passes the check. -/
lemma root_ok : ∀ S ∈ supports, ∀ n ∈ List.range 16, rootOK (rootOf S n) = true := by
  intro S hS
  simp only [supports, List.mem_cons, List.not_mem_nil, or_false] at hS
  rcases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [ok_0, ok_1, ok_2, ok_3, ok_4, ok_5, ok_6, ok_7, ok_8, ok_9, ok_10, ok_11, ok_12, ok_13]

/-- **A root of `E₈`, every coarse plane: the projected areas add to eight on four planes of area two when the
two sides have the same four axes; to fourteen (one plane of area two, twelve of area one) when they have two
in common; to sixteen (sixteen planes of area one) when they have none.** -/
theorem root_kinds : ∀ α ∈ roots, ∀ μ ν : Fin 8, μ < ν → kind α μ ν ∈ kinds := by
  intro α hα μ ν h
  obtain ⟨S, hS, hα'⟩ := List.mem_flatMap.mp hα
  obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hα'
  exact (rootOK_iff _).mp (root_ok S hS n hn) (μ, ν) (mem_planes28 h)

lemma kind_eq (α : Oct ℤ) (μ ν : Fin 8) :
    kind α μ ν = kindOn (sideZ (vec8 α) μ) (sideZ (vec8 α) ν) := rfl

set_option maxRecDepth 1000000 in
/-- **Each of the three kinds occurs.** -/
theorem kinds_occur :
    kind (rootOf [2, 3, 4, 5] 14) 0 1 = (8, 4, 4, 0) ∧ kind (rootOf [3, 5, 6, 7] 14) 0 1 = (14, 2, 1, 12)
      ∧ kind (rootOf [3, 5, 6, 7] 14) 0 7 = (16, 0, 0, 16) := by
  rw [kind_eq, kind_eq, kind_eq]
  decide +kernel

/-- The norm on integer coordinates, written with the arithmetic of `ℤ`. -/
def normZ (x : Oct ℤ) : ℤ :=
  x.x0 * x.x0 + x.x1 * x.x1 + x.x2 * x.x2 + x.x3 * x.x3 + x.x4 * x.x4 + x.x5 * x.x5 + x.x6 * x.x6
    + x.x7 * x.x7

theorem normZ_eq (x : Oct ℤ) : normZ x = Oct.normSq x := by
  simp only [normZ, Oct.normSq]
  ring

set_option maxRecDepth 1000000 in
lemma roots_normZ : ∀ α ∈ roots, normZ α = 4 := by
  decide +kernel

/-- **The roots have norm `4`.** -/
theorem roots_norm : ∀ α ∈ roots, Oct.normSq α = 4 := fun α h => by
  rw [← normZ_eq]
  exact roots_normZ α h

set_option maxRecDepth 100000 in
/-- There are 224 of them. -/
theorem roots_length : roots.length = 224 := by
  decide +kernel

end YangMills.ProjectedAreas
