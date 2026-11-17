import Mathlib
import YMGap.CoarseLoopPairs

/-!
# The pair count for other half-steps: norm 2 and norm 5 beside norm 3 (2026-11-17)

Tom, 2026-11-17, to "Run the same pair count for other half-steps (norm 2, norm 5)?": "Yes, count them".

`YMGap/CoarseLoopPairs.lean` counts, for the half-step by `1 + i + j` (norm 3): twelve steps in the loop of a
coarse plaquette, `144` ordered pairs, seven of them the plaquettes of a smallest closed set, in each of the six
planes. This file does the same count for `1 + i` (norm 2) and `2 + i` (norm 5), with the loop reduced by a
function instead of by hand.

## Reducing a loop

* `cancel`: a step followed by the same link backwards is taken out. **`hol_cancel`**: the holonomy is the same.
* `trim`: a word that leaves and returns by the same link loses both ends. **`hol_trim_class`**: a function
  invariant under conjugation has the same value.
* `reduce`, **`hol_reduce_class`**; `stepsOf α k` (the staircase loop of the coarse plaquette of the half-step by
  `α` at the origin, in the plane `k`), `loopOf α k` (reduced), **`hol_loopOf`**.
* **`loopOf_three`**: for `1 + i + j` the reduced loop is `SpatialClosedSet.coarseLoop`, in each plane.

## The count

`pairFaceOf α L k i j`: the plaquette spanned by the step `i` of the first side and the step `j` of the second
side (sides of `L` steps), if they are along different axes. `surfaceOf`: those plaquettes. `Counted`: the steps
are `4 L`, so many pairs are parallel, the plaquettes of the others are different, so many, and closed on the
reduced loop; the six projected areas add to so much and so many are not zero. `SearchedTo`: the kernel's search
of `SpatialClosedSet.noClosed` finds no smaller closed set. **`smallest_of`**: together, the plaquettes of the
pairs are a smallest closed set.

| half-step | norm | steps | pairs | parallel, by plane | smallest closed set, by plane | planes with area |
|---|---|---|---|---|---|---|
| `1 + i` | 2 | 8 | 64 | 2, 0, 0, 0, 0, 2 | 2, 4, 4, 4, 4, 2 | 1, 4, 4, 4, 4, 1 |
| `1 + i + j` | 3 | 12 | 144 | 2 in each | 7 in each | 6 in each |
| `2 + i` | 5 | 12 | 144 | 4, 0, 0, 0, 0, 4 | 5, 9, 9, 9, 9, 5 | 1, 4, 4, 4, 4, 1 |

* **`counted_two`**, **`smallest_two`**: norm 2. **`counted_five`**, **`smallest_five`**: norm 5.
  **`smallest_three`**: norm 3, from `SpatialClosedSet` and `loopOf_three`.
* In every row the smallest closed set is the number of pairs (step of one side, step of the next) that are not
  parallel, and it is the sum of the six projected areas.

So among these three, `1 + i + j` is the only one with the same number in every plane, and the only one whose
coarse plaquette has all six projections. `2 + i` also has twelve steps and `144` pairs, and gives `144 − 5` and
`144 − 9`.

## What is not here

* **Every quaternion of each norm.** One half-step of each norm is in Lean. That all 12 of norm 2, all 16 of norm
  3 and all 24 of norm 5 (up to sign) give the same numbers is the script's
  (`scratch_closed_set/halfsteps.py` and the receipt), not Lean's.
* **Norms 4, 6, 7.** By the script: `1 + i + j + k` has 16 steps and ten in every plane (projected areas eight,
  and the plaquettes of the pairs are not always closed); `2` has 8 steps and four; for norms 6 and 7 the search
  stops above ten. None of it is in Lean.
* **Why.** No general theorem says the smallest closed set is the number of non-parallel pairs or the sum of the
  projected areas; it holds in each case counted and fails for `1 + i + j + k`.
* The staircase is one choice of path for a coarse link; other paths give other loops.
* The reading beside the thesis (`144 − 7 = 137`) is Tom's, as in `CoarseLoopPairs.lean`.
-/

namespace YangMills.HalfStepPairs

open YM
open YangMills.HalfBlock YangMills.WordHolonomy YangMills.WordHalfStep YangMills.SpatialClosedSet
open YangMills.CoarseLoopPairs

/-! ### Reducing a loop -/

section reduce

variable (G : Gauge) {ι : Type*} [DecidableEq ι]

/-- Take out every step followed by the same link backwards. -/
def cancel : List (ι × Bool) → List (ι × Bool)
  | [] => []
  | p :: γ =>
    match cancel γ with
    | [] => [p]
    | q :: γ' => if q = (p.1, !p.2) then γ' else p :: q :: γ'

/-- **Cancelling does not change the holonomy.** -/
theorem hol_cancel (γ : List (ι × Bool)) (X : ι → G.El) : hol G (cancel γ) X = hol G γ X := by
  induction γ with
  | nil => rfl
  | cons p γ ih =>
    have key : ∀ δ : List (ι × Bool),
        hol G (match δ with
          | [] => [p]
          | q :: γ' => if q = (p.1, !p.2) then γ' else p :: q :: γ') X = val G X p * hol G δ X := by
      intro δ
      cases δ with
      | nil => rw [hol_singleton, hol_nil, mul_one]
      | cons q γ' =>
        by_cases hq : q = (p.1, !p.2)
        · simp only [hq, if_true]
          rw [hol_cons, val_flip, ← mul_assoc, mul_inv_cancel, one_mul]
        · simp only [hq, if_false]
          rw [hol_cons]
    rw [hol_cons, ← ih]
    exact key (cancel γ)

/-- Take off both ends of a word that leaves and returns by the same link, at most `n` times. -/
def trim : ℕ → List (ι × Bool) → List (ι × Bool)
  | 0, γ => γ
  | _ + 1, [] => []
  | n + 1, p :: rest =>
    match rest.getLast? with
    | none => p :: rest
    | some q => if q = (p.1, !p.2) then trim n rest.dropLast else p :: rest

/-- **A function invariant under conjugation does not see the trimming.** -/
theorem hol_trim_class {φ : G.El → ℝ} (hcl : ∀ a y : G.El, φ (a * y * a⁻¹) = φ y) :
    ∀ (n : ℕ) (γ : List (ι × Bool)) (X : ι → G.El), φ (hol G (trim n γ) X) = φ (hol G γ X) := by
  intro n
  induction n with
  | zero => intro γ X; rfl
  | succ n ih =>
    intro γ X
    cases γ with
    | nil => rfl
    | cons p rest =>
      cases hl : rest.getLast? with
      | none => simp only [trim, hl]
      | some q =>
        by_cases hq : q = (p.1, !p.2)
        · simp only [trim, hl, hq, if_true]
          rw [ih]
          have hrest : rest = rest.dropLast ++ [(p.1, !p.2)] := by
            rw [← hq]
            exact (List.dropLast_append_getLast? q (Option.mem_def.mpr hl)).symm
          have h := hol_ends_class G hcl rest.dropLast ((p.1, !p.2) : ι × Bool) X
          simp only [Bool.not_not] at h
          rw [← h]
          congr 2
          rw [List.cons_append, ← hrest]
        · simp only [trim, hl, hq, if_false]

/-- A loop reduced: immediate reversals cancelled, then the ends. -/
def reduce (γ : List (ι × Bool)) : List (ι × Bool) := trim γ.length (cancel γ)

/-- **A function invariant under conjugation has the same value on a loop and on the reduced loop.** -/
theorem hol_reduce_class {φ : G.El → ℝ} (hcl : ∀ a y : G.El, φ (a * y * a⁻¹) = φ y)
    (γ : List (ι × Bool)) (X : ι → G.El) : φ (hol G (reduce γ) X) = φ (hol G γ X) := by
  unfold reduce
  rw [hol_trim_class G hcl, hol_cancel]

end reduce

/-! ### The loop of a coarse plaquette of the half-step by `α` -/

/-- The staircase loop of the coarse plaquette of the half-step by `α` at the origin, in the plane `k`. -/
def stepsOf (α : Q4) (k : Fin 6) : List (Link × Bool) :=
  fineWord (quatWord α) (WordHalfStep.plaquette 0 (plane k).1 (plane k).2)

/-- The same loop, reduced. -/
def loopOf (α : Q4) (k : Fin 6) : List (Link × Bool) := reduce (stepsOf α k)

/-- A function invariant under conjugation has the same value on the staircase loop and on the reduced one. -/
theorem hol_loopOf (G : Gauge) {φ : G.El → ℝ} (hcl : ∀ a y : G.El, φ (a * y * a⁻¹) = φ y) (α : Q4)
    (k : Fin 6) (U : Link → G.El) : φ (hol G (stepsOf α k) U) = φ (hol G (loopOf α k) U) :=
  (hol_reduce_class G hcl (stepsOf α k) U).symm

set_option maxRecDepth 100000 in
/-- **For `1 + i + j` the reduced loop is the `coarseLoop` of `SpatialClosedSet.lean`**, in each plane. -/
theorem loopOf_three (k : Fin 6) : loopOf α₃ k = coarseLoop k := by
  fin_cases k <;> decide +kernel

/-! ### The count -/

/-- The step at the position `i` of the staircase loop. -/
def stepAt (α : Q4) (k : Fin 6) (i : ℕ) : Link × Bool := (stepsOf α k).getD i ((0, 0), false)

/-- **The plaquette of a pair of steps**: the step `i` of the first side and the step `j` of the second side
(sides of `L` steps), if they are along different axes. -/
def pairFaceOf (α : Q4) (L : ℕ) (k : Fin 6) (i j : ℕ) : Option Face :=
  (planeOf (stepAt α k i).1.2 (stepAt α k (L + j)).1.2).map fun c =>
    ((stepAt α k i).1.1 + (stepAt α k (L + j)).1.1 - mul α (e (plane k).1), c)

/-- The plaquettes of the pairs (step of the first side, step of the second side). -/
def surfaceOf (α : Q4) (L : ℕ) (k : Fin 6) : List Face :=
  (List.range L).flatMap fun i => (List.range L).filterMap fun j => pairFaceOf α L k i j

/-- The number of pairs (step of the first side, step of the second side) along a common axis. -/
def parallelOf (α : Q4) (L : ℕ) (k : Fin 6) : ℕ :=
  ((List.range L).flatMap fun i => (List.range L).filter fun j =>
    decide ((stepAt α k i).1.2 = (stepAt α k (L + j)).1.2)).length

/-- The sum of the six projected areas of the coarse plaquette. -/
def areaOf (α : Q4) (k : Fin 6) : ℕ :=
  ∑ c : Fin 6, (wedge (mul α (e (plane k).1)) (mul α (e (plane k).2)) c).natAbs

/-- The number of coordinate planes on which the coarse plaquette has a projection. -/
def planesOf (α : Q4) (k : Fin 6) : ℕ :=
  (Finset.univ.filter fun c : Fin 6 => wedge (mul α (e (plane k).1)) (mul α (e (plane k).2)) c ≠ 0).card

/-- **What is counted** for the half-step by `α` in the plane `k`, with sides of `L` steps: the loop has `4 L`
steps; `par` pairs are parallel; the plaquettes of the others are different, `m` in number, and closed on the
reduced loop; the projected areas add to `area`, and `planes` of them are not zero. -/
def Counted (α : Q4) (L : ℕ) (k : Fin 6) (m par area planes : ℕ) : Prop :=
  (stepsOf α k).length = 4 * L ∧ parallelOf α L k = par ∧ (surfaceOf α L k).Nodup
    ∧ (surfaceOf α L k).length = m ∧ isClosed ((loopOf α k).map Prod.fst) (surfaceOf α L k) = true
    ∧ areaOf α k = area ∧ planesOf α k = planes

instance (α : Q4) (L : ℕ) (k : Fin 6) (m par area planes : ℕ) :
    Decidable (Counted α L k m par area planes) := by
  unfold Counted
  infer_instance

/-- **What the search establishes**: the reduced loop uses every link once, a plaquette has at most `cap` of its
links, and no closed set has `n` plaquettes or fewer. -/
def SearchedTo (α : Q4) (k : Fin 6) (cap n : ℕ) : Prop :=
  ((loopOf α k).map Prod.fst).Nodup ∧ capOK ((loopOf α k).map Prod.fst) cap = true
    ∧ noClosed ((loopOf α k).map Prod.fst) cap n [] = true

instance (α : Q4) (k : Fin 6) (cap n : ℕ) : Decidable (SearchedTo α k cap n) := by
  unfold SearchedTo
  infer_instance

/-- **Counted and searched: the plaquettes of the pairs are a smallest closed set.** -/
theorem smallest_of {α : Q4} {L : ℕ} {k : Fin 6} {m par area planes cap n : ℕ}
    (hc : Counted α L k m par area planes) (hs : SearchedTo α k cap n) (hm : m = n + 1) :
    (∃ C : Finset Face, C.card = m ∧ ClosedOn faceWord (loopOf α k) C)
      ∧ ∀ C : Finset Face, ClosedOn faceWord (loopOf α k) C → m ≤ C.card := by
  obtain ⟨_, _, hnd, hlen, hcl, _, _⟩ := hc
  obtain ⟨hA, hcap, hno⟩ := hs
  refine ⟨⟨(surfaceOf α L k).toFinset, ?_, closedOn_of_isClosed hcl⟩, fun C hC => ?_⟩
  · rw [List.toFinset_card_of_nodup hnd, hlen]
  · have h := noClosed_sound hA hcap n [] hno List.nodup_nil C (by simp) hC.1 hC.2
    rw [List.length_nil] at h
    omega

/-! ### Norm 2: `1 + i` -/

/-- `1 + i`, of norm 2. -/
def α₂ : Q4 := (1, 1, 0, 0)

/-- The smallest closed set for `1 + i`, plane by plane. -/
def size₂ : Fin 6 → ℕ
  | 0 => 2 | 5 => 2 | _ => 4

/-- The number of parallel pairs for `1 + i`. -/
def par₂ : Fin 6 → ℕ
  | 0 => 2 | 5 => 2 | _ => 0

/-- The number of coordinate planes with a projection, for `1 + i` and for `2 + i`. -/
def planes₂ : Fin 6 → ℕ
  | 0 => 1 | 5 => 1 | _ => 4

set_option maxRecDepth 100000 in
/-- **Norm 2**: eight steps, `64` pairs; two or no parallel pairs; two or four plaquettes, closed on the loop;
the projected areas add to the same number. -/
theorem counted_two : ∀ k : Fin 6, Counted α₂ 2 k (size₂ k) (par₂ k) (size₂ k) (planes₂ k) := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma searched_two : ∀ k : Fin 6, SearchedTo α₂ k 3 (size₂ k - 1) := by
  decide +kernel

/-- **For `1 + i` the smallest closed set has two plaquettes in the planes `(0, 1)` and `(2, 3)` and four in the
others**, and it is the set of plaquettes of the pairs. -/
theorem smallest_two (k : Fin 6) :
    (∃ C : Finset Face, C.card = size₂ k ∧ ClosedOn faceWord (loopOf α₂ k) C)
      ∧ ∀ C : Finset Face, ClosedOn faceWord (loopOf α₂ k) C → size₂ k ≤ C.card :=
  smallest_of (counted_two k) (searched_two k) (by fin_cases k <;> rfl)

/-! ### Norm 5: `2 + i` -/

/-- `2 + i`, of norm 5. -/
def α₅ : Q4 := (2, 1, 0, 0)

/-- The smallest closed set for `2 + i`, plane by plane. -/
def size₅ : Fin 6 → ℕ
  | 0 => 5 | 5 => 5 | _ => 9

/-- The number of parallel pairs for `2 + i`. -/
def par₅ : Fin 6 → ℕ
  | 0 => 4 | 5 => 4 | _ => 0

/-- The cap of the search for `2 + i`. -/
def cap₅ : Fin 6 → ℕ
  | 0 => 3 | 5 => 3 | _ => 2

set_option maxRecDepth 100000 in
/-- **Norm 5**: twelve steps, `144` pairs; four or no parallel pairs; five or nine plaquettes, closed on the
loop; the projected areas add to the same number. -/
theorem counted_five : ∀ k : Fin 6, Counted α₅ 3 k (size₅ k) (par₅ k) (size₅ k) (planes₂ k) := by
  decide +kernel

set_option maxRecDepth 1000000 in
lemma searched_five_0 : SearchedTo α₅ 0 (cap₅ 0) (size₅ 0 - 1) := by decide +kernel
set_option maxRecDepth 1000000 in
lemma searched_five_1 : SearchedTo α₅ 1 (cap₅ 1) (size₅ 1 - 1) := by decide +kernel
set_option maxRecDepth 1000000 in
lemma searched_five_2 : SearchedTo α₅ 2 (cap₅ 2) (size₅ 2 - 1) := by decide +kernel
set_option maxRecDepth 1000000 in
lemma searched_five_3 : SearchedTo α₅ 3 (cap₅ 3) (size₅ 3 - 1) := by decide +kernel
set_option maxRecDepth 1000000 in
lemma searched_five_4 : SearchedTo α₅ 4 (cap₅ 4) (size₅ 4 - 1) := by decide +kernel
set_option maxRecDepth 1000000 in
lemma searched_five_5 : SearchedTo α₅ 5 (cap₅ 5) (size₅ 5 - 1) := by decide +kernel

lemma searched_five (k : Fin 6) : SearchedTo α₅ k (cap₅ k) (size₅ k - 1) := by
  fin_cases k
  · exact searched_five_0
  · exact searched_five_1
  · exact searched_five_2
  · exact searched_five_3
  · exact searched_five_4
  · exact searched_five_5

/-- **For `2 + i` the smallest closed set has five plaquettes in the planes `(0, 1)` and `(2, 3)` and nine in the
others**, and it is the set of plaquettes of the pairs. Twelve steps and `144` pairs, as for `1 + i + j`, and not
seven. -/
theorem smallest_five (k : Fin 6) :
    (∃ C : Finset Face, C.card = size₅ k ∧ ClosedOn faceWord (loopOf α₅ k) C)
      ∧ ∀ C : Finset Face, ClosedOn faceWord (loopOf α₅ k) C → size₅ k ≤ C.card :=
  smallest_of (counted_five k) (searched_five k) (by fin_cases k <;> rfl)

/-! ### Norm 3, in the same form -/

set_option maxRecDepth 100000 in
/-- **Norm 3**: twelve steps, `144` pairs; two parallel pairs; seven plaquettes, closed on the loop; the
projected areas add to seven; all six are there. -/
theorem counted_three : ∀ k : Fin 6, Counted α₃ 3 k 7 2 7 6 := by
  decide +kernel

/-- **For `1 + i + j` the smallest closed set has seven plaquettes in every plane** (`SpatialClosedSet.lean`),
on the loop reduced by `reduce`. -/
theorem smallest_three (k : Fin 6) :
    (∃ C : Finset Face, C.card = 7 ∧ ClosedOn faceWord (loopOf α₃ k) C)
      ∧ ∀ C : Finset Face, ClosedOn faceWord (loopOf α₃ k) C → 7 ≤ C.card := by
  rw [loopOf_three k]
  exact ⟨exists_closed_seven k, seven_le_card k⟩

end YangMills.HalfStepPairs
