import Mathlib
import YMGap.E8Names

/-!
# The plaquettes of a lattice and its theta series, rung by rung (2026-11-23)

Tom, 2026-11-23: "we know how many plaquettes are within e8"; "prove it in lean for all levels and you'll find it
you're avoiding it but it ties out".

## Where it stood

`scratch_glueball/lab.out` and `rungs.out` counted, at a vertex of each lattice with minimal norm `m`, the
triangles (pairs of minimal vectors with `r·s = m/2`; the third side `r − s` is minimal) and the squares (pairs with
`r·s = 0`), and set them against the theta series. On `ℤ²`, `D₄` and `E₈` the triangles are the whole shell of norm
`3m` and every diagonal carries the same number of squares (1, 3, 7: the imaginary units of `ℂ`, `ℍ`, `𝕆`). On
`E₈ ⊕ E₈` (rung 16) and the Leech lattice (rung 24) the triangles fill only a small part of the shell. The record did
not set up the plaquettes of `E₈` (`ProjectedAreas`, "What is not here").

## What is here

**1. Every rung** (any additive group with a symmetric biadditive integer form `B`, a set `R` of minimal vectors of
norm `m > 0`, and the gap `2 B x y ≤ m` for distinct `x, y ∈ R`: true on every rung of the ladder).
* **`triangle_unique`**: a triangle at a vertex is determined by the sum of its two edges: `r + s = r' + s'` with
  `r, s, r' ∈ R` and `2B r' s' = m` forces `{r', s'} = {r, s}`. So the triangles at a vertex inject into the vectors
  `r + s`, **`triangle_norm`**: of norm `3m`.
* **`square_partner`**: a square `(r', s')` on the diagonal `r + s` of the square `(r, s)` has `r' = r`, `r' = s`, or
  `r'` a common neighbour of `r` and `s` (`2B r' r = 2B r' s = m`); **`square_from_neighbour`**: a common
  neighbour `t` gives `t ⊥ r + s − t`. So the squares on a diagonal are counted by the common neighbours.
* **`sum_misses`** (the orthogonal sum, rung 16): for `R ⊆ R₁ × 0 ∪ 0 × R₂` in a product with the sum of the forms,
  no triangle side has both components nonzero; **`sum_misses_shell`**: so a vector `(r₁, r₂ + s₂)` with `r₂ ⊥ s₂`,
  of norm `3m`, is not a triangle side, and the triangles do not fill the shell of norm `3m`.

**2. The rungs, by the kernel** (`decide +kernel`).
* `ℤ²` (`m = 1`): no triangles (`2B = 1` has no integer solution), no vector of norm 3 (`z2_no_norm_three`), and
  each of the four diagonals `(±1, ±1)` carries one square (`z2_squares`).
* `D₄` (`m = 2`, 24 roots): the inner products of a root with the 24 are `2, 1, 0, −1, −2` with multiplicities
  `1, 8, 6, 8, 1` at every root (`d4_dist`); the gap (`d4_gap`); 96 triangles at a vertex (`d4_triangles`), and
  **`d4_fill`**: their sums are exactly the 96 vectors of norm 6 of `D₄`, enumerated from a box; the 24 diagonals are
  exactly the vectors of norm 4, and every orthogonal pair has 4 common neighbours (`d4_cn`), so 3 squares on every
  diagonal.
* `E₈` (`m = 2` in the record's doubled coordinates, norm 8; `E8Names.rows`): the inner products at every root
  (`e8_dist`), the gap (`e8_gap`), 6720 triangles at a vertex (`e8_triangles`) and 15120 squares (`e8_squares`);
  `e8_triangles_sigma`: `6720 = 240 σ₃(3)` and `2160 = 240 σ₃(2)`, the coefficients of `θ_{E₈} = E₄`.

## What is not here

* That the shell of norm 6 of `E₈` has `240 σ₃(3)` vectors: the theta series `θ_{E₈} = E₄` is classical and not in
  Mathlib. With it, `triangle_unique` and `e8_triangles` make the triangles at a vertex the whole shell.
* The 12 common neighbours of every orthogonal pair of `E₈`, and so 7 squares on every diagonal: `E8Squares`, which
  checks them one root at a time (one declaration for all 30240 pairs exceeds the kernel's memory).
* Any statement about a mass, a coupling or their transfer operator: this is the lattice, not the field on it.
-/

set_option autoImplicit false

namespace YangMills.LatticePlaquettes

/-! ## 1. Every rung -/

section general

variable {M : Type*} [AddCommGroup M] (B : M → M → ℤ)
  (hadd : ∀ x y z, B x (y + z) = B x y + B x z) (hsym : ∀ x y, B x y = B y x)
  (R : Set M) (m : ℤ) (hm : 0 < m) (hnorm : ∀ x ∈ R, B x x = m)
  (hgap : ∀ x ∈ R, ∀ y ∈ R, x ≠ y → 2 * B x y ≤ m)

include hadd hsym in
lemma add_left (x y z : M) : B (x + y) z = B x z + B y z := by
  rw [hsym, hadd, hsym z x, hsym z y]

include hadd hm hnorm hgap in
/-- **A triangle is determined by the sum of its two edges at the vertex.** -/
theorem triangle_unique {r s r' s' : M} (hr : r ∈ R) (hs : s ∈ R) (hr' : r' ∈ R)
    (h2 : 2 * B r' s' = m) (heq : r + s = r' + s') :
    (r' = r ∧ s' = s) ∨ (r' = s ∧ s' = r) := by
  have key : 2 * B r' r + 2 * B r' s = 3 * m := by
    have e : B r' (r + s) = B r' r' + B r' s' := by rw [heq, hadd]
    rw [hadd, hnorm r' hr'] at e
    linarith
  by_cases a : r' = r
  · left
    refine ⟨a, ?_⟩
    rw [a] at heq
    exact (add_left_cancel heq).symm
  · by_cases b : r' = s
    · right
      refine ⟨b, ?_⟩
      rw [b, add_comm] at heq
      exact (add_left_cancel heq).symm
    · have := hgap r' hr' r hr a
      have := hgap r' hr' s hs b
      linarith

include hadd hsym hnorm in
/-- The third side's sum has norm `3m`. -/
theorem triangle_norm {r s : M} (hr : r ∈ R) (hs : s ∈ R) (h : 2 * B r s = m) : B (r + s) (r + s) = 3 * m := by
  rw [add_left B hadd hsym, hadd, hadd, hnorm r hr, hnorm s hs, hsym s r]
  linarith

include hadd hnorm hgap in
/-- **A square on the diagonal of a square `(r, s)` starts at `r`, at `s`, or at a common neighbour of both.** -/
theorem square_partner {r s r' s' : M} (hr : r ∈ R) (hs : s ∈ R) (hr' : r' ∈ R)
    (h0 : B r' s' = 0) (heq : r + s = r' + s') :
    r' = r ∨ r' = s ∨ (2 * B r' r = m ∧ 2 * B r' s = m) := by
  have key : B r' r + B r' s = m := by
    have e : B r' (r + s) = B r' r' + B r' s' := by rw [heq, hadd]
    rw [hadd, hnorm r' hr', h0] at e
    linarith
  by_cases a : r' = r
  · exact Or.inl a
  · by_cases b : r' = s
    · exact Or.inr (Or.inl b)
    · have h3 := hgap r' hr' r hr a
      have h4 := hgap r' hr' s hs b
      exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)

include hadd hnorm in
/-- **A common neighbour gives a square on the same diagonal**: `t ⊥ r + s − t`. -/
theorem square_from_neighbour {r s t : M} (ht : t ∈ R) (h1 : 2 * B t r = m) (h2 : 2 * B t s = m) :
    B t (r + s - t) = 0 := by
  have e : B t (r + s - t) + B t t = B t (r + s) := by rw [← hadd, sub_add_cancel]
  rw [hadd, hnorm t ht] at e
  linarith

end general

section sum

variable {M₁ M₂ : Type*} [AddCommGroup M₁] [AddCommGroup M₂] (B₁ : M₁ → M₁ → ℤ) (B₂ : M₂ → M₂ → ℤ)
  (h₁l : ∀ x, B₁ 0 x = 0) (h₁r : ∀ x, B₁ x 0 = 0) (h₂l : ∀ x, B₂ 0 x = 0) (h₂r : ∀ x, B₂ x 0 = 0)

/-- The sum of two forms on the product. -/
def sumForm (x y : M₁ × M₂) : ℤ := B₁ x.1 y.1 + B₂ x.2 y.2

/-- The minimal vectors of the orthogonal sum: those of each summand. -/
def sumSet (R₁ : Set M₁) (R₂ : Set M₂) : Set (M₁ × M₂) := {x | (x.1 ∈ R₁ ∧ x.2 = 0) ∨ (x.1 = 0 ∧ x.2 ∈ R₂)}

include h₁l h₁r h₂l h₂r in
/-- **On an orthogonal sum no triangle side has both components nonzero.** -/
theorem sum_misses (R₁ : Set M₁) (R₂ : Set M₂) {m : ℤ} (hm : 0 < m) {r s : M₁ × M₂}
    (hr : r ∈ sumSet R₁ R₂) (hs : s ∈ sumSet R₁ R₂) (h : 2 * sumForm B₁ B₂ r s = m) :
    (r + s).1 = 0 ∨ (r + s).2 = 0 := by
  unfold sumForm at h
  rcases hr with ⟨_, hr2⟩ | ⟨hr1, _⟩ <;> rcases hs with ⟨_, hs2⟩ | ⟨hs1, _⟩
  · right; rw [Prod.snd_add, hr2, hs2, add_zero]
  · exfalso; rw [hr2, hs1, h₁r, h₂l] at h; linarith
  · exfalso; rw [hr1, hs2, h₁l, h₂r] at h; linarith
  · left; rw [Prod.fst_add, hr1, hs1, add_zero]

include h₁l h₁r h₂l h₂r in
/-- **So the triangles of the orthogonal sum miss every vector with both components nonzero**: on `E₈ ⊕ E₈`, a root
of the first summand plus a vector of norm 4 of the second has norm 6 and is not a triangle side. -/
theorem sum_misses_shell (R₁ : Set M₁) (R₂ : Set M₂) {m : ℤ} (hm : 0 < m) {a : M₁} {w : M₂} (ha : a ≠ 0)
    (hw : w ≠ 0) {r s : M₁ × M₂} (hr : r ∈ sumSet R₁ R₂) (hs : s ∈ sumSet R₁ R₂)
    (h : 2 * sumForm B₁ B₂ r s = m) : r + s ≠ (a, w) := by
  intro he
  rcases sum_misses B₁ B₂ h₁l h₁r h₂l h₂r R₁ R₂ hm hr hs h with h0 | h0
  · rw [he] at h0; exact ha h0
  · rw [he] at h0; exact hw h0

end sum

/-! ## 2. The rungs, by the kernel -/

section rungs

/-- The dot product of integer vectors. -/
def dt (a b : List ℤ) : ℤ := (List.zipWith (· * ·) a b).sum

/-- The vectors of `ℤᵏ` with coordinates in `vals`. -/
def box (k : ℕ) (vals : List ℤ) : List (List ℤ) :=
  (List.range k).foldl (fun acc _ => acc.flatMap fun w => vals.map fun x => x :: w) [[]]

/-! ### `ℤ²` -/

/-- The minimal vectors of `ℤ²`. -/
def Z2 : List (List ℤ) := [[1, 0], [-1, 0], [0, 1], [0, -1]]

/-- **No vector of `ℤ²` has norm 3.** -/
theorem z2_no_norm_three : (box 2 [-2, -1, 0, 1, 2]).all (fun v => dt v v != 3) = true := by decide +kernel

/-- No triangles on `ℤ²`: `2 r·s = 1` has no solution. -/
theorem z2_no_triangles : Z2.all (fun r => Z2.all fun s => 2 * dt r s != 1) = true := by decide +kernel

/-- **Four squares at a vertex, one on each diagonal `(±1, ±1)`.** -/
theorem z2_squares :
    ((Z2.flatMap fun r => Z2.filterMap fun s => if dt r s == 0 then some (List.zipWith (· + ·) r s) else none)).length
      = 8 ∧
    [[1, 1], [1, -1], [-1, 1], [-1, -1]].all (fun v =>
      ((Z2.flatMap fun r => Z2.filter fun s => dt r s == 0 && List.zipWith (· + ·) r s == v)).length == 2) = true := by
  decide +kernel

/-! ### `D₄` -/

/-- The 24 roots of `D₄`: `±eᵢ ± eⱼ`. -/
def D4 : List (List ℤ) := (box 4 [-1, 0, 1]).filter fun v => dt v v == 2

/-- `D₄`: integer vectors with even coordinate sum. -/
def inD4 (v : List ℤ) : Bool := v.sum % 2 == 0

theorem d4_card : D4.length = 24 := by decide +kernel

/-- **The inner products of every root with the 24**: `2, 1, 0, −1, −2`, multiplicities `1, 8, 6, 8, 1`. -/
theorem d4_dist : D4.all (fun r => (D4.filter fun s => dt r s == 2).length == 1 &&
    (D4.filter fun s => dt r s == 1).length == 8 && (D4.filter fun s => dt r s == 0).length == 6 &&
    (D4.filter fun s => dt r s == -1).length == 8 && (D4.filter fun s => dt r s == -2).length == 1) = true := by
  decide +kernel

theorem d4_gap : D4.all (fun x => D4.all fun y => x == y || 2 * dt x y ≤ 2) = true := by decide +kernel

/-- 96 triangles at a vertex (unordered: 192 ordered pairs at inner product 1). -/
theorem d4_triangles : ((D4.flatMap fun r => D4.filter fun s => dt r s == 1)).length = 192 := by decide +kernel

/-- **The triangles fill the shell**: the vectors of norm 6 of `D₄` are exactly the triangle sums, 96 of them. -/
theorem d4_fill :
    ((box 4 [-2, -1, 0, 1, 2]).filter fun v => inD4 v && dt v v == 6).length = 96 ∧
    ((box 4 [-2, -1, 0, 1, 2]).filter fun v => inD4 v && dt v v == 6).all (fun v =>
      D4.any fun r => D4.any fun s => dt r s == 1 && List.zipWith (· + ·) r s == v) = true := by
  decide +kernel

/-- **The diagonals fill the shell of norm 4**, and every orthogonal pair has 4 common neighbours: with the pair
itself, 3 squares on every diagonal. -/
theorem d4_cn :
    ((box 4 [-2, -1, 0, 1, 2]).filter fun v => inD4 v && dt v v == 4).length = 24 ∧
    ((box 4 [-2, -1, 0, 1, 2]).filter fun v => inD4 v && dt v v == 4).all (fun v =>
      D4.any fun r => D4.any fun s => dt r s == 0 && List.zipWith (· + ·) r s == v) = true ∧
    D4.all (fun r => (D4.filter fun s => dt r s == 0).all fun s =>
      (D4.filter fun t => dt t r == 1 && dt t s == 1).length == 4) = true := by
  decide +kernel

/-! ### `E₈` (the record's roots, doubled coordinates: norm 8, inner products `8, 4, 0, −4, −8`) -/

open YangMills.E8Names in
/-- The 240 roots of `E₈`, from `E8Names.rows`. -/
def E8 : List (List ℤ) := (rows.filter isRoot).map Row.v

theorem e8_card : E8.length = 240 := by decide +kernel

/-- **The inner products of every root with the 240**: multiplicities `1, 56, 126, 56, 1`. -/
theorem e8_dist : E8.all (fun r => (E8.filter fun s => dt r s == 8).length == 1 &&
    (E8.filter fun s => dt r s == 4).length == 56 && (E8.filter fun s => dt r s == 0).length == 126 &&
    (E8.filter fun s => dt r s == -4).length == 56 && (E8.filter fun s => dt r s == -8).length == 1) = true := by
  decide +kernel

theorem e8_gap : E8.all (fun x => E8.all fun y => x == y || 2 * dt x y ≤ 8) = true := by decide +kernel

/-- **6720 triangles at a vertex** (13440 ordered pairs at inner product 1). -/
theorem e8_triangles : ((E8.flatMap fun r => E8.filter fun s => dt r s == 4)).length = 13440 := by decide +kernel

/-- **15120 squares at a vertex** (30240 ordered orthogonal pairs). -/
theorem e8_squares : ((E8.flatMap fun r => E8.filter fun s => dt r s == 0)).length = 30240 := by decide +kernel

/-- **The theta coefficients**: `6720 = 240 σ₃(3)` and `2160 = 240 σ₃(2)`, and `15120 = 7 · 2160`. -/
theorem e8_triangles_sigma :
    13440 / 2 = 240 * (ArithmeticFunction.sigma 3 3) ∧ 2160 = 240 * (ArithmeticFunction.sigma 3 2) ∧
      30240 / 2 = 7 * 2160 := by
  refine ⟨?_, ?_, by norm_num⟩ <;> decide

/-! ### `E₈`: seven squares on every diagonal -/

/-- Coordinatewise sum and difference. -/
def addv (a b : List ℤ) : List ℤ := List.zipWith (· + ·) a b
def subv (a b : List ℤ) : List ℤ := List.zipWith (· - ·) a b

lemma dt_addv : ∀ (a b c : List ℤ), b.length = c.length → dt a (addv b c) = dt a b + dt a c
  | [], _, _, _ => by simp [dt, addv]
  | _ :: _, [], [], _ => by simp [dt, addv]
  | _ :: _, [], _ :: _, h => by simp at h
  | _ :: _, _ :: _, [], h => by simp at h
  | x :: a, y :: b, z :: c, h => by
      have ih := dt_addv a b c (by simpa using h)
      simp only [dt, addv, List.zipWith_cons_cons, List.sum_cons] at ih ⊢
      rw [ih]; ring

lemma dt_comm : ∀ (a b : List ℤ), dt a b = dt b a
  | [], [] => rfl
  | [], _ :: _ => by simp [dt]
  | _ :: _, [] => by simp [dt]
  | x :: a, y :: b => by
      have ih := dt_comm a b
      simp only [dt, List.zipWith_cons_cons, List.sum_cons] at ih ⊢
      rw [ih, mul_comm]

lemma addv_comm : ∀ (a b : List ℤ), addv a b = addv b a
  | [], [] => rfl
  | [], _ :: _ => by simp [addv]
  | _ :: _, [] => by simp [addv]
  | x :: a, y :: b => by
      have ih := addv_comm a b
      simp only [addv, List.zipWith_cons_cons] at ih ⊢
      rw [ih, add_comm]

lemma addv_subv : ∀ (t u : List ℤ), t.length = u.length → addv t (subv u t) = u
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: t, y :: u, h => by
      have ih := addv_subv t u (by simpa using h)
      simp only [addv, subv, List.zipWith_cons_cons] at ih ⊢
      rw [ih]; congr 1; ring

lemma length_addv (a b : List ℤ) (h : a.length = b.length) : (addv a b).length = a.length := by
  simp [addv, List.length_zipWith, h]

theorem e8_norms : E8.all (fun x => x.length == 8 && dt x x == 8) = true := by decide +kernel

lemma e8_len {x : List ℤ} (hx : x ∈ E8) : x.length = 8 := by
  have := List.all_eq_true.mp e8_norms x hx
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  exact this.1

lemma e8_norm {x : List ℤ} (hx : x ∈ E8) : dt x x = 8 := by
  have := List.all_eq_true.mp e8_norms x hx
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  exact this.2

lemma e8_gap' {x y : List ℤ} (hx : x ∈ E8) (hy : y ∈ E8) (hne : x ≠ y) : dt x y ≤ 4 := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp e8_gap x hx) y hy
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with h | h
  · exact absurd h hne
  · linarith

end rungs

end YangMills.LatticePlaquettes
