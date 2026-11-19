import YMGap.DiagonalPositivity

/-!
# The chessboard over the cube's walls: the estimate and the cube's chambers (2026-11-19)

## Where this comes from

Tom, 2026-11-19: "Yes, build it"; "or you may find just doing all 9 is fine". Doubling across one plane at a time
keeps a spin-2 line (`ThreeMirrors`, `DiagonalPositivity`); the cube-invariant sector needs a configuration symmetric
under all 48 symmetries at once. Doubling plane by plane cannot give it: each doubling needs the whole configuration
on one side of the plane, so the number of copies stays a power of two, and 48 is not. The chessboard estimate
(Fröhlich–Israel–Lieb–Simon) uses the Schwarz inequality with copies on both sides and a maximum. Any set of walls
does; three are enough, the walls `x₂ = 0`, `x₀ = x₁`, `x₁ = x₂` of the chamber `x₀ > x₁ > x₂ > 0`, and positivity
across each is proved (`OddFromEven.gram_turn`; `DiagonalPositivity.selected_diagonalRP`, `_moved`).

## The argument

Mark some chambers (`B : W → Bool`) and let `z(B)` be the size of the expectation of the copies of a word in the
marked chambers. Across a wall, the marked copies on the positive side and the reflected copies on the negative side
pair by the Schwarz inequality: `z(B)² ≤ z(B ∘ fold₊) z(B ∘ fold₋)`, where `fold₊` reflects the negative side onto the
positive one. The two folds mark `2 count B` chambers together (`count_fold`). So `r(B) = z(B)^N / c^{count B}` has
`r(B)² ≤ r(fold₊) r(fold₋)`, and at a maximum both folds are maxima. Folding along the walls carries every chamber to
the fundamental one (`comp_walls`), so some constant marking is a maximum, and a constant marking has `r ≤ 1`.
Hence **`chessboard`**: `z(B)^N ≤ c^{count B}`; with one marked chamber, `z^48 ≤ c`, `c` the full marking.

## What is here

* The abstract estimate: `Wall`, `Wall.foldP`, `Wall.foldM`, `count`, `count_fold`, `comp`, **`chessboard`**.
* The cube: `Cube` (their signed permutations fixing time, with equality decided axis by axis, `cubeDecEq`), `p0`,
  `lam`, `sref`, `side`, `reflC`, `wall`, `walls`, `one`; checked by the kernel over the 48 chambers:
  `reflC_reflC`, `side_reflC`, **`comp_walls`** (three rounds of the three folds reach the fundamental chamber),
  `card_cube`.
* The copies: `posRoot`, `parity` (the number of planes between a chamber and the fundamental one, mod 2;
  `parity_reflC`, `parity_one`), `copy`, `tilde`, **`tilde_copy`** (a wall's reflection carries the copy in `g C₀` to
  the copy in the reflected chamber, as words), `copy_one`.

## What it does not do yet

The Schwarz inequality across each wall for the 48-copy words of their selected phase, the bound
`|C_w(t)|⁴⁸ ≤ C_V(t)` for a word's correlation, and the vacuum part of the 48-copy configuration. Nothing here bounds
a correlation.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.CubeChessboard

/-! ## The abstract chessboard: folds and a maximum -/

section abstract

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- **A wall** of a set of chambers: the side of each chamber, and the reflection, which swaps the sides. -/
structure Wall (W : Type*) where
  side : W → Bool
  refl : W → W
  refl_refl : ∀ w, refl (refl w) = w
  refl_side : ∀ w, side (refl w) = !side w

namespace Wall

variable (h : Wall W)

/-- Fold onto the positive side. -/
def foldP (w : W) : W := if h.side w then w else h.refl w

/-- Fold onto the negative side. -/
def foldM (w : W) : W := if h.side w then h.refl w else w

/-- The reflection as a permutation. -/
def reflEquiv : W ≃ W := Function.Involutive.toPerm h.refl h.refl_refl

end Wall

/-- The number of chambers marked by `B`. -/
def count (B : W → Bool) : ℕ := ∑ w, if B w then 1 else 0

/-- **Folding keeps the count on average**: the two folds of `B` mark `2·count B` chambers together. -/
lemma count_fold (h : Wall W) (B : W → Bool) :
    count (B ∘ h.foldP) + count (B ∘ h.foldM) = 2 * count B := by
  unfold count
  rw [← Finset.sum_add_distrib]
  have hpt : ∀ w, ((if (B ∘ h.foldP) w then 1 else 0) + (if (B ∘ h.foldM) w then 1 else 0) : ℕ)
      = (if B w then 1 else 0) + (if B (h.refl w) then 1 else 0) := by
    intro w
    simp only [Function.comp_apply, Wall.foldP, Wall.foldM]
    by_cases hs : h.side w = true
    · simp [hs]
    · simp [hs]; ring
  rw [Finset.sum_congr rfl fun w _ => hpt w, Finset.sum_add_distrib]
  have hr : ∑ w, (if B (h.refl w) then 1 else 0 : ℕ) = ∑ w, (if B w then 1 else 0 : ℕ) :=
    Equiv.sum_comp h.reflEquiv (fun w => (if B w then 1 else 0 : ℕ))
  rw [hr]
  ring

/-- The composite of the positive folds along a list of walls. -/
def comp : List (Wall W) → W → W
  | [] => id
  | h :: l => h.foldP ∘ comp l

/-- **The chessboard estimate.** Let `z` be a nonnegative function of the markings of the chambers with the Schwarz
inequality across each wall of a list, `z(B)² ≤ z(B ∘ fold₊) z(B ∘ fold₋)`, and suppose the positive folds along the
list carry every chamber to one. If the empty marking has `z ≤ 1` and the full marking `z ≤ c`, then every marking has
`z(B)^N ≤ c^{count B}`, `N` the number of chambers. -/
theorem chessboard (walls : List (Wall W)) (z : (W → Bool) → ℝ) (hz : ∀ B, 0 ≤ z B) {c : ℝ} (hc : 0 < c)
    (hS : ∀ h ∈ walls, ∀ B, z B ^ 2 ≤ z (B ∘ h.foldP) * z (B ∘ h.foldM))
    (e : W) (hreach : ∀ w, comp walls w = e)
    (h0 : z (fun _ => false) ≤ 1) (h1 : z (fun _ => true) ≤ c) (B : W → Bool) :
    z B ^ Fintype.card W ≤ c ^ count B := by
  set N := Fintype.card W
  let r : (W → Bool) → ℝ := fun B => z B ^ N / c ^ count B
  have hr0 : ∀ B, 0 ≤ r B := fun B => div_nonneg (pow_nonneg (hz B) N) (pow_nonneg hc.le _)
  -- the normalised Schwarz inequality
  have hrS : ∀ h ∈ walls, ∀ B, r B ^ 2 ≤ r (B ∘ h.foldP) * r (B ∘ h.foldM) := by
    intro h hh B
    have h2 := hS h hh B
    have hp : (z B ^ 2) ^ N ≤ (z (B ∘ h.foldP) * z (B ∘ h.foldM)) ^ N :=
      pow_le_pow_left₀ (sq_nonneg _) h2 N
    have hc2 : (c ^ count B) ^ 2 = c ^ count (B ∘ h.foldP) * c ^ count (B ∘ h.foldM) := by
      rw [← pow_add, count_fold, ← pow_mul, mul_comm]
    show (z B ^ N / c ^ count B) ^ 2 ≤ z (B ∘ h.foldP) ^ N / c ^ count (B ∘ h.foldP)
      * (z (B ∘ h.foldM) ^ N / c ^ count (B ∘ h.foldM))
    rw [div_pow, hc2, div_mul_div_comm, ← mul_pow, ← pow_mul, mul_comm N 2, pow_mul]
    exact div_le_div_of_nonneg_right hp (mul_nonneg (pow_nonneg hc.le _) (pow_nonneg hc.le _))
  -- a maximum
  obtain ⟨Bm, -, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (W → Bool)) r Finset.univ_nonempty
  set M := r Bm with hM
  by_cases hM1 : M ≤ 1
  · have hB := (hmax B (Finset.mem_univ _)).trans hM1
    have hcB : 0 < c ^ count B := pow_pos hc _
    exact (div_le_one hcB).mp hB
  exfalso
  have hMpos : 0 < M := by linarith
  -- folds keep the maximum
  have hfold : ∀ h ∈ walls, ∀ B, r B = M → r (B ∘ h.foldP) = M := by
    intro h hh B hB
    have hP := hmax (B ∘ h.foldP) (Finset.mem_univ _)
    have hMm := hmax (B ∘ h.foldM) (Finset.mem_univ _)
    have hs := hrS h hh B
    rw [hB] at hs
    by_contra hne
    have hlt : r (B ∘ h.foldP) < M := lt_of_le_of_ne hP hne
    have := hr0 (B ∘ h.foldM)
    have := hr0 (B ∘ h.foldP)
    nlinarith
  have hcomp : ∀ l : List (Wall W), (∀ h ∈ l, h ∈ walls) → ∀ B, r B = M → r (B ∘ comp l) = M := by
    intro l
    induction l with
    | nil => intro _ B hB; exact hB
    | cons h l ih =>
      intro hl B hB
      have h1' := hfold h (hl h (List.mem_cons_self ..)) B hB
      have := ih (fun h' hh' => hl h' (List.mem_cons_of_mem _ hh')) (B ∘ h.foldP) h1'
      exact this
  have hconst := hcomp walls (fun _ hh => hh) Bm rfl
  have hfun : Bm ∘ comp walls = fun _ => Bm e := funext fun w => by
    simp only [Function.comp_apply, hreach]
  rw [hfun] at hconst
  -- a constant marking has `r ≤ 1`
  have hle : r (fun _ => Bm e) ≤ 1 := by
    cases hbe : Bm e
    · show z (fun _ => false) ^ N / c ^ count (fun _ : W => false) ≤ 1
      have hc0 : count (fun _ : W => false) = 0 := by simp [count]
      rw [hc0, pow_zero, div_one]
      exact pow_le_one₀ (hz _) h0
    · show z (fun _ => true) ^ N / c ^ count (fun _ : W => true) ≤ 1
      have hcN : count (fun _ : W => true) = N := by simp [count, N]
      rw [hcN, div_le_one (pow_pos hc _)]
      exact pow_le_pow_left₀ (hz _) h1 N
  linarith

end abstract

/-! ## The cube group and its three walls -/

section cube

open YM YM.Word YangMills.ParitySwap YangMills.DiagonalPositivity

/-- **The cube group**: the 48 signed permutations that fix the time axis without flipping it. -/
abbrev Cube := {g : Signed // g.perm timeAxis = timeAxis ∧ g.flip timeAxis = false}

/-- Equality in the cube group, decided axis by axis (their `Signed` equality goes through `Equiv.Perm`'s, which the
kernel does not reduce). -/
instance (priority := high) cubeDecEq : DecidableEq Cube := fun g h =>
  decidable_of_iff (∀ j : Axis, g.val.perm j = h.val.perm j ∧ g.val.flip j = h.val.flip j) (by
    constructor
    · intro H
      apply Subtype.ext
      apply Signed.ext
      · ext j; exact congrArg Fin.val (H j).1
      · funext j; exact (H j).2
    · rintro rfl j
      exact ⟨rfl, rfl⟩)

/-- The base point `(3, 2, 1)` of the fundamental chamber `x₀ > x₁ > x₂ > 0`, with integer coordinates. -/
def p0 : Four ℤ := ![3, 2, 1, 0]

/-- The three wall functionals: `x₂`, `x₀ − x₁`, `x₁ − x₂`. -/
def lam : Fin 3 → Four ℤ → ℤ := ![fun x => x 2, fun x => x 0 - x 1, fun x => x 1 - x 2]

/-- The three wall reflections: the mirror of the axis `2` and the swaps `0 ↔ 1`, `1 ↔ 2`. -/
def sref : Fin 3 → Signed := ![Signed.mirror 2, swapS 0 1, swapS 1 2]

lemma sref_spatial (i : Fin 3) : (sref i).perm timeAxis = timeAxis ∧ (sref i).flip timeAxis = false := by
  fin_cases i <;> decide +kernel

/-- The side of a chamber `g C₀` of the wall `i`: the sign of the wall functional at `g p₀`. -/
def side (i : Fin 3) (g : Cube) : Bool := decide (0 < lam i (g.val.act p0))

/-- The reflection of a chamber in the wall `i`. -/
def reflC (i : Fin 3) (g : Cube) : Cube :=
  ⟨sref i * g.val, by
    obtain ⟨h1, h2⟩ := sref_spatial i
    obtain ⟨h3, h4⟩ := g.2
    refine ⟨?_, ?_⟩
    · simp [h3, h1]
    · simp [h3, h2, h4]⟩

lemma reflC_reflC : ∀ (i : Fin 3) (g : Cube), reflC i (reflC i g) = g := by decide +kernel

lemma side_reflC : ∀ (i : Fin 3) (g : Cube), side i (reflC i g) = !side i g := by decide +kernel

/-- The wall `i` of the cube's chambers. -/
def wall (i : Fin 3) : Wall Cube where
  side := side i
  refl := reflC i
  refl_refl := reflC_reflC i
  refl_side := side_reflC i

/-- The walls in the order of the folds: three rounds of `x₂ = 0`, `x₀ = x₁`, `x₁ = x₂`. -/
def walls : List (Wall Cube) := [wall 0, wall 1, wall 2, wall 0, wall 1, wall 2, wall 0, wall 1, wall 2]

/-- The identity chamber. -/
def one : Cube := ⟨1, rfl, rfl⟩

set_option maxRecDepth 100000 in
/-- **Three rounds of folds carry every chamber to the fundamental one** (checked by the kernel over the 48). -/
lemma comp_walls : ∀ g : Cube, comp walls g = one := by decide +kernel

lemma card_cube : Fintype.card Cube = 48 := by decide +kernel

/-! ### Parity and the copies of a word -/

/-- The nine positive roots of the chamber `x₀ > x₁ > x₂ > 0`. -/
def posRoot : Fin 9 → Four ℤ → ℤ :=
  ![fun x => x 0, fun x => x 1, fun x => x 2, fun x => x 0 - x 1, fun x => x 0 - x 2, fun x => x 1 - x 2,
    fun x => x 0 + x 1, fun x => x 0 + x 2, fun x => x 1 + x 2]

/-- **The parity of a chamber**: the number of the nine planes between it and the fundamental chamber, modulo 2 (the
determinant of the signed permutation). -/
def parity (g : Cube) : Bool :=
  decide ((Finset.univ.filter fun k : Fin 9 => posRoot k (g.val.act p0) < 0).card % 2 = 1)

lemma parity_reflC : ∀ (i : Fin 3) (g : Cube), parity (reflC i g) = !parity g := by decide +kernel

lemma parity_one : parity one = false := by decide +kernel

variable {G : Gauge} {L : Register G}

/-- **The copy of a word in the chamber `g C₀`**: moved by `g`, and reversed and conjugated when `g` is odd. -/
def copy (g : Cube) (X : L.Word) : L.Word := if parity g then act g.val (conjugate X.reverse) else act g.val X

/-- The reflection of a word in the wall `i`: moved by the wall's reflection, reversed and conjugated. -/
def tilde (i : Fin 3) (Y : L.Word) : L.Word := act (sref i) (conjugate Y.reverse)

/-- **The reflection in a wall carries the copy in `g C₀` to the copy in the reflected chamber.** -/
lemma tilde_copy (i : Fin 3) (g : Cube) (X : L.Word) : tilde i (copy g X) = copy (reflC i g) X := by
  unfold tilde copy
  rw [parity_reflC]
  cases hg : parity g
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
    rw [show (act g.val X).reverse = act g.val X.reverse from (List.map_reverse ..).symm,
      commutes_conjugate, ← act_mul']
    rfl
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true]
    rw [show (act g.val (conjugate X.reverse)).reverse = act g.val (conjugate X.reverse).reverse from
        (List.map_reverse ..).symm,
      show (conjugate X.reverse).reverse = conjugate X.reverse.reverse from (List.map_reverse ..).symm,
      List.reverse_reverse, commutes_conjugate, OddFromEven.conjugate_conjugate, ← act_mul']
    rfl

lemma copy_one (X : L.Word) : copy one X = X := by
  unfold copy
  rw [parity_one]
  simp only [Bool.false_eq_true, if_false]
  exact act_one' X

end cube

end YangMills.CubeChessboard
