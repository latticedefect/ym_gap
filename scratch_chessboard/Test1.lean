import YMGap.DiagonalPositivity

/-!
# The chessboard over the cube's walls (2026-11-19)

(header written at the end)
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

open YM YangMills.DiagonalPositivity

/-- **The cube group**: the 48 signed permutations that fix the time axis without flipping it. -/
abbrev Cube := {g : Signed // g.perm timeAxis = timeAxis ∧ g.flip timeAxis = false}

/-- The base point `(1, 2, 3)` of the fundamental chamber `0 < x₀ < x₁ < x₂`, with integer coordinates. -/
def p0 : Four ℤ := ![1, 2, 3, 0]

/-- The three wall functionals: `x₀`, `x₁ − x₀`, `x₂ − x₁`. -/
def lam : Fin 3 → Four ℤ → ℤ := ![fun x => x 0, fun x => x 1 - x 0, fun x => x 2 - x 1]

/-- The three wall reflections: the mirror of the axis `0` and the swaps `0 ↔ 1`, `1 ↔ 2`. -/
def sref : Fin 3 → Signed := ![Signed.mirror 0, swapS 0 1, swapS 1 2]

lemma sref_spatial (i : Fin 3) : (sref i).perm timeAxis = timeAxis ∧ (sref i).flip timeAxis = false := by
  fin_cases i <;> decide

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

set_option maxHeartbeats 2000000 in
lemma side_reflC : ∀ (i : Fin 3) (g : Cube), side i (reflC i g) = !side i g := by decide +kernel

end cube

end YangMills.CubeChessboard
