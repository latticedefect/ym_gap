import YMGap.FlatCode
import YMGap.GolayTuryn

/-!
# The doubling cell carries the codes: Hamming on `2³`, Reed–Muller on `2⁴`, Golay on three cells (2026-11-19)

## Where this comes from

Tom, 2026-11-19: "yes doubling the torus gives the more matrixes and stack and increases dimensions up.. also can
you try and make those connection that is a lot of work done on this". Doubling the torus `n → 2n` puts a cell of
side two, `(ℤ/2)⁴` (their `Site 2`), under every site. `GolayTuryn` has the Golay code as three Hamming blocks;
`CoarseFano` has the coarse plaquette's surface as the Fano plane and the `[7, 4, 3]` code. This file puts the Hamming
code on the cell itself: its positions are the cell's sites, its words the `ℤ/2` fields on the cell that are even on
every plaquette (the four corners of every plaquette sum to zero).

## What is here

* `PlaqEven f`, on `(ℤ/2)^m`: the corners of every plaquette sum to `0`. `Affine f`: `f x = c + ∑ ℓᵢ xᵢ`.
  **`plaqEven_iff_affine`**: the two are the same, in every dimension `m` (the first-order Reed–Muller code
  `RM(1, m)`). **`card_plaqEven`**: `2^{m+1}` words.
* **`hamming_eq_cell`** (`m = 3`): the masks of the plaquette-even fields on the cell `2³`, sites in binary order, are
  the Hamming code `[8, 4, 4]` of `E8Names` (`hammingWords`); with `GolayTuryn.span_basisH`, the four generators
  `255, 240, 204, 170` are the constant and the three coordinates of the cell.
* **`weights_three`**, **`weights_four`**: on `2³` every nonconstant plaquette-even field has weight `4`, on `2⁴`
  (their `Site 2`) weight `8`: `[8, 4, 4] → [16, 5, 8]`.
* **`doubling`**: a plaquette-even field on the cell `2^{m+1}` is a pair `(u, u + v)` of fields on the two time
  slices, `u` plaquette-even on `2^m` and `v` constant (Plotkin's doubling), and conversely: doubling the cell in one
  direction doubles the length, raises the dimension by one and doubles the distance.
* With `GolayTuryn.turyn_eq_golay`: the Golay code `[24, 12, 8]` is three cells `2³` (`golay_three_cells`).

## What it does not do

The positions of the codes are sites of the doubling cell; the letters of their words are local fields, not these
sites. The cell's code is not the Wilson weight of a cell: it is the set of `ℤ/2` fields with no frustrated
plaquette in the sense of corner sums. Nothing here is on the route to the sorry.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.CellCode

open Finset

variable {m : ℕ}

/-- The unit step on `(ℤ/2)^m`. -/
def u (i : Fin m) : Fin m → ZMod 2 := Pi.single i 1

/-- **Even on every plaquette**: the four corners of every plaquette sum to zero. -/
def PlaqEven (f : (Fin m → ZMod 2) → ZMod 2) : Prop :=
  ∀ x a b, a ≠ b → f x + f (x + u a) + f (x + u b) + f (x + u a + u b) = 0

/-- **Affine**: `f x = c + ∑ ℓᵢ xᵢ`. -/
def Affine (f : (Fin m → ZMod 2) → ZMod 2) : Prop := ∃ (c : ZMod 2) (ℓ : Fin m → ZMod 2), ∀ x, f x = c + ∑ i, ℓ i * x i

lemma two' : (2 : ZMod 2) = 0 := rfl

lemma char2_four (a b c d : ZMod 2) (h : a + b + c + d = 0) : d + c = b + a := by revert a b c d; decide

lemma char2_move (a b c : ZMod 2) (h : a + b = c) : a = c + b := by revert a b c; decide

instance : DecidablePred (fun f : (Fin m → ZMod 2) → ZMod 2 => PlaqEven f) := fun f => by
  unfold PlaqEven; infer_instance

lemma lin_add_u (ℓ : Fin m → ZMod 2) (x : Fin m → ZMod 2) (a : Fin m) :
    ∑ i, ℓ i * (x + u a) i = ∑ i, ℓ i * x i + ℓ a := by
  simp only [Pi.add_apply, mul_add, sum_add_distrib, u, Pi.single_apply, mul_ite, mul_one, mul_zero,
    sum_ite_eq', mem_univ, if_true]

lemma u_add_self (a : Fin m) : u a + u a = 0 := by
  funext i; simp only [u, Pi.add_apply, Pi.zero_apply]; exact CharTwo.add_self_eq_zero _

/-- **Even on every plaquette is affine**, in every dimension. -/
theorem plaqEven_iff_affine (f : (Fin m → ZMod 2) → ZMod 2) : PlaqEven f ↔ Affine f := by
  constructor
  · intro hf
    -- the first difference along `j` is the same everywhere
    set ℓ : Fin m → ZMod 2 := fun j => f (u j) + f 0 with hℓ
    have hinv : ∀ j y b, f (y + u b + u j) + f (y + u b) = f (y + u j) + f y := by
      intro j y b
      by_cases hbj : b = j
      · subst hbj
        rw [add_assoc y, u_add_self, add_zero]
        ring
      · have h := hf y j b (Ne.symm hbj)
        rw [show y + u j + u b = y + u b + u j by abel] at h
        exact char2_four _ _ _ _ h
    have hk : ∀ j y b (k : ℕ), f (y + k • u b + u j) + f (y + k • u b) = f (y + u j) + f y := by
      intro j y b k
      induction k with
      | zero => simp
      | succ k ih => rw [succ_nsmul, ← add_assoc, hinv, ih]
    -- express a point as a sum of units
    have hsum : ∀ x : Fin m → ZMod 2, x = ∑ b, (x b).val • u b := by
      intro x; funext i
      simp only [Finset.sum_apply, Pi.smul_apply]
      simp [u, Pi.single_apply, ZMod.natCast_zmod_val]
    have hdiff : ∀ j y, f (y + u j) + f y = ℓ j := by
      intro j y
      have : ∀ s : Finset (Fin m), f (∑ b ∈ s, (y b).val • u b + u j) + f (∑ b ∈ s, (y b).val • u b) = ℓ j := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp [hℓ]
        | insert b s hb ih => rw [sum_insert hb, add_comm ((y b).val • u b), hk, ih]
      have h := this univ
      rwa [← hsum y] at h
    refine ⟨f 0, ℓ, fun x => ?_⟩
    have : ∀ s : Finset (Fin m), f (∑ b ∈ s, (x b).val • u b) = f 0 + ∑ i ∈ s, ℓ i * x i := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert b s hb ih =>
        rw [sum_insert hb, sum_insert hb]
        have step : ∀ (y : Fin m → ZMod 2) (k : ℕ), f (y + k • u b) = f y + (k : ZMod 2) * ℓ b := by
          intro y k
          induction k with
          | zero => simp
          | succ k ih' =>
            rw [succ_nsmul, ← add_assoc]
            have h := hdiff b (y + k • u b)
            have h2 : f (y + k • u b + u b) = ℓ b + f (y + k • u b) := char2_move _ _ _ h
            rw [h2, ih']; push_cast; ring
        rw [add_comm, step, ih, ZMod.natCast_zmod_val]; ring
    have h := this univ
    rwa [← hsum x] at h
  · rintro ⟨c, ℓ, hf⟩ x a b _
    rw [hf, hf, hf, hf, lin_add_u, lin_add_u, lin_add_u, lin_add_u]
    have h4 : (4 : ZMod 2) = 0 := rfl
    ring_nf
    simp only [h4, two', mul_zero, add_zero, zero_add]

/-- **`2^{m+1}` words**: an affine field is its value at `0` and its four (or `m`) differences. -/
theorem card_plaqEven : (univ.filter fun f : (Fin m → ZMod 2) → ZMod 2 => PlaqEven f).card = 2 ^ (m + 1) := by
  classical
  let F : ZMod 2 × (Fin m → ZMod 2) → (Fin m → ZMod 2) → ZMod 2 := fun p x => p.1 + ∑ i, p.2 i * x i
  have hinj : Function.Injective F := by
    rintro ⟨c, ℓ⟩ ⟨c', ℓ'⟩ h
    have h0 := congrFun h 0
    simp only [F, Pi.zero_apply, mul_zero, sum_const_zero, add_zero] at h0
    subst h0
    refine Prod.ext rfl (funext fun j => ?_)
    have hj := congrFun h (u j)
    simp only [F, u, Pi.single_apply, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true] at hj
    exact add_left_cancel hj
  have himg : univ.filter (fun f : (Fin m → ZMod 2) → ZMod 2 => PlaqEven f) = univ.image F := by
    ext f
    simp only [mem_filter, mem_univ, true_and, mem_image, plaqEven_iff_affine, Affine]
    constructor
    · rintro ⟨c, ℓ, hf⟩; exact ⟨(c, ℓ), funext fun x => (hf x).symm⟩
    · rintro ⟨⟨c, ℓ⟩, rfl⟩; exact ⟨c, ℓ, fun x => rfl⟩
  rw [himg, card_image_of_injective _ hinj, card_univ, Fintype.card_prod, Fintype.card_fun, ZMod.card,
    Fintype.card_fin, pow_succ, mul_comm]

/-! ## The cell `2³` carries the Hamming code -/

/-- A bit of a mask. -/
def bitAt (M i : ℕ) : ZMod 2 := ((M >>> i) % 2 : ℕ)

/-- The binary position of a site of the cell. -/
def pos (x : Fin 3 → ZMod 2) : ℕ := (x 0).val + 2 * (x 1).val + 4 * (x 2).val

/-- The plaquette condition on a mask of eight bits, the cell's sites in binary order. -/
def PlaqEvenMask (M : ℕ) : Prop :=
  ∀ x : Fin 3 → ZMod 2, ∀ a b : Fin 3, a ≠ b →
    bitAt M (pos x) + bitAt M (pos (x + u a)) + bitAt M (pos (x + u b)) + bitAt M (pos (x + u a + u b)) = 0

instance (M : ℕ) : Decidable (PlaqEvenMask M) := by unfold PlaqEvenMask; infer_instance

/-- **The Hamming code is the code of the cell**: a mask of eight bits is a word of `E8Names`' `[8, 4, 4]` code exactly
when, read as a `ℤ/2` field on the sites of the cell `2³`, it is even on every plaquette. -/
theorem hamming_eq_cell : ∀ M : Fin 256, M.val ∈ YangMills.E8Names.hammingWords ↔ PlaqEvenMask M.val := by
  decide +kernel

/-- The same for the span of Turyn's first block. -/
theorem basisH_eq_cell : ∀ M : Fin 256, M.val ∈ GolayTuryn.xorSpan GolayTuryn.basisH ↔ PlaqEvenMask M.val := by
  intro M
  rw [(GolayTuryn.span_basisH).mem_iff]
  exact hamming_eq_cell M

/-! ## Weights: `[8, 4, 4]` on `2³`, `[16, 5, 8]` on `2⁴` -/

/-- The weight of an affine field. -/
def wtAff (c : ZMod 2) (ℓ : Fin m → ZMod 2) : ℕ := (univ.filter fun x : Fin m → ZMod 2 => c + ∑ i, ℓ i * x i ≠ 0).card

/-- **On `2³`**: every nonconstant affine field has weight four. -/
theorem weights_three : ∀ (c : ZMod 2) (ℓ : Fin 3 → ZMod 2), ℓ ≠ 0 → wtAff c ℓ = 4 := by decide +kernel

/-- **On `2⁴`, their `Site 2`**: every nonconstant affine field has weight eight. -/
theorem weights_four : ∀ (c : ZMod 2) (ℓ : Fin 4 → ZMod 2), ℓ ≠ 0 → wtAff c ℓ = 8 := by decide +kernel

/-- Their doubling cell is `(ℤ/2)⁴`. -/
lemma site_two : YM.Lattice.Site (2 : YM.Lattice.Side) = (Fin 4 → ZMod 2) := rfl

/-! ## Doubling the cell -/

/-- **Plotkin's doubling.** A field on the cell `2^{m+1}` (the last coordinate the new direction) is even on every
plaquette exactly when its slice `u` at `0` is, and its slice at `1` is `u + v` with `v` constant. -/
theorem doubling (f : (Fin (m + 1) → ZMod 2) → ZMod 2) :
    PlaqEven f ↔ PlaqEven (fun y : Fin m → ZMod 2 => f (Fin.snoc y 0)) ∧
      ∃ v : ZMod 2, ∀ y : Fin m → ZMod 2, f (Fin.snoc y 1) = f (Fin.snoc y 0) + v := by
  simp only [plaqEven_iff_affine, Affine]
  constructor
  · rintro ⟨c, ℓ, hf⟩
    refine ⟨⟨c, fun i => ℓ (Fin.castSucc i), fun y => ?_⟩, ℓ (Fin.last m), fun y => ?_⟩
    · rw [hf, Fin.sum_univ_castSucc]; simp [Fin.snoc]
    · rw [hf, hf, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]; simp [Fin.snoc]; ring
  · rintro ⟨⟨c, ℓ, hu⟩, v, hv⟩
    refine ⟨c, Fin.snoc ℓ v, fun x => ?_⟩
    have hx : x = Fin.snoc (Fin.init x) (x (Fin.last m)) := (Fin.snoc_init_self x).symm
    rcases zmod2_cases' (x (Fin.last m)) with h | h
    · rw [hx, h, hu, Fin.sum_univ_castSucc]
      simp [Fin.snoc, Fin.init]
    · rw [hx, h, hv, hu, Fin.sum_univ_castSucc]
      simp [Fin.snoc, Fin.init]; ring
where
  zmod2_cases' (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

/-! ## Golay: three cells -/

/-- **The Golay code is three cells.** Turyn's code of three blocks, whose first block code is the code of the cell
`2³` (`basisH_eq_cell`), is, relabelled, the extended binary Golay code (`GolayTuryn.turyn_eq_golay`). -/
theorem golay_three_cells :
    (∀ M : Fin 256, M.val ∈ GolayTuryn.xorSpan GolayTuryn.basisH ↔ PlaqEvenMask M.val) ∧
      GolayCode.IsExtendedBinaryGolayCode
        ((GolayTuryn.turynCode.map GolayTuryn.relabel : Submodule (ZMod 2) (GolayCode.BinWord 24)) :
          Set (GolayCode.BinWord 24)) :=
  ⟨basisH_eq_cell, GolayTuryn.isExtendedBinaryGolayCode_turyn⟩

end YangMills.CellCode
