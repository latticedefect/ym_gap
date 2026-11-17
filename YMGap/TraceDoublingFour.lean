import Mathlib.Analysis.SpecialFunctions.Pow.Real
import YMGap.TraceDoubling

/-!
# The doubling criterion in any number of directions (2026-11-17)

`TraceDoubling.lean` is the recursion of OpenAI's two-dimensional proofs (`trace.tex`, Proposition "Rectangular
doubling criterion", `prop:trace-doubling`; `finite-volume.tex`, Proposition "Finite-volume criterion",
`prop:criterion`), both stated for two directions. Four-dimensional Yang–Mills needs four. This file does the
recursion for any finite set of directions, with no measure and no operator.

Let `ι` be the set of directions and `L x` the logarithm of the partition function of the torus with periods
`x : ι → ℕ`.

## What is here

* `D L i x = 2 L x − L (x with period i doubled)`: the defect of doubling one direction.
* `dbl S x`: the periods `x` with the periods in `S` doubled; `B L S x = 2^{|S|} L x − L (dbl S x)`: the defect of
  doubling the directions in `S`. `Δ L x = B L univ x = 2^d L x − L (2x)`; for `d = 4`, `16 L x − L (2x)`.
  An area term `c · ∏ xᵢ` cancels in `Δ` (`delta_add_volume`).
* `B_insert_last`, `B_insert_first`: the telescoping identities (the analogues of `delta_eq_p`, `delta_eq_q`):
  for `i ∉ R`, `B (R ∪ {i}) x = 2 B R x + D i (dbl R x) = 2^{|R|} D i x + B R (x with i doubled)`.
* `Positivity L`: every one-direction defect is nonnegative and squares when its own direction is doubled.
* `B_nonneg`, and **`box_double`**: for every set `S` of directions, `B S x ≤ 4^{−(|S|+3)}` implies
  `B S (dbl S x) ≤ 4^{|S|+1} (B S x)²`. The proof is an induction on `S`; the step is described at `box_double`.
* **`delta_double`**: `Δ L x ≤ θ_d := 4^{−(d+3)}` implies `Δ L (2x) ≤ 4^{d+1} (Δ L x)²`, and `4^{d+1} θ_d = 1/16`.
  At `d = 2`: `θ = 2⁻¹⁰`, constant `64` (those of `TraceDoubling.delta_double`, recovered in
  `delta_double_two`). At `d = 4`: `θ = 2⁻¹⁴`, constant `1024`.
* **`delta_iterate`**: `Δ L (2ᵏx) ≤ 4^{−(d+1)} (1/16)^{2ᵏ}`.
* **`gap_of_delta`**: a time direction `i₀`; if the ratio `r x` of the second to the first eigenvalue satisfies
  `r x ^ (x i₀) ≤ 2 D L i₀ x` whenever `D L i₀ x ≤ 1/4`, and the cube of side `n` has `Δ ≤ θ_d`, then
  `r (2ᵏn, …, 2ᵏn) ≤ exp(−log 16 / n)` for every `k` (so in particular `≤ exp(−log 2 / n)`).
* `positivity_ofTwo`, `delta_ofTwo`, `delta_double_two`: at two directions the statement is that of
  `TraceDoubling`, with the same threshold and constant.
* `delta_double_four`, `delta_iterate_four`: the case `ι = Fin 4` written out, `16 L x − L (2x) ≤ 2⁻¹⁴`.

## What this is not

The hypotheses `Positivity L` and the eigenvalue bound are hypotheses. Nothing here constructs Wilson tori with
four different periods or the transfer operators in four directions (plan step T6), and nothing proves the
input `Δ ≤ θ₄ = 2⁻¹⁴` at one box (T8).
-/

set_option autoImplicit false

namespace YangMills.TraceDoublingFour

open Finset

variable {ι : Type*} [DecidableEq ι]

/-- The periods `x` with the periods of the directions in `S` doubled. -/
def dbl (S : Finset ι) (x : ι → ℕ) : ι → ℕ := fun j => if j ∈ S then 2 * x j else x j

lemma dbl_empty (x : ι → ℕ) : dbl ∅ x = x := by
  funext j; simp [dbl]

lemma dbl_apply_of_not_mem {R : Finset ι} {i : ι} (hi : i ∉ R) (x : ι → ℕ) : dbl R x i = x i := by
  simp [dbl, hi]

lemma dbl_update {R : Finset ι} {i : ι} (hi : i ∉ R) (x : ι → ℕ) (v : ℕ) :
    dbl R (Function.update x i v) = Function.update (dbl R x) i v := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [dbl, hi]
  · simp [dbl, Function.update_of_ne hj]

lemma dbl_insert {R : Finset ι} {i : ι} (hi : i ∉ R) (x : ι → ℕ) :
    dbl (insert i R) x = Function.update (dbl R x) i (2 * x i) := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [dbl]
  · simp [dbl, hj]

lemma dbl_insert' {R : Finset ι} {i : ι} (hi : i ∉ R) (x : ι → ℕ) :
    dbl (insert i R) x = dbl R (Function.update x i (2 * x i)) := by
  rw [dbl_insert hi, dbl_update hi]

lemma dbl_univ [Fintype ι] (x : ι → ℕ) : dbl univ x = fun j => 2 * x j := by
  funext j; simp [dbl]

variable (L : (ι → ℕ) → ℝ)

/-- The defect of doubling the period of direction `i`. -/
def D (i : ι) (x : ι → ℕ) : ℝ := 2 * L x - L (Function.update x i (2 * x i))

/-- The defect of doubling the periods of the directions in `S`. -/
def B (S : Finset ι) (x : ι → ℕ) : ℝ := 2 ^ S.card * L x - L (dbl S x)

/-- The defect of doubling every period: `2^d L x − L (2x)`. -/
def Δ [Fintype ι] (x : ι → ℕ) : ℝ := B L univ x

lemma delta_eq [Fintype ι] (x : ι → ℕ) :
    Δ L x = 2 ^ Fintype.card ι * L x - L (fun j => 2 * x j) := by
  simp [Δ, B, dbl_univ, card_univ]

lemma B_empty (x : ι → ℕ) : B L ∅ x = 0 := by
  simp [B, dbl_empty]

lemma B_singleton (i : ι) (x : ι → ℕ) : B L {i} x = D L i x := by
  have h := dbl_insert (R := (∅ : Finset ι)) (i := i) (Finset.notMem_empty i) x
  simp only [insert_empty_eq] at h
  simp [B, D, h, dbl_empty]

/-- **Telescoping, the new direction last.** For `i ∉ R`,
`B (R ∪ {i}) x = 2 B R x + D i (dbl R x)`. -/
lemma B_insert_last {R : Finset ι} {i : ι} (hi : i ∉ R) (x : ι → ℕ) :
    B L (insert i R) x = 2 * B L R x + D L i (dbl R x) := by
  unfold B D
  rw [card_insert_of_notMem hi, dbl_insert hi, dbl_apply_of_not_mem hi, pow_succ]
  ring

/-- **Telescoping, the new direction first.** For `i ∉ R`,
`B (R ∪ {i}) x = 2^{|R|} D i x + B R (x with i doubled)`. -/
lemma B_insert_first {R : Finset ι} {i : ι} (hi : i ∉ R) (x : ι → ℕ) :
    B L (insert i R) x = 2 ^ R.card * D L i x + B L R (Function.update x i (2 * x i)) := by
  unfold B D
  rw [card_insert_of_notMem hi, dbl_insert' hi, pow_succ]
  ring

/-- A volume term cancels in `Δ`: adding `c · ∏ xⱼ` to `L` does not change it. -/
lemma delta_add_volume [Fintype ι] (c : ℝ) (x : ι → ℕ) :
    Δ (fun y => L y + c * ∏ j, (y j : ℝ)) x = Δ L x := by
  rw [delta_eq, delta_eq]
  have : ∏ j, ((2 * x j : ℕ) : ℝ) = 2 ^ Fintype.card ι * ∏ j, (x j : ℝ) := by
    push_cast
    rw [prod_mul_distrib, prod_const, card_univ]
  rw [this]
  ring

/-- **The positivity input.** Every one-direction defect is nonnegative, and the defect in direction `i` squares
when the period of direction `i` itself is doubled. -/
structure Positivity : Prop where
  nonneg : ∀ i x, 0 ≤ D L i x
  sq : ∀ i x, D L i x ≤ 1 / 4 → D L i (Function.update x i (2 * x i)) ≤ 4 * D L i x ^ 2

variable {L}

/-- Every partial box defect is nonnegative. -/
lemma B_nonneg (h : Positivity L) (S : Finset ι) : ∀ x, 0 ≤ B L S x := by
  induction S using Finset.induction_on with
  | empty => intro x; rw [B_empty]
  | insert i R hi ih =>
    intro x
    rw [B_insert_last L hi]
    have := ih x
    have := h.nonneg i (dbl R x)
    linarith

lemma delta_nonneg [Fintype ι] (h : Positivity L) (x : ι → ℕ) : 0 ≤ Δ L x := B_nonneg h _ x

/-- **One doubling of a set of directions.** If `B S x ≤ 4^{−(|S|+3)}` then
`B S (dbl S x) ≤ 4^{|S|+1} (B S x)²`.

Induction on `S`. For `S = R ∪ {i}`, `i ∉ R`, `m = |R|`, `Δ = B S x`, `z = x` with `i` doubled, `u = dbl R x`,
`w = dbl R u`:
1. `B R z ≤ Δ` (first-direction identity), so by induction `E := B R (dbl R z) ≤ 4^{m+1} Δ²`;
2. `D i u ≤ Δ` (last-direction identity at `x`);
3. `B S u = 2^m D i u + E ≤ 2^m Δ + 4^{m+1} Δ²` (first-direction identity at `u`; `u` with `i` doubled is
   `dbl R z`): this is the linear bound on the box defect at the partially doubled box, the step that in two
   directions reads `q(4n, w) ≤ 2Δ + 4Δ²`;
4. `D i w ≤ B S u` (last-direction identity at `u`), at most `1/4`, so squaring in direction `i` bounds
   `D i (w with i doubled) = D i (dbl R (dbl S x))` by `4 (2^m Δ + Δ/64)²`;
5. `B S (dbl S x) = 2 B R (dbl S x) + D i (dbl R (dbl S x)) = 2E + …` (last-direction identity), at most
   `(8 + 4 (1 + 1/64)²) 4^m Δ² ≤ 4^{m+2} Δ²`. -/
theorem box_double (h : Positivity L) (S : Finset ι) :
    ∀ x, B L S x ≤ (1 / 4 : ℝ) ^ (S.card + 3) → B L S (dbl S x) ≤ 4 ^ (S.card + 1) * B L S x ^ 2 := by
  induction S using Finset.induction_on with
  | empty => intro x _; simp [B_empty]
  | insert i R hi ih =>
    intro x hx
    rw [card_insert_of_notMem hi] at hx ⊢
    set m := R.card with hm
    set Δ0 := B L (insert i R) x with hΔ0def
    have hΔ0 : 0 ≤ Δ0 := B_nonneg h _ x
    set z := Function.update x i (2 * x i) with hz
    set u := dbl R x with hu
    set w := dbl R u with hw
    -- numbers
    set P : ℝ := (2 : ℝ) ^ m with hP
    set t : ℝ := (4 : ℝ) ^ (m + 1) with ht
    have hP1 : 1 ≤ P := one_le_pow₀ (by norm_num)
    have htP : t = 4 * P ^ 2 := by
      rw [ht, hP, pow_succ, show (4 : ℝ) ^ m = ((2 : ℝ) ^ m) ^ 2 by rw [← pow_mul, mul_comm m 2, pow_mul]; norm_num]
      ring
    have hθ : (1 / 4 : ℝ) ^ (m + 1 + 3) * t = 1 / 64 := by
      rw [ht, show m + 1 + 3 = 3 + (m + 1) by omega, pow_add, mul_assoc, ← mul_pow]
      norm_num
    have hθm : (1 / 4 : ℝ) ^ (m + 1 + 3) ≤ (1 / 4) ^ (m + 3) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have htΔ : t * Δ0 ≤ 1 / 64 := by
      have : t * Δ0 ≤ t * (1 / 4 : ℝ) ^ (m + 1 + 3) :=
        mul_le_mul_of_nonneg_left hx (by positivity)
      linarith [hθ, mul_comm t ((1 / 4 : ℝ) ^ (m + 1 + 3))]
    -- step 1
    have hb : B L R z ≤ Δ0 := by
      have e := B_insert_first L hi x
      have := h.nonneg i x
      have : 0 ≤ (2 : ℝ) ^ m * D L i x := by positivity
      linarith
    have hb0 : 0 ≤ B L R z := B_nonneg h R z
    have hE := ih z (le_trans hb (le_trans hx hθm))
    have hE' : B L R (dbl R z) ≤ t * Δ0 ^ 2 := by
      have : B L R z ^ 2 ≤ Δ0 ^ 2 := pow_le_pow_left₀ hb0 hb 2
      calc B L R (dbl R z) ≤ t * B L R z ^ 2 := hE
        _ ≤ t * Δ0 ^ 2 := mul_le_mul_of_nonneg_left this (by positivity)
    have hE0 : 0 ≤ B L R (dbl R z) := B_nonneg h R _
    have htΔ2 : t * Δ0 ^ 2 ≤ Δ0 / 64 := by nlinarith
    -- step 2
    have hd : D L i u ≤ Δ0 := by
      have e := B_insert_last L hi x
      have := B_nonneg h R x
      linarith
    have hd0 : 0 ≤ D L i u := h.nonneg i u
    -- step 3
    have hui : u i = x i := dbl_apply_of_not_mem hi x
    have he : B L (insert i R) u = 2 ^ m * D L i u + B L R (dbl R z) := by
      rw [B_insert_first L hi u, hui, hz, dbl_update hi]
    have hSu : B L (insert i R) u ≤ P * Δ0 + Δ0 / 64 := by
      rw [he]
      have : (2 : ℝ) ^ m * D L i u ≤ P * Δ0 := mul_le_mul_of_nonneg_left hd (by positivity)
      linarith
    -- step 4
    have hf : D L i w ≤ B L (insert i R) u := by
      have e := B_insert_last L hi u
      have := B_nonneg h R u
      linarith
    have hw0 : 0 ≤ D L i w := h.nonneg i w
    have hDw : D L i w ≤ P * Δ0 + Δ0 / 64 := le_trans hf hSu
    have hPΔ : P * Δ0 ≤ 1 / 256 := by
      have hPP : P ≤ P ^ 2 := by nlinarith
      have : P * Δ0 ≤ P ^ 2 * Δ0 := mul_le_mul_of_nonneg_right hPP hΔ0
      have e : t * Δ0 = 4 * (P ^ 2 * Δ0) := by rw [htP]; ring
      linarith
    have ht1 : 1 ≤ t := by rw [htP]; nlinarith
    have hΔ64 : Δ0 ≤ 1 / 64 := by
      have : Δ0 ≤ t * Δ0 := by nlinarith
      linarith
    have hquarter : D L i w ≤ 1 / 4 := by linarith
    have hg := h.sq i w hquarter
    have hwi : w i = x i := by rw [hw, dbl_apply_of_not_mem hi, hui]
    have hh : Function.update w i (2 * w i) = dbl R (dbl (insert i R) x) := by
      rw [dbl_insert' hi, ← hz, hz, dbl_update hi, dbl_update hi, hwi]
    rw [hh] at hg
    -- step 5
    have ha := B_insert_last L hi (dbl (insert i R) x)
    have hy : dbl (insert i R) x = dbl R z := dbl_insert' hi x
    have hsq : D L i w ^ 2 ≤ (P * Δ0 + Δ0 / 64) ^ 2 := pow_le_pow_left₀ hw0 hDw 2
    have h16 : (4 : ℝ) ^ (m + 1 + 1) = 16 * P ^ 2 := by
      rw [pow_succ, ← ht, htP]; ring
    rw [ha, h16]
    have hBR : B L R (dbl (insert i R) x) ≤ 4 * P ^ 2 * Δ0 ^ 2 := by rw [hy, ← htP]; exact hE'
    have key : 4 * (P * Δ0 + Δ0 / 64) ^ 2 ≤ 8 * P ^ 2 * Δ0 ^ 2 := by
      have e : 4 * (P * Δ0 + Δ0 / 64) ^ 2 = 4 * (P + 1 / 64) ^ 2 * Δ0 ^ 2 := by ring
      rw [e]
      have : 4 * (P + 1 / 64) ^ 2 ≤ 8 * P ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
    linarith

/-- **One doubling of every direction.** With `d = |ι|` and `θ_d = 4^{−(d+3)}`: if `Δ L x ≤ θ_d` then
`Δ L (2x) ≤ 4^{d+1} (Δ L x)²`. For `d = 2` this is `2⁻¹⁰` and `64`; for `d = 4`, `2⁻¹⁴` and `1024`. -/
theorem delta_double [Fintype ι] (h : Positivity L) (x : ι → ℕ)
    (hΔ : Δ L x ≤ (1 / 4 : ℝ) ^ (Fintype.card ι + 3)) :
    Δ L (fun j => 2 * x j) ≤ 4 ^ (Fintype.card ι + 1) * Δ L x ^ 2 := by
  have := box_double h univ x (by rw [card_univ]; exact hΔ)
  rw [dbl_univ, card_univ] at this
  exact this

/-- The threshold times the constant is `1/16`. -/
lemma threshold_mul_const (d : ℕ) : (1 / 4 : ℝ) ^ (d + 3) * 4 ^ (d + 1) = 1 / 16 := by
  rw [show d + 3 = 2 + (d + 1) by omega, pow_add, mul_assoc, ← mul_pow]
  norm_num

/-- **Repeated doubling.** If `Δ L x ≤ 4^{−(d+3)}`, then `Δ L (2ᵏx) ≤ 4^{−(d+1)} (1/16)^{2ᵏ}` for every `k`. -/
theorem delta_iterate [Fintype ι] (h : Positivity L) (x : ι → ℕ)
    (hΔ : Δ L x ≤ (1 / 4 : ℝ) ^ (Fintype.card ι + 3)) (k : ℕ) :
    Δ L (fun j => 2 ^ k * x j) ≤ (1 / 4 : ℝ) ^ (Fintype.card ι + 1) * (1 / 16 : ℝ) ^ (2 ^ k) := by
  set d := Fintype.card ι
  set C : ℝ := (4 : ℝ) ^ (d + 1) with hC
  have hC0 : 0 < C := by positivity
  have hCi : (1 / 4 : ℝ) ^ (d + 1) * C = 1 := by rw [hC, ← mul_pow]; norm_num
  have hθC := threshold_mul_const d
  have key : ∀ k : ℕ, C * Δ L (fun j => 2 ^ k * x j) ≤ (1 / 16 : ℝ) ^ (2 ^ k) := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero, one_mul, pow_one]
      have : C * Δ L x ≤ C * (1 / 4 : ℝ) ^ (d + 3) := mul_le_mul_of_nonneg_left hΔ hC0.le
      have e : (fun j => x j) = x := rfl
      rw [e]
      linarith [mul_comm C ((1 / 4 : ℝ) ^ (d + 3))]
    | succ k ih =>
      have hk0 := delta_nonneg h (fun j => 2 ^ k * x j)
      have h16 : (1 / 16 : ℝ) ^ (2 ^ k) ≤ 1 / 16 := by
        calc (1 / 16 : ℝ) ^ (2 ^ k) ≤ (1 / 16 : ℝ) ^ 1 :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.one_le_two_pow)
          _ = 1 / 16 := pow_one _
      have hsmall : Δ L (fun j => 2 ^ k * x j) ≤ (1 / 4 : ℝ) ^ (d + 3) := by
        by_contra hc
        have : C * (1 / 4 : ℝ) ^ (d + 3) < C * Δ L (fun j => 2 ^ k * x j) :=
          mul_lt_mul_of_pos_left (not_le.mp hc) hC0
        linarith [mul_comm C ((1 / 4 : ℝ) ^ (d + 3))]
      have hstep := delta_double h (fun j => 2 ^ k * x j) hsmall
      have e : (fun j => 2 * (2 ^ k * x j)) = (fun j => 2 ^ (k + 1) * x j) := by
        funext j; ring
      rw [e] at hstep
      have hsq : (C * Δ L (fun j => 2 ^ k * x j)) ^ 2 ≤ ((1 / 16 : ℝ) ^ (2 ^ k)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) ih 2
      have hpow : ((1 / 16 : ℝ) ^ (2 ^ k)) ^ 2 = (1 / 16 : ℝ) ^ (2 ^ (k + 1)) := by
        rw [← pow_mul, pow_succ]
      rw [hpow] at hsq
      have : C * Δ L (fun j => 2 ^ (k + 1) * x j) ≤ (C * Δ L (fun j => 2 ^ k * x j)) ^ 2 := by
        have := mul_le_mul_of_nonneg_left hstep hC0.le
        nlinarith
      linarith
  have hk := key k
  have : (1 / 4 : ℝ) ^ (d + 1) * (C * Δ L (fun j => 2 ^ k * x j)) ≤
      (1 / 4 : ℝ) ^ (d + 1) * (1 / 16 : ℝ) ^ (2 ^ k) :=
    mul_le_mul_of_nonneg_left hk (by positivity)
  rw [← mul_assoc, hCi, one_mul] at this
  exact this

/-- The defect in one direction is at most the box defect. -/
lemma D_le_delta [Fintype ι] (h : Positivity L) (i₀ : ι) (x : ι → ℕ) : D L i₀ x ≤ Δ L x := by
  have hu : (univ : Finset ι) = insert i₀ (univ.erase i₀) := (insert_erase (mem_univ i₀)).symm
  have e := B_insert_first L (notMem_erase i₀ (univ : Finset ι)) x
  rw [← hu] at e
  have h1 := B_nonneg h (univ.erase i₀) (Function.update x i₀ (2 * x i₀))
  have h2 := h.nonneg i₀ x
  have h3 : (1 : ℝ) ≤ 2 ^ (univ.erase i₀).card := one_le_pow₀ (by norm_num)
  have : D L i₀ x ≤ 2 ^ (univ.erase i₀).card * D L i₀ x := by nlinarith
  unfold Δ
  linarith

/-- **The gap at every larger volume.** Fix a time direction `i₀`. Let `r x` be the ratio of the second to the
first eigenvalue of the transfer operator in direction `i₀` at periods `x`, with `r x ^ (x i₀) ≤ 2 D L i₀ x`
whenever `D L i₀ x ≤ 1/4`. If the cube of side `n` has `Δ ≤ 4^{−(d+3)}`, then at the cube of side `2ᵏn`,
`r ≤ exp(−log 16 / n)` for every `k`. -/
theorem gap_of_delta [Fintype ι] (h : Positivity L) (i₀ : ι) (r : (ι → ℕ) → ℝ) (hr0 : ∀ x, 0 ≤ r x)
    (hr : ∀ x, D L i₀ x ≤ 1 / 4 → r x ^ (x i₀) ≤ 2 * D L i₀ x) (n : ℕ) (hn : 0 < n)
    (hΔ : Δ L (fun _ => n) ≤ (1 / 4 : ℝ) ^ (Fintype.card ι + 3)) (k : ℕ) :
    r (fun _ => 2 ^ k * n) ≤ Real.exp (-Real.log 16 / n) := by
  have hit := delta_iterate h (fun _ => n) hΔ k
  have hD := D_le_delta h i₀ (fun _ : ι => 2 ^ k * n)
  have hq : (1 / 4 : ℝ) ^ (Fintype.card ι + 1) ≤ 1 / 4 := by
    calc (1 / 4 : ℝ) ^ (Fintype.card ι + 1) ≤ (1 / 4) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1 / 4 := pow_one _
  have hs0 : (0 : ℝ) ≤ (1 / 16 : ℝ) ^ (2 ^ k) := by positivity
  have hs1 : (1 / 16 : ℝ) ^ (2 ^ k) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hprod : (1 / 4 : ℝ) ^ (Fintype.card ι + 1) * (1 / 16 : ℝ) ^ (2 ^ k) ≤
      1 / 4 * (1 / 16 : ℝ) ^ (2 ^ k) := mul_le_mul_of_nonneg_right hq hs0
  have hp4 : D L i₀ (fun _ => 2 ^ k * n) ≤ 1 / 4 := by linarith
  have h1 : r (fun _ => 2 ^ k * n) ^ (2 ^ k * n) ≤ (1 / 16 : ℝ) ^ (2 ^ k) := by
    have : r (fun _ => 2 ^ k * n) ^ (2 ^ k * n) ≤ 2 * D L i₀ (fun _ => 2 ^ k * n) := hr _ hp4
    linarith
  have hexp : Real.exp (-Real.log 16 / n) ^ (2 ^ k * n) = (1 / 16 : ℝ) ^ (2 ^ k) := by
    rw [← Real.exp_nat_mul]
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have e : ((2 ^ k * n : ℕ) : ℝ) * (-Real.log 16 / n) = (2 ^ k : ℕ) * Real.log (1 / 16) := by
      rw [one_div, Real.log_inv]
      push_cast
      field_simp
    rw [e, Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [← hexp] at h1
  have hm : 2 ^ k * n ≠ 0 := Nat.mul_ne_zero (pow_ne_zero _ two_ne_zero) hn.ne'
  exact (pow_le_pow_iff_left₀ (hr0 _) (Real.exp_pos _).le hm).mp h1

/-! ### Two directions: the statement of `TraceDoubling` -/

/-- A function of two periods as a function on `Fin 2 → ℕ`. -/
def ofTwo (L2 : ℕ → ℕ → ℝ) : (Fin 2 → ℕ) → ℝ := fun x => L2 (x 0) (x 1)

lemma D_ofTwo_zero (L2 : ℕ → ℕ → ℝ) (x : Fin 2 → ℕ) :
    D (ofTwo L2) 0 x = TraceDoubling.p L2 (x 0) (x 1) := by
  simp [D, ofTwo, TraceDoubling.p, Function.update]

lemma D_ofTwo_one (L2 : ℕ → ℕ → ℝ) (x : Fin 2 → ℕ) :
    D (ofTwo L2) 1 x = TraceDoubling.q L2 (x 0) (x 1) := by
  simp [D, ofTwo, TraceDoubling.q, Function.update]

lemma delta_ofTwo (L2 : ℕ → ℕ → ℝ) (x : Fin 2 → ℕ) :
    Δ (ofTwo L2) x = TraceDoubling.Δ L2 (x 0) (x 1) := by
  rw [delta_eq]
  simp [ofTwo, TraceDoubling.Δ]
  norm_num

/-- The two-direction positivity input gives the one here. -/
lemma positivity_ofTwo {L2 : ℕ → ℕ → ℝ} (h : TraceDoubling.Positivity L2) : Positivity (ofTwo L2) where
  nonneg i x := by
    fin_cases i
    · rw [show ((⟨0, by norm_num⟩ : Fin 2)) = 0 from rfl, D_ofTwo_zero]; exact h.p_nonneg _ _
    · rw [show ((⟨1, by norm_num⟩ : Fin 2)) = 1 from rfl, D_ofTwo_one]; exact h.q_nonneg _ _
  sq i x hx := by
    fin_cases i
    · simp only [show ((⟨0, by norm_num⟩ : Fin 2)) = 0 from rfl, D_ofTwo_zero] at hx ⊢
      have := h.p_sq _ _ hx
      simpa [Function.update] using this
    · simp only [show ((⟨1, by norm_num⟩ : Fin 2)) = 1 from rfl, D_ofTwo_one] at hx ⊢
      have := h.q_sq _ _ hx
      simpa [Function.update] using this

/-- **At two directions the threshold and constant are those of `TraceDoubling.delta_double`.** This rederives
`TraceDoubling.delta_double` (threshold `2⁻¹⁰`, constant `64`) from `delta_double` here. -/
theorem delta_double_two {L2 : ℕ → ℕ → ℝ} (h : TraceDoubling.Positivity L2) (n w : ℕ)
    (hΔ : TraceDoubling.Δ L2 n w ≤ 1 / 1024) :
    TraceDoubling.Δ L2 (2 * n) (2 * w) ≤ 64 * TraceDoubling.Δ L2 n w ^ 2 := by
  have hx := delta_double (positivity_ofTwo h) ![n, w]
    (by rw [delta_ofTwo]; simp only [Fintype.card_fin]; norm_num; simpa using hΔ)
  rw [delta_ofTwo, delta_ofTwo] at hx
  simp only [Fintype.card_fin] at hx
  norm_num at hx
  simpa using hx

/-! ### Four directions -/

/-- **Four directions.** For `L` a function of four periods satisfying `Positivity`: if
`16 L x − L (2x) ≤ 2⁻¹⁴` then `16 L (2x) − L (4x) ≤ 1024 (16 L x − L (2x))²`. -/
theorem delta_double_four {L4 : (Fin 4 → ℕ) → ℝ} (h : Positivity L4) (x : Fin 4 → ℕ)
    (hΔ : 16 * L4 x - L4 (fun j => 2 * x j) ≤ 1 / 16384) :
    16 * L4 (fun j => 2 * x j) - L4 (fun j => 2 * (2 * x j)) ≤
      1024 * (16 * L4 x - L4 (fun j => 2 * x j)) ^ 2 := by
  have e : ∀ y : Fin 4 → ℕ, Δ L4 y = 16 * L4 y - L4 (fun j => 2 * y j) := by
    intro y; rw [delta_eq, Fintype.card_fin]; norm_num
  have := delta_double h x (by rw [e, Fintype.card_fin]; norm_num; linarith)
  rw [e, e, Fintype.card_fin] at this
  norm_num at this ⊢
  exact this

/-- **Four directions, repeated.** If `16 L x − L (2x) ≤ 2⁻¹⁴`, then
`16 L (2ᵏx) − L (2ᵏ⁺¹x) ≤ (1/1024) (1/16)^{2ᵏ}` for every `k`. -/
theorem delta_iterate_four {L4 : (Fin 4 → ℕ) → ℝ} (h : Positivity L4) (x : Fin 4 → ℕ)
    (hΔ : 16 * L4 x - L4 (fun j => 2 * x j) ≤ 1 / 16384) (k : ℕ) :
    16 * L4 (fun j => 2 ^ k * x j) - L4 (fun j => 2 * (2 ^ k * x j)) ≤
      1 / 1024 * (1 / 16 : ℝ) ^ (2 ^ k) := by
  have e : ∀ y : Fin 4 → ℕ, Δ L4 y = 16 * L4 y - L4 (fun j => 2 * y j) := by
    intro y; rw [delta_eq, Fintype.card_fin]; norm_num
  have := delta_iterate h x (by rw [e, Fintype.card_fin]; norm_num; linarith) k
  rw [e, Fintype.card_fin] at this
  norm_num at this ⊢
  exact this

end YangMills.TraceDoublingFour

#print axioms YangMills.TraceDoublingFour.box_double
#print axioms YangMills.TraceDoublingFour.delta_double
#print axioms YangMills.TraceDoublingFour.delta_iterate
#print axioms YangMills.TraceDoublingFour.gap_of_delta
#print axioms YangMills.TraceDoublingFour.delta_double_two
#print axioms YangMills.TraceDoublingFour.delta_double_four
#print axioms YangMills.TraceDoublingFour.delta_iterate_four
