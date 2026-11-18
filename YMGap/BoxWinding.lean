import YMGap.SpaceTick
import YMGap.BlockRoute

/-!
# The box recursion for a factor `b` in every direction (2026-11-18)

Tom, 2026-11-18, to "Write the box recursion for an odd factor next?": "Yes, write it". Rewritten the same day
(Tom: "Yes, rewrite it") once their blocks were read: every block of theirs exceeds 65,536 (`BoxDoor.block_gt`), and
the first version had the threshold `1/(64 b^{b d})`, which at such a block is below `10^{−1,262,000}`.

`TraceDoublingFour.lean` is the recursion for doubling every period. Their lattices have sides four times odd
numbers and grow by odd blocks (`YM/Lattice/Scale.lean`), so doubling does not follow them. This file is the
recursion for any factor `b ≥ 2`, in the variable in which its constant is a power of `b`.

## The variable

`L x` is the logarithm of the partition function of the torus with periods `x`. The defects are taken **per
copy**: a box wound by `b` in `m` directions is `b^m` copies of the box, so

* `u b L i x = L x − L (x with period i times b) / b` (`= W / b`),
* `Nb b L S x = L x − L (mulS b S x) / b^{|S|}` (`= Bb / b^{|S|}`),
* `nd b L x = L x − L (b x) / b^d` (`= Δb / b^d`).

`Nb_insert_first`, `Nb_insert_last`: the telescoping identities per copy.

## What is here

**1. The recursion** (no measure, no operator; any finite set of directions).

* `WindPositivity b L`: every winding defect is nonnegative, and per copy it gains the power `b` when its own
  direction is wound once more, `u ≤ 1/4 ⟹ u ≤ (4u)^b`. The constant has no `b`.
* `u_le_Nb`, `Nb_erase_le`, `Nb_step`, `Nb_grow`: a one-direction defect with the other `|S| − 1` directions wound
  is at most `b^{|S|−1}` times the box defect (the cross-section is that much larger); winding one direction of a
  box multiplies its box defect by at most `3b`.
* **`box_wind`**: with `κ = 4 · 3^{|S|−1} · b^{2(|S|−1)}` (`kap`), `κ · Nb S x ≤ 1` gives
  `Nb S (mulS S x) ≤ 2 (κ · Nb S x)^b`.
* `theta d b = 1/(K_d κ) = 1/(64 · 36^{d−1} · b^{2(d−1)})`, the threshold; `K_d = 16 · 12^{d−1}` (`Kd`);
  `four_kap_le`: `4κ ≤ K_d^{b−1}` for every `b ≥ 2`. In four directions `theta 4 b = 1/(2985984 b⁶)`.
* **`nd_wind_sharp`**, **`nd_wind`**, `nd_wind_mono`, **`nd_wind_iterate`**: `nd x ≤ θ ρ` with `0 ≤ ρ ≤ 1` gives
  `nd (b x) ≤ 2 (ρ/K_d)^b ≤ θ ρ^b`, and `nd (bᵏ x) ≤ θ ρ^{bᵏ}`. `u_le_nd`: every one-direction defect at a box is
  at most its box defect.
* **`exchange`**: for two factors `b`, `c`, `b^d Δc x + Δb (c x) = c^d Δb x + Δc (b x)`.

**2. The input, for a spectrum.** `wb S b n = b log Z(n) − log Z(bn)`.
`wb_nonneg`; **`log_s_le_wb`**: `(b − 1) log(1 + s(n)) ≤ wb(n)`, `s` the excited trace; `wb_mul_le`:
`wb(bn) ≤ b s(n)^b`; **`wb_pow`**: `wb(n)/b ≤ 3/10` gives `wb(bn)/b ≤ (4 wb(n)/b)^b`.

**3. The input, for any transfer kernel.** `wind μ T b N = b log Z(N) − log Z(bN)` for the cyclic integrals.
`wind_nonneg`, **`wind_pow`** (per copy, from `1/4` down, the threshold included), **`dfc_le_wind`** (the doubling
defect is at most `2(e^{wind/(b−1)} − 1)`), and the line `lineL` of `SpaceTick` with both properties at every
period (`lineL_wind_nonneg`, `lineL_wind_pow`).

## Why a power of `b` remains

The one-direction law `s(bn) ≤ s(n)^b` is the inequality between the `ℓ^b` and `ℓ^1` norms of the excited
spectrum. It loses the multiplicity of the excited states to the power `b − 1`, and the multiplicity grows with
the cross-section. In the telescoping of `Nb S (mulS S x)` the law is applied at boxes whose cross-section has been
wound up to twice in each other direction, so the excited trace there is up to `b^{2(|S|−1)}` times that of `x`:
that is the power in `κ`. This proof does not remove it, and it is not shown here that no argument from positivity
and this law can; a law that keeps the multiplicity would. What the rewrite removes is the exponent `b` on it: the
threshold falls like `b^{−2(d−1)}` where it fell like `b^{−b d}`.

## What is not here

The change of factor is in `FactorChange.lean`; the recursion along changing blocks and the inputs on their
lattice in `TorusWinding.lean`, `TorusFactor.lean`; the door in `BoxDoor.lean`.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.BoxWinding

open Finset

/-! ### The recursion -/

section Recursion

variable {ι : Type*} [DecidableEq ι]

/-- The periods `x` with the periods of the directions in `S` multiplied by `b`. -/
def mulS (b : ℕ) (S : Finset ι) (x : ι → ℕ) : ι → ℕ := fun j => if j ∈ S then b * x j else x j

lemma mulS_empty (b : ℕ) (x : ι → ℕ) : mulS b ∅ x = x := by
  funext j; simp [mulS]

lemma mulS_apply_of_not_mem (b : ℕ) {R : Finset ι} {i : ι} (hi : i ∉ R) (x : ι → ℕ) : mulS b R x i = x i := by
  simp [mulS, hi]

lemma mulS_update (b : ℕ) {R : Finset ι} {i : ι} (hi : i ∉ R) (x : ι → ℕ) (v : ℕ) :
    mulS b R (Function.update x i v) = Function.update (mulS b R x) i v := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [mulS, hi]
  · simp [mulS, Function.update_of_ne hj]

lemma mulS_insert (b : ℕ) {R : Finset ι} {i : ι} (hi : i ∉ R) (x : ι → ℕ) :
    mulS b (insert i R) x = Function.update (mulS b R x) i (b * x i) := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [mulS]
  · simp [mulS, hj]

lemma mulS_insert' (b : ℕ) {R : Finset ι} {i : ι} (hi : i ∉ R) (x : ι → ℕ) :
    mulS b (insert i R) x = mulS b R (Function.update x i (b * x i)) := by
  rw [mulS_insert b hi, mulS_update b hi]

lemma mulS_univ [Fintype ι] (b : ℕ) (x : ι → ℕ) : mulS b univ x = fun j => b * x j := by
  funext j; simp [mulS]

variable (b : ℕ) (L : (ι → ℕ) → ℝ)

/-- The defect of winding the direction `i` by `b`. -/
def W (i : ι) (x : ι → ℕ) : ℝ := b * L x - L (Function.update x i (b * x i))

/-- The defect of multiplying the periods of the directions in `S` by `b`. -/
def Bb (S : Finset ι) (x : ι → ℕ) : ℝ := (b : ℝ) ^ S.card * L x - L (mulS b S x)

/-- The defect of multiplying every period by `b`: `b^d L x − L (b x)`. -/
def Δb [Fintype ι] (x : ι → ℕ) : ℝ := Bb b L univ x

lemma deltab_eq [Fintype ι] (x : ι → ℕ) :
    Δb b L x = (b : ℝ) ^ Fintype.card ι * L x - L (fun j => b * x j) := by
  simp [Δb, Bb, mulS_univ, card_univ]

lemma Bb_empty (x : ι → ℕ) : Bb b L ∅ x = 0 := by
  simp [Bb, mulS_empty]

/-- **Telescoping, the new direction last.** -/
lemma Bb_insert_last {R : Finset ι} {i : ι} (hi : i ∉ R) (x : ι → ℕ) :
    Bb b L (insert i R) x = b * Bb b L R x + W b L i (mulS b R x) := by
  unfold Bb W
  rw [card_insert_of_notMem hi, mulS_insert b hi, mulS_apply_of_not_mem b hi, pow_succ]
  ring

/-- **Telescoping, the new direction first.** -/
lemma Bb_insert_first {R : Finset ι} {i : ι} (hi : i ∉ R) (x : ι → ℕ) :
    Bb b L (insert i R) x = (b : ℝ) ^ R.card * W b L i x + Bb b L R (Function.update x i (b * x i)) := by
  unfold Bb W
  rw [card_insert_of_notMem hi, mulS_insert' b hi, pow_succ]
  ring

/-- The defect of winding the direction `i` by `b`, per copy: `L x − L (x with period i times b) / b`. -/
def u (i : ι) (x : ι → ℕ) : ℝ := W b L i x / b

/-- The defect of multiplying the periods of the directions in `S` by `b`, per copy:
`L x − L (mulS b S x) / b^{|S|}`. -/
def Nb (S : Finset ι) (x : ι → ℕ) : ℝ := Bb b L S x / (b : ℝ) ^ S.card

/-- The defect of multiplying every period by `b`, per copy: `L x − L (b x) / b^d`. -/
def nd [Fintype ι] (x : ι → ℕ) : ℝ := Nb b L univ x

lemma Nb_empty (x : ι → ℕ) : Nb b L ∅ x = 0 := by
  simp [Nb, Bb_empty]

/-- **The positivity input for the factor `b`.** Every winding defect is nonnegative, and per copy it gains the
power `b` when its own direction is wound once more: `u ≤ 1/4` gives `u ≤ (4u)^b`, with no `b` in the constant. -/
structure WindPositivity : Prop where
  nonneg : ∀ i x, 0 ≤ W b L i x
  pow : ∀ i x, u b L i x ≤ 1 / 4 → u b L i (Function.update x i (b * x i)) ≤ (4 * u b L i x) ^ b

variable {b L}

lemma nd_eq [Fintype ι] (hb : 0 < b) (x : ι → ℕ) :
    nd b L x = L x - L (fun j => b * x j) / (b : ℝ) ^ Fintype.card ι := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hp : (0 : ℝ) < (b : ℝ) ^ Fintype.card ι := pow_pos hbR _
  unfold nd Nb Bb
  rw [mulS_univ, card_univ, sub_div, mul_div_cancel_left₀ _ hp.ne']

lemma deltab_eq_nd [Fintype ι] (hb : 0 < b) (x : ι → ℕ) :
    Δb b L x = (b : ℝ) ^ Fintype.card ι * nd b L x := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hp : (0 : ℝ) < (b : ℝ) ^ Fintype.card ι := pow_pos hbR _
  unfold nd Nb Δb
  rw [card_univ, mul_div_cancel₀ _ hp.ne']

/-- **Telescoping per copy, the new direction first.** -/
lemma Nb_insert_first (hb : 0 < b) {R : Finset ι} {i : ι} (hi : i ∉ R) (x : ι → ℕ) :
    Nb b L (insert i R) x = u b L i x + Nb b L R (Function.update x i (b * x i)) / b := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hp : (0 : ℝ) < (b : ℝ) ^ R.card := pow_pos hbR _
  unfold Nb u
  rw [Bb_insert_first b L hi, card_insert_of_notMem hi, pow_succ]
  field_simp

/-- **Telescoping per copy, the new direction last.** -/
lemma Nb_insert_last (hb : 0 < b) {R : Finset ι} {i : ι} (hi : i ∉ R) (x : ι → ℕ) :
    Nb b L (insert i R) x = Nb b L R x + u b L i (mulS b R x) / (b : ℝ) ^ R.card := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hp : (0 : ℝ) < (b : ℝ) ^ R.card := pow_pos hbR _
  unfold Nb u
  rw [Bb_insert_last b L hi, card_insert_of_notMem hi, pow_succ]
  field_simp

lemma Bb_nonneg (h : WindPositivity b L) (S : Finset ι) : ∀ x, 0 ≤ Bb b L S x := by
  induction S using Finset.induction_on with
  | empty => intro x; rw [Bb_empty]
  | insert i R hi ih =>
    intro x
    rw [Bb_insert_last b L hi]
    have h1 := ih x
    have h2 := h.nonneg i (mulS b R x)
    have h3 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
    nlinarith

lemma u_nonneg (h : WindPositivity b L) (i : ι) (x : ι → ℕ) : 0 ≤ u b L i x :=
  div_nonneg (h.nonneg i x) (Nat.cast_nonneg b)

lemma Nb_nonneg (h : WindPositivity b L) (S : Finset ι) (x : ι → ℕ) : 0 ≤ Nb b L S x :=
  div_nonneg (Bb_nonneg h S x) (pow_nonneg (Nat.cast_nonneg b) _)

/-- A one-direction defect, with the other directions of `S` wound, is at most `b^{|S|−1}` times the box defect:
the cross-section is `b^{|S|−1}` times larger. -/
lemma u_le_Nb (hb : 0 < b) (h : WindPositivity b L) {S : Finset ι} {i : ι} (hi : i ∈ S) (x : ι → ℕ) :
    u b L i (mulS b (S.erase i) x) ≤ (b : ℝ) ^ (S.card - 1) * Nb b L S x := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have e := Nb_insert_last (L := L) hb (notMem_erase i S) x
  rw [insert_erase hi, card_erase_of_mem hi] at e
  have h1 := Nb_nonneg h (S.erase i) x
  have hp : (0 : ℝ) < (b : ℝ) ^ (S.card - 1) := pow_pos hbR _
  have h2 : u b L i (mulS b (S.erase i) x) / (b : ℝ) ^ (S.card - 1) ≤ Nb b L S x := by linarith
  have h3 := (div_le_iff₀ hp).mp h2
  linarith

/-- The box defect of the other directions, after `i` is wound, is at most `b` times the box defect. -/
lemma Nb_erase_le (hb : 0 < b) (h : WindPositivity b L) {S : Finset ι} {i : ι} (hi : i ∈ S) (x : ι → ℕ) :
    Nb b L (S.erase i) (Function.update x i (b * x i)) ≤ (b : ℝ) * Nb b L S x := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have e := Nb_insert_first (L := L) hb (notMem_erase i S) x
  rw [insert_erase hi] at e
  have h1 := u_nonneg h i x
  have h2 : Nb b L (S.erase i) (Function.update x i (b * x i)) / (b : ℝ) ≤ Nb b L S x := by linarith
  have h3 := (div_le_iff₀ hbR).mp h2
  linarith

/-- **Winding one direction of a box multiplies its box defect by at most `3b`**, below the threshold. The
defect is extensive in the period (the factor `b`); the remainder is the gain of the one-direction law. -/
lemma Nb_step (hb : 2 ≤ b) (h : WindPositivity b L) {S : Finset ι} {i : ι} (hi : i ∈ S) (c : ι → ℕ)
    (hc : 4 * (b : ℝ) ^ (S.card - 1) * Nb b L S c ≤ 1) :
    Nb b L S (Function.update c i (b * c i)) ≤ 3 * (b : ℝ) * Nb b L S c := by
  have hb0 : 0 < b := by omega
  have hbR : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hiR : i ∉ S.erase i := notMem_erase i S
  have ht0 := Nb_nonneg h S c
  have hp : (0 : ℝ) < (b : ℝ) ^ (S.card - 1) := pow_pos (by linarith) _
  have e := Nb_insert_last (L := L) hb0 hiR (Function.update c i (b * c i))
  rw [insert_erase hi, card_erase_of_mem hi] at e
  have h1 := Nb_erase_le hb0 h hi c
  have ew : mulS b (S.erase i) (Function.update c i (b * c i))
      = Function.update (mulS b (S.erase i) c) i (b * mulS b (S.erase i) c i) := by
    rw [mulS_update b hiR, mulS_apply_of_not_mem b hiR]
  rw [ew] at e
  have h2 := u_le_Nb hb0 h hi c
  have h3 : u b L i (mulS b (S.erase i) c) ≤ 1 / 4 := by linarith
  have h4 := h.pow i (mulS b (S.erase i) c) h3
  have hu0 := u_nonneg h i (mulS b (S.erase i) c)
  have hq0 : 0 ≤ 4 * u b L i (mulS b (S.erase i) c) := by linarith
  have hq1 : 4 * u b L i (mulS b (S.erase i) c) ≤ 1 := by linarith
  have h5 : (4 * u b L i (mulS b (S.erase i) c)) ^ b ≤ 4 * u b L i (mulS b (S.erase i) c) :=
    pow_le_of_le_one hq0 hq1 (by omega)
  have h6 : u b L i (Function.update (mulS b (S.erase i) c) i (b * mulS b (S.erase i) c i))
      / (b : ℝ) ^ (S.card - 1) ≤ 4 * Nb b L S c := by
    rw [div_le_iff₀ hp]
    linarith
  nlinarith

/-- The constant of one winding of `m` directions: `4 · 3^{m−1} · b^{2(m−1)}`. -/
def kap (b m : ℕ) : ℝ := 4 * 3 ^ (m - 1) * (b : ℝ) ^ (2 * (m - 1))

lemma kap_pos {b : ℕ} (hb : 0 < b) (m : ℕ) : 0 < kap b m := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  unfold kap
  positivity

/-- **Winding a set `T ⊆ S` of directions multiplies the box defect of `S` by at most `(3b)^{|T|}`**, below the
threshold. -/
lemma Nb_grow (hb : 2 ≤ b) (h : WindPositivity b L) (S : Finset ι) (x : ι → ℕ)
    (hx : kap b S.card * Nb b L S x ≤ 1) :
    ∀ T : Finset ι, T ⊆ S → Nb b L S (mulS b T x) ≤ (3 * (b : ℝ)) ^ T.card * Nb b L S x := by
  have hbR : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have ht0 := Nb_nonneg h S x
  intro T
  induction T using Finset.induction_on with
  | empty => intro _; rw [mulS_empty]; simp
  | insert i T hi ih =>
    intro hsub
    have hiS : i ∈ S := hsub (mem_insert_self i T)
    have hTS : T ⊆ S := fun j hj => hsub (mem_insert_of_mem hj)
    have ihT := ih hTS
    have hcard : T.card ≤ S.card - 1 := by
      have := card_le_card hsub
      rw [card_insert_of_notMem hi] at this
      omega
    have h3b : (1 : ℝ) ≤ 3 * (b : ℝ) := by linarith
    have hpk : (3 * (b : ℝ)) ^ T.card ≤ (3 * (b : ℝ)) ^ (S.card - 1) := pow_le_pow_right₀ h3b hcard
    have hc : 4 * (b : ℝ) ^ (S.card - 1) * Nb b L S (mulS b T x) ≤ 1 := by
      have h1 : Nb b L S (mulS b T x) ≤ (3 * (b : ℝ)) ^ (S.card - 1) * Nb b L S x :=
        ihT.trans (mul_le_mul_of_nonneg_right hpk ht0)
      have h2 : 4 * (b : ℝ) ^ (S.card - 1) * Nb b L S (mulS b T x)
          ≤ 4 * (b : ℝ) ^ (S.card - 1) * ((3 * (b : ℝ)) ^ (S.card - 1) * Nb b L S x) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have h3 : 4 * (b : ℝ) ^ (S.card - 1) * ((3 * (b : ℝ)) ^ (S.card - 1) * Nb b L S x)
          = kap b S.card * Nb b L S x := by
        unfold kap; ring
      linarith
    have hstep := Nb_step hb h hiS (mulS b T x) hc
    have e : Function.update (mulS b T x) i (b * mulS b T x i) = mulS b (insert i T) x := by
      rw [mulS_apply_of_not_mem b hi, mulS_insert b hi]
    rw [e] at hstep
    rw [card_insert_of_notMem hi, pow_succ]
    have h4 : 3 * (b : ℝ) * Nb b L S (mulS b T x) ≤ 3 * (b : ℝ) * ((3 * (b : ℝ)) ^ T.card * Nb b L S x) :=
      mul_le_mul_of_nonneg_left ihT (by positivity)
    have h5 : 3 * (b : ℝ) * ((3 * (b : ℝ)) ^ T.card * Nb b L S x)
        = (3 * (b : ℝ)) ^ T.card * (3 * (b : ℝ)) * Nb b L S x := by ring
    linarith

/-- **One winding of a set of directions.** For `b ≥ 2` and `κ = 4 · 3^{|S|−1} · b^{2(|S|−1)}`: if
`κ · Nb S x ≤ 1` then `Nb S (mulS S x) ≤ 2 (κ · Nb S x)^b`. The box defect per copy of the wound box is the sum,
over the directions of `S` in any order, of one-direction defects in which that direction has been wound once;
each gains the power `b` by the one-direction law, applied where the other directions have been wound at most
twice (the factor `b^{2(|S|−1)}`). The threshold is a power of `b`, not `b^{−b|S|}`. -/
theorem box_wind (hb : 2 ≤ b) (h : WindPositivity b L) (S : Finset ι) (x : ι → ℕ)
    (hx : kap b S.card * Nb b L S x ≤ 1) :
    Nb b L S (mulS b S x) ≤ 2 * (kap b S.card * Nb b L S x) ^ b := by
  have hb0 : 0 < b := by omega
  have hbR : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have ht0 := Nb_nonneg h S x
  have hkap0 := (kap_pos hb0 S.card).le
  have hQ0 : 0 ≤ kap b S.card * Nb b L S x := mul_nonneg hkap0 ht0
  have hQb0 : 0 ≤ (kap b S.card * Nb b L S x) ^ b := pow_nonneg hQ0 b
  have key : ∀ R : Finset ι, R ⊆ S →
      Nb b L R (mulS b (S \ R) (mulS b S x)) ≤ 2 * (kap b S.card * Nb b L S x) ^ b := by
    intro R
    induction R using Finset.induction_on with
    | empty => intro _; rw [Nb_empty]; linarith
    | insert i R hi ih =>
      intro hsub
      have hiS : i ∈ S := hsub (mem_insert_self i R)
      have hRS : R ⊆ S := fun j hj => hsub (mem_insert_of_mem hj)
      have ihR := ih hRS
      have hiA : i ∉ S \ insert i R := by simp
      have hAS : S \ insert i R ⊆ S := sdiff_subset
      have hSR : S \ R = insert i (S \ insert i R) := by
        ext j
        simp only [mem_sdiff, mem_insert, not_or]
        constructor
        · rintro ⟨hjS, hjR⟩
          by_cases hji : j = i
          · exact Or.inl hji
          · exact Or.inr ⟨hjS, hji, hjR⟩
        · rintro (rfl | ⟨hjS, -, hjR⟩)
          · exact ⟨hiS, hi⟩
          · exact ⟨hjS, hjR⟩
      have hci : mulS b (S \ insert i R) (mulS b S x) i = mulS b S x i := mulS_apply_of_not_mem b hiA _
      -- the second term of the telescoping is the claim for `R`
      have e2 : Function.update (mulS b (S \ insert i R) (mulS b S x)) i
          (b * mulS b (S \ insert i R) (mulS b S x) i) = mulS b (S \ R) (mulS b S x) := by
        rw [hSR, mulS_insert b hiA, hci]
      rw [Nb_insert_first hb0 hi, e2]
      -- the first term: the direction `i` has been wound once, at the box `w`
      have hwi : mulS b (S.erase i) (mulS b (S \ insert i R) x) i = x i := by
        rw [mulS_apply_of_not_mem b (notMem_erase i S), mulS_apply_of_not_mem b hiA]
      have ecw : mulS b (S \ insert i R) (mulS b S x)
          = Function.update (mulS b (S.erase i) (mulS b (S \ insert i R) x)) i
              (b * mulS b (S.erase i) (mulS b (S \ insert i R) x) i) := by
        funext j
        by_cases hji : j = i
        · subst hji
          rw [Function.update_self, hwi, hci]
          simp [mulS, hiS]
        · rw [Function.update_of_ne hji]
          by_cases hjA : j ∈ S \ insert i R
          · have hjS := hAS hjA
            simp [mulS, hjA, hjS, hji]
          · by_cases hjS : j ∈ S
            · simp [mulS, hjA, hjS, hji]
            · simp [mulS, hjA, hjS, hji]
      have hD := Nb_grow hb h S x hx (S \ insert i R) hAS
      have hAcard : (S \ insert i R).card ≤ S.card - 1 := by
        have h1 : (insert i (S \ insert i R)).card ≤ S.card := by
          rw [← hSR]; exact card_le_card sdiff_subset
        rw [card_insert_of_notMem hiA] at h1
        omega
      have hA1 := u_le_Nb hb0 h hiS (mulS b (S \ insert i R) x)
      have h3b : (1 : ℝ) ≤ 3 * (b : ℝ) := by linarith
      have hpk : (3 * (b : ℝ)) ^ (S \ insert i R).card ≤ (3 * (b : ℝ)) ^ (S.card - 1) :=
        pow_le_pow_right₀ h3b hAcard
      have huw : 4 * u b L i (mulS b (S.erase i) (mulS b (S \ insert i R) x))
          ≤ kap b S.card * Nb b L S x := by
        have h1 : Nb b L S (mulS b (S \ insert i R) x) ≤ (3 * (b : ℝ)) ^ (S.card - 1) * Nb b L S x :=
          hD.trans (mul_le_mul_of_nonneg_right hpk ht0)
        have h2 : (b : ℝ) ^ (S.card - 1) * Nb b L S (mulS b (S \ insert i R) x)
            ≤ (b : ℝ) ^ (S.card - 1) * ((3 * (b : ℝ)) ^ (S.card - 1) * Nb b L S x) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        have h3 : 4 * ((b : ℝ) ^ (S.card - 1) * ((3 * (b : ℝ)) ^ (S.card - 1) * Nb b L S x))
            = kap b S.card * Nb b L S x := by
          unfold kap; ring
        linarith
      have hu0 := u_nonneg h i (mulS b (S.erase i) (mulS b (S \ insert i R) x))
      have huw4 : u b L i (mulS b (S.erase i) (mulS b (S \ insert i R) x)) ≤ 1 / 4 := by linarith
      have hp := h.pow i _ huw4
      rw [← ecw] at hp
      have hpow : (4 * u b L i (mulS b (S.erase i) (mulS b (S \ insert i R) x))) ^ b
          ≤ (kap b S.card * Nb b L S x) ^ b := pow_le_pow_left₀ (by linarith) huw b
      have hdiv : Nb b L R (mulS b (S \ R) (mulS b S x)) / (b : ℝ)
          ≤ 2 * (kap b S.card * Nb b L S x) ^ b / (b : ℝ) :=
        div_le_div_of_nonneg_right ihR (by linarith)
      have hhalf : 2 * (kap b S.card * Nb b L S x) ^ b / (b : ℝ) ≤ (kap b S.card * Nb b L S x) ^ b := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith
      linarith
  have hS := key S (Subset.refl S)
  rwa [Finset.sdiff_self, mulS_empty] at hS

/-! ### The threshold, and repeated winding -/

/-- `K_d = 16 · 12^{d−1}`: the margin under which one winding stays below the threshold of every factor. -/
def Kd (d : ℕ) : ℝ := 16 * 12 ^ (d - 1)

/-- **The threshold of the factor `b` in `d` directions**, for the box defect per copy:
`1/(K_d κ) = 1/(64 · 36^{d−1} · b^{2(d−1)})`. In four directions it is `1/(2985984 b⁶)`. -/
def theta (d b : ℕ) : ℝ := 1 / (Kd d * kap b d)

lemma Kd_ge (d : ℕ) : (16 : ℝ) ≤ Kd d := by
  unfold Kd
  have : (1 : ℝ) ≤ 12 ^ (d - 1) := one_le_pow₀ (by norm_num)
  linarith

lemma kap_ge {b : ℕ} (hb : 1 ≤ b) (m : ℕ) : (4 : ℝ) ≤ kap b m := by
  have hbR : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  unfold kap
  have h1 : (1 : ℝ) ≤ 3 ^ (m - 1) := one_le_pow₀ (by norm_num)
  have h2 : (1 : ℝ) ≤ (b : ℝ) ^ (2 * (m - 1)) := one_le_pow₀ hbR
  nlinarith

lemma theta_pos (d : ℕ) {b : ℕ} (hb : 2 ≤ b) : 0 < theta d b := by
  have := Kd_ge d
  have := kap_pos (by omega : 0 < b) d
  unfold theta
  positivity

lemma theta_le (d : ℕ) {b : ℕ} (hb : 2 ≤ b) : theta d b ≤ 1 / 64 := by
  have h1 := Kd_ge d
  have h2 := kap_ge (by omega : 1 ≤ b) d
  unfold theta
  rw [div_le_div_iff₀ (by nlinarith) (by norm_num)]
  nlinarith

lemma kap_theta (d : ℕ) {b : ℕ} (hb : 2 ≤ b) : kap b d * theta d b = 1 / Kd d := by
  have h1 := Kd_ge d
  have h2 := kap_pos (by omega : 0 < b) d
  unfold theta
  field_simp

lemma three_sq_le (m : ℕ) : 3 * (((m + 2 : ℕ) : ℝ)) ^ 2 ≤ 12 ^ (m + 1) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have e : (12 : ℝ) ^ (m + 1 + 1) = 12 * 12 ^ (m + 1) := by rw [pow_succ]; ring
    rw [e]
    push_cast at ih ⊢
    have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    nlinarith

/-- **The margin covers every factor**: `4 κ(b, d) ≤ K_d^{b−1}` for `b ≥ 2`, with equality at `b = 2`. -/
lemma four_kap_le (d : ℕ) {b : ℕ} (hb : 2 ≤ b) : 4 * kap b d ≤ Kd d ^ (b - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, b = m + 2 := ⟨b - 2, by omega⟩
  have h3 := three_sq_le m
  unfold kap Kd
  have e1 : 4 * (4 * 3 ^ (d - 1) * ((m + 2 : ℕ) : ℝ) ^ (2 * (d - 1)))
      = 16 * (3 * ((m + 2 : ℕ) : ℝ) ^ 2) ^ (d - 1) := by
    rw [mul_pow, ← pow_mul]; ring
  have e2 : (16 * (12 : ℝ) ^ (d - 1)) ^ (m + 2 - 1) = 16 ^ (m + 1) * (12 ^ (m + 1)) ^ (d - 1) := by
    have : m + 2 - 1 = m + 1 := by omega
    rw [this, mul_pow, ← pow_mul, ← pow_mul, mul_comm (d - 1)]
  rw [e1, e2]
  have h4 : (3 * ((m + 2 : ℕ) : ℝ) ^ 2) ^ (d - 1) ≤ ((12 : ℝ) ^ (m + 1)) ^ (d - 1) :=
    pow_le_pow_left₀ (by positivity) h3 _
  have h5 : (16 : ℝ) ≤ 16 ^ (m + 1) := by
    calc (16 : ℝ) = 16 ^ 1 := by norm_num
      _ ≤ 16 ^ (m + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  calc 16 * (3 * ((m + 2 : ℕ) : ℝ) ^ 2) ^ (d - 1)
      ≤ 16 * ((12 : ℝ) ^ (m + 1)) ^ (d - 1) := mul_le_mul_of_nonneg_left h4 (by norm_num)
    _ ≤ 16 ^ (m + 1) * ((12 : ℝ) ^ (m + 1)) ^ (d - 1) := mul_le_mul_of_nonneg_right h5 (by positivity)

lemma nd_nonneg [Fintype ι] (h : WindPositivity b L) (x : ι → ℕ) : 0 ≤ nd b L x := Nb_nonneg h _ x

/-- **One winding of every direction, below the threshold.** If `nd x ≤ θ ρ` with `ρ ≤ 1` then
`nd (b x) ≤ 2 (ρ/K_d)^b`. -/
theorem nd_wind_sharp [Fintype ι] (hb : 2 ≤ b) (h : WindPositivity b L) (x : ι → ℕ) {ρ : ℝ}
    (hρ1 : ρ ≤ 1) (hx : nd b L x ≤ theta (Fintype.card ι) b * ρ) :
    nd b L (fun j => b * x j) ≤ 2 * (ρ / Kd (Fintype.card ι)) ^ b := by
  have hK := Kd_ge (Fintype.card ι)
  have hK0 : 0 < Kd (Fintype.card ι) := by linarith
  have hkap := kap_pos (by omega : 0 < b) (Fintype.card ι)
  have ht0 := nd_nonneg h x
  have hkt : kap b (Fintype.card ι) * nd b L x ≤ ρ / Kd (Fintype.card ι) := by
    have h1 := mul_le_mul_of_nonneg_left hx hkap.le
    rw [← mul_assoc, kap_theta _ hb] at h1
    calc kap b (Fintype.card ι) * nd b L x ≤ 1 / Kd (Fintype.card ι) * ρ := h1
      _ = ρ / Kd (Fintype.card ι) := by ring
  have hρK : ρ / Kd (Fintype.card ι) ≤ 1 := by
    rw [div_le_one hK0]; linarith
  have hbox : nd b L (fun j => b * x j) ≤ 2 * (kap b (Fintype.card ι) * nd b L x) ^ b := by
    have := box_wind hb h univ x (by rw [card_univ]; exact hkt.trans hρK)
    rw [mulS_univ, card_univ] at this
    exact this
  have hpow : (kap b (Fintype.card ι) * nd b L x) ^ b ≤ (ρ / Kd (Fintype.card ι)) ^ b :=
    pow_le_pow_left₀ (mul_nonneg hkap.le ht0) hkt b
  linarith

/-- **One winding of every direction: the power `b`, and still below the threshold.** If `nd x ≤ θ ρ` with
`0 ≤ ρ ≤ 1` then `nd (b x) ≤ θ ρ^b`. -/
theorem nd_wind [Fintype ι] (hb : 2 ≤ b) (h : WindPositivity b L) (x : ι → ℕ) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hx : nd b L x ≤ theta (Fintype.card ι) b * ρ) :
    nd b L (fun j => b * x j) ≤ theta (Fintype.card ι) b * ρ ^ b := by
  have hsharp := nd_wind_sharp hb h x hρ1 hx
  have hK := Kd_ge (Fintype.card ι)
  have hK0 : 0 < Kd (Fintype.card ι) := by linarith
  have hkap := kap_pos (by omega : 0 < b) (Fintype.card ι)
  have h4 := four_kap_le (Fintype.card ι) hb
  have hb1 : b = (b - 1) + 1 := by omega
  have hKb : Kd (Fintype.card ι) ^ b = Kd (Fintype.card ι) ^ (b - 1) * Kd (Fintype.card ι) := by
    nth_rw 1 [hb1]; rw [pow_succ]
  have hKp : 0 < Kd (Fintype.card ι) ^ (b - 1) := pow_pos hK0 _
  have hρb : 0 ≤ ρ ^ b := pow_nonneg hρ0 b
  have hA : 2 / (Kd (Fintype.card ι) ^ (b - 1) * Kd (Fintype.card ι))
      ≤ 1 / (Kd (Fintype.card ι) * kap b (Fintype.card ι)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h4 hK0.le]
  have e1 : 2 * (ρ / Kd (Fintype.card ι)) ^ b
      = ρ ^ b * (2 / (Kd (Fintype.card ι) ^ (b - 1) * Kd (Fintype.card ι))) := by
    rw [div_pow, hKb]; ring
  have e2 : theta (Fintype.card ι) b * ρ ^ b
      = ρ ^ b * (1 / (Kd (Fintype.card ι) * kap b (Fintype.card ι))) := by
    unfold theta; ring
  rw [e2]
  rw [e1] at hsharp
  exact hsharp.trans (mul_le_mul_of_nonneg_left hA hρb)

/-- Below the threshold, one winding of every direction does not raise the box defect per copy. -/
theorem nd_wind_mono [Fintype ι] (hb : 2 ≤ b) (h : WindPositivity b L) (x : ι → ℕ)
    (hx : nd b L x ≤ theta (Fintype.card ι) b) :
    nd b L (fun j => b * x j) ≤ nd b L x ∧ nd b L (fun j => b * x j) ≤ theta (Fintype.card ι) b := by
  have hθ := theta_pos (Fintype.card ι) hb
  have ht0 := nd_nonneg h x
  have hρ0 : 0 ≤ nd b L x / theta (Fintype.card ι) b := div_nonneg ht0 hθ.le
  have hρ1 : nd b L x / theta (Fintype.card ι) b ≤ 1 := by rw [div_le_one hθ]; exact hx
  have e : theta (Fintype.card ι) b * (nd b L x / theta (Fintype.card ι) b) = nd b L x := by
    field_simp
  have hw := nd_wind hb h x hρ0 hρ1 (by rw [e])
  have hpow : (nd b L x / theta (Fintype.card ι) b) ^ b ≤ nd b L x / theta (Fintype.card ι) b :=
    pow_le_of_le_one hρ0 hρ1 (by omega)
  have h1 : theta (Fintype.card ι) b * (nd b L x / theta (Fintype.card ι) b) ^ b ≤ nd b L x := by
    have := mul_le_mul_of_nonneg_left hpow hθ.le
    rw [e] at this
    exact this
  exact ⟨hw.trans h1, (hw.trans h1).trans hx⟩

/-- **Repeated winding.** If `nd x ≤ θ ρ` with `0 ≤ ρ ≤ 1` then `nd (bᵏ x) ≤ θ ρ^{bᵏ}`. -/
theorem nd_wind_iterate [Fintype ι] (hb : 2 ≤ b) (h : WindPositivity b L) (x : ι → ℕ) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hx : nd b L x ≤ theta (Fintype.card ι) b * ρ) (k : ℕ) :
    nd b L (fun j => b ^ k * x j) ≤ theta (Fintype.card ι) b * ρ ^ (b ^ k) := by
  induction k with
  | zero =>
    have e : (fun j => b ^ 0 * x j) = x := by funext j; simp
    rw [e]
    simpa using hx
  | succ k ih =>
    have hstep := nd_wind hb h (fun j => b ^ k * x j) (pow_nonneg hρ0 _) (pow_le_one₀ hρ0 hρ1) ih
    have e : (fun j => b ^ (k + 1) * x j) = fun j => b * (b ^ k * x j) := by
      funext j; ring
    rw [e, pow_succ, pow_mul]
    exact hstep

/-- **Every one-direction defect at a box is at most its box defect**, per copy. -/
theorem u_le_nd [Fintype ι] (hb : 0 < b) (h : WindPositivity b L) (i : ι) (x : ι → ℕ) :
    u b L i x ≤ nd b L x := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hi : i ∉ univ.erase i := by simp
  have e := Nb_insert_first (L := L) hb hi x
  rw [insert_erase (mem_univ i)] at e
  have h1 := Nb_nonneg h (univ.erase i) (Function.update x i (b * x i))
  have h2 : 0 ≤ Nb b L (univ.erase i) (Function.update x i (b * x i)) / (b : ℝ) := div_nonneg h1 hbR.le
  unfold nd
  linarith

lemma deltab_nonneg [Fintype ι] (h : WindPositivity b L) (x : ι → ℕ) : 0 ≤ Δb b L x := Bb_nonneg h _ x

/-- **Every one-direction defect at a box is at most its box defect.** -/
theorem W_le_delta [Fintype ι] (hb : 1 ≤ b) (h : WindPositivity b L) (i : ι) (x : ι → ℕ) :
    W b L i x ≤ Δb b L x := by
  have hi : i ∉ univ.erase i := by simp
  have e := Bb_insert_first b L hi x
  rw [insert_erase (mem_univ i)] at e
  have h1 := Bb_nonneg h (univ.erase i) (Function.update x i (b * x i))
  have h2 := h.nonneg i x
  have hbR : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have h3 : (1 : ℝ) ≤ (b : ℝ) ^ (univ.erase i).card := one_le_pow₀ hbR
  unfold Δb
  nlinarith

/-- **Two factors.** `b^d Δc x + Δb (c x) = c^d Δb x + Δc (b x)`: both sides are `(bc)^d L x − L (bc x)`. -/
theorem exchange [Fintype ι] (b c : ℕ) (L : (ι → ℕ) → ℝ) (x : ι → ℕ) :
    (b : ℝ) ^ Fintype.card ι * Δb c L x + Δb b L (fun j => c * x j)
      = (c : ℝ) ^ Fintype.card ι * Δb b L x + Δb c L (fun j => b * x j) := by
  rw [deltab_eq, deltab_eq, deltab_eq, deltab_eq]
  have e : (fun j => b * (c * x j)) = fun j => c * (b * x j) := by funext j; ring
  rw [e]
  ring

end Recursion

/-! ### The input, for a spectrum -/

section Spectrum

open YangMills.TraceConcentration YangMills.BlockRoute

variable {κ : Type*} [Fintype κ] (S : Spectrum κ)

/-- The defect of winding the period by `b`: `b log Z(n) − log Z(bn)`. -/
def wb (b n : ℕ) : ℝ := b * Real.log (S.Z n) - Real.log (S.Z (b * n))

lemma Z_mul_le_pow (b n : ℕ) (hb : 1 ≤ b) : S.Z (b * n) ≤ S.Z n ^ b := by
  have h := sum_pow_le_pow_sum univ (fun i => S.lam i ^ n) (fun i _ => pow_nonneg (S.nonneg i) n) b hb
  unfold Spectrum.Z
  calc ∑ i, S.lam i ^ (b * n) = ∑ i, (S.lam i ^ n) ^ b :=
        Finset.sum_congr rfl fun i _ => by rw [pow_mul']
    _ ≤ (∑ i, S.lam i ^ n) ^ b := h

lemma Z_mul_le_top (b n : ℕ) (hb : 1 ≤ b) : S.Z (b * n) ≤ S.lam S.top ^ ((b - 1) * n) * S.Z n := by
  unfold Spectrum.Z
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have e : b * n = (b - 1) * n + n := by
    have : b = (b - 1) + 1 := by omega
    nth_rw 1 [this]
    ring
  rw [e, pow_add]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (S.nonneg i) (S.le_top i) _) (pow_nonneg (S.nonneg i) n)

theorem wb_nonneg (b n : ℕ) (hb : 1 ≤ b) : 0 ≤ wb S b n := by
  have h := Real.log_le_log (S.Z_pos (b * n)) (Z_mul_le_pow S b n hb)
  rw [Real.log_pow] at h
  unfold wb
  linarith

/-- **The excited trace is below the winding defect**: `(b − 1) log(1 + s(n)) ≤ wb(n)`. -/
theorem log_s_le_wb (b n : ℕ) (hb : 1 ≤ b) : ((b : ℝ) - 1) * Real.log (1 + S.s n) ≤ wb S b n := by
  have hlam : 0 < S.lam S.top ^ n := pow_pos S.top_pos n
  have hs := S.s_nonneg n
  have hZ : Real.log (S.Z n) = Real.log (S.lam S.top ^ n) + Real.log (1 + S.s n) := by
    rw [S.Z_eq n, Real.log_mul hlam.ne' (by linarith)]
  have h := Real.log_le_log (S.Z_pos (b * n)) (Z_mul_le_top S b n hb)
  rw [Real.log_mul (pow_pos S.top_pos _).ne' (S.Z_pos n).ne', pow_mul', Real.log_pow, Nat.cast_sub hb] at h
  unfold wb
  push_cast at h
  rw [hZ] at h ⊢
  nlinarith

/-- `wb(bn) ≤ b s(n)^b`. -/
theorem wb_mul_le (b n : ℕ) (hb : 1 ≤ b) : wb S b (b * n) ≤ b * S.s n ^ b := by
  have hlam : 0 < S.lam S.top ^ (b * n) := pow_pos S.top_pos _
  have hs := S.s_nonneg (b * n)
  have hZ : Real.log (S.Z (b * n)) = Real.log (S.lam S.top ^ (b * n)) + Real.log (1 + S.s (b * n)) := by
    rw [S.Z_eq (b * n), Real.log_mul hlam.ne' (by linarith)]
  have htop := Real.log_le_log (pow_pos S.top_pos (b * (b * n))) (S.top_pow_le_Z (b * (b * n)))
  rw [pow_mul', Real.log_pow] at htop
  have hlog : Real.log (1 + S.s (b * n)) ≤ S.s (b * n) := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + S.s (b * n) by linarith)
    linarith
  have hsb := s_mul_le S b n hb
  have hb0 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
  unfold wb
  rw [hZ]
  nlinarith [mul_le_mul_of_nonneg_left hlog hb0, mul_le_mul_of_nonneg_left hsb hb0]

lemma exp_three_fifths_le_two : Real.exp (3 / 5) ≤ 2 := by
  by_contra hcon
  rw [not_le] at hcon
  have h5 : (2 : ℝ) ^ 5 < Real.exp (3 / 5) ^ 5 := pow_lt_pow_left₀ hcon (by norm_num) (by norm_num)
  have e5 : Real.exp (3 / 5) ^ 5 = Real.exp 3 := by
    rw [← Real.exp_nat_mul]; norm_num
  have e3 : Real.exp 3 = Real.exp 1 ^ 3 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h1 := Real.exp_one_lt_d9
  have h1' : Real.exp 1 ^ 3 < (2.7182818286 : ℝ) ^ 3 :=
    pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)
  rw [e5, e3] at h5
  norm_num at h5 h1'
  linarith

/-- **The winding defect per copy gains the power `b`**: `wb(n)/b ≤ 3/10` gives `wb(bn)/b ≤ (4 wb(n)/b)^b`, for
`b ≥ 2`. No `b` in the constant: `wb(bn) ≤ b s(n)^b`, and `s(n) ≤ 2 log(1 + s(n)) ≤ 2 wb(n)/(b − 1) ≤ 4 wb(n)/b`. -/
theorem wb_pow (b n : ℕ) (hb : 2 ≤ b) (h : wb S b n / b ≤ 3 / 10) :
    wb S b (b * n) / b ≤ (4 * (wb S b n / b)) ^ b := by
  have hb1 : 1 ≤ b := by omega
  have hbR : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hb0 : (0 : ℝ) < (b : ℝ) := by linarith
  have hs := S.s_nonneg n
  have hU0 : 0 ≤ Real.log (1 + S.s n) := Real.log_nonneg (by linarith)
  have hw0 := wb_nonneg S b n hb1
  have h1 := log_s_le_wb S b n hb1
  -- `U ≤ 2 wb/b`
  have hU2 : Real.log (1 + S.s n) ≤ 2 * (wb S b n / b) := by
    rw [← mul_div_assoc, le_div_iff₀ hb0]
    nlinarith
  have hU35 : Real.log (1 + S.s n) ≤ 3 / 5 := by linarith
  -- `s = e^U − 1 ≤ 2U`
  have hexp : Real.exp (Real.log (1 + S.s n)) = 1 + S.s n := Real.exp_log (by linarith)
  have h5 := exp_sub_one_le (Real.log (1 + S.s n))
  have h6 : Real.exp (Real.log (1 + S.s n)) ≤ 2 :=
    (Real.exp_le_exp.mpr hU35).trans exp_three_fifths_le_two
  have h7 : Real.log (1 + S.s n) * Real.exp (Real.log (1 + S.s n)) ≤ Real.log (1 + S.s n) * 2 :=
    mul_le_mul_of_nonneg_left h6 hU0
  have hs4 : S.s n ≤ 4 * (wb S b n / b) := by linarith
  have hmul := wb_mul_le S b n hb1
  have hpow : S.s n ^ b ≤ (4 * (wb S b n / b)) ^ b := pow_le_pow_left₀ hs hs4 b
  rw [div_le_iff₀ hb0]
  have h8 := mul_le_mul_of_nonneg_left hpow hb0.le
  linarith

end Spectrum

/-! ### The input, for any transfer kernel -/

section Kernel

open MeasureTheory Filter Function
open YM YM.TimeKernel YM.Analysis
open YangMills.SliceGaussLaw YangMills.TraceConcentration YangMills.SpaceTick
open scoped Topology

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
  [MetricSpace X] [BorelSpace X] [CompactSpace X] [SecondCountableTopology X]

/-- The defect of winding the period by `b`, for the cyclic integrals of a kernel. -/
def wind (T : K X) (b N : ℕ) : ℝ := b * Real.log (Zc μ T N) - Real.log (Zc μ T (b * N))

variable {μ}

lemma tendsto_wb (T : K X) (h : NNKernel T) (hT : Continuous (uncurry T))
    (hpos : ∀ M, 0 < M → 0 < Zc μ T M) {b N : ℕ} (hb : 1 ≤ b) (hN : 0 < N) :
    Tendsto (fun k => (b : ℝ) * Real.log (quadZ μ T h k N) - Real.log (quadZ μ T h k (b * N))) atTop
      (𝓝 (wind μ T b N)) := by
  have hl : ∀ M, 0 < M → Tendsto (fun k => Real.log (quadZ μ T h k M)) atTop
      (𝓝 (Real.log (Zc μ T M))) :=
    fun M hM => (quadZ_tendsto μ T h hT hM).log (hpos M hM).ne'
  exact ((hl N hN).const_mul (b : ℝ)).sub (hl (b * N) (Nat.mul_pos (by omega) hN))

theorem wind_nonneg (T : K X) (h : NNKernel T) (hT : Continuous (uncurry T))
    (hpos : ∀ M, 0 < M → 0 < Zc μ T M) {b N : ℕ} (hb : 1 ≤ b) (hN : 0 < N) : 0 ≤ wind μ T b N := by
  have hne : closed μ (List.replicate N T) ≠ 0 := fun h0 => by
    have := hpos N hN
    unfold Zc at this
    rw [h0] at this
    simp at this
  have hS := eventually_spectrum μ T h hT hN hne
  refine ge_of_tendsto (tendsto_wb T h hT hpos hb hN) ?_
  filter_upwards [hS] with k hSk
  obtain ⟨S, hZ⟩ := hSk
  have := wb_nonneg S b N hb
  unfold wb at this
  simp only [hZ] at this
  exact this

/-- **The winding defect of a kernel, per copy, gains the power `b`, from `1/4` down.** -/
theorem wind_pow (T : K X) (h : NNKernel T) (hT : Continuous (uncurry T))
    (hpos : ∀ M, 0 < M → 0 < Zc μ T M) {b N : ℕ} (hb : 2 ≤ b) (hN : 0 < N)
    (hD : wind μ T b N / b ≤ 1 / 4) : wind μ T b (b * N) / b ≤ (4 * (wind μ T b N / b)) ^ b := by
  have hb1 : 1 ≤ b := by omega
  have hne : closed μ (List.replicate N T) ≠ 0 := fun h0 => by
    have := hpos N hN
    unfold Zc at this
    rw [h0] at this
    simp at this
  have hS := eventually_spectrum μ T h hT hN hne
  have hbN : 0 < b * N := Nat.mul_pos (by omega) hN
  have hL := (tendsto_wb T h hT hpos hb1 hN).div_const (b : ℝ)
  have hR := (tendsto_wb T h hT hpos hb1 hbN).div_const (b : ℝ)
  have hev := hL.eventually (gt_mem_nhds (show wind μ T b N / b < 3 / 10 by linarith))
  refine le_of_tendsto_of_tendsto hR ((hL.const_mul 4).pow b) ?_
  filter_upwards [hS, hev] with k hSk hk
  obtain ⟨S, hZ⟩ := hSk
  have := wb_pow S b N hb (by unfold wb; simp only [hZ]; exact hk.le)
  unfold wb at this
  simp only [hZ] at this
  exact this

/-- The line of a kernel: its winding defect is nonnegative at every period. -/
theorem lineL_wind_nonneg (T : K X) (h : NNKernel T) (hT : Continuous (uncurry T))
    (hpos : ∀ M, 0 < M → 0 < Zc μ T M) {b : ℕ} (hb : 1 ≤ b) (N : ℕ) :
    0 ≤ b * lineL μ T N - lineL μ T (b * N) := by
  rcases Nat.eq_zero_or_pos N with h0 | hN
  · subst h0
    simp [lineL]
  · have h2 : b * N ≠ 0 := (Nat.mul_pos (by omega) hN).ne'
    unfold lineL
    rw [if_neg hN.ne', if_neg h2]
    exact wind_nonneg T h hT hpos hb hN

/-- The line of a kernel: its winding defect per copy gains the power `b` at every period, from `1/4` down. -/
theorem lineL_wind_pow (T : K X) (h : NNKernel T) (hT : Continuous (uncurry T))
    (hpos : ∀ M, 0 < M → 0 < Zc μ T M) {b : ℕ} (hb : 2 ≤ b) (N : ℕ)
    (hD : (b * lineL μ T N - lineL μ T (b * N)) / b ≤ 1 / 4) :
    (b * lineL μ T (b * N) - lineL μ T (b * (b * N))) / b
      ≤ (4 * ((b * lineL μ T N - lineL μ T (b * N)) / b)) ^ b := by
  rcases Nat.eq_zero_or_pos N with h0 | hN
  · subst h0
    have hb0 : b ≠ 0 := by omega
    simp [lineL, hb0]
  · have hbN : 0 < b * N := Nat.mul_pos (by omega) hN
    have h4 : b * (b * N) ≠ 0 := (Nat.mul_pos (by omega) hbN).ne'
    unfold lineL at hD ⊢
    rw [if_neg hN.ne', if_neg hbN.ne'] at hD
    rw [if_neg hN.ne', if_neg hbN.ne', if_neg h4]
    exact wind_pow T h hT hpos hb hN hD

/-- **The doubling defect from the winding defect**: `D(N) ≤ 2(e^{wind/(b − 1)} − 1)`, for `b ≥ 2`. -/
theorem dfc_le_wind (T : K X) (h : NNKernel T) (hT : Continuous (uncurry T))
    (hpos : ∀ M, 0 < M → 0 < Zc μ T M) {b N : ℕ} (hb : 2 ≤ b) (hN : 0 < N) :
    dfc μ T N ≤ 2 * (Real.exp (wind μ T b N / ((b : ℝ) - 1)) - 1) := by
  have hb1 : 1 ≤ b := by omega
  have hbR : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hne : closed μ (List.replicate N T) ≠ 0 := fun h0 => by
    have := hpos N hN
    unfold Zc at this
    rw [h0] at this
    simp at this
  have hS := eventually_spectrum μ T h hT hN hne
  have hl : ∀ M, 0 < M → Tendsto (fun k => Real.log (quadZ μ T h k M)) atTop
      (𝓝 (Real.log (Zc μ T M))) :=
    fun M hM => (quadZ_tendsto μ T h hT hM).log (hpos M hM).ne'
  have hp : Tendsto (fun k => 2 * Real.log (quadZ μ T h k N) - Real.log (quadZ μ T h k (2 * N))) atTop
      (𝓝 (dfc μ T N)) := ((hl N hN).const_mul 2).sub (hl (2 * N) (by omega))
  have hw := tendsto_wb T h hT hpos hb1 hN
  have hcont : Continuous fun t : ℝ => 2 * (Real.exp (t / ((b : ℝ) - 1)) - 1) := by fun_prop
  have hR := (hcont.tendsto (wind μ T b N)).comp hw
  refine le_of_tendsto_of_tendsto hp hR ?_
  filter_upwards [hS] with k hSk
  obtain ⟨S, hZ⟩ := hSk
  have h1 := YangMills.BlockRoute.p_le_two_s S N
  have h2 := log_s_le_wb S b N hb1
  have hs := S.s_nonneg N
  have h3 : Real.log (1 + S.s N) ≤ wb S b N / ((b : ℝ) - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have h4 : 1 + S.s N ≤ Real.exp (wb S b N / ((b : ℝ) - 1)) := by
    have := Real.exp_le_exp.mpr h3
    rwa [Real.exp_log (by linarith)] at this
  have h5 : S.p N ≤ 2 * (Real.exp (wb S b N / ((b : ℝ) - 1)) - 1) := by linarith
  unfold Spectrum.p wb at h5
  simp only [hZ] at h5
  exact h5

end Kernel

end YangMills.BoxWinding
