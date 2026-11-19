import YMGap.ParitySwap

/-!
# The odd sector from the even one, by doubling across a second mirror (2026-11-19)

## Where this comes from

Tom, 2026-11-19, on `ParitySwap` (the open statement split by the parity of a spatial mirror `b`): "Yes, try it",
for the bound that would make the split a reduction. Two odd excitations far apart in space make an even one, so a
gap `Δ` of the even sector should give the odd sector at least `Δ/2`. The obvious proof needs spatial clustering in
each phase. This file avoids clustering. It doubles the odd word across a second spatial mirror `c` (`c ≠ b`) and
uses reflection positivity in the direction `c`, which their table has for every axis (`RealSpin.mirror` turns `c`
into time).

## The mechanism

For a combination `u = Σ fᵢ wᵢ` of words in `t > 0, c > 0`, its doubled vector is `v = Σ f̄ᵢ fⱼ (θ_c wᵢ, wⱼ)`: the
mirror image across `c = 0` (reflected and conjugated) next to the word. Then:

* **The doubling identity** (`gram_pair`, `inner_pairVec`): the time correlation `⟪v, e^{−sH} v⟫` is the square norm
  of a vector `q(s)` built from the four-block words `(θ_t wᵢ, τ_s wₖ)` turned so that `c` is time. It is a
  reflection-positive square in the direction `c`.
* **The vacuum sees the correlation** (`inner_omega_quadVec`): `⟪Ω, q(s)⟫ = ⟪u, e^{−sH} u⟫`. So
  `|⟪u, e^{−sH} u⟫|² ≤ ⟪v, e^{−sH} v⟫` (`norm_inner_le_quadVec`, Cauchy–Schwarz with `‖Ω‖ = 1`).
* **The double of an odd part is even** (`pairVec_odd_even`): for `u` the odd part of a word under the mirror `b`,
  `v` is fixed by the mirror `b`. The square of an odd thing is even.
* **Moving the copies apart** (`quadVec_along`, `turnVec_along`): moving the word by `a` along `c` multiplies `q(s)`
  and the turned vector `ũ` by `e^{−aH}`. The vacuum part of `v` is `‖e^{−aH} ũ‖²` (`inner_omega_pairVec`), and `ũ`
  is odd and orthogonal to the vacuum (`inner_omega_turnVec_odd`). With a unique vacuum, `e^{−aH} ũ → 0`.

## What is here

* Words: `turn`, `pair`, `quad`, `Placed`, the list algebra (`reflect_reflect`, `reflect_comm`, `reflect_carry`,
  `perm_blocks`, ...), **`gram_pair`**, `quad_along`, `act_pair`.
* The chamber: `vec`, `pairVec`, `quadVec`, `turnVec`, **`inner_pairVec`**, `inner_omega_quadVec`,
  **`norm_inner_le_quadVec`** (the doubling inequality), `inner_omega_pairVec`, `norm_pairVec`.
* The odd part: `oddWords`, `oddCoeff`, `vec_odd` (it is `Swap.odd` of the word's vector), `pairVec_odd_even`,
  `inner_omega_turnVec_odd`.
* `orth_eq_of_uniqueHeat`; **`EvenGap V σ ℓ κ`** (one step contracts every even vector off the vacuum by `κ`),
  `evenGap_pow`, `even_bound`, `evenGap_of_gap`.
* **`odd_bound`**: in a chamber with a unique vacuum, `EvenGap` with `κ` gives
  `‖e^{−nℓH} z_odd‖² ≤ κⁿ M` for the odd part of every placed word: the odd sector contracts by `√κ` per step.
* The selected phase: `diagonalDecay_of_placed` (a bound on every word placed in `t > 0, x₁ > 0` gives the decay of
  the selected phase), `selectedSwap F` (the mirror of the axis `0` on `F.α.leaps`, which has a unique vacuum by
  their `Selection.Certificate.heat`), **`diagonalDecay_of_evenGap`** (decay of every word of the selected phase at
  the rate `−log κ / (2ℓ)`; the word is moved along the axis `1` first, by their translation invariance),
  `hasMassGap_of_evenGap`.
* **`SelectedEvenGap`** (open) and the door **`jointExistenceWithGap_of_selectedEvenGap`**.

## What it does not do

`SelectedEvenGap` asks the gap of the even sector of the selected phase. It is weaker than the gap of the selected
phase (`evenGap_of_gap`): nothing is asked of the odd sector. It is a different statement from the `sorry`
`WordLossContraction`, which is about the mixed state and single words; neither is shown to imply the other here.
The mixed state is not treated: there the vacuum part of the doubled vector is the ground projection, and without
a unique vacuum it does not vanish as the copies move apart. Only one mirror is used here; `ThreeMirrors` uses all
three (the gap of the fully even sector alone, door `jointExistenceWithGap_of_selectedFullEvenGap`). Nothing here is
on the lattice.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.OddFromEven

open YM YM.OS YM.Word YangMills.ParitySwap Filter Topology
open scoped NNReal InnerProductSpace

/-! ## Words -/

section words

variable {G : Gauge} {L : Register G} {T : Table L}

/-- The signed permutation exchanging the axis `c` with the time axis. -/
def turn (c : Axis) : Signed := ⟨Equiv.swap c timeAxis, fun _ => false⟩

lemma turn_perm (c : Axis) : (turn c).perm c = timeAxis := Equiv.swap_apply_left _ _

lemma move_basis_of (s : Signed) (b : Axis) (hf : s.flip b = false) :
    Ortho.move s.ortho (basis b) = basis (s.perm b) := by
  rw [Signed.ortho_move]
  apply PiLp.ext
  intro i
  obtain ⟨j, rfl⟩ := s.perm.surjective i
  by_cases h : j = b
  · subst h
    simp only [Signed.act_at]
    simp [hf, basis_eq]
  · have h' : s.perm j ≠ s.perm b := fun e => h (s.perm.injective e)
    simp [basis_eq, h, h']

lemma move_mirror_basis {a b : Axis} (hab : a ≠ b) :
    Ortho.move (Signed.mirror a).ortho (basis b) = basis b := by
  rw [move_basis_of _ _ (by simp [Signed.mirror, hab])]
  rfl

lemma move_turn_basis (c : Axis) : Ortho.move (turn c).ortho (basis c) = basis timeAxis := by
  rw [move_basis_of _ _ rfl, turn_perm]

lemma pos_reflect {w : L.Word} {a b : Axis} (hab : b ≠ a) (h : ∀ p ∈ w, 0 < p.1 b) :
    ∀ p ∈ reflect w a, 0 < p.1 b := by
  intro p hp
  rw [reflectedPoint, List.mem_map] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  simp [Signed.mirrored, hab, h q (List.mem_reverse.mp hq)]

lemma pos_carry {w : L.Word} {y : E4} {b : Axis} (h : ∀ p ∈ w, 0 < p.1 b) (hy : 0 ≤ y b) :
    ∀ p ∈ carry w y, 0 < p.1 b := by
  intro p hp
  simp only [carry, List.mem_map] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  have := h q hq
  show 0 < (q.1 + y) b
  rw [PiLp.add_apply]
  linarith

lemma pos_act {w : L.Word} {s : Signed} {b : Axis} (hp : s.perm b = b) (hf : s.flip b = false)
    (h : Positive w b) : Positive (act s w) b := by
  have := acts_positive s hf h
  rwa [hp] at this

lemma positive_append {A B : L.Word} {a : Axis} (hd : distinct (A ++ B)) (hA : ∀ p ∈ A, 0 < p.1 a)
    (hB : ∀ p ∈ B, 0 < p.1 a) : Positive (A ++ B) a :=
  ⟨hd, fun p hp => (List.mem_append.mp hp).elim (hA p) (hB p)⟩

lemma reflect_append (A B : L.Word) (a : Axis) : reflect (A ++ B) a = reflect B a ++ reflect A a := by
  simp [reflectedPoint]

lemma conjugate_conjugate (w : L.Word) : conjugate (conjugate w) = w := by
  simp only [conjugate, List.map_map]
  conv_rhs => rw [← List.map_id w]
  congr 1; ext1 p; rcases p with ⟨x, d, v⟩
  simp [Register.conjugate]

lemma reverse_reflect (w : L.Word) (a : Axis) :
    (reflect w a).reverse = act (Signed.mirror a) (conjugate w) := by
  simp only [reflect, act, conjugate, List.map_reverse, List.reverse_reverse]

lemma reflect_reflect (w : L.Word) (a b : Axis) :
    reflect (reflect w a) b = act (Signed.mirror b * Signed.mirror a) w := by
  show act (Signed.mirror b) (conjugate (reflect w a).reverse) = _
  rw [reverse_reflect, commutes_conjugate, conjugate_conjugate, act_mul']

lemma mirror_comm (a b : Axis) : Signed.mirror a * Signed.mirror b = Signed.mirror b * Signed.mirror a := by
  apply Signed.ext
  · ext i; simp [Signed.mirror]
  · funext i
    simp only [Signed.mul_flip, Signed.mirror, Equiv.refl_apply]
    exact Bool.xor_comm _ _

lemma reflect_comm (w : L.Word) (a b : Axis) : reflect (reflect w a) b = reflect (reflect w b) a := by
  rw [reflect_reflect, reflect_reflect, mirror_comm]

lemma carry_append (A B : L.Word) (y : E4) : carry (A ++ B) y = carry A y ++ carry B y := List.map_append

lemma carry_carry (w : L.Word) (y y' : E4) : carry (carry w y) y' = carry (carry w y') y := by
  simp only [carry, List.map_map]
  congr 1; ext1 p
  simp [add_right_comm]

lemma conjugate_carry (w : L.Word) (y : E4) : conjugate (carry w y) = carry (conjugate w) y := by
  simp only [conjugate, carry, List.map_map]; rfl

lemma reflect_carry (w : L.Word) (y : E4) (a : Axis) :
    reflect (carry w y) a = carry (reflect w a) (Ortho.move (Signed.mirror a).ortho y) := by
  show act _ (conjugate (carry w y).reverse) = carry (act _ (conjugate w.reverse)) _
  rw [show (carry w y).reverse = carry w.reverse y from (List.map_reverse ..).symm, conjugate_carry, act_carry]

lemma perm_blocks {α : Type*} (A B C D : List α) : List.Perm (A ++ B ++ (C ++ D)) (C ++ B ++ (A ++ D)) := by
  have h1 : List.Perm (A ++ B ++ C) (C ++ B ++ A) := by
    have := (List.perm_append_comm (l₁ := A ++ B) (l₂ := C)).trans
      ((List.perm_append_comm (l₁ := A) (l₂ := B)).append_left C)
    simpa [List.append_assoc] using this
  have := h1.append_right D
  simpa [List.append_assoc] using this

variable (c : Axis)

/-- **The pair across the mirror `c = 0`**: the mirror image of `A` (reflected and conjugated), then `B`. -/
def pair (A B : L.Word) : L.Word := reflect A c ++ B

/-- The four-block word, turned so that the axis `c` becomes time. -/
def quad (A B : L.Word) (y : E4) : L.Word := act (turn c) (reflect A timeAxis ++ carry B y)

variable {c}

/-- In the future of both the time axis and the axis `c`. -/
def Placed (A : L.Word) : Prop := Positive A timeAxis ∧ Positive A c

variable (hc : c ≠ timeAxis)
include hc

lemma time_vec_c (s : ℝ) : ((s • basis timeAxis : E4)) c = 0 := by simp [basis_eq, hc]

lemma placed_pair {A B : L.Word} (hA : Placed (c := c) A) (hB : Placed (c := c) B) :
    Positive (pair c A B) timeAxis :=
  positive_append (twoSides hA.2 hB.2) (pos_reflect (Ne.symm hc) hA.1.2) hB.1.2

lemma placed_carry {A : L.Word} (hA : Placed (c := c) A) {s : ℝ} (hs : 0 ≤ s) :
    Placed (c := c) (carry A (s • basis timeAxis)) :=
  ⟨⟨still hA.1.1 _, pos_carry hA.1.2 (by simp [basis_eq, hs])⟩,
    ⟨still hA.2.1 _, pos_carry hA.2.2 (le_of_eq (time_vec_c hc s).symm)⟩⟩

lemma placed_four {A B : L.Word} (hA : Placed (c := c) A) (hB : Placed (c := c) B) {s : ℝ} (hs : 0 ≤ s) :
    Positive (reflect A timeAxis ++ carry B (s • basis timeAxis)) c :=
  positive_append (twoSides hA.1 (placed_carry hc hB hs).1) (pos_reflect hc hA.2.2) (placed_carry hc hB hs).2.2

lemma placed_quad {A B : L.Word} (hA : Placed (c := c) A) (hB : Placed (c := c) B) {s : ℝ} (hs : 0 ≤ s) :
    Positive (quad c A B (s • basis timeAxis)) timeAxis := by
  have := acts_positive (turn c) (a := c) rfl (placed_four hc hA hB hs)
  rwa [turn_perm] at this

omit hc in
lemma placed_turn {A : L.Word} (hA : Positive A c) : Positive (act (turn c) A) timeAxis := by
  have := acts_positive (turn c) (a := c) rfl hA
  rwa [turn_perm] at this

omit hc in
lemma reflect_turn (X : L.Word) : reflect (act (turn c) X) timeAxis = act (turn c) (reflect X c) := by
  have h := compatible (L := L) (turn c) c X
  rwa [turn_perm] at h

omit hc in
/-- The Gram kernel across the plane `c = 0` is the Gram kernel across `t = 0` of the turned words. -/
lemma gram_turn (H : T.RealSpin) {A B : L.Word} (hA : Positive A c) (hB : Positive B c) :
    T.gram timeAxis (act (turn c) A) (act (turn c) B) = T.expect (reflect A c ++ B) := by
  unfold Table.gram
  rw [reflect_turn, ← show act (turn c) (reflect A c ++ B) = act (turn c) (reflect A c) ++ act (turn c) B from
    List.map_append]
  exact acts_read (turn c) H (twoSides hA hB)

/-- **The doubling identity.** The time correlation of two pairs across the mirror `c = 0` is the Gram kernel, across
the same mirror, of two four-block words: the pair `(i, j)` against the pair `(k, l)` moved by `s` in time is the
four-block word `(i, k)` against the four-block word `(j, l)`. -/
theorem gram_pair (hb : T.Basic) (H : T.RealSpin) {wi wj wk wl : L.Word}
    (hi : Placed (c := c) wi) (hj : Placed (c := c) wj) (hk : Placed (c := c) wk) (hl : Placed (c := c) wl)
    {s : ℝ} (hs : 0 ≤ s) :
    T.gram timeAxis (pair c wi wj) (carry (pair c wk wl) (s • basis timeAxis))
      = T.gram timeAxis (quad c wi wk (s • basis timeAxis)) (quad c wj wl (s • basis timeAxis)) := by
  set y : E4 := s • basis timeAxis with hy
  have hmy : Ortho.move (Signed.mirror c).ortho y = y := by rw [hy, ortho_move_smul, move_mirror_basis hc]
  have hR : T.gram timeAxis (quad c wi wk y) (quad c wj wl y)
      = T.expect (carry (reflect wk c) y ++ reflect (reflect wi c) timeAxis
          ++ (reflect wj timeAxis ++ carry wl y)) := by
    unfold quad
    rw [gram_turn H (placed_four hc hi hk hs) (placed_four hc hj hl hs), reflect_append, reflect_carry, hmy,
      reflect_comm wi timeAxis c]
  have hL : T.gram timeAxis (pair c wi wj) (carry (pair c wk wl) y)
      = T.expect (reflect wj timeAxis ++ reflect (reflect wi c) timeAxis ++ (carry (reflect wk c) y ++ carry wl y)) := by
    unfold Table.gram pair
    rw [reflect_append, carry_append]
  have hd : distinct (reflect wj timeAxis ++ reflect (reflect wi c) timeAxis
      ++ (carry (reflect wk c) y ++ carry wl y)) := by
    have h := twoSides (placed_pair hc hi hj)
      (show Positive (carry (pair c wk wl) y) timeAxis from
        ⟨still (placed_pair hc hk hl).1 _, pos_carry (placed_pair hc hk hl).2 (by simp [hy, basis_eq, hs])⟩)
    unfold pair at h
    rwa [reflect_append, carry_append] at h
  rw [hL, hR]
  exact (T.order hb.toSymmetric hd (perm_blocks _ _ _ _)).symm

/-- Moving both words along the axis `c` moves the turned four-block word in time. -/
lemma quad_along (A B : L.Word) (a s : ℝ) :
    quad c (carry A (a • basis c)) (carry B (a • basis c)) (s • basis timeAxis)
      = carry (quad c A B (s • basis timeAxis)) (a • basis timeAxis) := by
  unfold quad
  rw [reflect_carry, ortho_move_smul, move_mirror_basis (Ne.symm hc), carry_carry B (a • basis c),
    ← carry_append, act_carry, ortho_move_smul, move_turn_basis]

omit hc in
lemma turn_along (A : L.Word) (a : ℝ) :
    act (turn c) (carry A (a • basis c)) = carry (act (turn c) A) (a • basis timeAxis) := by
  rw [act_carry, ortho_move_smul, move_turn_basis]

lemma placed_along {A : L.Word} (hA : Placed (c := c) A) (a : ℝ≥0) :
    Placed (c := c) (carry A ((a : ℝ) • basis c)) :=
  ⟨⟨still hA.1.1 _, pos_carry hA.1.2 (by simp [basis_eq, Ne.symm hc])⟩,
    ⟨still hA.2.1 _, pos_carry hA.2.2 (by simp [basis_eq])⟩⟩

omit hc in
/-- The mirror of a spatial axis `b` other than `c` keeps a word placed. -/
lemma placed_mirror {b : Axis} (hbt : b ≠ timeAxis) (hbc : b ≠ c) {A : L.Word} (hA : Placed (c := c) A) :
    Placed (c := c) (act (Signed.mirror b) A) :=
  ⟨pos_act rfl (by simp [Signed.mirror, hbt]) hA.1, pos_act rfl (by simp [Signed.mirror, hbc]) hA.2⟩

omit hc in
lemma act_pair (b : Axis) (A B : L.Word) :
    act (Signed.mirror b) (pair c A B) = pair c (act (Signed.mirror b) A) (act (Signed.mirror b) B) := by
  unfold pair
  rw [show act (Signed.mirror b) (reflect A c ++ B) = act (Signed.mirror b) (reflect A c) ++ act (Signed.mirror b) B
    from List.map_append]
  have h := compatible (L := L) (Signed.mirror b) c A
  rw [show (Signed.mirror b).perm c = c from rfl] at h
  rw [h]

omit hc in
lemma act_mirror_twice (b : Axis) (A : L.Word) : act (Signed.mirror b) (act (Signed.mirror b) A) = A := by
  rw [← act_mul', mirror_mul_self, act_one']

end words

/-! ## Inner products of finite sums -/

section sums

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

lemma inner_sum_sum {ι κ ι' κ' : Type*} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']
    (a : ι → κ → ℂ) (P : ι → κ → E) (b : ι' → κ' → ℂ) (Q : ι' → κ' → E) :
    inner ℂ (∑ i, ∑ j, a i j • P i j) (∑ k, ∑ l, b k l • Q k l)
      = ∑ i, ∑ j, ∑ k, ∑ l, (starRingEnd ℂ) (a i j) * b k l * inner ℂ (P i j) (Q k l) := by
  simp_rw [sum_inner, inner_smul_left, inner_sum, inner_smul_right, Finset.mul_sum, mul_assoc]

lemma inner_sum_one {ι κ : Type*} [Fintype ι] [Fintype κ] (a : ι → ℂ) (P : ι → E) (b : κ → ℂ) (Q : κ → E) :
    inner ℂ (∑ i, a i • P i) (∑ k, b k • Q k) = ∑ i, ∑ k, (starRingEnd ℂ) (a i) * b k * inner ℂ (P i) (Q k) := by
  simp_rw [sum_inner, inner_smul_left, inner_sum, inner_smul_right, Finset.mul_sum, mul_assoc]

lemma inner_left_sum_sum {ι κ : Type*} [Fintype ι] [Fintype κ] (x : E) (a : ι → κ → ℂ) (P : ι → κ → E) :
    inner ℂ x (∑ i, ∑ k, a i k • P i k) = ∑ i, ∑ k, a i k * inner ℂ x (P i k) := by
  simp_rw [inner_sum, inner_smul_right]

end sums

/-! ## In the chamber -/

section chamber

variable {G : YM.Gauge} {C : YM.Family G} {T : YM.Table C.book} (V : YM.OS.Chamber T YM.timeAxis)
variable {c : Axis} (hc : c ≠ timeAxis) {ι : Type} [Fintype ι]

lemma plant_congr {X Y : C.book.Word} (h : X = Y) (hX : Positive X timeAxis) (hY : Positive Y timeAxis) :
    V.GNS.plant ⟨X, hX⟩ = V.GNS.plant ⟨Y, hY⟩ := by
  subst h; rfl

/-- The vector of a combination of words. -/
def vec (w : ι → C.book.Word) (hw : ∀ i, Positive (w i) timeAxis) (f : ι → ℂ) : V.H :=
  ∑ i, f i • V.GNS.plant ⟨w i, hw i⟩

/-- **The doubled vector**: the combination, over pairs of indices, of the pairs across the mirror `c = 0`. -/
def pairVec (w : ι → C.book.Word) (hw : ∀ i, Placed (c := c) (w i)) (f : ι → ℂ) : V.H :=
  ∑ i, ∑ j, (star (f i) * f j) • V.GNS.plant ⟨pair c (w i) (w j), placed_pair hc (hw i) (hw j)⟩

/-- The turned four-block vector at the time `s`. -/
def quadVec (w : ι → C.book.Word) (hw : ∀ i, Placed (c := c) (w i)) (f : ι → ℂ) (s : ℝ≥0) : V.H :=
  ∑ i, ∑ k, (star (f i) * f k) • V.GNS.plant ⟨quad c (w i) (w k) ((s : ℝ) • basis timeAxis),
    placed_quad hc (hw i) (hw k) (NNReal.coe_nonneg s)⟩

/-- The turned vector: the combination with the axis `c` made time. -/
def turnVec (w : ι → C.book.Word) (hw : ∀ i, Positive (w i) c) (f : ι → ℂ) : V.H :=
  ∑ i, f i • V.GNS.plant ⟨act (turn c) (w i), placed_turn (hw i)⟩

variable {w : ι → C.book.Word} (hw : ∀ i, Placed (c := c) (w i)) (f : ι → ℂ)

/-- **The two copies, in the chamber**: the correlation of the doubled vector at the time `s` is the square norm of
the turned four-block vector. -/
theorem inner_pairVec (hb : T.Basic) (H : T.RealSpin) (s : ℝ≥0) :
    inner ℂ (pairVec V hc w hw f) (V.flow.E s (pairVec V hc w hw f))
      = inner ℂ (quadVec V hc w hw f s) (quadVec V hc w hw f s) := by
  unfold pairVec quadVec
  simp only [map_sum, map_smul, ← V.atBirth]
  rw [inner_sum_sum, inner_sum_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  have hg : T.gram timeAxis (pair c (w i) (w j))
      (travel ⟨pair c (w k) (w l), placed_pair hc (hw k) (hw l)⟩ s).val
      = T.gram timeAxis (quad c (w i) (w k) ((s : ℝ) • basis timeAxis))
          (quad c (w j) (w l) ((s : ℝ) • basis timeAxis)) :=
    gram_pair hc hb H (hw i) (hw j) (hw k) (hw l) (NNReal.coe_nonneg s)
  rw [V.GNS.measure, V.GNS.measure]
  simp only []
  rw [hg]
  simp only [starRingEnd_apply, star_mul', star_star]
  ring

/-- The vacuum sees the four-block vector as the correlation of the combination. -/
theorem inner_omega_quadVec (H : T.RealSpin) (s : ℝ≥0) :
    inner ℂ V.omega (quadVec V hc w hw f s)
      = inner ℂ (vec V w (fun i => (hw i).1) f) (V.flow.E s (vec V w (fun i => (hw i).1) f)) := by
  unfold quadVec vec
  simp only [map_sum, map_smul, ← V.atBirth]
  rw [inner_left_sum_sum, inner_sum_one]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  have e1 : T.gram timeAxis (air (L := C.book) timeAxis).val (quad c (w i) (w k) ((s : ℝ) • basis timeAxis))
      = T.gram timeAxis (w i) (travel ⟨w k, (hw k).1⟩ s).val := by
    show T.expect (reflect [] timeAxis ++ _) = T.expect (reflect (w i) timeAxis ++ carry (w k) _)
    rw [show reflect ([] : C.book.Word) timeAxis = [] from rfl, List.nil_append]
    exact acts_read (turn c) H (placed_four hc (hw i) (hw k) (NNReal.coe_nonneg s)).1
  rw [show V.omega = V.GNS.plant (air timeAxis) from rfl, V.GNS.measure, V.GNS.measure]
  simp only []
  rw [e1]
  simp only [starRingEnd_apply]

/-- **The doubling inequality**: the square of the correlation of a combination at the time `s` is at most the
correlation of its doubled vector at the same time. -/
theorem norm_inner_le_quadVec (hb : T.Basic) (H : T.RealSpin) (s : ℝ≥0) :
    ‖inner ℂ (vec V w (fun i => (hw i).1) f) (V.flow.E s (vec V w (fun i => (hw i).1) f))‖
      ≤ ‖quadVec V hc w hw f s‖ := by
  rw [← inner_omega_quadVec V hc hw f H s]
  have h1 := norm_inner_le_norm (𝕜 := ℂ) V.omega (quadVec V hc w hw f s)
  rwa [show ‖V.omega‖ = 1 from YM.OS.nil_norm V.GNS hb, one_mul] at h1

/-- The vacuum sees the doubled vector as the square norm of the turned vector. -/
theorem inner_omega_pairVec (H : T.RealSpin) :
    inner ℂ V.omega (pairVec V hc w hw f)
      = inner ℂ (turnVec V w (fun i => (hw i).2) f) (turnVec V w (fun i => (hw i).2) f) := by
  unfold pairVec turnVec
  rw [inner_left_sum_sum, inner_sum_one]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have e1 : T.gram timeAxis (air (L := C.book) timeAxis).val (pair c (w i) (w j))
      = T.gram timeAxis (act (turn c) (w i)) (act (turn c) (w j)) := by
    rw [gram_turn H (hw i).2 (hw j).2]
    show T.expect (reflect [] timeAxis ++ _) = _
    rw [show reflect ([] : C.book.Word) timeAxis = [] from rfl, List.nil_append]
    rfl
  rw [show V.omega = V.GNS.plant (air timeAxis) from rfl, V.GNS.measure, V.GNS.measure]
  simp only []
  rw [e1]
  simp only [starRingEnd_apply]

/-! ### Moving the words apart along `c` -/

lemma quadVec_along {w' : ι → C.book.Word} (hw' : ∀ i, Placed (c := c) (w' i)) (a : ℝ≥0)
    (he : ∀ i, w' i = carry (w i) ((a : ℝ) • basis c)) (s : ℝ≥0) :
    quadVec V hc w' hw' f s = V.flow.E a (quadVec V hc w hw f s) := by
  unfold quadVec
  simp only [map_sum, map_smul, ← V.atBirth]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  congr 2
  apply Subtype.ext
  show quad c (w' i) (w' k) _ = carry (quad c (w i) (w k) _) _
  rw [he i, he k]
  exact quad_along hc (w i) (w k) a s

lemma turnVec_along {w' : ι → C.book.Word} (hw' : ∀ i, Placed (c := c) (w' i)) (a : ℝ≥0)
    (he : ∀ i, w' i = carry (w i) ((a : ℝ) • basis c)) :
    turnVec V w' (fun i => (hw' i).2) f = V.flow.E a (turnVec V w (fun i => (hw i).2) f) := by
  unfold turnVec
  simp only [map_sum, map_smul, ← V.atBirth]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  apply Subtype.ext
  show act (turn c) (w' i) = carry (act (turn c) (w i)) _
  rw [he i]
  exact turn_along (w i) a

/-- The square norm of the doubled vector is the square norm of the four-block vector at time zero. -/
lemma norm_pairVec (hb : T.Basic) (H : T.RealSpin) : ‖pairVec V hc w hw f‖ = ‖quadVec V hc w hw f 0‖ := by
  have h := inner_pairVec V hc hw f hb H 0
  rw [V.flow.eZero, ContinuousLinearMap.id_apply] at h
  exact norm_eq_of_inner h

end chamber

/-! ## The odd part of a word -/

section odd

variable {G : YM.Gauge} {C : YM.Family G} {T : YM.Table C.book} (V : YM.OS.Chamber T YM.timeAxis)
variable {c : Axis} (hc : c ≠ timeAxis) (b : Axis)

/-- A word and its mirror image in the plane `b = 0`. -/
def oddWords (w₀ : C.book.Word) : Fin 2 → C.book.Word := ![w₀, act (Signed.mirror b) w₀]

/-- The coefficients of the odd part. -/
def oddCoeff : Fin 2 → ℂ := ![1 / 2, -(1 / 2)]

variable {b}

lemma placed_odd (hbt : b ≠ timeAxis) (hbc : b ≠ c) {w₀ : C.book.Word} (h : Placed (c := c) w₀) :
    ∀ i, Placed (c := c) (oddWords b w₀ i) := by
  intro i
  fin_cases i
  · exact h
  · exact placed_mirror hbt hbc h

lemma oddWords_carry (hbc : b ≠ c) (w₀ : C.book.Word) (a : ℝ≥0) (i : Fin 2) :
    oddWords b (carry w₀ ((a : ℝ) • basis c)) i = carry (oddWords b w₀ i) ((a : ℝ) • basis c) := by
  fin_cases i
  · rfl
  · show act (Signed.mirror b) (carry w₀ _) = carry (act (Signed.mirror b) w₀) _
    rw [act_carry, ortho_move_smul, move_mirror_basis hbc]

lemma act_oddWords (w₀ : C.book.Word) (i : Fin 2) :
    act (Signed.mirror b) (oddWords b w₀ i) = oddWords b w₀ (Equiv.swap 0 1 i) := by
  fin_cases i
  · rfl
  · show act (Signed.mirror b) (act (Signed.mirror b) w₀) = w₀
    exact act_mirror_twice b w₀

lemma oddCoeff_swap (i : Fin 2) : oddCoeff (Equiv.swap 0 1 i) = -oddCoeff i := by
  fin_cases i <;> simp [oddCoeff]

variable (hbt : b ≠ timeAxis) (hbc : b ≠ c) (H : T.RealSpin)

/-- The vector of the odd family is the odd part of the word's vector. -/
lemma vec_odd {w₀ : C.book.Word} (h : Placed (c := c) w₀) :
    vec V (oddWords b w₀) (fun i => (placed_odd hbt hbc h i).1) oddCoeff
      = (swap V H b hbt).odd (V.GNS.plant ⟨w₀, h.1⟩) := by
  unfold vec Swap.odd
  rw [Fin.sum_univ_two, swap_plant]
  simp only [oddWords, oddCoeff, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [smul_sub, neg_smul, sub_eq_add_neg]
  rfl

/-- **The doubled vector of an odd part is even.** -/
lemma pairVec_odd_even {w₀ : C.book.Word} (h : Placed (c := c) w₀) :
    (swap V H b hbt).W (pairVec V hc (oddWords b w₀) (placed_odd hbt hbc h) oddCoeff)
      = pairVec V hc (oddWords b w₀) (placed_odd hbt hbc h) oddCoeff := by
  have hW : ∀ i j : Fin 2, (swap V H b hbt).W (V.GNS.plant ⟨pair c (oddWords b w₀ i) (oddWords b w₀ j),
      placed_pair hc (placed_odd hbt hbc h i) (placed_odd hbt hbc h j)⟩)
      = V.GNS.plant ⟨pair c (oddWords b w₀ (Equiv.swap 0 1 i)) (oddWords b w₀ (Equiv.swap 0 1 j)),
          placed_pair hc (placed_odd hbt hbc h _) (placed_odd hbt hbc h _)⟩ := by
    intro i j
    rw [swap_plant]
    apply plant_congr
    show act (Signed.mirror b) (pair c _ _) = _
    rw [act_pair, act_oddWords, act_oddWords]
  unfold pairVec
  simp only [map_sum, map_smul, hW]
  rw [← Equiv.sum_comp (Equiv.swap (0 : Fin 2) 1)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp (Equiv.swap (0 : Fin 2) 1)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [oddCoeff_swap, oddCoeff_swap, star_neg, neg_mul_neg]
  simp only [Equiv.swap_apply_self]

include H in
/-- The vacuum does not see the turned odd vector. -/
lemma inner_omega_turnVec_odd {w₀ : C.book.Word} (h : Placed (c := c) w₀) :
    inner ℂ V.omega (turnVec V (oddWords b w₀) (fun i => (placed_odd hbt hbc h i).2) oddCoeff) = 0 := by
  unfold turnVec
  rw [Fin.sum_univ_two, inner_add_right, inner_smul_right, inner_smul_right,
    show V.omega = V.GNS.plant (air timeAxis) from rfl, V.GNS.measure, V.GNS.measure]
  have e : ∀ X : C.book.Word, (hX : Positive X c) →
      T.gram timeAxis (air (L := C.book) timeAxis).val (act (turn c) X) = T.expect X := by
    intro X hX
    show T.expect (reflect [] timeAxis ++ _) = _
    rw [show reflect ([] : C.book.Word) timeAxis = [] from rfl, List.nil_append]
    exact acts_read (turn c) H hX.1
  rw [e _ (placed_odd hbt hbc h 0).2, e _ (placed_odd hbt hbc h 1).2]
  simp only [oddWords, oddCoeff, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [acts_read (Signed.mirror b) H h.1.1]
  ring

end odd

/-! ## The vacuum, the even gap and the bound -/

section bound

variable {G : YM.Gauge} {C : YM.Family G} {T : YM.Table C.book} (V : YM.OS.Chamber T YM.timeAxis)

/-- With a unique vacuum the ground projection is the projection on the vacuum. -/
lemma orth_eq_of_uniqueHeat (hb : T.Basic) (hu : V.UniqueHeat) (y : V.H) :
    V.flow.orth y = inner ℂ V.omega y • V.omega := by
  obtain ⟨z, hz⟩ := hu ⟨V.flow.orth y, V.flow.ground.starProjection_apply_mem y⟩
  have hz' : z • V.omega = V.flow.orth y := congrArg Subtype.val hz
  have hΩ : V.flow.orth V.omega = V.omega := V.flow.ground.starProjection_eq_self_iff.mpr V.omega0.2
  have hi : inner ℂ V.omega (V.flow.orth y) = inner ℂ V.omega y := by
    rw [← Submodule.inner_starProjection_left_eq_right, hΩ]
  have hzv : z = inner ℂ V.omega y := by
    rw [← hi, ← hz', inner_smul_right, inner_omega_omega hb, mul_one]
  rw [← hz', hzv]

/-- **The one-scale inequality on the even sector**: one step contracts every even vector off the vacuum by `κ`. -/
def EvenGap (σ : Swap V) (ℓ : ℝ≥0) (κ : ℝ) : Prop :=
  ∀ y : V.H, σ.W y = y → inner ℂ V.omega y = 0 → ‖V.flow.E ℓ y‖ ≤ κ * ‖y‖

variable {V}

lemma evenGap_pow {σ : Swap V} {ℓ : ℝ≥0} {κ : ℝ} (h : EvenGap V σ ℓ κ) (hκ : 0 ≤ κ) (n : ℕ) {y : V.H}
    (hy : σ.W y = y) (hy0 : inner ℂ V.omega y = 0) : ‖V.flow.E (n • ℓ) y‖ ≤ κ ^ n * ‖y‖ := by
  induction n with
  | zero => simp [V.flow.eZero]
  | succ n ih =>
    rw [E_succ_nsmul]
    have h1 : σ.W (V.flow.E (n • ℓ) y) = V.flow.E (n • ℓ) y := by rw [σ.comm, hy]
    have h2 : inner ℂ V.omega (V.flow.E (n • ℓ) y) = 0 := by rw [inner_omega_E, hy0]
    calc ‖V.flow.E ℓ (V.flow.E (n • ℓ) y)‖ ≤ κ * ‖V.flow.E (n • ℓ) y‖ := h _ h1 h2
      _ ≤ κ * (κ ^ n * ‖y‖) := mul_le_mul_of_nonneg_left ih hκ
      _ = κ ^ (n + 1) * ‖y‖ := by ring

/-- A gap off the vacuum is a gap of the even sector. -/
lemma evenGap_of_gap (σ : Swap V) {ℓ : ℝ≥0} {κ : ℝ}
    (h : ∀ y : V.H, inner ℂ V.omega y = 0 → ‖V.flow.E ℓ y‖ ≤ κ * ‖y‖) : EvenGap V σ ℓ κ :=
  fun y _ hy => h y hy

/-- An even vector: its vacuum part stays, the rest contracts. -/
lemma even_bound (hb : T.Basic) {σ : Swap V} {ℓ : ℝ≥0} {κ : ℝ} (h : EvenGap V σ ℓ κ) (hκ : 0 ≤ κ) (n : ℕ)
    {y : V.H} (hy : σ.W y = y) :
    ‖V.flow.E (n • ℓ) y‖ ^ 2 ≤ ‖inner ℂ V.omega y‖ ^ 2 + (κ ^ n) ^ 2 * ‖y‖ ^ 2 := by
  have hd := omega_smul_add_offVacuum (V := V) y
  have hy'0 : inner ℂ V.omega (offVacuum V y) = 0 := inner_omega_offVacuum hb y
  have hy'W : σ.W (offVacuum V y) = offVacuum V y := by
    simp only [offVacuum, map_sub, map_smul, σ.omega, hy]
  have hE : V.flow.E (n • ℓ) y = inner ℂ V.omega y • V.omega + V.flow.E (n • ℓ) (offVacuum V y) := by
    conv_lhs => rw [← hd]
    rw [map_add, map_smul, E_omega]
  have hE0 : inner ℂ V.omega (V.flow.E (n • ℓ) (offVacuum V y)) = 0 := by rw [inner_omega_E, hy'0]
  rw [hE, norm_sq_omega_add hb _ _ hE0]
  have h1 := evenGap_pow h hκ n hy'W hy'0
  have h2 : ‖offVacuum V y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
    have := norm_sq_omega_add hb (inner ℂ V.omega y) (offVacuum V y) hy'0
    rw [hd] at this
    nlinarith [sq_nonneg ‖inner ℂ V.omega y‖]
  have h3 : ‖V.flow.E (n • ℓ) (offVacuum V y)‖ ^ 2 ≤ (κ ^ n) ^ 2 * ‖offVacuum V y‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h4 : (κ ^ n) ^ 2 * ‖offVacuum V y‖ ^ 2 ≤ (κ ^ n) ^ 2 * ‖y‖ ^ 2 :=
    mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
  linarith

/-- **The odd sector at half the rate of the even one.** In a chamber with a unique vacuum, if one step contracts
the even sector of the mirror `b` off the vacuum by `κ`, then the odd part of every word placed in `t > 0, c > 0`
(for a second spatial axis `c ≠ b`) satisfies `‖e^{−nℓH} z_odd‖² ≤ κⁿ M`, with `M` the norm of its four-block vector
at time zero: the odd sector contracts by `√κ` per step. The word is doubled across the mirror `c = 0`; the double is
even; its correlation dominates the square of the odd correlation (`norm_inner_le_quadVec`); moving the two copies
apart along `c` removes the vacuum part (unique vacuum, and the odd vector is orthogonal to it). -/
theorem odd_bound (hb : T.Basic) (H : T.RealSpin) (hu : V.UniqueHeat) {c b : Axis} (hc : c ≠ timeAxis)
    (hbt : b ≠ timeAxis) (hbc : b ≠ c) {ℓ : ℝ≥0} {κ : ℝ} (hκ : 0 ≤ κ) (hg : EvenGap V (swap V H b hbt) ℓ κ)
    {w₀ : C.book.Word} (h₀ : Placed (c := c) w₀) (n : ℕ) :
    ‖V.flow.E (n • ℓ) ((swap V H b hbt).odd (V.GNS.plant ⟨w₀, h₀.1⟩))‖ ^ 2
      ≤ κ ^ n * ‖quadVec V hc (oddWords b w₀) (placed_odd hbt hbc h₀) oddCoeff 0‖ := by
  set M := ‖quadVec V hc (oddWords b w₀) (placed_odd hbt hbc h₀) oddCoeff 0‖ with hM
  rw [← vec_odd V hbt hbc H h₀]
  set u := vec V (oddWords b w₀) (fun i => (placed_odd hbt hbc h₀ i).1) oddCoeff with hu_def
  set t : ℝ≥0 := n • ℓ with ht
  have hkey : ‖V.flow.E t u‖ ^ 2 = ‖inner ℂ u (V.flow.E (t + t) u)‖ := by
    rw [inner_E_add_self, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  set ũ := turnVec V (oddWords b w₀) (fun i => (placed_odd hbt hbc h₀ i).2) oddCoeff with hũ
  have hbound : ∀ a : ℝ≥0,
      ‖inner ℂ u (V.flow.E (t + t) u)‖ ^ 2 ≤ ‖V.flow.E a ũ‖ ^ 4 + (κ ^ n) ^ 2 * M ^ 2 := by
    intro a
    have ha : Placed (c := c) (carry w₀ ((a : ℝ) • basis c)) := placed_along hc h₀ a
    have hodd := placed_odd hbt hbc ha
    have he := oddWords_carry (b := b) hbc w₀ a
    set p := pairVec V hc (oddWords b (carry w₀ ((a : ℝ) • basis c))) hodd oddCoeff with hp
    -- (i) the vacuum sees the correlation in the moved four-block vector
    have hq := quadVec_along V hc (placed_odd hbt hbc h₀) oddCoeff hodd a he (t + t)
    have h1 : ‖inner ℂ u (V.flow.E (t + t) u)‖
        ≤ ‖quadVec V hc (oddWords b (carry w₀ ((a : ℝ) • basis c))) hodd oddCoeff (t + t)‖ := by
      rw [hq, ← inner_omega_quadVec V hc (placed_odd hbt hbc h₀) oddCoeff H (t + t), ← inner_omega_E a]
      have := norm_inner_le_norm (𝕜 := ℂ) V.omega
        (V.flow.E a (quadVec V hc (oddWords b w₀) (placed_odd hbt hbc h₀) oddCoeff (t + t)))
      rwa [show ‖V.omega‖ = 1 from YM.OS.nil_norm V.GNS hb, one_mul] at this
    -- (ii) that is the correlation of the doubled vector
    have h2 : ‖quadVec V hc (oddWords b (carry w₀ ((a : ℝ) • basis c))) hodd oddCoeff (t + t)‖ ^ 2
        = ‖V.flow.E t p‖ ^ 2 := by
      have e1 := congrArg (fun z : ℂ => ‖z‖) (inner_pairVec V hc hodd oddCoeff hb H (t + t))
      rw [inner_E_add_self, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), inner_self_eq_norm_sq_to_K,
        norm_pow, RCLike.norm_ofReal, abs_norm] at e1
      exact e1.symm
    -- (iii) the doubled vector is even
    have h3 := even_bound hb hg hκ n (pairVec_odd_even V hc hbt hbc H ha)
    -- (iv) its vacuum part is the square norm of the moved turned vector
    have h4 : ‖inner ℂ V.omega p‖ = ‖V.flow.E a ũ‖ ^ 2 := by
      rw [hp, inner_omega_pairVec V hc hodd oddCoeff H, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
        abs_norm, turnVec_along V (placed_odd hbt hbc h₀) oddCoeff hodd a he]
    -- (v) its norm is at most `M`
    have h5 : ‖p‖ ≤ M := by
      rw [hp, norm_pairVec V hc hodd oddCoeff hb H, quadVec_along V hc (placed_odd hbt hbc h₀) oddCoeff hodd a he 0]
      exact norm_flow_le a _
    have h6 : ‖p‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h5 2
    have h7 : ‖inner ℂ u (V.flow.E (t + t) u)‖ ^ 2
        ≤ ‖quadVec V hc (oddWords b (carry w₀ ((a : ℝ) • basis c))) hodd oddCoeff (t + t)‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [h4] at h3
    have h8 : (κ ^ n) ^ 2 * ‖p‖ ^ 2 ≤ (κ ^ n) ^ 2 * M ^ 2 := mul_le_mul_of_nonneg_left h6 (sq_nonneg _)
    have h9 : (‖V.flow.E a ũ‖ ^ 2) ^ 2 = ‖V.flow.E a ũ‖ ^ 4 := by ring
    linarith
  -- move the copies apart
  have h0 : V.flow.orth ũ = 0 := by
    rw [orth_eq_of_uniqueHeat V hb hu, inner_omega_turnVec_odd V hbt hbc H h₀, zero_smul]
  have hlim : Tendsto (fun a : ℝ≥0 => ‖V.flow.E a ũ‖ ^ 4 + (κ ^ n) ^ 2 * M ^ 2) atTop
      (𝓝 ((0 : ℝ) ^ 4 + (κ ^ n) ^ 2 * M ^ 2)) := by
    have hn := (V.flow.emerges ũ).norm
    rw [h0, norm_zero] at hn
    exact (hn.pow 4).add tendsto_const_nhds
  have hfin := ge_of_tendsto' hlim hbound
  rw [zero_pow (by norm_num), zero_add, ← mul_pow] at hfin
  have hM0 : 0 ≤ κ ^ n * M := mul_nonneg (pow_nonneg hκ n) (norm_nonneg _)
  have hle : ‖inner ℂ u (V.flow.E (t + t) u)‖ ≤ κ ^ n * M := by
    nlinarith [norm_nonneg (inner ℂ u (V.flow.E (t + t) u))]
  rw [hkey]
  exact hle

lemma inner_omega_even' (σ : Swap V) (u : V.H) : inner ℂ V.omega (σ.even u) = inner ℂ V.omega u := by
  unfold Swap.even
  rw [inner_smul_right, inner_add_right, σ.inner_omega_W]
  ring

/-- From the discrete steps to every time. -/
lemma sq_le_exp {ℓ : ℝ≥0} {κ : ℝ} (hℓ : 0 < ℓ) (hκ0 : 0 < κ) (hκ1 : κ < 1) {z : V.H} {c₀ K : ℝ}
    (hK0 : 0 ≤ K) (hK : ∀ N : ℕ, ‖V.flow.E (N • ℓ) z‖ ^ 2 ≤ c₀ + κ ^ N * K) (τ : ℝ≥0) :
    ‖V.flow.E τ z‖ ^ 2 ≤ c₀ + κ⁻¹ * Real.exp (-(-Real.log κ / ℓ) * τ) * K := by
  have hℓ' : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = ⌊(τ : ℝ) / (ℓ : ℝ)⌋₊ := ⟨_, rfl⟩
  have hkle : (k : ℝ) ≤ (τ : ℝ) / ℓ := by rw [hk]; exact Nat.floor_le (by positivity)
  have hklt : (τ : ℝ) / ℓ < k + 1 := by rw [hk]; exact Nat.lt_floor_add_one _
  have hcoe : ((k • ℓ : ℝ≥0) : ℝ) = k * ℓ := by simp [nsmul_eq_mul]
  have hkt : k • ℓ ≤ τ := by
    rw [← NNReal.coe_le_coe, hcoe]
    calc (k : ℝ) * ℓ ≤ ((τ : ℝ) / ℓ) * ℓ := mul_le_mul_of_nonneg_right hkle hℓ'.le
      _ = τ := by field_simp
  have h1 : ‖V.flow.E τ z‖ ≤ ‖V.flow.E (k • ℓ) z‖ := by
    have hsplit : V.flow.E τ z = V.flow.E (τ - k • ℓ) (V.flow.E (k • ℓ) z) := by
      rw [← ContinuousLinearMap.comp_apply, ← V.flow.time, tsub_add_cancel_of_le hkt]
    rw [hsplit]
    exact norm_flow_le _ _
  have hlog : Real.log κ < 0 := Real.log_neg hκ0 hκ1
  have h3 : κ ^ k ≤ κ⁻¹ * Real.exp (-(-Real.log κ / ℓ) * τ) := by
    have e1 : κ ^ k = Real.exp (k * Real.log κ) := by rw [Real.exp_nat_mul, Real.exp_log hκ0]
    have e2 : κ⁻¹ * Real.exp (-(-Real.log κ / ℓ) * τ) = Real.exp (((τ : ℝ) / ℓ - 1) * Real.log κ) := by
      rw [← Real.exp_log (inv_pos.mpr hκ0), Real.log_inv, ← Real.exp_add]
      congr 1
      field_simp
      ring
    rw [e1, e2, Real.exp_le_exp]
    exact mul_le_mul_of_nonpos_right (by linarith) hlog.le
  have h2 := hK k
  have h4 : ‖V.flow.E τ z‖ ^ 2 ≤ ‖V.flow.E (k • ℓ) z‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h5 : κ ^ k * K ≤ κ⁻¹ * Real.exp (-(-Real.log κ / ℓ) * τ) * K := mul_le_mul_of_nonneg_right h3 hK0
  linarith

end bound

/-! ## Moving a word along a spatial axis -/

lemma gram_along {G : Gauge} {L : Register G} {T : Table L} (hhom : T.Homogeneous) {c : Axis}
    (hc : c ≠ timeAxis) {W : L.Word} (hW : Positive W timeAxis) (a τ : ℝ) (hτ : 0 ≤ τ) :
    T.gram timeAxis (carry W (a • basis c)) (carry (carry W (a • basis c)) (τ • basis timeAxis))
      = T.gram timeAxis W (carry W (τ • basis timeAxis)) := by
  unfold Table.gram
  rw [reflect_carry, ortho_move_smul, move_mirror_basis (Ne.symm hc), carry_carry W (a • basis c),
    ← carry_append]
  exact invariance hhom (twoSides hW ⟨still hW.1 _, pos_carry hW.2 (by simp [basis_eq, hτ])⟩) _

/-! ## The door through the selected phase -/

section main

open YM.Spec YM.OPE YM.OPE.Orbits YM.Boundary

lemma axis0_ne : (0 : Axis) ≠ timeAxis := by decide
lemma axis1_ne : (1 : Axis) ≠ timeAxis := by decide
lemma axis01 : (0 : Axis) ≠ 1 := by decide

variable {g : GaugeGroup} {C : Family g.core} {o : Extraction.Order} {S : Table C.book}
variable (F : Final C o S) (Q : Reader F.sector.derivatives F.sector.turns F.room.kernel.spin)

/-- The mirror of the axis `0` as a swap of the chamber of the selected phase. -/
def selectedSwap : Swap F.α.leaps := swap F.α.leaps (F.phase.phase.states F.α.atPoint).spin 0 axis0_ne

/-- **Decay of the selected phase from a bound on placed words.** If every word placed in `t > 0, x₁ > 0` satisfies
`‖e^{−NℓH} z‖² ≤ |⟪Ω, z⟫|² + κᴺ K` in the chamber of the selected phase, every word of the selected phase decays at
the rate `−log κ / (2ℓ)` (the word is moved along the axis `1` first, by their translation invariance). -/
theorem diagonalDecay_of_placed {ℓ : ℝ≥0} {κ : ℝ} (hℓ : 0 < ℓ) (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (hpl : ∀ (w' : C.book.Word) (h' : Placed (c := (1 : Axis)) w'), ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ,
      ‖F.α.leaps.flow.E (N • ℓ) (F.α.leaps.GNS.plant ⟨w', h'.1⟩)‖ ^ 2
        ≤ ‖inner ℂ F.α.leaps.omega (F.α.leaps.GNS.plant ⟨w', h'.1⟩)‖ ^ 2 + κ ^ N * K) :
    (hierarchy F Q).DiagonalDecay starTag (-Real.log κ / (2 * ℓ)) := by
  intro n a x hx
  have hs := (F.phase.phase.states F.α.atPoint).laws.toSymmetric
  have hr : (F.α.ensemble F.α.atPoint).respects S := fun d => (F.phase.phase.retains F.α.atPoint d).symm.le
  set W := (futureWord a x hx).val with hWdef
  have hW : Positive W timeAxis := (futureWord a x hx).property
  have hev : ∀ᶠ s : ℝ≥0 in atTop, ∀ p ∈ W, 0 < p.1 (1 : Axis) + s := by
    have hp : ∀ p ∈ W, ∀ᶠ s : ℝ≥0 in atTop, 0 < p.1 (1 : Axis) + s := fun p _ =>
      ((NNReal.tendsto_coe_atTop.mpr (tendsto_id (x := (atTop : Filter ℝ≥0)))).eventually
        (eventually_gt_atTop (-p.1 (1 : Axis)))).mono fun s hs => by simp only [id_eq] at hs; linarith
    simpa using (eventually_all_finset W.toFinset).mpr fun p hp' => hp p (by simpa using hp')
  obtain ⟨s₀, hs₀⟩ := hev.exists
  set w' := carry W ((s₀ : ℝ) • basis (1 : Axis)) with hw'
  have h' : Placed (c := (1 : Axis)) w' := by
    refine ⟨⟨still hW.1 _, pos_carry hW.2 (by simp [basis_eq, Ne.symm axis1_ne])⟩, ⟨still hW.1 _, ?_⟩⟩
    intro p hp
    simp only [hw', carry, List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    show 0 < (q.1 + (s₀ : ℝ) • basis (1 : Axis)) (1 : Axis)
    simpa [basis_eq] using hs₀ q hq
  set V := F.α.leaps with hV
  obtain ⟨K, hK0, hN⟩ := hpl w' h'
  set z := V.GNS.plant ⟨w', h'.1⟩ with hz
  set c₀ := ‖inner ℂ V.omega z‖ ^ 2 with hc₀
  refine ⟨κ⁻¹ * K, 0, (c₀ : ℂ), fun t _ ht0 => ?_⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ≥0, (τ : ℝ) = t / 2 := ⟨⟨t / 2, by linarith⟩, rfl⟩
  have htt : (⟨t, ht0⟩ : ℝ≥0) = τ + τ := by
    apply NNReal.eq
    rw [NNReal.coe_add, hτ]
    show t = t / 2 + t / 2
    ring
  have hval : (hierarchy F Q).correlation (some (hierarchy F Q).selected) (Fin.append (fun i => starTag (a i.rev)) a)
      (WithLp.toLp 2 (Fin.append (Hierarchy.reflected x) fun j => x j + Hierarchy.timeShift t))
      = inner ℂ z (V.flow.E (τ + τ) z) := by
    have h1 := gram_travel_eq_useAt hs hr a x hx t ht0
    have h2 : (F.α.ensemble F.α.atPoint).gram YM.timeAxis (futureWord a x hx).val
        (YM.OS.travel (futureWord a x hx) ⟨t, ht0⟩).val = inner ℂ z (V.flow.E (τ + τ) z) := by
      rw [← htt, hz, ← V.atBirth, V.GNS.measure]
      exact (gram_along (F.phase.phase.states F.α.atPoint).translations axis1_ne hW s₀ t ht0).symm
    exact (show _ = (F.α.ensemble F.α.atPoint).gram YM.timeAxis (futureWord a x hx).val
      (YM.OS.travel (futureWord a x hx) ⟨t, ht0⟩).val from h1.symm).trans h2
  rw [hval, inner_E_add_self]
  have hlow : c₀ ≤ ‖V.flow.E τ z‖ ^ 2 := by
    have h := norm_inner_le_norm (𝕜 := ℂ) V.omega (V.flow.E τ z)
    rw [inner_omega_E, show ‖V.omega‖ = 1 from YM.OS.nil_norm V.GNS (F.phase.phase.states F.α.atPoint).laws,
      one_mul] at h
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  have hup := sq_le_exp hℓ hκ0 hκ1 hK0 hN τ
  have hexp : Real.exp (-(-Real.log κ / ℓ) * τ) = Real.exp (-(-Real.log κ / (2 * ℓ)) * t) := by
    have hℓ' : (ℓ : ℝ) ≠ 0 := by exact_mod_cast hℓ.ne'
    congr 1
    rw [hτ]
    field_simp
  rw [hexp] at hup
  rw [show ((‖V.flow.E τ z‖ ^ 2 : ℝ) : ℂ) - (c₀ : ℂ) = ((‖V.flow.E τ z‖ ^ 2 - c₀ : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  calc ‖V.flow.E τ z‖ ^ 2 - c₀ ≤ κ⁻¹ * Real.exp (-(-Real.log κ / (2 * ℓ)) * t) * K := by linarith
    _ = κ⁻¹ * K * Real.exp (-(-Real.log κ / (2 * ℓ)) * t) := by ring

/-- **The even gap of the selected phase gives decay of every word of the selected phase**, at half the rate on the
odd sector: the rate `−log κ / (2ℓ)`. -/
theorem diagonalDecay_of_evenGap {ℓ : ℝ≥0} {κ : ℝ} (hℓ : 0 < ℓ) (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (hg : EvenGap F.α.leaps (selectedSwap F) ℓ κ) :
    (hierarchy F Q).DiagonalDecay starTag (-Real.log κ / (2 * ℓ)) := by
  refine diagonalDecay_of_placed F Q hℓ hκ0 hκ1 fun w' h' => ?_
  set V := F.α.leaps with hV
  set z := V.GNS.plant ⟨w', h'.1⟩ with hz
  set σ := selectedSwap F with hσ
  set M := ‖quadVec V axis1_ne (oddWords 0 w') (placed_odd axis0_ne axis01 h') oddCoeff 0‖ with hM
  set K := ‖z‖ ^ 2 + M with hK
  refine ⟨K, by positivity, fun N => ?_⟩
  have hsplit := σ.norm_sq_even_add_odd (V.flow.E (N • ℓ) z)
  rw [← σ.E_even, ← σ.E_odd] at hsplit
  have he : ‖V.flow.E (N • ℓ) (σ.even z)‖ ^ 2
      ≤ ‖inner ℂ V.omega (σ.even z)‖ ^ 2 + (κ ^ N) ^ 2 * ‖σ.even z‖ ^ 2 :=
    even_bound (F.phase.phase.states F.α.atPoint).laws hg hκ0.le N (σ.W_even z)
  have ho : ‖V.flow.E (N • ℓ) (σ.odd z)‖ ^ 2 ≤ κ ^ N * M :=
    odd_bound (F.phase.phase.states F.α.atPoint).laws (F.phase.phase.states F.α.atPoint).spin
      F.phase.phase.heat axis1_ne axis0_ne axis01 hκ0.le hg h' N
  rw [inner_omega_even'] at he
  have hne : ‖σ.even z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    have := σ.norm_sq_even_add_odd z
    nlinarith [sq_nonneg ‖σ.odd z‖]
  have hp1 : κ ^ N ≤ 1 := pow_le_one₀ hκ0.le hκ1.le
  have hp0 : 0 ≤ κ ^ N := pow_nonneg hκ0.le N
  have hsq : (κ ^ N) ^ 2 ≤ κ ^ N := by nlinarith
  have h1 : (κ ^ N) ^ 2 * ‖σ.even z‖ ^ 2 ≤ κ ^ N * ‖z‖ ^ 2 := mul_le_mul hsq hne (sq_nonneg _) hp0
  have h2 : κ ^ N * K = κ ^ N * ‖z‖ ^ 2 + κ ^ N * M := by rw [hK]; ring
  linarith

/-- The mass gap of the selected phase from its even gap. -/
theorem hasMassGap_of_evenGap {order : ℕ → ℕ} (hT : (hierarchy F Q).Properties order) {ℓ : ℝ≥0} {κ : ℝ}
    (hℓ : 0 < ℓ) (hκ0 : 0 < κ) (hκ1 : κ < 1) (hg : EvenGap F.α.leaps (selectedSwap F) ℓ κ) :
    ∃ Δ : ℝ, (hierarchy F Q).theory.HasMassGap Δ :=
  ⟨_, Hierarchy.hasMassGap_of_diagonalDecay hT (hierarchy_euclideanVectorsWith F Q)
    (div_pos (neg_pos.mpr (Real.log_neg hκ0 hκ1)) (mul_pos two_pos (by exact_mod_cast hℓ)))
    (diagonalDecay_of_evenGap F Q hℓ hκ0 hκ1 hg)⟩

end main

/-- **The gap of the even sector of the selected phase (open).** For every family with the data of the construction,
one step of the transfer semigroup of the selected phase contracts, by some `κ < 1`, every vector that is even under
the mirror of the axis `0` and orthogonal to the vacuum. Nothing is asked of the odd sector. -/
def SelectedEvenGap : Prop :=
  ∀ (g : GaugeGroup), g.IsSimple → ∀ (C : YM.Family g.core) (o : YM.Extraction.Order) (S : YM.Table C.book)
    (F : YM.Spec.Final C o S), ∃ (ℓ : ℝ≥0) (κ : ℝ), 0 < ℓ ∧ 0 < κ ∧ κ < 1 ∧
      EvenGap F.α.leaps (selectedSwap F) ℓ κ

/-- **The door**: the gap of the even sector of the selected phase gives the terminal. -/
theorem jointExistenceWithGap_of_selectedEvenGap (h : SelectedEvenGap) : JointExistenceWithGap := by
  intro g hg
  obtain ⟨C, -, -, hreg, orders⟩ := YangMills.constructed.{0, 0} g hg 1 zero_lt_one
  refine ⟨wilsonFamily C, hreg, fun p hp => ?_⟩
  obtain ⟨q, S, F, L, Q, M, X, core, -⟩ := orders ⟨.full, ⟨p, hp⟩⟩
  obtain ⟨ℓ, κ, hℓ, hκ0, hκ1, hc⟩ := h g hg C _ S F
  obtain ⟨Δ, hΔ⟩ := hasMassGap_of_evenGap F Q core hℓ hκ0 hκ1 hc
  exact ⟨q.per, q.per.monotone, hierarchy F Q, core, Δ, hΔ⟩

end YangMills.OddFromEven
