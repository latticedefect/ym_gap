import YMGap.OddFromEven

/-!
# All three spatial mirrors: every sector from the fully even one (2026-11-19)

## Where this comes from

Tom, 2026-11-19, on `OddFromEven` (the odd sector of one mirror from its even sector): "Yes, all three". The three
spatial mirrors commute, so the chamber splits into eight sectors; the vacuum is in the sector fixed by all three.
This file proves that a gap on that one sector gives every word of the selected phase the decay, so the other seven
sectors come free.

## The mechanism

`OddFromEven` doubles a piece across the mirror `c` (here the axis `1`). The double is even under each other mirror
`b` when the piece is an eigenvector of `b` (`pairVec_even_other`: a sign squared). Its parity under `c` itself is
not set by the piece's `c`-parity. The mirror `c` swaps the two copies and conjugates them (`act_pair_self`), so it
fixes the double of a **self-conjugate** family (`pairVec_even_self`). Every combination is `Re + i Im` with both
parts self-conjugate families (`conjW`, `reF`, `imF`, `vec_re_im`). No antilinear operator is built: the parts are
families of words and their conjugates. So the double of each part of a piece that is an eigenvector of the two
mirrors other than `c` lies in the fully even sector (`Even3`). The vacuum misses its turned vector as soon as the
piece is odd under some mirror (`inner_omega_turnVec_eigen`), and `double_bound` (the argument of `odd_bound` for any
family) gives the piece `√κ` per step.

A piece split by the mirror `c` is no longer placed in `x_c > 0`. So the word, placed in `x₀ > 0, x₁ > 0` (moved along
the axis `0` by their unitary spatial translations, `norm_E_over`, `inner_omega_over`), is cut as

  `z = Z₃ + P₀⁺ U + P₂⁻P₀⁺ z + P₂⁺P₀⁻ z + P₂⁻P₀⁻ z`,  `U = P₁⁻P₂⁺ z`,  `Z₃ = P₁⁺P₂⁺P₀⁺ z`

(`P_b^±` the projections of the mirror `b`, `even_even_comm`, `odd_even_comm`). The three middle pieces are split by
`0` and `2` only and are doubled across `1` (`piece_bound1`); `U` is split by `1` and `2` only and is doubled across
`0` (`piece_bound0`), and `‖P₀⁺ x‖ ≤ ‖x‖`; `Z₃` is fully even and the gap applies to it directly.

## What is here

* Words and families: `act_pair_self`, `splitW`, `conjW`, `splitF`, `reF`, `imF`, `Eigen`, `SelfConj`, `along`, and
  how each operation keeps the eigenvalues and the self-conjugacy (`eigen_split_self`, `eigen_split_other`,
  `eigen_conj_re`, `eigen_conj_im`, `selfConj_re`, `selfConj_im`, `eigen_along`, `selfConj_along`).
* The chamber: `plant_perm` (permuted words have the same vector), **`pairVec_even_other`**, **`pairVec_even_self`**,
  `inner_omega_turnVec_eigen`, `vec_split`, `vec_re_im`, `Even3`, `sector_pow`, `sector_bound`, **`double_bound`**,
  `W_comm`, `piece_bound1`, `piece_bound0`.
* **`word_bound`**, `word_bound1`: in a chamber with a unique vacuum, `FullEvenGap` with `κ` gives every placed word
  `‖e^{−NℓH} z‖² ≤ |⟪Ω, z⟫|² + κᴺ K`.
* The selected phase: `diagonalDecay_of_fullEvenGap` (rate `−log κ / (2ℓ)`, through `OddFromEven.diagonalDecay_of_placed`),
  `hasMassGap_of_fullEvenGap`, **`SelectedFullEvenGap`** (open) and the door
  **`jointExistenceWithGap_of_selectedFullEvenGap`**; `selectedFullEvenGap_of_selectedEvenGap`: it is weaker than the
  input of `OddFromEven`.

## What it does not do

`SelectedFullEvenGap` asks the gap on the vectors fixed by the three mirrors, orthogonal to the vacuum. That sector
still holds more than the lightest even states: under the 48 symmetries of the cube it is the sum of the
representations that are trivial on the mirrors, and the quarter turns are not used to split it. It is not compared
with the `sorry` `WordLossContraction` (mixed state, single words). The mixed state is not treated: the doubling
needs a unique vacuum. Nothing here is on the lattice.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.ThreeMirrors

open YM YM.OS YM.Word YangMills.ParitySwap YangMills.OddFromEven Filter Topology
open scoped NNReal InnerProductSpace

lemma axis2_ne : (2 : Axis) ≠ timeAxis := by decide
lemma axis21 : (2 : Axis) ≠ 1 := by decide
lemma axis10 : (1 : Axis) ≠ 0 := by decide

/-! ## Words -/

section words

variable {G : Gauge} {L : Register G}

lemma conj_positive {A : L.Word} {a : Axis} (h : Positive A a) : Positive (conjugate A) a := by
  refine ⟨?_, ?_⟩
  · rw [locations, show (conjugate A).map Prod.fst = A.map Prod.fst from by
      simp only [conjugate, List.map_map]; rfl]
    exact locations.mp h.1
  · intro p hp
    simp only [conjugate, List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    exact h.2 q hq

lemma placed_conjugate {c : Axis} {A : L.Word} (hA : Placed (c := c) A) : Placed (c := c) (conjugate A) :=
  ⟨conj_positive hA.1, conj_positive hA.2⟩

lemma act_append' (s : Signed) (A B : L.Word) : act s (A ++ B) = act s A ++ act s B := List.map_append

/-- **The mirror `c` swaps the two copies of a pair across `c = 0`**, conjugating both (as a multiset). -/
lemma act_pair_self (c : Axis) (A B : L.Word) :
    List.Perm (act (Signed.mirror c) (pair c A B)) (pair c (conjugate B) (conjugate A)) := by
  have h1 : act (Signed.mirror c) (pair c A B) = conjugate A.reverse ++ act (Signed.mirror c) B := by
    unfold pair
    rw [act_append', show reflect A c = act (Signed.mirror c) (conjugate A.reverse) from rfl, act_mirror_twice]
  have h2 : pair c (conjugate B) (conjugate A) = act (Signed.mirror c) B.reverse ++ conjugate A := by
    unfold pair
    show act _ (conjugate (conjugate B).reverse) ++ _ = _
    rw [show (conjugate B).reverse = conjugate B.reverse from (List.map_reverse ..).symm, conjugate_conjugate]
  rw [h1, h2]
  refine (((List.reverse_perm A).map _).append_right _ : List.Perm (conjugate A.reverse ++ act (Signed.mirror c) B)
    (conjugate A ++ act (Signed.mirror c) B)).trans ?_
  exact List.perm_append_comm.trans ((((List.reverse_perm B).map _).symm).append_right _)

lemma act_mirror_comm (a b : Axis) (X : L.Word) :
    act (Signed.mirror a) (act (Signed.mirror b) X) = act (Signed.mirror b) (act (Signed.mirror a) X) := by
  rw [← act_mul', mirror_comm, act_mul']

lemma act_mirror_along {b c : Axis} (hbc : b ≠ c) (X : L.Word) (a : ℝ) :
    act (Signed.mirror b) (carry X (a • basis c)) = carry (act (Signed.mirror b) X) (a • basis c) := by
  rw [act_carry, ortho_move_smul, move_mirror_basis hbc]

/-! ### Families of words -/

variable {ι : Type} [Fintype ι]

/-- A family and its image under `s`. -/
def splitW (s : Signed) (w : ι → L.Word) : Bool × ι → L.Word := fun p => if p.1 then act s (w p.2) else w p.2

/-- A family and its conjugate. -/
def conjW (w : ι → L.Word) : Bool × ι → L.Word := fun p => if p.1 then conjugate (w p.2) else w p.2

/-- The coefficients of `(1 + ε s)/2`. -/
def splitF (ε : ℂ) (f : ι → ℂ) : Bool × ι → ℂ := fun p => if p.1 then ε * f p.2 / 2 else f p.2 / 2

/-- The coefficients of the real part `(u + K u)/2`. -/
def reF (f : ι → ℂ) : Bool × ι → ℂ := fun p => if p.1 then star (f p.2) / 2 else f p.2 / 2

/-- The coefficients of the imaginary part `(u − K u)/(2i) = −i(u − K u)/2`. -/
def imF (f : ι → ℂ) : Bool × ι → ℂ := fun p => if p.1 then Complex.I * star (f p.2) / 2 else -(Complex.I * f p.2) / 2

/-- The family is carried into itself by `s`, with the eigenvalue `ε`. -/
def Eigen (s : Signed) (ε : ℂ) (w : ι → L.Word) (f : ι → ℂ) : Prop :=
  ∃ τ : Equiv.Perm ι, (∀ i, act s (w i) = w (τ i)) ∧ ∀ i, f (τ i) = ε * f i

/-- The family is its own conjugate: conjugate words, conjugate coefficients. -/
def SelfConj (w : ι → L.Word) (f : ι → ℂ) : Prop :=
  ∃ κ : Equiv.Perm ι, (∀ i, conjugate (w i) = w (κ i)) ∧ ∀ i, f (κ i) = star (f i)

/-- `not` on `Bool`. -/
def notEquiv : Equiv.Perm Bool := ⟨not, not, Bool.not_not, Bool.not_not⟩

lemma eigen_split_self (b : Axis) {ε : ℂ} (hε : ε * ε = 1) (w : ι → L.Word) (f : ι → ℂ) :
    Eigen (Signed.mirror b) ε (splitW (Signed.mirror b) w) (splitF ε f) := by
  refine ⟨Equiv.prodCongr notEquiv (Equiv.refl ι), fun p => ?_, fun p => ?_⟩
  · rcases p with ⟨x, i⟩
    cases x
    · rfl
    · exact act_mirror_twice b (w i)
  · rcases p with ⟨x, i⟩
    cases x
    · simp [splitF, notEquiv]; ring
    · simp only [splitF, notEquiv, Equiv.prodCongr_apply, Prod.map, Equiv.coe_fn_mk, Bool.not_true,
        Equiv.refl_apply]
      simp only [Bool.false_eq_true, if_false, if_true]
      linear_combination (f i / 2) * hε.symm

lemma eigen_split_other (b b' : Axis) {ε ε' : ℂ} {w : ι → L.Word} {f : ι → ℂ}
    (he : Eigen (Signed.mirror b') ε' w f) :
    Eigen (Signed.mirror b') ε' (splitW (Signed.mirror b) w) (splitF ε f) := by
  obtain ⟨τ, hw, hf⟩ := he
  refine ⟨Equiv.prodCongr (Equiv.refl Bool) τ, fun p => ?_, fun p => ?_⟩
  · rcases p with ⟨x, i⟩
    cases x
    · exact hw i
    · show act _ (act _ (w i)) = act _ (w (τ i))
      rw [act_mirror_comm, hw]
  · rcases p with ⟨x, i⟩
    cases x
    · show f (τ i) / 2 = ε' * (f i / 2)
      rw [hf]; ring
    · show ε * f (τ i) / 2 = ε' * (ε * f i / 2)
      rw [hf]; ring

lemma eigen_conj_re {s : Signed} {ε : ℂ} (hε : star ε = ε) {w : ι → L.Word} {f : ι → ℂ}
    (he : Eigen s ε w f) : Eigen s ε (conjW w) (reF f) := by
  obtain ⟨τ, hw, hf⟩ := he
  refine ⟨Equiv.prodCongr (Equiv.refl Bool) τ, fun p => ?_, fun p => ?_⟩
  · rcases p with ⟨x, i⟩
    cases x
    · exact hw i
    · show act s (conjugate (w i)) = conjugate (w (τ i))
      rw [← commutes_conjugate, hw]
  · rcases p with ⟨x, i⟩
    cases x
    · show f (τ i) / 2 = ε * (f i / 2)
      rw [hf]; ring
    · show star (f (τ i)) / 2 = ε * (star (f i) / 2)
      rw [hf, star_mul', hε]; ring

lemma eigen_conj_im {s : Signed} {ε : ℂ} (hε : star ε = ε) {w : ι → L.Word} {f : ι → ℂ}
    (he : Eigen s ε w f) : Eigen s ε (conjW w) (imF f) := by
  obtain ⟨τ, hw, hf⟩ := he
  refine ⟨Equiv.prodCongr (Equiv.refl Bool) τ, fun p => ?_, fun p => ?_⟩
  · rcases p with ⟨x, i⟩
    cases x
    · exact hw i
    · show act s (conjugate (w i)) = conjugate (w (τ i))
      rw [← commutes_conjugate, hw]
  · rcases p with ⟨x, i⟩
    cases x
    · show -(Complex.I * f (τ i)) / 2 = ε * (-(Complex.I * f i) / 2)
      rw [hf]; ring
    · show Complex.I * star (f (τ i)) / 2 = ε * (Complex.I * star (f i) / 2)
      rw [hf, star_mul', hε]; ring

lemma selfConj_re (w : ι → L.Word) (f : ι → ℂ) : SelfConj (conjW w) (reF f) := by
  refine ⟨Equiv.prodCongr notEquiv (Equiv.refl ι), fun p => ?_, fun p => ?_⟩
  · rcases p with ⟨x, i⟩
    cases x
    · rfl
    · exact conjugate_conjugate (w i)
  · rcases p with ⟨x, i⟩
    cases x
    · show star (f i) / 2 = star (f i / 2)
      rw [star_div₀, star_ofNat]
    · show f i / 2 = star (star (f i) / 2)
      rw [star_div₀, star_ofNat, star_star]

lemma selfConj_im (w : ι → L.Word) (f : ι → ℂ) : SelfConj (conjW w) (imF f) := by
  have hI : star Complex.I = -Complex.I := Complex.conj_I
  refine ⟨Equiv.prodCongr notEquiv (Equiv.refl ι), fun p => ?_, fun p => ?_⟩
  · rcases p with ⟨x, i⟩
    cases x
    · rfl
    · exact conjugate_conjugate (w i)
  · rcases p with ⟨x, i⟩
    cases x
    · show Complex.I * star (f i) / 2 = star (-(Complex.I * f i) / 2)
      rw [star_div₀, star_ofNat, star_neg, star_mul', hI]; ring
    · show -(Complex.I * f i) / 2 = star (Complex.I * star (f i) / 2)
      rw [star_div₀, star_ofNat, star_mul', hI, star_star]; ring

/-- The family moved by `a` along the axis `c`. -/
def along (c : Axis) (a : ℝ≥0) (w : ι → L.Word) : ι → L.Word := fun i => carry (w i) ((a : ℝ) • basis c)

lemma eigen_along {b c : Axis} (hbc : b ≠ c) (a : ℝ≥0) {ε : ℂ} {w : ι → L.Word} {f : ι → ℂ}
    (he : Eigen (Signed.mirror b) ε w f) : Eigen (Signed.mirror b) ε (along c a w) f := by
  obtain ⟨τ, hw, hf⟩ := he
  exact ⟨τ, fun i => by show act _ (carry _ _) = carry _ _; rw [act_mirror_along hbc, hw], hf⟩

lemma selfConj_along (c : Axis) (a : ℝ≥0) {w : ι → L.Word} {f : ι → ℂ} (h : SelfConj w f) :
    SelfConj (along c a w) f := by
  obtain ⟨κ, hw, hf⟩ := h
  exact ⟨κ, fun i => by show conjugate (carry _ _) = carry _ _; rw [conjugate_carry, hw], hf⟩

lemma placed_splitW {b c : Axis} (hbt : b ≠ timeAxis) (hbc : b ≠ c) {w : ι → L.Word}
    (hw : ∀ i, Placed (c := c) (w i)) : ∀ p, Placed (c := c) (splitW (Signed.mirror b) w p) := by
  rintro ⟨x, i⟩
  cases x
  · exact hw i
  · exact placed_mirror hbt hbc (hw i)

lemma placed_conjW {c : Axis} {w : ι → L.Word} (hw : ∀ i, Placed (c := c) (w i)) :
    ∀ p, Placed (c := c) (conjW w p) := by
  rintro ⟨x, i⟩
  cases x
  · exact hw i
  · exact placed_conjugate (hw i)

lemma placed_along' {c : Axis} (hc : c ≠ timeAxis) {w : ι → L.Word} (hw : ∀ i, Placed (c := c) (w i))
    (a : ℝ≥0) : ∀ i, Placed (c := c) (along c a w i) := fun i => placed_along hc (hw i) a

end words

/-! ## In the chamber -/

section chamber

variable {G : YM.Gauge} {C : YM.Family G} {T : YM.Table C.book} (V : YM.OS.Chamber T YM.timeAxis)
variable {ι : Type} [Fintype ι]

/-- **Words that are permutations of each other have the same vector.** -/
lemma plant_perm (hb : T.Basic) {X Y : C.book.Word} (hXY : List.Perm X Y) (hX : Positive X timeAxis)
    (hY : Positive Y timeAxis) : V.GNS.plant ⟨X, hX⟩ = V.GNS.plant ⟨Y, hY⟩ := by
  have hrefl : ∀ {A A' : C.book.Word}, List.Perm A A' →
      List.Perm (reflect A timeAxis) (reflect A' timeAxis) := by
    intro A A' h
    rw [reflectedPoint, reflectedPoint]
    exact ((List.reverse_perm A).trans (h.trans (List.reverse_perm A').symm)).map _
  have hg : ∀ (A B A' B' : Future C.book timeAxis), List.Perm A.val A'.val → List.Perm B.val B'.val →
      inner ℂ (V.GNS.plant A) (V.GNS.plant B) = inner ℂ (V.GNS.plant A') (V.GNS.plant B') := by
    intro A B A' B' hA hB
    rw [V.GNS.measure, V.GNS.measure]
    show T.expect (reflect A.val timeAxis ++ B.val) = T.expect (reflect A'.val timeAxis ++ B'.val)
    exact (T.order hb.toSymmetric (twoSides A.property B.property) ((hrefl hA).append hB)).symm
  have h1 := hg ⟨X, hX⟩ ⟨X, hX⟩ ⟨X, hX⟩ ⟨Y, hY⟩ (List.Perm.refl _) hXY
  have h2 := hg ⟨X, hX⟩ ⟨X, hX⟩ ⟨Y, hY⟩ ⟨X, hX⟩ hXY (List.Perm.refl _)
  have h3 := hg ⟨X, hX⟩ ⟨X, hX⟩ ⟨Y, hY⟩ ⟨Y, hY⟩ hXY hXY
  rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℂ), inner_sub_left, inner_sub_right, inner_sub_right,
    ← h1, ← h2, ← h3]
  ring

variable (H : T.RealSpin)

/-- **A mirror other than `c` fixes the double** of a family it carries into itself with a unit eigenvalue. -/
lemma pairVec_even_other {b c : Axis} (hc : c ≠ timeAxis) (hbt : b ≠ timeAxis) {w : ι → C.book.Word}
    (hw : ∀ i, Placed (c := c) (w i)) {f : ι → ℂ} {ε : ℂ} (hε : star ε * ε = 1)
    (he : Eigen (Signed.mirror b) ε w f) :
    (swap V H b hbt).W (pairVec V hc w hw f) = pairVec V hc w hw f := by
  obtain ⟨τ, hτw, hτf⟩ := he
  have hW : ∀ i j, (swap V H b hbt).W (V.GNS.plant ⟨pair c (w i) (w j), placed_pair hc (hw i) (hw j)⟩)
      = V.GNS.plant ⟨pair c (w (τ i)) (w (τ j)), placed_pair hc (hw _) (hw _)⟩ := by
    intro i j
    rw [swap_plant]
    apply plant_congr
    show act (Signed.mirror b) (pair c _ _) = _
    rw [act_pair, hτw, hτw]
  unfold pairVec
  simp only [map_sum, map_smul, hW]
  conv_rhs => rw [← Equiv.sum_comp τ]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [← Equiv.sum_comp τ]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hτf, hτf, star_mul']
  congr 1
  linear_combination (star (f i) * f j) * hε.symm

/-- **The mirror `c` fixes the double of a self-conjugate family**: it swaps the two copies and conjugates them. -/
lemma pairVec_even_self (hb : T.Basic) {c : Axis} (hc : c ≠ timeAxis) {w : ι → C.book.Word}
    (hw : ∀ i, Placed (c := c) (w i)) {f : ι → ℂ} (hs : SelfConj w f) :
    (swap V H c hc).W (pairVec V hc w hw f) = pairVec V hc w hw f := by
  obtain ⟨κ, hκw, hκf⟩ := hs
  have hW : ∀ i j, (swap V H c hc).W (V.GNS.plant ⟨pair c (w i) (w j), placed_pair hc (hw i) (hw j)⟩)
      = V.GNS.plant ⟨pair c (w (κ j)) (w (κ i)), placed_pair hc (hw _) (hw _)⟩ := by
    intro i j
    rw [swap_plant]
    refine (plant_perm V hb (act_pair_self c (w i) (w j))
      (move (Signed.mirror c) (spatial_mirror hc) ⟨pair c (w i) (w j), placed_pair hc (hw i) (hw j)⟩).property
      (placed_pair hc (placed_conjugate (hw j)) (placed_conjugate (hw i)))).trans ?_
    apply plant_congr
    rw [hκw j, hκw i]
  unfold pairVec
  simp only [map_sum, map_smul, hW]
  conv_rhs => rw [Finset.sum_comm, ← Equiv.sum_comp κ]
  refine Finset.sum_congr rfl fun a _ => ?_
  conv_rhs => rw [← Equiv.sum_comp κ]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hκf, hκf, star_star, mul_comm]

include H in
/-- **The vacuum misses the turned vector of a family odd under some signed permutation.** -/
lemma inner_omega_turnVec_eigen {c : Axis} {w : ι → C.book.Word} (hw : ∀ i, Placed (c := c) (w i))
    {f : ι → ℂ} {s : Signed} (he : Eigen s (-1) w f) :
    inner ℂ V.omega (turnVec V w (fun i => (hw i).2) f) = 0 := by
  obtain ⟨τ, hτw, hτf⟩ := he
  unfold turnVec
  rw [inner_sum]
  simp only [inner_smul_right]
  have e : ∀ i, inner ℂ V.omega (V.GNS.plant ⟨act (turn c) (w i), placed_turn (hw i).2⟩) = T.expect (w i) := by
    intro i
    rw [show V.omega = V.GNS.plant (air timeAxis) from rfl, V.GNS.measure]
    show T.expect (reflect [] timeAxis ++ _) = _
    rw [show reflect ([] : C.book.Word) timeAxis = [] from rfl, List.nil_append]
    exact acts_read (turn c) H (hw i).2.1
  simp only [e]
  have hS : ∑ i, f i * T.expect (w i) = -∑ i, f i * T.expect (w i) := by
    conv_lhs => rw [← Equiv.sum_comp τ]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hτf, ← hτw, acts_read s H (hw i).1.1]
    ring
  linear_combination (1 / 2 : ℂ) * hS

/-! ### The vectors of the families -/

lemma vec_unit (w₀ : C.book.Word) (h : Positive w₀ timeAxis) :
    vec V (fun _ : Unit => w₀) (fun _ => h) (fun _ => 1) = V.GNS.plant ⟨w₀, h⟩ := by
  unfold vec
  simp

/-- The split family is `(1 + ε W_b)/2` of the family. -/
lemma vec_split {b : Axis} (hbt : b ≠ timeAxis) {w : ι → C.book.Word} (hw : ∀ i, Positive (w i) timeAxis)
    (hw' : ∀ p, Positive (splitW (Signed.mirror b) w p) timeAxis) (ε : ℂ) (f : ι → ℂ) :
    vec V (splitW (Signed.mirror b) w) hw' (splitF ε f)
      = (1 / 2 : ℂ) • (vec V w hw f + ε • (swap V H b hbt).W (vec V w hw f)) := by
  have hW : ∀ i, (swap V H b hbt).W (V.GNS.plant ⟨w i, hw i⟩)
      = V.GNS.plant ⟨splitW (Signed.mirror b) w (true, i), hw' (true, i)⟩ := fun i => swap_plant H b hbt _
  have hF : ∀ i, V.GNS.plant ⟨splitW (Signed.mirror b) w (false, i), hw' (false, i)⟩
      = V.GNS.plant ⟨w i, hw i⟩ := fun i => rfl
  unfold vec
  rw [Fintype.sum_prod_type, Fintype.sum_bool, map_sum]
  simp only [map_smul, hW, hF]
  simp only [splitF, if_true, Bool.false_eq_true, if_false]
  rw [smul_add, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum, add_comm]
  simp only [smul_smul]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_ <;> congr 1 <;> ring

lemma vec_split_even {b : Axis} (hbt : b ≠ timeAxis) {w : ι → C.book.Word} (hw : ∀ i, Positive (w i) timeAxis)
    (hw' : ∀ p, Positive (splitW (Signed.mirror b) w p) timeAxis) (f : ι → ℂ) :
    vec V (splitW (Signed.mirror b) w) hw' (splitF 1 f) = (swap V H b hbt).even (vec V w hw f) := by
  rw [vec_split V H hbt hw hw' 1 f, one_smul]
  rfl

lemma vec_split_odd {b : Axis} (hbt : b ≠ timeAxis) {w : ι → C.book.Word} (hw : ∀ i, Positive (w i) timeAxis)
    (hw' : ∀ p, Positive (splitW (Signed.mirror b) w p) timeAxis) (f : ι → ℂ) :
    vec V (splitW (Signed.mirror b) w) hw' (splitF (-1) f) = (swap V H b hbt).odd (vec V w hw f) := by
  rw [vec_split V H hbt hw hw' (-1) f, neg_one_smul, ← sub_eq_add_neg]
  rfl

omit H in
/-- **Real and imaginary parts of a family**: `u = Re u + i Im u`, with both parts self-conjugate families. -/
lemma vec_re_im {w : ι → C.book.Word} (hw : ∀ i, Positive (w i) timeAxis)
    (hw' : ∀ p, Positive (conjW w p) timeAxis) (f : ι → ℂ) :
    vec V (conjW w) hw' (reF f) + Complex.I • vec V (conjW w) hw' (imF f) = vec V w hw f := by
  have hF : ∀ i, V.GNS.plant ⟨conjW w (false, i), hw' (false, i)⟩ = V.GNS.plant ⟨w i, hw i⟩ := fun i => rfl
  unfold vec
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool]
  simp only [hF]
  simp only [reF, imF, if_true, Bool.false_eq_true, if_false]
  rw [smul_add, Finset.smul_sum, Finset.smul_sum]
  simp only [smul_smul]
  rw [add_add_add_comm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  simp only [← add_smul]
  have e1 : ∀ x : ℂ, star x / 2 + Complex.I * (Complex.I * star x / 2) = 0 := by
    intro x; linear_combination (star x / 2) * Complex.I_mul_I
  have e2 : ∀ x : ℂ, x / 2 + Complex.I * (-(Complex.I * x) / 2) = x := by
    intro x; linear_combination (-(x / 2)) * Complex.I_mul_I
  simp only [e1, e2, zero_smul, Finset.sum_const_zero, zero_add]

/-! ### The fully even sector -/

/-- **The fully even sector**: fixed by the mirrors of the three spatial axes. -/
def Even3 (y : V.H) : Prop :=
  (swap V H 0 axis0_ne).W y = y ∧ (swap V H 1 axis1_ne).W y = y ∧ (swap V H 2 axis2_ne).W y = y

lemma even3_E (t : ℝ≥0) {y : V.H} (hy : Even3 V H y) : Even3 V H (V.flow.E t y) :=
  ⟨by rw [Swap.comm, hy.1], by rw [Swap.comm, hy.2.1], by rw [Swap.comm, hy.2.2]⟩

lemma even3_off {y : V.H} (hy : Even3 V H y) : Even3 V H (offVacuum V y) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [offVacuum, map_sub, map_smul, Swap.omega, hy.1, hy.2.1, hy.2.2]

omit H in
lemma sector_pow {P : V.H → Prop} (hPE : ∀ (t : ℝ≥0) y, P y → P (V.flow.E t y)) {ℓ : ℝ≥0} {κ : ℝ}
    (hg : ∀ y, P y → inner ℂ V.omega y = 0 → ‖V.flow.E ℓ y‖ ≤ κ * ‖y‖) (hκ : 0 ≤ κ) (n : ℕ) {y : V.H}
    (hy : P y) (hy0 : inner ℂ V.omega y = 0) : ‖V.flow.E (n • ℓ) y‖ ≤ κ ^ n * ‖y‖ := by
  induction n with
  | zero => simp [V.flow.eZero]
  | succ n ih =>
    rw [E_succ_nsmul]
    have h2 : inner ℂ V.omega (V.flow.E (n • ℓ) y) = 0 := by rw [inner_omega_E, hy0]
    calc ‖V.flow.E ℓ (V.flow.E (n • ℓ) y)‖ ≤ κ * ‖V.flow.E (n • ℓ) y‖ := hg _ (hPE _ _ hy) h2
      _ ≤ κ * (κ ^ n * ‖y‖) := mul_le_mul_of_nonneg_left ih hκ
      _ = κ ^ (n + 1) * ‖y‖ := by ring

omit H in
lemma sector_bound (hb : T.Basic) {P : V.H → Prop} (hPE : ∀ (t : ℝ≥0) y, P y → P (V.flow.E t y))
    (hPoff : ∀ y, P y → P (offVacuum V y)) {ℓ : ℝ≥0} {κ : ℝ}
    (hg : ∀ y, P y → inner ℂ V.omega y = 0 → ‖V.flow.E ℓ y‖ ≤ κ * ‖y‖) (hκ : 0 ≤ κ) (n : ℕ) {y : V.H}
    (hy : P y) : ‖V.flow.E (n • ℓ) y‖ ^ 2 ≤ ‖inner ℂ V.omega y‖ ^ 2 + (κ ^ n) ^ 2 * ‖y‖ ^ 2 := by
  have hd := omega_smul_add_offVacuum (V := V) y
  have hy'0 : inner ℂ V.omega (offVacuum V y) = 0 := inner_omega_offVacuum hb y
  have hE : V.flow.E (n • ℓ) y = inner ℂ V.omega y • V.omega + V.flow.E (n • ℓ) (offVacuum V y) := by
    conv_lhs => rw [← hd]
    rw [map_add, map_smul, E_omega]
  have hE0 : inner ℂ V.omega (V.flow.E (n • ℓ) (offVacuum V y)) = 0 := by rw [inner_omega_E, hy'0]
  rw [hE, norm_sq_omega_add hb _ _ hE0]
  have h1 := sector_pow V hPE hg hκ n (hPoff y hy) hy'0
  have h2 : ‖offVacuum V y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
    have := norm_sq_omega_add hb (inner ℂ V.omega y) (offVacuum V y) hy'0
    rw [hd] at this
    nlinarith [sq_nonneg ‖inner ℂ V.omega y‖]
  have h3 : ‖V.flow.E (n • ℓ) (offVacuum V y)‖ ^ 2 ≤ (κ ^ n) ^ 2 * ‖offVacuum V y‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h4 : (κ ^ n) ^ 2 * ‖offVacuum V y‖ ^ 2 ≤ (κ ^ n) ^ 2 * ‖y‖ ^ 2 :=
    mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
  linarith

include H in
/-- **The doubling bound for any family** (the argument of `OddFromEven.odd_bound`, for a family whose doubles
lie in a sector with a gap and whose turned vector the vacuum misses). -/
theorem double_bound (hb : T.Basic) (hu : V.UniqueHeat) {c : Axis} (hc : c ≠ timeAxis) {P : V.H → Prop}
    (hPE : ∀ (t : ℝ≥0) y, P y → P (V.flow.E t y)) (hPoff : ∀ y, P y → P (offVacuum V y))
    {ℓ : ℝ≥0} {κ : ℝ} (hκ : 0 ≤ κ) (hg : ∀ y, P y → inner ℂ V.omega y = 0 → ‖V.flow.E ℓ y‖ ≤ κ * ‖y‖)
    {w : ι → C.book.Word} (hw : ∀ i, Placed (c := c) (w i)) (f : ι → ℂ)
    (hP2 : ∀ a : ℝ≥0, P (pairVec V hc (along c a w) (placed_along' hc hw a) f))
    (hΩ : inner ℂ V.omega (turnVec V w (fun i => (hw i).2) f) = 0) (n : ℕ) :
    ‖V.flow.E (n • ℓ) (vec V w (fun i => (hw i).1) f)‖ ^ 2 ≤ κ ^ n * ‖quadVec V hc w hw f 0‖ := by
  set M := ‖quadVec V hc w hw f 0‖ with hM
  set u := vec V w (fun i => (hw i).1) f with hu_def
  set t : ℝ≥0 := n • ℓ with ht
  have hkey : ‖V.flow.E t u‖ ^ 2 = ‖inner ℂ u (V.flow.E (t + t) u)‖ := by
    rw [inner_E_add_self, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  set ũ := turnVec V w (fun i => (hw i).2) f with hũ
  have hbound : ∀ a : ℝ≥0,
      ‖inner ℂ u (V.flow.E (t + t) u)‖ ^ 2 ≤ ‖V.flow.E a ũ‖ ^ 4 + (κ ^ n) ^ 2 * M ^ 2 := by
    intro a
    have hodd := placed_along' hc hw a
    have he : ∀ i, along c a w i = carry (w i) ((a : ℝ) • basis c) := fun i => rfl
    set p := pairVec V hc (along c a w) hodd f with hp
    have hq := quadVec_along V hc hw f hodd a he (t + t)
    have h1 : ‖inner ℂ u (V.flow.E (t + t) u)‖ ≤ ‖quadVec V hc (along c a w) hodd f (t + t)‖ := by
      rw [hq, ← inner_omega_quadVec V hc hw f H (t + t), ← inner_omega_E a]
      have := norm_inner_le_norm (𝕜 := ℂ) V.omega (V.flow.E a (quadVec V hc w hw f (t + t)))
      rwa [show ‖V.omega‖ = 1 from YM.OS.nil_norm V.GNS hb, one_mul] at this
    have h2 : ‖quadVec V hc (along c a w) hodd f (t + t)‖ ^ 2 = ‖V.flow.E t p‖ ^ 2 := by
      have e1 := congrArg (fun z : ℂ => ‖z‖) (inner_pairVec V hc hodd f hb H (t + t))
      rw [inner_E_add_self, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), inner_self_eq_norm_sq_to_K,
        norm_pow, RCLike.norm_ofReal, abs_norm] at e1
      exact e1.symm
    have h3 := sector_bound V hb hPE hPoff hg hκ n (hP2 a)
    have h4 : ‖inner ℂ V.omega p‖ = ‖V.flow.E a ũ‖ ^ 2 := by
      rw [hp, inner_omega_pairVec V hc hodd f H, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
        abs_norm, turnVec_along V hw f hodd a he]
    have h5 : ‖p‖ ≤ M := by
      rw [hp, norm_pairVec V hc hodd f hb H, quadVec_along V hc hw f hodd a he 0]
      exact norm_flow_le a _
    have h6 : ‖p‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h5 2
    have h7 : ‖inner ℂ u (V.flow.E (t + t) u)‖ ^ 2
        ≤ ‖quadVec V hc (along c a w) hodd f (t + t)‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [h4] at h3
    have h8 : (κ ^ n) ^ 2 * ‖p‖ ^ 2 ≤ (κ ^ n) ^ 2 * M ^ 2 := mul_le_mul_of_nonneg_left h6 (sq_nonneg _)
    have h9 : (‖V.flow.E a ũ‖ ^ 2) ^ 2 = ‖V.flow.E a ũ‖ ^ 4 := by ring
    linarith
  have h0 : V.flow.orth ũ = 0 := by
    rw [orth_eq_of_uniqueHeat V hb hu, hΩ, zero_smul]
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

/-! ### The mirrors commute, and so do their projections -/

lemma W_comm (b b' : Axis) (hb : b ≠ timeAxis) (hb' : b' ≠ timeAxis) (y : V.H) :
    (swap V H b hb).W ((swap V H b' hb').W y) = (swap V H b' hb').W ((swap V H b hb).W y) := by
  have e : (rep V H (Signed.mirror b) (spatial_mirror hb)).comp (rep V H (Signed.mirror b') (spatial_mirror hb'))
      = (rep V H (Signed.mirror b') (spatial_mirror hb')).comp (rep V H (Signed.mirror b) (spatial_mirror hb)) := by
    apply V.GNS.by_bud
    intro v
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, rep_plant, rep_plant, rep_plant, rep_plant]
    congr 1
    exact Subtype.ext (act_mirror_comm b b' v.val)
  exact congrArg (fun A : V.H →L[ℂ] V.H => A y) e

omit H in
lemma even_add_odd (σ : Swap V) (y : V.H) : σ.even y + σ.odd y = y := by
  unfold Swap.even Swap.odd
  module

lemma W_even_comm (b b' : Axis) (hb : b ≠ timeAxis) (hb' : b' ≠ timeAxis) (y : V.H) :
    (swap V H b hb).W ((swap V H b' hb').even y) = (swap V H b' hb').even ((swap V H b hb).W y) := by
  unfold Swap.even
  rw [map_smul, map_add, W_comm V H b b' hb hb']

lemma even_even_comm (b b' : Axis) (hb : b ≠ timeAxis) (hb' : b' ≠ timeAxis) (y : V.H) :
    (swap V H b hb).even ((swap V H b' hb').even y) = (swap V H b' hb').even ((swap V H b hb).even y) := by
  unfold Swap.even
  simp only [map_smul, map_add, W_comm V H b b' hb hb']
  module

lemma odd_even_comm (b b' : Axis) (hb : b ≠ timeAxis) (hb' : b' ≠ timeAxis) (y : V.H) :
    (swap V H b hb).odd ((swap V H b' hb').even y) = (swap V H b' hb').even ((swap V H b hb).odd y) := by
  unfold Swap.even Swap.odd
  simp only [map_smul, map_add, map_sub, W_comm V H b b' hb hb']
  module

omit H in
lemma norm_even_le (σ : Swap V) (y : V.H) : ‖σ.even y‖ ≤ ‖y‖ := by
  have h := σ.norm_sq_even_add_odd y
  nlinarith [norm_nonneg (σ.even y), norm_nonneg y, sq_nonneg ‖σ.odd y‖]

/-! ### One piece -/

lemma le_sqrt_pow {x κ M : ℝ} (_hx : 0 ≤ x) (hκ : 0 ≤ κ) (hM : 0 ≤ M) (n : ℕ) (h : x ^ 2 ≤ κ ^ n * M) :
    x ≤ Real.sqrt κ ^ n * Real.sqrt M := by
  have hr : (Real.sqrt κ ^ n * Real.sqrt M) ^ 2 = κ ^ n * M := by
    rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt hκ, Real.sq_sqrt hM]
  have hr0 : 0 ≤ Real.sqrt κ ^ n * Real.sqrt M := by positivity
  nlinarith [sq_nonneg (x - Real.sqrt κ ^ n * Real.sqrt M), sq_nonneg (x + Real.sqrt κ ^ n * Real.sqrt M)]

/-- The gap of the fully even sector. -/
def FullEvenGap (ℓ : ℝ≥0) (κ : ℝ) : Prop :=
  ∀ y : V.H, Even3 V H y → inner ℂ V.omega y = 0 → ‖V.flow.E ℓ y‖ ≤ κ * ‖y‖

include H in
/-- **A piece doubled across the mirror of the axis `1`.** A family placed in `t > 0, x₁ > 0`, carried into itself
by the mirrors `0` and `2` with eigenvalues `±1`, and odd under some signed permutation, contracts at `√κ` per step:
its real and imaginary parts are self-conjugate, so their doubles are fully even. -/
theorem piece_bound1 (hb : T.Basic) (hu : V.UniqueHeat) {ℓ : ℝ≥0} {κ : ℝ} (hκ : 0 ≤ κ)
    (hg : FullEvenGap V H ℓ κ) {w : ι → C.book.Word} (hw : ∀ i, Placed (c := (1 : Axis)) (w i)) {f : ι → ℂ}
    {ε0 ε2 : ℂ} (h0s : star ε0 = ε0) (h0u : ε0 * ε0 = 1) (he0 : Eigen (Signed.mirror 0) ε0 w f)
    (h2s : star ε2 = ε2) (h2u : ε2 * ε2 = 1) (he2 : Eigen (Signed.mirror 2) ε2 w f)
    {s : Signed} (hodd : Eigen s (-1) w f) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ n : ℕ, ‖V.flow.E (n • ℓ) (vec V w (fun i => (hw i).1) f)‖ ≤ Real.sqrt κ ^ n * R := by
  have hwc := placed_conjW hw
  have hP2 : ∀ (g : Bool × ι → ℂ), SelfConj (conjW w) g → Eigen (Signed.mirror 0) ε0 (conjW w) g →
      Eigen (Signed.mirror 2) ε2 (conjW w) g → ∀ a : ℝ≥0,
      Even3 V H (pairVec V axis1_ne (along 1 a (conjW w)) (placed_along' axis1_ne hwc a) g) :=
    fun g hcj hg0 hg2 a =>
      ⟨pairVec_even_other V H axis1_ne axis0_ne (placed_along' axis1_ne hwc a) (by rw [h0s, h0u])
          (eigen_along axis01 a hg0),
        pairVec_even_self V H hb axis1_ne (placed_along' axis1_ne hwc a) (selfConj_along 1 a hcj),
        pairVec_even_other V H axis1_ne axis2_ne (placed_along' axis1_ne hwc a) (by rw [h2s, h2u])
          (eigen_along axis21 a hg2)⟩
  have hm1 : star (-1 : ℂ) = -1 := by simp
  have bre := double_bound V H hb hu axis1_ne (P := Even3 V H) (fun t y hy => even3_E V H t hy)
    (fun y hy => even3_off V H hy) hκ hg hwc (reF f)
    (hP2 _ (selfConj_re w f) (eigen_conj_re h0s he0) (eigen_conj_re h2s he2))
    (inner_omega_turnVec_eigen V H hwc (eigen_conj_re hm1 hodd))
  have bim := double_bound V H hb hu axis1_ne (P := Even3 V H) (fun t y hy => even3_E V H t hy)
    (fun y hy => even3_off V H hy) hκ hg hwc (imF f)
    (hP2 _ (selfConj_im w f) (eigen_conj_im h0s he0) (eigen_conj_im h2s he2))
    (inner_omega_turnVec_eigen V H hwc (eigen_conj_im hm1 hodd))
  set Mre := ‖quadVec V axis1_ne (conjW w) hwc (reF f) 0‖
  set Mim := ‖quadVec V axis1_ne (conjW w) hwc (imF f) 0‖
  refine ⟨Real.sqrt Mre + Real.sqrt Mim, by positivity, fun n => ?_⟩
  rw [← vec_re_im V (fun i => (hw i).1) (fun p => (hwc p).1) f, map_add, map_smul]
  calc ‖V.flow.E (n • ℓ) (vec V (conjW w) (fun p => (hwc p).1) (reF f))
        + Complex.I • V.flow.E (n • ℓ) (vec V (conjW w) (fun p => (hwc p).1) (imF f))‖
      ≤ ‖V.flow.E (n • ℓ) (vec V (conjW w) (fun p => (hwc p).1) (reF f))‖
        + ‖V.flow.E (n • ℓ) (vec V (conjW w) (fun p => (hwc p).1) (imF f))‖ := by
        refine (norm_add_le _ _).trans (le_of_eq ?_)
        rw [norm_smul, Complex.norm_I, one_mul]
    _ ≤ Real.sqrt κ ^ n * Real.sqrt Mre + Real.sqrt κ ^ n * Real.sqrt Mim :=
        add_le_add (le_sqrt_pow (norm_nonneg _) hκ (norm_nonneg _) n (bre n))
          (le_sqrt_pow (norm_nonneg _) hκ (norm_nonneg _) n (bim n))
    _ = Real.sqrt κ ^ n * (Real.sqrt Mre + Real.sqrt Mim) := by ring

lemma axis20 : (2 : Axis) ≠ 0 := by decide

include H in
/-- **A piece doubled across the mirror of the axis `0`**, for a family placed in `t > 0, x₀ > 0` and carried into
itself by the mirrors `1` and `2`. -/
theorem piece_bound0 (hb : T.Basic) (hu : V.UniqueHeat) {ℓ : ℝ≥0} {κ : ℝ} (hκ : 0 ≤ κ)
    (hg : FullEvenGap V H ℓ κ) {w : ι → C.book.Word} (hw : ∀ i, Placed (c := (0 : Axis)) (w i)) {f : ι → ℂ}
    {ε1 ε2 : ℂ} (h1s : star ε1 = ε1) (h1u : ε1 * ε1 = 1) (he1 : Eigen (Signed.mirror 1) ε1 w f)
    (h2s : star ε2 = ε2) (h2u : ε2 * ε2 = 1) (he2 : Eigen (Signed.mirror 2) ε2 w f)
    {s : Signed} (hodd : Eigen s (-1) w f) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ n : ℕ, ‖V.flow.E (n • ℓ) (vec V w (fun i => (hw i).1) f)‖ ≤ Real.sqrt κ ^ n * R := by
  have hwc := placed_conjW hw
  have hP2 : ∀ (g : Bool × ι → ℂ), SelfConj (conjW w) g → Eigen (Signed.mirror 1) ε1 (conjW w) g →
      Eigen (Signed.mirror 2) ε2 (conjW w) g → ∀ a : ℝ≥0,
      Even3 V H (pairVec V axis0_ne (along 0 a (conjW w)) (placed_along' axis0_ne hwc a) g) :=
    fun g hcj hg1 hg2 a =>
      ⟨pairVec_even_self V H hb axis0_ne (placed_along' axis0_ne hwc a) (selfConj_along 0 a hcj),
        pairVec_even_other V H axis0_ne axis1_ne (placed_along' axis0_ne hwc a) (by rw [h1s, h1u])
          (eigen_along axis10 a hg1),
        pairVec_even_other V H axis0_ne axis2_ne (placed_along' axis0_ne hwc a) (by rw [h2s, h2u])
          (eigen_along axis20 a hg2)⟩
  have hm1 : star (-1 : ℂ) = -1 := by simp
  have bre := double_bound V H hb hu axis0_ne (P := Even3 V H) (fun t y hy => even3_E V H t hy)
    (fun y hy => even3_off V H hy) hκ hg hwc (reF f)
    (hP2 _ (selfConj_re w f) (eigen_conj_re h1s he1) (eigen_conj_re h2s he2))
    (inner_omega_turnVec_eigen V H hwc (eigen_conj_re hm1 hodd))
  have bim := double_bound V H hb hu axis0_ne (P := Even3 V H) (fun t y hy => even3_E V H t hy)
    (fun y hy => even3_off V H hy) hκ hg hwc (imF f)
    (hP2 _ (selfConj_im w f) (eigen_conj_im h1s he1) (eigen_conj_im h2s he2))
    (inner_omega_turnVec_eigen V H hwc (eigen_conj_im hm1 hodd))
  set Mre := ‖quadVec V axis0_ne (conjW w) hwc (reF f) 0‖
  set Mim := ‖quadVec V axis0_ne (conjW w) hwc (imF f) 0‖
  refine ⟨Real.sqrt Mre + Real.sqrt Mim, by positivity, fun n => ?_⟩
  rw [← vec_re_im V (fun i => (hw i).1) (fun p => (hwc p).1) f, map_add, map_smul]
  calc ‖V.flow.E (n • ℓ) (vec V (conjW w) (fun p => (hwc p).1) (reF f))
        + Complex.I • V.flow.E (n • ℓ) (vec V (conjW w) (fun p => (hwc p).1) (imF f))‖
      ≤ ‖V.flow.E (n • ℓ) (vec V (conjW w) (fun p => (hwc p).1) (reF f))‖
        + ‖V.flow.E (n • ℓ) (vec V (conjW w) (fun p => (hwc p).1) (imF f))‖ := by
        refine (norm_add_le _ _).trans (le_of_eq ?_)
        rw [norm_smul, Complex.norm_I, one_mul]
    _ ≤ Real.sqrt κ ^ n * Real.sqrt Mre + Real.sqrt κ ^ n * Real.sqrt Mim :=
        add_le_add (le_sqrt_pow (norm_nonneg _) hκ (norm_nonneg _) n (bre n))
          (le_sqrt_pow (norm_nonneg _) hκ (norm_nonneg _) n (bim n))
    _ = Real.sqrt κ ^ n * (Real.sqrt Mre + Real.sqrt Mim) := by ring

/-! ### Every word -/

include H in
/-- **Every word placed in `t > 0, x₀ > 0, x₁ > 0` decays, from the gap of the fully even sector alone.** The word's
vector is its fully even part plus four pieces: odd under `0` (even, odd under `2`), even under `0` and odd under
`2`, and odd under `1` only; the first three are doubled across the mirror `1`, the last across the mirror `0`. -/
theorem word_bound (hb : T.Basic) (hu : V.UniqueHeat) {ℓ : ℝ≥0} {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hg : FullEvenGap V H ℓ κ) {w₀ : C.book.Word} (h1 : Placed (c := (1 : Axis)) w₀) (h0 : Positive w₀ 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, ‖V.flow.E (N • ℓ) (V.GNS.plant ⟨w₀, h1.1⟩)‖ ^ 2
      ≤ ‖inner ℂ V.omega (V.GNS.plant ⟨w₀, h1.1⟩)‖ ^ 2 + κ ^ N * K := by
  have h0' : Placed (c := (0 : Axis)) w₀ := ⟨h1.1, h0⟩
  set z := V.GNS.plant ⟨w₀, h1.1⟩ with hz
  set σ0 := swap V H 0 axis0_ne with hσ0
  set σ1 := swap V H 1 axis1_ne with hσ1
  set σ2 := swap V H 2 axis2_ne with hσ2
  have p0 := placed_splitW axis0_ne axis01 (fun (_ : Unit) => h1)
  have p2 := placed_splitW axis2_ne axis20 (fun (_ : Unit) => h0')
  have pA := placed_splitW axis2_ne axis21 p0
  have pU := placed_splitW axis1_ne axis10 p2
  have vz : vec V (fun _ : Unit => w₀) (fun _ => h1.1) (fun _ => 1) = z := vec_unit V w₀ h1.1
  have hm : ((-1 : ℂ)) * (-1) = 1 := by norm_num
  have hm' : star (-1 : ℂ) = -1 := by simp
  have h1' : (1 : ℂ) * 1 = 1 := by norm_num
  have h1s : star (1 : ℂ) = 1 := star_one _
  -- the pieces
  have vA : vec V (splitW (Signed.mirror 2) (splitW (Signed.mirror 0) (fun _ : Unit => w₀))) (fun p => (pA p).1)
      (splitF 1 (splitF (-1) (fun _ => 1))) = σ2.even (σ0.odd z) := by
    rw [vec_split_even V H axis2_ne (fun p => (p0 p).1), vec_split_odd V H axis0_ne (fun _ => h1.1), vz]
  have vB : vec V (splitW (Signed.mirror 2) (splitW (Signed.mirror 0) (fun _ : Unit => w₀))) (fun p => (pA p).1)
      (splitF (-1) (splitF (-1) (fun _ => 1))) = σ2.odd (σ0.odd z) := by
    rw [vec_split_odd V H axis2_ne (fun p => (p0 p).1), vec_split_odd V H axis0_ne (fun _ => h1.1), vz]
  have vC : vec V (splitW (Signed.mirror 2) (splitW (Signed.mirror 0) (fun _ : Unit => w₀))) (fun p => (pA p).1)
      (splitF (-1) (splitF 1 (fun _ => 1))) = σ2.odd (σ0.even z) := by
    rw [vec_split_odd V H axis2_ne (fun p => (p0 p).1), vec_split_even V H axis0_ne (fun _ => h1.1), vz]
  have vU : vec V (splitW (Signed.mirror 1) (splitW (Signed.mirror 2) (fun _ : Unit => w₀))) (fun p => (pU p).1)
      (splitF (-1) (splitF 1 (fun _ => 1))) = σ1.odd (σ2.even z) := by
    rw [vec_split_odd V H axis1_ne (fun p => (p2 p).1), vec_split_even V H axis2_ne (fun _ => h0'.1)]
    rw [vec_unit V w₀ h0'.1]
  obtain ⟨RA, hRA0, hRA⟩ := piece_bound1 V H hb hu hκ0 hg pA hm' hm
    (eigen_split_other 2 0 (eigen_split_self 0 hm _ _)) h1s h1' (eigen_split_self 2 h1' _ _)
    (eigen_split_other 2 0 (eigen_split_self 0 hm _ _))
  obtain ⟨RB, hRB0, hRB⟩ := piece_bound1 V H hb hu hκ0 hg pA hm' hm
    (eigen_split_other 2 0 (eigen_split_self 0 hm _ _)) hm' hm (eigen_split_self 2 hm _ _)
    (eigen_split_other 2 0 (eigen_split_self 0 hm _ _))
  obtain ⟨RC, hRC0, hRC⟩ := piece_bound1 V H hb hu hκ0 hg pA h1s h1'
    (eigen_split_other 2 0 (eigen_split_self 0 h1' _ _)) hm' hm (eigen_split_self 2 hm _ _)
    (eigen_split_self 2 hm _ _)
  obtain ⟨RU, hRU0, hRU⟩ := piece_bound0 V H hb hu hκ0 hg pU hm' hm (eigen_split_self 1 hm _ _) h1s h1'
    (eigen_split_other 1 2 (eigen_split_self 2 h1' _ _)) (eigen_split_self 1 hm _ _)
  rw [vA] at hRA
  rw [vB] at hRB
  rw [vC] at hRC
  rw [vU] at hRU
  -- the fully even part
  set U := σ1.odd (σ2.even z) with hU
  set Z3 := σ1.even (σ2.even (σ0.even z)) with hZ3
  have hdec : z = Z3 + σ0.even U + σ2.odd (σ0.even z) + σ2.even (σ0.odd z) + σ2.odd (σ0.odd z) := by
    have e1 : σ1.odd (σ2.even (σ0.even z)) = σ0.even U := by
      rw [hU, even_even_comm V H 2 0 axis2_ne axis0_ne, odd_even_comm V H 1 0 axis1_ne axis0_ne]
    have e2 := even_add_odd V σ1 (σ2.even (σ0.even z))
    have e3 := even_add_odd V σ2 (σ0.even z)
    have e4 := even_add_odd V σ2 (σ0.odd z)
    have e5 := even_add_odd V σ0 z
    rw [e1] at e2
    rw [hZ3]
    calc z = σ0.even z + σ0.odd z := e5.symm
      _ = (σ2.even (σ0.even z) + σ2.odd (σ0.even z)) + (σ2.even (σ0.odd z) + σ2.odd (σ0.odd z)) := by
          rw [e3, e4]
      _ = (σ1.even (σ2.even (σ0.even z)) + σ0.even U) + σ2.odd (σ0.even z) + σ2.even (σ0.odd z)
          + σ2.odd (σ0.odd z) := by rw [e2]; abel
  have hZ3e : Even3 V H Z3 := by
    refine ⟨?_, σ1.W_even _, ?_⟩
    · rw [hZ3, W_even_comm V H 0 1 axis0_ne axis1_ne, W_even_comm V H 0 2 axis0_ne axis2_ne, σ0.W_even]
    · rw [hZ3, W_even_comm V H 2 1 axis2_ne axis1_ne, σ2.W_even]
  have hZ3Ω : inner ℂ V.omega Z3 = inner ℂ V.omega z := by
    rw [hZ3, inner_omega_even', inner_omega_even', inner_omega_even']
  -- the bound on the part off the vacuum
  have hsq : Real.sqrt κ ≤ 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hκ1
  have hκs : κ ≤ Real.sqrt κ := by nlinarith [Real.sq_sqrt hκ0, Real.sqrt_nonneg κ]
  set R := ‖offVacuum V Z3‖ + RU + RC + RA + RB with hR
  have hR0 : 0 ≤ R := by positivity
  refine ⟨R ^ 2, by positivity, fun N => ?_⟩
  set D := V.flow.E (N • ℓ) z - inner ℂ V.omega z • V.omega with hD
  have hEsum : V.flow.E (N • ℓ) z = V.flow.E (N • ℓ) Z3 + V.flow.E (N • ℓ) (σ0.even U)
      + V.flow.E (N • ℓ) (σ2.odd (σ0.even z)) + V.flow.E (N • ℓ) (σ2.even (σ0.odd z))
      + V.flow.E (N • ℓ) (σ2.odd (σ0.odd z)) := by
    conv_lhs => rw [hdec]
    simp only [map_add]
  have hDdec : D = V.flow.E (N • ℓ) (offVacuum V Z3) + V.flow.E (N • ℓ) (σ0.even U)
      + V.flow.E (N • ℓ) (σ2.odd (σ0.even z)) + V.flow.E (N • ℓ) (σ2.even (σ0.odd z))
      + V.flow.E (N • ℓ) (σ2.odd (σ0.odd z)) := by
    rw [hD, hEsum]
    simp only [offVacuum, map_sub, map_smul, E_omega, hZ3Ω]
    abel
  have bZ : ‖V.flow.E (N • ℓ) (offVacuum V Z3)‖ ≤ Real.sqrt κ ^ N * ‖offVacuum V Z3‖ := by
    have := sector_pow V (P := Even3 V H) (fun t y hy => even3_E V H t hy) hg hκ0 N (even3_off V H hZ3e)
      (inner_omega_offVacuum hb Z3)
    exact this.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hκ0 hκs N) (norm_nonneg _))
  have bU : ‖V.flow.E (N • ℓ) (σ0.even U)‖ ≤ Real.sqrt κ ^ N * RU := by
    rw [σ0.E_even]
    exact (norm_even_le V σ0 _).trans (hRU N)
  have hDle : ‖D‖ ≤ Real.sqrt κ ^ N * R := by
    rw [hDdec]
    have t1 := norm_add_le (V.flow.E (N • ℓ) (offVacuum V Z3) + V.flow.E (N • ℓ) (σ0.even U)
      + V.flow.E (N • ℓ) (σ2.odd (σ0.even z)) + V.flow.E (N • ℓ) (σ2.even (σ0.odd z)))
      (V.flow.E (N • ℓ) (σ2.odd (σ0.odd z)))
    have t2 := norm_add_le (V.flow.E (N • ℓ) (offVacuum V Z3) + V.flow.E (N • ℓ) (σ0.even U)
      + V.flow.E (N • ℓ) (σ2.odd (σ0.even z))) (V.flow.E (N • ℓ) (σ2.even (σ0.odd z)))
    have t3 := norm_add_le (V.flow.E (N • ℓ) (offVacuum V Z3) + V.flow.E (N • ℓ) (σ0.even U))
      (V.flow.E (N • ℓ) (σ2.odd (σ0.even z)))
    have t4 := norm_add_le (V.flow.E (N • ℓ) (offVacuum V Z3)) (V.flow.E (N • ℓ) (σ0.even U))
    have hC := hRC N
    have hA := hRA N
    have hB := hRB N
    have hRe : Real.sqrt κ ^ N * R = Real.sqrt κ ^ N * ‖offVacuum V Z3‖ + Real.sqrt κ ^ N * RU
        + Real.sqrt κ ^ N * RC + Real.sqrt κ ^ N * RA + Real.sqrt κ ^ N * RB := by rw [hR]; ring
    linarith
  have hDΩ : inner ℂ V.omega D = 0 := by
    rw [hD, inner_sub_right, inner_omega_E, inner_smul_right, inner_omega_omega hb, mul_one, sub_self]
  have hEz : V.flow.E (N • ℓ) z = inner ℂ V.omega z • V.omega + D := by rw [hD]; abel
  rw [hEz, norm_sq_omega_add hb _ _ hDΩ]
  have hpow : (Real.sqrt κ ^ N) ^ 2 = κ ^ N := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hκ0]
  have hD2 : ‖D‖ ^ 2 ≤ (Real.sqrt κ ^ N * R) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hDle 2
  rw [mul_pow, hpow] at hD2
  linarith

/-! ### Moving a word along the axis `0` -/

omit H in
lemma norm_E_over (t : ℝ≥0) (v : Future C.book timeAxis) (u : Cross timeAxis) :
    ‖V.flow.E t (V.GNS.plant (YM.OS.over v u))‖ = ‖V.flow.E t (V.GNS.plant v)‖ := by
  rw [V.across, ← ContinuousLinearMap.comp_apply, V.flow.independent, ContinuousLinearMap.comp_apply,
    V.flow.unitary]

omit H in
lemma inner_omega_over (v : Future C.book timeAxis) (u : Cross timeAxis) :
    inner ℂ V.omega (V.GNS.plant (YM.OS.over v u)) = inner ℂ V.omega (V.GNS.plant v) := by
  have hΩ : V.flow.U u V.omega = V.omega := by
    show V.flow.U u (V.GNS.plant (air timeAxis)) = V.GNS.plant (air timeAxis)
    rw [← V.across]
    rfl
  let Ui : V.H →ₗᵢ[ℂ] V.H := { toLinearMap := (V.flow.U u).toLinearMap, norm_map' := V.flow.unitary u }
  rw [V.across]
  conv_lhs => rw [← hΩ]
  exact Ui.inner_map_map _ _

include H in
/-- `word_bound` for every word placed in `t > 0, x₁ > 0`: move it along the axis `0` first. -/
theorem word_bound1 (hb : T.Basic) (hu : V.UniqueHeat) {ℓ : ℝ≥0} {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hg : FullEvenGap V H ℓ κ) {w' : C.book.Word} (h' : Placed (c := (1 : Axis)) w') :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, ‖V.flow.E (N • ℓ) (V.GNS.plant ⟨w', h'.1⟩)‖ ^ 2
      ≤ ‖inner ℂ V.omega (V.GNS.plant ⟨w', h'.1⟩)‖ ^ 2 + κ ^ N * K := by
  have hev : ∀ᶠ s : ℝ≥0 in atTop, ∀ p ∈ w', 0 < p.1 (0 : Axis) + s := by
    have hp : ∀ p ∈ w', ∀ᶠ s : ℝ≥0 in atTop, 0 < p.1 (0 : Axis) + s := fun p _ =>
      ((NNReal.tendsto_coe_atTop.mpr (tendsto_id (x := (atTop : Filter ℝ≥0)))).eventually
        (eventually_gt_atTop (-p.1 (0 : Axis)))).mono fun s hs => by simp only [id_eq] at hs; linarith
    simpa using (eventually_all_finset w'.toFinset).mpr fun p hp' => hp p (by simpa using hp')
  obtain ⟨s₀, hs₀⟩ := hev.exists
  let u : Cross timeAxis := ⟨(s₀ : ℝ) • basis (0 : Axis), by
    show ((s₀ : ℝ) • basis (0 : Axis)) timeAxis = 0
    simp [basis_eq, Ne.symm axis0_ne]⟩
  set v : Future C.book timeAxis := ⟨w', h'.1⟩ with hv
  have h'' : Placed (c := (1 : Axis)) (YM.OS.over v u).val :=
    ⟨(YM.OS.over v u).property, ⟨still h'.2.1 _, pos_carry h'.2.2 (by simp [u, basis_eq])⟩⟩
  have h0'' : Positive (YM.OS.over v u).val 0 := by
    refine ⟨still h'.1.1 _, fun p hp => ?_⟩
    simp only [YM.OS.over, carry, List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    show 0 < (q.1 + (s₀ : ℝ) • basis (0 : Axis)) (0 : Axis)
    simpa [basis_eq] using hs₀ q hq
  obtain ⟨K, hK0, hK⟩ := word_bound V H hb hu hκ0 hκ1 hg h'' h0''
  refine ⟨K, hK0, fun N => ?_⟩
  have e1 := norm_E_over V (N • ℓ) v u
  have e2 := inner_omega_over V v u
  have e3 : V.GNS.plant ⟨(YM.OS.over v u).val, h''.1⟩ = V.GNS.plant (YM.OS.over v u) := rfl
  have hN := hK N
  rw [e3, e1, e2] at hN
  exact hN

end chamber

/-! ## The door through the selected phase -/

section main

open YM.Spec YM.OPE YM.OPE.Orbits YM.Boundary

variable {g : GaugeGroup} {C : Family g.core} {o : Extraction.Order} {S : Table C.book}
variable (F : Final C o S) (Q : Reader F.sector.derivatives F.sector.turns F.room.kernel.spin)

/-- **The gap of the fully even sector of the selected phase gives decay of every word of the selected phase**,
at the rate `−log κ / (2ℓ)`. -/
theorem diagonalDecay_of_fullEvenGap {ℓ : ℝ≥0} {κ : ℝ} (hℓ : 0 < ℓ) (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (hg : FullEvenGap F.α.leaps (F.phase.phase.states F.α.atPoint).spin ℓ κ) :
    (hierarchy F Q).DiagonalDecay starTag (-Real.log κ / (2 * ℓ)) :=
  diagonalDecay_of_placed F Q hℓ hκ0 hκ1 fun _ h' =>
    word_bound1 F.α.leaps (F.phase.phase.states F.α.atPoint).spin (F.phase.phase.states F.α.atPoint).laws
      F.phase.phase.heat hκ0.le hκ1.le hg h'

theorem hasMassGap_of_fullEvenGap {order : ℕ → ℕ} (hT : (hierarchy F Q).Properties order) {ℓ : ℝ≥0} {κ : ℝ}
    (hℓ : 0 < ℓ) (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (hg : FullEvenGap F.α.leaps (F.phase.phase.states F.α.atPoint).spin ℓ κ) :
    ∃ Δ : ℝ, (hierarchy F Q).theory.HasMassGap Δ :=
  ⟨_, Hierarchy.hasMassGap_of_diagonalDecay hT (hierarchy_euclideanVectorsWith F Q)
    (div_pos (neg_pos.mpr (Real.log_neg hκ0 hκ1)) (mul_pos two_pos (by exact_mod_cast hℓ)))
    (diagonalDecay_of_fullEvenGap F Q hℓ hκ0 hκ1 hg)⟩

end main

/-- **The gap of the fully even sector of the selected phase (open).** For every family with the data of the
construction, one step of the selected phase's transfer contracts, by some `κ < 1`, every vector fixed by the
mirrors of the three spatial axes and orthogonal to the vacuum. Nothing is asked of the other seven sectors. -/
def SelectedFullEvenGap : Prop :=
  ∀ (g : GaugeGroup), g.IsSimple → ∀ (C : YM.Family g.core) (o : YM.Extraction.Order) (S : YM.Table C.book)
    (F : YM.Spec.Final C o S), ∃ (ℓ : ℝ≥0) (κ : ℝ), 0 < ℓ ∧ 0 < κ ∧ κ < 1 ∧
      FullEvenGap F.α.leaps (F.phase.phase.states F.α.atPoint).spin ℓ κ

/-- **The door**: the gap of the fully even sector of the selected phase gives the terminal. -/
theorem jointExistenceWithGap_of_selectedFullEvenGap (h : SelectedFullEvenGap) : JointExistenceWithGap := by
  intro g hg
  obtain ⟨C, -, -, hreg, orders⟩ := YangMills.constructed.{0, 0} g hg 1 zero_lt_one
  refine ⟨wilsonFamily C, hreg, fun p hp => ?_⟩
  obtain ⟨q, S, F, L, Q, M, X, core, -⟩ := orders ⟨.full, ⟨p, hp⟩⟩
  obtain ⟨ℓ, κ, hℓ, hκ0, hκ1, hc⟩ := h g hg C _ S F
  obtain ⟨Δ, hΔ⟩ := hasMassGap_of_fullEvenGap F Q core hℓ hκ0 hκ1 hc
  exact ⟨q.per, q.per.monotone, hierarchy F Q, core, Δ, hΔ⟩

/-- The fully even gap is weaker than the even gap of one mirror (`OddFromEven.SelectedEvenGap`). -/
theorem selectedFullEvenGap_of_selectedEvenGap (h : SelectedEvenGap) : SelectedFullEvenGap := by
  intro g hg C o S F
  obtain ⟨ℓ, κ, hℓ, hκ0, hκ1, hc⟩ := h g hg C o S F
  exact ⟨ℓ, κ, hℓ, hκ0, hκ1, fun y hy hy0 => hc y hy.1 hy0⟩

end YangMills.ThreeMirrors
