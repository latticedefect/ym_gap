import YMGap.CubeChessboard

/-!
# The chessboard for the 48 copies of a word in their selected phase (2026-11-19)

## Where this comes from

Tom, 2026-11-19: "Yes, build it"; "or you may find just doing all 9 is fine". The abstract estimate and the cube's
chambers are `CubeChessboard`; this file supplies its Schwarz inequality for the words of a chamber with positivity
across the three walls, and applies it to a word's time correlation.

## The mechanism

A word placed near `a·(3, 2, 1)` in space (`Near`) has its 48 copies (`copy`) in the 48 chambers, each on its
chamber's side of every wall: the wall functional at a copy's point is `a` times the integer value at the moved base
point, up to less than `a` (`lamR_side`), and that integer is never zero (`lam_ne`, kernel). Copies in different
chambers do not meet (`chamber_eq`, with `cube_inj` by the kernel), so the copies in any marked set of chambers form a
distinct word (`distinct_confP`). Across a wall the marked copies split into the positive side and the reflection of
the copies whose reflected chambers are marked on the positive side (`confP_split`, `tilde_side`). Each wall's mirror
pairs are inner products in the chamber (`wall_inner`): `x₂ = 0` through their axiom and the axis turn
(`OddFromEven.gram_turn`), `x₀ = x₁` through the half-step turn (`DiagonalPositivity.expect_reflectD_inner`), and
`x₁ = x₂` as the image of `x₀ = x₁` under the cycle of the axes (`tilde_two`, `c3_conj`). So the Schwarz inequality
holds for every marking (`schwarz_marking`), the chessboard gives `‖⟨X⟩‖⁴⁸ ≤ ‖⟨48 copies of X⟩‖`
(`chessboard_word`), and for the time pair of a word the 48 copies are the time pair of the 48 copies (`copy_pair`,
`confP_pair`).

## What is here

* Geometry: `lamR`, `NearPt`, `Near`, `lam_ne`, `coord_err`, **`lamR_side`**, `cube_inj`, **`chamber_eq`**.
* Words: `mem_copy`, `distinct_copy`, `allC`, `confP`, **`distinct_confP`**, `confP_split`, `tilde_confP`,
  **`tilde_side`**; the third wall: `c3`, `c3_conj`, `tilde_two`.
* The chamber: **`wall_inner`**, `schwarz_wall`, **`schwarz_marking`**, **`chessboard_word`**.
* The time pair: `copy_pair`, `confP_pair`, `near_pair`, `positive_confP`; **`corr_chessboard`**:
  `|⟪z, e^{−τH} z⟫|⁴⁸ ≤ |⟪v, e^{−τH} v⟫|`, `v` the vector of the 48 copies; **`selected_corr_chessboard`** for the
  selected phase of every family.

## What it does not do

The vector `v` of the 48 copies is fixed by the cube (its configuration is), but its vacuum part is not controlled
here: a gap on the cube-invariant sector bounds `⟪v, e^{−τH} v⟫` by `|⟪Ω, v⟫|² + κ^{2n}‖v‖²`, and the bound on the
word needs `⟪Ω, v⟫` to tend to the product of the copies' vacuum parts and `‖v‖` to stay bounded as the copies move
apart (`a → ∞`): clustering of 48 groups. That is open, and so is the door to the terminal from the cube-invariant
gap. Nothing here is on the lattice.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.CubeSchwarz

open YM YM.OS YM.Word YangMills.ParitySwap YangMills.OddFromEven YangMills.DiagonalPositivity
  YangMills.CubeChessboard Filter
open scoped NNReal InnerProductSpace

/-! ## Where the copies sit -/

section geometry

variable {G : Gauge} {L : Register G}

/-- The real wall functionals `x₂`, `x₀ − x₁`, `x₁ − x₂`. -/
def lamR (i : Fin 3) (y : E4) : ℝ := ![y 2, y 0 - y 1, y 1 - y 2] i

/-- A point near `a·(3, 2, 1)` in space: each spatial coordinate within `a/2`. -/
def NearPt (a : ℝ) (x : E4) : Prop := |x 0 - 3 * a| < a / 2 ∧ |x 1 - 2 * a| < a / 2 ∧ |x 2 - a| < a / 2

/-- A word near `a·(3, 2, 1)` in space. -/
def Near (a : ℝ) (X : L.Word) : Prop := ∀ p ∈ X, NearPt a p.1

lemma lam_ne : ∀ (i : Fin 3) (g : Cube), lam i (g.val.act p0) ≠ 0 := by decide +kernel

lemma perm_symm_ne (g : Cube) {k : Axis} (hk : k ≠ timeAxis) : g.val.perm.symm k ≠ timeAxis := by
  intro h
  apply hk
  have := congrArg g.val.perm h
  rw [Equiv.apply_symm_apply, g.2.1] at this
  exact this

/-- A spatial coordinate of a moved point is a signed coordinate, as is the moved base point's. -/
lemma move_coord_err (g : Cube) (a : ℝ) (x : E4) (k : Axis) :
    |Ortho.move g.val.ortho x k - a * ((g.val.act p0) k : ℝ)|
      = |x (g.val.perm.symm k) - a * (p0 (g.val.perm.symm k) : ℝ)| := by
  rw [Signed.ortho_move]
  show |g.val.act x.ofLp k - a * ((g.val.act p0) k : ℝ)| = _
  unfold Signed.act
  split_ifs
  · push_cast
    rw [show -x.ofLp (g.val.perm.symm k) - a * -(p0 (g.val.perm.symm k) : ℝ)
        = -(x (g.val.perm.symm k) - a * (p0 (g.val.perm.symm k) : ℝ)) by ring, abs_neg]
  · rfl

lemma near_err {a : ℝ} {x : E4} (hx : NearPt a x) {m : Axis} (hm : m ≠ timeAxis) :
    |x m - a * (p0 m : ℝ)| < a / 2 := by
  obtain ⟨h0, h1, h2⟩ := hx
  fin_cases m
  · simpa [p0, mul_comm] using h0
  · simpa [p0, mul_comm] using h1
  · simpa [p0] using h2
  · exact absurd rfl hm

lemma coord_err (g : Cube) {a : ℝ} {x : E4} (hx : NearPt a x) {k : Axis} (hk : k ≠ timeAxis) :
    |Ortho.move g.val.ortho x k - a * ((g.val.act p0) k : ℝ)| < a / 2 := by
  rw [move_coord_err]
  exact near_err hx (perm_symm_ne g hk)

lemma lamR_eq (i : Fin 3) (y : E4) (v : Four ℤ) (a : ℝ) :
    lamR i y = a * (lam i v : ℝ) + (lamR i y - a * (lam i v : ℝ)) := by ring

/-- **A copy is on the side of the wall that its chamber is on.** -/
lemma lamR_side (g : Cube) {a : ℝ} (ha : 0 < a) {x : E4} (hx : NearPt a x) (i : Fin 3) :
    (side i g = true → 0 < lamR i (Ortho.move g.val.ortho x)) ∧
      (side i g = false → lamR i (Ortho.move g.val.ortho x) < 0) := by
  have e0 := coord_err g hx (k := 0) (by decide)
  have e1 := coord_err g hx (k := 1) (by decide)
  have e2 := coord_err g hx (k := 2) (by decide)
  have hne := lam_ne i g
  set v := g.val.act p0
  have key : |lamR i (Ortho.move g.val.ortho x) - a * (lam i v : ℝ)| < a := by
    fin_cases i
    · simp only [lamR, lam, Matrix.cons_val_zero, Fin.zero_eta]
      linarith [abs_nonneg (Ortho.move g.val.ortho x 2 - a * (v 2 : ℝ))]
    · simp only [lamR, lam, Matrix.cons_val_one, Matrix.head_cons, Fin.mk_one]
      push_cast
      rw [show Ortho.move g.val.ortho x 0 - Ortho.move g.val.ortho x 1 - a * ((v 0 : ℝ) - (v 1 : ℝ))
          = (Ortho.move g.val.ortho x 0 - a * (v 0 : ℝ)) - (Ortho.move g.val.ortho x 1 - a * (v 1 : ℝ)) by ring]
      calc _ ≤ |Ortho.move g.val.ortho x 0 - a * (v 0 : ℝ)| + |Ortho.move g.val.ortho x 1 - a * (v 1 : ℝ)| :=
            abs_sub _ _
        _ < a / 2 + a / 2 := add_lt_add e0 e1
        _ = a := by ring
    · simp only [lamR, lam]
      show |Ortho.move g.val.ortho x 1 - Ortho.move g.val.ortho x 2 - a * ((v 1 - v 2 : ℤ) : ℝ)| < a
      push_cast
      rw [show Ortho.move g.val.ortho x 1 - Ortho.move g.val.ortho x 2 - a * ((v 1 : ℝ) - (v 2 : ℝ))
          = (Ortho.move g.val.ortho x 1 - a * (v 1 : ℝ)) - (Ortho.move g.val.ortho x 2 - a * (v 2 : ℝ)) by ring]
      calc _ ≤ |Ortho.move g.val.ortho x 1 - a * (v 1 : ℝ)| + |Ortho.move g.val.ortho x 2 - a * (v 2 : ℝ)| :=
            abs_sub _ _
        _ < a / 2 + a / 2 := add_lt_add e1 e2
        _ = a := by ring
  have hk := abs_lt.mp key
  constructor
  · intro hs
    have h1 : (1 : ℤ) ≤ lam i v := by
      have : 0 < lam i v := of_decide_eq_true hs
      omega
    have h1' : (1 : ℝ) ≤ (lam i v : ℝ) := by exact_mod_cast h1
    nlinarith
  · intro hs
    have h1 : lam i v ≤ -1 := by
      have : ¬ (0 < lam i v) := of_decide_eq_false hs
      omega
    have h1' : (lam i v : ℝ) ≤ -1 := by exact_mod_cast h1
    nlinarith

lemma cube_inj : ∀ g h : Cube, (g.val.act p0) 0 = (h.val.act p0) 0 → (g.val.act p0) 1 = (h.val.act p0) 1 →
    (g.val.act p0) 2 = (h.val.act p0) 2 → g = h := by decide +kernel

/-- **Copies in different chambers do not meet.** -/
lemma chamber_eq {a : ℝ} (ha : 0 < a) {g h : Cube} {x y : E4} (hx : NearPt a x) (hy : NearPt a y)
    (he : Ortho.move g.val.ortho x = Ortho.move h.val.ortho y) : g = h := by
  have hint : ∀ k : Axis, k ≠ timeAxis → (g.val.act p0) k = (h.val.act p0) k := by
    intro k hk
    have e1 := coord_err g hx hk
    have e2 := coord_err h hy hk
    rw [he] at e1
    have hd : |a * ((g.val.act p0) k : ℝ) - a * ((h.val.act p0) k : ℝ)| < a := by
      calc _ = |(Ortho.move h.val.ortho y k - a * ((h.val.act p0) k : ℝ))
              - (Ortho.move h.val.ortho y k - a * ((g.val.act p0) k : ℝ))| := by ring_nf
        _ ≤ |Ortho.move h.val.ortho y k - a * ((h.val.act p0) k : ℝ)|
              + |Ortho.move h.val.ortho y k - a * ((g.val.act p0) k : ℝ)| := abs_sub _ _
        _ < a / 2 + a / 2 := add_lt_add e2 e1
        _ = a := by ring
    rw [← mul_sub, abs_mul, abs_of_pos ha] at hd
    have hd1 : |((g.val.act p0) k : ℝ) - ((h.val.act p0) k : ℝ)| < 1 := by
      by_contra hc
      push_neg at hc
      nlinarith
    have : |(g.val.act p0) k - (h.val.act p0) k| < 1 := by exact_mod_cast hd1
    rw [abs_lt] at this
    omega
  exact cube_inj g h (hint 0 (by decide)) (hint 1 (by decide)) (hint 2 (by decide))

lemma mem_copy {g : Cube} {X : L.Word} {p : L.Plant} (hp : p ∈ copy g X) :
    ∃ q ∈ X, p.1 = Ortho.move g.val.ortho q.1 := by
  unfold copy at hp
  split_ifs at hp
  · simp only [act, conjugate, List.map_map, List.mem_map, List.mem_reverse] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    exact ⟨q, hq, rfl⟩
  · simp only [act, List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    exact ⟨q, hq, rfl⟩

lemma copy_fst (g : Cube) (X : L.Word) :
    (copy g X).map Prod.fst = (if parity g then X.reverse else X).map (Ortho.move g.val.ortho ∘ Prod.fst) := by
  unfold copy
  split_ifs <;> simp [act, conjugate, List.map_map, Function.comp_def]

lemma distinct_copy (g : Cube) {X : L.Word} (hX : distinct X) : distinct (copy g X) := by
  rw [locations, copy_fst, ← List.map_map]
  have h := locations.mp hX
  split_ifs
  · rw [List.map_reverse]
    exact (List.nodup_reverse.mpr h).map (Ortho.move_injective _)
  · exact h.map (Ortho.move_injective _)

/-- All the chambers, in a list. -/
def allC : List Cube := (Finset.univ : Finset Cube).toList

lemma nodup_allC : allC.Nodup := Finset.nodup_toList _

lemma mem_allC (g : Cube) : g ∈ allC := Finset.mem_toList.mpr (Finset.mem_univ g)

/-- **The copies of `X` in the chambers marked by `P`.** -/
def confP (X : L.Word) (P : Cube → Bool) : L.Word := (allC.filter P).flatMap fun g => copy g X

/-- **The copies are distinct**, for a distinct word near `a·(3, 2, 1)`. -/
lemma distinct_confP {a : ℝ} (ha : 0 < a) {X : L.Word} (hX : distinct X) (hN : Near a X) (P : Cube → Bool) :
    distinct (confP X P) := by
  rw [locations, confP, List.map_flatMap, List.nodup_flatMap]
  refine ⟨fun g _ => locations.mp (distinct_copy g hX), ?_⟩
  have hnd : (allC.filter P).Nodup := nodup_allC.filter _
  refine hnd.imp fun {g h} hgh => ?_
  intro y hyg hyh
  obtain ⟨pg, hpg, rfl⟩ := List.mem_map.mp hyg
  obtain ⟨ph, hph, he⟩ := List.mem_map.mp hyh
  obtain ⟨qg, hqg, eg⟩ := mem_copy hpg
  obtain ⟨qh, hqh, eh⟩ := mem_copy hph
  apply hgh
  refine (chamber_eq ha (hN qh hqh) (hN qg hqg) ?_).symm
  rw [← eh, ← eg, he]

/-- The marked copies split by the side of a wall. -/
lemma confP_split (X : L.Word) (P : Cube → Bool) (i : Fin 3) :
    List.Perm (confP X P) (confP X (fun g => P g && side i g) ++ confP X (fun g => P g && !side i g)) := by
  unfold confP
  rw [← List.flatMap_append]
  refine List.Perm.flatMap_right _ ?_
  have h := List.filter_append_perm (side i) (allC.filter P)
  rw [List.filter_filter, List.filter_filter] at h
  refine h.symm.trans ?_
  apply List.Perm.of_eq
  congr 1 <;> apply List.filter_congr <;> intro g _ <;> simp [Bool.and_comm]

/-- The reflection of the copies in a wall: the copies in the reflected chambers. -/
lemma tilde_confP (X : L.Word) (P : Cube → Bool) (i : Fin 3) :
    tilde i (confP X P) = (((allC.filter P).reverse).map (reflC i)).flatMap fun g => copy g X := by
  unfold confP
  rw [List.flatMap_map]
  show act (sref i) (conjugate ((allC.filter P).flatMap fun g => copy g X).reverse) = _
  rw [List.reverse_flatMap]
  simp only [act, conjugate, List.map_flatMap, List.map_map]
  congr 1
  funext g
  rw [← tilde_copy i g X]
  simp [tilde, act, conjugate, List.map_map]

/-- **The reflected positive side is the negative side.** -/
lemma tilde_side (X : L.Word) (B : Cube → Bool) (i : Fin 3) :
    List.Perm (tilde i (confP X (fun g => B (reflC i g) && side i g))) (confP X (fun g => B g && !side i g)) := by
  rw [tilde_confP]
  refine List.Perm.flatMap_right _ ?_
  apply (List.perm_ext_iff_of_nodup _ _).mpr
  · intro g
    simp only [List.mem_map, List.mem_reverse, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true']
    constructor
    · rintro ⟨v, ⟨_, hB, hs⟩, rfl⟩
      refine ⟨mem_allC _, ?_, ?_⟩
      · simpa [reflC_reflC] using hB
      · rw [side_reflC, hs]; rfl
    · rintro ⟨_, hB, hs⟩
      refine ⟨reflC i g, ⟨mem_allC _, by simpa [reflC_reflC] using hB, ?_⟩, reflC_reflC i g⟩
      rw [side_reflC, hs]; rfl
  · refine List.Nodup.map (fun x y hxy => by simpa [reflC_reflC] using congrArg (reflC i) hxy) ?_
    exact List.nodup_reverse.mpr (nodup_allC.filter _)
  · exact nodup_allC.filter _

end geometry

/-! ## The third wall as a moved diagonal plane -/

section cycle

variable {G : Gauge} {L : Register G}

/-- The cycle `0 → 1 → 2 → 0` of the spatial axes: it carries the plane `x₀ = x₁` to `x₁ = x₂`. -/
def c3 : Signed := ⟨Equiv.swap 0 1 * Equiv.swap 1 2, fun _ => false⟩

lemma c3_conj : c3 * swapS 0 1 * c3⁻¹ = swapS 1 2 := by
  apply Signed.ext
  · ext x
    fin_cases x <;> rfl
  · funext x
    simp [c3, swapS]

lemma c3inv_move0 (y : E4) : Ortho.move c3⁻¹.ortho y 0 = y 1 := by
  rw [Signed.ortho_move]; rfl

lemma c3inv_move1 (y : E4) : Ortho.move c3⁻¹.ortho y 1 = y 2 := by
  rw [Signed.ortho_move]; rfl

lemma tilde_two (A : L.Word) : tilde 2 A = act c3 (reflectD (act c3⁻¹ A)) := by
  unfold tilde reflectD
  rw [show (act c3⁻¹ A).reverse = act c3⁻¹ A.reverse from (List.map_reverse ..).symm, commutes_conjugate,
    ← act_mul', ← act_mul', c3_conj]
  rfl

end cycle

/-! ## The Schwarz inequality across each wall, in the chamber -/

section chamber

variable {G : YM.Gauge} {C : YM.Family G} {S T : YM.Table C.book} (R : S.Rotation)
  (V : YM.OS.Chamber T YM.timeAxis)
variable (H : S.RealSpin) (P : DiffPlan S) (hL : R.Laws P H) (hb : T.Basic) (hr : T.respects S)
  (hO : R.Oriented T) (HT : T.RealSpin)

include R V H P hL hb hr hO HT in
/-- **Each wall's mirror pairs are inner products in the chamber.** -/
lemma wall_inner (i : Fin 3) {A B : C.book.Word} (hA : distinct A) (hB : distinct B)
    (hA0 : ∀ p ∈ A, 0 < lamR i p.1) (hB0 : ∀ p ∈ B, 0 < lamR i p.1) :
    ∃ x y : V.H, T.expect (tilde i A ++ B) = inner ℂ x y ∧ T.expect (tilde i A ++ A) = inner ℂ x x ∧
      T.expect (tilde i B ++ B) = inner ℂ y y := by
  have hs := hb.toSymmetric
  fin_cases i
  · have hA2 : Positive A 2 := ⟨hA, fun p hp => by simpa [lamR] using hA0 p hp⟩
    have hB2 : Positive B 2 := ⟨hB, fun p hp => by simpa [lamR] using hB0 p hp⟩
    refine ⟨V.GNS.plant ⟨act (turn 2) A, placed_turn hA2⟩, V.GNS.plant ⟨act (turn 2) B, placed_turn hB2⟩,
      ?_, ?_, ?_⟩ <;> rw [V.GNS.measure]
    · exact (gram_turn HT hA2 hB2).symm
    · exact (gram_turn HT hA2 hA2).symm
    · exact (gram_turn HT hB2 hB2).symm
  · have hA1 : ∀ p ∈ A, p.1 1 < p.1 0 := fun p hp => by
      have := hA0 p hp; simp [lamR] at this; linarith
    have hB1 : ∀ p ∈ B, p.1 1 < p.1 0 := fun p hp => by
      have := hB0 p hp; simp [lamR] at this; linarith
    refine ⟨V.GNS.plant ⟨rotW R kturn A, positive_rotW R hA hA1⟩,
      V.GNS.plant ⟨rotW R kturn B, positive_rotW R hB hB1⟩, ?_, ?_, ?_⟩
    · exact expect_reflectD_inner R V H P hL hs hr hO hA hB hA1 hB1
    · exact expect_reflectD_inner R V H P hL hs hr hO hA hA hA1 hA1
    · exact expect_reflectD_inner R V H P hL hs hr hO hB hB hB1 hB1
  · have hdist : ∀ {W : C.book.Word}, distinct W → distinct (act c3⁻¹ W) := fun {W} hW => by
      rw [locations, show (act c3⁻¹ W).map Prod.fst = (W.map Prod.fst).map (Ortho.move c3⁻¹.ortho) from by
        simp only [act, List.map_map]; rfl]
      exact (locations.mp hW).map (Ortho.move_injective _)
    have hside : ∀ {W : C.book.Word}, (∀ p ∈ W, 0 < lamR 2 p.1) → ∀ p ∈ act c3⁻¹ W, p.1 1 < p.1 0 :=
      fun {W} hW p hp => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        have := hW q hq
        simp only [lamR] at this
        show Ortho.move c3⁻¹.ortho q.1 1 < Ortho.move c3⁻¹.ortho q.1 0
        rw [c3inv_move0, c3inv_move1]
        simpa using this
    have e : ∀ {A' B' : C.book.Word}, distinct A' → distinct B' → (∀ p ∈ A', 0 < lamR 2 p.1) →
        (∀ p ∈ B', 0 < lamR 2 p.1) →
        T.expect (tilde 2 A' ++ B') = T.expect (reflectD (act c3⁻¹ A') ++ act c3⁻¹ B') := by
      intro A' B' hA' hB' hA0' hB0'
      rw [tilde_two]
      conv_lhs => rw [← act_act_inv c3 B']
      rw [show act c3 (reflectD (act c3⁻¹ A')) ++ act c3 (act c3⁻¹ B')
          = act c3 (reflectD (act c3⁻¹ A') ++ act c3⁻¹ B') from (List.map_append).symm]
      exact acts_read c3 HT (twoSidesD (hdist hA') (hdist hB') (hside hA0') (hside hB0'))
    refine ⟨V.GNS.plant ⟨rotW R kturn (act c3⁻¹ A), positive_rotW R (hdist hA) (hside hA0)⟩,
      V.GNS.plant ⟨rotW R kturn (act c3⁻¹ B), positive_rotW R (hdist hB) (hside hB0)⟩, ?_, ?_, ?_⟩
    · show T.expect (tilde 2 A ++ B) = _
      rw [e hA hB hA0 hB0]
      exact expect_reflectD_inner R V H P hL hs hr hO (hdist hA) (hdist hB) (hside hA0) (hside hB0)
    · show T.expect (tilde 2 A ++ A) = _
      rw [e hA hA hA0 hA0]
      exact expect_reflectD_inner R V H P hL hs hr hO (hdist hA) (hdist hA) (hside hA0) (hside hA0)
    · show T.expect (tilde 2 B ++ B) = _
      rw [e hB hB hB0 hB0]
      exact expect_reflectD_inner R V H P hL hs hr hO (hdist hB) (hdist hB) (hside hB0) (hside hB0)

include R V H P hL hb hr hO HT in
/-- **The Schwarz inequality across a wall.** -/
lemma schwarz_wall (i : Fin 3) {Y Y' : C.book.Word} (hY : distinct Y) (hY' : distinct Y')
    (hY0 : ∀ p ∈ Y, 0 < lamR i p.1) (hY0' : ∀ p ∈ Y', 0 < lamR i p.1) (hd1 : distinct (Y ++ tilde i Y'))
    (hd2 : distinct (Y ++ tilde i Y)) (hd3 : distinct (Y' ++ tilde i Y')) :
    ‖T.expect (Y ++ tilde i Y')‖ ^ 2 ≤ ‖T.expect (Y ++ tilde i Y)‖ * ‖T.expect (Y' ++ tilde i Y')‖ := by
  obtain ⟨x, y, hxy, hxx, hyy⟩ := wall_inner R V H P hL hb hr hO HT i hY' hY hY0' hY0
  have hs := hb.toSymmetric
  rw [(T.order hs hd1 List.perm_append_comm).symm, (T.order hs hd2 List.perm_append_comm).symm,
    (T.order hs hd3 List.perm_append_comm).symm, hxy, hxx, hyy]
  have hn : ∀ v : V.H, ‖inner ℂ v v‖ = ‖v‖ ^ 2 := fun v => by
    rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm]
  rw [hn, hn]
  have h1 := norm_inner_le_norm (𝕜 := ℂ) x y
  calc ‖inner ℂ x y‖ ^ 2 ≤ (‖x‖ * ‖y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = ‖y‖ ^ 2 * ‖x‖ ^ 2 := by ring

omit H P hL hb hr hO HT in
lemma distinct_of_perm {l l' : C.book.Word} (h : List.Perm l l') (hl : distinct l) : distinct l' :=
  locations.mpr ((h.map Prod.fst).nodup_iff.mp (locations.mp hl))

omit H P hL hb hr hO HT in
lemma side_mem {a : ℝ} (ha : 0 < a) {X : C.book.Word} (hN : Near a X) (i : Fin 3) (Q : Cube → Bool) :
    ∀ p ∈ confP X (fun g => Q g && side i g), 0 < lamR i p.1 := by
  intro p hp
  simp only [confP, List.mem_flatMap, List.mem_filter, Bool.and_eq_true] at hp
  obtain ⟨g, ⟨_, _, hs⟩, hpg⟩ := hp
  obtain ⟨q, hq, hpq⟩ := mem_copy hpg
  rw [hpq]
  exact (lamR_side g ha (hN q hq) i).1 hs

include R V H P hL hb hr hO HT in
/-- **The Schwarz inequality for the markings of the chambers**, across each wall. -/
lemma schwarz_marking {a : ℝ} (ha : 0 < a) {X : C.book.Word} (hX : distinct X) (hN : Near a X) (i : Fin 3)
    (B : Cube → Bool) :
    ‖T.expect (confP X B)‖ ^ 2 ≤ ‖T.expect (confP X (B ∘ (wall i).foldP))‖
      * ‖T.expect (confP X (B ∘ (wall i).foldM))‖ := by
  have hs := hb.toSymmetric
  have hd := distinct_confP ha hX hN
  set Yp := confP X (fun g => B g && side i g) with hYp
  set Ym := confP X (fun g => B (reflC i g) && side i g) with hYm
  have hdec : ∀ Q : Cube → Bool, List.Perm (confP X Q)
      (confP X (fun g => Q g && side i g) ++ tilde i (confP X (fun g => Q (reflC i g) && side i g))) :=
    fun Q => (confP_split X Q i).trans ((tilde_side X Q i).symm.append_left _)
  have hP1 : (fun g => (B ∘ (wall i).foldP) g && side i g) = fun g => B g && side i g := by
    funext g
    simp only [Function.comp_apply, Wall.foldP, wall]
    cases hsg : side i g <;> simp [hsg]
  have hP2 : (fun g => (B ∘ (wall i).foldP) (reflC i g) && side i g) = fun g => B g && side i g := by
    funext g
    simp only [Function.comp_apply, Wall.foldP, wall]
    cases hsg : side i g <;> simp [hsg, side_reflC, reflC_reflC]
  have hM1 : (fun g => (B ∘ (wall i).foldM) g && side i g) = fun g => B (reflC i g) && side i g := by
    funext g
    simp only [Function.comp_apply, Wall.foldM, wall]
    cases hsg : side i g <;> simp [hsg]
  have hM2 : (fun g => (B ∘ (wall i).foldM) (reflC i g) && side i g) = fun g => B (reflC i g) && side i g := by
    funext g
    simp only [Function.comp_apply, Wall.foldM, wall]
    cases hsg : side i g <;> simp [hsg, side_reflC]
  have e0 := hdec B
  have eP := hdec (B ∘ (wall i).foldP)
  have eM := hdec (B ∘ (wall i).foldM)
  rw [hP1, hP2] at eP
  rw [hM1, hM2] at eM
  rw [← T.order hs (hd B) e0, ← T.order hs (hd _) eP, ← T.order hs (hd _) eM]
  exact schwarz_wall R V H P hL hb hr hO HT i (distinct_confP ha hX hN _) (distinct_confP ha hX hN _)
    (side_mem ha hN i B) (side_mem ha hN i (fun g => B (reflC i g)))
    (distinct_of_perm e0 (hd B)) (distinct_of_perm eP (hd _)) (distinct_of_perm eM (hd _))

include R V H P hL hb hr hO HT in
/-- **The chessboard for a word**: the expectation of a word near `a·(3, 2, 1)` is at most the 48-th root of the
expectation of its 48 copies. -/
theorem chessboard_word {a : ℝ} (ha : 0 < a) {X : C.book.Word} (hX : distinct X) (hN : Near a X) :
    ‖T.expect X‖ ^ 48 ≤ ‖T.expect (confP X (fun _ => true))‖ := by
  have hs := hb.toSymmetric
  have hd := distinct_confP ha hX hN
  set z : (Cube → Bool) → ℝ := fun B => ‖T.expect (confP X B)‖ with hz
  have hS : ∀ h ∈ walls, ∀ B, z B ^ 2 ≤ z (B ∘ h.foldP) * z (B ∘ h.foldM) := by
    intro h hh B
    simp only [walls, List.mem_cons, List.mem_nil_iff, or_false] at hh
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl := hh <;>
      exact schwarz_marking R V H P hL hb hr hO HT ha hX hN _ B
  have h0 : z (fun _ => false) ≤ 1 := by
    have : confP X (fun _ => false) = [] := by simp [confP]
    simp only [hz, this]
    rw [show T.expect ([] : C.book.Word) = 1 from hb.trivial _ _, norm_one]
  set B1 : Cube → Bool := fun g => decide (g = one) with hB1
  have hc1 : count B1 = 1 := by
    simp [count, hB1]
  have hzB1 : z B1 = ‖T.expect X‖ := by
    have hperm : List.Perm (allC.filter B1) [one] := by
      apply (List.perm_ext_iff_of_nodup (nodup_allC.filter _) (List.nodup_singleton _)).mpr
      intro g
      simp [hB1, mem_allC]
    have e : List.Perm (confP X B1) (copy one X) := by
      have := List.Perm.flatMap_right (fun g => copy g X) hperm
      simpa [confP] using this
    simp only [hz]
    rw [← T.order hs (hd B1) e, copy_one]
  have key : ∀ ε : ℝ, 0 < ε → ‖T.expect X‖ ^ 48 ≤ z (fun _ => true) + ε := by
    intro ε hε
    have hc : 0 < z (fun _ => true) + ε := by positivity
    have := chessboard walls z (fun B => norm_nonneg _) hc hS one comp_walls h0 (by linarith) B1
    rw [card_cube, hc1, pow_one, hzB1] at this
    exact this
  exact le_of_forall_pos_le_add key

end chamber

/-! ## The time pair of a word and of its 48 copies -/

section pair

variable {G : Gauge} {L : Register G}

lemma cube_spatial (g : Cube) : Spatial g.val := ⟨g.2.1, g.2.2⟩

lemma move_time (g : Cube) (x : E4) : Ortho.move g.val.ortho x timeAxis = x timeAxis := by
  rw [Signed.ortho_move]
  show g.val.act x.ofLp timeAxis = x timeAxis
  unfold Signed.act
  have h1 : g.val.perm.symm timeAxis = timeAxis := by rw [Equiv.symm_apply_eq, g.2.1]
  rw [h1, g.2.2]
  rfl

lemma mirror_mul_cube (g : Cube) : g.val * Signed.mirror timeAxis = Signed.mirror timeAxis * g.val := by
  apply Signed.ext
  · ext x
    simp [Signed.mirror]
  · funext x
    have h1 : g.val.perm x = timeAxis ↔ x = timeAxis := by
      constructor
      · intro h; exact g.val.perm.injective (h.trans g.2.1.symm)
      · rintro rfl; exact g.2.1
    by_cases hx : x = timeAxis
    · subst hx; simp [Signed.mirror, g.2.1, g.2.2]
    · have : g.val.perm x ≠ timeAxis := fun h => hx (h1.mp h)
      simp [Signed.mirror, hx, Ne.symm hx, Ne.symm this]

lemma perm_flatMap_append {α β : Type*} (l : List α) (f g : α → List β) :
    List.Perm (l.flatMap fun x => f x ++ g x) (l.flatMap f ++ l.flatMap g) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.flatMap_cons, List.append_assoc]
    refine List.Perm.append_left _ ?_
    refine (List.Perm.append_left _ ih).trans ?_
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.Perm.append_right _ List.perm_append_comm

/-- **The copy of a time pair is the time pair of the copy.** -/
lemma copy_pair (g : Cube) (w : L.Word) (τ : ℝ) :
    List.Perm (copy g (reflect w timeAxis ++ carry w (τ • basis timeAxis)))
      (reflect (copy g w) timeAxis ++ carry (copy g w) (τ • basis timeAxis)) := by
  have hb : Ortho.move g.val.ortho (τ • basis timeAxis) = τ • basis timeAxis := by
    rw [ortho_move_smul, ParitySwap.move_basis (cube_spatial g)]
  have hcomp : ∀ Y : L.Word, reflect (act g.val Y) timeAxis = act g.val (reflect Y timeAxis) := fun Y => by
    have := compatible (L := L) g.val timeAxis Y
    rwa [g.2.1] at this
  unfold copy
  split_ifs
  · rw [List.reverse_append, conjugate, List.map_append, act, List.map_append]
    refine List.Perm.trans ?_ List.perm_append_comm
    refine List.Perm.of_eq ?_
    congr 1
    · show act g.val (conjugate (carry w (τ • basis timeAxis)).reverse) = _
      rw [show (carry w (τ • basis timeAxis)).reverse = carry w.reverse (τ • basis timeAxis) from
          (List.map_reverse ..).symm, conjugate_carry, act_carry, hb]
    · show act g.val (conjugate (reflect w timeAxis).reverse) = reflect (act g.val (conjugate w.reverse)) timeAxis
      rw [hcomp, reverse_reflect, commutes_conjugate, conjugate_conjugate]
      show act g.val (act (Signed.mirror timeAxis) w)
        = act g.val (act (Signed.mirror timeAxis) (conjugate (conjugate w.reverse).reverse))
      rw [show (conjugate w.reverse).reverse = conjugate w.reverse.reverse from (List.map_reverse ..).symm,
        List.reverse_reverse, conjugate_conjugate]
  · rw [show act g.val (reflect w timeAxis ++ carry w (τ • basis timeAxis))
        = act g.val (reflect w timeAxis) ++ act g.val (carry w (τ • basis timeAxis)) from List.map_append,
      ← hcomp, act_carry, hb]

lemma reflect_flatMap {α : Type*} (l : List α) (F : α → L.Word) :
    List.Perm (l.flatMap fun x => reflect (F x) timeAxis) (reflect (l.flatMap F) timeAxis) := by
  rw [reflectedPoint, List.reverse_flatMap, List.map_flatMap]
  refine List.Perm.trans ?_ (List.Perm.flatMap_right _ (List.reverse_perm l).symm)
  refine List.Perm.of_eq ?_
  congr 1
  funext x
  rw [reflectedPoint]
  rfl

/-- **The 48 copies of a time pair are the time pair of the 48 copies.** -/
lemma confP_pair (w : L.Word) (τ : ℝ) :
    List.Perm (confP (reflect w timeAxis ++ carry w (τ • basis timeAxis)) (fun _ => true))
      (reflect (confP w (fun _ => true)) timeAxis ++ carry (confP w (fun _ => true)) (τ • basis timeAxis)) := by
  unfold confP
  rw [List.filter_true]
  refine (List.Perm.flatMap_left _ fun g _ => copy_pair g w τ).trans ?_
  refine (perm_flatMap_append _ _ _).trans ?_
  refine List.Perm.append (reflect_flatMap _ _) (List.Perm.of_eq ?_)
  simp only [carry, List.map_flatMap]

lemma near_pair {a : ℝ} {w : L.Word} (hN : Near a w) (τ : ℝ) :
    Near a (reflect w timeAxis ++ carry w (τ • basis timeAxis)) := by
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · rw [reflectedPoint, List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    have h := hN q (List.mem_reverse.mp hq)
    simpa [NearPt, Signed.mirrored, timeAxis] using h
  · simp only [carry, List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    have h := hN q hq
    simpa [NearPt, basis_eq, timeAxis] using h

lemma positive_confP {a : ℝ} (ha : 0 < a) {w : L.Word} (hw : Positive w timeAxis) (hN : Near a w) :
    Positive (confP w (fun _ => true)) timeAxis := by
  refine ⟨distinct_confP ha hw.1 hN _, fun p hp => ?_⟩
  simp only [confP, List.mem_flatMap] at hp
  obtain ⟨g, _, hpg⟩ := hp
  obtain ⟨q, hq, hpq⟩ := mem_copy hpg
  rw [hpq, move_time]
  exact hw.2 q hq

end pair

/-! ## The correlation of a word, by the chessboard -/

section corr

variable {G : YM.Gauge} {C : YM.Family G} {S T : YM.Table C.book} (R : S.Rotation)
  (V : YM.OS.Chamber T YM.timeAxis)
variable (H : S.RealSpin) (P : DiffPlan S) (hL : R.Laws P H) (hb : T.Basic) (hr : T.respects S)
  (hO : R.Oriented T) (HT : T.RealSpin)

include R V H P hL hb hr hO HT in
/-- **The chessboard bound on a word's correlation.** For a word placed near `a·(3, 2, 1)` in space, its correlation
at the time `τ`, raised to the power 48, is at most the correlation of its 48 copies at the same time:
`|⟪z, e^{−τH} z⟫|⁴⁸ ≤ |⟪v, e^{−τH} v⟫|`, `v` the vector of the configuration symmetric under the cube. -/
theorem corr_chessboard {a : ℝ} (ha : 0 < a) {w : C.book.Word} (hw : Positive w timeAxis) (hN : Near a w)
    (τ : ℝ≥0) :
    ‖inner ℂ (V.GNS.plant ⟨w, hw⟩) (V.flow.E τ (V.GNS.plant ⟨w, hw⟩))‖ ^ 48
      ≤ ‖inner ℂ (V.GNS.plant ⟨confP w (fun _ => true), positive_confP ha hw hN⟩)
          (V.flow.E τ (V.GNS.plant ⟨confP w (fun _ => true), positive_confP ha hw hN⟩))‖ := by
  have hs := hb.toSymmetric
  set X := reflect w timeAxis ++ carry w ((τ : ℝ) • basis timeAxis) with hX
  have hXd : distinct X := twoSides hw (travel ⟨w, hw⟩ τ).property
  have hXN : Near a X := near_pair hN τ
  have h1 := chessboard_word R V H P hL hb hr hO HT ha hXd hXN
  have hl : inner ℂ (V.GNS.plant ⟨w, hw⟩) (V.flow.E τ (V.GNS.plant ⟨w, hw⟩)) = T.expect X := by
    rw [← V.atBirth, V.GNS.measure]
    rfl
  have hv := positive_confP ha hw hN
  have hr2 : inner ℂ (V.GNS.plant ⟨confP w (fun _ => true), hv⟩) (V.flow.E τ (V.GNS.plant ⟨confP w (fun _ => true), hv⟩))
      = T.expect (confP X (fun _ => true)) := by
    rw [← V.atBirth, V.GNS.measure]
    have hp := confP_pair w (τ : ℝ)
    rw [← hX] at hp
    exact (T.order hs (distinct_confP ha hXd hXN _) hp).symm.trans rfl |>.symm
  rw [hl, hr2]
  exact h1

end corr

/-! ## The selected phase -/

section main

open YM.Spec

variable {g : GaugeGroup} {C : Family g.core} {o : Extraction.Order} {S : Table C.book} (F : Final C o S)

/-- **The chessboard bound in the selected phase**: for every word placed near `a·(3, 2, 1)`,
`|⟪z, e^{−τH} z⟫|⁴⁸ ≤ |⟪v, e^{−τH} v⟫|` in the chamber of the selected phase, with `v` the 48 copies. -/
theorem selected_corr_chessboard {a : ℝ} (ha : 0 < a) {w : C.book.Word} (hw : Positive w timeAxis)
    (hN : Near a w) (τ : ℝ≥0) :
    ‖inner ℂ (F.α.leaps.GNS.plant ⟨w, hw⟩) (F.α.leaps.flow.E τ (F.α.leaps.GNS.plant ⟨w, hw⟩))‖ ^ 48
      ≤ ‖inner ℂ (F.α.leaps.GNS.plant ⟨confP w (fun _ => true), positive_confP ha hw hN⟩)
          (F.α.leaps.flow.E τ (F.α.leaps.GNS.plant ⟨confP w (fun _ => true), positive_confP ha hw hN⟩))‖ :=
  corr_chessboard F.sector.turns F.α.leaps F.room.kernel.spin F.sector.derivatives F.phase.transport.spots
    (F.phase.phase.states F.α.atPoint).laws (fun d => (F.phase.phase.retains F.α.atPoint d).symm.le)
    (F.phase.phase.sym F.α.atPoint) (F.phase.phase.states F.α.atPoint).spin ha hw hN τ

end main

end YangMills.CubeSchwarz
