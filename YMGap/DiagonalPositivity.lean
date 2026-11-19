import YMGap.ThreeMirrors

/-!
# Reflection positivity across the diagonal plane `x₀ = x₁`, from their rotation covariance (2026-11-19)

## Where this comes from

Tom, 2026-11-19, on doubling across the cube's planes: "not if its turned half step"; "but it around the 111 so
both"; "half step still moves fwd in time"; "Yes, start with it". The coordinate planes `x_c = 0` carry reflection
positivity through their axiom `RP` and the axis swap (`OddFromEven.gram_turn`). The diagonal planes `x_a = ±x_b`,
which meet around `[111]` at 60°, are not coordinate planes, and no signed permutation makes them one. A half-step
turn does: the 45° turn of the plane of the axes `0, 1`, followed by turning the new normal into time. It leaves the
time direction in the plane and moves nothing backward in time. This file is the first piece of the chessboard over
the nine planes of the cube (the plan of `ThreeMirrors`' successor): positivity across `x₀ = x₁`.

## The mechanism

Their selected phase is covariant under every orthogonal map of the positions, acting on the field classes
(`Table.Rotation.Oriented`, required of every phase by `Selection.Certificate.sym`, with the laws `Rotation.Laws`
from `Locals.spots`). A register word is read through its classes (`Table.at_project`), so a rotated word, with
representatives of the rotated classes as its tokens (`rotTok`, `rotW`), has the same expectation (`expect_rotW`).

`kturn` sends `x ↦ (−x₃, (x₀ + x₁)/√2, x₂, (x₀ − x₁)/√2)`: the side `x₀ > x₁` goes to positive time
(`kturn_time`), and `kturn ∘ (swap 0 1) = (time mirror) ∘ kturn` (`kturn_comm`). On the classes the reflection's
two parts are their `mirror` and `conj` (`mirror_project`, `conj_project`), and the laws `signed`, `real`, `group`
carry them through the turn (`class_turn_reflect`). So the mirror pair across `x₀ = x₁` is the time Gram kernel of the
turned words (`expect_reflectD`), an inner product in the chamber (`expect_reflectD_inner`).

## What is here

* `rotTok`, `rotW`, `class_rotTok`, `rotW_eq`, `distinct_rotW`, **`expect_rotW`**, `expect_map_congr`.
* `swapS`, `r2`, `kmat`, `kmat_mem`, **`kturn`**, `kturn_time`, **`kturn_comm`**, `swap_move0`, `swap_move1`.
* `reflectD` (the mirror image across `x₀ = x₁`, reversed and conjugated), `twoSidesD`, `class_turn_reflect`,
  **`expect_reflectD`**, `positive_rotW`, `expect_reflectD_inner`.
* **`diagonalRP`**: reflection positivity across `x₀ = x₁` for any table covariant under the rotations, in the form of
  their `Table.RP`; **`selected_diagonalRP`**: for the selected phase of every family with the data of the
  construction. `reflectAcross`, **`diagonalRP_moved`**, **`selected_diagonalRP_moved`**: across every plane
  `g(x₀ = x₁)`, `g` a signed permutation (the six planes `x_a = ±x_b`).

## What it does not do

The other diagonal planes are images of `x₀ = x₁` under their signed permutations: `reflectAcross g`,
**`diagonalRP_moved`**, **`selected_diagonalRP_moved`** (through `RealSpin.mirror` of the phase). No chessboard yet,
and nothing here bounds a word. The mixed
state is covariant too (`Algebra`'s `motion : X.turns.Oriented S`), but only the selected phase is stated here.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.DiagonalPositivity

open YM YM.OS YM.Word YangMills.ParitySwap YangMills.OddFromEven Filter
open scoped NNReal InnerProductSpace

/-! ## Rotated words -/

section rotate

variable {G : Gauge} {L : Register G} {S T : Table L} (R : S.Rotation)

/-- A token moved by a rotation, through its class: a representative of the rotated class. -/
def rotTok (K : Ortho) (p : L.Token) : L.Token :=
  ⟨p.1, S.representative p.1 (R.act p.1 K (S.project p.1 p.2))⟩

/-- A word moved by a rotation: positions by `K`, tokens through their classes. -/
def rotW (K : Ortho) (W : L.Word) : L.Word := W.map fun p => (Ortho.move K p.1, rotTok R K p.2)

lemma class_rotTok (K : Ortho) (p : L.Token) : S.classTokens (rotTok R K p) = R.label K (S.classTokens p) := by
  show (⟨p.1, S.project p.1 (S.representative p.1 (R.act p.1 K (S.project p.1 p.2)))⟩ : S.Tag) = _
  rw [S.rep]
  rfl

lemma rotW_eq (K : Ortho) (W : L.Word) :
    rotW R K W = realize (rotTok R K ∘ tokens W) (Points.move K (positions W)) := by
  let f := fun p : L.Plant => (Ortho.move K p.1, rotTok R K p.2)
  have hm : (List.ofFn W.get).map f = List.ofFn (f ∘ W.get) := List.map_ofFn
  rw [List.ofFn_get] at hm
  exact hm

lemma distinct_rotW (K : Ortho) {W : L.Word} (hW : distinct W) : distinct (rotW R K W) := by
  rw [rotW_eq, realized]
  exact Points.move_in K hW

/-- **A rotated word has the same expectation**, in a table that is covariant under the rotations. -/
theorem expect_rotW (hs : T.Symmetric) (hr : T.respects S) (hO : R.Oriented T) (K : Ortho) {W : L.Word}
    (hW : distinct W) : T.expect (rotW R K W) = T.expect W := by
  have hx : positions W ∈ conf _ := hW
  rw [rotW_eq, T.readAt, ← S.at_project T hs hr (Points.move_in K hx)]
  have hc : S.classTokens ∘ (rotTok R K ∘ tokens W) = R.label K ∘ (S.classTokens ∘ tokens W) :=
    funext fun i => class_rotTok R K _
  rw [hc, hO _ _ _ hx K, S.at_project T hs hr hx]
  rfl

/-- Words with the same positions and the same classes have the same expectation. -/
lemma expect_map_congr (hs : T.Symmetric) (hr : T.respects S) {α : Type*} (X : List α) (f g : α → L.Plant)
    (hpos : ∀ x, (f x).1 = (g x).1) (hcls : ∀ x, S.classTokens (f x).2 = S.classTokens (g x).2)
    (hd : distinct (X.map f)) : T.expect (X.map f) = T.expect (X.map g) := by
  have ef : X.map f = realize (fun i => (f (X.get i)).2) (points fun i => (f (X.get i)).1) := by
    have hm : (List.ofFn X.get).map f = List.ofFn (f ∘ X.get) := List.map_ofFn
    rw [List.ofFn_get] at hm
    exact hm
  have eg : X.map g = realize (fun i => (g (X.get i)).2) (points fun i => (g (X.get i)).1) := by
    have hm : (List.ofFn X.get).map g = List.ofFn (g ∘ X.get) := List.map_ofFn
    rw [List.ofFn_get] at hm
    exact hm
  have hpts : (points fun i => (g (X.get i)).1) = points fun i => (f (X.get i)).1 := by
    congr 1
    funext i
    exact (hpos _).symm
  have hx : (points fun i => (f (X.get i)).1) ∈ conf X.length := by
    rw [ef] at hd
    exact (realized _ _).mp hd
  rw [ef, eg, T.readAt, T.readAt, hpts, ← S.at_project T hs hr hx, ← S.at_project T hs hr hx]
  congr 1
  funext i
  exact hcls _

end rotate

/-! ## The plane `x₀ = x₁` turned into the time plane -/

/-- The signed permutation exchanging the axes `a` and `b`: the reflection in the plane `x_a = x_b`. -/
def swapS (a b : Axis) : Signed := ⟨Equiv.swap a b, fun _ => false⟩

/-- `1/√2`. -/
def r2 : ℝ := (Real.sqrt 2)⁻¹

lemma r2_sq : r2 * r2 = 1 / 2 := by
  unfold r2
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]

lemma r2_pos : 0 < r2 := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))

/-- The turn of the plane `x₀ = x₁` into the time plane: `x ↦ (−x₃, (x₀ + x₁)/√2, x₂, (x₀ − x₁)/√2)`. -/
def kmat : M4 := Matrix.of ![![0, 0, 0, -1], ![r2, r2, 0, 0], ![0, 0, 1, 0], ![r2, -r2, 0, 0]]

lemma kmat_mem : kmat ∈ Matrix.unitaryGroup Axis ℝ := by
  rw [Matrix.mem_unitaryGroup_iff']
  have h := r2_sq
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [kmat, Matrix.mul_apply, Fin.sum_univ_four, Matrix.star_eq_conjTranspose] <;> linarith

/-- **The half-step turn** of the plane `x₀ = x₁` into the time plane. -/
def kturn : Ortho := ⟨kmat, kmat_mem⟩

lemma kturn_apply (x : E4) (i : Axis) : Ortho.move kturn x i = ∑ j, kmat i j * x j := rfl

lemma kturn_time (x : E4) : Ortho.move kturn x timeAxis = r2 * (x 0 - x 1) := by
  rw [kturn_apply, Fin.sum_univ_four]
  simp [kmat, timeAxis]
  ring

/-- The turn carries the reflection in `x₀ = x₁` to the time reflection. -/
lemma kturn_comm : kturn * (swapS 0 1).ortho = (Signed.mirror timeAxis).ortho * kturn := by
  apply Ortho.ext
  intro x
  rw [Ortho.move_mul, Ortho.move_mul, Signed.ortho_move, Signed.ortho_move]
  apply PiLp.ext
  intro i
  rw [kturn_apply]
  fin_cases i
  · simp [kmat, Fin.sum_univ_four, kturn_apply, Signed.act, swapS, Signed.mirror, timeAxis]
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
  · simp [kmat, Fin.sum_univ_four, kturn_apply, Signed.act, swapS, Signed.mirror, timeAxis]
    ring
  · simp [kmat, Fin.sum_univ_four, kturn_apply, Signed.act, swapS, Signed.mirror, timeAxis]
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
  · simp [kmat, Fin.sum_univ_four, kturn_apply, Signed.act, swapS, Signed.mirror, timeAxis]

lemma swap_move0 (x : E4) : Ortho.move (swapS 0 1).ortho x 0 = x 1 := by
  rw [Signed.ortho_move]; simp [Signed.act, swapS]

lemma swap_move1 (x : E4) : Ortho.move (swapS 0 1).ortho x 1 = x 0 := by
  rw [Signed.ortho_move]; simp [Signed.act, swapS]

/-! ## The diagonal reflection -/

section reflect

variable {G : Gauge} {L : Register G} {S T : Table L} (R : S.Rotation)

/-- **The mirror image across the plane `x₀ = x₁`**, reversed and conjugated (the counterpart of their `reflect`). -/
def reflectD (A : L.Word) : L.Word := act (swapS 0 1) (conjugate A.reverse)

lemma reflectD_eq (A : L.Word) :
    reflectD A = A.reverse.map fun p => (Ortho.move (swapS 0 1).ortho p.1, L.move (swapS 0 1) (L.conjugate p.2)) := by
  simp only [reflectD, act, conjugate, List.map_map]
  rfl

/-- The two sides of the plane `x₀ = x₁` do not meet. -/
lemma twoSidesD {A B : L.Word} (hA : distinct A) (hB : distinct B) (hA0 : ∀ p ∈ A, p.1 1 < p.1 0)
    (hB0 : ∀ p ∈ B, p.1 1 < p.1 0) : distinct (reflectD A ++ B) := by
  rw [locations, List.map_append, List.nodup_append]
  refine ⟨?_, locations.mp hB, ?_⟩
  · rw [reflectD_eq, List.map_map]
    rw [show (Prod.fst ∘ fun p : L.Plant => (Ortho.move (swapS 0 1).ortho p.1,
        L.move (swapS 0 1) (L.conjugate p.2))) = Ortho.move (swapS 0 1).ortho ∘ Prod.fst from rfl,
      ← List.map_map, List.map_reverse]
    exact (List.nodup_reverse.mpr (locations.mp hA)).map (Ortho.move_injective _)
  · intro x hx y hy he
    rw [reflectD_eq, List.map_map, List.mem_map] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hy
    have h1 := hA0 p (List.mem_reverse.mp hp)
    have h2 := hB0 q hq
    have e0 := congrArg (fun z : E4 => z 0) he
    have e1 := congrArg (fun z : E4 => z 1) he
    simp only [Function.comp_apply, swap_move0, swap_move1] at e0 e1
    linarith

/-- The class of a token reflected across `x₀ = x₁` and turned is the class of the turned token reflected in time. -/
lemma class_turn_reflect (H : S.RealSpin) (P : DiffPlan S) (hL : R.Laws P H) (tok : L.Token) :
    S.classTokens (rotTok R kturn (L.move (swapS 0 1) (L.conjugate tok)))
      = S.classTokens (L.reflectedToken timeAxis (rotTok R kturn tok)) := by
  rcases tok with ⟨d, v⟩
  rw [class_rotTok]
  refine Sigma.ext rfl (heq_of_eq ?_)
  show R.act d kturn (S.project d (L.mirrorGroup d (swapS 0 1) (star v)))
    = S.project d (L.mirrorGroup d (Signed.mirror timeAxis)
        (star (S.representative d (R.act d kturn (S.project d v)))))
  rw [← S.mirror_project H, ← S.conj_project H, ← S.mirror_project H, ← S.conj_project H, S.rep,
    ← hL.signed, ← hL.signed, hL.real, ← hL.group, ← hL.group, kturn_comm]

/-- **The diagonal reflection becomes the time reflection.** For words on the side `x₀ > x₁` of the plane, the
expectation of the mirror pair across `x₀ = x₁` is the time Gram kernel of the turned words. -/
theorem expect_reflectD (H : S.RealSpin) (P : DiffPlan S) (hL : R.Laws P H) (hs : T.Symmetric)
    (hr : T.respects S) (hO : R.Oriented T) {A B : L.Word} (hA : distinct A) (hB : distinct B)
    (hA0 : ∀ p ∈ A, p.1 1 < p.1 0) (hB0 : ∀ p ∈ B, p.1 1 < p.1 0) :
    T.expect (reflectD A ++ B) = T.gram timeAxis (rotW R kturn A) (rotW R kturn B) := by
  have hd := twoSidesD hA hB hA0 hB0
  rw [← expect_rotW R hs hr hO kturn hd]
  unfold Table.gram
  let f1 : L.Plant → L.Plant := fun p => (Ortho.move kturn (Ortho.move (swapS 0 1).ortho p.1),
    rotTok R kturn (L.move (swapS 0 1) (L.conjugate p.2)))
  let g1 : L.Plant → L.Plant := fun p => (Ortho.move (Signed.reflect timeAxis) (Ortho.move kturn p.1),
    L.reflectedToken timeAxis (rotTok R kturn p.2))
  let rt : L.Plant → L.Plant := fun p => (Ortho.move kturn p.1, rotTok R kturn p.2)
  let Z : List (L.Plant ⊕ L.Plant) := A.reverse.map Sum.inl ++ B.map Sum.inr
  have hL1 : rotW R kturn (reflectD A ++ B) = Z.map (Sum.elim f1 rt) := by
    rw [reflectD_eq]
    simp only [rotW, Z, List.map_append, List.map_map]
    rfl
  have hR1 : reflect (rotW R kturn A) timeAxis ++ rotW R kturn B = Z.map (Sum.elim g1 rt) := by
    rw [reflectedPoint]
    simp only [rotW, Z, List.map_append, List.map_map, ← List.map_reverse]
    rfl
  have hdZ : distinct (Z.map (Sum.elim f1 rt)) := hL1 ▸ distinct_rotW R kturn hd
  rw [hL1, hR1]
  refine expect_map_congr hs hr Z _ _ (fun x => ?_) (fun x => ?_) hdZ
  · rcases x with p | p
    · show Ortho.move kturn (Ortho.move (swapS 0 1).ortho p.1)
        = Ortho.move (Signed.reflect timeAxis) (Ortho.move kturn p.1)
      rw [← Ortho.move_mul, ← Ortho.move_mul, kturn_comm]
      rfl
    · rfl
  · rcases x with p | p
    · exact class_turn_reflect R H P hL p.2
    · rfl

/-- The turned word is in the future of the time axis. -/
lemma positive_rotW {A : L.Word} (hA : distinct A) (hA0 : ∀ p ∈ A, p.1 1 < p.1 0) :
    Positive (rotW R kturn A) timeAxis := by
  refine ⟨distinct_rotW R kturn hA, fun p hp => ?_⟩
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  show 0 < Ortho.move kturn q.1 timeAxis
  rw [kturn_time]
  exact mul_pos r2_pos (by linarith [hA0 q hq])

end reflect

/-! ## In the chamber -/

section chamber

variable {G : YM.Gauge} {C : YM.Family G} {S T : YM.Table C.book} (R : S.Rotation)
  (V : YM.OS.Chamber T YM.timeAxis)

/-- **The diagonal mirror pair is an inner product in the chamber.** -/
theorem expect_reflectD_inner (H : S.RealSpin) (P : DiffPlan S) (hL : R.Laws P H) (hs : T.Symmetric)
    (hr : T.respects S) (hO : R.Oriented T) {A B : C.book.Word} (hA : distinct A) (hB : distinct B)
    (hA0 : ∀ p ∈ A, p.1 1 < p.1 0) (hB0 : ∀ p ∈ B, p.1 1 < p.1 0) :
    T.expect (reflectD A ++ B)
      = inner ℂ (V.GNS.plant ⟨rotW R kturn A, positive_rotW R hA hA0⟩)
          (V.GNS.plant ⟨rotW R kturn B, positive_rotW R hB hB0⟩) := by
  rw [expect_reflectD R H P hL hs hr hO hA hB hA0 hB0, V.GNS.measure]

include V in
open scoped ComplexOrder in
/-- **Reflection positivity across the plane `x₀ = x₁`**, in the form of their `Table.RP`. -/
theorem diagonalRP (H : S.RealSpin) (P : DiffPlan S) (hL : R.Laws P H) (hs : T.Symmetric)
    (hr : T.respects S) (hO : R.Oriented T) {m : ℕ} (A : Fin m → C.book.Word) (hA : ∀ i, distinct (A i))
    (hA0 : ∀ i, ∀ p ∈ A i, p.1 1 < p.1 0) (c : Fin m → ℂ) :
    0 ≤ ∑ i, ∑ j, star (c i) * c j * T.expect (reflectD (A i) ++ A j) := by
  set x := ∑ i, c i • V.GNS.plant ⟨rotW R kturn (A i), positive_rotW R (hA i) (hA0 i)⟩ with hx
  have e : ∑ i, ∑ j, star (c i) * c j * T.expect (reflectD (A i) ++ A j) = inner ℂ x x := by
    rw [hx, inner_sum_one]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [expect_reflectD_inner R V H P hL hs hr hO (hA i) (hA j) (hA0 i) (hA0 j), starRingEnd_apply]
  rw [e, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow]
  exact Complex.zero_le_real.mpr (sq_nonneg ‖x‖)

end chamber

/-! ## Every diagonal plane: the images of `x₀ = x₁` under their signed permutations -/

section moved

variable {G : YM.Gauge} {C : YM.Family G} {S T : YM.Table C.book} (R : S.Rotation)
  (V : YM.OS.Chamber T YM.timeAxis)

/-- The mirror image across the plane `g(x₀ = x₁)`, for a signed permutation `g`. -/
def reflectAcross (g : Signed) (A : C.book.Word) : C.book.Word := act g (reflectD (act g⁻¹ A))

lemma act_act_inv (g : Signed) (A : C.book.Word) : act g (act g⁻¹ A) = A := by
  rw [← act_mul', mul_inv_cancel, act_one']

include V in
open scoped ComplexOrder in
/-- **Reflection positivity across every plane `g(x₀ = x₁)`.** The six diagonal planes `x_a = ±x_b` are such images;
for words on the side `g(x₀ > x₁)`. -/
theorem diagonalRP_moved (H : S.RealSpin) (P : DiffPlan S) (hL : R.Laws P H) (hs : T.Symmetric)
    (hr : T.respects S) (hO : R.Oriented T) (HT : T.RealSpin) (g : Signed) {m : ℕ} (A : Fin m → C.book.Word)
    (hA : ∀ i, distinct (A i))
    (hA0 : ∀ i, ∀ p ∈ A i, Ortho.move g⁻¹.ortho p.1 1 < Ortho.move g⁻¹.ortho p.1 0) (c : Fin m → ℂ) :
    0 ≤ ∑ i, ∑ j, star (c i) * c j * T.expect (reflectAcross g (A i) ++ A j) := by
  have hA' : ∀ i, distinct (act g⁻¹ (A i)) := fun i => by
    rw [locations, show (act g⁻¹ (A i)).map Prod.fst = ((A i).map Prod.fst).map (Ortho.move g⁻¹.ortho) from by
      simp only [act, List.map_map]; rfl]
    exact (locations.mp (hA i)).map (Ortho.move_injective _)
  have hA0' : ∀ i, ∀ p ∈ act g⁻¹ (A i), p.1 1 < p.1 0 := fun i p hp => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact hA0 i q hq
  have e : ∀ i j, T.expect (reflectAcross g (A i) ++ A j)
      = T.expect (reflectD (act g⁻¹ (A i)) ++ act g⁻¹ (A j)) := by
    intro i j
    unfold reflectAcross
    conv_lhs => rw [← act_act_inv g (A j)]
    rw [show act g (reflectD (act g⁻¹ (A i))) ++ act g (act g⁻¹ (A j))
        = act g (reflectD (act g⁻¹ (A i)) ++ act g⁻¹ (A j)) from (List.map_append).symm]
    exact acts_read g HT (twoSidesD (hA' i) (hA' j) (hA0' i) (hA0' j))
  simp only [e]
  exact diagonalRP R V H P hL hs hr hO (fun i => act g⁻¹ (A i)) hA' hA0' c

end moved

/-! ## The selected phase -/

section main

open YM.Spec

variable {g : GaugeGroup} {C : Family g.core} {o : Extraction.Order} {S : Table C.book} (F : Final C o S)

open scoped ComplexOrder in
/-- **The selected phase is reflection positive across the plane `x₀ = x₁`.** From their rotation covariance of
every phase (`Selection.Certificate.sym`, under the laws `Locals.spots`): the half-step turn `kturn` carries the
plane to the time plane and the diagonal reflection to the time reflection. -/
theorem selected_diagonalRP {m : ℕ} (A : Fin m → C.book.Word) (hA : ∀ i, distinct (A i))
    (hA0 : ∀ i, ∀ p ∈ A i, p.1 1 < p.1 0) (c : Fin m → ℂ) :
    0 ≤ ∑ i, ∑ j, star (c i) * c j * (F.α.ensemble F.α.atPoint).expect (reflectD (A i) ++ A j) :=
  diagonalRP F.sector.turns F.α.leaps F.room.kernel.spin F.sector.derivatives F.phase.transport.spots
    (F.phase.phase.states F.α.atPoint).laws.toSymmetric
    (fun d => (F.phase.phase.retains F.α.atPoint d).symm.le) (F.phase.phase.sym F.α.atPoint) A hA hA0 c

open scoped ComplexOrder in
/-- **The selected phase is reflection positive across every diagonal plane** `g(x₀ = x₁)`. -/
theorem selected_diagonalRP_moved (g : Signed) {m : ℕ} (A : Fin m → C.book.Word) (hA : ∀ i, distinct (A i))
    (hA0 : ∀ i, ∀ p ∈ A i, Ortho.move g⁻¹.ortho p.1 1 < Ortho.move g⁻¹.ortho p.1 0) (c : Fin m → ℂ) :
    0 ≤ ∑ i, ∑ j, star (c i) * c j * (F.α.ensemble F.α.atPoint).expect (reflectAcross g (A i) ++ A j) :=
  diagonalRP_moved F.sector.turns F.α.leaps F.room.kernel.spin F.sector.derivatives F.phase.transport.spots
    (F.phase.phase.states F.α.atPoint).laws.toSymmetric
    (fun d => (F.phase.phase.retains F.α.atPoint d).symm.le) (F.phase.phase.sym F.α.atPoint)
    (F.phase.phase.states F.α.atPoint).spin g A hA hA0 c

end main

end YangMills.DiagonalPositivity
