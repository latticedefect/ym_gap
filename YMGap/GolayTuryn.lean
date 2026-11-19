import YMGap.GolayQR
import YMGap.E8Names
import YMGap.Level23

/-!
# Golay from three Hamming blocks: Turyn's construction (2026-11-19)

## Where this comes from

Tom, 2026-11-19, on the chain from the coarse plaquette's word to the classes at 23: "Yes" (to proving the missing
arrows); "hamming and golay is the bits"; "one deals in 3 which is the strong section, and one deals in 8 which is
the UV EM sections its the shapes and dimensions". The coarse plaquette's closed sets are Hamming codewords
(`CoarseFano.surface_code_eq_hamming_puncture`); the Golay code is the extended QR code mod 23
(`GolayQR.golay_eq_extendedQR`). The arrow between them was not in Lean. Classically it is Turyn's construction: the
`[24, 12, 8]` code is three blocks of eight, `(a + x, b + x, a + b + x)` with `a, b` in one extended Hamming code
and `x` in a second one meeting the first only in `0` and `11111111`.

## What is here

* `hammingWords` (`E8Names`, the appendix's `[8, 4, 4]`, the cube code), a second copy `hpWords`, the coordinates
  relabelled by `pi8` (**`hp_perm`**), and **`hamming_meet`**: the two meet in `0` and `255` only. `basisH`,
  `basisHp` and **`span_basisH`**, **`span_basisHp`**: four words whose sums are each code.
* `turyn u v w`, `genList`, `gen`: the twelve generators `(a, 0, a)`, `(0, b, b)` (`a, b` in `basisH`) and
  `(x, x, x)` (`x` in `basisHp`) as words of length 24; `turynCode`, their span.
* `sigma` (Sage, `scratch_turyn/turyn.sage`), **`sigma_bijective`**; **`gen_mem`**: each generator, relabelled, is a
  Golay word; **`basis_eq`**: each Golay generator is a relabelled sum of Turyn generators. By the kernel.
* **`turyn_eq_golay`**, **`golay_eq_turyn`**, **`isExtendedBinaryGolayCode_turyn`**: the code of the three Hamming
  blocks, relabelled by `sigma`, is the Golay code of `GolayCode`: `2¹²` words, minimum distance `8`.

So `Hamming [8, 4, 4] × 3 → Golay [24, 12, 8] = QR mod 23` is a chain of theorems.

* **The three classes at 23 as bits** (`shift_at_classes`, **`classes_restrict_onto`**): the supersingular `j`'s mod
  23, `Level23.ssJ23 = (0, 1728 = 3, 19)`, are three of the coordinates of the QR code, and the code restricted to them
  is all of `𝔽₂³` (the shifts by `5`, `0`, `3` give the unit vectors). The code sees the three classes as it sees any
  three bits, so reading the classes as bits of the code says nothing about them or about the walk between them.

## What is not here

* An arrow from the Golay code (or the QR code mod 23) to the three supersingular classes at 23 that carries their
  2-isogeny walk: the naive one, the classes as three bits, carries nothing (`classes_restrict_onto`).
* Anything about the transfer step of their theory: the codes are the combinatorics of which plaquettes close on a
  word, at the leading order of the expansion at strong coupling (`ClosedSeven`).
-/

set_option autoImplicit false

namespace YangMills.GolayTuryn

open YangMills.GolayCode YangMills.GolayQR YangMills.E8Names

/-! ## Two Hamming codes meeting in `0` and `11111111` -/

/-- A relabelling of the eight coordinates. -/
def pi8 : Fin 8 → Fin 8 := ![0, 1, 2, 4, 3, 6, 7, 5]

/-- The word with its coordinates relabelled by `pi8`: bit `k` of the new word is bit `pi8 k` of the old. -/
def permMask (n : ℕ) : ℕ := ∑ k : Fin 8, if n.testBit (pi8 k) then 2 ^ k.val else 0

/-- **The second Hamming code** (Sage, `scratch_turyn/turyn.sage`). -/
def hpWords : List ℕ := [0, 23, 45, 58, 78, 89, 99, 116, 139, 156, 166, 177, 197, 210, 232, 255]

/-- **It is the first one with the coordinates relabelled.** -/
theorem hp_perm : (hammingWords.map permMask).Perm hpWords := by decide +kernel

/-- **The two codes meet in `0` and `255` only.** -/
theorem hamming_meet : hammingWords.filter (· ∈ hpWords) = [0, 255] := by decide +kernel

/-- All sums of sublists of a list of words (as bit masks). -/
def xorSpan : List ℕ → List ℕ
  | [] => [0]
  | b :: bs => xorSpan bs ++ (xorSpan bs).map (· ^^^ b)

/-- A basis of the first code. -/
def basisH : List ℕ := [255, 240, 204, 170]

/-- A basis of the second code. -/
def basisHp : List ℕ := [177, 210, 116, 232]

/-- **The sums of `basisH` are the first code**, each once. -/
theorem span_basisH : (xorSpan basisH).Perm hammingWords := by decide +kernel

/-- **The sums of `basisHp` are the second code**, each once. -/
theorem span_basisHp : (xorSpan basisHp).Perm hpWords := by decide +kernel

/-! ## Three blocks of eight -/

/-- The word of length 24 with blocks `u`, `v`, `w` (bits `0–7`, `8–15`, `16–23`). -/
def turyn (u v w : ℕ) : ℕ := u + 256 * v + 65536 * w

/-- A bit mask as a word of length 24. -/
def word24 (n : ℕ) : BinWord 24 := fun k => if n.testBit k.val then 1 else 0

/-- **The twelve generators**: `(a, 0, a)` and `(0, b, b)` for `a, b` in `basisH`, `(x, x, x)` for `x` in `basisHp`. -/
def genList : List ℕ :=
  basisH.map (fun a => turyn a 0 a) ++ basisH.map (fun b => turyn 0 b b) ++ basisHp.map (fun x => turyn x x x)

theorem genList_length : genList.length = 12 := by decide

/-- The generators as words. -/
def gen (i : Fin 12) : BinWord 24 := word24 (genList.getD i.val 0)

/-- **The code of the three blocks**: the span of the twelve generators. -/
def turynCode : Submodule (ZMod 2) (BinWord 24) := Submodule.span (ZMod 2) (Set.range gen)

/-! ## It is the Golay code -/

/-- The relabelling of the twenty-four coordinates (Sage, `scratch_turyn/turyn.sage`). -/
def sigma : Fin 24 → Fin 24 :=
  ![0, 1, 2, 3, 4, 8, 16, 12, 10, 14, 15, 20, 11, 23, 5, 22, 6, 19, 9, 21, 7, 13, 17, 18]

/-- `sigma` is a bijection. -/
theorem sigma_bijective : Function.Bijective sigma := by decide

/-- The relabelling, as a function. -/
def relabelFun (t : BinWord 24) : BinWord 24 := fun k => t (sigma k)

/-- The relabelling, as a linear map. -/
def relabel : BinWord 24 →ₗ[ZMod 2] BinWord 24 := LinearMap.funLeft (ZMod 2) (ZMod 2) sigma

theorem relabel_apply (t : BinWord 24) : relabel t = relabelFun t := rfl

/-- **Each generator, relabelled, is a Golay word**: `encode` of its own first twelve letters. -/
theorem gen_mem :
    ∀ i : Fin 12, encode (fun j : Fin 12 => relabelFun (gen i) ⟨j.1, by omega⟩) = relabelFun (gen i) := by
  decide +kernel

/-- The generators whose sum gives the `i`-th Golay generator (Sage, `scratch_turyn/turyn.sage`). -/
def basisK : Fin 12 → Finset (Fin 12) :=
  ![{2, 4, 5, 8, 10, 11}, {2, 6, 7, 9, 10, 11}, {3, 6, 7, 9, 10, 11}, {2, 3, 6, 7, 9, 10, 11},
    {2, 5, 6, 7, 10, 11}, {0, 1, 3, 6, 8, 10}, {0, 1, 2, 4, 5, 6, 7, 8, 9}, {1, 3, 9, 11}, {2, 3, 7, 9, 10},
    {2, 3, 6, 9, 10}, {7}, {1, 2, 5, 6, 7, 10, 11}]

/-- **Each Golay generator is a relabelled sum of Turyn generators**: for the unit message `eᵢ`. -/
theorem basis_eq :
    ∀ i : Fin 12,
      relabelFun (∑ k ∈ basisK i, gen k) = encode (fun j : Fin 12 => if i = j then (1 : ZMod 2) else 0) := by
  decide +kernel

/-- **The code of the three Hamming blocks, relabelled, is the Golay code**, as submodules. -/
theorem turyn_eq_golay : turynCode.map relabel = LinearMap.range encodeL := by
  apply le_antisymm
  · rw [turynCode, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    refine ⟨fun j : Fin 12 => relabelFun (gen i) ⟨j.1, by omega⟩, ?_⟩
    change encode _ = relabel (gen i)
    rw [relabel_apply]
    exact gen_mem i
  · rintro _ ⟨m, rfl⟩
    rw [pi_eq_sum_univ m, map_sum]
    refine Submodule.sum_mem _ (fun i _ => ?_)
    rw [map_smul]
    refine Submodule.smul_mem _ _ ?_
    refine ⟨∑ k ∈ basisK i, gen k, ?_, ?_⟩
    · exact Submodule.sum_mem _ (fun k _ => Submodule.subset_span ⟨k, rfl⟩)
    · rw [relabel_apply, basis_eq i]
      rfl

/-- **Golay is three Hamming blocks**: the Golay code of `GolayCode` is Turyn's code, relabelled by `sigma`. -/
theorem golay_eq_turyn : ((turynCode.map relabel : Submodule (ZMod 2) (BinWord 24)) : Set (BinWord 24)) =
    extendedBinaryGolayConcrete := by
  rw [turyn_eq_golay, range_encodeL]

/-- So Turyn's code of the three Hamming blocks, relabelled, is an extended binary Golay code: linear, `2¹²` words,
minimum distance `8`. -/
theorem isExtendedBinaryGolayCode_turyn :
    IsExtendedBinaryGolayCode ((turynCode.map relabel : Submodule (ZMod 2) (BinWord 24)) : Set (BinWord 24)) := by
  rw [golay_eq_turyn]
  exact isExtendedBinaryGolayCode_extendedBinaryGolayConcrete

/-! ## The three classes at 23 as three of the twenty-four bits -/

/-- **Each supersingular position is hit alone by one shift.** At the three supersingular `j`'s mod 23,
`Level23.ssJ23 = (0, 1728 = 3, 19)`, which are three of the coordinates `𝔽₂₃` of the QR code, the shifts by `5`,
`0`, `3` restrict to the three unit vectors (Python, `scratch_turyn/classes23.py`). -/
theorem shift_at_classes :
    (fun i => qrShift 5 (Level23.ssJ23 i)) = ![1, 0, 0] ∧ (fun i => qrShift 0 (Level23.ssJ23 i)) = ![0, 1, 0] ∧
      (fun i => qrShift 3 (Level23.ssJ23 i)) = ![0, 0, 1] := by
  decide

/-- **The QR code restricted to the three classes is all of `𝔽₂³`.** Every pattern of three bits on the supersingular
positions is the restriction of a codeword: the code does not distinguish the three classes from one another, nor from
any three of its coordinates. So reading the classes as three bits of the Golay code carries no information about them,
and the arrow from the code to the class walk at 23 has to be something else. -/
theorem classes_restrict_onto :
    ∀ v : Fin 3 → ZMod 2, ∃ w ∈ qrCode, (fun i => w (Level23.ssJ23 i)) = v := by
  intro v
  obtain ⟨h5, h0, h3⟩ := shift_at_classes
  refine ⟨v 0 • qrShift 5 + v 1 • qrShift 0 + v 2 • qrShift 3, ?_, ?_⟩
  · exact qrCode.add_mem (qrCode.add_mem (qrCode.smul_mem _ (Submodule.subset_span ⟨5, rfl⟩))
      (qrCode.smul_mem _ (Submodule.subset_span ⟨0, rfl⟩))) (qrCode.smul_mem _ (Submodule.subset_span ⟨3, rfl⟩))
  · funext i
    have e5 := congrFun h5 i
    have e0 := congrFun h0 i
    have e3 := congrFun h3 i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at e5 e0 e3 ⊢
    rw [e5, e0, e3]
    fin_cases i <;> simp

end YangMills.GolayTuryn
