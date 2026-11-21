import YMGap.SectorProduct
import YMGap.E8Names
import YMGap.E8Block
import YMGap.G2Group

/-!
# The bit of `SO(3) × ℤ/2` on the octonions and on `E₈`: a codeword sign, not the sheet (2026-11-20)

## Where it comes from

Tom, 2026-11-20: the loss contraction is "dimensional squeezing going from E8 down the ladder to Z2", "the code
compresses"; and, the same day, that the `ℤ/2` at the bottom of that ladder, the sheet bit of `E₈` over `D₈`
(`E₈ = D₈ ∪ (D₈ + spinor)`), is the same `ℤ/2` as the component bit of `SO(3) × ℤ/2`
(`TwoComponent.gauge₂`, whose sectors `SectorProduct` splits). Two groups of order two are isomorphic; the question is
what the generator of the one does to the objects of the other, through maps already in this project.

The maps used: the seven coordinates of `U(7)` (`Fin (6 + 1)`) are the seven imaginary units `x1, …, x7` of
`E8Block.Oct`, in order (`imOct`); the units `x1, …, x7` are the points `0, …, 6` of `E8Names.thesisFano` (`oct_lines`);
those points are the axes `1, …, 7` of the appendix of `E8Names` (`E8Names.hamming_puncture`, no relabelling), and the
real unit `x0` is the axis `0`, the parity digit (`E8Names.extendParity`). Receipt of the exploration (Python,
before the Lean): `scratch_sheetbit/explore.py`, `explore.out`.

## What is here

* **The octonions.** `csign`: `x + yℓ ↦ x − yℓ` for the quaternion line `ℍ = ⟨1, x1, x2, x3⟩` of `E8Block.ofQ4`,
  i.e. the sign on `x4, …, x7`. **`csign_mul`**: it is an automorphism of `E8Block.Oct.mul`; `csign_ofQ4`: it fixes
  `ℍ`; `csign_eq_self_iff`: exactly `ℍ`. **`oct_lines`**: the Fano plane of `Oct.mul` is `thesisFano` (the product of
  two units of a line is `±` the third), whose line `[0, 1, 2]` is `ℍ` (`thesisFano_head`).
* **The gauge generator.** `z₂_mat`, `Dm_negEl`: the matrix of `SectorProduct.z₂ = Phi (1, −1)` is
  `diag(1₃, −1₄)`. **`act_z₂`**: acting on `Im 𝕆` through `imOct` (and fixing `x0`), it is `csign`;
  **`act_z₂_mul`**: an automorphism of the octonions; `act_z₂_fixed_iff`: it fixes exactly `ℍ`, the line of the
  `SO(3)` block; `z₂_component`: `M E = −E`, the component of `gauge₂` that is not the identity's.
* **The codeword.** `genWord7 = pointWord [3, 4, 5, 6]`, the four coordinates of the sign block. **`E_eq_word`**:
  `TwoComponent`'s projection `E` is the diagonal of the digits of `genWord7`. `genWord7_compl`: it is the complement
  of the line `[0, 1, 2]`; `genWord7_kernel`, `genWord7_code`: it is in the simplex code `incidenceKernel thesisFano`,
  hence in the thesis's `[7, 4, 3]` code; `genWord7_weight`: weight four, the `4` of `4β/7` (`TwoComponent.trace_E`).
  **`extend_genWord7`**, `fifteen_hamming`, `fifteen_parity`: with its parity digit it is the word `15 = 00001111` of
  the appendix's `[8, 4, 4]` code, parity digit `0`.
* **On `E₈`.** `flip w v`: the sign of the axes where `w` has a digit one. **`toL_csign`**: `csign` read on the
  eight axes is `flip 15`. **`flip15_root`**: `flip 15` sends each of the 240 roots of the appendix to a root;
  `flip15_sheets`: it keeps `isD8` and `isHalf`; `flip15_signWord`, `flip15_hamming`: on the spinor sheet it adds `15`
  to the sign word and carries the sixteen `Hamming` rows to `Hamming` rows.
* **The sheet bit.** `sheetBit v`: the doubled entry on axis `0` is odd; `sheetBit_root`: on a root it is `isHalf`,
  the sheet (`E₈/D₈`). **`sheetBit_flip`**: no sign change of axes, of any word, changes it. `flip128_not_root`: the
  sign of the parity axis alone does not preserve `E₈`.
* `not_pres_z₂`: under the other octonion of this project, `G2Group.phi` (lines `{i, i + 1, i + 3}` mod 7 on the same
  seven coordinates), `diag(1₃, −1₄)` is **not** an automorphism.
* **`sectorTwist_codewordSign`**, **`sectorTwist_not_sheet`**: the two statements assembled.

## What this settles and what it does not

Settled: through the fixed identification above, the element by which `SectorProduct` twists its sectors (`z₂`,
`centreTwists … z₂_sq`) is the Cayley–Dickson sign of `𝕆 = ℍ ⊕ ℍℓ`, an automorphism of `E8Block.Oct.mul`, and on
the appendix's `E₈` it is the sign change by the codeword `15` of the Hamming code: a symmetry of the 240 roots
that keeps the Hamming rows. Its sign block is a weight-four word of the code with parity digit `0`.

False as stated: that this `ℤ/2` is the sheet bit. The sign change by `15` keeps each sheet (`flip15_sheets`); no sign
change of axes moves a root from `D₈` to `D₈ + spinor` (`sheetBit_flip`); any linear symmetry preserving `E₈` and
`D₈` acts trivially on `E₈/D₈`. The sheet is a coset of a translation, the gauge bit a linear involution. What the
two have in common is the code: the gauge bit is a codeword, the sheet bit its parity digit, and the gauge bit's
parity digit is `0` (`fifteen_parity`). So the sector split of `SectorProduct` is the split by the eigenvalue of the
codeword sign `15`, not the two-sheet split. The identification depends on the octonion: under `G2Group.phi` the
same matrix is not an automorphism (`not_pres_z₂`).

Not on a route to the terminal. Nothing here is about fields, measures or their kernel; no open input is weakened.
For the split of `SectorProduct` to be literally the two-sheet split, the twist would have to act on the sectors as
the translation by a spinor acts on `E₈/D₈`, i.e. a map from the electric-flux sectors (`e ∈ ZMod 2`) to
`E₈/D₈` through some construction carrying the field to a point of `E₈`; no such map is in this project.
-/

set_option autoImplicit false

namespace YangMills.SheetBit

open Matrix YangMills.Centreless YangMills.Z2Gauge YangMills.TwoComponent YangMills.SectorProduct
open YangMills.E8Block YangMills.E8Names

/-! ## The Cayley–Dickson sign on the octonions -/

/-- The Cayley–Dickson sign `x + yℓ ↦ x − yℓ` of `𝕆 = ℍ ⊕ ℍℓ`, `ℍ = ⟨1, x1, x2, x3⟩`: the sign on `x4, …, x7`. -/
def csign {R : Type*} [CommRing R] (x : Oct R) : Oct R :=
  ⟨x.x0, x.x1, x.x2, x.x3, -x.x4, -x.x5, -x.x6, -x.x7⟩

/-- **The Cayley–Dickson sign is an automorphism of the octonion product of `E8Block`.** -/
theorem csign_mul {R : Type*} [CommRing R] (x y : Oct R) :
    csign (Oct.mul x y) = Oct.mul (csign x) (csign y) := by
  ext <;> simp only [csign, Oct.mul] <;> ring

/-- It is an involution. -/
theorem csign_csign {R : Type*} [CommRing R] (x : Oct R) : csign (csign x) = x := by
  ext <;> simp [csign]

/-- It fixes the quaternion line of `E8Block.ofQ4`. -/
theorem csign_ofQ4 (q : HalfBlock.Q4) : csign (ofQ4 q) = ofQ4 q := by
  ext <;> simp [csign, ofQ4]

/-- Its fixed points are exactly that quaternion line. -/
theorem csign_eq_self_iff (x : Oct ℂ) :
    csign x = x ↔ x.x4 = 0 ∧ x.x5 = 0 ∧ x.x6 = 0 ∧ x.x7 = 0 := by
  constructor
  · intro h
    have h4 := congrArg Oct.x4 h
    have h5 := congrArg Oct.x5 h
    have h6 := congrArg Oct.x6 h
    have h7 := congrArg Oct.x7 h
    simp only [csign] at h4 h5 h6 h7
    refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination (-1 / 2 : ℂ) * h4
    · linear_combination (-1 / 2 : ℂ) * h5
    · linear_combination (-1 / 2 : ℂ) * h6
    · linear_combination (-1 / 2 : ℂ) * h7
  · rintro ⟨h4, h5, h6, h7⟩
    ext <;> simp [csign, h4, h5, h6, h7]

/-- The unit `x_k` of the octonions (`x0` the real unit). -/
def unit (k : Fin 8) : Oct ℤ :=
  ⟨if k.val = 0 then 1 else 0, if k.val = 1 then 1 else 0, if k.val = 2 then 1 else 0, if k.val = 3 then 1 else 0,
    if k.val = 4 then 1 else 0, if k.val = 5 then 1 else 0, if k.val = 6 then 1 else 0, if k.val = 7 then 1 else 0⟩

/-- The eight coordinates of an octonion, in the order of the appendix's axes. -/
def toL {R : Type*} (x : Oct R) : List R := [x.x0, x.x1, x.x2, x.x3, x.x4, x.x5, x.x6, x.x7]

/-- **The Fano plane of `E8Block.Oct.mul` is the thesis's**: for every line `[a, b, c]` of `thesisFano`, the product
of the units `x_{a+1}` and `x_{b+1}` is `± x_{c+1}`. -/
theorem oct_lines : ∀ t ∈ thesisFano,
    toL (Oct.mul (unit (t.getD 0 0).succ) (unit (t.getD 1 0).succ)) = toL (unit (t.getD 2 0).succ) ∨
      toL (Oct.mul (unit (t.getD 0 0).succ) (unit (t.getD 1 0).succ))
        = (toL (unit (t.getD 2 0).succ)).map (fun z => -z) := by
  decide +kernel

/-- The first line of the thesis's Fano plane is `[0, 1, 2]`, the units `x1, x2, x3` of `ofQ4`. -/
theorem thesisFano_head : thesisFano.getD 0 [] = [0, 1, 2] := by decide

/-! ## The gauge generator on the octonions -/

/-- The imaginary octonion of a vector of `ℂ⁷`: the coordinate `k` of `U(7)` is the unit `x_{k+1}`; `a` is the
real part. -/
def imOct (a : ℂ) (v : Fin (6 + 1) → ℂ) : Oct ℂ := ⟨a, v 0, v 1, v 2, v 3, v 4, v 5, v 6⟩

/-- The imaginary part of an octonion, as a vector of `ℂ⁷`. -/
def imPart (x : Oct ℂ) : Fin (6 + 1) → ℂ := ![x.x1, x.x2, x.x3, x.x4, x.x5, x.x6, x.x7]

/-- A `7 × 7` matrix acting on the octonions: on the imaginary part, fixing the real unit. -/
def act (M : M7) (x : Oct ℂ) : Oct ℂ := imOct x.x0 (M *ᵥ imPart x)

/-- The matrix of `SectorProduct.z₂ = Phi (1, −1)` is the sign block. -/
theorem z₂_mat : mat₂ z₂ = Dm negEl := by
  rw [z₂, Phi_mat]
  show (1 : M7) * Dm negEl = Dm negEl
  exact one_mul _

/-- The sign block at `−1` is `diag(1₃, −1₄)`. -/
theorem Dm_negEl : Dm negEl = Matrix.diagonal fun k : Fin (6 + 1) => if 3 ≤ k.val then (-1 : ℂ) else 1 := by
  ext i j
  simp only [Dm, E, chi_neg, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.diagonal_apply,
    smul_eq_mul]
  by_cases hij : i = j
  · subst hij; split_ifs <;> norm_num
  · simp [hij]

/-- **The generator of `gauge₂`'s `ℤ/2`, acting on `Im 𝕆`, is the Cayley–Dickson sign.** -/
theorem act_z₂ (x : Oct ℂ) : act (mat₂ z₂) x = csign x := by
  rw [z₂_mat, Dm_negEl]
  ext <;> simp [act, imOct, imPart, csign, Matrix.mulVec_diagonal]

/-- **It is an automorphism of the octonions.** -/
theorem act_z₂_mul (x y : Oct ℂ) :
    act (mat₂ z₂) (Oct.mul x y) = Oct.mul (act (mat₂ z₂) x) (act (mat₂ z₂) y) := by
  simp only [act_z₂]
  exact csign_mul x y

/-- It fixes exactly the quaternion line `⟨1, x1, x2, x3⟩`, the coordinates of the `SO(3)` block. -/
theorem act_z₂_fixed_iff (x : Oct ℂ) :
    act (mat₂ z₂) x = x ↔ x.x4 = 0 ∧ x.x5 = 0 ∧ x.x6 = 0 ∧ x.x7 = 0 := by
  rw [act_z₂]
  exact csign_eq_self_iff x

/-- `z₂` is in the component of `gauge₂` that is not the identity's: `M E = −E`. -/
theorem z₂_component : mat₂ z₂ * E = -E := by
  rw [z₂_mat, Dm_E, chi_neg, neg_one_smul]

/-! ## The codeword of the sign block -/

/-- The four coordinates of the sign block, `3, 4, 5, 6`, as a word of seven digits (`E8Names.pointWord`). -/
def genWord7 : ℕ := pointWord [3, 4, 5, 6]

lemma three_le_iff_bit : ∀ k : Fin (6 + 1), 3 ≤ k.val ↔ genWord7.testBit k.val = true := by decide

/-- **`TwoComponent`'s projection `E` is the diagonal of the digits of the word `genWord7`.** -/
theorem E_eq_word : E = Matrix.diagonal fun k : Fin (6 + 1) => if genWord7.testBit k.val then (1 : ℂ) else 0 := by
  unfold E
  congr 1
  funext k
  by_cases h : 3 ≤ k.val
  · rw [if_pos h, if_pos ((three_le_iff_bit k).mp h)]
  · rw [if_neg h, if_neg (fun h' => h ((three_le_iff_bit k).mpr h'))]

/-- It is the complement of the line `[0, 1, 2]`. -/
theorem genWord7_compl : genWord7 = 127 ^^^ pointWord (thesisFano.getD 0 []) := by decide

/-- It is in the kernel of the incidence matrix (the simplex code `1 + 7z⁴`). -/
theorem genWord7_kernel : genWord7 ∈ incidenceKernel thesisFano := by decide +kernel

/-- It is a word of the thesis's `[7, 4, 3]` code. -/
theorem genWord7_code : genWord7 ∈ thesisCode := by decide +kernel

/-- Its weight is four: the `4` of the coupling `4β/7` (`TwoComponent.trace_E`). -/
theorem genWord7_weight : popcount genWord7 = 4 := by decide

/-- **With its parity digit it is the word `15 = 00001111` of the appendix.** -/
theorem extend_genWord7 : extendParity genWord7 = 15 := by decide

/-- `15` is a word of the appendix's `[8, 4, 4]` Hamming code. -/
theorem fifteen_hamming : 15 ∈ hammingWords := by decide +kernel

/-- Its parity digit (the axis `0`, the leftmost of eight) is `0`. -/
theorem fifteen_parity : (15 : ℕ).testBit 7 = false := by decide

/-! ## On the roots of `E₈` -/

/-- The sign of the axes from `i` on where the word `w` has a digit one (the axis `i` is the digit `7 − i`). -/
def flipAux (w : ℕ) : ℕ → List ℤ → List ℤ
  | _, [] => []
  | i, x :: t => (if w.testBit (7 - i) then -x else x) :: flipAux w (i + 1) t

/-- The sign of the axes where `w` has a digit one. -/
def flip (w : ℕ) (v : List ℤ) : List ℤ := flipAux w 0 v

/-- **The Cayley–Dickson sign read on the eight axes is the sign change by the word `15`.** -/
theorem toL_csign (x : Oct ℤ) : toL (csign x) = flip 15 (toL x) := by
  have b7 : Nat.testBit 15 7 = false := by decide
  have b6 : Nat.testBit 15 6 = false := by decide
  have b5 : Nat.testBit 15 5 = false := by decide
  have b4 : Nat.testBit 15 4 = false := by decide
  have b3 : Nat.testBit 15 3 = true := by decide
  have b2 : Nat.testBit 15 2 = true := by decide
  have b1 : Nat.testBit 15 1 = true := by decide
  have b0 : Nat.testBit 15 0 = true := by decide
  simp [toL, csign, flip, flipAux, b7, b6, b5, b4, b3, b2, b1, b0]

/-- **The sign change by `15` sends every root of the appendix to a root.** It is an involution, so it permutes the
240. -/
theorem flip15_root : ∀ r ∈ rows, isRoot r = true → (rows.map Row.v).contains (flip 15 r.v) = true := by
  decide +kernel

/-- It keeps both sheets: `D₈` and the half-integer roots. -/
theorem flip15_sheets : ∀ r ∈ rows, isD8 (flip 15 r.v) = isD8 r.v ∧ isHalf (flip 15 r.v) = isHalf r.v := by
  decide +kernel

/-- On the spinor sheet it adds `15` to the sign word. -/
theorem flip15_signWord : ∀ r ∈ rows, isHalf r.v = true → signWord (flip 15 r.v) = signWord r.v ^^^ 15 := by
  decide +kernel

/-- It carries the sixteen `Hamming` rows to half-integer roots whose sign word is in the code, i.e. to `Hamming`
rows (`E8Names.hamming_half`). -/
theorem flip15_hamming : ∀ r ∈ rows, has r .Hamming = true →
    isHalf (flip 15 r.v) = true ∧ hammingWords.contains (signWord (flip 15 r.v)) = true := by
  decide +kernel

/-! ## The sheet bit -/

/-- The sheet bit of a doubled vector: its entry on the axis `0` is odd. -/
def sheetBit (v : List ℤ) : Bool := v.headD 0 % 2 != 0

/-- **On a root it is the sheet**: `1` on `D₈ + spinor`, `0` on `D₈`. -/
theorem sheetBit_root : ∀ r ∈ rows, isRoot r = true → sheetBit r.v = isHalf r.v := by decide +kernel

/-- **No sign change of axes moves the sheet bit**, whatever the word. -/
theorem sheetBit_flip (w : ℕ) (v : List ℤ) : sheetBit (flip w v) = sheetBit v := by
  cases v with
  | nil => rfl
  | cons x t =>
    simp only [flip, flipAux, sheetBit, List.headD_cons]
    split_ifs
    · rw [Int.neg_emod_two]
    · rfl

/-- The sign of the parity axis alone does not preserve `E₈`. -/
theorem flip128_not_root : rows.any (fun r => isRoot r && !(rows.map Row.v).contains (flip 128 r.v)) = true := by
  decide +kernel

/-! ## Under the other octonion of the project -/

lemma phi_single (a b c : Fin (6 + 1)) :
    G2Group.phi (Pi.single a 1) (Pi.single b 1) (Pi.single c 1) = (G2Group.epsZ a b c : ℂ) := by
  simp [G2Group.phi, Pi.single_apply]

/-- **Under `G2Group.phi` the sign block is not an automorphism**: the line `{0, 1, 3}` of `G2Group` meets the sign
block in one point. -/
theorem not_pres_z₂ : ¬ G2Group.Pres (mat₂ z₂) := by
  intro h
  have h1 := h (Pi.single 0 1) (Pi.single 1 1) (Pi.single 3 1)
  rw [z₂_mat, Dm_negEl] at h1
  have e0 : (Matrix.diagonal fun k : Fin (6 + 1) => if 3 ≤ k.val then (-1 : ℂ) else 1) *ᵥ Pi.single 0 1
      = Pi.single 0 1 := by
    funext i; fin_cases i <;> simp [Matrix.mulVec_diagonal]
  have e1 : (Matrix.diagonal fun k : Fin (6 + 1) => if 3 ≤ k.val then (-1 : ℂ) else 1) *ᵥ Pi.single 1 1
      = Pi.single 1 1 := by
    funext i; fin_cases i <;> simp [Matrix.mulVec_diagonal]
  have e3 : (Matrix.diagonal fun k : Fin (6 + 1) => if 3 ≤ k.val then (-1 : ℂ) else 1) *ᵥ Pi.single 3 1
      = -Pi.single 3 1 := by
    funext i; fin_cases i <;> simp [Matrix.mulVec_diagonal]
  rw [e0, e1, e3] at h1
  have hneg : G2Group.phi (Pi.single 0 1) (Pi.single 1 1) (-Pi.single 3 1)
      = -G2Group.phi (Pi.single 0 1) (Pi.single 1 1) (Pi.single 3 1) := by
    simp only [G2Group.phi, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
  rw [hneg, phi_single] at h1
  have he : G2Group.epsZ 0 1 3 = 1 := by decide
  rw [he] at h1
  norm_num at h1

/-! ## Assembled -/

/-- **The twist of `SectorProduct` is a codeword sign of `E₈`.** The element `z₂` by which `SectorProduct` twists
its sectors acts on the octonions of `E8Block` as the Cayley–Dickson sign, an automorphism; it is the component of
`gauge₂` off the identity; its sign block `E` is the word `genWord7`, which with its parity digit is the word `15`
of the appendix's Hamming code; and on the appendix's `E₈` the sign change by `15` sends roots to roots and keeps
the sheet bit. -/
theorem sectorTwist_codewordSign :
    (∀ x : Oct ℂ, act (mat₂ z₂) x = csign x) ∧
    (∀ x y : Oct ℂ, act (mat₂ z₂) (Oct.mul x y) = Oct.mul (act (mat₂ z₂) x) (act (mat₂ z₂) y)) ∧
    mat₂ z₂ * E = -E ∧
    E = Matrix.diagonal (fun k : Fin (6 + 1) => if genWord7.testBit k.val then (1 : ℂ) else 0) ∧
    extendParity genWord7 = 15 ∧ 15 ∈ hammingWords ∧
    (∀ x : Oct ℤ, toL (csign x) = flip 15 (toL x)) ∧
    (∀ r ∈ rows, isRoot r = true →
      (rows.map Row.v).contains (flip 15 r.v) = true ∧ sheetBit (flip 15 r.v) = sheetBit r.v) :=
  ⟨act_z₂, act_z₂_mul, z₂_component, E_eq_word, extend_genWord7, fifteen_hamming, toL_csign,
    fun r hr hroot => ⟨flip15_root r hr hroot, sheetBit_flip 15 r.v⟩⟩

/-- **The twist of `SectorProduct` is not the sheet bit.** On every root the sheet bit is the sheet (`isHalf`), and
the sign change by the codeword of `z₂`, like every sign change of axes, leaves it unchanged; the parity digit of
that codeword is `0`. -/
theorem sectorTwist_not_sheet :
    (∀ r ∈ rows, isRoot r = true → sheetBit r.v = isHalf r.v) ∧
    (∀ r ∈ rows, isHalf (flip (extendParity genWord7) r.v) = isHalf r.v) ∧
    (∀ (w : ℕ) (v : List ℤ), sheetBit (flip w v) = sheetBit v) ∧
    (extendParity genWord7).testBit 7 = false := by
  refine ⟨sheetBit_root, ?_, sheetBit_flip, ?_⟩
  · rw [extend_genWord7]; exact fun r hr => (flip15_sheets r hr).2
  · rw [extend_genWord7]; exact fifteen_parity

end YangMills.SheetBit
