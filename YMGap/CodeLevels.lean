import YMGap.E8Names
import YMGap.CellCode
import YM.RG.History

/-!
# The paper's code against their sectors, their cube and their levels (2026-11-21)

## Where this comes from

Tom, 2026-11-21: "what happened to all the codes from the apepr you suppsoed extraced from e8 and pascals triangles",
"why are you using them"; "so we just tried the chessboard code to the e8 code"; "we know the invariants if e8 and its
folds hold up", "Prove it". What was already here, found after the first two parts were written (and so partly
restated by them): `CellCode` (`hamming_eq_cell`: the Hamming code of `E8Names` is the plaquette-even fields of the
doubling cell; `plaqEven_iff_affine`: those are the affine functions, `RM(1, m)`), `CubeA1gCount` (a code's minimum
distance is the exponent of the A₁g rung, `A1gHammingAt`), `LetterBits` (plaquette letters as vectors of the even
code).

## What is here

* **The characters** (`HammingSectors`). `dot`, `charWord`; **`hamming_eq_characters`**: the sixteen words of
  `E8Names.hammingWords` are exactly the sign words of the eight characters `e ↦ (−1)^{r·e}` of `(ℤ/2)³` and their
  complements (the same fact as `CellCode.hamming_eq_cell` read through `plaqEven_iff_affine`); **`twist_splits_four`**:
  a nontrivial character splits the eight sectors four against four. On the three time sheets of `JointFlux` the
  sectors are `e ∈ (ℤ/2)³` and a twisted trace is `Σ_e (−1)^{r·e} F_e`, the sectors weighted by a code word.
* **The cube** (`HammingCube`). `act σ b` (`x ↦ σx + b` on the vertices of `{0,1}³`), `cubeSyms` (48);
  **`cube_preserves_hamming`**: every symmetry of the cube is an automorphism of the paper's code;
  `cube_acts_faithfully`.
* **Their levels** (`LevelCode`). **`act_two`**, **`affine_two`**: on the doubling cell (`ZMod 2` coordinates, where
  `−x = x`) their signed action is a permutation of the axes, so their `affine s b` is `x ↦ (x ∘ σ⁻¹) + b`;
  **`plaqEven_affine`**: every lattice symmetry of theirs maps the cell's code into itself; **`level_moves`**: at every
  level `m ≤ N` of every selected history their activities are carried by every lattice symmetry
  (`Selected.represents` → `Conv.good` → `Lawful.labels` → `Valid.moves`); **`code_kept_every_level`**: the two
  together.

## What is not here

A rate. The invariance says which states mix at every level, not how fast the excited ones decay; the rate of the
cube-invariant sector (`CubeSkeleton.A1gRungAt`) is open. The analytic form of `hamming_eq_characters` on the twisted
traces of `JointFlux` (the Fourier identity on three sheets) is not written.
-/

set_option autoImplicit false

namespace YangMills.CodeLevels

open YM YM.Lattice YangMills.CellCode

/-! ## The characters -/

/-- `r · i` over `𝔽₂` for `r, i ∈ {0, …, 7}` read as three bits: the character of the twist `r` at the sector `i`. -/
def dot (r i : Fin 8) : Bool :=
  xor (xor (r.val.testBit 0 && i.val.testBit 0) (r.val.testBit 1 && i.val.testBit 1))
    (r.val.testBit 2 && i.val.testBit 2)

/-- The sign word of the character `r`, shifted by `c`: bit `i` (position `i` from the left) is `c + r · i`. -/
def charWord (r : Fin 8) (c : Bool) : ℕ :=
  ((List.finRange 8).map fun i => if xor c (dot r i) then 2 ^ (7 - i.val) else 0).sum

/-- **The paper's Hamming code is the character table of `(ℤ/2)³`**: its sixteen words are exactly the sign words of
the eight characters `e ↦ (−1)^{r·e}` of the eight sectors and their complements. -/
theorem hamming_eq_characters :
    (∀ w ∈ E8Names.hammingWords, ∃ r : Fin 8, ∃ c : Bool, charWord r c = w) ∧
    (∀ r : Fin 8, ∀ c : Bool, charWord r c ∈ E8Names.hammingWords) := by
  decide +kernel

/-- **Every nontrivial twist splits the eight sectors four against four**: the word of a character `r ≠ 0` has weight
four (the code's minimum distance), its support the four sectors `e` with `r · e = 1`. -/
theorem twist_splits_four : ∀ r : Fin 8, r ≠ 0 → ((List.finRange 8).filter fun i => dot r i).length = 4 := by
  decide

/-! ## The cube -/

/-- Bit `k` of a position `i ∈ {0, …, 7}`: its `k`-th coordinate as a vertex of the cube `{0,1}³`. -/
def bit (i : Fin 8) (k : Fin 3) : Bool := i.val.testBit k.val

/-- The vertex with coordinates `x`. -/
def ofBits (x : Fin 3 → Bool) : Fin 8 :=
  ⟨(if x 0 then 1 else 0) + (if x 1 then 2 else 0) + (if x 2 then 4 else 0), by
    split_ifs <;> omega⟩

/-- The six permutations of the three axes, as maps `Fin 3 → Fin 3`. -/
def perms : List (Fin 3 → Fin 3) := [![0, 1, 2], ![0, 2, 1], ![1, 0, 2], ![1, 2, 0], ![2, 0, 1], ![2, 1, 0]]

/-- A symmetry of the cube: permute the axes by `σ`, then flip the axes set in `b` (`x ↦ σx + b` on `𝔽₂³`). -/
def act (σ : Fin 3 → Fin 3) (b : Fin 8) (i : Fin 8) : Fin 8 :=
  ofBits fun k => xor (bit i (σ k)) (bit b k)

/-- The image of an 8-bit word (position `i` is the bit of weight `2^(7−i)`) under a permutation of the positions. -/
def permWord (f : Fin 8 → Fin 8) (w : ℕ) : ℕ :=
  ((List.finRange 8).map fun i => if w.testBit (7 - i.val) then 2 ^ (7 - (f i).val) else 0).sum

/-- All 48 symmetries of the cube, as pairs `(σ, b)`. -/
def cubeSyms : List ((Fin 3 → Fin 3) × Fin 8) :=
  perms.flatMap fun σ => (List.finRange 8).map fun b => (σ, b)

theorem cubeSyms_length : cubeSyms.length = 48 := by decide

/-- **Every symmetry of the cube is an automorphism of the paper's Hamming code**: on the eight positions read as
the vertices of `{0,1}³`, each of the 48 maps `x ↦ σx + b` sends every word of `E8Names.hammingWords` to a word of
it. -/
theorem cube_preserves_hamming :
    ∀ s ∈ cubeSyms, ∀ w ∈ E8Names.hammingWords, permWord (act s.1 s.2) w ∈ E8Names.hammingWords := by
  decide +kernel

/-- The 48 symmetries act on the eight positions as 48 different permutations. -/
theorem cube_acts_faithfully :
    (cubeSyms.map fun s => (List.finRange 8).map (act s.1 s.2)).Nodup := by
  decide +kernel

/-! ## Their levels -/


/-- On the doubling cell (`ZMod 2` coordinates) their signed action is a pure permutation of the axes: `−x = x`. -/
theorem act_two (s : Signed) (x : Four (ZMod 2)) : s.act x = fun i => x (s.perm.symm i) := by
  funext i
  unfold Signed.act
  split_ifs
  · exact ZMod.neg_eq_self_mod_two _
  · rfl

/-- So their `affine s b` on the cell is `x ↦ (x ∘ σ⁻¹) + b`, an affine map of `𝔽₂⁴`. -/
theorem affine_two (s : Signed) (b x : Four (ZMod 2)) :
    affine s b x = (fun i => x (s.perm.symm i)) + b := by
  unfold affine
  rw [act_two]

/-- **Every lattice symmetry of theirs maps the cell's code into itself**: if `f` is plaquette-even on the cell `2⁴`
(the first-order Reed–Muller code, the Hamming code on three of its axes, `CellCode.hamming_eq_cell`), so is
`f ∘ affine s b`, for every signed permutation `s` and every translation `b`. -/
theorem plaqEven_affine (s : Signed) (b : Four (ZMod 2)) (f : Four (ZMod 2) → ZMod 2) (hf : PlaqEven f) :
    PlaqEven (fun x => f (affine s b x)) := by
  rw [plaqEven_iff_affine] at hf ⊢
  obtain ⟨c, ℓ, hcl⟩ := hf
  refine ⟨c + ∑ i, ℓ i * b i, fun j => ℓ (s.perm j), fun x => ?_⟩
  show f (affine s b x) = c + ∑ i, ℓ i * b i + ∑ i, ℓ (s.perm i) * x i
  rw [affine_two, hcl]
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  have hre : ∑ i, ℓ i * x (s.perm.symm i) = ∑ j, ℓ (s.perm j) * x j :=
    (Equiv.sum_comp s.perm (fun i => ℓ i * x (s.perm.symm i))).symm.trans (by simp)
  rw [hre]
  ring

/-- **At every level of every selected history their activities are carried by every lattice symmetry**:
`History.Selected.represents` gives `Conv`, its `good` field is `Lawful`, whose `labels` are `Valid`, whose `moves`
field is this. -/
theorem level_moves {G : Gauge} {A : YM.RG.History G} (h : A.Selected) (N p m : ℕ) (hm : m ≤ N) :
    ∀ s b, Nonempty ((A.rep N p m).activities.Moves s b) :=
  (h.represents N p m hm).good.labels.moves

/-- **Their renormalisation group keeps the cell's code at every level**: at every level `m ≤ N` of every selected
history, every signed permutation `s` and translation `b` carries the level's activities (`level_moves`), and on the
doubling cell the same `affine s b` maps the code into itself (`plaqEven_affine`). -/
theorem code_kept_every_level {G : Gauge} {A : YM.RG.History G} (h : A.Selected) (N p m : ℕ) (hm : m ≤ N) :
    (∀ s b, Nonempty ((A.rep N p m).activities.Moves s b)) ∧
      ∀ (s : Signed) (b : Four (ZMod 2)) (f : Four (ZMod 2) → ZMod 2), PlaqEven f →
        PlaqEven (fun x => f (affine s b x)) :=
  ⟨level_moves h N p m hm, plaqEven_affine⟩

end YangMills.CodeLevels
