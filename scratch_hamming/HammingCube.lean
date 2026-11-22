import YMGap.E8Names

/-! The chessboard's 48 copies are automorphisms of the paper's Hamming code (scratch, 2026-11-21). -/

namespace YangMills.HammingCube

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

end YangMills.HammingCube

#print axioms YangMills.HammingCube.cube_preserves_hamming
