import YMGap.E8Names

/-! The paper's Hamming code is the character table of the three ℤ/2 flux sheets (scratch, 2026-11-21). -/

namespace YangMills.HammingSectors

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

end YangMills.HammingSectors

#print axioms YangMills.HammingSectors.hamming_eq_characters
