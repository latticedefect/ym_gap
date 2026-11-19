import Mathlib
import YMGap.GolayCode

namespace YangMills.GolayCode

/-- The message numbered `n`: its letter `i` is bit `i` of `n`. -/
def msgOfNat (n : ℕ) : Msg := fun i => if n / 2 ^ i.1 % 2 = 1 then 1 else 0

/-- `1` when the message `n` encodes to a word of weight `8`, else `0`. -/
def ind8 (n : ℕ) : ℕ := if weight (encode (msgOfNat n)) = 8 then 1 else 0

/-- The number of `n ∈ [s, s + k)` whose message encodes to a word of weight `8`, by recursion on `k`. -/
def countFrom (s : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => countFrom s k + ind8 (s + k)

/-! ### The sixteen chunks, by the kernel -/

axiom chunk0 : countFrom 0 256 = 130
axiom chunk1 : countFrom 256 256 = 80
axiom chunk2 : countFrom 512 256 = 80
axiom chunk3 : countFrom 768 256 = 40
axiom chunk4 : countFrom 1024 256 = 80
axiom chunk5 : countFrom 1280 256 = 40
axiom chunk6 : countFrom 1536 256 = 40
axiom chunk7 : countFrom 1792 256 = 16
axiom chunk8 : countFrom 2048 256 = 80
axiom chunk9 : countFrom 2304 256 = 40
axiom chunk10 : countFrom 2560 256 = 40
axiom chunk11 : countFrom 2816 256 = 16
axiom chunk12 : countFrom 3072 256 = 40
axiom chunk13 : countFrom 3328 256 = 16
axiom chunk14 : countFrom 3584 256 = 16
axiom chunk15 : countFrom 3840 256 = 5

theorem countFrom_add (s a b : ℕ) : countFrom s (a + b) = countFrom s a + countFrom (s + a) b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    show countFrom s (a + b) + ind8 (s + (a + b)) = countFrom s a + (countFrom (s + a) b + ind8 (s + a + b))
    rw [ih, Nat.add_assoc s a b, Nat.add_assoc]

theorem countFrom_mul (s n : ℕ) :
    countFrom s (256 * n) = ∑ j ∈ Finset.range n, countFrom (s + 256 * j) 256 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, show 256 * (n + 1) = 256 * n + 256 by ring, countFrom_add]

/-- **The count**: `759` of the `2¹²` messages encode to a word of weight `8`. -/
theorem count_total : countFrom 0 4096 = 759 := by
  have h := countFrom_mul 0 16
  rw [show 256 * 16 = 4096 from rfl] at h
  rw [h]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero]
  norm_num only
  rw [chunk0, chunk1, chunk2, chunk3, chunk4, chunk5, chunk6, chunk7, chunk8, chunk9, chunk10, chunk11, chunk12, chunk13, chunk14, chunk15]

/-- The count as the size of a `Finset` of `range N`. -/
theorem countFrom_eq_card (N : ℕ) :
    countFrom 0 N = ((Finset.range N).filter (fun n => weight (encode (msgOfNat n)) = 8)).card := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    show countFrom 0 N + ind8 (0 + N) = _
    rw [ih, Nat.zero_add]
    unfold ind8
    split_ifs with h
    · rw [Finset.card_insert_eq_ite]
      simp
    · rfl

/-- The messages numbered by `Fin 4096` (Mathlib's `finFunctionFinEquiv`). -/
def msgEquiv : Fin (2 ^ 12) ≃ Msg :=
  (finFunctionFinEquiv (m := 2) (n := 12)).symm

theorem msgOfNat_val (k : Fin (2 ^ 12)) : msgOfNat k = msgEquiv k := by
  funext i
  have hv : (((finFunctionFinEquiv (m := 2) (n := 12)).symm k i : Fin 2) : ℕ) = (k : ℕ) / 2 ^ (i : ℕ) % 2 :=
    finFunctionFinEquiv_symm_apply_val k i
  show (if (k : ℕ) / 2 ^ (i : ℕ) % 2 = 1 then (1 : ZMod 2) else 0) = (finFunctionFinEquiv (m := 2) (n := 12)).symm k i
  rcases Nat.mod_two_eq_zero_or_one ((k : ℕ) / 2 ^ (i : ℕ)) with h | h
  · have h0 : (finFunctionFinEquiv (m := 2) (n := 12)).symm k i = 0 := Fin.ext (by rw [hv, h]; rfl)
    rw [h0, h]
    rfl
  · have h1 : (finFunctionFinEquiv (m := 2) (n := 12)).symm k i = 1 := Fin.ext (by rw [hv, h]; rfl)
    rw [h1, h]
    rfl

/-- The count, over the messages. -/
theorem weight8_messages :
    (Finset.univ.filter (fun m : Msg => weight (encode m) = 8)).card = 759 := by
  rw [← count_total, show (4096 : ℕ) = 2 ^ 12 by norm_num, countFrom_eq_card, ← Nat.Iio_eq_range, ← Fin.map_valEmbedding_univ,
    Finset.filter_map, Finset.card_map]
  refine (Finset.card_equiv msgEquiv ?_).symm
  intro k
  simp [msgOfNat_val]


end YangMills.GolayCode
