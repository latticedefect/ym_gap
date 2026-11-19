import Mathlib
import YMGap.GolayCode

/-!
# The 759 octads of the Golay code (2026-11-18)

Tom, 2026-11-18: "prove the 759 octads in lean". `GolayCode` has the code `[24, 12, 8]` and its minimum distance; the
number of its words of weight `8` was a script receipt (`scratch_golay/weights.out`). Here it is a theorem of the kernel.

## How

The `2¹²` messages are numbered by `ℕ`: `msgOfNat n` has bit `i` of `n` as its letter `i`. `countFrom s k` counts the
`n ∈ [s, s + k)` whose message encodes to a word of weight `8`, by recursion on `k` (no `Finset` in the kernel's
computation). The sixteen chunks of `256` are counted by `decide +kernel` (`chunk0` … `chunk15`: `130, 80, 80, 40, 80,
40, 40, 16, 80, 40, 40, 16, 40, 16, 16, 5`) and taken off one at a time (`countFrom_step`, **`count_total`**:
`759`), the sum left nested so that the kernel only adds numerals. `countFrom_eq_card` turns the count
into the size of a `Finset` of `range 4096`; `Fin.valEmbedding` and Mathlib's `finFunctionFinEquiv` (`msgEquiv`,
`msgOfNat_val`) carry it to the messages (`weight8_messages`); `encode` is injective, so it is the number of weight-8
codewords (**`weight8Words_card`**); a binary word is determined by its support, so it is the number of octads
(**`octads_card`**).

## What is here

* `weight8Words C`, `support`, `octadsFromCode C`: as in rh-lean's `GolayDefs.lean` (the BS81 layer of the
  sphere-packing project), restated here.
* **`weight8Words_card`**: the concrete Golay code has exactly `759` words of weight `8`.
* **`support_injective`**, **`octads_card`**: they have `759` different supports, the octads.

## What is not here

That every five of the twenty-four points lie in exactly one octad (the Steiner system `S(5, 8, 24)`), and the other
weights (`2576` words of weight `12`, `759` of weight `16`: `scratch_golay/weights.out`, a script). rh-lean derives `759`
for every extended binary Golay code from the Steiner count (`GolayUniqueness/Weight8Count.lean`); here it is counted for
the one code. Not on a route.
-/

namespace YangMills.GolayCode

/-- The set of weight-`8` codewords in `C` (rh-lean `GolayDefs.weight8Words`). -/
def weight8Words (C : Code 24) : Set (BinWord 24) :=
  {w : BinWord 24 | w ∈ C ∧ weight w = 8}

/-- The support of a binary word: indices where the value is `1` (rh-lean `GolayDefs.support`). -/
def support {n : ℕ} (w : BinWord n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => w i = 1)

/-- The octads (supports of weight-`8` words) coming from `C` (rh-lean `GolayDefs.octadsFromCode`). -/
def octadsFromCode (C : Code 24) : Set (Finset (Fin 24)) :=
  {B | ∃ w : BinWord 24, w ∈ C ∧ weight w = 8 ∧ B = support w}

/-- The message numbered `n`: its letter `i` is bit `i` of `n`. -/
def msgOfNat (n : ℕ) : Msg := fun i => if n / 2 ^ i.1 % 2 = 1 then 1 else 0

/-- `1` when the message `n` encodes to a word of weight `8`, else `0`. -/
def ind8 (n : ℕ) : ℕ := if weight (encode (msgOfNat n)) = 8 then 1 else 0

/-- The number of `n ∈ [s, s + k)` whose message encodes to a word of weight `8`, by recursion on `k`. -/
def countFrom (s : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => countFrom s k + ind8 (s + k)

/-! ### The sixteen chunks, by the kernel -/

theorem chunk0 : countFrom 0 256 = 130 := by decide +kernel
theorem chunk1 : countFrom 256 256 = 80 := by decide +kernel
theorem chunk2 : countFrom 512 256 = 80 := by decide +kernel
theorem chunk3 : countFrom 768 256 = 40 := by decide +kernel
theorem chunk4 : countFrom 1024 256 = 80 := by decide +kernel
theorem chunk5 : countFrom 1280 256 = 40 := by decide +kernel
theorem chunk6 : countFrom 1536 256 = 40 := by decide +kernel
theorem chunk7 : countFrom 1792 256 = 16 := by decide +kernel
theorem chunk8 : countFrom 2048 256 = 80 := by decide +kernel
theorem chunk9 : countFrom 2304 256 = 40 := by decide +kernel
theorem chunk10 : countFrom 2560 256 = 40 := by decide +kernel
theorem chunk11 : countFrom 2816 256 = 16 := by decide +kernel
theorem chunk12 : countFrom 3072 256 = 40 := by decide +kernel
theorem chunk13 : countFrom 3328 256 = 16 := by decide +kernel
theorem chunk14 : countFrom 3584 256 = 16 := by decide +kernel
theorem chunk15 : countFrom 3840 256 = 5 := by decide +kernel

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

/-- One chunk off the front: `countFrom s (256 + k) = c + countFrom (s + 256) k` when the chunk at `s` counts `c`. -/
theorem countFrom_step (s k c : ℕ) (hc : countFrom s 256 = c) :
    countFrom s (256 + k) = c + countFrom (s + 256) k := by
  rw [countFrom_add, hc]

/-- **The count**: `759` of the `2¹²` messages encode to a word of weight `8`. The chunks are taken off one at a
time and the sum is left nested, so the kernel only ever adds numerals (comparing regrouped sums would make it
evaluate `countFrom` itself). -/
theorem count_total : countFrom 0 4096 = 759 := by
  rw [show (4096 : ℕ) = 256 + 3840 from rfl, countFrom_step 0 3840 130 chunk0]
  rw [show (3840 : ℕ) = 256 + 3584 from rfl, show (0 + 256 : ℕ) = 256 from rfl,
    countFrom_step 256 3584 80 chunk1]
  rw [show (3584 : ℕ) = 256 + 3328 from rfl, show (256 + 256 : ℕ) = 512 from rfl,
    countFrom_step 512 3328 80 chunk2]
  rw [show (3328 : ℕ) = 256 + 3072 from rfl, show (512 + 256 : ℕ) = 768 from rfl,
    countFrom_step 768 3072 40 chunk3]
  rw [show (3072 : ℕ) = 256 + 2816 from rfl, show (768 + 256 : ℕ) = 1024 from rfl,
    countFrom_step 1024 2816 80 chunk4]
  rw [show (2816 : ℕ) = 256 + 2560 from rfl, show (1024 + 256 : ℕ) = 1280 from rfl,
    countFrom_step 1280 2560 40 chunk5]
  rw [show (2560 : ℕ) = 256 + 2304 from rfl, show (1280 + 256 : ℕ) = 1536 from rfl,
    countFrom_step 1536 2304 40 chunk6]
  rw [show (2304 : ℕ) = 256 + 2048 from rfl, show (1536 + 256 : ℕ) = 1792 from rfl,
    countFrom_step 1792 2048 16 chunk7]
  rw [show (2048 : ℕ) = 256 + 1792 from rfl, show (1792 + 256 : ℕ) = 2048 from rfl,
    countFrom_step 2048 1792 80 chunk8]
  rw [show (1792 : ℕ) = 256 + 1536 from rfl, show (2048 + 256 : ℕ) = 2304 from rfl,
    countFrom_step 2304 1536 40 chunk9]
  rw [show (1536 : ℕ) = 256 + 1280 from rfl, show (2304 + 256 : ℕ) = 2560 from rfl,
    countFrom_step 2560 1280 40 chunk10]
  rw [show (1280 : ℕ) = 256 + 1024 from rfl, show (2560 + 256 : ℕ) = 2816 from rfl,
    countFrom_step 2816 1024 16 chunk11]
  rw [show (1024 : ℕ) = 256 + 768 from rfl, show (2816 + 256 : ℕ) = 3072 from rfl,
    countFrom_step 3072 768 40 chunk12]
  rw [show (768 : ℕ) = 256 + 512 from rfl, show (3072 + 256 : ℕ) = 3328 from rfl,
    countFrom_step 3328 512 16 chunk13]
  rw [show (512 : ℕ) = 256 + 256 from rfl, show (3328 + 256 : ℕ) = 3584 from rfl,
    countFrom_step 3584 256 16 chunk14]
  rw [show (3584 + 256 : ℕ) = 3840 from rfl, chunk15]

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

theorem weight8Words_eq :
    weight8Words extendedBinaryGolayConcrete = encode '' {m : Msg | weight (encode m) = 8} := by
  ext w
  constructor
  · rintro ⟨⟨m, rfl⟩, hw⟩
    exact ⟨m, hw, rfl⟩
  · rintro ⟨m, hm, rfl⟩
    exact ⟨⟨m, rfl⟩, hm⟩

/-- **The concrete Golay code has exactly `759` words of weight `8`.** -/
theorem weight8Words_card : Set.ncard (weight8Words extendedBinaryGolayConcrete) = 759 := by
  rw [weight8Words_eq, Set.ncard_image_of_injective _ encode_injective, ← weight8_messages,
    ← Set.ncard_coe_finset]
  congr 1
  ext m
  simp

/-- A binary word is determined by its support. -/
theorem support_injective {n : ℕ} : Function.Injective (support (n := n)) := by
  intro w v h
  funext i
  have hi : w i = 1 ↔ v i = 1 := by
    have := congrArg (fun s : Finset (Fin n) => i ∈ s) h
    simpa [support] using this
  rcases GolayBounds.zmod2_eq_zero_or_eq_one (w i) with h1 | h1 <;>
    rcases GolayBounds.zmod2_eq_zero_or_eq_one (v i) with h2 | h2 <;> simp_all

theorem octads_eq :
    octadsFromCode extendedBinaryGolayConcrete = support '' weight8Words extendedBinaryGolayConcrete := by
  ext B
  constructor
  · rintro ⟨w, hw, h8, rfl⟩
    exact ⟨w, ⟨hw, h8⟩, rfl⟩
  · rintro ⟨w, ⟨hw, h8⟩, rfl⟩
    exact ⟨w, hw, h8, rfl⟩

/-- **The 759 octads**: the weight-8 words of the concrete Golay code have `759` different supports. -/
theorem octads_card : Set.ncard (octadsFromCode extendedBinaryGolayConcrete) = 759 := by
  rw [octads_eq, Set.ncard_image_of_injective _ support_injective, weight8Words_card]

end YangMills.GolayCode
