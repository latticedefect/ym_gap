import YMGap.CubeA1gFull
import YMGap.E8Names

/-!
# The count gives the rate: a code's minimum distance is the exponent of the A₁g rung (2026-11-20)

## Where this comes from

Tom, 2026-11-20, on the open step `CubeSkeleton.a1gRung_connected : A1gRungAt C o`: "you do it"; "even, odd counting
the golay, hamming code did you look or think abotut coinflips"; "we have the code words and leter here". Earlier the
same day: "its just pure phi^-4", "might not just be phi-4 it coul dbe phi^-n … depending on the compression", "the code
compresses". And 2026-11-17 (`PLAN.md`, "The even and the odd trace: sign, count, magnitude"): "it will be even odd
trace and some weight count sign magnitude that ensures it's positive".

What the record has. The sign and the count are theorems (`EvenOddTrace`: `Z(N)² = E + O`, `Z(2N) = E − O`, the odd
trace nonnegative, the pair of vacua in the even part only; on the cube-fixed block `CubeA1gBraid.OA`, `tickA`). The
magnitude is the open input, in every form: pointwise it holds with the whole-slice Doeblin constant
(`CubeA1gPointwise.rung_pointwise`), whose rate tends to zero with the volume. The code words and the letters are
here: `LetterBits` (`plaquette_letter`, `word_mul`: a product of plaquette letters carries the sum of their planes'
vectors, in the even code; a mirror acts on it by that vector's character, a coin), `CellCode` (`hamming_eq_cell`:
the Hamming code `[8, 4, 4]` is the plaquette-even fields of the doubling cell `2³`), `E8Names.hamming_code`,
`GolayCode` (`[24, 12, 8]`), `GolayOctads` (759).

## The statement

A weight enumerator in the golden variable: counts `c k ∈ ℕ` of words of weight `k`, one word of weight `0`, and

`ZA(N) = λᴺ · Σ_k c_k · (φ^{−a})^{k N}` for every period `N`.

Read: each state of the cube-fixed block is a word; its weight is its energy in rungs, one rung `φ^{−a}` per time
step, that is one rung per unit of physical time; winding `N` times raises the variable to the power `N` (the coin
remembers, `χ(pᵏ) = χ(p)ᵏ`); the swap of two copies reads the same enumerator at the squared variable
(`E − O = ZA(2N)`, `E + O = ZA(N)²`).

**Then the rung holds, and its exponent is the minimum distance of the code**: if no word has weight strictly
between `0` and `d`, the inequality of `A1gRungAt` holds at every rate `m < d`, at all large periods
(`rung_of_enumerator`, `rungs_below_of_enumerator`, `a1gRungAt_of_enumerator`). **No rate is assumed and the number of
words is free**: the hypothesis fixes the unit and asks the weights to be whole numbers; the count `Σ c_k` only moves
the period at which the inequality starts (`N ≳ log(6 Σ c_k)/((d − m) a log φ)`), which is why the period is free in
`A1gRungAt`. Coins with no code (`coin_enumerator`, `(1 + y)^m`) have distance one; the Hamming code of `E8Names`,
`1 + 14 y⁴ + y⁸`, distance four (`hammingEnum`, `hamming_distance`, `rungs_below_four_of_hamming`); the Golay code
distance eight (`GolayCode`; not instantiated here, its full weight count is a script in the record, `759` a theorem).

**The exponent is not a fixed number, and it is not `φ⁻⁴`** (Tom, 2026-11-20 and 21: "might not just be phi-4 it
coul dbe phi^-n … depending on the compression"; "its not … pH^4"). It is `φ⁻ⁿ` with `n` the distance of whichever
count applies, in the unit in which that count weighs a word; the theorems here are stated for every distance `d` and
every unit. Which count and which unit hold for their kernel is not settled in this file.

## The form with an inequality

`DominatedAt`: `λᴺ ≤ ZA(N) ≤ λᴺ (1 + K · φ^{−d a N})` for every period, with any `K ≥ 0`. It gives the rung at every
rate below `d` (`rung_of_dominated`, on real numbers `rung_of_excess`), and the enumerator is the case `K = Σ c_k`
(`dominated_of_enumerator`). This is the cube-fixed form of `ConfinedTrace` ("letters are Boltzmann weights").

## What it is, and what is not proved

A sufficient condition for the open step, in the form of a count. It does not weaken `A1gRungAt` as a logical
statement: it says what would make it true with the exponent read off a code. **Not proved: that the cube-fixed
partition functions `ZA` of their kernel are the enumerator of any code**, exactly or as a bound. Between the code
words of `LetterBits` (a vector in the even code on each word) and this file what is missing is a weight on their
words, in rungs, under which `ZA` is counted. For their kernel the eigenvalues vary continuously with the coupling, so
the exact form at every lattice is a strong statement; a proof would aim at `DominatedAt`.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.CubeSkeleton

open Filter YangMills.GoldenCubeGap YangMills.BraidTime YangMills.H4Fold
open YM YM.Lattice YM.Slice
open scoped Topology goldenRatio

/-! ## The rung factor -/

lemma rungFactor_pow_nat (x : ℝ) (N : ℕ) : rungFactor x ^ N = rungFactor (N * x) := by
  unfold rungFactor
  rw [← Real.exp_nat_mul]
  congr 1
  ring

lemma rungFactor_lt_of_lt {x y : ℝ} (h : x < y) : rungFactor y < rungFactor x := by
  unfold rungFactor
  exact Real.exp_lt_exp.mpr (neg_lt_neg (mul_lt_mul_of_pos_right h log_φ_pos))

lemma rungFactor_le_one {x : ℝ} (hx : 0 ≤ x) : rungFactor x ≤ 1 := by
  unfold rungFactor
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hx log_φ_pos.le))

/-! ## On real numbers -/

/-- **The rung from an excess.** If `L ≤ A₁ ≤ L (1 + ε)` and `L² ≤ A₂` with `0 ≤ ε ≤ 1` and `6 ε < r`, then
`(A₁² − A₂) A₁² < 2 r A₂²`. (`A₁`, `A₂` the traces at the periods `N`, `2N`; `L = λᴺ`; `ε` the excited part.) -/
theorem rung_of_excess {A1 A2 L ε r : ℝ} (hL : 0 < L) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hr : 6 * ε < r)
    (h1 : L ≤ A1) (h1' : A1 ≤ L * (1 + ε)) (h2 : L ^ 2 ≤ A2) :
    (A1 ^ 2 - A2) * A1 ^ 2 < 2 * r * A2 ^ 2 := by
  have hA1 : 0 < A1 := lt_of_lt_of_le hL h1
  have hr0 : 0 < r := by linarith
  have hL2 : 0 < L ^ 2 := by positivity
  have hL4 : 0 < L ^ 4 := by positivity
  have hsq : A1 ^ 2 ≤ (L * (1 + ε)) ^ 2 := pow_le_pow_left₀ hA1.le h1' 2
  have hexp : (L * (1 + ε)) ^ 2 = L ^ 2 + (2 * ε + ε ^ 2) * L ^ 2 := by ring
  have hε2 : ε ^ 2 ≤ ε := by nlinarith [mul_nonneg hε0 (sub_nonneg.mpr hε1)]
  have h3 : (2 * ε + ε ^ 2) * L ^ 2 ≤ 3 * ε * L ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) hL2.le
  have h3' : 3 * ε * L ^ 2 ≤ 3 * L ^ 2 := by
    have := mul_le_mul_of_nonneg_right hε1 hL2.le
    linarith
  have hb : A1 ^ 2 ≤ 4 * L ^ 2 := by linarith
  have hd : A1 ^ 2 - A2 ≤ 3 * ε * L ^ 2 := by linarith
  have hA22 : L ^ 4 ≤ A2 ^ 2 := by
    have := pow_le_pow_left₀ hL2.le h2 2
    calc L ^ 4 = (L ^ 2) ^ 2 := by ring
      _ ≤ A2 ^ 2 := this
  calc (A1 ^ 2 - A2) * A1 ^ 2 ≤ (3 * ε * L ^ 2) * (4 * L ^ 2) :=
        mul_le_mul hd hb (sq_nonneg _) (by positivity)
    _ = 12 * ε * L ^ 4 := by ring
    _ < 2 * r * L ^ 4 := by
        have := mul_lt_mul_of_pos_right hr hL4
        linarith
    _ ≤ 2 * r * A2 ^ 2 := mul_le_mul_of_nonneg_left hA22 (by positivity)

/-- **Dominated traces give the rung at every slower rate.** A sequence with `λᴺ ≤ A(N) ≤ λᴺ (1 + K ρ₀ᴺ)` at every
period satisfies `(A(N)² − A(2N)) A(N)² < 2 ρᴺ A(2N)²` at all large periods, for every `ρ` with `ρ₀ < ρ ≤ 1`. The
constant `K` is free: it only moves the first period. -/
theorem rung_of_dominated (A : ℕ → ℝ) {lam K ρ₀ ρ : ℝ} (hlam : 0 < lam) (hK : 0 ≤ K) (hρ₀ : 0 ≤ ρ₀)
    (hρ₀ρ : ρ₀ < ρ) (hρ1 : ρ ≤ 1) (hlow : ∀ N, 0 < N → lam ^ N ≤ A N)
    (hup : ∀ N, 0 < N → A N ≤ lam ^ N * (1 + K * ρ₀ ^ N)) :
    ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → 0 < N → (A N ^ 2 - A (2 * N)) * A N ^ 2 < 2 * ρ ^ N * A (2 * N) ^ 2 := by
  have hρ : 0 < ρ := lt_of_le_of_lt hρ₀ hρ₀ρ
  set q := ρ₀ / ρ with hq
  have hq0 : 0 ≤ q := div_nonneg hρ₀ hρ.le
  have hq1 : q < 1 := (div_lt_one hρ).mpr hρ₀ρ
  have h6 : 0 < 6 * K + 1 := by positivity
  obtain ⟨N₀, hN₀⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / (6 * K + 1) by positivity) hq1
  refine ⟨N₀, fun N hN hN0 => ?_⟩
  have hqN : q ^ N < 1 / (6 * K + 1) := lt_of_le_of_lt (pow_le_pow_of_le_one hq0 hq1.le hN) hN₀
  have hqN0 : 0 ≤ q ^ N := pow_nonneg hq0 N
  have hρN : 0 < ρ ^ N := pow_pos hρ N
  have hρN1 : ρ ^ N ≤ 1 := pow_le_one₀ hρ.le hρ1
  have hsplit : ρ₀ ^ N = q ^ N * ρ ^ N := by
    rw [hq, div_pow, div_mul_cancel₀ _ hρN.ne']
  have hKq : q ^ N * (6 * K + 1) < 1 := (lt_div_iff₀ h6).mp hqN
  have hKq6 : 6 * (K * q ^ N) < 1 := by linarith
  have hKq0 : 0 ≤ K * q ^ N := mul_nonneg hK hqN0
  have hle : K * q ^ N * ρ ^ N ≤ K * q ^ N := by
    have := mul_le_mul_of_nonneg_left hρN1 hKq0
    linarith
  have hε0 : 0 ≤ K * ρ₀ ^ N := mul_nonneg hK (pow_nonneg hρ₀ N)
  have hε1 : K * ρ₀ ^ N ≤ 1 := by
    rw [hsplit]
    have : K * (q ^ N * ρ ^ N) = K * q ^ N * ρ ^ N := by ring
    linarith
  have hr : 6 * (K * ρ₀ ^ N) < ρ ^ N := by
    rw [hsplit]
    calc 6 * (K * (q ^ N * ρ ^ N)) = (6 * (K * q ^ N)) * ρ ^ N := by ring
      _ < 1 * ρ ^ N := mul_lt_mul_of_pos_right hKq6 hρN
      _ = ρ ^ N := one_mul _
  have hL2 : (lam ^ N) ^ 2 ≤ A (2 * N) := by
    have := hlow (2 * N) (by omega)
    rwa [show lam ^ (2 * N) = (lam ^ N) ^ 2 by rw [← pow_mul, mul_comm]] at this
  exact rung_of_excess (pow_pos hlam N) hε0 hε1 hr (hlow N hN0) (hup N hN0) hL2

/-! ## The weight enumerator -/

/-- **The weight enumerator at the period `N`**: `Σ_{k ≤ M} c_k · y^{k N}`, `c k` the number of words of weight `k`. -/
def enumSum (c : ℕ → ℕ) (M : ℕ) (y : ℝ) (N : ℕ) : ℝ := ∑ k ∈ Finset.range (M + 1), (c k : ℝ) * y ^ (k * N)

/-- The word of weight zero alone is already one. -/
lemma one_le_enumSum {c : ℕ → ℕ} (hc0 : c 0 = 1) (M : ℕ) {y : ℝ} (hy : 0 ≤ y) (N : ℕ) : 1 ≤ enumSum c M y N := by
  unfold enumSum
  have h := Finset.single_le_sum (f := fun k => (c k : ℝ) * y ^ (k * N))
    (fun k _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hy _)) (Finset.mem_range.mpr (Nat.succ_pos M))
  simpa [hc0] using h

/-- **The excess of an enumerator is the count times the minimum distance's power**: with no word of weight strictly
between `0` and `d`, `Σ_k c_k y^{kN} ≤ 1 + (Σ_k c_k) · (y^d)^N` for `0 ≤ y ≤ 1`. -/
lemma enumSum_le {c : ℕ → ℕ} (hc0 : c 0 = 1) {d : ℕ} (hcd : ∀ k, 0 < k → k < d → c k = 0) (M : ℕ) {y : ℝ}
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (N : ℕ) :
    enumSum c M y N ≤ 1 + (∑ k ∈ Finset.range (M + 1), (c k : ℝ)) * (y ^ d) ^ N := by
  unfold enumSum
  have hterm : ∀ k ∈ Finset.range (M + 1), (c k : ℝ) * y ^ (k * N)
      ≤ (if k = 0 then (1 : ℝ) else 0) + (c k : ℝ) * (y ^ d) ^ N := by
    intro k _
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [if_pos rfl]
      simp only [hc0, Nat.cast_one, Nat.zero_mul, pow_zero, one_mul]
      have : 0 ≤ (y ^ d) ^ N := pow_nonneg (pow_nonneg hy0 _) _
      linarith
    · rw [if_neg hk.ne']
      rcases lt_or_ge k d with hlt | hge
      · rw [hcd k hk hlt]
        simp
      · have hp : y ^ (k * N) ≤ y ^ (d * N) := pow_le_pow_of_le_one hy0 hy1 (Nat.mul_le_mul_right N hge)
        rw [← pow_mul, zero_add]
        exact mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)
  calc ∑ k ∈ Finset.range (M + 1), (c k : ℝ) * y ^ (k * N)
      ≤ ∑ k ∈ Finset.range (M + 1), ((if k = 0 then (1 : ℝ) else 0) + (c k : ℝ) * (y ^ d) ^ N) :=
        Finset.sum_le_sum hterm
    _ = 1 + (∑ k ∈ Finset.range (M + 1), (c k : ℝ)) * (y ^ d) ^ N := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr (Nat.succ_pos M)),
          Finset.sum_mul]

/-- **Coins with no code**: `m` free coins, a word of weight `k` for each of the `C(m, k)` patterns with `k` tails,
have the enumerator `(yᴺ + 1)^m`. Distance one. -/
theorem coin_enumerator (m : ℕ) (y : ℝ) (N : ℕ) : enumSum (fun k => m.choose k) m y N = (y ^ N + 1) ^ m := by
  unfold enumSum
  rw [add_pow]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [one_pow, mul_one, ← pow_mul, mul_comm N k, mul_comm]

/-! ## The Hamming code of `E8Names` -/

/-- The number of words of weight `k` in the Hamming code `[8, 4, 4]` of `E8Names` (the rows named `Hamming` of
Moxness's table; by `CellCode.hamming_eq_cell` the plaquette-even fields of the doubling cell `2³`). -/
def hammingCount (k : ℕ) : ℕ := (E8Names.hammingWords.filter fun w => E8Names.popcount w = k).length

/-- **The weights of the Hamming code**: one word of weight `0`, fourteen of weight `4`, one of weight `8`. -/
theorem hammingCount_values :
    hammingCount 0 = 1 ∧ hammingCount 1 = 0 ∧ hammingCount 2 = 0 ∧ hammingCount 3 = 0 ∧ hammingCount 4 = 14 ∧
      hammingCount 5 = 0 ∧ hammingCount 6 = 0 ∧ hammingCount 7 = 0 ∧ hammingCount 8 = 1 := by decide +kernel

/-- **Its minimum distance is four**: no word of weight `1`, `2` or `3`. -/
theorem hamming_distance : ∀ k, 0 < k → k < 4 → hammingCount k = 0 := by
  obtain ⟨-, h1, h2, h3, -⟩ := hammingCount_values
  intro k hk hk4
  interval_cases k
  exacts [h1, h2, h3]

/-- **The Hamming enumerator**: `1 + 14 y^{4N} + y^{8N}`. -/
theorem hammingEnum (y : ℝ) (N : ℕ) : enumSum hammingCount 8 y N = 1 + 14 * y ^ (4 * N) + y ^ (8 * N) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hammingCount_values
  simp only [enumSum, Finset.sum_range_succ, Finset.sum_range_zero, h0, h1, h2, h3, h4, h5, h6, h7, h8]
  push_cast
  ring

/-! ## On their slice -/

section slice

variable {G : YM.Gauge} {n : YM.Lattice.Side}

/-- **The cube-fixed traces of a slice dominated at the distance `d`** (spacing `A`): a vacuum weight `λ > 0` and a
count `K ≥ 0` with `λᴺ ≤ ZA(N) ≤ λᴺ (1 + K φ^{−d A N})` at every period (real parts). -/
def DominatedAt (β A d : ℝ) : Prop :=
  ∃ lam K : ℝ, 0 < lam ∧ 0 ≤ K ∧ ∀ N : ℕ, 0 < N →
    lam ^ N ≤ (ZA (G := G) (n := n) β N).re ∧
      (ZA (G := G) (n := n) β N).re ≤ lam ^ N * (1 + K * rungFactor (d * A) ^ N)

/-- **A code counts the cube-fixed block of a slice** (spacing `A`, minimum distance `d`): a vacuum weight `λ > 0`
and counts `c k ∈ ℕ` (`k ≤ M`), one word of weight `0` and none of weight strictly between `0` and `d`, with
`ZA(N) = λᴺ Σ_k c_k (φ^{−A})^{k N}` at every period (real parts). -/
def EnumeratorAt (β A : ℝ) (d : ℕ) : Prop :=
  ∃ lam : ℝ, 0 < lam ∧ ∃ (M : ℕ) (c : ℕ → ℕ), c 0 = 1 ∧ (∀ k, 0 < k → k < d → c k = 0) ∧
    ∀ N : ℕ, 0 < N → (ZA (G := G) (n := n) β N).re = lam ^ N * enumSum c M (rungFactor A) N

/-- **An enumerator is dominated, with the number of words as the count.** -/
theorem dominated_of_enumerator {β A : ℝ} (hA : 0 ≤ A) {d : ℕ} (h : EnumeratorAt (G := G) (n := n) β A d) :
    DominatedAt (G := G) (n := n) β A d := by
  obtain ⟨lam, hlam, M, c, hc0, hcd, hZ⟩ := h
  have hy0 : 0 ≤ rungFactor A := (rungFactor_pos A).le
  have hy1 : rungFactor A ≤ 1 := rungFactor_le_one hA
  refine ⟨lam, ∑ k ∈ Finset.range (M + 1), (c k : ℝ), hlam, Finset.sum_nonneg fun k _ => Nat.cast_nonneg _,
    fun N hN => ?_⟩
  have hL : 0 < lam ^ N := pow_pos hlam N
  rw [hZ N hN]
  constructor
  · calc lam ^ N = lam ^ N * 1 := (mul_one _).symm
      _ ≤ lam ^ N * enumSum c M (rungFactor A) N :=
          mul_le_mul_of_nonneg_left (one_le_enumSum hc0 M hy0 N) hL.le
  · have h := enumSum_le hc0 hcd M hy0 hy1 N
    rw [rungFactor_pow_nat A d] at h
    exact mul_le_mul_of_nonneg_left h hL.le

/-- **At one slice: dominated at the distance `d` gives the inequality of `A1gRungAt` at every rate `m < d`**, at
all large periods. -/
theorem rung_of_dominatedAt {β A : ℝ} (hA : 0 < A) {d m : ℝ} (hm0 : 0 ≤ m) (hmd : m < d)
    (h : DominatedAt (G := G) (n := n) β A d) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 0 < N →
      ((ZA (G := G) (n := n) β N).re ^ 2 - (ZA (G := G) (n := n) β (2 * N)).re) * (ZA (G := G) (n := n) β N).re ^ 2
        < 2 * rungFactor (m * A) ^ N * (ZA (G := G) (n := n) β (2 * N)).re ^ 2 := by
  obtain ⟨lam, K, hlam, hK, hb⟩ := h
  exact rung_of_dominated (fun N => (ZA (G := G) (n := n) β N).re) hlam hK (rungFactor_pos _).le
    (rungFactor_lt_of_lt (mul_lt_mul_of_pos_right hmd hA)) (rungFactor_le_one (mul_nonneg hm0 hA.le))
    (fun N hN => (hb N hN).1) (fun N hN => (hb N hN).2)

/-- **At one slice: a code of minimum distance `d` gives the inequality at every rate `m < d`.** -/
theorem rung_of_enumerator {β A : ℝ} (hA : 0 < A) {d : ℕ} {m : ℝ} (hm0 : 0 ≤ m) (hmd : m < d)
    (h : EnumeratorAt (G := G) (n := n) β A d) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 0 < N →
      ((ZA (G := G) (n := n) β N).re ^ 2 - (ZA (G := G) (n := n) β (2 * N)).re) * (ZA (G := G) (n := n) β N).re ^ 2
        < 2 * rungFactor (m * A) ^ N * (ZA (G := G) (n := n) β (2 * N)).re ^ 2 :=
  rung_of_dominatedAt hA hm0 hmd (dominated_of_enumerator hA.le h)

end slice

/-! ## Along a family -/

/-- **The cube-fixed traces dominated at the distance `d` along a family**: at all large lattices. -/
def A1gDominatedAt {g : GaugeGroup} (C : YM.Family g.core) (o : YM.Extraction.Order) (d : ℝ) : Prop :=
  ∀ᶠ x in o.fuse, DominatedAt (G := g.core) (n := C.side x.1 x.2) (C.beta x.1 x.2) (C.S.a x.1) d

/-- **A code of minimum distance `d` counts the cube-fixed block along a family**: at all large lattices, with the
spacing of the lattice as the unit (one rung per unit of physical time). The count may differ from lattice to
lattice. -/
def A1gEnumeratorAt {g : GaugeGroup} (C : YM.Family g.core) (o : YM.Extraction.Order) (d : ℕ) : Prop :=
  ∀ᶠ x in o.fuse, EnumeratorAt (G := g.core) (n := C.side x.1 x.2) (C.beta x.1 x.2) (C.S.a x.1) d

theorem a1gDominatedAt_of_enumerator {g : GaugeGroup} (C : YM.Family g.core) (o : YM.Extraction.Order) {d : ℕ}
    (h : A1gEnumeratorAt C o d) : A1gDominatedAt C o d := by
  filter_upwards [h] with x hx
  exact dominated_of_enumerator (C.S.a_pos x.1).le hx

/-- **Every rate below the distance**: dominated at the distance `d` along the family, the inequality of `A1gRungAt`
holds at every rate `0 ≤ m < d`, at all large lattices. -/
theorem rungs_below_of_dominated {g : GaugeGroup} (C : YM.Family g.core) (o : YM.Extraction.Order) {d m : ℝ}
    (hm0 : 0 ≤ m) (hmd : m < d) (h : A1gDominatedAt C o d) :
    ∀ᶠ x in o.fuse, ∃ N : ℕ, 0 < N ∧
      ((ZA (G := g.core) (n := C.side x.1 x.2) (C.beta x.1 x.2) N).re ^ 2
          - (ZA (G := g.core) (n := C.side x.1 x.2) (C.beta x.1 x.2) (2 * N)).re)
        * (ZA (G := g.core) (n := C.side x.1 x.2) (C.beta x.1 x.2) N).re ^ 2
        < 2 * rungFactor (m * C.S.a x.1) ^ N
          * (ZA (G := g.core) (n := C.side x.1 x.2) (C.beta x.1 x.2) (2 * N)).re ^ 2 := by
  filter_upwards [h] with x hx
  obtain ⟨N₀, hN⟩ := rung_of_dominatedAt (C.S.a_pos x.1) hm0 hmd hx
  exact ⟨N₀ + 1, Nat.succ_pos _, hN (N₀ + 1) (Nat.le_succ _) (Nat.succ_pos _)⟩

/-- **The open step from the domination**, with `n = d/2`. -/
theorem a1gRungAt_of_dominated {g : GaugeGroup} (C : YM.Family g.core) (o : YM.Extraction.Order) {d : ℝ}
    (hd : 0 < d) (h : A1gDominatedAt C o d) : A1gRungAt C o :=
  ⟨d / 2, by positivity, rungs_below_of_dominated C o (by positivity) (by linarith) h⟩

/-- **Every rate below the minimum distance**, from the count. -/
theorem rungs_below_of_enumerator {g : GaugeGroup} (C : YM.Family g.core) (o : YM.Extraction.Order) {d : ℕ}
    {m : ℝ} (hm0 : 0 ≤ m) (hmd : m < d) (h : A1gEnumeratorAt C o d) :
    ∀ᶠ x in o.fuse, ∃ N : ℕ, 0 < N ∧
      ((ZA (G := g.core) (n := C.side x.1 x.2) (C.beta x.1 x.2) N).re ^ 2
          - (ZA (G := g.core) (n := C.side x.1 x.2) (C.beta x.1 x.2) (2 * N)).re)
        * (ZA (G := g.core) (n := C.side x.1 x.2) (C.beta x.1 x.2) N).re ^ 2
        < 2 * rungFactor (m * C.S.a x.1) ^ N
          * (ZA (G := g.core) (n := C.side x.1 x.2) (C.beta x.1 x.2) (2 * N)).re ^ 2 :=
  rungs_below_of_dominated C o hm0 hmd (a1gDominatedAt_of_enumerator C o h)

/-- **The open step from the count: `A1gRungAt C o` if a code of minimum distance `d ≥ 1` counts the cube-fixed
block along the family.** No rate is assumed; the rate is the distance (here `n = d/2`, and every rate below `d` by
`rungs_below_of_enumerator`). -/
theorem a1gRungAt_of_enumerator {g : GaugeGroup} (C : YM.Family g.core) (o : YM.Extraction.Order) {d : ℕ}
    (hd : 0 < d) (h : A1gEnumeratorAt C o d) : A1gRungAt C o :=
  a1gRungAt_of_dominated C o (Nat.cast_pos.mpr hd) (a1gDominatedAt_of_enumerator C o h)

/-- The Hamming code counts the cube-fixed block along a family: `ZA(N) = λᴺ (1 + 14 y^{4N} + y^{8N})`,
`y = φ^{−a}`, at all large lattices. -/
def A1gHammingAt {g : GaugeGroup} (C : YM.Family g.core) (o : YM.Extraction.Order) : Prop :=
  ∀ᶠ x in o.fuse, ∃ lam : ℝ, 0 < lam ∧ ∀ N : ℕ, 0 < N →
    (ZA (G := g.core) (n := C.side x.1 x.2) (C.beta x.1 x.2) N).re
      = lam ^ N * (1 + 14 * rungFactor (C.S.a x.1) ^ (4 * N) + rungFactor (C.S.a x.1) ^ (8 * N))

theorem a1gEnumeratorAt_of_hamming {g : GaugeGroup} (C : YM.Family g.core) (o : YM.Extraction.Order)
    (h : A1gHammingAt C o) : A1gEnumeratorAt C o 4 := by
  filter_upwards [h] with x hx
  obtain ⟨lam, hlam, hZ⟩ := hx
  exact ⟨lam, hlam, 8, hammingCount, hammingCount_values.1, hamming_distance,
    fun N hN => by rw [hZ N hN, hammingEnum]⟩

/-- **The Hamming code: every rate below its distance.** If the Hamming code of `E8Names` counts the cube-fixed block
along the family with one rung per unit of weight, the inequality of `A1gRungAt` holds at every rate `m < 4`, four
being this code's distance in that unit (an instance of `rungs_below_of_enumerator`, not a claim that the exponent of
their kernel is four). -/
theorem rungs_below_four_of_hamming {g : GaugeGroup} (C : YM.Family g.core) (o : YM.Extraction.Order)
    (h : A1gHammingAt C o) {m : ℝ} (hm0 : 0 ≤ m) (hm4 : m < 4) :
    ∀ᶠ x in o.fuse, ∃ N : ℕ, 0 < N ∧
      ((ZA (G := g.core) (n := C.side x.1 x.2) (C.beta x.1 x.2) N).re ^ 2
          - (ZA (G := g.core) (n := C.side x.1 x.2) (C.beta x.1 x.2) (2 * N)).re)
        * (ZA (G := g.core) (n := C.side x.1 x.2) (C.beta x.1 x.2) N).re ^ 2
        < 2 * rungFactor (m * C.S.a x.1) ^ N
          * (ZA (G := g.core) (n := C.side x.1 x.2) (C.beta x.1 x.2) (2 * N)).re ^ 2 :=
  rungs_below_of_enumerator C o hm0 (by exact_mod_cast hm4) (a1gEnumeratorAt_of_hamming C o h)

/-- The open step, if the Hamming code counts the cube-fixed block. -/
theorem a1gRungAt_of_hamming {g : GaugeGroup} (C : YM.Family g.core) (o : YM.Extraction.Order)
    (h : A1gHammingAt C o) : A1gRungAt C o :=
  a1gRungAt_of_enumerator C o (by norm_num) (a1gEnumeratorAt_of_hamming C o h)

end YangMills.CubeSkeleton
