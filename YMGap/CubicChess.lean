import YMGap.ChessRoute
import YMGap.CubicRoute

/-!
# The cubic start and the chessboard bound: one door from two inputs (2026-11-17)

Tom, 2026-11-17: "Yes, reduce it". Joined with `YMGap/CubicRoute.lean`, written the same evening in another session
of Tom's (its message: the open input `FamilyPeriodDefect` of `ChessRoute.lean` is proved there from a cubic start).

`ChessRoute.lean` reduces the excited-state part of the pairs (T7c) to two inputs: a bounded chessboard expectation
(`FamilyChessBound`) and the time defect of the Wilson partition functions at the torus's own time period tending
to zero (`FamilyPeriodDefect`). `CubicRoute.lean` proves the second, and the gap of the spectra along the family,
from one input: the cubic start along the family (`CubicRoute.FamilyCubicStart`). This file joins them.

* **`familyPeriodDefect_of_cubicStart`**: `CubicRoute.OwnPeriodDefectVanishes` is `FamilyPeriodDefect`, term for
  term.
* **`sliceTransferBridge_of_cubicStart_chessBound`**: the bridge T7 from the cubic start and the chessboard bound.
* **`jointExistenceWithGap_of_cubicStart_chessBound`**: the terminal from the same two inputs. The cubic start
  gives the gap of the spectra and the time defect; the chessboard bound gives, with the time defect, the
  excited-state part; the construction between the kernel and the lattice pairs is `YangMills.transferForm`.

## What is open

* **`CubicRoute.FamilyCubicStart` cannot hold on their lattices** (checked 2026-11-17, after Tom: "the other agent
  did that haalf assed"). It asks the family's side to be `2ᵏ · n₀` with `n₀ · a` bounded. Their library builds a
  calendar in one place (`YM/Price/Waits.lean`, `Program.book`): the periods are `4(M + i + 1)`, every multiple of
  four, and the blocks are odd. So the side `4 q K` has exactly two factors of two whenever the quarter `q` is odd,
  and a cube that reaches it by doublings has physical side at least `q` (**`quarter_le_of_dyadic`**). Under the
  cubic start every large period of an order would have an even quarter (**`cubicStart_bounds_odd_quarter`**), and
  the existence statement asks for every sequence of periods. So the two doors through the cubic start say nothing
  about the family their theorem returns. The route that fits their lattices is `YMGap/BlockRoute.lean`: the same
  recursion with the family's own odd blocks as factors (`FamilyBlockDefect`); the door from it and the chessboard
  bound is in `YMGap/BlockPeriod.lean` (`jointExistenceWithGap_of_blockStart_chessBound`).
* `FamilyChessBound` (the four-fold correlation `ChessRoute.chess` stays bounded along the family) is **proved
  since**, in `YMGap/ChessBound.lean` (`YangMills.familyChessBound`).
* `WordLossContraction` is not reduced; this is a different door to the same terminal.
-/

set_option autoImplicit false

namespace YangMills

open ChessRoute TimeDefectRoute

/-- The time defect at the torus's own period tends to zero, from the cubic start along the family. -/
theorem familyPeriodDefect_of_cubicStart (h : CubicRoute.FamilyCubicStart) : FamilyPeriodDefect :=
  CubicRoute.ownPeriodDefectVanishes_of_cubicStart h

/-- **The bridge T7 from the cubic start and the chessboard bound.** -/
theorem sliceTransferBridge_of_cubicStart_chessBound (hA : CubicRoute.FamilyCubicStart)
    (hB : FamilyChessBound) : SliceTransferBridge :=
  sliceTransferBridge_of_chessDefect (familyChessDefect_of_bound hB (familyPeriodDefect_of_cubicStart hA))

/-- **The terminal from the cubic start along the family and a bounded chessboard expectation.** -/
theorem jointExistenceWithGap_of_cubicStart_chessBound (hA : CubicRoute.FamilyCubicStart)
    (hB : FamilyChessBound) : JointExistenceWithGap :=
  jointExistenceWithGap_of_cubicStart hA (sliceTransferBridge_of_cubicStart_chessBound hA hB)

/-! ### The cubic start against their schedule

Their library builds a calendar in one place, `YM/Price/Waits.lean` (`Program.book`): the periods are
`page (M + i) = 4 (M + i + 1)`, every multiple of four from `4(M + 1)` on, and the blocks are odd. So the side of the
torus `(N, p)` is `4 q K` with `K` odd, and `q = M + p + 1` is odd for every other period. -/

open YM in
/-- The denominators of a schedule are odd: products of odd blocks. -/
lemma odd_denominator (S : YM.Schedule) (m : ℕ) : Odd (S.denominator m).val := by
  induction m with
  | zero => simp [Schedule.denominator]
  | succ k ih =>
    show Odd ((S.denominator k * S.block k : ℕ+) : ℕ)
    rw [PNat.mul_coe]
    exact ih.mul (S.block_odd k)

open YM in
/-- **A dyadic cube cannot be small on a torus whose period is four times an odd number.** If the period is `4q`
with `q` odd and the side of the lattice is `2ᵏ · n₀`, then the cube of side `n₀` has physical side at least `q`:
the side `4 q K` has exactly two factors of two. -/
theorem quarter_le_of_dyadic (S : YM.Schedule) (m p : ℕ) {q n₀ k : ℕ}
    (hq : (S.period p).val = 4 * q) (hodd : Odd q) (h : (S.side m p).val = 2 ^ k * n₀) :
    (q : ℝ) ≤ (n₀ : ℝ) * S.a m := by
  have hside : (S.side m p).val = 4 * (q * (S.denominator m).val) := by
    show ((S.period p * S.denominator m : ℕ+) : ℕ) = _
    rw [PNat.mul_coe, hq]; ring
  obtain ⟨t, ht⟩ := hodd.mul (odd_denominator S m)
  have hKpos : 0 < (S.denominator m).val := (S.denominator m).pos
  have hge : q * (S.denominator m).val ≤ n₀ := by
    rw [hside] at h
    rcases k with _ | _ | _ | k
    · simp at h; omega
    · simp at h; omega
    · norm_num at h; omega
    · exfalso
      have e : 2 ^ (k + 1 + 1 + 1) * n₀ = 8 * (2 ^ k * n₀) := by ring
      rw [e] at h
      generalize q * (S.denominator m).val = X at h ht
      generalize 2 ^ k * n₀ = Y at h
      omega
  have hK : (0 : ℝ) < ((S.denominator m).val : ℝ) := by exact_mod_cast hKpos
  have hgeR : (q : ℝ) * ((S.denominator m).val : ℝ) ≤ (n₀ : ℝ) := by exact_mod_cast hge
  unfold Schedule.a
  rw [le_mul_inv_iff₀ hK]
  exact hgeR

/-- **The cubic start bounds the odd quarters.** Under `CubicRoute.FamilyCubicStart`, along every order with a
`Final`, at all large lattices: if the period is four times an odd number `q`, then `q ≤ log 16 / Δ`. The periods
of an order tend to infinity, so the cubic start can hold only along orders whose large periods are all eight
times something. For the calendar of `YM/Price/Waits.lean` every other period is four times an odd number, and the
existence statement asks for every sequence of periods: on that family the cubic start fails, and the doors that
assume it (`jointExistenceWithGap_of_cubicStart`, `jointExistenceWithGap_of_cubicStart_chessBound`) say nothing. -/
theorem cubicStart_bounds_odd_quarter (h : CubicRoute.FamilyCubicStart) (g : GaugeGroup) (hg : g.IsSimple)
    (C : YM.Family g.core) (hm : C.Makes) (o : YM.Extraction.Order) (S : YM.Table C.book)
    (F : YM.Spec.Final C o S) :
    ∃ Δ : ℝ, 0 < Δ ∧ ∀ᶠ x in o.fuse, ∀ q : ℕ, (C.S.period x.2).val = 4 * q → Odd q →
      (q : ℝ) ≤ Real.log 16 / Δ := by
  obtain ⟨Δ, hΔ, hev⟩ := h g hg C hm o S F
  refine ⟨Δ, hΔ, hev.mono fun x hx q hq hodd => ?_⟩
  obtain ⟨n₀, k, L, hn₀, hn, hrate, -, -⟩ := hx
  have h1 := quarter_le_of_dyadic C.S x.1 x.2 hq hodd hn
  have hn₀R : (0 : ℝ) < n₀ := by exact_mod_cast hn₀
  have h2 : Δ * C.S.a x.1 ≤ Real.log 16 / n₀ := by linarith
  have h3 : Δ * C.S.a x.1 * n₀ ≤ Real.log 16 := by
    rwa [le_div_iff₀ hn₀R] at h2
  rw [le_div_iff₀ hΔ]
  nlinarith

end YangMills
