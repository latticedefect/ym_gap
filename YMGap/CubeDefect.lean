import YMGap.CubeStem
import YMGap.BlockPeriod

/-!
# The time defect of one family from its block start at one box (2026-11-20)

## Where this comes from

The open step S5 of `CubeSkeleton` (`periodDefect_connected`) asks the time defect at the torus's own period,
`periodDefect C x`, to vanish along every family of every simple connected group. The record has the block route
(`BlockPeriod`): at one lattice, a box `(N₀, n₀)` no taller than wide whose spatial side reaches the family's side
through factors, the time defect small at the box (`BlockDefectSmall`) and growing by at most `c j` per factor
(`BlockGrowth`), gives `periodDefect ≤ exp(n log ρ / N₀)` (`BlockPeriod.periodDefect_le_of_block`). It is stated there
for all groups at once (`FamilyBlockStart`, the line-A start that `TwoComponent` refutes at `SO(3) × ℤ/2`); here it is
asked of one family.

## What is here

* `BlockStartAt C o`: the block start along one family (the body of `FamilyBlockStart`).
* **`periodDefect_le_of_blockStartAt`**: under it, at all large lattices `periodDefect ≤ e^{−Δ · period}` (rate `Δ`,
  the physical period).
* **`periodDefect_of_blockStartAt`**: so the time defect vanishes along the family.
* `blockStartAt_of_family`: `FamilyBlockStart` gives `BlockStartAt` at every family (nothing of line A is lost).

## What it is

Only sufficient, and more concrete: one box of bounded physical time extent and the growth through the family's
factors, in place of the vanishing of the defect at every period. It is stronger than `periodDefect → 0` (it gives a
rate), and it is line A's own start, asked of one family.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.CubeSkeleton

open YM YM.Spec Filter
open YangMills.TimeDefectRoute YangMills.BlockRoute YangMills.BlockPeriod YangMills.ChessRoute

/-- **The block start along one family** (`FamilyBlockStart` at one family). -/
def BlockStartAt {g : GaugeGroup} (C : YM.Family g.core) (o : YM.Extraction.Order) : Prop :=
  ∃ Δ : ℝ, 0 < Δ ∧
    ∀ᶠ x in o.fuse, ∃ (b : ℕ → ℕ) (c : ℕ → ℝ) (A ρ : ℝ) (N₀ n₀ k : ℕ),
      0 < N₀ ∧ 0 < n₀ ∧ N₀ ≤ n₀ ∧ 4 ≤ A ∧ 0 < ρ ∧ ρ < 1 ∧ Budget b c A ∧
      ((C.side x.1 x.2 : ℕ+) : ℕ) = W b k * n₀ ∧ Real.log ρ / N₀ ≤ -(Δ * C.S.a x.1) ∧
      BlockGrowth (OpeningTraceWilson.wilsonD (G := g.core) YM.timeAxis (C.beta x.1 x.2)) b c N₀ n₀ k ∧
      BlockDefectSmall (OpeningTraceWilson.wilsonD (G := g.core) YM.timeAxis (C.beta x.1 x.2)) A ρ N₀ n₀

/-- **The time defect decays with the physical period, from the block start at one family**: at the rate `Δ` of the
start, `periodDefect ≤ e^{−Δ · period}` at all large lattices. -/
theorem periodDefect_le_of_blockStartAt {g : GaugeGroup} (C : YM.Family g.core) (hm : C.Makes)
    (o : YM.Extraction.Order) {Δ : ℝ}
    (h : ∀ᶠ x in o.fuse, ∃ (b : ℕ → ℕ) (c : ℕ → ℝ) (A ρ : ℝ) (N₀ n₀ k : ℕ),
      0 < N₀ ∧ 0 < n₀ ∧ N₀ ≤ n₀ ∧ 4 ≤ A ∧ 0 < ρ ∧ ρ < 1 ∧ Budget b c A ∧
      ((C.side x.1 x.2 : ℕ+) : ℕ) = W b k * n₀ ∧ Real.log ρ / N₀ ≤ -(Δ * C.S.a x.1) ∧
      BlockGrowth (OpeningTraceWilson.wilsonD (G := g.core) YM.timeAxis (C.beta x.1 x.2)) b c N₀ n₀ k ∧
      BlockDefectSmall (OpeningTraceWilson.wilsonD (G := g.core) YM.timeAxis (C.beta x.1 x.2)) A ρ N₀ n₀) :
    ∀ᶠ x in o.fuse, periodDefect C x ≤ Real.exp (-(Δ * ((C.S.period x.2 : ℕ+) : ℕ))) := by
  refine h.mono fun x hx => ?_
  obtain ⟨b, c, A, ρ, N₀, n₀, k, hN₀, hn₀, hle, hA, hρ0, hρ, hB, hn, hrate, hgr, hsm⟩ := hx
  have h1 := periodDefect_le_of_block (G := g.core) (beta_nonneg hm x.1 x.2) hA hρ0 hρ hB hN₀ hn₀ hle hn hgr hsm
  have hper : C.S.a x.1 * (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ) = (((C.S.period x.2 : ℕ+) : ℕ) : ℝ) :=
    C.S.span_side x.1 x.2
  have hn0 : (0 : ℝ) ≤ (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ) := Nat.cast_nonneg _
  unfold periodDefect
  refine h1.trans (Real.exp_le_exp.mpr ?_)
  have h2 := mul_le_mul_of_nonneg_left hrate hn0
  have e : (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ) * -(Δ * C.S.a x.1)
      = -(Δ * (((C.S.period x.2 : ℕ+) : ℕ) : ℝ)) := by
    rw [← hper]; ring
  rw [e] at h2
  exact h2

/-- **The time defect vanishes along a family with a block start.** -/
theorem periodDefect_of_blockStartAt {g : GaugeGroup} (C : YM.Family g.core) (hm : C.Makes)
    (o : YM.Extraction.Order) (h : BlockStartAt C o) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x in o.fuse, periodDefect C x < ε := by
  obtain ⟨Δ, hΔ, hev⟩ := h
  exact PenaltyOne.periodDefectAt_of_periodRateAt C o ⟨Δ, hΔ, periodDefect_le_of_blockStartAt C hm o hev⟩

/-- `FamilyBlockStart` (line A's block start) gives the block start at every family with the data of their
construction. -/
theorem blockStartAt_of_family (h : FamilyBlockStart) (g : GaugeGroup) (hg : g.IsSimple) (C : YM.Family g.core)
    (hm : C.Makes) (o : YM.Extraction.Order) (S : YM.Table C.book) (F : Final C o S) : BlockStartAt C o :=
  h g hg C hm o S F

end YangMills.CubeSkeleton
