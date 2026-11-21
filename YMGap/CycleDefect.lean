import YMGap.CycleCount
import YMGap.SignedTail
import YMGap.TimeCover

/-!
# The time defect of a `ℤ/2` sector's cycle sum (2026-11-20)

## Where this comes from

Step (E) of `scratch_z2sectors/PLAN.md`. `SectorCycles.brickSectorDefect_cycles` makes the time defect of a `ℤ/2`
sector `2 log S_e(n) − log S_e(2n)`, `S_e(M) = cycleSum … e M` the sum of `G(τ)` over the 2-cycles of the sector on
`(M; n, n, n)`. (D2) bounds `|log G(τ) − log G(0)|` uniformly over the cycles (`SignedTail.log_xG_sub_le`), (D3) the
time defect of `G(0)` (`TimeCover.time_defect_le_self`), and `CycleCount` counts the cycles of a sector: the number at
`2n` is the square of the number at `n` (`card_sector_double`).

## What is proved

* **`log_sum_defect_le`** (any finite sets): if `|T₂| = |T₁|²`, `|T₁| > 0`, the summands are positive and
  `|log g_k(τ) − L_k| ≤ ε_k` on `T_k`, then both sums are positive and
  `2 log Σ_{T₁} g₁ − log Σ_{T₂} g₂ ≤ (2 L₁ − L₂) + 2 ε₁ + ε₂`. The counts cancel because `log |T₂| = 2 log |T₁|`.
* **`cycleSum_defect_le`**: for `n ≥ 5`, `y = e^{−2β} ≤ t`, `a ≥ 0` and the readiness of `log_xG` at `t` on
  `(n; n, n, n)` and `(2n; n, n, n)`: for every sheet coordinate `s` and sector `e`, both cycle sums are positive and
  `2 log S_e(n) − log S_e(2n) ≤ (y/t)^{(n−5)/2+2} (2 budget(K_n) + budget(K_{2n})) + 2 epsTail(K_n) + epsTail(K_{2n})`.
* **`cycleSum_defect_le'`**: the same with `K_n = 1`, `K_{2n} = 2` (`CycleCount.fib_self`, `fib_double`), from the
  single readiness condition `2 · 486² t e^{81(a+1)} ≤ 1/2`.

## Not here

The family (`CycleDoor`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.CycleDefect

open Finset
open YM YM.Lattice YM.Slice
open YangMills.TorusLattice YangMills.SectorTorus YangMills.Z2Poisson YangMills.SectorCycles
open YangMills.SignedGasReady YangMills.SignedTail YangMills.TimeCover YangMills.CycleCount

/-- **Two sums of positive terms, each term close to a level, over sets whose sizes are `c` and `c²`**:
`2 log Σ_{T₁} g₁ − log Σ_{T₂} g₂ ≤ (2 L₁ − L₂) + 2 ε₁ + ε₂`, and both sums are positive. -/
theorem log_sum_defect_le {α β : Type*} (T₁ : Finset α) (T₂ : Finset β) (hc : T₂.card = T₁.card ^ 2)
    (h₁ : 0 < T₁.card) (g₁ : α → ℝ) (g₂ : β → ℝ) (hg₁ : ∀ τ ∈ T₁, 0 < g₁ τ) (hg₂ : ∀ τ ∈ T₂, 0 < g₂ τ)
    {L₁ L₂ ε₁ ε₂ : ℝ} (hb₁ : ∀ τ ∈ T₁, |Real.log (g₁ τ) - L₁| ≤ ε₁)
    (hb₂ : ∀ τ ∈ T₂, |Real.log (g₂ τ) - L₂| ≤ ε₂) :
    0 < ∑ τ ∈ T₁, g₁ τ ∧ 0 < ∑ τ ∈ T₂, g₂ τ ∧
      2 * Real.log (∑ τ ∈ T₁, g₁ τ) - Real.log (∑ τ ∈ T₂, g₂ τ) ≤ (2 * L₁ - L₂) + 2 * ε₁ + ε₂ := by
  have h₂ : 0 < T₂.card := by rw [hc]; positivity
  have hS₁ : 0 < ∑ τ ∈ T₁, g₁ τ := sum_pos hg₁ (card_pos.mp h₁)
  have hS₂ : 0 < ∑ τ ∈ T₂, g₂ τ := sum_pos hg₂ (card_pos.mp h₂)
  have up : ∑ τ ∈ T₁, g₁ τ ≤ T₁.card * Real.exp (L₁ + ε₁) := by
    rw [← nsmul_eq_mul]
    refine sum_le_card_nsmul T₁ g₁ _ fun τ hτ => ?_
    rw [← Real.exp_log (hg₁ τ hτ)]
    exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hb₁ τ hτ)).2])
  have lo : T₂.card * Real.exp (L₂ - ε₂) ≤ ∑ τ ∈ T₂, g₂ τ := by
    rw [← nsmul_eq_mul]
    refine card_nsmul_le_sum T₂ g₂ _ fun τ hτ => ?_
    rw [← Real.exp_log (hg₂ τ hτ)]
    exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hb₂ τ hτ)).1])
  have hc₁ : (0 : ℝ) < T₁.card := by exact_mod_cast h₁
  have hc₂ : (0 : ℝ) < T₂.card := by exact_mod_cast h₂
  have l1 : Real.log (∑ τ ∈ T₁, g₁ τ) ≤ Real.log T₁.card + (L₁ + ε₁) := by
    have := Real.log_le_log hS₁ up
    rwa [Real.log_mul hc₁.ne' (Real.exp_pos _).ne', Real.log_exp] at this
  have l2 : Real.log T₂.card + (L₂ - ε₂) ≤ Real.log (∑ τ ∈ T₂, g₂ τ) := by
    have := Real.log_le_log (by positivity) lo
    rwa [Real.log_mul hc₂.ne' (Real.exp_pos _).ne', Real.log_exp] at this
  have hlog : Real.log (T₂.card : ℝ) = 2 * Real.log T₁.card := by
    rw [hc, Nat.cast_pow, Real.log_pow]; push_cast; ring
  refine ⟨hS₁, hS₂, ?_⟩
  linarith

/-- **The cycle-sum defect of a `ℤ/2` sector**: for `n ≥ 5`, `y = e^{−2β} ≤ t`, `a ≥ 0` and the readiness of
`log_xG` at `t` on `(n; n, n, n)` and `(2n; n, n, n)`, both cycle sums are positive and
`2 log S_e(n) − log S_e(2n) ≤ (y/t)^{(n−5)/2+2} (2 budget(K_n) + budget(K_{2n})) + 2 epsTail(K_n) + epsTail(K_{2n})`. -/
theorem cycleSum_defect_le {n : Side} (hn : 5 ≤ (n : ℕ)) {β t a : ℝ} (hyt : Real.exp (-2 * β) ≤ t) (ha : 0 ≤ a)
    (hsM : (486 : ℝ) ^ 2 * fib (dvd_slabX (dvd_refl (n : ℕ))) * (t * Real.exp (81 * (a + 1))) ≤ 1 / 2)
    (hs2M : (486 : ℝ) ^ 2 * fib (dvd_slabX (dvd_two (dvd_refl (n : ℕ)))) * (t * Real.exp (81 * (a + 1))) ≤ 1 / 2)
    (s : Per n) (e : ZMod 2 × ZMod 2 × ZMod 2) :
    0 < cycleSum n β SectorProduct.ax0 SectorProduct.ax1 SectorProduct.ax2 s e n ∧
    0 < cycleSum n β SectorProduct.ax0 SectorProduct.ax1 SectorProduct.ax2 s e (2 * n) ∧
    2 * Real.log (cycleSum n β SectorProduct.ax0 SectorProduct.ax1 SectorProduct.ax2 s e n)
      - Real.log (cycleSum n β SectorProduct.ax0 SectorProduct.ax1 SectorProduct.ax2 s e (2 * n))
      ≤ (Real.exp (-2 * β) / t) ^ (((n : ℕ) - 5) / 2 + 2)
          * (2 * budget (fib (dvd_slabX (dvd_refl (n : ℕ)))) n t a
            + budget (fib (dvd_slabX (dvd_two (dvd_refl (n : ℕ))))) n t a)
        + 2 * epsTail (fib (dvd_slabX (dvd_refl (n : ℕ)))) n (Real.exp (-2 * β)) t a
        + epsTail (fib (dvd_slabX (dvd_two (dvd_refl (n : ℕ))))) n (Real.exp (-2 * β)) t a := by
  set y := Real.exp (-2 * β) with hy_def
  have hy : 0 < y := Real.exp_pos _
  have h1 := dvd_refl (n : ℕ)
  have h2 := dvd_two h1
  have hsy : (486 : ℝ) ^ 2 * fib (dvd_slabX h1) * (y * Real.exp (81 * (a + 1))) ≤ 1 / 2 :=
    le_trans (by gcongr) hsM
  have hsy2 : (486 : ℝ) ^ 2 * fib (dvd_slabX h2) * (y * Real.exp (81 * (a + 1))) ≤ 1 / 2 :=
    le_trans (by gcongr) hs2M
  have H := log_sum_defect_le
    (sectorCycles (xsheetZ YM.timeAxis SectorProduct.ax0 (perCast YM.timeAxis (rest_slabX n n) SectorProduct.ax0 s))
      (xsheetZ YM.timeAxis SectorProduct.ax1 (perCast YM.timeAxis (rest_slabX n n) SectorProduct.ax1 s))
      (xsheetZ YM.timeAxis SectorProduct.ax2 (perCast YM.timeAxis (rest_slabX n n) SectorProduct.ax2 s)) e)
    (sectorCycles (xsheetZ YM.timeAxis SectorProduct.ax0
        (perCast YM.timeAxis (rest_slabX n (2 * n)) SectorProduct.ax0 s))
      (xsheetZ YM.timeAxis SectorProduct.ax1 (perCast YM.timeAxis (rest_slabX n (2 * n)) SectorProduct.ax1 s))
      (xsheetZ YM.timeAxis SectorProduct.ax2 (perCast YM.timeAxis (rest_slabX n (2 * n)) SectorProduct.ax2 s)) e)
    (card_sector_double n n s e) (by rw [card_sector_slab]; positivity)
    (xG (slabX n n) y) (xG (slabX n (2 * n)) y)
    (fun τ _ => xG_pos (dvd_slabX h1) hy ha hsy τ) (fun τ _ => xG_pos (dvd_slabX h2) hy ha hsy2 τ)
    (L₁ := Real.log (xG (slabX n n) y 0)) (L₂ := Real.log (xG (slabX n (2 * n)) y 0))
    (fun τ hτ => log_xG_sub_le h1 hy hyt ha hsM (mem_filter.mp hτ).1)
    (fun τ hτ => log_xG_sub_le h2 hy hyt ha hs2M (mem_filter.mp hτ).1)
  obtain ⟨hp1, hp2, hd⟩ := H
  have hT := time_defect_le_self hn hy hyt ha hsM hs2M
  refine ⟨hp1, hp2, ?_⟩
  unfold cycleSum
  refine hd.trans ?_
  have := (le_abs_self _).trans hT
  linarith

/-- **With the kernel sizes `1` and `2`**: under `2 · 486² t e^{81(a+1)} ≤ 1/2`, `n ≥ 5`, `y = e^{−2β} ≤ t`,
`2 log S_e(n) − log S_e(2n) ≤ (y/t)^{(n−5)/2+2} (2 budget(1) + budget(2)) + 2 epsTail(1) + epsTail(2)`, both sums
positive. -/
theorem cycleSum_defect_le' {n : Side} (hn : 5 ≤ (n : ℕ)) {β t a : ℝ} (hyt : Real.exp (-2 * β) ≤ t) (ha : 0 ≤ a)
    (hs : (486 : ℝ) ^ 2 * 2 * (t * Real.exp (81 * (a + 1))) ≤ 1 / 2)
    (s : Per n) (e : ZMod 2 × ZMod 2 × ZMod 2) :
    0 < cycleSum n β SectorProduct.ax0 SectorProduct.ax1 SectorProduct.ax2 s e n ∧
    0 < cycleSum n β SectorProduct.ax0 SectorProduct.ax1 SectorProduct.ax2 s e (2 * n) ∧
    2 * Real.log (cycleSum n β SectorProduct.ax0 SectorProduct.ax1 SectorProduct.ax2 s e n)
      - Real.log (cycleSum n β SectorProduct.ax0 SectorProduct.ax1 SectorProduct.ax2 s e (2 * n))
      ≤ (Real.exp (-2 * β) / t) ^ (((n : ℕ) - 5) / 2 + 2) * (2 * budget 1 n t a + budget 2 n t a)
        + 2 * epsTail 1 n (Real.exp (-2 * β)) t a + epsTail 2 n (Real.exp (-2 * β)) t a := by
  have ht : 0 ≤ t := (Real.exp_pos _).le.trans hyt
  have f1 := fib_self (dvd_refl (n : ℕ))
  have f2 := fib_double (dvd_two (dvd_refl (n : ℕ)))
  have hs1 : (486 : ℝ) ^ 2 * fib (dvd_slabX (dvd_refl (n : ℕ))) * (t * Real.exp (81 * (a + 1))) ≤ 1 / 2 := by
    rw [f1]; push_cast
    have : 0 ≤ t * Real.exp (81 * (a + 1)) := by positivity
    nlinarith
  have hs2 : (486 : ℝ) ^ 2 * fib (dvd_slabX (dvd_two (dvd_refl (n : ℕ)))) * (t * Real.exp (81 * (a + 1)))
      ≤ 1 / 2 := by
    rw [f2]; push_cast; exact hs
  have H := cycleSum_defect_le hn hyt ha hs1 hs2 s e
  rw [f1, f2] at H
  exact H

end YangMills.CycleDefect
