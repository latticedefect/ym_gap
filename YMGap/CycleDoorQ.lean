import YMGap.CycleDoor
import YMGap.TimeCoverQ
import YMGap.CycleCountQ
import YMGap.SectorProductQ

/-!
# The `ℤ_q` half of the block door, along every family (2026-11-24)

## Where this comes from

Tom, 2026-11-24: "The ℤ_q gas (#1)", step (E) of `scratch_zqsectors/PLAN.md`, the last. `SectorProductQ`'s door at
the block products `G₀ × ℤ_q` asks two halves along every family (`BlockHalvesQ`): the time defect of `G₀` at `w₁ β`,
and for the `ℤ_q` sectors at `w₂ β` the cycle sums positive at the periods `n`, `2n` with
`2 log S_e(n) − log S_e(2n) ≤ e^{−ΔP}`. This file proves the second half for every `q`; the door then asks only the
first. It is the `ℤ_q` form of `CycleDefect` and `CycleDoor`.

## What is proved

* **`cycleSum_defect_leQ`**, `cycleSum_defect_leQ'`: from the record's `CycleDefect.log_sum_defect_le` with
  `SmallExactQ.log_xGq_sub_le`, `TimeCoverQ.time_defect_le_selfQ` and the counts of `CycleCountQ`, both cycle sums are
  positive and `2 log S_e(n) − log S_e(2n) ≤ (y_q/t)^{(n−5)/2+2} (2 budget + budget) + 2 epsTail + epsTail`.
* **`cycle_input_atQ`**: for `n ≥ 5`, `√y_q(β) ≤ e^{−500}` and `P ≤ n`, the bound is at most `e^{−P}` (with
  `t = √y_q`, so `y_q/t = t`; the numerics are the record's `cycle_input_at`).
* `re_chi_lt_one` (`Re χ(a) < 1` for `a ≠ 0`, from `ZMod.injective_stdAddChar`), `yq_pos`, **`tendsto_yq`**
  (`y_q(β) → 0`), `eventually_yq_small`.
* **`eventually_beta_ge`**: along every family with `Makes` and a `Final`, the coupling eventually exceeds every bound
  (their running `bar + slope · scale`, `MixingExponent.running_at_cutoff`, `eventually_scale_ge`, `slope > 0` at a
  simple core). So no explicit coupling constant is needed, and every `q` is covered.
* **`cycleInputQ`**: the `ℤ_q` half of `BlockHalvesQ` along every family, with `Δ = 1`, for every `q`
  (`cycleInputQ_two` for `q ≥ 2`; at `q = 1` every cycle sum is `1`, `cycleSumQ_one`).
* `TimeHalfQ` (the time half, open), **`blockHalvesQ_of_time`**, **`jointExistenceWithGapAt_of_time`**: the terminal
  at a simple `G₀ × ℤ_q` from the time defect of `G₀` alone; `BlockTimeInput`, `blockZqInput_of_time`; **the door
  `jointExistenceWithGap_of_blockTime`**: the terminal from the connected terminal, `SOInput₂`, `BlockTimeInput` and
  `ComponentsOffBlock`. It puts `QGas`, `SmallExactQ`, `TimeCoverQ`, `CycleCountQ` and this file on a route.

## What is open

`TimeHalfQ`: along every family returned for a simple `G₀ × ℤ_q` at penalty one, the time defect of `G₀` at `w₁ β`
falling like `e^{−ΔP}`. That is the connected-type input, line A's start; the `ℤ_q` sectors no longer ask anything.
The simplicity of `gaugeProd G₀ (ZqG q)` is a hypothesis here; `BlockSimple` proves it is equivalent to that of `G₀`
(`isSimple_prod_iff`), so `SO(3) × ℤ_q` is simple for every `q`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.CycleDoorQ

open Finset Filter
open YM YM.Lattice YM.Slice
open YangMills.TorusLattice YangMills.SectorTorus YangMills.SectorCycles YangMills.SectorCyclesQ
open YangMills.SignedGasReady YangMills.SignedTail YangMills.TimeCover YangMills.CycleCount YangMills.CycleDefect
open YangMills.CycleDoor YangMills.FluxSectors YangMills.BlockProduct
open SectorProduct (ax0 ax1 ax2)

variable {q : ℕ} [NeZero q]

/-! ## 1. The cycle-sum defect of a `ℤ_q` sector -/

/-- **The cycle-sum defect of a `ℤ_q` sector**: for `n ≥ 5`, `y_q(β) ≤ t` and the readiness at `t` on
`(n; n, n, n)` and `(2n; n, n, n)`, both cycle sums are positive and
`2 log S_e(n) − log S_e(2n) ≤ (y_q/t)^{(n−5)/2+2} (2 budget(K_n) + budget(K_{2n})) + 2 epsTail(K_n) + epsTail(K_{2n})`. -/
theorem cycleSum_defect_leQ [Fact (1 < q)] {n : Side} (hn : 5 ≤ (n : ℕ)) {β t a : ℝ} (hy : 0 < QGas.yq q β)
    (hyt : QGas.yq q β ≤ t) (ha : 0 ≤ a)
    (hsM : (486 : ℝ) ^ 2 * fib (dvd_slabX (dvd_refl (n : ℕ))) * (t * Real.exp (81 * (a + 1))) ≤ 1 / 2)
    (hs2M : (486 : ℝ) ^ 2 * fib (dvd_slabX (dvd_two (dvd_refl (n : ℕ)))) * (t * Real.exp (81 * (a + 1))) ≤ 1 / 2)
    (s : Per n) (e : ZMod q × ZMod q × ZMod q) :
    0 < cycleSumQ q n β ax0 ax1 ax2 s e n ∧ 0 < cycleSumQ q n β ax0 ax1 ax2 s e (2 * n) ∧
    2 * Real.log (cycleSumQ q n β ax0 ax1 ax2 s e n) - Real.log (cycleSumQ q n β ax0 ax1 ax2 s e (2 * n))
      ≤ (QGas.yq q β / t) ^ (((n : ℕ) - 5) / 2 + 2)
          * (2 * budget (fib (dvd_slabX (dvd_refl (n : ℕ)))) n t a
            + budget (fib (dvd_slabX (dvd_two (dvd_refl (n : ℕ))))) n t a)
        + 2 * epsTail (fib (dvd_slabX (dvd_refl (n : ℕ)))) n (QGas.yq q β) t a
        + epsTail (fib (dvd_slabX (dvd_two (dvd_refl (n : ℕ))))) n (QGas.yq q β) t a := by
  have h1 := dvd_refl (n : ℕ)
  have h2 := dvd_two h1
  have hsy : (486 : ℝ) ^ 2 * fib (dvd_slabX h1) * (QGas.yq q β * Real.exp (81 * (a + 1))) ≤ 1 / 2 :=
    le_trans (by gcongr) hsM
  have hsy2 : (486 : ℝ) ^ 2 * fib (dvd_slabX h2) * (QGas.yq q β * Real.exp (81 * (a + 1))) ≤ 1 / 2 :=
    le_trans (by gcongr) hs2M
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have H := log_sum_defect_le
    (sectorCyclesQ (xsheetQ q YM.timeAxis ax0 (perCast YM.timeAxis (rest_slabX n n) ax0 s))
      (xsheetQ q YM.timeAxis ax1 (perCast YM.timeAxis (rest_slabX n n) ax1 s))
      (xsheetQ q YM.timeAxis ax2 (perCast YM.timeAxis (rest_slabX n n) ax2 s)) e)
    (sectorCyclesQ (xsheetQ q YM.timeAxis ax0 (perCast YM.timeAxis (rest_slabX n (2 * n)) ax0 s))
      (xsheetQ q YM.timeAxis ax1 (perCast YM.timeAxis (rest_slabX n (2 * n)) ax1 s))
      (xsheetQ q YM.timeAxis ax2 (perCast YM.timeAxis (rest_slabX n (2 * n)) ax2 s)) e)
    (CycleCountQ.card_sector_doubleQ n n s e) (by rw [CycleCountQ.card_sector_slabQ]; positivity)
    (fun τ => (xGq q (slabX n n) β τ).re) (fun τ => (xGq q (slabX n (2 * n)) β τ).re)
    (fun τ _ => QGas.xGq_pos (dvd_slabX h1) hy ha hsy τ) (fun τ _ => QGas.xGq_pos (dvd_slabX h2) hy ha hsy2 τ)
    (L₁ := Real.log (xGq q (slabX n n) β 0).re) (L₂ := Real.log (xGq q (slabX n (2 * n)) β 0).re)
    (fun τ hτ => SmallExactQ.log_xGq_sub_le h1 hy hyt ha hsM (mem_filter.mp hτ).1)
    (fun τ hτ => SmallExactQ.log_xGq_sub_le h2 hy hyt ha hs2M (mem_filter.mp hτ).1)
  obtain ⟨hp1, hp2, hd⟩ := H
  have hT := TimeCoverQ.time_defect_le_selfQ hn hy hyt ha hsM hs2M
  have e1 : ∀ M : Side, cycleSumQ q n β ax0 ax1 ax2 s e M
      = ∑ τ ∈ sectorCyclesQ (xsheetQ q YM.timeAxis ax0 (perCast YM.timeAxis (rest_slabX n M) ax0 s))
          (xsheetQ q YM.timeAxis ax1 (perCast YM.timeAxis (rest_slabX n M) ax1 s))
          (xsheetQ q YM.timeAxis ax2 (perCast YM.timeAxis (rest_slabX n M) ax2 s)) e, (xGq q (slabX n M) β τ).re := by
    intro M; unfold cycleSumQ; rw [Complex.re_sum]
  rw [e1 n, e1 (2 * n)]
  refine ⟨hp1, hp2, hd.trans ?_⟩
  have := (le_abs_self _).trans hT
  linarith

/-- **With the kernel sizes `1` and `2`.** -/
theorem cycleSum_defect_leQ' [Fact (1 < q)] {n : Side} (hn : 5 ≤ (n : ℕ)) {β t a : ℝ} (hy : 0 < QGas.yq q β)
    (hyt : QGas.yq q β ≤ t) (ha : 0 ≤ a) (hs : (486 : ℝ) ^ 2 * 2 * (t * Real.exp (81 * (a + 1))) ≤ 1 / 2)
    (s : Per n) (e : ZMod q × ZMod q × ZMod q) :
    0 < cycleSumQ q n β ax0 ax1 ax2 s e n ∧ 0 < cycleSumQ q n β ax0 ax1 ax2 s e (2 * n) ∧
    2 * Real.log (cycleSumQ q n β ax0 ax1 ax2 s e n) - Real.log (cycleSumQ q n β ax0 ax1 ax2 s e (2 * n))
      ≤ (QGas.yq q β / t) ^ (((n : ℕ) - 5) / 2 + 2) * (2 * budget 1 n t a + budget 2 n t a)
        + 2 * epsTail 1 n (QGas.yq q β) t a + epsTail 2 n (QGas.yq q β) t a := by
  have ht : 0 ≤ t := hy.le.trans hyt
  have f1 := fib_self (dvd_refl (n : ℕ))
  have f2 := fib_double (dvd_two (dvd_refl (n : ℕ)))
  have hs1 : (486 : ℝ) ^ 2 * fib (dvd_slabX (dvd_refl (n : ℕ))) * (t * Real.exp (81 * (a + 1))) ≤ 1 / 2 := by
    rw [f1]; push_cast
    have : 0 ≤ t * Real.exp (81 * (a + 1)) := by positivity
    nlinarith
  have hs2 : (486 : ℝ) ^ 2 * fib (dvd_slabX (dvd_two (dvd_refl (n : ℕ)))) * (t * Real.exp (81 * (a + 1)))
      ≤ 1 / 2 := by
    rw [f2]; push_cast; exact hs
  have H := cycleSum_defect_leQ hn hy hyt ha hs1 hs2 s e
  rw [f1, f2] at H
  exact H

/-! ## 2. At one torus -/

/-- **The `ℤ_q` input at one torus**: for `n ≥ 5`, `√y_q(β) ≤ e^{−500}` and `P ≤ n`, for every sheet coordinate
and sector the cycle sums are positive at the periods `n`, `2n`, and `2 log S_e(n) − log S_e(2n) ≤ e^{−P}`. -/
theorem cycle_input_atQ [Fact (1 < q)] {n : Side} (hn : 5 ≤ (n : ℕ)) {β : ℝ} (hy : 0 < QGas.yq q β)
    (hsm : Real.sqrt (QGas.yq q β) ≤ Real.exp (-500)) {P : ℕ} (hP : P ≤ (n : ℕ))
    (s : Per n) (e : ZMod q × ZMod q × ZMod q) :
    0 < cycleSumQ q n β ax0 ax1 ax2 s e n ∧ 0 < cycleSumQ q n β ax0 ax1 ax2 s e (2 * n) ∧
    2 * Real.log (cycleSumQ q n β ax0 ax1 ax2 s e n) - Real.log (cycleSumQ q n β ax0 ax1 ax2 s e (2 * n))
      ≤ Real.exp (-(1 * (P : ℝ))) := by
  set T := Real.sqrt (QGas.yq q β) with hTdef
  have hTpos : 0 < T := Real.sqrt_pos.mpr hy
  have hT0 : 0 ≤ T := hTpos.le
  have hT1 : T ≤ 1 := hsm.trans (Real.exp_le_one_iff.mpr (by norm_num))
  have hyT2 : QGas.yq q β = T * T := (Real.mul_self_sqrt hy.le).symm
  have hyt : QGas.yq q β ≤ T := by rw [hyT2]; exact mul_le_of_le_one_left hT0 hT1
  have hyT : QGas.yq q β / T = T := by rw [hyT2]; field_simp
  have hu : T * Real.exp (81 * (0 + 1)) ≤ (1 / 2) ^ 20 := by
    have h1 : T * Real.exp (81 * (0 + 1)) ≤ Real.exp (-((20 : ℕ) : ℝ)) := by
      calc T * Real.exp (81 * (0 + 1)) ≤ Real.exp (-500) * Real.exp (81 * (0 + 1)) :=
            mul_le_mul_of_nonneg_right hsm (Real.exp_pos _).le
        _ = Real.exp (-500 + 81 * (0 + 1)) := (Real.exp_add _ _).symm
        _ ≤ _ := Real.exp_le_exp.mpr (by push_cast; norm_num)
    exact h1.trans (exp_neg_nat_le 20)
  have hu0 : 0 ≤ T * Real.exp (81 * (0 + 1)) := by positivity
  have hs : (486 : ℝ) ^ 2 * 2 * (T * Real.exp (81 * (0 + 1))) ≤ 1 / 2 := by
    have h3 : (486 : ℝ) ^ 2 * 2 * (1 / 2) ^ 20 ≤ 1 / 2 := by norm_num
    calc (486 : ℝ) ^ 2 * 2 * (T * Real.exp (81 * (0 + 1))) ≤ (486 : ℝ) ^ 2 * 2 * (1 / 2) ^ 20 := by gcongr
      _ ≤ 1 / 2 := h3
  have hγ4 : ∀ K : ℕ, K ≤ 2 → 4 * (972 * (K : ℝ) * (T * Real.exp (81 * (0 + 1)))) ≤ 1 := by
    intro K hK
    have hK' : (K : ℝ) ≤ 2 := by exact_mod_cast hK
    have h5 : (1 / 2 : ℝ) ^ 20 = 1 / 1048576 := by norm_num
    rw [h5] at hu
    have : (K : ℝ) * (T * Real.exp (81 * (0 + 1))) ≤ 2 * (1 / 1048576) :=
      mul_le_mul hK' hu hu0 (by norm_num)
    have e : 4 * (972 * (K : ℝ) * (T * Real.exp (81 * (0 + 1))))
        = 3888 * ((K : ℝ) * (T * Real.exp (81 * (0 + 1)))) := by ring
    rw [e]
    exact (mul_le_mul_of_nonneg_left this (by norm_num)).trans (by norm_num)
  obtain ⟨p1, p2, hd⟩ := cycleSum_defect_leQ' hn hy hyt le_rfl hs s e
  refine ⟨p1, p2, hd.trans ?_⟩
  rw [hyT, epsTail_eq, epsTail_eq, hyT]
  set N4 := ((n : ℕ) : ℝ) ^ 4 with hN4
  have b1 := budget_le (by norm_num : 1 ≤ 2) n hT0 hs
  have b2 := budget_le (le_refl 2) n hT0 hs
  have b0 : ∀ K : ℕ, K ≤ 2 → 0 ≤ budget K n T 0 := by
    intro K hK
    unfold budget
    have : 0 ≤ (1 - 4 * (972 * (K : ℝ) * (T * Real.exp (81 * (0 + 1)))))⁻¹ :=
      inv_nonneg.mpr (by linarith [hγ4 K hK])
    positivity
  have b10 := b0 1 (by norm_num)
  have b20 := b0 2 le_rfl
  set m := ((n : ℕ) - 5) / 2 + 2 with hm
  have hmn : m ≤ (n : ℕ) := by omega
  have h2m : (n : ℕ) ≤ 2 * m + 2 := by omega
  have hTm : T ^ (n : ℕ) ≤ T ^ m := pow_le_pow_of_le_one hT0 hT1 hmn
  have hTm0 : 0 ≤ T ^ m := pow_nonneg hT0 _
  have hN40 : 0 ≤ N4 := by positivity
  have step1 : T ^ m * (2 * budget 1 n T 0 + budget 2 n T 0) + 2 * (2 * T ^ (n : ℕ) * budget 1 n T 0)
      + 2 * T ^ (n : ℕ) * budget 2 n T 0 ≤ 9 * N4 * T ^ m := by
    have e1 : T ^ m * budget 1 n T 0 ≤ T ^ m * N4 := mul_le_mul_of_nonneg_left b1 hTm0
    have e2 : T ^ m * budget 2 n T 0 ≤ T ^ m * N4 := mul_le_mul_of_nonneg_left b2 hTm0
    have e3 : T ^ (n : ℕ) * budget 1 n T 0 ≤ T ^ m * N4 := mul_le_mul hTm b1 b10 hTm0
    have e4 : T ^ (n : ℕ) * budget 2 n T 0 ≤ T ^ m * N4 := mul_le_mul hTm b2 b20 hTm0
    nlinarith
  refine step1.trans ?_
  have hnr : ((n : ℕ) : ℝ) ≤ Real.exp ((n : ℕ) : ℝ) := by linarith [Real.add_one_le_exp ((n : ℕ) : ℝ)]
  have hN4e : N4 ≤ Real.exp (4 * ((n : ℕ) : ℝ)) := by
    rw [hN4, show (4 : ℝ) * ((n : ℕ) : ℝ) = ((4 : ℕ) : ℝ) * ((n : ℕ) : ℝ) by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) hnr 4
  have h9 : (9 : ℝ) ≤ Real.exp 9 := by linarith [Real.add_one_le_exp (9 : ℝ)]
  have hTe : T ^ m ≤ Real.exp ((m : ℝ) * (-500)) := by
    rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ hT0 hsm m
  have hmR : ((n : ℕ) : ℝ) ≤ 2 * (m : ℝ) + 2 := by exact_mod_cast h2m
  have hnR : (5 : ℝ) ≤ ((n : ℕ) : ℝ) := by exact_mod_cast hn
  have hPR : (P : ℝ) ≤ ((n : ℕ) : ℝ) := by exact_mod_cast hP
  calc 9 * N4 * T ^ m ≤ Real.exp 9 * Real.exp (4 * ((n : ℕ) : ℝ)) * Real.exp ((m : ℝ) * (-500)) := by
        gcongr
    _ = Real.exp (9 + 4 * ((n : ℕ) : ℝ) + (m : ℝ) * (-500)) := by rw [← Real.exp_add, ← Real.exp_add]
    _ ≤ Real.exp (-(1 * (P : ℝ))) := by
        apply Real.exp_le_exp.mpr
        have hm0 : (0 : ℝ) ≤ m := by positivity
        nlinarith

/-! ## 3. The single-face weight goes to zero -/

lemma re_chi_lt_one {a : ZMod q} (ha : a ≠ 0) : (chi q a).re < 1 := by
  have hne : chi q a ≠ 1 := fun h =>
    ha (ZMod.injective_stdAddChar (h.trans (AddChar.map_zero_eq_one _).symm))
  have hn : ‖chi q a‖ = 1 := AddChar.norm_apply _ _
  by_contra hge
  push Not at hge
  have hre : (chi q a).re = ‖chi q a‖ := le_antisymm (Complex.re_le_norm _) (by rw [hn]; exact hge)
  have h0 := (Complex.nonneg_iff.mp (Complex.re_eq_norm.mp hre))
  apply hne
  apply Complex.ext
  · rw [hre, hn, Complex.one_re]
  · rw [← h0.2, Complex.one_im]

lemma yq_pos [Fact (1 < q)] (β : ℝ) : 0 < QGas.yq q β :=
  sum_pos (fun a _ => QGas.wq_pos β a) ⟨1, mem_filter.mpr ⟨mem_univ _, one_ne_zero⟩⟩

lemma tendsto_yq : Tendsto (QGas.yq q) atTop (nhds 0) := by
  have h : Tendsto (fun β => ∑ a ∈ univ.filter (fun a : ZMod q => a ≠ 0), wq q β a) atTop
      (nhds (∑ _a ∈ univ.filter (fun a : ZMod q => a ≠ 0), (0 : ℝ))) := by
    refine tendsto_finset_sum _ fun a ha => ?_
    have hc : 0 < 1 - (chi q a).re := sub_pos.mpr (re_chi_lt_one (mem_filter.mp ha).2)
    have h1 : Tendsto (fun β : ℝ => β * (1 - (chi q a).re)) atTop atTop := tendsto_id.atTop_mul_const hc
    have h2 : Tendsto (fun β : ℝ => -β * (1 - (chi q a).re)) atTop atBot := by
      simpa [neg_mul] using h1
    exact Real.tendsto_exp_atBot.comp h2
  rw [sum_const_zero] at h
  exact h

lemma eventually_yq_small : ∀ᶠ β in atTop, Real.sqrt (QGas.yq q β) ≤ Real.exp (-500) := by
  have h := (tendsto_order.1 (tendsto_yq (q := q))).2 _ (Real.exp_pos (-1000))
  filter_upwards [h] with β hβ
  have e : Real.exp (-1000) = Real.exp (-500) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  calc Real.sqrt (QGas.yq q β) ≤ Real.sqrt (Real.exp (-1000)) := Real.sqrt_le_sqrt hβ.le
    _ = Real.exp (-500) := by rw [e, Real.sqrt_sq (Real.exp_pos _).le]

/-! ## 4. Along the family -/

/-- **The family's coupling exceeds every bound eventually** (their running coupling `bar + slope · scale`, the
scale divergent, `slope > 0` at a simple core). -/
lemma eventually_beta_ge {g : GaugeGroup} (hg : g.IsSimple) {C : YM.Family g.core} (hm : C.Makes)
    {o : YM.Extraction.Order} {S : YM.Table C.book} (F : YM.Spec.Final C o S) (B : ℝ) :
    ∀ᶠ x in o.fuse, B ≤ C.beta x.1 x.2 := by
  have hsl := YM.Gauge.slopeConstant_pos (GaugeGroup.coreSimple hg)
  have hbar := ReferenceCoupling.final_bar_gt F
  set sl := g.core.slopeConstant with hsldef
  filter_upwards [MixingExponent.running_at_cutoff hm o (half_pos hsl),
    MixingExponent.eventually_scale_ge C o (2 * |B| / sl)] with x hx hs
  have h1 := (abs_le.mp hx).1
  rw [MixingExponent.hatBeta_eq] at h1
  have h2 : 2 * |B| ≤ C.S.scale x.1 * sl := (div_le_iff₀ hsl).mp hs
  have h3 := le_abs_self B
  nlinarith

/-- **The `ℤ_q` cycle sums at `w₂ β` along every family**, for `q ≥ 2`: with `Δ = 1`, eventually along `o.fuse`,
for every sheet coordinate and sector, positive at `n` and `2n` with `2 log S_e(n) − log S_e(2n) ≤ e^{−P}`. -/
theorem cycleInputQ_two [Fact (1 < q)] (G₀ : Gauge) (hg : (SectorProductQ.gaugeProd G₀ (ZqG q)).IsSimple)
    (C : YM.Family (prodGauge G₀ (ZqG q))) (hm : C.Makes) (o : YM.Extraction.Order) (S : YM.Table C.book)
    (F : YM.Spec.Final C o S) :
    ∃ Δ : ℝ, 0 < Δ ∧ ∀ᶠ x in o.fuse, ∀ (s : Per (C.side x.1 x.2)) (e : ZMod q × ZMod q × ZMod q),
      0 < cycleSumQ q (C.side x.1 x.2) (w₂ G₀ (ZqG q) * C.beta x.1 x.2) ax0 ax1 ax2 s e (C.side x.1 x.2) ∧
      0 < cycleSumQ q (C.side x.1 x.2) (w₂ G₀ (ZqG q) * C.beta x.1 x.2) ax0 ax1 ax2 s e (2 * C.side x.1 x.2) ∧
      2 * Real.log (cycleSumQ q (C.side x.1 x.2) (w₂ G₀ (ZqG q) * C.beta x.1 x.2) ax0 ax1 ax2 s e
          (C.side x.1 x.2))
        - Real.log (cycleSumQ q (C.side x.1 x.2) (w₂ G₀ (ZqG q) * C.beta x.1 x.2) ax0 ax1 ax2 s e
          (2 * C.side x.1 x.2))
        ≤ Real.exp (-(Δ * ((C.S.period x.2 : ℕ+) : ℕ))) := by
  have hw : 0 < w₂ G₀ (ZqG q) := by
    unfold w₂; apply div_pos <;> exact_mod_cast Nat.succ_pos _
  have htend : Tendsto (fun x : ℕ × ℕ => w₂ G₀ (ZqG q) * C.beta x.1 x.2) o.fuse atTop := by
    refine tendsto_atTop.2 fun B => ?_
    filter_upwards [eventually_beta_ge hg hm F (B / w₂ G₀ (ZqG q))] with x hx
    rw [div_le_iff₀ hw] at hx
    linarith
  refine ⟨1, one_pos, ?_⟩
  filter_upwards [YangMills.eventually_period_ge C o 5, htend.eventually (eventually_yq_small (q := q))] with x hx hsm s e
  have hPn := period_le_side C x.1 x.2
  exact cycle_input_atQ (by omega) (yq_pos _) hsm hPn s e

/-- At `q = 1` every cycle sum is `1`. -/
lemma cycleSumQ_one (n : Side) (β : ℝ) (i j l : Flat YM.timeAxis) (s : Per n) (e : ZMod 1 × ZMod 1 × ZMod 1)
    (M : Side) : cycleSumQ 1 n β i j l s e M = 1 := by
  have hu : ∀ f : XFace (slabX n M) → ZMod 1, f = 0 := fun f => Subsingleton.elim _ _
  have hsec : sectorCyclesQ (xsheetQ 1 YM.timeAxis i (perCast YM.timeAxis (rest_slabX n M) i s))
      (xsheetQ 1 YM.timeAxis j (perCast YM.timeAxis (rest_slabX n M) j s))
      (xsheetQ 1 YM.timeAxis l (perCast YM.timeAxis (rest_slabX n M) l s)) e = {0} := by
    ext τ
    rw [mem_singleton, hu τ]
    simp only [iff_true]
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, Matrix.mulVec_zero _⟩, ?_⟩
    exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  unfold cycleSumQ
  rw [hsec, sum_singleton]
  unfold xGq hatq closedWq
  rw [Finset.sum_eq_single (0 : XFace (slabX n M) → ZMod 1) (fun b _ hb => absurd (hu b) hb)
    (fun h => absurd (mem_univ _) h)]
  simp [Matrix.mulVec_zero, QGas.wq_zero]

/-- **The `ℤ_q` half of `BlockHalvesQ` along every family, for every `q`.** -/
theorem cycleInputQ (G₀ : Gauge) (q : ℕ) [NeZero q] (hg : (SectorProductQ.gaugeProd G₀ (ZqG q)).IsSimple)
    (C : YM.Family (prodGauge G₀ (ZqG q))) (hm : C.Makes) (o : YM.Extraction.Order) (S : YM.Table C.book)
    (F : YM.Spec.Final C o S) :
    ∃ Δ : ℝ, 0 < Δ ∧ ∀ᶠ x in o.fuse, ∀ (s : Per (C.side x.1 x.2)) (e : ZMod q × ZMod q × ZMod q),
      0 < cycleSumQ q (C.side x.1 x.2) (w₂ G₀ (ZqG q) * C.beta x.1 x.2) ax0 ax1 ax2 s e (C.side x.1 x.2) ∧
      0 < cycleSumQ q (C.side x.1 x.2) (w₂ G₀ (ZqG q) * C.beta x.1 x.2) ax0 ax1 ax2 s e (2 * C.side x.1 x.2) ∧
      2 * Real.log (cycleSumQ q (C.side x.1 x.2) (w₂ G₀ (ZqG q) * C.beta x.1 x.2) ax0 ax1 ax2 s e
          (C.side x.1 x.2))
        - Real.log (cycleSumQ q (C.side x.1 x.2) (w₂ G₀ (ZqG q) * C.beta x.1 x.2) ax0 ax1 ax2 s e
          (2 * C.side x.1 x.2))
        ≤ Real.exp (-(Δ * ((C.S.period x.2 : ℕ+) : ℕ))) := by
  rcases Nat.lt_or_ge 1 q with h | h
  · haveI : Fact (1 < q) := ⟨h⟩
    exact cycleInputQ_two G₀ hg C hm o S F
  · have h1 : q = 1 := by have := Nat.pos_of_ne_zero (NeZero.ne q); omega
    subst h1
    refine ⟨1, one_pos, Eventually.of_forall fun x s e => ?_⟩
    rw [cycleSumQ_one, cycleSumQ_one]
    refine ⟨one_pos, one_pos, ?_⟩
    rw [Real.log_one, mul_zero, sub_zero]
    exact (Real.exp_pos _).le

/-! ## 5. The door -/

/-- **The time half at `G₀ × ℤ_q`** (open): the time defect of `G₀` at `w₁ β` along every penalty-one family. -/
def TimeHalfQ (G₀ : Gauge) (q : ℕ) [NeZero q] : Prop :=
  ∀ C : YM.Family (prodGauge G₀ (ZqG q)), C.Makes → C.path.levels.clock.kernel.penalty = 1 →
    ∀ (o : YM.Extraction.Order) (S : YM.Table C.book), YM.Spec.Final C o S →
      ∃ Δ : ℝ, 0 < Δ ∧ ∀ᶠ x in o.fuse, SliceDoubling.defect (G := G₀) (n := C.side x.1 x.2) YM.timeAxis
        (w₁ G₀ (ZqG q) * C.beta x.1 x.2) (C.side x.1 x.2).val ≤ Real.exp (-(Δ * ((C.S.period x.2 : ℕ+) : ℕ)))

/-- **The two halves from the time half alone**: the `ℤ_q` half is `cycleInputQ`. -/
theorem blockHalvesQ_of_time (G₀ : Gauge) (q : ℕ) [NeZero q] (hg : (SectorProductQ.gaugeProd G₀ (ZqG q)).IsSimple)
    (h : TimeHalfQ G₀ q) : SectorProductQ.BlockHalvesQ G₀ q := fun C hm hp o S F =>
  ⟨h C hm hp o S F, cycleInputQ G₀ q hg C hm o S F⟩

/-- **The terminal at a simple `G₀ × ℤ_q` from the time defect of `G₀` alone.** -/
theorem jointExistenceWithGapAt_of_time (G₀ : Gauge) (q : ℕ) [NeZero q]
    (hg : (SectorProductQ.gaugeProd G₀ (ZqG q)).IsSimple) (h : TimeHalfQ G₀ q) :
    ConnectedStart.JointExistenceWithGapAt (SectorProductQ.gaugeProd G₀ (ZqG q)) :=
  SectorProductQ.jointExistenceWithGapAt_cyclesQ G₀ q hg (blockHalvesQ_of_time G₀ q hg h)

/-- **The input at the block products, reduced to the time halves** (open). -/
def BlockTimeInput : Prop :=
  ∀ (G₀ : Gauge) (q : ℕ) [NeZero q], (SectorProductQ.gaugeProd G₀ (ZqG q)).IsSimple → TimeHalfQ G₀ q

theorem blockZqInput_of_time (h : BlockTimeInput) : SectorProductQ.BlockZqInput :=
  fun G₀ q _ hg => blockHalvesQ_of_time G₀ q hg (h G₀ q hg)

/-- **The door**: the terminal from the connected terminal, the input at `SO(3) × ℤ/2`, the time halves at the
block products, and P4 off these groups. The `ℤ_q` cycle sums no longer ask anything. -/
theorem jointExistenceWithGap_of_blockTime (hc : ConnectedStart.JointExistenceWithGapConnected)
    (hs : SectorProductQ.SOInput₂) (hb : BlockTimeInput) (ho : SectorProductQ.ComponentsOffBlock) :
    JointExistenceWithGap :=
  SectorProductQ.jointExistenceWithGap_of_blockZq hc hs (blockZqInput_of_time hb) ho

end YangMills.CycleDoorQ
