import YMGap.CycleDefect

/-!
# The `ℤ/2` input of the door at `SO(3) × ℤ/2`, along every family (2026-11-20)

## Where this comes from

Step (E) of `scratch_z2sectors/PLAN.md`, the last one. `SectorCycles.jointExistenceWithGapAt₂_cycles` gives the
terminal at `SO(3) × ℤ/2` from two inputs along every family their construction returns: the time defect of
`SO(3) ⊕ 1₄`, and for the `ℤ/2` sectors at `4β/7` the cycle sums positive at the periods `n`, `2n` with
`2 log S_e(n) − log S_e(2n) ≤ e^{−ΔP}`. This file proves the second input; the door then asks only the first.

## What is proved

* `exp_neg_nat_le`, `budget_le`, `epsTail_eq`: `e^{−k} ≤ 2^{−k}`; under readiness the budget of their
  `Gas.absolute` at the kernel sizes `1, 2` is at most `n⁴`; `epsTail = 2 (y/t)^n budget`.
* **`cycle_input_at`**: at one torus, for `n ≥ 5`, `β ≥ 875` and every `P ≤ n`: for every sheet coordinate and
  sector, the cycle sums at `4β/7` are positive at `n` and `2n` and `2 log S_e(n) − log S_e(2n) ≤ e^{−P}`. With
  `t = e^{−4β/7}` (so `y/t = t`, `y = e^{−8β/7}`) `CycleDefect.cycleSum_defect_le'` gives at most `9 n⁴ t^m`,
  `m = (n−5)/2 + 2`, `2m + 2 ≥ n`, and `9 n⁴ t^m ≤ e^{9 + 4n − (4β/7) m} ≤ e^{−n}`.
* `beta_ge`: along every family with `Makes` and a `Final`, `C.beta N p ≥ 875` at every lattice (their band
  `β ≥ hatBeta/2`, `hatBeta = bar + slope · scale`, `bar > 6.5 · 10⁵` by `ReferenceCoupling.final_bar_gt`,
  `slope > 0` for the simple core); `period_le_side`: `C.S.period p ≤ C.side N p` (`side = period · denominator`).
* **`cycleInput₂`**: the second input of `jointExistenceWithGapAt₂_cycles`, with `Δ = 1`, for every family with
  `Makes`, any penalty, any order and `Final` (eventually along `o.fuse`, from `eventually_period_ge` at `5`).
* **`jointExistenceWithGapAt₂_of_SO`**: the terminal at `SO(3) × ℤ/2` from the time defect of `SO(3) ⊕ 1₄` alone.

## What is open

The first input: along every family returned for `SO(3) × ℤ/2` at penalty one, the time defect of `SO(3) ⊕ 1₄` at
the family's coupling falling like `e^{−ΔP}`. The `ℤ/2` sectors no longer ask anything.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.CycleDoor

open Finset Filter
open YM YM.Lattice YM.Slice
open YangMills.TorusLattice YangMills.SectorTorus YangMills.SectorCycles
open YangMills.SignedTail YangMills.TimeCover YangMills.CycleDefect

/-! ## Numbers -/

/-- `e^{−k} ≤ 2^{−k}`. -/
lemma exp_neg_nat_le (k : ℕ) : Real.exp (-(k : ℝ)) ≤ (1 / 2) ^ k := by
  have h1 : Real.exp (-1) ≤ 1 / 2 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) h2
  rw [show -(k : ℝ) = k * (-1) by ring, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le h1 _

/-- **The budget at the kernel sizes `1, 2` is at most `n⁴`** under the readiness `2 · 486² u ≤ 1/2`,
`u = t e^{81(a+1)}`. -/
lemma budget_le {K : ℕ} (hK : K ≤ 2) (n : Side) {t a : ℝ} (ht : 0 ≤ t)
    (hs : (486 : ℝ) ^ 2 * 2 * (t * Real.exp (81 * (a + 1))) ≤ 1 / 2) :
    budget K n t a ≤ ((n : ℕ) : ℝ) ^ 4 := by
  unfold budget
  set u := t * Real.exp (81 * (a + 1)) with hu
  have hu0 : 0 ≤ u := by positivity
  have hK' : (K : ℝ) ≤ 2 := by exact_mod_cast hK
  set γ := 972 * (K : ℝ) * u with hγ
  have hγ0 : 0 ≤ γ := by positivity
  have hγ1 : 5 * γ ≤ 1 := by
    have : γ ≤ 972 * 2 * u := by rw [hγ]; gcongr
    nlinarith
  have hq : γ * (1 - 4 * γ)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by linarith)]
    linarith
  have hn : (0 : ℝ) ≤ ((n.val ^ 4 : ℕ) : ℝ) := by positivity
  have e : ((n.val ^ 4 : ℕ) : ℝ) = ((n : ℕ) : ℝ) ^ 4 := by push_cast; rfl
  calc ((n.val ^ 4 : ℕ) : ℝ) * γ * (1 - 4 * γ)⁻¹ = ((n.val ^ 4 : ℕ) : ℝ) * (γ * (1 - 4 * γ)⁻¹) := by ring
    _ ≤ ((n.val ^ 4 : ℕ) : ℝ) * 1 := mul_le_mul_of_nonneg_left hq hn
    _ = ((n : ℕ) : ℝ) ^ 4 := by rw [mul_one, e]

lemma epsTail_eq (K : ℕ) (n : Side) (y t a : ℝ) : epsTail K n y t a = 2 * (y / t) ^ (n : ℕ) * budget K n t a := rfl

/-! ## At one torus -/

/-- **The `ℤ/2` input at one torus**: for `n ≥ 5`, `β ≥ 875` and `P ≤ n`, for every sheet coordinate and sector the
cycle sums at `4β/7` are positive at the periods `n`, `2n`, and `2 log S_e(n) − log S_e(2n) ≤ e^{−P}`. -/
theorem cycle_input_at {n : Side} (hn : 5 ≤ (n : ℕ)) {β : ℝ} (hβ : 875 ≤ β) {P : ℕ} (hP : P ≤ (n : ℕ))
    (s : Per n) (e : ZMod 2 × ZMod 2 × ZMod 2) :
    0 < cycleSum n (4 / 7 * β) SectorProduct.ax0 SectorProduct.ax1 SectorProduct.ax2 s e n ∧
    0 < cycleSum n (4 / 7 * β) SectorProduct.ax0 SectorProduct.ax1 SectorProduct.ax2 s e (2 * n) ∧
    2 * Real.log (cycleSum n (4 / 7 * β) SectorProduct.ax0 SectorProduct.ax1 SectorProduct.ax2 s e n)
      - Real.log (cycleSum n (4 / 7 * β) SectorProduct.ax0 SectorProduct.ax1 SectorProduct.ax2 s e (2 * n))
      ≤ Real.exp (-(1 * (P : ℝ))) := by
  set T := Real.exp (-(4 / 7 * β)) with hT
  have hT0 : 0 ≤ T := (Real.exp_pos _).le
  have hT1 : T ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hyt : Real.exp (-2 * (4 / 7 * β)) ≤ T := Real.exp_le_exp.mpr (by linarith)
  have hyT : Real.exp (-2 * (4 / 7 * β)) / T = T := by
    rw [hT, ← Real.exp_sub]; congr 1; ring
  have hu : T * Real.exp (81 * (0 + 1)) ≤ (1 / 2) ^ 20 := by
    have h1 : T * Real.exp (81 * (0 + 1)) ≤ Real.exp (-((20 : ℕ) : ℝ)) := by
      rw [hT, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by push_cast; linarith)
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
    have e : 4 * (972 * (K : ℝ) * (T * Real.exp (81 * (0 + 1)))) = 3888 * ((K : ℝ) * (T * Real.exp (81 * (0 + 1)))) := by
      ring
    rw [e]
    exact (mul_le_mul_of_nonneg_left this (by norm_num)).trans (by norm_num)
  obtain ⟨p1, p2, hd⟩ := cycleSum_defect_le' hn hyt le_rfl hs s e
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
    have e3 : T ^ (n : ℕ) * budget 1 n T 0 ≤ T ^ m * N4 :=
      mul_le_mul hTm b1 b10 hTm0
    have e4 : T ^ (n : ℕ) * budget 2 n T 0 ≤ T ^ m * N4 :=
      mul_le_mul hTm b2 b20 hTm0
    nlinarith
  refine step1.trans ?_
  -- `9 n⁴ T^m ≤ e^{9 + 4n − (4β/7) m} ≤ e^{−P}`
  have hnr : ((n : ℕ) : ℝ) ≤ Real.exp ((n : ℕ) : ℝ) := by linarith [Real.add_one_le_exp ((n : ℕ) : ℝ)]
  have hN4e : N4 ≤ Real.exp (4 * ((n : ℕ) : ℝ)) := by
    rw [hN4, show (4 : ℝ) * ((n : ℕ) : ℝ) = ((4 : ℕ) : ℝ) * ((n : ℕ) : ℝ) by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) hnr 4
  have h9 : (9 : ℝ) ≤ Real.exp 9 := by linarith [Real.add_one_le_exp (9 : ℝ)]
  have hTe : T ^ m = Real.exp ((m : ℝ) * (-(4 / 7 * β))) := by rw [hT, Real.exp_nat_mul]
  have hmR : ((n : ℕ) : ℝ) ≤ 2 * (m : ℝ) + 2 := by exact_mod_cast h2m
  have hnR : (5 : ℝ) ≤ ((n : ℕ) : ℝ) := by exact_mod_cast hn
  have hPR : (P : ℝ) ≤ ((n : ℕ) : ℝ) := by exact_mod_cast hP
  calc 9 * N4 * T ^ m ≤ Real.exp 9 * Real.exp (4 * ((n : ℕ) : ℝ)) * T ^ m := by
        gcongr
    _ = Real.exp (9 + 4 * ((n : ℕ) : ℝ) + (m : ℝ) * (-(4 / 7 * β))) := by
        rw [hTe, ← Real.exp_add, ← Real.exp_add]
    _ ≤ Real.exp (-(1 * (P : ℝ))) := by
        apply Real.exp_le_exp.mpr
        have hm0 : (0 : ℝ) ≤ m := by positivity
        nlinarith

/-! ## Along the family -/

/-- **The family's coupling is at least `875` at every lattice** (their band and the reference coupling). -/
lemma beta_ge {g : GaugeGroup} (hg : g.IsSimple) {C : YM.Family g.core} (hm : C.Makes) {o : YM.Extraction.Order}
    {S : YM.Table C.book} (F : YM.Spec.Final C o S) (N p : ℕ) : 875 ≤ C.beta N p := by
  have hb := (hm.wilson.represents N p N le_rfl).band.1
  have hs := MixingExponent.scale_nonneg C N
  have hhat := MixingExponent.hatBeta_eq C N
  have hbar := ReferenceCoupling.final_bar_gt F
  have hslope := YM.Gauge.slopeConstant_pos (GaugeGroup.coreSimple hg)
  show 875 ≤ C.path.β N p N
  rw [hhat] at hb
  nlinarith

/-- **The period is at most the side**: `side = period · denominator`. -/
lemma period_le_side {G : YM.Gauge} (C : YM.Family G) (N p : ℕ) :
    ((C.S.period p : ℕ+) : ℕ) ≤ ((C.side N p : ℕ+) : ℕ) := by
  show ((C.S.period p : ℕ+) : ℕ) ≤ ((C.S.period p * C.S.denominator N : ℕ+) : ℕ)
  rw [PNat.mul_coe]
  exact Nat.le_mul_of_pos_right _ (PNat.pos _)

/-- **The second input of `jointExistenceWithGapAt₂_cycles`, proved**: for every family with `Makes` and a `Final`,
with `Δ = 1`, eventually along `o.fuse`, for every sheet coordinate and every sector, the cycle sums at `4β/7` are
positive at the periods `n` and `2n` and `2 log S_e(n) − log S_e(2n) ≤ e^{−P}`. -/
theorem cycleInput₂ {g : GaugeGroup} (hg : g.IsSimple) (C : YM.Family g.core) (hm : C.Makes)
    (o : YM.Extraction.Order) (S : YM.Table C.book) (F : YM.Spec.Final C o S) :
    ∃ Δ : ℝ, 0 < Δ ∧ ∀ᶠ x in o.fuse, ∀ (s : Per (C.side x.1 x.2)) (e : ZMod 2 × ZMod 2 × ZMod 2),
      0 < cycleSum (C.side x.1 x.2) (4 / 7 * C.beta x.1 x.2) SectorProduct.ax0 SectorProduct.ax1
        SectorProduct.ax2 s e (C.side x.1 x.2) ∧
      0 < cycleSum (C.side x.1 x.2) (4 / 7 * C.beta x.1 x.2) SectorProduct.ax0 SectorProduct.ax1
        SectorProduct.ax2 s e (2 * C.side x.1 x.2) ∧
      2 * Real.log (cycleSum (C.side x.1 x.2) (4 / 7 * C.beta x.1 x.2) SectorProduct.ax0 SectorProduct.ax1
          SectorProduct.ax2 s e (C.side x.1 x.2))
        - Real.log (cycleSum (C.side x.1 x.2) (4 / 7 * C.beta x.1 x.2) SectorProduct.ax0 SectorProduct.ax1
          SectorProduct.ax2 s e (2 * C.side x.1 x.2))
        ≤ Real.exp (-(Δ * ((C.S.period x.2 : ℕ+) : ℕ))) := by
  refine ⟨1, one_pos, ?_⟩
  filter_upwards [YangMills.eventually_period_ge C o 5] with x hx s e
  have hPn := period_le_side C x.1 x.2
  exact cycle_input_at (by omega) (beta_ge hg hm F x.1 x.2) hPn s e

open YangMills.TwoComponent YangMills.SectorProduct in
/-- **The terminal at `SO(3) × ℤ/2` from the time defect of `SO(3) ⊕ 1₄` alone**: the `ℤ/2` input of
`jointExistenceWithGapAt₂_cycles` is `cycleInput₂`. -/
theorem jointExistenceWithGapAt₂_of_SO
    (h : ∀ C : YM.Family G₂, C.Makes → C.path.levels.clock.kernel.penalty = 1 →
      ∀ (o : YM.Extraction.Order) (S : YM.Table C.book), YM.Spec.Final C o S →
        ∃ Δ : ℝ, 0 < Δ ∧ ∀ᶠ x in o.fuse, SliceDoubling.defect (G := SO) (n := C.side x.1 x.2) YM.timeAxis
          (C.beta x.1 x.2) (C.side x.1 x.2).val ≤ Real.exp (-(Δ * ((C.S.period x.2 : ℕ+) : ℕ)))) :
    ConnectedStart.JointExistenceWithGapAt gauge₂ :=
  jointExistenceWithGapAt₂_cycles fun C hm hp o S F =>
    ⟨h C hm hp o S F, cycleInput₂ isSimple₂ C hm o S F⟩

end YangMills.CycleDoor
