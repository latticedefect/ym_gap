import YMGap.SectorSum
import YMGap.JointFlux

/-!
# The pairs split by the joint flux sectors, on any kernel (2026-11-19)

## Where this comes from

Tom, 2026-11-19: "Yes, build it" (the transfer form of their pairs by sectors). `FluxCost.closed_sector` shows that
the cyclic integral of `N + 1` copies of a sector kernel is the flux sector `Z_e`, by moving the twists of the cycle
onto one slot (`FluxCost.closedF_twisted`). The same move works for a cycle of **different** kernels, as long as each
is invariant under the twists; the cycle of the reflected pair, `P*, Tᵘ, P, Tᵛ`, is such a cycle when the slab kernel
`P` is invariant as well as `heat`. Then the pair is the sum over the joint sectors of the same cycle with every kernel
replaced by its sector kernel.

## What is here

* `lastTw k φ`: the family `k` with its last kernel followed by `φ`. **`closedF_twisted_gen`**: a cycle of invariant
  kernels, the `i`-th followed by the twist `κ^{s_i}`, is the cycle with `κ^{Σ s_i}` after the last kernel.
* **`sum_sector_closedF`**: `Σ_e closedF (k_i ↦ sector ρ k_i e) = closedF k` for invariant continuous kernels.
* `op_invariant`, **`op_sector`**: `op (sector ρ P e) = sector ρ (op P) e` for an invariant `P`.
* **`sum_joint_closedF`**: the same for the joint sectors of three commuting twists (`JointFlux.jointKernel`);
  `op_joint`.
* **`sum_joint_pair`**: `Σ_e closed (op P_e :: T_eᵘ ++ P_e :: T_eᵛ) = closed (op P :: Tᵘ ++ P :: Tᵛ)`,
  `T_e`, `P_e` the joint sector kernels.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.SectorKernel

open MeasureTheory Filter Function
open YM YM.TimeKernel YM.Analysis
open YangMills.FluxSectors YangMills.FluxCost YangMills.JointFlux
open scoped Topology BigOperators ComplexOrder

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X] [CompactSpace X]
  [SecondCountableTopology X] {μ : Measure X} [IsFiniteMeasure μ] {q : ℕ} [NeZero q]

/-- The family `k` with its last kernel followed by the map `φ`. -/
def lastTw {N : ℕ} (k : Fin (N + 1) → K X) (φ : X → X) : Fin (N + 1) → K X :=
  Fin.snoc (α := fun _ => K X) (fun i => k i.castSucc) (tw (k (Fin.last N)) φ)

lemma lastTw_zero (ρ : Twists μ q) {N : ℕ} (k : Fin (N + 1) → K X) : lastTw k (ρ.act 0) = k := by
  funext i
  induction i using Fin.lastCases with
  | last =>
    unfold lastTw
    rw [Fin.snoc_last]
    funext x y
    simp [tw, ρ.act_zero]
  | cast j =>
    unfold lastTw
    rw [Fin.snoc_castSucc]

/-- **The twists of a cycle of invariant kernels add up.** -/
theorem closedF_twisted_gen (ρ : Twists μ q) {N : ℕ} (k : Fin (N + 1) → K X) (h : ∀ i, Invariant ρ (k i))
    (s : Fin (N + 1) → ZMod q) :
    closedF μ (fun i => tw (k i) (ρ.act (s i))) = closedF μ (lastTw k (ρ.act (∑ i, s i))) := by
  rw [closedF_change μ _ (fun i => ρ.equiv (offset s i)) (fun i => ρ.preserves _)]
  unfold lastTw
  congr 1
  funext i x y
  induction i using Fin.lastCases with
  | last =>
    simp only [Twists.equiv_apply, tw, finRotate_last, Fin.snoc_last, offset_zero, ρ.act_zero]
    rw [(h (Fin.last N)).shift, offset_last]
  | cast j =>
    have hr : finRotate (N + 1) j.castSucc = j.succ := by
      ext
      rw [coe_finRotate_of_ne_last (Fin.castSucc_ne_last j)]
      simp
    simp only [Twists.equiv_apply, tw, hr, Fin.snoc_castSucc]
    rw [← ρ.act_add, offset_succ, add_sub_cancel, h j.castSucc]

/-- **The sectors of a cycle of invariant kernels add up to the cycle**: `Σ_e closedF (k_i ↦ (k_i)_e) = closedF k`. -/
theorem sum_sector_closedF (ρ : Twists μ q) {N : ℕ} (k : Fin (N + 1) → K X) (h : ∀ i, Invariant ρ (k i))
    (hc : ∀ i, Continuous (uncurry (k i))) :
    ∑ e : ZMod q, closedF μ (fun i => sector ρ (k i) e) = closedF μ k := by
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hsec : ∀ e : ZMod q, closedF μ (fun i => sector ρ (k i) e)
      = (q : ℂ)⁻¹ * ∑ r : ZMod q, chi q (-(r * e)) * closedF μ (lastTw k (ρ.act r)) := by
    intro e
    set c : ZMod q → ℂ := fun s => (q : ℂ)⁻¹ * chi q (-(s * e)) with hcdef
    have hexp : ∀ p : Fin (N + 1) → X, cycle (fun i => sector ρ (k i) e) p
        = ∑ s : Fin (N + 1) → ZMod q, (∏ i, c (s i)) * cycle (fun i => tw (k i) (ρ.act (s i))) p := by
      intro p
      unfold cycle sector
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← Finset.prod_mul_distrib]
      rfl
    unfold closedF
    simp_rw [hexp]
    rw [integral_finsetSum _ (fun s _ => ((cont_cycle _ fun i => tw_cont (ρ := ρ) (hc i) (s i)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).const_mul _)]
    simp_rw [integral_const_mul]
    have hA : ∀ s : Fin (N + 1) → ZMod q,
        ∫ p, cycle (fun i => tw (k i) (ρ.act (s i))) p ∂(Measure.pi fun _ : Fin (N + 1) => μ)
          = closedF μ (lastTw k (ρ.act (∑ i, s i))) := fun s => closedF_twisted_gen ρ k h s
    simp_rw [hA]
    have hP : ∀ s : Fin (N + 1) → ZMod q,
        ∏ i, c (s i) = (q : ℂ)⁻¹ ^ (N + 1) * chi q (-((∑ i, s i) * e)) := by
      intro s
      simp only [hcdef]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 1
      rw [Finset.sum_mul, ← Finset.sum_neg_distrib, chi_sum]
    simp_rw [hP, mul_assoc]
    rw [← Finset.mul_sum, sum_tuple_sum (fun r => chi q (-(r * e)) * closedF μ (lastTw k (ρ.act r)))]
    have hpow : (q : ℂ)⁻¹ ^ (N + 1) * (q : ℂ) ^ N = (q : ℂ)⁻¹ := by
      rw [pow_succ, inv_pow]
      field_simp
    rw [← mul_assoc, hpow]
    rfl
  simp_rw [hsec]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [← Finset.sum_mul, sum_chi_neg, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq' Finset.univ (0 : ZMod q), if_pos (Finset.mem_univ _), ← mul_assoc, inv_mul_cancel₀ hq,
    one_mul, lastTw_zero ρ k]

/-- The adjoint of an invariant kernel is invariant. -/
lemma op_invariant (ρ : Twists μ q) {P : K X} (h : Invariant ρ P) : Invariant ρ (op P) := by
  intro k x y
  unfold op
  rw [h]

/-- **The adjoint of a sector kernel is the sector kernel of the adjoint.** -/
lemma op_sector (ρ : Twists μ q) {P : K X} (h : Invariant ρ P) (e : ZMod q) :
    op (sector ρ P e) = sector ρ (op P) e := by
  funext x y
  simp only [op, sector, star_sum]
  rw [← Equiv.sum_comp (Equiv.neg (ZMod q))]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hP : P y (ρ.act (-k) x) = P (ρ.act k y) x := by
    rw [← h k y (ρ.act (-k) x), ρ.act_act_neg]
  simp only [Equiv.neg_apply, star_mul', chi_star, hP, star_inv₀, star_natCast]
  congr 3
  ring

variable (ρ₀ ρ₁ ρ₂ : Twists μ q)

/-- **The joint sectors of a cycle of invariant kernels add up to the cycle.** -/
theorem sum_joint_closedF (hc₀₁ : Commutes ρ₀ ρ₁) (hc₀₂ : Commutes ρ₀ ρ₂) (hc₁₂ : Commutes ρ₁ ρ₂) {N : ℕ}
    (k : Fin (N + 1) → K X) (h₀ : ∀ i, Invariant ρ₀ (k i)) (h₁ : ∀ i, Invariant ρ₁ (k i))
    (h₂ : ∀ i, Invariant ρ₂ (k i)) (hc : ∀ i, Continuous (uncurry (k i))) :
    ∑ e : ZMod q × ZMod q × ZMod q, closedF μ (fun i => jointKernel ρ₀ ρ₁ ρ₂ (k i) e) = closedF μ k := by
  have step2 : ∀ e₀ e₁ : ZMod q, ∑ e₂ : ZMod q, closedF μ (fun i => jointKernel ρ₀ ρ₁ ρ₂ (k i) (e₀, e₁, e₂))
      = closedF μ (fun i => kernel₂ ρ₀ ρ₁ (k i) e₀ e₁) := fun e₀ e₁ =>
    sum_sector_closedF ρ₂ (fun i => kernel₂ ρ₀ ρ₁ (k i) e₀ e₁)
      (fun i => sector_invariant hc₁₂ (sector_invariant hc₀₂ (h₂ i) e₀) e₁)
      (fun i => sector_cont (sector_cont (hc i) e₀) e₁)
  have step1 : ∀ e₀ : ZMod q, ∑ e₁ : ZMod q, closedF μ (fun i => kernel₂ ρ₀ ρ₁ (k i) e₀ e₁)
      = closedF μ (fun i => sector ρ₀ (k i) e₀) := fun e₀ =>
    sum_sector_closedF ρ₁ (fun i => sector ρ₀ (k i) e₀) (fun i => sector_invariant hc₀₁ (h₁ i) e₀)
      (fun i => sector_cont (hc i) e₀)
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, step2, step1]
  exact sum_sector_closedF ρ₀ k h₀ hc

/-- The adjoint of a joint sector kernel is the joint sector kernel of the adjoint. -/
lemma op_joint (hc₀₁ : Commutes ρ₀ ρ₁) (hc₀₂ : Commutes ρ₀ ρ₂) (hc₁₂ : Commutes ρ₁ ρ₂) {P : K X}
    (h₀ : Invariant ρ₀ P) (h₁ : Invariant ρ₁ P) (h₂ : Invariant ρ₂ P) (e : ZMod q × ZMod q × ZMod q) :
    op (jointKernel ρ₀ ρ₁ ρ₂ P e) = jointKernel ρ₀ ρ₁ ρ₂ (op P) e := by
  unfold jointKernel kernel₂
  rw [op_sector ρ₂ (sector_invariant hc₁₂ (sector_invariant hc₀₂ h₂ _) _), op_sector ρ₁ (sector_invariant hc₀₁ h₁ _),
    op_sector ρ₀ h₀]

/-- **The reflected pair split by the joint sectors**: with `T` and `P` invariant under three commuting twists, the
cycle `P*, Tᵘ, P, Tᵛ` is the sum over the joint sectors of the same cycle of their sector kernels. -/
theorem sum_joint_pair (hc₀₁ : Commutes ρ₀ ρ₁) (hc₀₂ : Commutes ρ₀ ρ₂) (hc₁₂ : Commutes ρ₁ ρ₂) {T P : K X}
    (hT₀ : Invariant ρ₀ T) (hT₁ : Invariant ρ₁ T) (hT₂ : Invariant ρ₂ T)
    (hP₀ : Invariant ρ₀ P) (hP₁ : Invariant ρ₁ P) (hP₂ : Invariant ρ₂ P)
    (hTc : Continuous (uncurry T)) (hPc : Continuous (uncurry P)) (u v : ℕ) :
    ∑ e : ZMod q × ZMod q × ZMod q, closed μ (op (jointKernel ρ₀ ρ₁ ρ₂ P e) ::
        (List.replicate u (jointKernel ρ₀ ρ₁ ρ₂ T e) ++ jointKernel ρ₀ ρ₁ ρ₂ P e
          :: List.replicate v (jointKernel ρ₀ ρ₁ ρ₂ T e)))
      = closed μ (op P :: (List.replicate u T ++ P :: List.replicate v T)) := by
  set L : List (K X) := op P :: (List.replicate u T ++ P :: List.replicate v T) with hLdef
  have hmem : ∀ K ∈ L, K = op P ∨ K = P ∨ K = T := by
    intro K hK
    simp only [hLdef, List.mem_cons, List.mem_append, List.mem_replicate] at hK
    rcases hK with h | ⟨_, h⟩ | h | ⟨_, h⟩
    exacts [Or.inl h, Or.inr (Or.inr h), Or.inr (Or.inl h), Or.inr (Or.inr h)]
  have hinv : ∀ ρ : Twists μ q, Invariant ρ T → Invariant ρ P → ∀ i, Invariant ρ (L.get i) := by
    intro ρ hT hP i
    rcases hmem _ (List.get_mem L i) with h | h | h <;> rw [h]
    exacts [op_invariant ρ hP, hP, hT]
  have hcont : ∀ i, Continuous (uncurry (L.get i)) := by
    intro i
    rcases hmem _ (List.get_mem L i) with h | h | h <;> rw [h]
    exacts [YangMills.BrickPairs.op_possible hPc, hPc, hTc]
  have hL : ∀ e : ZMod q × ZMod q × ZMod q, op (jointKernel ρ₀ ρ₁ ρ₂ P e) ::
      (List.replicate u (jointKernel ρ₀ ρ₁ ρ₂ T e) ++ jointKernel ρ₀ ρ₁ ρ₂ P e
        :: List.replicate v (jointKernel ρ₀ ρ₁ ρ₂ T e))
      = List.ofFn (fun i => jointKernel ρ₀ ρ₁ ρ₂ (L.get i) e) := by
    intro e
    rw [show (fun i => jointKernel ρ₀ ρ₁ ρ₂ (L.get i) e) = (fun K => jointKernel ρ₀ ρ₁ ρ₂ K e) ∘ L.get from rfl,
      ← List.map_ofFn, List.ofFn_get, hLdef, op_joint ρ₀ ρ₁ ρ₂ hc₀₁ hc₀₂ hc₁₂ hP₀ hP₁ hP₂]
    simp [List.map_replicate]
  simp_rw [hL, closed_ofFn]
  exact sum_joint_closedF ρ₀ ρ₁ ρ₂ hc₀₁ hc₀₂ hc₁₂ L.get (hinv ρ₀ hT₀ hP₀) (hinv ρ₁ hT₁ hP₁) (hinv ρ₂ hT₂ hP₂) hcont

end YangMills.SectorKernel
