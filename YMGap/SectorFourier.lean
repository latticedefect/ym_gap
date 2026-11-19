import YMGap.SectorProduct

/-!
# The joint flux sectors as character sums of twisted traces (2026-11-19)

## Where this comes from

Tom, 2026-11-19: "Yes, start them" (the `ℤ/2` sectors' time defects at weak coupling, the input left by
`SectorProduct`). The plan (`scratch_z2sectors/PLAN.md`): (A) a sector's partition function is a character sum of the
twisted partition functions of the four-dimensional torus `n³ × M`; (B) those are, for `ℤ/2`, sums over closed
plaquette fields with fixed fluxes; (C) each sector is a closed-polymer gas with characters on the wrapping polymers;
(D) the covering of the time circle of fibre two cancels the clusters that do not wrap in time; (E) the constants
cancel. This file is the first half of (A): the slice side.

## What is here

* **`closedF_sector`**: a cycle of invariant kernels, each replaced by its sector kernel, is
  `(1/q) Σ_r χ(−r e)` times the cycle with the twist `κʳ` after its last kernel (the step of
  `SectorKernel.sum_sector_closedF`, kept as a lemma).
* `tw_tw`, `tw_sector`: twists compose, and commute with taking sectors.
* **`twTrace_sector`**: `Tr(φ (T P_e)^{N+1}) = (1/q) Σ_r χ(−r e) Tr(φ κʳ T^{N+1})`.
* **`joint_fourier`**: the cyclic integral of `N + 1` copies of the joint sector kernel is
  `(1/q³) Σ_r χ(−(r₀e₀ + r₁e₁ + r₂e₂))` times the twisted trace with `κ₂^{r₂} κ₁^{r₁} κ₀^{r₀}`.

## Not here

The other half of (A): the twisted traces with three sheets as the twisted partition functions of the torus
`n³ × M` (`TorusTwist.xtwistZ_eq_twTrace` has one sheet), and (B)–(E).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.SectorFourier

open MeasureTheory Filter Function
open YM YM.TimeKernel YM.Analysis
open YangMills.FluxSectors YangMills.FluxCost YangMills.JointFlux YangMills.SectorKernel
open scoped Topology BigOperators ComplexOrder

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X] [CompactSpace X]
  [SecondCountableTopology X] {μ : Measure X} [IsFiniteMeasure μ] {q : ℕ} [NeZero q]

/-- **A cycle of sector kernels as a character sum of twisted cycles.** -/
theorem closedF_sector (ρ : Twists μ q) {N : ℕ} (k : Fin (N + 1) → K X) (h : ∀ i, Invariant ρ (k i))
    (hc : ∀ i, Continuous (uncurry (k i))) (e : ZMod q) :
    closedF μ (fun i => sector ρ (k i) e)
      = (q : ℂ)⁻¹ * ∑ r : ZMod q, chi q (-(r * e)) * closedF μ (lastTw k (ρ.act r)) := by
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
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

/-- Twists compose. -/
lemma tw_tw (T : K X) (φ ψ : X → X) : tw (tw T φ) ψ = tw T (φ ∘ ψ) := rfl

/-- Taking sectors commutes with a twist that commutes with the action. -/
lemma tw_sector (ρ : Twists μ q) (T : K X) (φ : X → X) (hφ : ∀ k y, φ (ρ.act k y) = ρ.act k (φ y)) (e : ZMod q) :
    tw (sector ρ T e) φ = sector ρ (tw T φ) e := by
  funext x y
  unfold tw sector
  refine Finset.sum_congr rfl fun k _ => ?_
  show _ = _ * T x (φ (ρ.act k y))
  rw [hφ]

/-- A twist commuting with the action keeps an invariant kernel invariant after it. -/
lemma invariant_tw (ρ : Twists μ q) {T : K X} (h : Invariant ρ T) (φ : X → X)
    (hφ : ∀ k y, φ (ρ.act k y) = ρ.act k (φ y)) : Invariant ρ (tw T φ) := by
  intro k x y
  unfold tw
  rw [hφ, h]

/-- **The twisted trace of a sector kernel**: `Tr(φ (T P_e)^{N+1}) = (1/q) Σ_r χ(−r e) Tr(φ κʳ T^{N+1})`, for a
continuous kernel `T` invariant under the twists and a continuous twist `φ` commuting with them. -/
theorem twTrace_sector (ρ : Twists μ q) {T : K X} (h : Invariant ρ T) (hT : Continuous (uncurry T))
    (φ : X → X) (hφc : Continuous φ) (hφ : ∀ k y, φ (ρ.act k y) = ρ.act k (φ y)) (N : ℕ) (e : ZMod q) :
    twTrace μ (sector ρ T e) φ N
      = (q : ℂ)⁻¹ * ∑ r : ZMod q, chi q (-(r * e)) * twTrace μ T (φ ∘ ρ.act r) N := by
  set k : Fin (N + 1) → K X := Fin.snoc (α := fun _ => K X) (fun _ : Fin N => T) (tw T φ) with hkdef
  have hk : ∀ i, Invariant ρ (k i) := by
    intro i
    induction i using Fin.lastCases with
    | last => rw [hkdef, Fin.snoc_last]; exact invariant_tw ρ h φ hφ
    | cast j => rw [hkdef, Fin.snoc_castSucc]; exact h
  have hkc : ∀ i, Continuous (uncurry (k i)) := by
    intro i
    induction i using Fin.lastCases with
    | last => rw [hkdef, Fin.snoc_last]; exact hT.comp (continuous_fst.prodMk (hφc.comp continuous_snd))
    | cast j => rw [hkdef, Fin.snoc_castSucc]; exact hT
  have hL : twTrace μ (sector ρ T e) φ N = closedF μ (fun i => sector ρ (k i) e) := by
    unfold twTrace
    congr 1
    funext i
    induction i using Fin.lastCases with
    | last => rw [Fin.snoc_last, hkdef, Fin.snoc_last, tw_sector ρ T φ hφ e]
    | cast j => rw [Fin.snoc_castSucc, hkdef, Fin.snoc_castSucc]
  have hR : ∀ r : ZMod q, closedF μ (lastTw k (ρ.act r)) = twTrace μ T (φ ∘ ρ.act r) N := by
    intro r
    unfold twTrace lastTw
    congr 1
    funext i
    induction i using Fin.lastCases with
    | last => rw [Fin.snoc_last, Fin.snoc_last, hkdef, Fin.snoc_last, tw_tw]
    | cast j => rw [Fin.snoc_castSucc, Fin.snoc_castSucc, hkdef, Fin.snoc_castSucc]
  rw [hL, closedF_sector ρ k hk hkc e]
  simp_rw [hR]

variable (ρ₀ ρ₁ ρ₂ : Twists μ q)

/-- **The joint sector as a character sum of twisted traces**: `Z_e(N + 1) = (1/q³) Σ_r χ(−(r₀e₀ + r₁e₁ + r₂e₂))
Tr(κ₂^{r₂} κ₁^{r₁} κ₀^{r₀} T^{N+1})`. -/
theorem joint_fourier {T : K X} (h : Triple ρ₀ ρ₁ ρ₂ T) (N : ℕ) (e : ZMod q × ZMod q × ZMod q) :
    closed μ (List.replicate (N + 1) (jointKernel ρ₀ ρ₁ ρ₂ T e))
      = (q : ℂ)⁻¹ * ∑ r₂ : ZMod q, chi q (-(r₂ * e.2.2)) * ((q : ℂ)⁻¹ * ∑ r₁ : ZMod q, chi q (-(r₁ * e.2.1))
        * ((q : ℂ)⁻¹ * ∑ r₀ : ZMod q, chi q (-(r₀ * e.1))
          * twTrace μ T ((ρ₂.act r₂ ∘ ρ₁.act r₁) ∘ ρ₀.act r₀) N)) := by
  have hc₂₁ : ∀ (k k' : ZMod q) y, (ρ₂.act k') (ρ₁.act k y) = ρ₁.act k (ρ₂.act k' y) :=
    fun k k' y => (h.c₁₂ k k' y).symm
  rw [← twTrace_id, show (id : X → X) = ρ₂.act 0 from funext fun y => (ρ₂.act_zero y).symm]
  unfold jointKernel
  rw [twTrace_sector ρ₂ (h.inv_k₂ e.1 e.2.1) (h.cont_k₂ e.1 e.2.1) _ (ρ₂.cont 0)
    (fun k y => by rw [← ρ₂.act_add, ← ρ₂.act_add, add_comm]) N e.2.2]
  refine congrArg _ (Finset.sum_congr rfl fun r₂ _ => ?_)
  unfold kernel₂
  rw [twTrace_sector ρ₁ (h.inv_s₀ e.1) (h.cont_s₀ e.1) _ ((ρ₂.cont 0).comp (ρ₂.cont r₂))
    (fun k y => by simp only [Function.comp, ρ₂.act_zero]; exact hc₂₁ k r₂ y) N e.2.1]
  refine congrArg _ (congrArg _ (Finset.sum_congr rfl fun r₁ _ => ?_))
  rw [twTrace_sector ρ₀ h.inv₀ h.cont _ (((ρ₂.cont 0).comp (ρ₂.cont r₂)).comp (ρ₁.cont r₁))
    (fun k y => by
      simp only [Function.comp, ρ₂.act_zero]
      rw [← h.c₀₁ k r₁ y, ← h.c₀₂ k r₂ (ρ₁.act r₁ y)]) N e.1]
  rw [show ρ₂.act 0 ∘ ρ₂.act r₂ = ρ₂.act r₂ from funext fun y => ρ₂.act_zero _]

end YangMills.SectorFourier
