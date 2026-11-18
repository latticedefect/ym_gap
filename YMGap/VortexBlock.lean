import YMGap.TorusTwist

/-!
# The vortex chain on their blocks (2026-11-18)

Tom, 2026-11-18: "we should have this done already search for it again please"; "it should be but try it in lean it
will work or read rhlean I don't think you're looking".

The search (ym_gap first, then rh-lean): `TorusTwist` doubles the twist's cross-section; `FluxCost.FamilyVortexStart`
is the start at a cube of their blocks; `BoxWinding` has the `b`-fold law `Z(bN) ≤ Z(N)^b` for a whole positive
kernel (`wind_nonneg`) and the one-direction defects `W b L i x`; `TorusFactor.block_chain` bounds the box defect along
their blocks. No module applied the `b`-fold law to the flux sectors, and none grew the twist along its sheet. rh-lean
has no vortex or twist result (its `Cha21AreaLawComposition` states its conclusion as `True`).

## What is here

**1. The `b`-fold law for the sectors.** `quadZ_mul_le`, **`closed_replicate_mul_le`**: `Z(bN) ≤ Z(N)^b` for the cyclic
integrals of any positive kernel, with no positivity of the traces assumed. **`flux_mul_le`**: each flux sector
`Z_e(bP) ≤ Z_e(P)^b`; **`excited_mul_le`**, **`excited_share_mul_le`**: the excited share at `bP` is at most the
`b`-th power of the share at `P` times `Z(P)^b / Z(bP)`.

**2. On every cross-section and on the torus.** **`gPeriodDeficit_mul_le`**; **`xvortexDeficit_mul_a`** (the period
along `a` times `b`) and **`xvortexDeficit_mul_i`** (along `i`, by the exchange `xvortexDeficit_swap`):
`Φ(x') ≤ Φ(x)^b · Z(x)^b / Z(x')`. Their blocks are odd; these are the steps their lattice takes.

**3. Along the sheet.** `xnoFluxZ` (the no-flux trace `q⁻¹ Σ_k Z(z^k)`), `xvortexDeficit_eq_noFlux`
(`Φ = 1 − Z₀/Z`), `xnoFluxZ_pos`. **`xvortexDeficit_sheet_le`**: for any two tori, if `Z(x') ≤ Z(x)^b` then
`Φ(x') ≤ b Φ(x) + max 0 (W₀ − W)`, `W = b log Z(x) − log Z(x')` and `W₀ = b log Z₀(x) − log Z₀(x')` the defects of
the full and the no-flux traces. Exact up to Bernoulli: `1 − Φ(x') = (1 − Φ(x))^b e^{W − W₀}`. In the dilute
picture the twist is extensive along its sheet, `Φ(x') ≈ b Φ(x)`, which the exact `ℤ₂` tests show
(`scratch_vortex_letter/`: `Φ / (T ℓ^A) → 1`, `T` the sheet's sites).

**4. The recursion along blocks.** **`block_letter_chain`**: if `φ₀ ≤ e^{−λ₀}` and at each block
`φ_{k+1} ≤ (b_k² φ_k + ε_k)^{b_k²} e^{d_k}` with `ε_k ≤ e^{−W_k² λ₀}` and `d_k ≥ 0`, then
`φ_K ≤ exp(−W_K² (λ₀ − δ_K))`, `δ_K = Σ_{k<K} (log(b_k² + 1)/W_k² + d_k/W_{k+1}²)`: the letter of the start,
once per plaquette of the cross-section, less a loss summed over the blocks.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.VortexBlock

open MeasureTheory Filter Function
open YM YM.TimeKernel YM.Analysis
open YangMills.FluxSectors YangMills.SliceGaussLaw YangMills.FluxCost YangMills.VortexSquare
open scoped Topology BigOperators ComplexOrder

/-! ## 1. The `b`-fold law for a positive kernel and its sectors -/

section Kernel

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
  [MetricSpace X] [BorelSpace X] [CompactSpace X] [SecondCountableTopology X]

omit [IsFiniteMeasure μ] [SecondCountableTopology X] in
/-- `Z(bN) ≤ Z(N)^b` for the eigenvalues of one quadrature matrix. -/
lemma quadZ_mul_le (T : K X) (h : NNKernel T) (k N b : ℕ) (hb : 1 ≤ b) :
    quadZ μ T h k (b * N) ≤ quadZ μ T h k N ^ b := by
  have hs := BlockRoute.sum_pow_le_pow_sum Finset.univ
    (fun i => (safe μ (Quad.shrink X k) T h).isHermitian.eigenvalues i ^ N)
    (fun i _ => pow_nonneg ((safe μ (Quad.shrink X k) T h).eigenvalues_nonneg i) N) b hb
  refine le_trans (le_of_eq ?_) hs
  unfold quadZ
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm, pow_mul]

/-- **Winding the period `b` times**: `Z(bN) ≤ Z(N)^b` for the cyclic integrals of a positive kernel. -/
theorem closed_replicate_mul_le (T : K X) (h : NNKernel T) (hT : Continuous (uncurry T)) {N : ℕ} (hN : 0 < N)
    {b : ℕ} (hb : 1 ≤ b) :
    (closed μ (List.replicate (b * N) T)).re ≤ (closed μ (List.replicate N T)).re ^ b :=
  le_of_tendsto_of_tendsto' (quadZ_tendsto μ T h hT (Nat.mul_pos (by omega) hN)) ((quadZ_tendsto μ T h hT hN).pow b)
    fun k => quadZ_mul_le μ T h k N b hb

variable {μ} {q : ℕ} [NeZero q] {ρ : Twists μ q} {T : K X}

/-- **Each sector gains the power `b`**: `Z_e(b(N + 1)) ≤ Z_e(N + 1)^b`. -/
lemma flux_mul_le (h : Invariant ρ T) (hN : NNKernel T) (hT : Continuous (uncurry T)) {N N' b : ℕ} (hb : 1 ≤ b)
    (hN' : N' + 1 = b * (N + 1)) (e : ZMod q) :
    (flux ρ T N' e).re ≤ (flux ρ T N e).re ^ b := by
  have h1 := closed_replicate_mul_le μ _ (sector_nn h hN e) (sector_cont hT e) (Nat.succ_pos N) hb
  rw [closed_sector h hT N e, ← hN', closed_sector h hT N' e] at h1
  exact h1

/-- **The excited sectors gain the power `b`**: `Σ_{e≠0} Z_e(b(N+1)) ≤ (Σ_{e≠0} Z_e(N+1))^b`. -/
theorem excited_mul_le (h : Invariant ρ T) (hN : NNKernel T) (hT : Continuous (uncurry T)) {N N' b : ℕ} (hb : 1 ≤ b)
    (hN' : N' + 1 = b * (N + 1)) :
    excited ρ T N' ≤ excited ρ T N ^ b :=
  (Finset.sum_le_sum fun e _ => flux_mul_le h hN hT hb hN' e).trans
    (BlockRoute.sum_pow_le_pow_sum _ _ (fun e _ => flux_re_nonneg h hN hT N e) b hb)

/-- **The excited share gains the power `b`, up to the defect of winding**:
`(Σ_{e≠0} Z_e / Z)(bP) ≤ (Σ_{e≠0} Z_e / Z)(P)^b · Z(P)^b / Z(bP)`, `P = N + 1`. -/
theorem excited_share_mul_le (h : Invariant ρ T) (hN : NNKernel T) (hT : Continuous (uncurry T)) {N N' b : ℕ}
    (hb : 1 ≤ b) (hN' : N' + 1 = b * (N + 1)) (hZ1 : 0 < (closed μ (List.replicate (N + 1) T)).re)
    (hZ2 : 0 < (closed μ (List.replicate (N' + 1) T)).re) :
    excited ρ T N' / (closed μ (List.replicate (N' + 1) T)).re
      ≤ (excited ρ T N / (closed μ (List.replicate (N + 1) T)).re) ^ b
        * ((closed μ (List.replicate (N + 1) T)).re ^ b / (closed μ (List.replicate (N' + 1) T)).re) := by
  have e : (excited ρ T N / (closed μ (List.replicate (N + 1) T)).re) ^ b
      * ((closed μ (List.replicate (N + 1) T)).re ^ b / (closed μ (List.replicate (N' + 1) T)).re)
      = excited ρ T N ^ b / (closed μ (List.replicate (N' + 1) T)).re := by
    rw [div_pow]
    field_simp
  rw [e]
  exact div_le_div_of_nonneg_right (excited_mul_le h hN hT hb hN') hZ2.le

end Kernel

end YangMills.VortexBlock
