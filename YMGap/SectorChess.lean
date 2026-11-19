import YMGap.SectorRatio
import YMGap.ChessRoute

/-!
# The excited part in every sector: the chessboard and the sectors' time defects (2026-11-19)

## Where this comes from

Tom, 2026-11-19: "Excited part" (the second half of the sector spectra, after `SectorRatio`). Line A bounds the
excited part of the pairs by Cauchy–Schwarz (`ChessThermal.thermal_sq_le`): `Θ² ≤ (tr((A*A)²)/z) · (Z(2P)/z) ·
p e^p`, `P` the remaining period, `p` the doubling defect at `2P`; for a slab that is a quarter of the torus `2P` is
the torus's own period, `tr((A*A)²)/z` tends to the chessboard expectation, and `p` to the time defect. The same
inequality holds in every sector, with the sector's matrices and spectrum; the sectors' four-fold traces add up to the
chessboard cycle (the kernel identity again) and each is nonnegative, so each is at most the chessboard
expectation, which their `familyChessBound` bounds along the family; `Z_e/Z ≤ 1`. So the excited part in every
sector vanishes when the sectors' time defects at the own period do: the same input as the ratio.

## What is here

* **`SectorQuad.thermal_sq_le`**: in every sector, `Θ_e² ≤ (tr((A_e*A_e)²)/z) · (Z_e(2P)/z) · p_e e^{p_e}`.
* `SectorQuad.specZ_eventually`: eventually the sector's spectrum is that of its matrix, so its traces are the
  matrix's.
* **`sum_joint_chess`**: `Σ_e closed (P_e*, P_e, P_e*, P_e) = closed (P*, P, P*, P)`.
* **`kernelSectorQuad_excited`**: for a slab that is a quarter of the torus, if in every sector
  `Ch_e · (Z_e/Z) · δ_e e^{δ_e} < (ε/N)²` (`N` the number of sectors) the excited part is eventually at most `ε`;
  **`kernelSectorQuad_excited_of_bound`**: it suffices that the chessboard is at most `B`, the sector defects at most
  `δ ≥ 0`, and `B δ e^δ < (ε/N)²`.
* **`brickSumRep_excited`**: on their kernel, for a quarter slab invariant under the twists: the chessboard is
  `chessOf D β b`.

## Not here

The quarter slab of the family, invariant under the twists (their `ChessRoute.quarterSlab` with the antipodal
sheets kept out of every stencil), and the door: `QuarterTwist`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.SectorChess

open Matrix Filter MeasureTheory Function
open YM YM.Slice YM.Slice.Time YM.TimeKernel YM.Analysis YM.Wilson YM.Lattice
open YangMills.TimeDefectRoute YangMills.TransferTrace YangMills.SliceGaussLaw YangMills.TraceConcentration
open YangMills.FluxSectors YangMills.FluxCost YangMills.JointFlux YangMills.SectorKernel YangMills.SectorSum
open YangMills.SectorBrick YangMills.BrickPairs YangMills.SectorRatio YangMills.ChessThermal
open scoped Topology ComplexOrder Matrix.Norms.Frobenius

/-! ## One sector -/

/-- **The excited part of one sector**: `Θ_e² ≤ (tr((A_e*A_e)²)/z) · (Z_e(2P)/z) · p_e e^{p_e}`, `P = R + 2k`. -/
theorem _root_.YangMills.SectorSum.SectorQuad.thermal_sq_le {N k : ℕ} {P0 P1 P2 : ℝ} (Q : SectorQuad N k P0 P1 P2)
    (e : Fin N) (j : ℕ) :
    thermalPart (Q.specE e j) (Q.wE e j) k Q.R ^ 2 ≤
      ((trace (star (Q.A e j) * Q.A e j * (star (Q.A e j) * Q.A e j))).re / Q.z j)
        * ((Q.specE e j).Z (2 * (Q.R + 2 * k)) / Q.z j)
        * ((Q.specE e j).p (2 * (Q.R + 2 * k)) * Real.exp ((Q.specE e j).p (2 * (Q.R + 2 * k)))) := by
  have hz := Q.z_pos j
  have hT0 : 0 ≤ (trace (star (Q.A e j) * Q.A e j * (star (Q.A e j) * Q.A e j))).re :=
    le_trans (Finset.sum_nonneg fun m _ => sq_nonneg _) (gram_diag_sq_le (Q.A e j))
  have hp0 := (Q.specE e j).p_nonneg (2 * (Q.R + 2 * k))
  have hZ0 : 0 ≤ (Q.specE e j).Z (2 * (Q.R + 2 * k)) / Q.z j := div_nonneg ((Q.specE e j).Z_pos _).le hz.le
  by_cases h : 0 < (trace (Q.H e j)).re
  · have hw : ∀ m n', Q.wE e j m n'
        = ‖conjB (Q.psd e j).1 (Q.A e j) n' m‖ ^ 2
          * ((Q.specE e j).lam (Q.specE e j).top ^ (Q.R + 2 * k) / Q.z j) := by
      intro m n'; unfold SectorQuad.wE; rw [if_pos h]; ring
    have h1 := thermalPart_sq_le (Q.specE e j) (Q.wE e j) k Q.R
    have hrow : ∑ m, (∑ n', Q.wE e j m n') ^ 2
        = ((Q.specE e j).lam (Q.specE e j).top ^ (Q.R + 2 * k) / Q.z j) ^ 2
          * ∑ m, (∑ n', ‖conjB (Q.psd e j).1 (Q.A e j) n' m‖ ^ 2) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp_rw [hw]
      rw [← Finset.sum_mul]
      ring
    have hT : ∑ m, (∑ n', ‖conjB (Q.psd e j).1 (Q.A e j) n' m‖ ^ 2) ^ 2
        ≤ (trace (star (Q.A e j) * Q.A e j * (star (Q.A e j) * Q.A e j))).re := by
      have h' := gram_diag_sq_le (conjB (Q.psd e j).1 (Q.A e j))
      rwa [trace_conjB_sq] at h'
    have hL2 : ((Q.specE e j).lam (Q.specE e j).top ^ (Q.R + 2 * k)) ^ 2 ≤ (Q.specE e j).Z (2 * (Q.R + 2 * k)) := by
      have h' := (Q.specE e j).top_pow_le_Z (2 * (Q.R + 2 * k))
      rwa [show (Q.specE e j).lam (Q.specE e j).top ^ (2 * (Q.R + 2 * k))
        = ((Q.specE e j).lam (Q.specE e j).top ^ (Q.R + 2 * k)) ^ 2 from by rw [← pow_mul, mul_comm]] at h'
    have hs := (Q.specE e j).s_le (2 * (Q.R + 2 * k))
    have hs0 := (Q.specE e j).s_nonneg (2 * (Q.R + 2 * k))
    calc thermalPart (Q.specE e j) (Q.wE e j) k Q.R ^ 2
        ≤ (∑ m, (∑ n', Q.wE e j m n') ^ 2) * (Q.specE e j).s (2 * (Q.R + 2 * k)) := h1
      _ = ((Q.specE e j).lam (Q.specE e j).top ^ (Q.R + 2 * k) / Q.z j) ^ 2
            * (∑ m, (∑ n', ‖conjB (Q.psd e j).1 (Q.A e j) n' m‖ ^ 2) ^ 2)
            * (Q.specE e j).s (2 * (Q.R + 2 * k)) := by rw [hrow]
      _ ≤ ((Q.specE e j).lam (Q.specE e j).top ^ (Q.R + 2 * k) / Q.z j) ^ 2
            * (trace (star (Q.A e j) * Q.A e j * (star (Q.A e j) * Q.A e j))).re
            * (Q.specE e j).s (2 * (Q.R + 2 * k)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT (sq_nonneg _)) hs0
      _ = ((trace (star (Q.A e j) * Q.A e j * (star (Q.A e j) * Q.A e j))).re / Q.z j)
            * (((Q.specE e j).lam (Q.specE e j).top ^ (Q.R + 2 * k)) ^ 2 / Q.z j)
            * (Q.specE e j).s (2 * (Q.R + 2 * k)) := by
          field_simp
      _ ≤ ((trace (star (Q.A e j) * Q.A e j * (star (Q.A e j) * Q.A e j))).re / Q.z j)
            * ((Q.specE e j).Z (2 * (Q.R + 2 * k)) / Q.z j)
            * ((Q.specE e j).p (2 * (Q.R + 2 * k)) * Real.exp ((Q.specE e j).p (2 * (Q.R + 2 * k)))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hL2 hz.le)
            (div_nonneg hT0 hz.le)) hs hs0 (mul_nonneg (div_nonneg hT0 hz.le) hZ0)
  · have hw0 : ∀ m n', Q.wE e j m n' = 0 := fun m n' => by unfold SectorQuad.wE; rw [if_neg h]
    have h0 : thermalPart (Q.specE e j) (Q.wE e j) k Q.R = 0 := by
      unfold thermalPart; simp [hw0]
    rw [h0, sq, zero_mul]
    exact mul_nonneg (mul_nonneg (div_nonneg hT0 hz.le) hZ0) (mul_nonneg hp0 (Real.exp_pos _).le)

/-- Eventually the sector's spectrum is that of its matrix, so its traces are the matrix's. -/
lemma _root_.YangMills.SectorSum.SectorQuad.specZ_eventually {N k : ℕ} {P0 P1 P2 : ℝ} (Q : SectorQuad N k P0 P1 P2)
    (e : Fin N) {M : ℕ} (hM : 0 < M) {Z₁ : ℝ}
    (h1 : Tendsto (fun j => (trace (Q.H e j ^ M)).re) atTop (𝓝 Z₁)) (hZ₁ : 0 < Z₁) :
    ∀ᶠ j in atTop, ∀ L : ℕ, (Q.specE e j).Z L = (trace (Q.H e j ^ L)).re := by
  have hev : ∀ᶠ j in atTop, 0 < (trace (Q.H e j ^ M)).re := h1.eventually (lt_mem_nhds hZ₁)
  filter_upwards [hev] with j hj L
  have htr : 0 < (trace (Q.H e j)).re := by
    by_contra hneg
    have h0 := eq_zero_of_trace (Q.psd e j) hneg
    rw [h0, zero_pow hM.ne'] at hj
    simp at hj
  have hS : Q.specE e j = specOf (Q.H e j) (Q.psd e j) htr := by unfold SectorQuad.specE; rw [dif_pos htr]
  rw [hS, specOf_Z]

/-! ## On any compact space -/

section Kernel

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
  [MetricSpace X] [BorelSpace X] [CompactSpace X] [SecondCountableTopology X] {q : ℕ} [NeZero q]
  (ρ₀ ρ₁ ρ₂ : Twists μ q)

/-- **The sectors' chessboard cycles add up to the chessboard cycle.** -/
theorem sum_joint_chess (hc₀₁ : Commutes ρ₀ ρ₁) (hc₀₂ : Commutes ρ₀ ρ₂) (hc₁₂ : Commutes ρ₁ ρ₂) {P : K X}
    (hP₀ : Invariant ρ₀ P) (hP₁ : Invariant ρ₁ P) (hP₂ : Invariant ρ₂ P) (hPc : Continuous (uncurry P)) :
    ∑ e : ZMod q × ZMod q × ZMod q, closed μ [op (jointKernel ρ₀ ρ₁ ρ₂ P e), jointKernel ρ₀ ρ₁ ρ₂ P e,
        op (jointKernel ρ₀ ρ₁ ρ₂ P e), jointKernel ρ₀ ρ₁ ρ₂ P e]
      = closed μ [op P, P, op P, P] := by
  set L : List (K X) := [op P, P, op P, P] with hLdef
  have hmem : ∀ K ∈ L, K = op P ∨ K = P := by
    intro K hK
    simp only [hLdef, List.mem_cons, List.not_mem_nil, or_false] at hK
    rcases hK with h | h | h | h
    exacts [Or.inl h, Or.inr h, Or.inl h, Or.inr h]
  have hinv : ∀ ρ : Twists μ q, Invariant ρ P → ∀ i, Invariant ρ (L.get i) := by
    intro ρ hP i
    rcases hmem _ (List.get_mem L i) with h | h <;> rw [h]
    exacts [op_invariant ρ hP, hP]
  have hcont : ∀ i, Continuous (uncurry (L.get i)) := by
    intro i
    rcases hmem _ (List.get_mem L i) with h | h <;> rw [h]
    exacts [YangMills.BrickPairs.op_possible hPc, hPc]
  have hL : ∀ e : ZMod q × ZMod q × ZMod q, [op (jointKernel ρ₀ ρ₁ ρ₂ P e), jointKernel ρ₀ ρ₁ ρ₂ P e,
      op (jointKernel ρ₀ ρ₁ ρ₂ P e), jointKernel ρ₀ ρ₁ ρ₂ P e]
      = List.ofFn (fun i => jointKernel ρ₀ ρ₁ ρ₂ (L.get i) e) := by
    intro e
    rw [show (fun i => jointKernel ρ₀ ρ₁ ρ₂ (L.get i) e) = (fun K => jointKernel ρ₀ ρ₁ ρ₂ K e) ∘ L.get from rfl,
      ← List.map_ofFn, List.ofFn_get, hLdef, op_joint ρ₀ ρ₁ ρ₂ hc₀₁ hc₀₂ hc₁₂ hP₀ hP₁ hP₂]
    simp
  simp_rw [hL, closed_ofFn]
  exact sum_joint_closedF ρ₀ ρ₁ ρ₂ hc₀₁ hc₀₂ hc₁₂ L.get (hinv ρ₀ hP₀) (hinv ρ₁ hP₁) (hinv ρ₂ hP₂) hcont

/-- A sector's chessboard cycle has nonnegative real part (the limit of `re tr((A*A)²) ≥ 0`). -/
lemma chess_sector_nonneg {P : K X} (hPc : Continuous (uncurry P)) (e : ZMod q × ZMod q × ZMod q) :
    0 ≤ (closed μ [op (jointKernel ρ₀ ρ₁ ρ₂ P e), jointKernel ρ₀ ρ₁ ρ₂ P e,
        op (jointKernel ρ₀ ρ₁ ρ₂ P e), jointKernel ρ₀ ρ₁ ρ₂ P e]).re := by
  have hPe : Continuous (uncurry (jointKernel ρ₀ ρ₁ ρ₂ P e)) := sector_cont (sector_cont (sector_cont hPc _) _) _
  have h := (Complex.continuous_re.tendsto _).comp (chess_trace_tendsto μ _ hPe)
  refine ge_of_tendsto h (Eventually.of_forall fun j => ?_)
  exact le_trans (Finset.sum_nonneg fun m _ => sq_nonneg _) (gram_diag_sq_le _)

/-- The number of joint sectors is positive. -/
lemma card_pos : 0 < Fintype.card (ZMod q × ZMod q × ZMod q) := Fintype.card_pos

/-- **The excited part of a transfer form by sectors, from the limits in every sector.** With `z ≡ Z`,
`M = 2(R + 2k)`, the traces of `H_eᴹ`, `H_e²ᴹ` tending to `Z₁ e, Z₂ e > 0` and the four-fold traces of `A_e` to
`Cₑ`: if in every sector `Cₑ/Z · Z₁ e/Z · δ_e e^{δ_e} < (ε/N)²`, `δ_e = 2 log Z₁ e − log Z₂ e`, the excited part is
eventually at most `ε`. -/
theorem _root_.YangMills.SectorSum.SectorQuad.excited_le {N k : ℕ} {P0 P1 P2 : ℝ} (Q : SectorQuad N k P0 P1 P2)
    (hk : 0 < k) {Z : ℝ} (hzZ : ∀ j, Q.z j = Z) {M : ℕ} (hMP : 2 * (Q.R + 2 * k) = M) (hN : 0 < N)
    (Z₁ Z₂ Ch : Fin N → ℝ)
    (h1 : ∀ e, Tendsto (fun j => (trace (Q.H e j ^ M)).re) atTop (𝓝 (Z₁ e)))
    (h2 : ∀ e, Tendsto (fun j => (trace (Q.H e j ^ (2 * M))).re) atTop (𝓝 (Z₂ e)))
    (hC : ∀ e, Tendsto (fun j => (trace (star (Q.A e j) * Q.A e j * (star (Q.A e j) * Q.A e j))).re) atTop
      (𝓝 (Ch e)))
    (hpos : ∀ e, 0 < Z₁ e ∧ 0 < Z₂ e) {ε : ℝ} (hε : 0 < ε)
    (hlt : ∀ e, Ch e / Z * (Z₁ e / Z) * ((2 * Real.log (Z₁ e) - Real.log (Z₂ e))
      * Real.exp (2 * Real.log (Z₁ e) - Real.log (Z₂ e))) < (ε / N) ^ 2) :
    ∀ᶠ j in atTop, (Q.toSumRep hk).excited j ≤ ε := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hM : 0 < M := by omega
  have hsec : ∀ e : Fin N, ∀ᶠ j in atTop, thermalPart (Q.specE e j) (Q.wE e j) k Q.R ≤ ε / N := by
    intro e
    have hZev := Q.specZ_eventually e hM (h1 e) (hpos e).1
    have hp : Tendsto (fun j => (Q.specE e j).p M) atTop (𝓝 (2 * Real.log (Z₁ e) - Real.log (Z₂ e))) := by
      have hlim := (((h1 e).log (hpos e).1.ne').const_mul 2).sub ((h2 e).log (hpos e).2.ne')
      refine hlim.congr' ?_
      filter_upwards [hZev] with j hj
      unfold Spectrum.p
      rw [hj M, hj (2 * M)]
    have hZt : Tendsto (fun j => (Q.specE e j).Z M / Q.z j) atTop (𝓝 (Z₁ e / Z)) := by
      refine ((h1 e).div_const Z).congr' ?_
      filter_upwards [hZev] with j hj
      rw [hj M, hzZ j]
    have hCh : Tendsto (fun j => (trace (star (Q.A e j) * Q.A e j * (star (Q.A e j) * Q.A e j))).re / Q.z j)
        atTop (𝓝 (Ch e / Z)) := by
      refine ((hC e).div_const Z).congr fun j => ?_
      rw [hzZ j]
    have hX := (hCh.mul hZt).mul (hp.mul hp.rexp)
    filter_upwards [hX.eventually (gt_mem_nhds (hlt e))] with j hj
    have hsq := Q.thermal_sq_le e j
    rw [hMP] at hsq
    have h0' : 0 ≤ thermalPart (Q.specE e j) (Q.wE e j) k Q.R :=
      thermalPart_nonneg _ _ (Q.wE_nonneg e j) _ _
    have hεN : 0 ≤ ε / N := div_nonneg hε.le hNpos.le
    exact le_of_lt (lt_of_pow_lt_pow_left₀ 2 hεN (hsq.trans_lt hj))
  filter_upwards [eventually_all.mpr hsec] with j hj
  show ∑ e, thermalPart (Q.specE e j) (Q.wE e j) k Q.R ≤ ε
  calc ∑ e, thermalPart (Q.specE e j) (Q.wE e j) k Q.R ≤ ∑ _e : Fin N, ε / N := Finset.sum_le_sum fun e _ => hj e
    _ = ε := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp

/-- **The excited part of the transfer form by sectors, for a quarter slab.** If in every sector
`Ch_e · (Z_e(M)/Z) · δ_e e^{δ_e} < (ε/N)²`, `M = 2(R + 2k)`, the excited part is eventually at most `ε`. -/
theorem kernelSectorQuad_excited {T P : K X} (hTr : Triple ρ₀ ρ₁ ρ₂ T) (hP₀ : Invariant ρ₀ P)
    (hP₁ : Invariant ρ₁ P) (hP₂ : Invariant ρ₂ P) (hP : Continuous (uncurry P)) (hZ1 : 0 < (closed μ [T]).re)
    {Z : ℝ} (hZ : 0 < Z) (k R : ℕ) {m0 m1 m2 : ℂ}
    (h0 : closed μ (op P :: (List.replicate 0 T ++ P :: List.replicate (R + 2 * k) T)) = (Z : ℂ) * m0)
    (h1 : closed μ (op P :: (List.replicate k T ++ P :: List.replicate (R + k) T)) = (Z : ℂ) * m1)
    (h2 : closed μ (op P :: (List.replicate (2 * k) T ++ P :: List.replicate R T)) = (Z : ℂ) * m2)
    (hk : 0 < k) {M : ℕ} (hMP : 2 * (R + 2 * k) = M)
    (hpos : ∀ e, 0 < (closed μ (List.replicate M (jointKernel ρ₀ ρ₁ ρ₂ T e))).re ∧
      0 < (closed μ (List.replicate (2 * M) (jointKernel ρ₀ ρ₁ ρ₂ T e))).re)
    {ε : ℝ} (hε : 0 < ε)
    (hlt : ∀ e, (closed μ [op (jointKernel ρ₀ ρ₁ ρ₂ P e), jointKernel ρ₀ ρ₁ ρ₂ P e,
        op (jointKernel ρ₀ ρ₁ ρ₂ P e), jointKernel ρ₀ ρ₁ ρ₂ P e]).re / Z
      * ((closed μ (List.replicate M (jointKernel ρ₀ ρ₁ ρ₂ T e))).re / Z)
      * (sectorDefect μ ρ₀ ρ₁ ρ₂ T e M * Real.exp (sectorDefect μ ρ₀ ρ₁ ρ₂ T e M))
        < (ε / Fintype.card (ZMod q × ZMod q × ZMod q)) ^ 2) :
    ∀ᶠ j in atTop,
      ((kernelSectorQuad μ ρ₀ ρ₁ ρ₂ hTr hP₀ hP₁ hP₂ hP hZ1 hZ k R h0 h1 h2).toSumRep hk).excited j ≤ ε := by
  have hM : 0 < M := by omega
  refine SectorQuad.excited_le _ hk (fun _ => rfl) hMP (card_pos (q := q))
    (fun e => (closed μ (List.replicate M (jointKernel ρ₀ ρ₁ ρ₂ T (sectorOf q e)))).re)
    (fun e => (closed μ (List.replicate (2 * M) (jointKernel ρ₀ ρ₁ ρ₂ T (sectorOf q e)))).re)
    (fun e => (closed μ [op (jointKernel ρ₀ ρ₁ ρ₂ P (sectorOf q e)), jointKernel ρ₀ ρ₁ ρ₂ P (sectorOf q e),
      op (jointKernel ρ₀ ρ₁ ρ₂ P (sectorOf q e)), jointKernel ρ₀ ρ₁ ρ₂ P (sectorOf q e)]).re)
    (fun e => traces_kernelSectorQuad μ ρ₀ ρ₁ ρ₂ hTr hP₀ hP₁ hP₂ hP hZ1 hZ k R h0 h1 h2 e hM)
    (fun e => traces_kernelSectorQuad μ ρ₀ ρ₁ ρ₂ hTr hP₀ hP₁ hP₂ hP hZ1 hZ k R h0 h1 h2 e (by omega))
    (fun e => ?_) (fun e => hpos _) hε (fun e => hlt _)
  have hPe : Continuous (uncurry (jointKernel ρ₀ ρ₁ ρ₂ P (sectorOf q e))) :=
    sector_cont (sector_cont (sector_cont hP _) _) _
  exact (tendsto_add_atTop_iff_nat _).mpr ((Complex.continuous_re.tendsto _).comp (chess_trace_tendsto μ _ hPe))

/-- **The excited part from a bounded chessboard and small sector defects.** If the chessboard cycle is at most
`B · Z`, the cyclic integral of `M` copies of `T` is `Z`, every sector defect at the period `M` is at most `δ ≥ 0`, and
`B δ e^δ < (ε/N)²`, the excited part is eventually at most `ε`. -/
theorem kernelSectorQuad_excited_of_bound {T P : K X} (hTr : Triple ρ₀ ρ₁ ρ₂ T) (hP₀ : Invariant ρ₀ P)
    (hP₁ : Invariant ρ₁ P) (hP₂ : Invariant ρ₂ P) (hP : Continuous (uncurry P)) (hZ1 : 0 < (closed μ [T]).re)
    {Z : ℝ} (hZ : 0 < Z) (k R : ℕ) {m0 m1 m2 : ℂ}
    (h0 : closed μ (op P :: (List.replicate 0 T ++ P :: List.replicate (R + 2 * k) T)) = (Z : ℂ) * m0)
    (h1 : closed μ (op P :: (List.replicate k T ++ P :: List.replicate (R + k) T)) = (Z : ℂ) * m1)
    (h2 : closed μ (op P :: (List.replicate (2 * k) T ++ P :: List.replicate R T)) = (Z : ℂ) * m2)
    (hk : 0 < k) {M : ℕ} (hMP : 2 * (R + 2 * k) = M)
    (hpos : ∀ e, 0 < (closed μ (List.replicate M (jointKernel ρ₀ ρ₁ ρ₂ T e))).re ∧
      0 < (closed μ (List.replicate (2 * M) (jointKernel ρ₀ ρ₁ ρ₂ T e))).re)
    (hZM : (closed μ (List.replicate M T)).re = Z) {B δ ε : ℝ} (hε : 0 < ε)
    (hB : (closed μ [op P, P, op P, P]).re / Z ≤ B) (hδ0 : 0 ≤ δ)
    (hδ : ∀ e, sectorDefect μ ρ₀ ρ₁ ρ₂ T e M ≤ δ)
    (hlt : B * (δ * Real.exp δ) < (ε / Fintype.card (ZMod q × ZMod q × ZMod q)) ^ 2) :
    ∀ᶠ j in atTop,
      ((kernelSectorQuad μ ρ₀ ρ₁ ρ₂ hTr hP₀ hP₁ hP₂ hP hZ1 hZ k R h0 h1 h2).toSumRep hk).excited j ≤ ε := by
  have hM : 0 < M := by omega
  refine kernelSectorQuad_excited μ ρ₀ ρ₁ ρ₂ hTr hP₀ hP₁ hP₂ hP hZ1 hZ k R h0 h1 h2 hk hMP hpos hε fun e => ?_
  -- the sector's chessboard is at most the chessboard
  have hChs := sum_joint_chess μ ρ₀ ρ₁ ρ₂ hTr.c₀₁ hTr.c₀₂ hTr.c₁₂ hP₀ hP₁ hP₂ hP
  have hChe : (closed μ [op (jointKernel ρ₀ ρ₁ ρ₂ P e), jointKernel ρ₀ ρ₁ ρ₂ P e,
      op (jointKernel ρ₀ ρ₁ ρ₂ P e), jointKernel ρ₀ ρ₁ ρ₂ P e]).re ≤ (closed μ [op P, P, op P, P]).re := by
    rw [← hChs, Complex.re_sum]
    exact Finset.single_le_sum (f := fun e => (closed μ [op (jointKernel ρ₀ ρ₁ ρ₂ P e), jointKernel ρ₀ ρ₁ ρ₂ P e,
      op (jointKernel ρ₀ ρ₁ ρ₂ P e), jointKernel ρ₀ ρ₁ ρ₂ P e]).re)
      (fun e _ => chess_sector_nonneg μ ρ₀ ρ₁ ρ₂ hP e) (Finset.mem_univ e)
  have hChe0 := chess_sector_nonneg μ ρ₀ ρ₁ ρ₂ hP e
  -- the sector's partition function is at most the whole
  obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  have hZs := sum_joint (ρ₀ := ρ₀) (ρ₁ := ρ₁) (ρ₂ := ρ₂) hTr M'
  have hZe : (closed μ (List.replicate (M' + 1) (jointKernel ρ₀ ρ₁ ρ₂ T e))).re ≤ Z := by
    rw [← hZM, ← hZs]
    exact Finset.single_le_sum (f := fun e => joint ρ₀ ρ₁ ρ₂ T M' e) (fun e _ => joint_nonneg hTr M' e)
      (Finset.mem_univ e)
  have hZe0 : 0 ≤ (closed μ (List.replicate (M' + 1) (jointKernel ρ₀ ρ₁ ρ₂ T e))).re := joint_nonneg hTr M' e
  have hA : (closed μ [op (jointKernel ρ₀ ρ₁ ρ₂ P e), jointKernel ρ₀ ρ₁ ρ₂ P e,
      op (jointKernel ρ₀ ρ₁ ρ₂ P e), jointKernel ρ₀ ρ₁ ρ₂ P e]).re / Z
      * ((closed μ (List.replicate (M' + 1) (jointKernel ρ₀ ρ₁ ρ₂ T e))).re / Z) ≤ B := by
    have ha : (closed μ [op (jointKernel ρ₀ ρ₁ ρ₂ P e), jointKernel ρ₀ ρ₁ ρ₂ P e,
        op (jointKernel ρ₀ ρ₁ ρ₂ P e), jointKernel ρ₀ ρ₁ ρ₂ P e]).re / Z ≤ B :=
      (div_le_div_of_nonneg_right hChe hZ.le).trans hB
    have hb : (closed μ (List.replicate (M' + 1) (jointKernel ρ₀ ρ₁ ρ₂ T e))).re / Z ≤ 1 :=
      (div_le_one hZ).mpr hZe
    have ha0 := div_nonneg hChe0 hZ.le
    have hb0 := div_nonneg hZe0 hZ.le
    nlinarith
  have hA0 : 0 ≤ (closed μ [op (jointKernel ρ₀ ρ₁ ρ₂ P e), jointKernel ρ₀ ρ₁ ρ₂ P e,
      op (jointKernel ρ₀ ρ₁ ρ₂ P e), jointKernel ρ₀ ρ₁ ρ₂ P e]).re / Z
      * ((closed μ (List.replicate (M' + 1) (jointKernel ρ₀ ρ₁ ρ₂ T e))).re / Z) :=
    mul_nonneg (div_nonneg hChe0 hZ.le) (div_nonneg hZe0 hZ.le)
  set d := sectorDefect μ ρ₀ ρ₁ ρ₂ T e (M' + 1) with hd
  have hB0 : 0 ≤ B := le_trans (div_nonneg (le_trans hChe0 hChe) hZ.le) hB
  by_cases hdn : d * Real.exp d ≤ 0
  · calc _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hA0 hdn
      _ < _ := by positivity
  · push Not at hdn
    have hd0 : 0 < d := by
      by_contra hc
      push Not at hc
      exact absurd hdn (not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg hc (Real.exp_pos _).le))
    have hdd : d * Real.exp d ≤ δ * Real.exp δ :=
      mul_le_mul (hδ e) (Real.exp_le_exp.mpr (hδ e)) (Real.exp_pos _).le hδ0
    calc _ ≤ B * (d * Real.exp d) := mul_le_mul_of_nonneg_right hA hdn.le
      _ ≤ B * (δ * Real.exp δ) := mul_le_mul_of_nonneg_left hdd hB0
      _ < _ := hlt

end Kernel

/-! ## On their kernel -/

section Wilson

variable {G : YM.Gauge} {n : YM.Lattice.Side} {q : ℕ} [NeZero q] {z : G.El}

/-- **The excited part of the transfer form by sectors of a quarter slab, on their kernel.** For a slab observable
that is a quarter of the torus, invariant under the twists: if its chessboard expectation is at most `B`, every
sector's time defect at the torus's own period at most `δ ≥ 0` (with positive sector partition functions), and
`B δ e^δ < (ε/N)²`, the excited part is eventually at most `ε`. -/
theorem brickSumRep_excited (D : Brick YM.timeAxis G n) {β : ℝ} (hβ : 0 ≤ β) (b : Per n) {k R : ℕ} (hk : 0 < k)
    (h : 2 * D.width + (R + 2 * k) = n.val) (h4 : 4 * D.width = n.val) (hz : ∀ h, z * h = h * z)
    (hzq : z ^ q = 1) (i j l : Flat YM.timeAxis) (s : Per n)
    (hD₀ : Invariant (centreTwists YM.timeAxis hzq i s) (D.pulse β))
    (hD₁ : Invariant (centreTwists YM.timeAxis hzq j s) (D.pulse β))
    (hD₂ : Invariant (centreTwists YM.timeAxis hzq l s) (D.pulse β))
    (hpos : ∀ e, 0 < brickSectorZ (G := G) (n := n) β hzq i j l s e n.val ∧
      0 < brickSectorZ (G := G) (n := n) β hzq i j l s e (2 * n.val))
    {B δ ε : ℝ} (hε : 0 < ε) (hB : ChessThermal.chessOf D β b ≤ B) (hδ0 : 0 ≤ δ)
    (hδ : ∀ e, brickSectorDefect (G := G) (n := n) β hzq i j l s e n.val ≤ δ)
    (hlt : B * (δ * Real.exp δ) < (ε / Fintype.card (ZMod q × ZMod q × ZMod q)) ^ 2) :
    ∀ᶠ j' in atTop, (brickSumRep D hβ b hk h hz hzq i j l s s s hD₀ hD₁ hD₂).excited j' ≤ ε := by
  letI : @BorelSpace (Leaf G YM.timeAxis n) (MetricSpace.toPseudoMetricSpace (α := Leaf G YM.timeAxis n)).toUniformSpace.toTopologicalSpace (inferInstance : MeasurableSpace _) := instBorelSpaceLeaf _
  letI : @SecondCountableTopology (Leaf G YM.timeAxis n) (MetricSpace.toPseudoMetricSpace (α := Leaf G YM.timeAxis n)).toUniformSpace.toTopologicalSpace := instSecondCountableTopologyLeaf _
  letI : @CompactSpace (Leaf G YM.timeAxis n) (MetricSpace.toPseudoMetricSpace (α := Leaf G YM.timeAxis n)).toUniformSpace.toTopologicalSpace := (inferInstance : CompactSpace (Leaf G YM.timeAxis n))
  have hZpos := partition_pos (G := G) (n := n) β
  have hside : (closed (trans n G YM.timeAxis)
      (List.replicate n.val (heat (G := G) (n := n) YM.timeAxis β))).re = partition G n β := by
    have h' := periodZ_side (G := G) (n := n) YM.timeAxis β
    unfold periodZ at h'
    rw [h']; exact Complex.ofReal_re _
  have hch : (closed (trans n G YM.timeAxis) [op (D.pulse β), D.pulse β, op (D.pulse β), D.pulse β]).re
      / partition G n β = ChessThermal.chessOf D β b := by
    rw [chess_closed D β b h4, Complex.re_ofReal_mul, mul_div_cancel_left₀ _ hZpos.ne']
    rfl
  exact kernelSectorQuad_excited_of_bound (trans n G YM.timeAxis) _ _ _ (triple hβ hz hzq i j l s s s)
    hD₀ hD₁ hD₂ (testB_cont β D.symbol D.reads)
    (SliceDoubling.periodZ_pos (G := G) (n := n) YM.timeAxis β hβ one_pos) hZpos k R
    (pair_closed D 0 (R + 2 * k) β b (by omega)) (pair_closed D k (R + k) β b (by omega))
    (pair_closed D (2 * k) R β b (by omega)) hk (by omega) hpos hside hε (hch ▸ hB) hδ0 hδ hlt

end Wilson

end YangMills.SectorChess
