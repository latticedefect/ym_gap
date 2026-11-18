import YMGap.SlabPairs

/-!
# The excited-state part of a pair: at most the chessboard expectation times the time defect (2026-11-17)

Tom, 2026-11-17: "Build the bridge"; "Yes, assemble it"; "Yes, reduce it" (the excited-state part, T7c).

`SlabPairs.lean` made the transfer form of the family's reflected pairs a theorem (T7a). The bridge
`TimeDefectRoute.SliceTransferBridge` is proved from T7c, `ThermalVanishes`: the part of the pair at shift zero
carried by excited states in the remaining period, `Θ = Σ_{m ≠ top} Σ_n w_{mn} μ_m^{R+2k}`, is small at all large
lattices. The only bound on `Θ` so far was `thermalPart_le`: the largest row weight times the excited trace. The
row weight is a supremum norm of the insertion, which is not known to stay bounded as the mesh is removed.

This file bounds `Θ` by quantities that are expectations and partition functions.

## What is proved

* **`thermalPart_sq_le`** (any spectrum, any weights): `Θ² ≤ (Σ_m (Σ_n w_{mn})²) · s(2(R + 2k))`, Cauchy–Schwarz;
  `s` the excited trace.
* `gram_diag_sq_le`, `trace_conjB_sq`: for the weights of quadrature pairs, `Σ_m (Σ_n |B_{nm}|²)² ≤
  re tr((A*A)²)`, the diagonal of the Gram matrix against its Frobenius norm, in the eigenbasis of `H`.
* **`QuadPairs.thermal_sq_le`**: `Θ_j² ≤ (re tr((A_j*A_j)²)/z_j) · (Z_j(2P)/z_j) · (p_j e^{p_j})`, `P = R + 2k` the
  remaining period, `Z_j` the trace of the power of `H_j`, `p_j` its doubling defect at `2P`.
* `ChessPairs`: quadrature pairs on a torus whose time period is twice the remaining period (the slab is a quarter
  of the torus), together with the limit of `re tr((A*A)²)/z` and `tr Hⁿ/z → 1`.
  **`ChessPairs.thermal_le`**: if `Ch · (D e^D) < ε²`, with `Ch` the limit of `re tr((A*A)²)/z` and `D` the time
  defect of the Wilson partition functions at the torus's own time period, then `Θ_j ≤ ε` eventually.
* `chess_trace_tendsto`, **`chess_closed`**, `chessOf`, **`brickChess`**: for a slab observable `D` that is a
  quarter of the torus, `tr((A*A)²)` converges to the partition function times the Wilson expectation of the
  chessboard column `θD · D · θD · D` (their `Time.column`, `Time.closed_eval`); so the quadrature of `D` is a
  `ChessPairs` with `Ch` that expectation.

## What it says

For a slab that is a quarter of the torus in time, the excited-state part of its reflected pair is at most the
square root of (the four-fold chessboard expectation of the slab) times (`D e^D`, `D` the time defect at the
torus's own period). The first is a correlation of four copies of the insertion; the second is a statement about
partition functions only.

## What is not here

* The family: that its smeared insertions are a quarter slab, and the chessboard expectation in the family's own
  terms. That is `YMGap/ChessRoute.lean`.
* Any bound on the chessboard expectation, or on the time defect. Both are inputs.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.ChessThermal

open Matrix Filter MeasureTheory Function
open YM YM.Slice YM.Slice.Time YM.TimeKernel YM.Analysis YM.Wilson YM.Lattice
open YangMills.TimeDefectRoute YangMills.TransferTrace YangMills.SliceGaussLaw YangMills.TraceConcentration
open YangMills.BrickPairs
open scoped Topology ComplexOrder Matrix.Norms.Frobenius

/-! ### Any spectrum: Cauchy–Schwarz on the excited-state part -/

section core

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
lemma s_eq_sum [DecidableEq ι] (S : Spectrum ι) (N : ℕ) :
    ∑ m ∈ Finset.univ.erase S.top, mu S m ^ N = S.s N := sum_erase_mu_pow S N

/-- **The excited-state part, squared, is at most the squares of the row weights times the excited trace at
twice the remaining period.** -/
theorem thermalPart_sq_le (S : Spectrum ι) (w : ι → ι → ℝ) (k R : ℕ) :
    thermalPart S w k R ^ 2 ≤ (∑ m, (∑ n, w m n) ^ 2) * S.s (2 * (R + 2 * k)) := by
  have e : thermalPart S w k R
      = ∑ m ∈ Finset.univ.erase S.top, (∑ n, w m n) * mu S m ^ (R + 2 * k) := by
    unfold thermalPart
    exact Finset.sum_congr rfl fun m _ => (Finset.sum_mul ..).symm
  rw [e]
  refine (Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.erase S.top) (fun m => ∑ n, w m n)
    (fun m => mu S m ^ (R + 2 * k))).trans ?_
  have h1 : ∑ m ∈ Finset.univ.erase S.top, (∑ n, w m n) ^ 2 ≤ ∑ m, (∑ n, w m n) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ => sq_nonneg _)
  have h2 : ∑ m ∈ Finset.univ.erase S.top, (mu S m ^ (R + 2 * k)) ^ 2 = S.s (2 * (R + 2 * k)) := by
    rw [← sum_erase_mu_pow]
    exact Finset.sum_congr rfl fun m _ => by rw [← pow_mul, mul_comm]
  rw [h2]
  exact mul_le_mul_of_nonneg_right h1 (S.s_nonneg _)

omit [DecidableEq ι] in
lemma thermalPart_nonneg [DecidableEq ι] (S : Spectrum ι) (w : ι → ι → ℝ) (hw : ∀ m n, 0 ≤ w m n)
    (k R : ℕ) : 0 ≤ thermalPart S w k R :=
  Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun n _ =>
    mul_nonneg (hw m n) (pow_nonneg (mu_nonneg S m) _)

end core

/-! ### Matrices: the diagonal of a Gram matrix against its Frobenius norm -/

section matrices

variable {d : ℕ}

/-- For a matrix with `G_{ji} = conj G_{ij}`: `re tr(G²) = Σ |G_{ij}|²`. -/
lemma trace_sq_hermitian (G : Matrix (Fin d) (Fin d) ℂ) (hsym : ∀ i j, G j i = star (G i j)) :
    (trace (G * G)).re = ∑ m, ∑ m', ‖G m m'‖ ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun m' _ => ?_
  rw [hsym m m', Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- **The diagonal of the Gram matrix `B*B` is at most its Frobenius norm**: `Σ_m (Σ_n |B_{nm}|²)² ≤
re tr((B*B)²)`. -/
lemma gram_diag_sq_le (B : Matrix (Fin d) (Fin d) ℂ) :
    ∑ m, (∑ n, ‖B n m‖ ^ 2) ^ 2 ≤ (trace (star B * B * (star B * B))).re := by
  have hG : ∀ i j, (star B * B) i j = ∑ n, star (B n i) * B n j := by
    intro i j; simp [Matrix.mul_apply, Matrix.star_apply]
  have hsym : ∀ i j, (star B * B) j i = star ((star B * B) i j) := by
    intro i j
    rw [hG, hG, star_sum]
    exact Finset.sum_congr rfl fun n _ => by rw [star_mul', star_star, mul_comm]
  have hdiag : ∀ m, (star B * B) m m = ((∑ n, ‖B n m‖ ^ 2 : ℝ) : ℂ) := by
    intro m
    rw [hG]; push_cast
    exact Finset.sum_congr rfl fun n _ => by rw [Complex.star_def, Complex.conj_mul']
  rw [trace_sq_hermitian _ hsym]
  refine Finset.sum_le_sum fun m _ => ?_
  have h1 : (∑ n, ‖B n m‖ ^ 2) ^ 2 = ‖(star B * B) m m‖ ^ 2 := by
    rw [hdiag, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [h1]
  exact Finset.single_le_sum (f := fun m' => ‖(star B * B) m m'‖ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ m)

/-- The trace of `(B*B)²` for `B = U* A U` is the trace of `(A*A)²`. -/
lemma trace_conjB_sq {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian) (A : Matrix (Fin d) (Fin d) ℂ) :
    trace (star (conjB hH A) * conjB hH A * (star (conjB hH A) * conjB hH A))
      = trace (star A * A * (star A * A)) := by
  set U : Matrix (Fin d) (Fin d) ℂ := (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) with hU
  have hUU' : U * star U = 1 := Unitary.coe_mul_star_self _
  have e : star (conjB hH A) * conjB hH A = star U * (star A * A) * U := by
    have hB : conjB hH A = star U * A * U := rfl
    rw [hB, star_mul, star_mul, star_star]
    calc star U * (star A * U) * (star U * A * U)
        = star U * star A * (U * star U) * A * U := by simp only [Matrix.mul_assoc]
      _ = star U * (star A * A) * U := by rw [hUU', Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [e]
  calc trace (star U * (star A * A) * U * (star U * (star A * A) * U))
      = trace (star U * ((star A * A) * (star A * A) * U)) := by
        congr 1
        calc star U * (star A * A) * U * (star U * (star A * A) * U)
            = star U * (star A * A) * (U * star U) * (star A * A) * U := by simp only [Matrix.mul_assoc]
          _ = star U * ((star A * A) * (star A * A) * U) := by
              rw [hUU', Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = trace ((star A * A) * (star A * A) * U * star U) := Matrix.trace_mul_comm _ _
    _ = trace (star A * A * (star A * A)) := by rw [Matrix.mul_assoc, hUU', Matrix.mul_one]

end matrices

/-! ### Quadrature pairs -/

section quad

variable {G : YM.Gauge} {β : ℝ} {n : YM.Lattice.Side} {k : ℕ} {P0 P1 P2 : ℝ}

lemma row_weight (Q : QuadPairs G β n k P0 P1 P2) (j : ℕ) (m : Fin (Q.d j)) :
    ∑ n', Q.w j m n'
      = (∑ n', ‖Q.B j n' m‖ ^ 2) * ((Q.S j).lam (Q.S j).top ^ (Q.R + 2 * k) / Q.z j) := by
  unfold QuadPairs.w
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun n' _ => by ring

/-- **The excited-state part of quadrature pairs.** `Θ_j² ≤ (re tr((A_j*A_j)²)/z_j) · (Z_j(2P)/z_j) ·
(p_j e^{p_j})`, with `P = R + 2k`, `Z_j(N)` the trace of `H_jᴺ` and `p_j` its doubling defect at `2P`. -/
theorem thermal_sq_le (Q : QuadPairs G β n k P0 P1 P2) (j : ℕ) :
    Q.toPairRep.thermal j ^ 2 ≤
      ((trace (star (Q.A j) * Q.A j * (star (Q.A j) * Q.A j))).re / Q.z j)
        * ((Q.S j).Z (2 * (Q.R + 2 * k)) / Q.z j)
        * ((Q.S j).p (2 * (Q.R + 2 * k)) * Real.exp ((Q.S j).p (2 * (Q.R + 2 * k)))) := by
  have hz := Q.z_pos j
  have h1 : Q.toPairRep.thermal j ^ 2
      ≤ (∑ m, (∑ n', Q.w j m n') ^ 2) * (Q.S j).s (2 * (Q.R + 2 * k)) :=
    thermalPart_sq_le (Q.S j) (Q.w j) k Q.R
  have hrow : ∑ m, (∑ n', Q.w j m n') ^ 2
      = ((Q.S j).lam (Q.S j).top ^ (Q.R + 2 * k) / Q.z j) ^ 2 * ∑ m, (∑ n', ‖Q.B j n' m‖ ^ 2) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by rw [row_weight Q j m]; ring
  have hT : ∑ m, (∑ n', ‖Q.B j n' m‖ ^ 2) ^ 2
      ≤ (trace (star (Q.A j) * Q.A j * (star (Q.A j) * Q.A j))).re := by
    have h := gram_diag_sq_le (Q.B j)
    rwa [show Q.B j = conjB (Q.psd j).1 (Q.A j) from rfl, trace_conjB_sq] at h
  have hT0 : 0 ≤ (trace (star (Q.A j) * Q.A j * (star (Q.A j) * Q.A j))).re :=
    le_trans (Finset.sum_nonneg fun m _ => sq_nonneg _) hT
  have hL2 : ((Q.S j).lam (Q.S j).top ^ (Q.R + 2 * k)) ^ 2 ≤ (Q.S j).Z (2 * (Q.R + 2 * k)) := by
    have h := (Q.S j).top_pow_le_Z (2 * (Q.R + 2 * k))
    rwa [show (Q.S j).lam (Q.S j).top ^ (2 * (Q.R + 2 * k))
      = ((Q.S j).lam (Q.S j).top ^ (Q.R + 2 * k)) ^ 2 from by rw [← pow_mul, mul_comm]] at h
  have hs := (Q.S j).s_le (2 * (Q.R + 2 * k))
  have hs0 := (Q.S j).s_nonneg (2 * (Q.R + 2 * k))
  have hZ0 : 0 ≤ (Q.S j).Z (2 * (Q.R + 2 * k)) / Q.z j := div_nonneg ((Q.S j).Z_pos _).le hz.le
  calc Q.toPairRep.thermal j ^ 2
      ≤ (∑ m, (∑ n', Q.w j m n') ^ 2) * (Q.S j).s (2 * (Q.R + 2 * k)) := h1
    _ = ((Q.S j).lam (Q.S j).top ^ (Q.R + 2 * k) / Q.z j) ^ 2
          * (∑ m, (∑ n', ‖Q.B j n' m‖ ^ 2) ^ 2) * (Q.S j).s (2 * (Q.R + 2 * k)) := by rw [hrow]
    _ ≤ ((Q.S j).lam (Q.S j).top ^ (Q.R + 2 * k) / Q.z j) ^ 2
          * (trace (star (Q.A j) * Q.A j * (star (Q.A j) * Q.A j))).re
          * (Q.S j).s (2 * (Q.R + 2 * k)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT (sq_nonneg _)) hs0
    _ = ((trace (star (Q.A j) * Q.A j * (star (Q.A j) * Q.A j))).re / Q.z j)
          * (((Q.S j).lam (Q.S j).top ^ (Q.R + 2 * k)) ^ 2 / Q.z j)
          * (Q.S j).s (2 * (Q.R + 2 * k)) := by
        field_simp
    _ ≤ ((trace (star (Q.A j) * Q.A j * (star (Q.A j) * Q.A j))).re / Q.z j)
          * ((Q.S j).Z (2 * (Q.R + 2 * k)) / Q.z j)
          * ((Q.S j).p (2 * (Q.R + 2 * k)) * Real.exp ((Q.S j).p (2 * (Q.R + 2 * k)))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hL2 hz.le)
          (div_nonneg hT0 hz.le)) hs hs0 (mul_nonneg (div_nonneg hT0 hz.le) hZ0)

/-- **Quadrature pairs for a slab that is a quarter of the torus**, with the limit of the four-fold trace:
`2(R + 2k)` is the time period, `re tr((A*A)²)/z → Ch`, and `re tr Hⁿ / z → 1`. -/
structure ChessPairs (G : YM.Gauge) (β : ℝ) (n : YM.Lattice.Side) (k : ℕ) (P0 P1 P2 Ch : ℝ)
    extends QuadPairs G β n k P0 P1 P2 where
  period : 2 * (R + 2 * k) = n.val
  chess : Tendsto (fun j => (trace (star (A j) * A j * (star (A j) * A j))).re / z j) atTop (𝓝 Ch)
  unit : Tendsto (fun j => (trace (H j ^ n.val)).re / z j) atTop (𝓝 1)

/-- **The excited-state part is at most the square root of the chessboard limit times `D e^D`**, `D` the time
defect of the Wilson partition functions at the torus's own time period: if `Ch · (D e^D) < ε²` then the
excited-state part of the transfer form is eventually at most `ε`. -/
theorem ChessPairs.thermal_le {Ch : ℝ} (Q : ChessPairs G β n k P0 P1 P2 Ch) (hβ : 0 ≤ β) {ε : ℝ}
    (hε : 0 < ε)
    (hlt : Ch * (SliceDoubling.defect (G := G) (n := n) YM.timeAxis β n.val
        * Real.exp (SliceDoubling.defect (G := G) (n := n) YM.timeAxis β n.val)) < ε ^ 2) :
    ∀ᶠ j in atTop, Q.toQuadPairs.toPairRep.thermal j ≤ ε := by
  have hn : 0 < n.val := n.pos
  have hpos1 := SliceDoubling.periodZ_pos (G := G) (n := n) YM.timeAxis β hβ hn
  have hpos2 := SliceDoubling.periodZ_pos (G := G) (n := n) YM.timeAxis β hβ (show 0 < 2 * n.val by omega)
  have ht1 : Tendsto (fun j => (Q.toQuadPairs.S j).Z n.val) atTop
      (𝓝 (periodZ (G := G) (n := n) YM.timeAxis β n.val).re) :=
    Q.toQuadPairs.toPairRep.traces n.val hn
  have ht2 : Tendsto (fun j => (Q.toQuadPairs.S j).Z (2 * n.val)) atTop
      (𝓝 (periodZ (G := G) (n := n) YM.timeAxis β (2 * n.val)).re) :=
    Q.toQuadPairs.toPairRep.traces (2 * n.val) (by omega)
  have hl1 := ht1.log hpos1.ne'
  have hl2 := ht2.log hpos2.ne'
  have hp : Tendsto (fun j => (Q.toQuadPairs.S j).p n.val) atTop
      (𝓝 (SliceDoubling.defect (G := G) (n := n) YM.timeAxis β n.val)) := by
    have h := (hl1.const_mul 2).sub hl2
    simpa [Spectrum.p, SliceDoubling.defect] using h
  have hmid : Tendsto (fun j => (Q.toQuadPairs.S j).Z n.val / Q.z j) atTop (𝓝 1) := by
    refine Q.unit.congr fun j => ?_
    rw [QuadPairs.S, specOf_Z]
  have hX := (Q.chess.mul hmid).mul (hp.mul hp.rexp)
  rw [mul_one] at hX
  filter_upwards [hX.eventually (gt_mem_nhds hlt)] with j hj
  have hsq := thermal_sq_le Q.toQuadPairs j
  rw [Q.period] at hsq
  have h0 : 0 ≤ Q.toQuadPairs.toPairRep.thermal j :=
    thermalPart_nonneg _ _ (Q.toQuadPairs.w_nonneg j) _ _
  exact le_of_lt (lt_of_pow_lt_pow_left₀ 2 hε.le (hsq.trans_lt hj))

end quad

/-! ### The four-fold trace of a slab observable -/

section Kernel

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
  [MetricSpace X] [BorelSpace X] [CompactSpace X] [SecondCountableTopology X]

/-- The traces `tr((A_k* A_k)²)` of the quadrature matrices of a kernel converge to the cyclic integral of the
adjoint kernel, the kernel, the adjoint kernel, the kernel. -/
theorem chess_trace_tendsto (P : K X) (hP : Continuous (uncurry P)) :
    Tendsto (fun k => (star (sample μ (Quad.shrink X k) P) * sample μ (Quad.shrink X k) P
        * (star (sample μ (Quad.shrink X k) P) * sample μ (Quad.shrink X k) P)).trace) atTop
      (𝓝 (closed μ [op P, P, op P, P])) := by
  have hc : ∀ i ∈ [op P, P, op P, P], Continuous (uncurry i) := by
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl
    exacts [op_possible hP, hP, op_possible hP, hP]
  have h := learns μ [op P, P, op P, P] (by simp) hc
  refine h.congr fun k => ?_
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [← TimeKernel.oriented, Matrix.star_eq_conjTranspose]
  simp only [Matrix.mul_assoc]

theorem chess_re_tendsto (P : K X) (hP : Continuous (uncurry P)) {Z : ℝ} (hZ : Z ≠ 0) {m : ℂ}
    (hcl : closed μ [op P, P, op P, P] = (Z : ℂ) * m) (K₀ : ℕ) :
    Tendsto (fun j => (star (sample μ (Quad.shrink X (j + K₀)) P) * sample μ (Quad.shrink X (j + K₀)) P
        * (star (sample μ (Quad.shrink X (j + K₀)) P) * sample μ (Quad.shrink X (j + K₀)) P)).trace.re / Z)
      atTop (𝓝 m.re) := by
  have h := ((Complex.continuous_re.tendsto _).comp (chess_trace_tendsto μ P hP)).div_const Z
  rw [hcl, Complex.re_ofReal_mul, mul_div_cancel_left₀ _ hZ] at h
  exact (tendsto_add_atTop_iff_nat K₀).mpr h

theorem pow_re_tendsto (T : K X) (hT : Continuous (uncurry T)) {N : ℕ} (hN : 0 < N) {Z : ℝ} (hZ : Z ≠ 0)
    (hcl : (closed μ (List.replicate N T)).re = Z) (K₀ : ℕ) :
    Tendsto (fun j => ((sample μ (Quad.shrink X (j + K₀)) T) ^ N).trace.re / Z) atTop (𝓝 1) := by
  have h := ((Complex.continuous_re.tendsto _).comp (quad_trace_tendsto μ T hT hN)).div_const Z
  rw [hcl, div_self hZ] at h
  exact (tendsto_add_atTop_iff_nat K₀).mpr h

end Kernel

section Wilson

variable {G : YM.Gauge} {n : YM.Lattice.Side} {a : Axis}

/-- **The four-fold trace of a slab that is a quarter of the torus is its chessboard column.** The cyclic integral
of the adjoint kernel, the kernel, the adjoint kernel, the kernel of `D` is the partition function times the Wilson
expectation of `θD · D · θD · D` (their `Time.column D 2`). -/
theorem chess_closed (D : Brick a G n) (β : ℝ) (b : Per n) (h : 4 * D.width = n.val) :
    closed (trans n G a) [op (D.pulse β), D.pulse β, op (D.pulse β), D.pulse β]
      = (partition G n β : ℂ) * moment β (word (column D 2) b) := by
  have hd : duration (column D 2) = n.val := by rw [clockTime]; omega
  have hc := closed_eval (column D 2) β b hd
  rw [colony] at hc
  rw [hc]
  rfl

/-- **The chessboard expectation of a slab observable**: the real part of the Wilson expectation of
`θD · D · θD · D`, the four copies filling the time period. -/
def chessOf (D : Brick a G n) (β : ℝ) (b : Per n) : ℝ := (moment β (word (column D 2) b)).re

/-- **The quadrature of a slab that is a quarter of the torus, with its chessboard limit.** As
`BrickPairs.brickQuad`, on a torus whose time period is `4·width`: `re tr((A*A)²)/Z` converges to the chessboard
expectation of the slab. -/
def brickChess (D : Brick YM.timeAxis G n) {β : ℝ} (hβ : 0 ≤ β) (b : Per n) {k R : ℕ}
    (h : 2 * D.width + (R + 2 * k) = n.val) (h4 : 4 * D.width = n.val) :
    ChessPairs G β n k (brickPair D β b 0) (brickPair D β b k) (brickPair D β b (2 * k))
      (chessOf D β b) := by
  letI : @BorelSpace (Leaf G YM.timeAxis n) (MetricSpace.toPseudoMetricSpace (α := Leaf G YM.timeAxis n)).toUniformSpace.toTopologicalSpace (inferInstance : MeasurableSpace _) := instBorelSpaceLeaf _
  letI : @SecondCountableTopology (Leaf G YM.timeAxis n) (MetricSpace.toPseudoMetricSpace (α := Leaf G YM.timeAxis n)).toUniformSpace.toTopologicalSpace := instSecondCountableTopologyLeaf _
  letI : @CompactSpace (Leaf G YM.timeAxis n) (MetricSpace.toPseudoMetricSpace (α := Leaf G YM.timeAxis n)).toUniformSpace.toTopologicalSpace := (inferInstance : CompactSpace (Leaf G YM.timeAxis n))
  have hpos := step_positive YM.timeAxis (G := G) (n := n) hβ
  have hT : Continuous (uncurry (heat (G := G) (n := n) YM.timeAxis β)) := heat_cont YM.timeAxis β
  have hP : Continuous (uncurry (D.pulse β)) := testB_cont β D.symbol D.reads
  have hZ1 : 0 < (closed (trans n G YM.timeAxis) [heat (G := G) (n := n) YM.timeAxis β]).re :=
    SliceDoubling.periodZ_pos (G := G) (n := n) YM.timeAxis β hβ one_pos
  have hev := eventually_atTop.mp (eventually_trace_pos (trans n G YM.timeAxis) _ hT hZ1)
  have hZ : (partition G n β : ℝ) ≠ 0 := (partition_pos (G := G) (n := n) β).ne'
  have hside : (closed (trans n G YM.timeAxis)
      (List.replicate n.val (heat (G := G) (n := n) YM.timeAxis β))).re = partition G n β := by
    have h := periodZ_side (G := G) (n := n) YM.timeAxis β
    unfold periodZ at h
    rw [h]; exact Complex.ofReal_re _
  exact
    { d := fun j => (Quad.shrink (Leaf G YM.timeAxis n) (j + hev.choose)).size
      H := fun j => sample (trans n G YM.timeAxis) (Quad.shrink (Leaf G YM.timeAxis n) (j + hev.choose))
        (heat (G := G) (n := n) YM.timeAxis β)
      psd := fun j => safe _ _ _ hpos
      trpos := fun j => hev.choose_spec _ (Nat.le_add_left _ _)
      traces := fun N hN =>
        (tendsto_add_atTop_iff_nat hev.choose).mpr
          ((Complex.continuous_re.tendsto _).comp (quad_trace_tendsto (trans n G YM.timeAxis) _ hT hN))
      A := fun j => sample (trans n G YM.timeAxis) (Quad.shrink (Leaf G YM.timeAxis n) (j + hev.choose))
        (D.pulse β)
      z := fun _ => partition G n β
      z_pos := fun _ => partition_pos (G := G) (n := n) β
      R := R
      tend0 := pair_re_tendsto (trans n G YM.timeAxis) _ _ hT hP 0 (R + 2 * k) hZ
        (pair_closed D 0 (R + 2 * k) β b (by omega)) hev.choose
      tend1 := pair_re_tendsto (trans n G YM.timeAxis) _ _ hT hP k (R + k) hZ
        (pair_closed D k (R + k) β b (by omega)) hev.choose
      tend2 := pair_re_tendsto (trans n G YM.timeAxis) _ _ hT hP (2 * k) R hZ
        (pair_closed D (2 * k) R β b (by omega)) hev.choose
      period := by omega
      chess := chess_re_tendsto (trans n G YM.timeAxis) _ hP hZ (chess_closed D β b h4) hev.choose
      unit := pow_re_tendsto (trans n G YM.timeAxis) _ hT n.pos hZ hside hev.choose }

end Wilson

end YangMills.ChessThermal
