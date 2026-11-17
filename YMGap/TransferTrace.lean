import YMGap.TimeDefectRoute

/-!
# T7a, first half: a transfer form from quadrature matrices (2026-11-17)

Tom: "go back to your list and get everything sorted".

## Where this comes from

`TimeDefectRoute.TransferForm` (T7a) asks that the reflected pairs of their smeared insertions at the shifts
`0, 1, 2` be limits of transfer forms `Σ_{m,n} w_{mn} μ_nᵘ μ_mᵛ` with `w ≥ 0` (`PairRep`). Its docstring names the
tools: their `closed_eval` and `TimeKernel.learns` write a Wilson expectation as a limit of traces of finite
quadrature matrices, and "in the eigenbasis of the heat matrix the reflected pair is a sum of `|A_{nm}|²` times
powers of the eigenvalues". This file proves that last step, so T7a is reduced to a statement about traces of
matrices.

## What is here

* **`trace_pair`** (the spectral identity): for a Hermitian `H` with eigenvalues `λ` and eigenvector unitary `U`,
  and any `A`, `tr(A* Hᵘ A Hᵛ) = Σ_{m,n} |B_{nm}|² λ_nᵘ λ_mᵛ` with `B = U* A U`. `re_trace_pair`: its real part.
  `trace_pow`: `tr Hᴺ = Σ λ_iᴺ`.
* `specOf`: the spectrum of a positive semidefinite matrix with positive trace (its eigenvalues, a largest one as the
  top, positive because the trace is). `specOf_Z`: `Z N = re tr Hᴺ`.
* **`QuadPairs`** (one lattice): positive semidefinite matrices `H_j` with positive trace and `re tr H_jᴺ` converging
  to the Wilson partition functions, matrices `A_j`, normalisations `z_j > 0`, a remaining period `R`, such that the
  pairs at the shifts `0, k, 2k` are the limits of `re tr(A_j* H_jᵘ A_j H_jᵛ) / z_j` with `u + v = R + 2k`.
  **`QuadPairs.toPairRep`**: a transfer form, with `w_{mn} = |B_{nm}|² λ_topᴿ⁺²ᵏ / z_j ≥ 0`
  (`form_eq`: the transfer form at `(u, v)` is the normalised trace).
* **`QuadratureForm`** (T7a-ii, open; their library): at all large lattices of the family the reflected pairs have
  a `QuadPairs`. **`transferForm_of_quadrature`**: T7a from it.
* `QuadThermal` (T7c on quadrature matrices) and **`thermalVanishes_of_quadThermal`**.

## What is open

`QuadratureForm`: that their reflected pairs on each torus are limits of normalised traces `tr(A* Hᵘ A Hᵛ)` of
quadrature matrices of `heat` and of the insertions. What it needs from their library: `closed_eval`
(`YM/Slice/Sequence.lean`) for the product of the insertions as a chronological product of slab observables;
`TimeKernel.learns` for the quadrature; and that the time reflection takes the slab operator of the future insertions
to the adjoint of the past one (so the same `A` appears twice). Not proved here.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.TransferTrace

open Matrix Filter
open YangMills.TimeDefectRoute YangMills.TraceConcentration YangMills.SliceGaussLaw
open scoped Topology ComplexOrder

variable {d : ℕ}

/-- `tr(B* diag a B diag b) = Σ_{m,n} conj(B_{nm}) B_{nm} a_n b_m`. -/
lemma trace_conj_diag (B : Matrix (Fin d) (Fin d) ℂ) (a b : Fin d → ℂ) :
    trace (star B * diagonal a * B * diagonal b) = ∑ m, ∑ n, star (B n m) * B n m * (a n * b m) := by
  unfold trace diag
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [mul_diagonal, mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [mul_diagonal, star_apply]
  ring

/-- `B = U* A U`, the matrix `A` in the eigenbasis of `H`. -/
def conjB {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian) (A : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  star (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) * A * (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)

/-- **The spectral identity.** For a Hermitian `H` with eigenvalues `λ` and eigenvector unitary `U`, and any `A`,
`tr(A* Hᵘ A Hᵛ) = Σ_{m,n} |B_{nm}|² λ_nᵘ λ_mᵛ` with `B = U* A U`. -/
theorem trace_pair (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.IsHermitian) (A : Matrix (Fin d) (Fin d) ℂ)
    (u v : ℕ) :
    trace (star A * H ^ u * A * H ^ v) =
      ∑ m, ∑ n, ((‖conjB hH A n m‖ ^ 2 * (hH.eigenvalues n ^ u * hH.eigenvalues m ^ v) : ℝ) : ℂ) := by
  set U : Matrix (Fin d) (Fin d) ℂ := (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) with hU
  set D : Matrix (Fin d) (Fin d) ℂ := diagonal (RCLike.ofReal ∘ hH.eigenvalues) with hD
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hUU' : U * star U = 1 := Unitary.coe_mul_star_self _
  have hspec : H = U * D * star U := by
    have := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  have hpow : ∀ t : ℕ, H ^ t = U * D ^ t * star U := by
    intro t
    induction t with
    | zero => rw [pow_zero, pow_zero, Matrix.mul_one]; exact hUU'.symm
    | succ t ih =>
      rw [pow_succ, ih, hspec, pow_succ]
      calc U * D ^ t * star U * (U * D * star U) = U * D ^ t * (star U * U) * D * star U := by
            simp only [Matrix.mul_assoc]
        _ = U * (D ^ t * D) * star U := by rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hDpow : ∀ t : ℕ, D ^ t = diagonal (fun i => ((hH.eigenvalues i : ℂ)) ^ t) := by
    intro t; rw [hD, diagonal_pow]; rfl
  set B := conjB hH A with hB
  have hB' : B = star U * A * U := rfl
  have hsB : star B = star U * star A * U := by
    rw [hB', star_mul, star_mul, star_star, Matrix.mul_assoc]
  have key : trace (star A * H ^ u * A * H ^ v) = trace (star B * D ^ u * B * D ^ v) := by
    rw [hpow u, hpow v, hsB, hB']
    have e1 : star A * (U * D ^ u * star U) * A * (U * D ^ v * star U)
        = (star A * U * D ^ u * star U * A * U * D ^ v) * star U := by
      simp only [Matrix.mul_assoc]
    have e2 : star U * star A * U * D ^ u * (star U * A * U) * D ^ v
        = star U * (star A * U * D ^ u * star U * A * U * D ^ v) := by
      simp only [Matrix.mul_assoc]
    rw [e1, trace_mul_comm, e2]
  rw [key, hDpow u, hDpow v, trace_conj_diag]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
  rw [Complex.star_def, Complex.conj_mul']
  push_cast
  ring

/-- The real part of the spectral identity. -/
theorem re_trace_pair (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.IsHermitian) (A : Matrix (Fin d) (Fin d) ℂ)
    (u v : ℕ) :
    (trace (star A * H ^ u * A * H ^ v)).re =
      ∑ m, ∑ n, ‖conjB hH A n m‖ ^ 2 * (hH.eigenvalues n ^ u * hH.eigenvalues m ^ v) := by
  rw [trace_pair H hH A u v, Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Complex.re_sum]
  exact Finset.sum_congr rfl fun n _ => Complex.ofReal_re _

/-- `tr Hᴺ = Σ λ_iᴺ`. -/
theorem trace_pow (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.IsHermitian) (N : ℕ) :
    (trace (H ^ N)).re = ∑ i, hH.eigenvalues i ^ N := by
  have h := re_trace_pair H hH 1 0 N
  rw [star_one, Matrix.one_mul, pow_zero, Matrix.mul_one, Matrix.one_mul] at h
  rw [h]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hUU : star (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *
      (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) = 1 := Unitary.coe_star_mul_self _
  rw [conjB, Matrix.mul_one, hUU]
  rw [Finset.sum_eq_single m (fun n _ hn => by simp [one_apply_ne hn]) (by simp)]
  simp

/-- The positive semidefinite matrices of positive trace have a nonempty index type. -/
lemma univ_nonempty_of_trace {H : Matrix (Fin d) (Fin d) ℂ} (htr : 0 < (trace H).re) :
    (Finset.univ : Finset (Fin d)).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  simp [trace, h] at htr

/-- A largest eigenvalue exists. -/
lemma exists_top {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.PosSemidef) (htr : 0 < (trace H).re) :
    ∃ t : Fin d, (∀ i, hH.1.eigenvalues i ≤ hH.1.eigenvalues t) ∧ 0 < hH.1.eigenvalues t := by
  obtain ⟨t, -, ht⟩ := Finset.exists_max_image Finset.univ hH.1.eigenvalues (univ_nonempty_of_trace htr)
  refine ⟨t, fun i => ht i (Finset.mem_univ i), ?_⟩
  by_contra hle
  replace hle := not_lt.mp hle
  have hsum : (trace H).re = ∑ i, hH.1.eigenvalues i := by
    have := trace_pow H hH.1 1
    simpa using this
  have : ∑ i, hH.1.eigenvalues i ≤ 0 :=
    Finset.sum_nonpos fun i _ => (ht i (Finset.mem_univ i)).trans hle
  linarith

/-- **The spectrum of a positive semidefinite matrix with positive trace.** -/
def specOf (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.PosSemidef) (htr : 0 < (trace H).re) : Spectrum (Fin d) where
  lam := hH.1.eigenvalues
  nonneg := hH.eigenvalues_nonneg
  top := Classical.choose (exists_top hH htr)
  top_pos := (Classical.choose_spec (exists_top hH htr)).2
  le_top := (Classical.choose_spec (exists_top hH htr)).1

lemma specOf_Z (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.PosSemidef) (htr : 0 < (trace H).re) (N : ℕ) :
    (specOf H hH htr).Z N = (trace (H ^ N)).re := by
  rw [trace_pow H hH.1 N]; rfl

/-- **Quadrature pairs at one lattice (T7a-ii's object).** -/
structure QuadPairs (G : YM.Gauge) (β : ℝ) (n : YM.Lattice.Side) (k : ℕ) (P0 P1 P2 : ℝ) where
  d : ℕ → ℕ
  H : ∀ j, Matrix (Fin (d j)) (Fin (d j)) ℂ
  psd : ∀ j, (H j).PosSemidef
  trpos : ∀ j, 0 < (trace (H j)).re
  traces : ∀ N, 0 < N → Tendsto (fun j => (trace (H j ^ N)).re) atTop
    (𝓝 (periodZ (G := G) (n := n) YM.timeAxis β N).re)
  A : ∀ j, Matrix (Fin (d j)) (Fin (d j)) ℂ
  z : ℕ → ℝ
  z_pos : ∀ j, 0 < z j
  R : ℕ
  tend0 : Tendsto (fun j => (trace (star (A j) * H j ^ 0 * A j * H j ^ (R + 2 * k))).re / z j) atTop (𝓝 P0)
  tend1 : Tendsto (fun j => (trace (star (A j) * H j ^ k * A j * H j ^ (R + k))).re / z j) atTop (𝓝 P1)
  tend2 : Tendsto (fun j => (trace (star (A j) * H j ^ (2 * k) * A j * H j ^ R)).re / z j) atTop (𝓝 P2)

namespace QuadPairs

variable {G : YM.Gauge} {β : ℝ} {n : YM.Lattice.Side} {k : ℕ} {P0 P1 P2 : ℝ} (Q : QuadPairs G β n k P0 P1 P2)

/-- The spectra. -/
def S (j : ℕ) : Spectrum (Fin (Q.d j)) := specOf (Q.H j) (Q.psd j) (Q.trpos j)

/-- `B_j = U_j* A_j U_j`. -/
def B (j : ℕ) : Matrix (Fin (Q.d j)) (Fin (Q.d j)) ℂ := conjB (Q.psd j).1 (Q.A j)

/-- The weights `w_{mn} = |B_{nm}|² λ_top^{R+2k} / z_j ≥ 0`. -/
def w (j : ℕ) (m n : Fin (Q.d j)) : ℝ :=
  ‖Q.B j n m‖ ^ 2 * (Q.S j).lam (Q.S j).top ^ (Q.R + 2 * k) / Q.z j

lemma w_nonneg (j : ℕ) (m n : Fin (Q.d j)) : 0 ≤ Q.w j m n :=
  div_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg (Q.S j).top_pos.le _)) (Q.z_pos j).le

/-- **The transfer form is the normalised trace** when `u + v = R + 2k`. -/
lemma form_eq (j : ℕ) {u v : ℕ} (huv : u + v = Q.R + 2 * k) :
    form (Q.S j) (Q.w j) u v = (trace (star (Q.A j) * Q.H j ^ u * Q.A j * Q.H j ^ v)).re / Q.z j := by
  rw [re_trace_pair (Q.H j) (Q.psd j).1 (Q.A j) u v, Finset.sum_div]
  unfold form
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun n' _ => ?_
  have ht : (Q.S j).lam (Q.S j).top ≠ 0 := (Q.S j).top_pos.ne'
  have hz : Q.z j ≠ 0 := (Q.z_pos j).ne'
  unfold w mu
  rw [← huv, div_pow, div_pow, pow_add]
  change ‖Q.B j n' m‖ ^ 2 * ((Q.S j).lam (Q.S j).top ^ u * (Q.S j).lam (Q.S j).top ^ v) / Q.z j *
      ((Q.S j).lam n' ^ u / (Q.S j).lam (Q.S j).top ^ u * ((Q.S j).lam m ^ v / (Q.S j).lam (Q.S j).top ^ v)) =
    ‖Q.B j n' m‖ ^ 2 * ((Q.S j).lam n' ^ u * (Q.S j).lam m ^ v) / Q.z j
  field_simp

/-- **A transfer form from quadrature pairs.** -/
def toPairRep : PairRep G β n k P0 P1 P2 where
  d := Q.d
  S := Q.S
  traces := fun N hN => by
    simpa [QuadPairs.S, specOf_Z] using Q.traces N hN
  R := Q.R
  w := Q.w
  w_nonneg := Q.w_nonneg
  tend0 := by
    refine Q.tend0.congr fun j => ?_
    rw [Q.form_eq j (by ring)]
  tend1 := by
    refine Q.tend1.congr fun j => ?_
    rw [Q.form_eq j (by ring)]
  tend2 := by
    refine Q.tend2.congr fun j => ?_
    rw [Q.form_eq j (by ring)]

end QuadPairs

/-- Quadrature pairs of the reflected pairs of `(W, c)` at the lattice `x`. -/
abbrev LatticeQuadPairs {G : YM.Gauge} (C : YM.Family G) (x : ℕ × ℕ) {m : ℕ}
    (W : Fin m → YM.Table.PastTest C.book YM.timeAxis) (c : Fin m → ℂ) : Type :=
  QuadPairs G (C.beta x.1 x.2) (C.side x.1 x.2) (C.S.denominator x.1).val
    (pairRe C x W W c) (pairRe C x W (fun j => shiftTest (half + half) (W j)) c)
    (pairRe C x W (fun j => shiftTest (half + half + (half + half)) (W j)) c)

/-- **T7a-ii, the reflected pairs as limits of quadrature traces (open; their library, not proved here).** For a
family with their history and a `Final`, for every combination of smeared words, at all large lattices of the order
the reflected pairs have quadrature pairs: positive semidefinite matrices of `heat` with the Wilson traces and a
matrix of the insertions `A`, with the pairs the limits of `re tr(A* Hᵘ A Hᵛ) / z`. -/
def QuadratureForm : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∀ C : YM.Family g.core, C.Makes →
    ∀ (o : YM.Extraction.Order) (S : YM.Table C.book), YM.Spec.Final C o S →
      ∀ (m : ℕ) (W : Fin m → YM.Table.PastTest C.book YM.timeAxis) (c : Fin m → ℂ),
        ∀ᶠ x in o.fuse, Nonempty (LatticeQuadPairs C x W c)

/-- **T7a from T7a-ii.** -/
theorem transferForm_of_quadrature (h : QuadratureForm) : TransferForm := by
  intro g hg C hm o S F m W c
  exact (h g hg C hm o S F m W c).mono fun x ⟨Q⟩ => ⟨Q.toPairRep⟩

/-- **T7c on quadrature pairs (open).** -/
def QuadThermal : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∀ C : YM.Family g.core, C.Makes →
    ∀ (o : YM.Extraction.Order) (S : YM.Table C.book), YM.Spec.Final C o S →
      ∀ (m : ℕ) (W : Fin m → YM.Table.PastTest C.book YM.timeAxis) (c : Fin m → ℂ) (ε : ℝ), 0 < ε →
        ∀ᶠ x in o.fuse, ∃ Q : LatticeQuadPairs C x W c, ∀ᶠ j in atTop, Q.toPairRep.thermal j ≤ ε

/-- **T7c from its form on quadrature pairs.** -/
theorem thermalVanishes_of_quadThermal (h : QuadThermal) : ThermalVanishes := by
  intro g hg C hm o S F m W c ε hε
  exact (h g hg C hm o S F m W c ε hε).mono fun x ⟨Q, hQ⟩ => ⟨Q.toPairRep, hQ⟩

end YangMills.TransferTrace

namespace YangMills

open TransferTrace TimeDefectRoute

/-- **The terminal from the time-defect inputs and T7c on quadrature pairs.** -/
theorem jointExistenceWithGap_of_timeDefect_quad (hA : FamilyTimeDefect) (hC : QuadThermal) :
    JointExistenceWithGap :=
  jointExistenceWithGap_of_timeDefect_thermal hA (thermalVanishes_of_quadThermal hC)

end YangMills
