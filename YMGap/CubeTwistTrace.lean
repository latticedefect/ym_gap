import YMGap.CubeAction

/-!
# The symmetrised quadrature twisted by a cube move, and the cube-twisted partition functions (2026-11-20)

## Where this comes from

The step S6 of `CubeSkeleton` asked the ratio on the cube-fixed block of a cube-adapted form (`a1gRatio_connected`, the
open step until this file; now a theorem from the A₁g rung of `CubeA1g`, which is the open step). The traces of that
block are `tr(H^N P)`, `P = avgMat = (1/|Γ|) Σ_f M_f` (`CubeTransfer.proj_pow`), so they are averages of the twisted
traces `tr(H^N M_f)`. On the symmetrised quadrature (`CubeTransferQuad.symMat`) a move of the indices is a move of the
second argument of the kernel: the weights `symPiece` depend only on the quadrature tile, not on the group element.

## What is here

* `twistK f k = fun a b => k a (f • b)`.
* **`symMat_mul_moveMat`**: `symMat k · M_f = symMat (twistK f k)`, on the nose (`M_f = CubeTransfer.moveMat f` under
  `finAct`, `(M_f)_{z j} = 1` iff `f • j = z`).
* `symMat_pow_succ_mul_moveMat`: `(symMat T)^{m+1} M_f = (symMat T)^m · symMat (twistK f T)`.
* `trace_mul_avgMat`: `tr(A · avgMat) = |Γ|⁻¹ Σ_f tr(A M_f)`.
* On their leaf space: **`twistZ β g N`**, the cyclic integral over `trans n G timeAxis` of `N − 1` copies of `heat`
  and one copy closed through the cube move `g` (no quadrature in it); **`ZA β N = |Γ|⁻¹ Σ_g twistZ β g N`**, the
  cube-averaged (A₁g) partition function; `twistZ_one`: at `g = 1` it is their `closed` of `N` copies of `heat`, the
  Wilson partition function at time period `N`.

## Not here

The limits (`CubeChessSym.symMat_twist_tendsto`, `symMat_avg_tendsto`, which use `symMat_learns`). `twistZ` is left as
the named twisted cyclic integral: its identification with a Wilson partition function on the lattice glued through `g`
is not made.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.CubeSkeleton

open Matrix MeasureTheory YangMills.CubeTransfer YM.TimeKernel YM.Analysis

section generic

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) (Γ : Type*) [Group Γ] [Fintype Γ] [MulAction Γ X]

/-- **The kernel moved in its second argument**: `twistK f k a b = k a (f • b)`. -/
def twistK (f : Γ) (k : K X) : K X := fun a b => k a (f • b)

omit [MulAction Γ X] in
lemma symIdx_finAct (Q : Quad X) (f : Γ) (c : Fin (Fintype.card (Γ × Fin Q.size))) :
    symIdx Γ Q ((finAct Γ Q).smul f c) = (f * (symIdx Γ Q c).1, (symIdx Γ Q c).2) := by
  show symIdx Γ Q ((symIdx Γ Q).symm _) = _
  rw [Equiv.apply_symm_apply]
  rfl

/-- **A move of the indices is a move of the kernel**: `symMat k · M_f = symMat (twistK f k)`. -/
theorem symMat_mul_moveMat (Q : Quad X) (k : K X) (f : Γ) :
    symMat μ Γ Q k * @moveMat _ Γ _ (finAct Γ Q) f = symMat μ Γ Q (twistK Γ f k) := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single ((finAct Γ Q).smul f j)]
  · have h1 : (@moveMat _ Γ _ (finAct Γ Q) f) ((finAct Γ Q).smul f j) j = 1 := by
      simp only [moveMat, Matrix.of_apply]
      exact if_pos rfl
    rw [h1, mul_one]
    show symSample μ Γ Q k (symIdx Γ Q i) (symIdx Γ Q ((finAct Γ Q).smul f j))
      = symSample μ Γ Q (twistK Γ f k) (symIdx Γ Q i) (symIdx Γ Q j)
    rw [symIdx_finAct]
    simp only [symSample, symPiece, Matrix.of_apply, twistK, mul_smul]
  · intro b _ hb
    have h0 : (@moveMat _ Γ _ (finAct Γ Q) f) b j = 0 := by
      simp only [moveMat, Matrix.of_apply]
      exact if_neg (fun h => hb h.symm)
    rw [h0, mul_zero]
  · simp

/-- `(symMat T)^{m+1} M_f = (symMat T)^m · symMat (twistK f T)`. -/
lemma symMat_pow_succ_mul_moveMat (Q : Quad X) (T : K X) (f : Γ) (m : ℕ) :
    symMat μ Γ Q T ^ (m + 1) * @moveMat _ Γ _ (finAct Γ Q) f = symMat μ Γ Q T ^ m * symMat μ Γ Q (twistK Γ f T) := by
  rw [pow_succ, Matrix.mul_assoc, symMat_mul_moveMat]

/-- `tr(A · avgMat) = |Γ|⁻¹ Σ_f tr(A M_f)`. -/
lemma trace_mul_avgMat {d : ℕ} [MulAction Γ (Fin d)] (A : Matrix (Fin d) (Fin d) ℂ) :
    (A * avgMat (Γ := Γ)).trace = ((Fintype.card Γ : ℂ))⁻¹ * ∑ f : Γ, (A * moveMat f).trace := by
  unfold avgMat
  rw [Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_sum, Matrix.trace_sum, smul_eq_mul]

end generic

section leaf

open YM YM.Lattice YM.Slice

variable {G : Gauge} {n : Side}

/-- **The cube-twisted partition function of a slice**: the cyclic integral over their slice measure of `N − 1` copies
of `heat` and one copy closed through the cube move `g`, the trace of `heat^N` composed with the move. No quadrature. -/
def twistZ (β : ℝ) (g : CubeG) (N : ℕ) : ℂ :=
  closed (trans n G timeAxis)
    (List.replicate (N - 1) (heat (G := G) (n := n) timeAxis β) ++ [fun a b => heat timeAxis β a (cubeSmul g b)])

/-- **The cube-averaged (A₁g) partition function**: `|Γ|⁻¹ Σ_g twistZ β g N`. -/
def ZA (β : ℝ) (N : ℕ) : ℂ :=
  ((Fintype.card CubeG : ℂ))⁻¹ * ∑ g : CubeG, twistZ (G := G) (n := n) β g N

/-- At the identity the twisted partition function is their `closed` of `N` copies of `heat`. -/
lemma twistZ_one (β : ℝ) {N : ℕ} (hN : 0 < N) :
    twistZ (G := G) (n := n) β 1 N = closed (trans n G timeAxis) (List.replicate N (heat timeAxis β)) := by
  unfold twistZ
  have e : (fun a b => heat (G := G) (n := n) timeAxis β a (cubeSmul 1 b)) = heat timeAxis β := by
    funext a b; rw [cubeSmul_one]
  rw [e]
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_lt hN
  rw [show 0 + M + 1 - 1 = M by omega, show 0 + M + 1 = M + 1 by omega, List.replicate_succ']

end leaf

end YangMills.CubeSkeleton
