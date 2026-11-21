import YMGap.CubeTransfer

/-!
# A quadrature whose indices a finite group permutes: the symmetrised quadrature (2026-11-20)

## Where this comes from

`CubeTransfer` labels the states of a quadrature pair by a projection commuting with the transfer matrix and the
insertion; for the average of a group acting on the indices (`avgProj`) the labelled states are the fixed ones. Their
quadrature (`YM.Analysis.Quad.shrink`) is a `Classical.choose` of a cover by balls: nothing relates its tiles to a move
of the space, which is the obstruction recorded in `CubeBridge`. This file gets round it for any finite group of
continuous, measure-preserving moves: keep their quadrature `Q`, and take all its images at once.

## The construction

The **symmetrised quadrature** of `Q` under `Γ` has the indices `Γ × Fin Q.size`, the tag `g • tag i` and the weight
`mass i / |Γ|` at `(g, i)`. Its sample matrix of a kernel `k` is
`S_k((g,i),(h,j)) = √(m_i/|Γ|) · k(g • t_i, h • t_j) · √(m_j/|Γ|)`.

* **`symSample_move`**: for a kernel invariant under the moves, `S_k((f g, i), (f h, j)) = S_k((g,i),(h,j))`: the group
  acts on the indices by left multiplication on the first factor and `S_k` is invariant. This is exactly what
  `CubeTransfer.avgProj` asks.
* **`symSample_trace`**: the trace of a product of sample matrices is `Σ_{g⃗} |Γ|^{−(n+1)} Σ_{i⃗} (∏ m_{i_a}) ·
  cycle(k)(g_a • t_{i_a})`: for each choice of moves `g⃗` a quadrature sum of their kind, of the moved cycle.
* **`symSample_learns`** (their `TimeKernel.learns` for the symmetrised quadrature): along `Q = Quad.shrink X i`, the
  traces of products of sample matrices of continuous kernels converge to the cyclic integral `closed μ k`. Each moved
  cycle converges to its integral by their `Quad.approximation`; the moves preserve `μ`, so each integral is the cyclic
  integral (`measurePreserving_pi`); the `|Γ|^{n+1}` choices average to it.
* `symSample_conjTranspose` (the adjoint is the sample of the adjoint kernel) and `symSample_psd` (a positive kernel
  gives a positive semidefinite matrix), as their `oriented` and `safe`.

## What it gives

A quadrature of their kind whose indices the group permutes, with the same limits of traces. With `heat` and an
insertion invariant under the moves, the matrices are invariant, `avgProj` applies, and `CubeTransfer`'s labelled
states are the states fixed by the group.

## Not here

The cube acting on their slice space. To build `CubeTransfer.LatticeCubeChess` with `P = avgProj` of the 48 spatial
signed permutations, the remaining input is: the 48 signed permutations of the spatial lattice act on their leaf space
`Leaf G timeAxis n` (the configurations of one time slice) by continuous maps preserving their measure
`trans n G timeAxis`; `heat` is invariant under them; and the slab observable of an orbit family (`ChessRoute.quarterSlab`
for `orbitTests W`) has an invariant kernel `D.pulse β`. Their family is covariant under lattice signed permutations
(`LatticeFamily.oriented`), which is the source for the last two; the action on `Leaf` is not in their library or here.
Then the symmetrised quadrature, reindexed to `Fin`, replaces `Quad.shrink` in `ChessThermal.brickChess`.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.CubeTransfer

open Filter MeasureTheory Function Matrix
open YM.TimeKernel YM.Analysis
open scoped Topology ComplexOrder

section sym

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) (Γ : Type*) [Group Γ] [Fintype Γ] [MulAction Γ X]

/-- The weight of an index of the symmetrised quadrature: `√(m_i/|Γ|)`. -/
def symPiece (Q : Quad X) (x : Γ × Fin Q.size) : ℂ := ↑(√(Q.mass μ x.2 / Fintype.card Γ))

/-- **The sample matrix of the symmetrised quadrature**: `√(m_i/|Γ|) k(g • t_i, h • t_j) √(m_j/|Γ|)`. -/
def symSample (Q : Quad X) (k : K X) : Matrix (Γ × Fin Q.size) (Γ × Fin Q.size) ℂ :=
  Matrix.of fun x y => symPiece μ Γ Q x * k (x.1 • Q.tag x.2) (y.1 • Q.tag y.2) * symPiece μ Γ Q y

omit [Group Γ] [MulAction Γ X] in
lemma symPiece_sq (Q : Quad X) (x : Γ × Fin Q.size) :
    symPiece μ Γ Q x * symPiece μ Γ Q x = ((Q.mass μ x.2 / Fintype.card Γ : ℝ) : ℂ) := by
  unfold symPiece
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (div_nonneg (Q.mass_nonneg μ x.2) (Nat.cast_nonneg _))]

/-- **The moves permute the indices and fix the sample matrix of an invariant kernel**:
`S_k((f g, i), (f h, j)) = S_k((g, i), (h, j))`. -/
theorem symSample_move (Q : Quad X) {k : K X} (hk : ∀ (f : Γ) a b, k (f • a) (f • b) = k a b) (f : Γ)
    (x y : Γ × Fin Q.size) :
    symSample μ Γ Q k (f * x.1, x.2) (f * y.1, y.2) = symSample μ Γ Q k x y := by
  simp only [symSample, Matrix.of_apply, symPiece, mul_smul, hk]

/-- The adjoint of a sample matrix is the sample matrix of the adjoint kernel. -/
lemma symSample_conjTranspose (Q : Quad X) (k : K X) :
    (symSample μ Γ Q k).conjTranspose = symSample μ Γ Q (op k) := by
  ext1 x y
  simp only [symSample, symPiece, op, Matrix.conjTranspose_apply, Matrix.of_apply, star_mul', Complex.star_def,
    Complex.conj_ofReal]
  ring

/-- A positive kernel gives a positive semidefinite sample matrix. -/
lemma symSample_psd [DecidableEq Γ] (Q : Quad X) (k : K X) (h : YM.Analysis.NNKernel k) : (symSample μ Γ Q k).PosSemidef := by
  let W : Matrix (Γ × Fin Q.size) (Γ × Fin Q.size) ℂ := Matrix.diagonal (symPiece μ Γ Q)
  have e : symSample μ Γ Q k = Wᴴ * Matrix.of (fun x y => k (x.1 • Q.tag x.2) (y.1 • Q.tag y.2)) * W := by
    ext1 x y
    simp [W, diagonal_conjTranspose, symSample, symPiece]
  have hK : (Matrix.of (fun x y : Γ × Fin Q.size => k (x.1 • Q.tag x.2) (y.1 • Q.tag y.2))).PosSemidef := by
    have h1 := h (Fintype.card (Γ × Fin Q.size)) (fun t => (fun x : Γ × Fin Q.size => x.1 • Q.tag x.2)
      ((Fintype.equivFin (Γ × Fin Q.size)).symm t))
    have h2 := h1.submatrix (Fintype.equivFin (Γ × Fin Q.size))
    convert h2 using 1
    ext1 x y
    simp
  rw [e]
  exact Matrix.PosSemidef.conjTranspose_mul_mul_same hK _

/-- **The trace of a product of symmetrised sample matrices**: a sum over the moves `g⃗` of quadrature sums of the
moved cycle, with weight `|Γ|^{−(n+1)}`. -/
theorem symSample_trace [DecidableEq Γ] (Q : Quad X) {n : ℕ} (k : Fin (n + 1) → K X) :
    (YM.Holder.combine (fun a => symSample μ Γ Q (k a))).trace =
      ∑ g : Fin (n + 1) → Γ, (((Fintype.card Γ : ℝ) ^ (n + 1))⁻¹ : ℝ) •
        ∑ i : Fin (n + 1) → Fin Q.size, (∏ a, Q.mass μ (i a)) • cycle k (fun a => g a • Q.tag (i a)) := by
  have hw : YM.Holder.combine (fun a => symSample μ Γ Q (k a))
      = YM.Holder.combine (fun a => Matrix.of (Matrix.of.symm (symSample μ Γ Q (k a)))) := by
    simp only [Equiv.apply_symm_apply]
  rw [hw, walk_trace]
  rw [← Equiv.sum_comp (Equiv.arrowProdEquivProdArrow (Fin (n + 1)) (fun _ => Γ) (fun _ => Fin Q.size)).symm,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  set p : Fin (n + 1) → Γ × Fin Q.size := fun a => (g a, i a) with hp
  change cycle (fun j => Matrix.of.symm (symSample μ Γ Q (k j))) p = _
  have he : ∏ a, symPiece μ Γ Q (p (finRotate _ a)) = ∏ a, symPiece μ Γ Q (p a) :=
    Equiv.prod_comp (finRotate _) (fun a => symPiece μ Γ Q (p a))
  have hc : cycle (fun j => Matrix.of.symm (symSample μ Γ Q (k j))) p
      = (∏ a, (symPiece μ Γ Q (p a) * symPiece μ Γ Q (p a))) * cycle k (fun a => g a • Q.tag (i a)) := by
    unfold cycle symSample
    simp only [Equiv.symm_apply_apply, Finset.prod_mul_distrib, he]
    simp only [hp]
    ring
  rw [hc]
  simp only [symPiece_sq, hp]
  rw [← Complex.ofReal_prod, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    smul_smul, Complex.real_smul]
  congr 1
  push_cast
  ring

variable [MetricSpace X] [BorelSpace X] [CompactSpace X] [SecondCountableTopology X] [IsFiniteMeasure μ]

omit [Fintype Γ] in
/-- The cyclic integral of a cycle moved by a choice of moves is the cyclic integral. -/
lemma integral_moved_cycle {n : ℕ} (k : Fin (n + 1) → K X) (hk : ∀ a, Continuous (uncurry (k a)))
    (hmp : ∀ f : Γ, MeasurePreserving (fun x : X => f • x) μ μ) (g : Fin (n + 1) → Γ) :
    ∫ y, cycle k (fun a => g a • y a) ∂(Measure.pi fun _ => μ) = ∫ y, cycle k y ∂(Measure.pi fun _ => μ) := by
  have hpi : MeasurePreserving (fun (y : Fin (n + 1) → X) a => g a • y a) (Measure.pi fun _ => μ)
      (Measure.pi fun _ => μ) := measurePreserving_pi (fun _ => μ) (fun _ => μ) (fun a => hmp (g a))
  have hcont : Continuous (cycle k) := cont_cycle k hk
  rw [← integral_map hpi.measurable.aemeasurable, hpi.map_eq]
  rw [hpi.map_eq]
  exact hcont.aestronglyMeasurable

/-- **Their `learns` for the symmetrised quadrature**: along `Quad.shrink X i`, the traces of products of symmetrised
sample matrices of continuous kernels converge to the cyclic integral, for a finite group of continuous
measure-preserving moves. -/
theorem symSample_learns [DecidableEq Γ] (hcont : ∀ f : Γ, Continuous (fun x : X => f • x))
    (hmp : ∀ f : Γ, MeasurePreserving (fun x : X => f • x) μ μ) (k : List (K X)) (hp : k ≠ [])
    (h : ∀ i ∈ k, Continuous (Function.uncurry i)) :
    Tendsto (fun i => ((k.map (symSample μ Γ (Quad.shrink X i))).prod).trace) atTop (𝓝 (closed μ k)) := by
  rcases k with _ | ⟨k, l⟩
  · exact absurd rfl hp
  let V : Fin (l.length + 1) → K X := List.get (k :: l)
  have he : List.ofFn V = k :: l := List.ofFn_get _
  have hV : ∀ a, Continuous (uncurry (V a)) := fun a => h _ (List.get_mem _ _)
  have ht (i : ℕ) : ((List.map (symSample μ Γ (Quad.shrink X i)) (k :: l)).prod).trace
      = (YM.Holder.combine (fun a => symSample μ Γ (Quad.shrink X i) (V a))).trace := by
    rw [YM.Holder.combine]
    change _ = ((List.ofFn ((symSample μ Γ (Quad.shrink X i)) ∘ V)).prod).trace
    rw [← List.map_ofFn, he]
  simp_rw [ht, symSample_trace]
  have hcl : closed μ (k :: l) = ∑ _g : Fin (l.length + 1) → Γ,
      (((Fintype.card Γ : ℝ) ^ (l.length + 1))⁻¹ : ℝ) • closed μ (k :: l) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    have hne : ((Fintype.card Γ : ℝ) ^ (l.length + 1)) ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    push_cast
    rw [mul_inv_cancel₀ hne, one_smul]
  rw [hcl]
  refine tendsto_finsetSum _ fun g _ => (Tendsto.const_smul ?_ _)
  have hF : Continuous (fun y : Fin (l.length + 1) → X => cycle V (fun a => g a • y a)) :=
    (cont_cycle V hV).comp (continuous_pi fun a => (hcont (g a)).comp (continuous_apply a))
  have happ := Quad.approximation μ _ hF
  have hint : ∫ y, cycle V (fun a => g a • y a) ∂(Measure.pi fun _ => μ) = closed μ (k :: l) := by
    rw [integral_moved_cycle μ Γ V hV hmp g]
    rfl
  rw [hint] at happ
  exact happ

end sym

/-! ## On `Fin`: the projection onto the fixed states of the symmetrised quadrature -/

section glue

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) (Γ : Type*) [Group Γ] [Fintype Γ] [MulAction Γ X]

/-- The moves act on the indices `Γ × Fin N` by left multiplication on the first factor. -/
abbrev leftAct (N : ℕ) : MulAction Γ (Γ × Fin N) where
  smul f x := (f * x.1, x.2)
  one_smul x := by show ((1 : Γ) * x.1, x.2) = x; rw [one_mul]
  mul_smul a b x := by show (a * b * x.1, x.2) = (a * (b * x.1), x.2); rw [mul_assoc]

/-- The indices of the symmetrised quadrature on `Fin`. -/
def symIdx (Q : Quad X) : Fin (Fintype.card (Γ × Fin Q.size)) ≃ Γ × Fin Q.size := (Fintype.equivFin _).symm

/-- The action of the moves on the indices on `Fin`. -/
abbrev finAct (Q : Quad X) : MulAction Γ (Fin (Fintype.card (Γ × Fin Q.size))) :=
  letI := leftAct Γ Q.size
  (symIdx Γ Q).mulAction Γ

/-- The symmetrised sample matrix on `Fin`. -/
def symMat (Q : Quad X) (k : K X) : Matrix (Fin (Fintype.card (Γ × Fin Q.size)))
    (Fin (Fintype.card (Γ × Fin Q.size))) ℂ :=
  Matrix.of fun a b => symSample μ Γ Q k (symIdx Γ Q a) (symIdx Γ Q b)

/-- **The symmetrised sample matrix of an invariant kernel is invariant under the moves on `Fin`.** -/
theorem symMat_invariant (Q : Quad X) {k : K X} (hk : ∀ (f : Γ) a b, k (f • a) (f • b) = k a b) :
    letI := finAct Γ Q
    ∀ (f : Γ) (a b : Fin (Fintype.card (Γ × Fin Q.size))), symMat μ Γ Q k (f • a) (f • b) = symMat μ Γ Q k a b := by
  intro f a b
  have e : ∀ c, symIdx Γ Q (@HSMul.hSMul _ _ _ (@instHSMul _ _ (finAct Γ Q).toSMul) f c)
      = (f * (symIdx Γ Q c).1, (symIdx Γ Q c).2) := by
    intro c
    show symIdx Γ Q ((symIdx Γ Q).symm _) = _
    rw [Equiv.apply_symm_apply]
    rfl
  simp only [symMat, Matrix.of_apply]
  rw [e, e]
  exact symSample_move μ Γ Q hk f _ _

/-- **The projection onto the fixed states of the symmetrised quadrature** (`CubeTransfer.avgProj`), for `T` and `P`
invariant under the moves: the labelled states of `CubeTransfer` are then the states fixed by the moves. -/
def symProj (Q : Quad X) {T P : K X} (hT : ∀ (f : Γ) a b, T (f • a) (f • b) = T a b)
    (hP : ∀ (f : Γ) a b, P (f • a) (f • b) = P a b) :
    letI := finAct Γ Q
    Proj (symMat μ Γ Q T) (symMat μ Γ Q P) :=
  letI := finAct Γ Q
  avgProj Γ (symMat_invariant μ Γ Q hT) (symMat_invariant μ Γ Q hP)

end glue

end YangMills.CubeTransfer
