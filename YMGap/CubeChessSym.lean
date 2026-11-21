import YMGap.CubePlaquettes
import YMGap.CubeTwistTrace

/-!
# Their chessboard pairs rebuilt on the symmetrised quadrature of the cube (2026-11-20)

## Where this comes from

Step S3b of `CubeSkeleton`. `ChessThermal.brickChess` builds the chessboard pairs of a slab observable `D` from the
quadrature matrices of `heat` and of the kernel `D.pulse β` on their quadrature `Quad.shrink` of the leaf space. Here the
same matrices are taken on the symmetrised quadrature of the cube (`CubeTransferQuad.symMat`): its indices carry the
cube action, `heat` is invariant (`CubePlaquettes.heat_cubeAct`), so with the kernel of `D` invariant the projection is
`symProj` and the form is cube-adapted.

## What is here

* Any space with a finite group of moves: `trace_submatrix_equiv`, `prod_map_submatrix`, `symMat_prod_trace`,
  **`symMat_learns`** (their `learns` on `Fin`), `star_symMat`, `symMat_psd`, `symMat_pair_tendsto`,
  `symMat_chess_tendsto`, `symMat_pow_tendsto`, `symMat_trace_pos`.
* The leaf space: `heat_real_nonneg` (their `heat` is real and nonnegative, `weight_pos`), **`symChess`** (chessboard
  pairs with a projection on the symmetrised quadrature, for a slab whose kernel is cube-invariant) and
  **`symChess_adapted`** (it is `CubeSkeleton.CubeAdapted`).

## Not here

That the slab of an orbit family can be chosen with a cube-invariant kernel (`CubeSkeleton.orbitSlab_invariant`).
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.CubeSkeleton

open Filter MeasureTheory Function Matrix
open YM.TimeKernel YM.Analysis YangMills.CubeTransfer
open scoped Topology ComplexOrder Matrix.Norms.Frobenius

section generic

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) (Γ : Type*) [Group Γ] [Fintype Γ] [MulAction Γ X]

lemma trace_submatrix_equiv {ι κ : Type*} [Fintype ι] [Fintype κ] (M : Matrix ι ι ℂ) (e : κ ≃ ι) :
    (M.submatrix e e).trace = M.trace := by
  unfold Matrix.trace
  exact Equiv.sum_comp e (fun i => M.diag i)

lemma prod_map_submatrix {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (L : List (Matrix ι ι ℂ)) (e : κ ≃ ι) :
    (L.map (fun M => M.submatrix e e)).prod = L.prod.submatrix e e := by
  induction L with
  | nil => simp [submatrix_one_equiv]
  | cons M L ih => rw [List.map_cons, List.prod_cons, List.prod_cons, ih, submatrix_mul_equiv]

lemma symMat_eq (Q : Quad X) (k : K X) :
    symMat μ Γ Q k = (symSample μ Γ Q k).submatrix (symIdx Γ Q) (symIdx Γ Q) := rfl

lemma symMat_prod_trace [DecidableEq Γ] (Q : Quad X) (L : List (K X)) :
    ((L.map (symMat μ Γ Q)).prod).trace = ((L.map (symSample μ Γ Q)).prod).trace := by
  have e : L.map (symMat μ Γ Q) = (L.map (symSample μ Γ Q)).map (fun M => M.submatrix (symIdx Γ Q) (symIdx Γ Q)) := by
    rw [List.map_map]; rfl
  rw [e, prod_map_submatrix, trace_submatrix_equiv]

lemma star_symMat (Q : Quad X) (k : K X) : star (symMat μ Γ Q k) = symMat μ Γ Q (op k) := by
  rw [symMat_eq, symMat_eq, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix, symSample_conjTranspose]

lemma symMat_psd [DecidableEq Γ] (Q : Quad X) (k : K X) (h : YM.Analysis.NNKernel k) :
    (symMat μ Γ Q k).PosSemidef := by
  rw [symMat_eq]; exact (symSample_psd μ Γ Q k h).submatrix _

variable [MetricSpace X] [BorelSpace X] [CompactSpace X] [SecondCountableTopology X] [IsFiniteMeasure μ]
  [DecidableEq Γ]

/-- **Their `learns` for the symmetrised quadrature on `Fin`.** -/
theorem symMat_learns (hcont : ∀ f : Γ, Continuous (fun x : X => f • x))
    (hmp : ∀ f : Γ, MeasurePreserving (fun x : X => f • x) μ μ) (k : List (K X)) (hp : k ≠ [])
    (h : ∀ i ∈ k, Continuous (uncurry i)) :
    Tendsto (fun i => ((k.map (symMat μ Γ (Quad.shrink X i))).prod).trace) atTop (𝓝 (closed μ k)) :=
  (symSample_learns μ Γ hcont hmp k hp h).congr fun _ => (symMat_prod_trace μ Γ _ k).symm

variable (hcont : ∀ f : Γ, Continuous (fun x : X => f • x))
  (hmp : ∀ f : Γ, MeasurePreserving (fun x : X => f • x) μ μ)
include hcont hmp

theorem symMat_pow_tendsto (T : K X) (hT : Continuous (uncurry T)) {N : ℕ} (hN : 0 < N) :
    Tendsto (fun i => ((symMat μ Γ (Quad.shrink X i) T) ^ N).trace) atTop (𝓝 (closed μ (List.replicate N T))) := by
  have h := symMat_learns μ Γ hcont hmp (List.replicate N T) (by simp [hN.ne'])
    (fun i hi => (List.mem_replicate.mp hi).2 ▸ hT)
  simpa only [List.map_replicate, List.prod_replicate] using h

theorem symMat_pair_tendsto (T P : K X) (hT : Continuous (uncurry T)) (hP : Continuous (uncurry P)) (u v : ℕ) :
    Tendsto (fun i => (star (symMat μ Γ (Quad.shrink X i) P) * symMat μ Γ (Quad.shrink X i) T ^ u
        * symMat μ Γ (Quad.shrink X i) P * symMat μ Γ (Quad.shrink X i) T ^ v).trace) atTop
      (𝓝 (closed μ (op P :: (List.replicate u T ++ P :: List.replicate v T)))) := by
  have hc : ∀ i ∈ op P :: (List.replicate u T ++ P :: List.replicate v T), Continuous (uncurry i) := by
    intro i hi
    simp only [List.mem_cons, List.mem_append, List.mem_replicate] at hi
    rcases hi with rfl | ⟨_, rfl⟩ | rfl | ⟨_, rfl⟩
    exacts [BrickPairs.op_possible hP, hT, hP, hT]
  refine (symMat_learns μ Γ hcont hmp _ (by simp) hc).congr fun i => ?_
  simp only [List.map_cons, List.map_append, List.map_replicate, List.prod_cons, List.prod_append,
    List.prod_replicate]
  rw [star_symMat]
  simp only [Matrix.mul_assoc]

theorem symMat_chess_tendsto (P : K X) (hP : Continuous (uncurry P)) :
    Tendsto (fun i => (star (symMat μ Γ (Quad.shrink X i) P) * symMat μ Γ (Quad.shrink X i) P
        * (star (symMat μ Γ (Quad.shrink X i) P) * symMat μ Γ (Quad.shrink X i) P)).trace) atTop
      (𝓝 (closed μ [op P, P, op P, P])) := by
  have hc : ∀ i ∈ [op P, P, op P, P], Continuous (uncurry i) := by
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl
    exacts [BrickPairs.op_possible hP, hP, BrickPairs.op_possible hP, hP]
  refine (symMat_learns μ Γ hcont hmp _ (by simp) hc).congr fun i => ?_
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [star_symMat]
  simp only [Matrix.mul_assoc]

theorem symMat_trace_pos (T : K X) (hT : Continuous (uncurry T)) (hZ : 0 < (closed μ [T]).re) :
    ∀ᶠ i in atTop, 0 < (symMat μ Γ (Quad.shrink X i) T).trace.re := by
  have h := (Complex.continuous_re.tendsto _).comp (symMat_pow_tendsto μ Γ hcont hmp T hT one_pos)
  have h' : Tendsto (fun i => (symMat μ Γ (Quad.shrink X i) T).trace.re) atTop (𝓝 (closed μ [T]).re) := by
    simpa [Function.comp_def, List.replicate] using h
  exact h'.eventually (lt_mem_nhds hZ)

/-- **The twisted learns**: along `Quad.shrink X i`, `tr((symMat T)^{m+1} M_f)` tends to the cyclic integral of `m`
copies of `T` and one copy of `twistK f T` (the trace of `T^{m+1}` composed with the move `f`). -/
theorem symMat_twist_tendsto (T : K X) (hT : Continuous (uncurry T)) (f : Γ) (m : ℕ) :
    Tendsto (fun i => (symMat μ Γ (Quad.shrink X i) T ^ (m + 1)
        * @moveMat _ Γ _ (finAct Γ (Quad.shrink X i)) f).trace) atTop
      (𝓝 (closed μ (List.replicate m T ++ [twistK Γ f T]))) := by
  have hTf : Continuous (uncurry (twistK Γ f T)) :=
    hT.comp (continuous_fst.prodMk ((hcont f).comp continuous_snd))
  have hc : ∀ i ∈ List.replicate m T ++ [twistK Γ f T], Continuous (uncurry i) := by
    intro i hi
    simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hi
    rcases hi with ⟨_, rfl⟩ | rfl
    exacts [hT, hTf]
  refine (symMat_learns μ Γ hcont hmp _ (by simp) hc).congr fun i => ?_
  rw [symMat_pow_succ_mul_moveMat]
  simp only [List.map_append, List.map_replicate, List.prod_append, List.prod_replicate, List.map_cons,
    List.map_nil, List.prod_cons, List.prod_nil, mul_one]

/-- **The averaged twisted learns**: `tr((symMat T)^{m+1} avgMat)` tends to `|Γ|⁻¹ Σ_f` of the twisted cyclic
integrals. -/
theorem symMat_avg_tendsto (T : K X) (hT : Continuous (uncurry T)) (m : ℕ) :
    Tendsto (fun i => (symMat μ Γ (Quad.shrink X i) T ^ (m + 1)
        * @avgMat _ Γ _ (finAct Γ (Quad.shrink X i)) _).trace) atTop
      (𝓝 (((Fintype.card Γ : ℂ))⁻¹ * ∑ f : Γ, closed μ (List.replicate m T ++ [twistK Γ f T]))) := by
  have h := (tendsto_finsetSum Finset.univ fun f _ =>
    symMat_twist_tendsto μ Γ hcont hmp T hT f m).const_mul ((Fintype.card Γ : ℂ))⁻¹
  refine h.congr fun i => ?_
  letI := finAct Γ (Quad.shrink X i)
  exact (trace_mul_avgMat Γ _).symm

end generic

/-! ## The leaf space: the chessboard pairs on the symmetrised quadrature of the cube -/

section leaf

open YM YM.Lattice YM.Slice YM.Slice.Time YM.Wilson YangMills.TimeDefectRoute YangMills.TransferTrace
  YangMills.SliceGaussLaw YangMills.TraceConcentration YangMills.BrickPairs YangMills.ChessThermal

variable {G : YM.Gauge} {n : YM.Lattice.Side}

/-- **Their slab kernel is real and nonnegative** (`weight_pos`). -/
lemma heat_real_nonneg (β : ℝ) (X Y : Leaf G timeAxis n) :
    0 ≤ (heat timeAxis β X Y).re ∧ (heat timeAxis β X Y).im = 0 := by
  unfold heat
  rw [integral_complex_ofReal]
  refine ⟨?_, Complex.ofReal_im _⟩
  rw [Complex.ofReal_re]
  exact integral_nonneg fun u => (weight_pos timeAxis β X Y u).le

lemma re_div_shift {f : ℕ → ℂ} {c : ℂ} (h : Tendsto f atTop (𝓝 c)) {Z : ℝ} (hZ : Z ≠ 0) {m : ℂ}
    (hc : c = (Z : ℂ) * m) (K₀ : ℕ) : Tendsto (fun j => (f (j + K₀)).re / Z) atTop (𝓝 m.re) := by
  have h' := ((Complex.continuous_re.tendsto _).comp h).div_const Z
  rw [hc, Complex.re_ofReal_mul, mul_div_cancel_left₀ _ hZ] at h'
  exact (tendsto_add_atTop_iff_nat K₀).mpr h'

/-- The entries of the symmetrised sample matrix of `heat` are real and nonnegative. -/
lemma symMat_entry_real (μ : Measure (Leaf G timeAxis n)) (β : ℝ) (Q : Quad (Leaf G timeAxis n))
    (i i' : Fin (Fintype.card (CubeG × Fin Q.size))) :
    letI : MulAction CubeG (Leaf G timeAxis n) := cubeAct
    0 ≤ (symMat μ CubeG Q (heat timeAxis β) i i').re ∧ (symMat μ CubeG Q (heat timeAxis β) i i').im = 0 := by
  letI : MulAction CubeG (Leaf G timeAxis n) := cubeAct
  obtain ⟨h1, h2⟩ := heat_real_nonneg β (cubeSmul (symIdx CubeG Q i).1 (Q.tag (symIdx CubeG Q i).2))
    (cubeSmul (symIdx CubeG Q i').1 (Q.tag (symIdx CubeG Q i').2))
  change 0 ≤ (symPiece μ CubeG Q (symIdx CubeG Q i) * heat timeAxis β (cubeSmul (symIdx CubeG Q i).1
      (Q.tag (symIdx CubeG Q i).2)) (cubeSmul (symIdx CubeG Q i').1 (Q.tag (symIdx CubeG Q i').2))
      * symPiece μ CubeG Q (symIdx CubeG Q i')).re ∧
    (symPiece μ CubeG Q (symIdx CubeG Q i) * heat timeAxis β (cubeSmul (symIdx CubeG Q i).1
      (Q.tag (symIdx CubeG Q i).2)) (cubeSmul (symIdx CubeG Q i').1 (Q.tag (symIdx CubeG Q i').2))
      * symPiece μ CubeG Q (symIdx CubeG Q i')).im = 0
  generalize heat timeAxis β (cubeSmul (symIdx CubeG Q i).1 (Q.tag (symIdx CubeG Q i).2))
    (cubeSmul (symIdx CubeG Q i').1 (Q.tag (symIdx CubeG Q i').2)) = z at h1 h2 ⊢
  have hz : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl (by simp [h2])
  unfold symPiece
  rw [hz, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) h1) (Real.sqrt_nonneg _), rfl⟩

/-- The tags of the symmetrised quadrature are moved by the cube. -/
lemma symMat_tag (Q : Quad (Leaf G timeAxis n)) (g : CubeG)
    (a : Fin (Fintype.card (CubeG × Fin Q.size))) :
    cubeSmul (symIdx CubeG Q ((finAct CubeG Q).smul g a)).1 (Q.tag (symIdx CubeG Q ((finAct CubeG Q).smul g a)).2)
      = cubeSmul g (cubeSmul (symIdx CubeG Q a).1 (Q.tag (symIdx CubeG Q a).2)) := by
  show cubeSmul (symIdx CubeG Q ((symIdx CubeG Q).symm (g * (symIdx CubeG Q a).1, (symIdx CubeG Q a).2))).1
      (Q.tag (symIdx CubeG Q ((symIdx CubeG Q).symm (g * (symIdx CubeG Q a).1, (symIdx CubeG Q a).2))).2) = _
  rw [Equiv.apply_symm_apply]
  exact cubeSmul_mul g _ _

/-- **The cube-fixed traces of the symmetrised quadrature of `heat` tend to the A₁g partition function**:
`re tr((symMat heat)^N avgMat) → re ZA β N` along the quadratures, from any shift `K`. -/
theorem symHeat_avg_tendsto (β : ℝ) (K : ℕ) {N : ℕ} (hN : 0 < N) :
    letI : @BorelSpace (Leaf G YM.timeAxis n) (MetricSpace.toPseudoMetricSpace (α := Leaf G YM.timeAxis n)).toUniformSpace.toTopologicalSpace (inferInstance : MeasurableSpace _) := instBorelSpaceLeaf _
    letI : @CompactSpace (Leaf G YM.timeAxis n) (MetricSpace.toPseudoMetricSpace (α := Leaf G YM.timeAxis n)).toUniformSpace.toTopologicalSpace := (inferInstance : CompactSpace (Leaf G YM.timeAxis n))
    letI : MulAction CubeG (Leaf G timeAxis n) := cubeAct
    Tendsto (fun j => (trace (symMat (trans n G YM.timeAxis) CubeG (Quad.shrink (Leaf G YM.timeAxis n) (j + K))
        (heat (G := G) (n := n) YM.timeAxis β) ^ N
        * @avgMat _ CubeG _ (finAct CubeG (Quad.shrink (Leaf G YM.timeAxis n) (j + K))) _)).re) atTop
      (𝓝 (ZA (G := G) (n := n) β N).re) := by
  letI : @BorelSpace (Leaf G YM.timeAxis n) (MetricSpace.toPseudoMetricSpace (α := Leaf G YM.timeAxis n)).toUniformSpace.toTopologicalSpace (inferInstance : MeasurableSpace _) := instBorelSpaceLeaf _
  letI : @SecondCountableTopology (Leaf G YM.timeAxis n) (MetricSpace.toPseudoMetricSpace (α := Leaf G YM.timeAxis n)).toUniformSpace.toTopologicalSpace := instSecondCountableTopologyLeaf _
  letI : @CompactSpace (Leaf G YM.timeAxis n) (MetricSpace.toPseudoMetricSpace (α := Leaf G YM.timeAxis n)).toUniformSpace.toTopologicalSpace := (inferInstance : CompactSpace (Leaf G YM.timeAxis n))
  letI : MulAction CubeG (Leaf G timeAxis n) := cubeAct
  have hcont := fun f : CubeG => cubeSmul_continuous (G := G) (n := n) f
  have hmp := fun f : CubeG => cubeSmul_measurePreserving (G := G) (n := n) f
  have hT : Continuous (uncurry (heat (G := G) (n := n) YM.timeAxis β)) := heat_cont YM.timeAxis β
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_lt hN
  have h := (Complex.continuous_re.tendsto _).comp
    (symMat_avg_tendsto (trans n G YM.timeAxis) CubeG hcont hmp _ hT M)
  have h' := (tendsto_add_atTop_iff_nat K).mpr h
  rw [show 0 + M + 1 = M + 1 by omega]
  unfold ZA twistZ
  rw [show M + 1 - 1 = M by omega]
  exact h'

/-- **A cube-adapted form**: at every step the indices carry a cube action; the projection is the average of it; the
matrix is invariant with real nonnegative entries; and every index has a tag in the leaf space, moved by the cube,
with `H = w · heat(tag, tag) · w`; and the traces of the cube-fixed block `re tr(H^N P)` tend to the A₁g
partition function `re ZA β N` (`CubeTwistTrace.ZA`) for every `N > 0` (supplied by `symHeat_avg_tendsto`). -/
def CubeAdapted {G : YM.Gauge} {β : ℝ} {n : YM.Lattice.Side} {k : ℕ} {P0 P1 P2 Ch : ℝ}
    (Q : CubeChess G β n k P0 P1 P2 Ch) : Prop :=
  ∀ j, ∃ act : MulAction CubeG (Fin (Q.d j)),
    (Q.proj j).P = @avgMat (Q.d j) CubeG _ act _ ∧
    (∀ (g : CubeG) i i', Q.H j (act.smul g i) (act.smul g i') = Q.H j i i') ∧
    (∀ i i', 0 ≤ (Q.H j i i').re ∧ (Q.H j i i').im = 0) ∧
    (∃ (tag : Fin (Q.d j) → Leaf G timeAxis n) (w : Fin (Q.d j) → ℝ),
      (∀ (g : CubeG) i, tag (act.smul g i) = cubeSmul g (tag i)) ∧
      ∀ i i', Q.H j i i' = (w i : ℂ) * heat timeAxis β (tag i) (tag i') * (w i' : ℂ)) ∧
    ∀ N, 0 < N → Tendsto (fun j' => (trace (Q.H j' ^ N * (Q.proj j').P)).re) atTop
      (𝓝 (ZA (G := G) (n := n) β N).re)

/-- Cube-adapted chessboard pairs with the same matrices, for equal pairs and chessboard limit. -/
def cubeRecast {G : YM.Gauge} {β : ℝ} {n : YM.Lattice.Side} {k : ℕ} {P0 P1 P2 Ch P0' P1' P2' Ch' : ℝ}
    (Q : CubeChess G β n k P0 P1 P2 Ch) (h0 : P0' = P0) (h1 : P1' = P1) (h2 : P2' = P2) (hc : Ch' = Ch) :
    CubeChess G β n k P0' P1' P2' Ch' :=
  { Q with tend0 := h0 ▸ Q.tend0, tend1 := h1 ▸ Q.tend1, tend2 := h2 ▸ Q.tend2, chess := hc ▸ Q.chess }

lemma adapted_cubeRecast {G : YM.Gauge} {β : ℝ} {n : YM.Lattice.Side} {k : ℕ}
    {P0 P1 P2 Ch P0' P1' P2' Ch' : ℝ} (Q : CubeChess G β n k P0 P1 P2 Ch) (h0 : P0' = P0) (h1 : P1' = P1)
    (h2 : P2' = P2) (hc : Ch' = Ch) (hQ : CubeAdapted Q) : CubeAdapted (cubeRecast Q h0 h1 h2 hc) := hQ

/-- **Chessboard pairs with the cube projection, on the symmetrised quadrature**, for a slab that is a quarter of the
torus and whose kernel is invariant under the cube: `ChessThermal.brickChess` with `symMat` in place of their
`sample`, and `symProj` as the projection. -/
def symChess (D : Brick YM.timeAxis G n) {β : ℝ} (hβ : 0 ≤ β) (b : Per n) {k R : ℕ}
    (h : 2 * D.width + (R + 2 * k) = n.val) (h4 : 4 * D.width = n.val)
    (hD : ∀ (g : CubeG) X Y, D.pulse β (cubeSmul g X) (cubeSmul g Y) = D.pulse β X Y) :
    {Q : CubeChess G β n k (brickPair D β b 0) (brickPair D β b k) (brickPair D β b (2 * k)) (chessOf D β b) //
      CubeAdapted Q} := by
  letI : @BorelSpace (Leaf G YM.timeAxis n) (MetricSpace.toPseudoMetricSpace (α := Leaf G YM.timeAxis n)).toUniformSpace.toTopologicalSpace (inferInstance : MeasurableSpace _) := instBorelSpaceLeaf _
  letI : @SecondCountableTopology (Leaf G YM.timeAxis n) (MetricSpace.toPseudoMetricSpace (α := Leaf G YM.timeAxis n)).toUniformSpace.toTopologicalSpace := instSecondCountableTopologyLeaf _
  letI : @CompactSpace (Leaf G YM.timeAxis n) (MetricSpace.toPseudoMetricSpace (α := Leaf G YM.timeAxis n)).toUniformSpace.toTopologicalSpace := (inferInstance : CompactSpace (Leaf G YM.timeAxis n))
  letI : MulAction CubeG (Leaf G timeAxis n) := cubeAct
  have hcont := fun f : CubeG => cubeSmul_continuous (G := G) (n := n) f
  have hmp := fun f : CubeG => cubeSmul_measurePreserving (G := G) (n := n) f
  have hpos := step_positive YM.timeAxis (G := G) (n := n) hβ
  have hT : Continuous (uncurry (heat (G := G) (n := n) YM.timeAxis β)) := heat_cont YM.timeAxis β
  have hP : Continuous (uncurry (D.pulse β)) := testB_cont β D.symbol D.reads
  have hTi := fun (f : CubeG) (x y : Leaf G timeAxis n) => heat_cubeAct (G := G) (n := n) β f x y
  have hZ1 : 0 < (closed (trans n G YM.timeAxis) [heat (G := G) (n := n) YM.timeAxis β]).re :=
    SliceDoubling.periodZ_pos (G := G) (n := n) YM.timeAxis β hβ one_pos
  have hev := eventually_atTop.mp
    (symMat_trace_pos (trans n G YM.timeAxis) CubeG hcont hmp _ hT hZ1)
  have hZ : (partition G n β : ℝ) ≠ 0 := (partition_pos (G := G) (n := n) β).ne'
  have hside : (closed (trans n G YM.timeAxis)
      (List.replicate n.val (heat (G := G) (n := n) YM.timeAxis β))).re = partition G n β := by
    have h := periodZ_side (G := G) (n := n) YM.timeAxis β
    unfold periodZ at h
    rw [h]; exact Complex.ofReal_re _
  have hunit : Tendsto (fun j => ((symMat (trans n G YM.timeAxis) CubeG
      (Quad.shrink (Leaf G YM.timeAxis n) (j + hev.choose)) (heat (G := G) (n := n) YM.timeAxis β)) ^ n.val).trace.re
        / partition G n β) atTop (𝓝 1) := by
    have h := ((Complex.continuous_re.tendsto _).comp
      (symMat_pow_tendsto (trans n G YM.timeAxis) CubeG hcont hmp _ hT n.pos)).div_const (partition G n β : ℝ)
    rw [hside, div_self hZ] at h
    exact (tendsto_add_atTop_iff_nat hev.choose).mpr h
  refine ⟨
    { d := fun j => Fintype.card (CubeG × Fin (Quad.shrink (Leaf G YM.timeAxis n) (j + hev.choose)).size)
      H := fun j => symMat (trans n G YM.timeAxis) CubeG (Quad.shrink (Leaf G YM.timeAxis n) (j + hev.choose))
        (heat (G := G) (n := n) YM.timeAxis β)
      psd := fun j => symMat_psd _ _ _ _ hpos
      trpos := fun j => hev.choose_spec _ (Nat.le_add_left _ _)
      traces := fun N hN =>
        (tendsto_add_atTop_iff_nat hev.choose).mpr
          ((Complex.continuous_re.tendsto _).comp
            (symMat_pow_tendsto (trans n G YM.timeAxis) CubeG hcont hmp _ hT hN))
      A := fun j => symMat (trans n G YM.timeAxis) CubeG (Quad.shrink (Leaf G YM.timeAxis n) (j + hev.choose))
        (D.pulse β)
      z := fun _ => partition G n β
      z_pos := fun _ => partition_pos (G := G) (n := n) β
      R := R
      tend0 := re_div_shift (symMat_pair_tendsto (trans n G YM.timeAxis) CubeG hcont hmp _ _ hT hP 0 (R + 2 * k))
        hZ (pair_closed D 0 (R + 2 * k) β b (by omega)) hev.choose
      tend1 := re_div_shift (symMat_pair_tendsto (trans n G YM.timeAxis) CubeG hcont hmp _ _ hT hP k (R + k))
        hZ (pair_closed D k (R + k) β b (by omega)) hev.choose
      tend2 := re_div_shift (symMat_pair_tendsto (trans n G YM.timeAxis) CubeG hcont hmp _ _ hT hP (2 * k) R)
        hZ (pair_closed D (2 * k) R β b (by omega)) hev.choose
      period := by omega
      chess := re_div_shift (symMat_chess_tendsto (trans n G YM.timeAxis) CubeG hcont hmp _ hP) hZ
        (chess_closed D β b h4) hev.choose
      unit := hunit
      proj := fun j => symProj (trans n G YM.timeAxis) CubeG _ hTi (fun f x y => hD f x y) }, ?_⟩
  intro j
  refine ⟨finAct CubeG (Quad.shrink (Leaf G YM.timeAxis n) (j + hev.choose)), rfl,
    fun g i i' => symMat_invariant (trans n G YM.timeAxis) CubeG _ hTi g i i', ?_, ?_⟩
  · intro i i'
    exact symMat_entry_real (trans n G YM.timeAxis) β _ i i'
  · exact ⟨⟨_, _, fun g a => symMat_tag _ g a, fun a b' => rfl⟩, fun N hN => symHeat_avg_tendsto β hev.choose hN⟩

end leaf

end YangMills.CubeSkeleton
