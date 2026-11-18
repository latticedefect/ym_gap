import YMGap.TransferTrace

/-!
# The bridge, first span: the reflected pair of a slab observable is a trace of the kernel (2026-11-17)

Tom, 2026-11-17: "we're not looking at their other seciotn and wiring"; then "Build the bridge".

`dag/THEIR_WIRING.md` (fact F5 of the plan): in the submission the time-slice kernel is used once, for reflection
positivity, and their limit semigroup never refers to it. The only statements that join the kernel's spectrum to
the limit are ours: `TimeDefectRoute.SliceTransferBridge`, reduced in `TransferTrace.lean` to `QuadratureForm`
(T7a-ii: the reflected pairs are limits of normalised traces `tr(A* Hᵘ A Hᵛ)` of quadrature matrices) and to the
excited-state part (T7c). `QuadratureForm` was open, "their library, not proved here". This file proves the part of
it that is about the kernel, for every slab observable, from their own tools.

## What is proved

* **`pair_trace_tendsto`** (any compact space, any continuous kernels `T`, `P`): the traces
  `tr(A_k* H_kᵘ A_k H_kᵛ)` of the quadrature matrices `H_k` of `T` and `A_k` of `P` converge to the cyclic
  integral of `P*`, `u` copies of `T`, `P`, `v` copies of `T`. (Their `TimeKernel.learns` and `oriented`.)
* `pairBraid D u v`: the reflected slab observable, `u` empty steps, the slab observable, `v` empty steps.
  `duration_pairBraid`, `word_pairBraid`, `cores_pairBraid`.
* **`pair_closed`**: on a torus whose time period is `2·width + u + v`, the Wilson partition function times the
  expectation of `(θD)(b) · D(b + width + u)` is that cyclic integral, with `T = heat` and `P` the kernel of `D`
  (their `Time.closed_eval`, `Brick.reflect_pulse`, `Brick.step_pulse`).
* `brickPair D β b u`: the real part of that expectation, the reflected pair of the slab observable at separation
  `u` lattice steps.
* **`brickQuad`**: quadrature pairs (`TransferTrace.QuadPairs`) for the pairs of a slab observable at the
  separations `0`, `k`, `2k`: the matrices of `heat` are positive semidefinite, their traces converge to the Wilson
  partition functions at every time period, the normalisation is the partition function, and the three pairs are
  the limits of `re tr(A* Hᵘ A Hᵛ) / Z` with `u + v = R + 2k`. So by `QuadPairs.toPairRep` the pairs of every slab
  observable have a transfer form `Σ w_{mn} μ_nᵘ μ_mᵛ` with `w ≥ 0`: on a torus, in every volume, at every
  `β ≥ 0`.
* **`SlabPairs`** (open; construction, their library): at all large lattices of the family the reflected pairs of
  a combination of smeared words at the shifts `0, 1, 2` are the pairs of one slab observable at the separations
  `0, k, 2k`. **`quadratureForm_of_slabPairs`**, **`transferForm_of_slabPairs`**: T7a-ii and T7a from it.
* `SlabThermal` (T7c on the slab's own quadrature) and **`quadThermal_of_slabThermal`**; the door
  **`jointExistenceWithGap_of_timeDefect_slab`**.

## What is open

* **`SlabPairs`** (**proved since, the same day: `YMGap/SlabPairs.lean`, `SlabPairs.slabPairs`; so T7a is a
  theorem, `YangMills.transferForm`**). That the smeared insertions of the family are one slab observable. No kernel, no quadrature,
  no spectrum is left in it, and their library has each piece (read 2026-11-17, not assembled here):
  - the reflected pair is the cut form of the smeared insertions, `form β (plane) (stem V) (stem Q)`
    (`YM.Extraction.Pairs.at_cut`);
  - an insertion reads a fixed stencil of lattice offsets around its site (`Family.localO`, `localSection`), so at
    all large lattices the smeared insertion of a past test is inside the half-torus
    (`YM.Extraction.Banks.hair`, `kept`). `SlabPairs` needs the same with the time window bounded by the support of
    the test, so that the two windows and `2k` further steps fit in the period: `kept` gives only the whole
    half-torus;
  - a continuous function that reads a time window is a slab observable (`YM.Slice.Time.selects`);
  - a shift of the test by a whole unit of time is the same slab observable `k` steps later (covariance of the
    insertions under lattice translations, `Family.rotated`; `Time.translation`);
  - the pull-back by the cut is the reflected slab observable (`YM.Cells.Present.turns_ref`).
* **The excited-state part** (`SlabThermal`, T7c): analysis, as before.
* **The gap of the spectra along the family** (`FamilySliceGapInput`): the open mathematics, as before.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.BrickPairs

open Matrix Filter MeasureTheory Function
open YM YM.Slice YM.Slice.Time YM.TimeKernel YM.Analysis YM.Wilson YM.Lattice
open YangMills.TimeDefectRoute YangMills.TransferTrace YangMills.SliceGaussLaw YangMills.TraceConcentration
open scoped Topology ComplexOrder Matrix.Norms.Frobenius

/-! ### Any compact space: a kernel with an insertion and its adjoint -/

section Kernel

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
  [MetricSpace X] [BorelSpace X] [CompactSpace X] [SecondCountableTopology X]

omit [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [SecondCountableTopology X] in
lemma op_possible {P : K X} (hP : Continuous (uncurry P)) : Continuous (uncurry (op P)) := by
  have e : uncurry (op P) = fun p : X × X => star (uncurry P p.swap) := by
    funext ⟨x, y⟩
    rfl
  rw [e]
  exact (hP.comp continuous_swap).star

/-- **The trace of `A* Hᵘ A Hᵛ` converges to the cyclic integral** of the adjoint kernel, `u` copies of `T`, the
kernel, `v` copies of `T`: `H_k`, `A_k` the quadrature matrices of `T` and `P`. -/
theorem pair_trace_tendsto (T P : K X) (hT : Continuous (uncurry T)) (hP : Continuous (uncurry P)) (u v : ℕ) :
    Tendsto (fun k => (star (sample μ (Quad.shrink X k) P) * sample μ (Quad.shrink X k) T ^ u
        * sample μ (Quad.shrink X k) P * sample μ (Quad.shrink X k) T ^ v).trace) atTop
      (𝓝 (closed μ (op P :: (List.replicate u T ++ P :: List.replicate v T)))) := by
  have hc : ∀ i ∈ op P :: (List.replicate u T ++ P :: List.replicate v T), Continuous (uncurry i) := by
    intro i hi
    simp only [List.mem_cons, List.mem_append, List.mem_replicate] at hi
    rcases hi with rfl | ⟨_, rfl⟩ | rfl | ⟨_, rfl⟩
    exacts [op_possible hP, hT, hP, hT]
  have h := learns μ (op P :: (List.replicate u T ++ P :: List.replicate v T)) (by simp) hc
  refine h.congr fun k => ?_
  simp only [List.map_cons, List.map_append, List.map_replicate, List.prod_cons, List.prod_append,
    List.prod_replicate]
  rw [← TimeKernel.oriented, Matrix.star_eq_conjTranspose]
  simp only [Matrix.mul_assoc]

/-- The same, real part, normalised, along a shifted sequence of quadratures. -/
theorem pair_re_tendsto (T P : K X) (hT : Continuous (uncurry T)) (hP : Continuous (uncurry P)) (u v : ℕ)
    {Z : ℝ} (hZ : Z ≠ 0) {m : ℂ}
    (hcl : closed μ (op P :: (List.replicate u T ++ P :: List.replicate v T)) = (Z : ℂ) * m) (K₀ : ℕ) :
    Tendsto (fun j => (star (sample μ (Quad.shrink X (j + K₀)) P) * sample μ (Quad.shrink X (j + K₀)) T ^ u
        * sample μ (Quad.shrink X (j + K₀)) P * sample μ (Quad.shrink X (j + K₀)) T ^ v).trace.re / Z) atTop
      (𝓝 m.re) := by
  have h := ((Complex.continuous_re.tendsto _).comp (pair_trace_tendsto μ T P hT hP u v)).div_const Z
  rw [hcl, Complex.re_ofReal_mul, mul_div_cancel_left₀ _ hZ] at h
  exact (tendsto_add_atTop_iff_nat K₀).mpr h

/-- The traces of the quadrature matrices of a kernel whose cyclic integral over one step is positive are
eventually positive. -/
theorem eventually_trace_pos (T : K X) (hT : Continuous (uncurry T)) (hZ : 0 < (closed μ [T]).re) :
    ∀ᶠ k in atTop, 0 < (sample μ (Quad.shrink X k) T).trace.re := by
  have h := (Complex.continuous_re.tendsto _).comp (quad_trace_tendsto μ T hT one_pos)
  have h' : Tendsto (fun k => (sample μ (Quad.shrink X k) T).trace.re) atTop (𝓝 (closed μ [T]).re) := by
    simpa [Function.comp_def, List.replicate] using h
  exact h'.eventually (lt_mem_nhds hZ)

end Kernel

/-! ### The Wilson kernel: the reflected pair of a slab observable -/

section Wilson

variable {G : YM.Gauge} {n : YM.Lattice.Side} {a : Axis}

/-- The braid of a reflected pair: the reflected slab observable, `u` empty steps, the slab observable, `v` empty
steps. -/
def pairBraid (D : Brick a G n) (u v : ℕ) : Braid a G n :=
  D.reflect :: (List.replicate u (Brick.step a G n) ++ D :: List.replicate v (Brick.step a G n))

lemma duration_pairBraid (D : Brick a G n) (u v : ℕ) :
    duration (pairBraid D u v) = 2 * D.width + (u + v) := by
  simp only [pairBraid, Time.starts, duration_append, duration_temp, Brick.reflect_width]
  omega

/-- The observable of the braid is the reflected slab observable at `b` times the slab observable `u` steps after
its end. -/
lemma word_pairBraid (D : Brick a G n) (u v : ℕ) (b : Per n) (U : Config G n) :
    word (pairBraid D u v) b U
      = D.reflect.value b U * D.value (b + (D.width : Per n) + (u : Per n)) U := by
  unfold pairBraid
  rw [read, distributed, crossing, one_mul, read, crossing, mul_one, duration_temp, Brick.reflect_width]

lemma cores_pairBraid (D : Brick a G n) (u v : ℕ) (β : ℝ) :
    cores (pairBraid D u v) β
      = op (D.pulse β) :: (List.replicate u (heat (G := G) (n := n) a β)
          ++ D.pulse β :: List.replicate v (heat (G := G) (n := n) a β)) := by
  simp [cores, pairBraid, Brick.reflect_pulse, Brick.step_pulse]

/-- **The reflected pair of a slab observable is a cyclic integral of the kernel.** On a torus whose time period
is `2·width + u + v`: the partition function times the Wilson expectation of `(θD)(b) · D(b + width + u)` is the
cyclic integral of the adjoint of the kernel of `D`, `u` copies of `heat`, the kernel of `D`, `v` copies of
`heat`. -/
theorem pair_closed (D : Brick a G n) (u v : ℕ) (β : ℝ) (b : Per n) (h : 2 * D.width + (u + v) = n.val) :
    closed (trans n G a) (op (D.pulse β) :: (List.replicate u (heat (G := G) (n := n) a β)
        ++ D.pulse β :: List.replicate v (heat (G := G) (n := n) a β)))
      = (partition G n β : ℂ)
        * moment β (fun U => D.reflect.value b U * D.value (b + (D.width : Per n) + (u : Per n)) U) := by
  have hd : duration (pairBraid D u v) = n.val := by rw [duration_pairBraid]; exact h
  have hc := closed_eval (pairBraid D u v) β b hd
  rw [cores_pairBraid] at hc
  rw [← hc]
  congr 2
  funext U
  exact word_pairBraid D u v b U

/-- **The reflected pair of a slab observable** at separation `u` lattice steps: the real part of the Wilson
expectation of `(θD)(b) · D(b + width + u)`. -/
def brickPair (D : Brick a G n) (β : ℝ) (b : Per n) (u : ℕ) : ℝ :=
  (moment β (fun U => D.reflect.value b U * D.value (b + (D.width : Per n) + (u : Per n)) U)).re

/-- **Quadrature pairs for a slab observable.** For `β ≥ 0`, on a torus whose time period is
`2·width + R + 2k`: the pairs of the slab observable `D` at the separations `0`, `k`, `2k` are the limits of
`re tr(A* Hᵘ A Hᵛ) / Z`, `H` the quadrature matrices of `heat`, `A` those of the kernel of `D`, `Z` the partition
function, `u + v = R + 2k`. -/
def brickQuad (D : Brick YM.timeAxis G n) {β : ℝ} (hβ : 0 ≤ β) (b : Per n) {k R : ℕ}
    (h : 2 * D.width + (R + 2 * k) = n.val) :
    QuadPairs G β n k (brickPair D β b 0) (brickPair D β b k) (brickPair D β b (2 * k)) := by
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
        (pair_closed D (2 * k) R β b (by omega)) hev.choose }

end Wilson

/-! ### Along the family -/

/-- Quadrature pairs with the same matrices, for equal pairs. -/
def _root_.YangMills.TransferTrace.QuadPairs.recast {G : YM.Gauge} {β : ℝ} {n : YM.Lattice.Side} {k : ℕ} {P0 P1 P2 P0' P1' P2' : ℝ}
    (Q : QuadPairs G β n k P0 P1 P2) (h0 : P0' = P0) (h1 : P1' = P1) (h2 : P2' = P2) :
    QuadPairs G β n k P0' P1' P2' :=
  { Q with tend0 := h0 ▸ Q.tend0, tend1 := h1 ▸ Q.tend1, tend2 := h2 ▸ Q.tend2 }

/-- **The reflected pairs of the family are the pairs of one slab observable (open; construction, their
library).** For a family with their history and a `Final`, for every combination of smeared words, at all large
lattices of the order: a slab observable `D` on the lattice, a time `b` and a remaining period `R`, with the time
period `2·width + R + 2k`, `k = denominator N` lattice steps per unit of time, such that the reflected pairs at the
shifts `0`, `1`, `2` are the pairs of `D` at the separations `0`, `k`, `2k`. -/
def SlabPairs : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∀ C : YM.Family g.core, C.Makes →
    ∀ (o : YM.Extraction.Order) (S : YM.Table C.book), YM.Spec.Final C o S →
      ∀ (m : ℕ) (W : Fin m → YM.Table.PastTest C.book YM.timeAxis) (c : Fin m → ℂ),
        ∀ᶠ x in o.fuse, ∃ (D : Brick YM.timeAxis g.core (C.side x.1 x.2)) (b : Per (C.side x.1 x.2)) (R : ℕ),
          2 * D.width + (R + 2 * (C.S.denominator x.1).val) = (C.side x.1 x.2).val ∧
          pairRe C x W W c = brickPair D (C.beta x.1 x.2) b 0 ∧
          pairRe C x W (fun j => shiftTest (half + half) (W j)) c
            = brickPair D (C.beta x.1 x.2) b (C.S.denominator x.1).val ∧
          pairRe C x W (fun j => shiftTest (half + half + (half + half)) (W j)) c
            = brickPair D (C.beta x.1 x.2) b (2 * (C.S.denominator x.1).val)

/-- **T7a-ii from the slab form**: the kernel part of the construction is `brickQuad`. -/
theorem quadratureForm_of_slabPairs (h : SlabPairs) : QuadratureForm := by
  intro g hg C hm o S F m W c
  filter_upwards [h g hg C hm o S F m W c] with x hx
  obtain ⟨D, b, R, hper, h0, h1, h2⟩ := hx
  exact ⟨(brickQuad D (beta_nonneg hm x.1 x.2) b hper).recast h0 h1 h2⟩

/-- **T7a from the slab form.** -/
theorem transferForm_of_slabPairs (h : SlabPairs) : TransferForm :=
  transferForm_of_quadrature (quadratureForm_of_slabPairs h)

/-- **T7c on the slab's own quadrature (open; analysis).** As `SlabPairs`, and the excited-state part of the
transfer form of `brickQuad` is eventually at most `ε`. -/
def SlabThermal : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∀ C : YM.Family g.core, ∀ hm : C.Makes,
    ∀ (o : YM.Extraction.Order) (S : YM.Table C.book), YM.Spec.Final C o S →
      ∀ (m : ℕ) (W : Fin m → YM.Table.PastTest C.book YM.timeAxis) (c : Fin m → ℂ) (ε : ℝ), 0 < ε →
        ∀ᶠ x in o.fuse, ∃ (D : Brick YM.timeAxis g.core (C.side x.1 x.2)) (b : Per (C.side x.1 x.2)) (R : ℕ)
          (hper : 2 * D.width + (R + 2 * (C.S.denominator x.1).val) = (C.side x.1 x.2).val),
          pairRe C x W W c = brickPair D (C.beta x.1 x.2) b 0 ∧
          pairRe C x W (fun j => shiftTest (half + half) (W j)) c
            = brickPair D (C.beta x.1 x.2) b (C.S.denominator x.1).val ∧
          pairRe C x W (fun j => shiftTest (half + half + (half + half)) (W j)) c
            = brickPair D (C.beta x.1 x.2) b (2 * (C.S.denominator x.1).val) ∧
          ∀ᶠ j in atTop, (brickQuad D (beta_nonneg hm x.1 x.2) b hper).toPairRep.thermal j ≤ ε

/-- The slab form with its excited-state part contains the slab form. -/
theorem slabPairs_of_slabThermal (h : SlabThermal) : SlabPairs := by
  intro g hg C hm o S F m W c
  filter_upwards [h g hg C hm o S F m W c 1 one_pos] with x hx
  obtain ⟨D, b, R, hper, h0, h1, h2, -⟩ := hx
  exact ⟨D, b, R, hper, h0, h1, h2⟩

/-- **T7c on quadrature pairs from the slab's own quadrature.** -/
theorem quadThermal_of_slabThermal (h : SlabThermal) : QuadThermal := by
  intro g hg C hm o S F m W c ε hε
  filter_upwards [h g hg C hm o S F m W c ε hε] with x hx
  obtain ⟨D, b, R, hper, h0, h1, h2, hth⟩ := hx
  exact ⟨(brickQuad D (beta_nonneg hm x.1 x.2) b hper).recast h0 h1 h2, hth⟩

end YangMills.BrickPairs

namespace YangMills

open BrickPairs TransferTrace TimeDefectRoute

/-- **The terminal from the time-defect inputs and the slab form with its excited-state part.** The construction
between the two is proved: the pairs of a slab observable are traces of the kernel (`BrickPairs.brickQuad`), a
transfer form with nonnegative weights (`QuadPairs.toPairRep`), and T7b. -/
theorem jointExistenceWithGap_of_timeDefect_slab (hA : FamilyTimeDefect) (hC : SlabThermal) :
    JointExistenceWithGap :=
  jointExistenceWithGap_of_timeDefect_quad hA (quadThermal_of_slabThermal hC)

end YangMills
