import YMGap.InertiaFlow
import YMGap.OpeningSize
import YMGap.TimeDefectRoute

/-!
# The door from zero coupling: the gap of the slice spectra, if no resonance is crossed (2026-11-22)

Tom, 2026-11-22: "Yes, build it" (the index-conservation lemma and the door from strong coupling); "in the ym side
we have vortex what can we pull from it".

## The idea

`InertiaFlow` proves that the number of directions in which a step `T` exceeds a threshold `w` (the negative squares
of the pencil `w² − T²`, the Krein index of `KreinPencil`) is conserved along a continuous path, unless `w` becomes a
singular value of `T` on the way: a zero-energy resonance. Their slice kernel `heat` is the constant kernel at
`β = 0`, so every quadrature matrix of it has rank one there, and one direction is above any threshold: the index
is one, the gap is total. Carry the coupling from `0` to the family's coupling: the index stays one, and the ratio of
the slice spectra stays below the threshold, unless a resonance is crossed. No strong-coupling expansion is used:
the start is free.

## What is here

* **`ratio_of_family`**: one family of finite spectra whose power sums converge to `Z` and whose ratio is at most
  `r'` gives, for `r > r'`, the ratio `r` eventually along *every* family with the same limits (the doubling defect
  of the limit is at most `2 e^{D(1)} r'^{M−1}`, `OpeningSize.p_le_of_ratio`, and `Spectrum.ratio_pow_le` reads the
  ratio back from a small defect). **`sliceRatio_of_spectra`**: so the existence of quadrature spectra with ratio
  `r'` gives `TimeDefectRoute.SliceRatio` at `r`; `sliceRatio_doeblin` is the check on the Doeblin ratio of
  `OpeningSize.slice_spectrum_ratio`.
* `heatQuad G n k s`: the `k`-th quadrature matrix of `heat` at coupling `s`. **`heat_continuous_beta`** (the kernel
  is continuous in the coupling), `heat_zero` (it is `1` at `β = 0`), **`heatQuad_zero_rank`** (rank at most one at
  `β = 0`), `heatQuad_continuousOn`, `heatQuad_posSemidef`.
* **`QuadResonanceFree G β n r'`** (open): for all fine enough quadratures, along `[0, β]` the threshold `r'` times
  the largest eigenvalue is never a singular value of the quadrature matrix.
* **`quad_spectra_of_resonanceFree`**: it gives quadrature spectra converging to their partition functions with
  ratio `r'` (`InertiaFlow.eigenvalue_ratio_of_path` on each matrix), and **`sliceRatio_of_resonanceFree`** the
  ratio `r` of every family, for `r' < r`.
* **`FamilyResonanceFree`** (open): along the family, a rate `Δ > 0` with `QuadResonanceFree` at the threshold
  `e^{−Δ a_N}`. **`familySliceGapInput_of_resonanceFree`**: it gives `TimeDefectRoute.FamilySliceGapInput` (gap
  `Δ/2`). **Doors** `jointExistenceWithGap_of_resonanceFree` (with T7, `SliceTransferBridge`) and
  `jointExistenceWithGap_of_resonanceFree_thermal` (with `ThermalVanishes`).

## What it means, and what it does not do

The open input is now a nondegeneracy, not a positivity: along the coupling, no eigenvalue of the quadrature matrix
lands exactly on the moving threshold `e^{−Δa}·λ_top`. Since the index starts at one, an eigenvalue can only get
above the threshold by crossing it, so the input is equivalent to the ratio at every coupling on the way, at every
fine quadrature. It is not weaker than the gap of the slice spectra along `[0, β]`; it is the same statement read as
the absence of a crossing, the way the conserved enstrophy of 2D Navier–Stokes is the absence of vortex stretching
(`InertiaFlow`). What a proof of it would have to show is how the eigenvalue that the vacuum's partner becomes stays
away from the threshold as `β` grows to their reference couplings. That is where the rate has to come from.

**From the vortex side.** The flux sectors of `FluxSectors` / `SectorKernel` split the slice kernel into nonnegative
sector kernels that commute with the twists; the same path argument runs in each sector, and at `β = 0` every excited
flux sector is empty, so its index starts at zero, and `TwistMirror` (red with red is red with anti-red) makes the
sectors `e` and `−e` cross together. That sector form is `SectorResonance`.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills

open MeasureTheory Filter Set Matrix Module
open YangMills.TraceConcentration YangMills.InertiaFlow
open scoped Topology NNReal ComplexOrder

namespace ResonanceDoor

section Slice

open YM YM.Lattice YM.Wilson YM.Slice YM.Slice.Time YM.TimeKernel YM.Analysis
open YangMills.SliceGaussLaw
-- the metric of the gauge group is the one of its matrices (as in `OpeningSize`)
open scoped Matrix.Norms.Frobenius

/-! ### One family of spectra with a ratio gives the ratio for every family -/

/-- **The ratio passes from one family of spectra to every family with the same power sums.** If the power sums
of `S'` converge to `Z > 0` and every non-top eigenvalue of `S'` is at most `r'` times the top one, then for every
`r > r'` and every family `S` with the same limits, eventually every non-top ratio of `S` is at most `r`. -/
theorem ratio_of_family {Z : ℕ → ℝ} (hZ : ∀ N, 0 < N → 0 < Z N)
    {ι' : ℕ → Type} [∀ k, Fintype (ι' k)] [∀ k, DecidableEq (ι' k)] (S' : ∀ k, Spectrum (ι' k))
    (hS' : ∀ N, 0 < N → Tendsto (fun k => (S' k).Z N) atTop (𝓝 (Z N)))
    {r' r : ℝ} (hr'0 : 0 ≤ r') (hr' : r' < r)
    (hrat : ∀ k (i : ι' k), i ≠ (S' k).top → (S' k).lam i ≤ r' * (S' k).lam (S' k).top)
    {d : ℕ → ℕ} (S : ∀ j, Spectrum (Fin (d j)))
    (hS : ∀ N, 0 < N → Tendsto (fun j => (S j).Z N) atTop (𝓝 (Z N))) :
    ∀ᶠ j in atTop, ∀ i : Fin (d j), i ≠ (S j).top → (S j).lam i / (S j).lam (S j).top ≤ r := by
  by_cases hr1 : 1 ≤ r
  · refine Eventually.of_forall fun j i _ => ?_
    have h := (S j).le_top i
    have hp := (S j).top_pos
    rw [div_le_iff₀ hp]
    nlinarith [(S j).nonneg i]
  push Not at hr1
  have hr0 : 0 < r := lt_of_le_of_lt hr'0 hr'
  set D : ℕ → ℝ := fun M => 2 * Real.log (Z M) - Real.log (Z (2 * M)) with hD
  have hp : ∀ {ι₀ : ℕ → Type} [∀ j, Fintype (ι₀ j)] (T : ∀ j, Spectrum (ι₀ j)),
      (∀ N, 0 < N → Tendsto (fun j => (T j).Z N) atTop (𝓝 (Z N))) →
      ∀ M, 0 < M → Tendsto (fun j => (T j).p M) atTop (𝓝 (D M)) := by
    intro ι₀ _ T hT M hM
    have h1 := (hT M hM).log (hZ M hM).ne'
    have h2 := (hT (2 * M) (by omega)).log (hZ (2 * M) (by omega)).ne'
    simpa [Spectrum.p, D] using (h1.const_mul 2).sub h2
  have hDle : ∀ M, 0 < M → D M ≤ 2 * Real.exp (D 1) * r' ^ (M - 1) := by
    intro M hM
    have hlim := (((Real.continuous_exp.tendsto _).comp (hp S' hS' 1 one_pos)).const_mul 2).mul_const
      (r' ^ (M - 1))
    exact le_of_tendsto_of_tendsto' (hp S' hS' M hM) hlim fun k =>
      OpeningSize.p_le_of_ratio (S' k) hr'0 (hrat k) hM
  set K := 2 * Real.exp (D 1) with hK
  have hK0 : 0 < K := by positivity
  have hq : r' / r < 1 := (div_lt_one hr0).mpr hr'
  have hq0 : 0 ≤ r' / r := div_nonneg hr'0 hr0.le
  have e1 : ∀ᶠ m : ℕ in atTop, r' ^ m < 1 / (4 * K) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr'0 (hr'.trans hr1)).eventually (gt_mem_nhds (by positivity))
  have e2 : ∀ᶠ m : ℕ in atTop, (r' / r) ^ m < r / (2 * K) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq).eventually (gt_mem_nhds (by positivity))
  obtain ⟨m, hm1, hm2⟩ := (e1.and e2).exists
  set M := m + 1 with hM
  have hBa : K * r' ^ (M - 1) < 1 / 4 := by
    rw [hM, Nat.add_sub_cancel]
    calc K * r' ^ m < K * (1 / (4 * K)) := mul_lt_mul_of_pos_left hm1 hK0
      _ = 1 / 4 := by field_simp
  have hBb : K * r' ^ (M - 1) < r ^ M / 2 := by
    rw [hM, Nat.add_sub_cancel]
    have hrm : 0 < r ^ m := pow_pos hr0 m
    have h := mul_lt_mul_of_pos_left hm2 hK0
    rw [div_pow] at h
    calc K * r' ^ m = K * (r' ^ m / r ^ m) * r ^ m := by field_simp
      _ < K * (r / (2 * K)) * r ^ m := mul_lt_mul_of_pos_right h hrm
      _ = r ^ (m + 1) / 2 := by field_simp; ring
  have hDM := hDle M (by omega)
  have hlt : D M < min (1 / 4) (r ^ M / 2) := lt_min (by linarith) (by linarith)
  filter_upwards [(hp S hS M (by omega)).eventually (gt_mem_nhds hlt)] with j hj i hi
  have hj4 : (S j).p M ≤ 1 / 4 := le_trans hj.le (min_le_left _ _)
  have hj2 : (S j).p M < r ^ M / 2 := lt_of_lt_of_le hj (min_le_right _ _)
  have hrp := (S j).ratio_pow_le M hj4 i hi
  have hx0 : 0 ≤ (S j).lam i / (S j).lam (S j).top := div_nonneg ((S j).nonneg i) (S j).top_pos.le
  have h1 : ((S j).lam i / (S j).lam (S j).top) ^ M < r ^ M := by linarith
  exact ((pow_lt_pow_iff_left₀ hx0 hr0.le (by omega)).mp h1).le

/-- **Quadrature spectra with ratio `r'` give the slice ratio `r > r'` for every family.** -/
theorem sliceRatio_of_spectra {G : YM.Gauge} {β : ℝ} (hβ : 0 ≤ β) {n : YM.Lattice.Side} {r' r : ℝ}
    (hr'0 : 0 ≤ r') (hr' : r' < r)
    (h : ∃ (d : ℕ → ℕ) (S : ∀ k, Spectrum (Fin (d k))),
      (∀ N, 0 < N → Tendsto (fun k => (S k).Z N) atTop
        (𝓝 (periodZ (G := G) (n := n) YM.timeAxis β N).re)) ∧
      ∀ k (i : Fin (d k)), i ≠ (S k).top → (S k).lam i ≤ r' * (S k).lam (S k).top) :
    TimeDefectRoute.SliceRatio G β n r := by
  obtain ⟨d', S', hS', hrat⟩ := h
  intro d S hS
  exact ratio_of_family (fun N hN => SliceDoubling.periodZ_pos (G := G) (n := n) YM.timeAxis β hβ hN)
    S' hS' hr'0 hr' hrat S hS

/-- The check: the Doeblin ratio of `OpeningSize.slice_spectrum_ratio`, on every family. -/
theorem sliceRatio_doeblin {G : YM.Gauge} {β : ℝ} (hβ : 0 ≤ β) {n : YM.Lattice.Side} {r : ℝ}
    (hr : OpeningSize.ratioR (n := n) YM.timeAxis β < r) : TimeDefectRoute.SliceRatio G β n r :=
  sliceRatio_of_spectra hβ (OpeningSize.ratioR_nonneg (n := n) YM.timeAxis hβ) hr
    (OpeningSize.slice_spectrum_ratio (G := G) (n := n) YM.timeAxis β hβ)

/-! ### The quadrature matrices of their kernel, along the coupling -/

section Quad

variable {G : YM.Gauge} {n : YM.Lattice.Side}

/-- **Their slice kernel is continuous in the coupling.** -/
theorem heat_continuous_beta (X Y : Leaf G YM.timeAxis n) :
    Continuous fun s : ℝ => heat (G := G) (n := n) YM.timeAxis s X Y := by
  have hf : Continuous (Function.uncurry fun (s : ℝ) (u : Thread G YM.timeAxis n) =>
      ((YM.Slice.weight YM.timeAxis s X Y u : ℝ) : ℂ)) := by
    unfold Function.uncurry YM.Slice.weight YM.Slice.evenPart YM.Slice.transition YM.Slice.connect
      YM.Slice.potential
    fun_prop
  have h := continuous_parametric_integral_of_continuous (μ := threads n G YM.timeAxis) hf isCompact_univ
  simpa [heat, Measure.restrict_univ] using h

/-- At zero coupling their kernel is the constant one. -/
theorem heat_zero (X Y : Leaf G YM.timeAxis n) : heat (G := G) (n := n) YM.timeAxis 0 X Y = 1 := by
  unfold heat
  simp [YM.Slice.weight, YM.Slice.evenPart]

/-! The quadratures of `TimeKernel` ask the Borel structure of the metric topology of the configurations, which
`OpeningSize` supplies with `letI` inside its proofs; here the statements need them, so they are local instances. -/

local instance instBorelLeafMetric : @BorelSpace (Leaf G YM.timeAxis n)
    (MetricSpace.toPseudoMetricSpace (α := Leaf G YM.timeAxis n)).toUniformSpace.toTopologicalSpace
    (inferInstance : MeasurableSpace _) := instBorelSpaceLeaf _

local instance instSecondCountableLeafMetric : @SecondCountableTopology (Leaf G YM.timeAxis n)
    (MetricSpace.toPseudoMetricSpace (α := Leaf G YM.timeAxis n)).toUniformSpace.toTopologicalSpace :=
  instSecondCountableTopologyLeaf _

local instance instCompactLeafMetric : @CompactSpace (Leaf G YM.timeAxis n)
    (MetricSpace.toPseudoMetricSpace (α := Leaf G YM.timeAxis n)).toUniformSpace.toTopologicalSpace :=
  (inferInstance : CompactSpace (Leaf G YM.timeAxis n))

/-- The `k`-th quadrature matrix of their slice kernel at coupling `s`. -/
def heatQuad (G : YM.Gauge) (n : YM.Lattice.Side) (k : ℕ) (s : ℝ) :
    Matrix (Fin (Quad.shrink (Leaf G YM.timeAxis n) k).size)
      (Fin (Quad.shrink (Leaf G YM.timeAxis n) k).size) ℂ :=
  sample (trans n G YM.timeAxis) (Quad.shrink (Leaf G YM.timeAxis n) k) (heat (G := G) (n := n) YM.timeAxis s)

theorem heatQuad_entry_continuous (k : ℕ) (i j : Fin (Quad.shrink (Leaf G YM.timeAxis n) k).size) :
    Continuous fun s => heatQuad G n k s i j := by
  unfold heatQuad sample
  simp only [Matrix.of_apply]
  exact (continuous_const.mul (heat_continuous_beta _ _)).mul continuous_const

theorem heatQuad_posSemidef (k : ℕ) {s : ℝ} (hs : 0 ≤ s) : (heatQuad G n k s).PosSemidef :=
  safe (trans n G YM.timeAxis) (Quad.shrink (Leaf G YM.timeAxis n) k) _ (step_positive YM.timeAxis hs)

/-- **At zero coupling every quadrature matrix has rank at most one**: it is the outer product of the quadrature
weights with themselves. -/
theorem heatQuad_zero_rank (k : ℕ) :
    finrank ℂ (LinearMap.range (InertiaFlow.op (heatQuad G n k 0) :
      EuclideanSpace ℂ (Fin (Quad.shrink (Leaf G YM.timeAxis n) k).size) →ₗ[ℂ]
        EuclideanSpace ℂ (Fin (Quad.shrink (Leaf G YM.timeAxis n) k).size))) ≤ 1 := by
  set Q := Quad.shrink (Leaf G YM.timeAxis n) k
  set v : EuclideanSpace ℂ (Fin Q.size) := WithLp.toLp 2 (piece (trans n G YM.timeAxis) Q)
  have hle : LinearMap.range (InertiaFlow.op (heatQuad G n k 0) :
      EuclideanSpace ℂ (Fin Q.size) →ₗ[ℂ] EuclideanSpace ℂ (Fin Q.size)) ≤ Submodule.span ℂ {v} := by
    rintro _ ⟨x, rfl⟩
    rw [Submodule.mem_span_singleton]
    refine ⟨∑ j, piece (trans n G YM.timeAxis) Q j * x.ofLp j, ?_⟩
    show _ = InertiaFlow.op (heatQuad G n k 0) x
    rw [InertiaFlow.op_apply]
    ext i
    simp only [heatQuad, sample, heat_zero, Matrix.mulVec, dotProduct, Matrix.of_apply, mul_one, v,
      PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_toLp, WithLp.ofLp_smul, Pi.smul_apply]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by simp only [Q]; ring
  calc finrank ℂ (LinearMap.range (InertiaFlow.op (heatQuad G n k 0) :
        EuclideanSpace ℂ (Fin Q.size) →ₗ[ℂ] EuclideanSpace ℂ (Fin Q.size)))
      ≤ finrank ℂ (Submodule.span ℂ ({v} : Set (EuclideanSpace ℂ (Fin Q.size)))) := Submodule.finrank_mono hle
    _ ≤ 1 := by simpa using finrank_span_le_card ({v} : Set (EuclideanSpace ℂ (Fin Q.size)))

/-- **No resonance along the coupling (open).** For all fine enough quadratures of the slice of side `n`, along
`[0, β]` the threshold `r'` times the largest eigenvalue (`r' ‖·‖`) is never a singular value of the quadrature
matrix of their kernel. -/
def QuadResonanceFree (G : YM.Gauge) (β : ℝ) (n : YM.Lattice.Side) (r' : ℝ) : Prop :=
  ∀ᶠ k in atTop, ∀ s ∈ Icc (0 : ℝ) β,
    ∀ x : EuclideanSpace ℂ (Fin (Quad.shrink (Leaf G YM.timeAxis n) k).size),
      InertiaFlow.op (heatQuad G n k s) (InertiaFlow.op (heatQuad G n k s) x) =
        (((r' * ‖InertiaFlow.op (heatQuad G n k s)‖) ^ 2 : ℝ) : ℂ) • x → x = 0

/-- **No resonance gives quadrature spectra with the ratio `r'`**, converging to their partition functions. -/
theorem quad_spectra_of_resonanceFree {β : ℝ} (hβ : 0 ≤ β) {r' : ℝ}
    (hr'0 : 0 ≤ r') (hr'1 : r' < 1) (h : QuadResonanceFree G β n r') :
    ∃ (d : ℕ → ℕ) (S : ∀ k, Spectrum (Fin (d k))),
      (∀ N, 0 < N → Tendsto (fun k => (S k).Z N) atTop
        (𝓝 (periodZ (G := G) (n := n) YM.timeAxis β N).re)) ∧
      ∀ k (i : Fin (d k)), i ≠ (S k).top → (S k).lam i ≤ r' * (S k).lam (S k).top := by
  have hpos := step_positive YM.timeAxis (G := G) (n := n) hβ
  have hcont : Continuous (Function.uncurry (heat (G := G) (n := n) YM.timeAxis β)) := heat_cont YM.timeAxis β
  have hZ : closed (trans n G YM.timeAxis) (List.replicate n.val (heat (G := G) (n := n) YM.timeAxis β)) ≠ 0 := by
    rw [partition_seen (a := YM.timeAxis) β]
    exact_mod_cast (partition_pos (G := G) (n := n) β).ne'
  have hev : ∀ᶠ k in atTop, ∃ S : Spectrum (Fin (Quad.shrink (Leaf G YM.timeAxis n) k).size),
      (∀ M, S.Z M = quadZ (trans n G YM.timeAxis) _ hpos k M) ∧
      ∀ i, i ≠ S.top → S.lam i ≤ r' * S.lam S.top := by
    filter_upwards [(quad_trace_tendsto (trans n G YM.timeAxis) _ hcont n.pos).eventually_ne hZ, h]
      with k hk hres
    obtain ⟨S, hS, hSZ'⟩ :=
      exists_spectrum (safe (trans n G YM.timeAxis) (Quad.shrink (Leaf G YM.timeAxis n) k) _ hpos) n.pos hk
    refine ⟨S, fun M => ?_, fun i hi => ?_⟩
    · have h1 := hSZ' M
      rw [← quadZ_eq (trans n G YM.timeAxis) _ hpos k M] at h1
      exact_mod_cast h1
    · have hb := safe (trans n G YM.timeAxis) (Quad.shrink (Leaf G YM.timeAxis n) k) _ hpos
      have ht : ∀ j, hb.isHermitian.eigenvalues j ≤ hb.isHermitian.eigenvalues S.top := by
        intro j; rw [← hS]; exact S.le_top j
      have htpos : 0 < hb.isHermitian.eigenvalues S.top := by rw [← hS]; exact S.top_pos
      have := eigenvalue_ratio_of_path (M := heatQuad G n k) (a := 0) (b := β) hβ
        (continuous_matrix fun i j => heatQuad_entry_continuous k i j).continuousOn (fun s hs => heatQuad_posSemidef k hs.1) (heatQuad_zero_rank k)
        hr'0 hr'1 hres hb ht htpos hi
      rw [hS]
      exact this
  obtain ⟨K₀, hK⟩ := eventually_atTop.mp hev
  choose S hS hr using fun k : ℕ => hK (k + K₀) (Nat.le_add_left _ _)
  refine ⟨_, S, fun N hN => ?_, fun k i hi => hr k i hi⟩
  simp_rw [hS]
  exact (tendsto_add_atTop_iff_nat K₀).mpr (quadZ_tendsto (trans n G YM.timeAxis) _ hpos hcont hN)

/-- **No resonance gives the slice ratio**, for every `r > r'`, on every family of spectra. -/
theorem sliceRatio_of_resonanceFree {β : ℝ} (hβ : 0 ≤ β) {r' r : ℝ}
    (hr'0 : 0 ≤ r') (hr'1 : r' < 1) (hr' : r' < r) (h : QuadResonanceFree G β n r') :
    TimeDefectRoute.SliceRatio G β n r :=
  sliceRatio_of_spectra hβ hr'0 hr' (quad_spectra_of_resonanceFree hβ hr'0 hr'1 h)

end Quad

end Slice

/-! ### Along the family -/

section Family

open YM YM.Spec YM.OPE YM.OPE.Orbits YM.Boundary

/-- **No resonance along the family (open).** For every family carrying their history and every `Final` on it, a
rate `Δ > 0` such that at all large lattices the quadrature matrices of the slice cross no resonance at the threshold
`e^{−Δ a_N}` on the way from zero coupling to the family's coupling. -/
def FamilyResonanceFree : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∀ C : YM.Family g.core, C.Makes →
    ∀ (o : Extraction.Order) (S : Table C.book), Final C o S → ∃ Δ : ℝ, 0 < Δ ∧
      ∀ᶠ x in o.fuse, QuadResonanceFree g.core (C.beta x.1 x.2) (C.side x.1 x.2) (Real.exp (-(Δ * C.S.a x.1)))

/-- **No resonance along the family gives the gap of the slice spectra along the family** (at half the rate). -/
theorem familySliceGapInput_of_resonanceFree (h : FamilyResonanceFree) :
    TimeDefectRoute.FamilySliceGapInput := by
  intro g hg C hm o S F
  obtain ⟨Δ, hΔ, hev⟩ := h g hg C hm o S F
  refine ⟨Δ / 2, by positivity, hev.mono fun x hx => ?_⟩
  have ha := C.S.a_pos x.1
  have h1 : Real.exp (-(Δ * C.S.a x.1)) < Real.exp (-(Δ / 2 * C.S.a x.1)) :=
    Real.exp_lt_exp.mpr (by nlinarith)
  have h2 : Real.exp (-(Δ * C.S.a x.1)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  exact sliceRatio_of_resonanceFree (TimeDefectRoute.beta_nonneg hm x.1 x.2) (Real.exp_pos _).le h2 h1 hx

end Family

end ResonanceDoor

open YM YM.Spec YM.OPE YM.OPE.Orbits YM.Boundary
open ResonanceDoor TimeDefectRoute

/-- **The terminal from no resonance along the family and T7.** -/
theorem jointExistenceWithGap_of_resonanceFree (hA : FamilyResonanceFree) (hB : SliceTransferBridge) :
    JointExistenceWithGap :=
  jointExistenceWithGap_of_sliceGap (familySliceGapInput_of_resonanceFree hA) hB

/-- **The terminal from no resonance along the family and the thermal input of T7.** -/
theorem jointExistenceWithGap_of_resonanceFree_thermal (hA : FamilyResonanceFree) (hC : ThermalVanishes) :
    JointExistenceWithGap :=
  jointExistenceWithGap_of_sliceGap_thermal (familySliceGapInput_of_resonanceFree hA) hC

end YangMills
