import YMGap.ResonanceDoor
import YMGap.FluxCost

/-!
# Route R9 sector by sector: the flux sectors start empty at zero coupling (2026-11-22)

Tom, 2026-11-22: "in the ym side we have vortex what can we pull from it"; to "Build R9 sector by sector on the flux
sectors next?": "Yes, sectors".

## The idea

`ResonanceDoor` carries the coupling from `0` to the family's coupling on the quadrature matrices of their kernel and
asks that the moving threshold is never crossed. Here the kernel is first split by the electric flux through a sheet
(`FluxCost.sector`, for the centre twists `FluxSectors.centreTwists` of a central `z` with `z^q = 1`): each sector
`e` has its own kernel, its own quadrature matrices `sectorQuad k e s`, its own spectrum. At `β = 0` the kernel is the
constant one, which carries no flux: the sector `0` is the whole constant kernel (rank one) and **every excited sector
is the zero kernel** (`sector_heat_zero`). So:

* in the sector `0` the index starts at one, and the ratio about its own top stays below `r'` unless the threshold is
  crossed in that sector (`InertiaFlow.eigenvalue_ratio_of_path`);
* in a sector `e ≠ 0` the index starts at **zero**, and every eigenvalue stays below `r'` times the top of the
  sector `0` unless the threshold is crossed in that sector (`InertiaFlow.eigenvalue_le_of_path_from_zero`): a state
  with flux `e` stays below the vacuum by the factor `r'`, which is what confinement says of the flux sectors.

The union of the sector spectra is one spectrum whose top is the top of the sector `0` and whose traces tend to
`Σ_e Z_e = Z` (`sum_sector_closed`), with ratio `r'`; `ResonanceDoor.ratio_of_family` turns it into
`TimeDefectRoute.SliceRatio`, and the door is that of `ResonanceDoor`.

## What is here

* `heat_invariant`: their kernel is invariant under the centre twists of a sheet (`FluxSectors.heat_sheet`).
  **`sum_sector_closed`**: the sector partition functions add up to theirs.
* **`sector_heat_zero`**: at zero coupling the sector kernel is `1` in the sector `0` and `0` in the others.
  `sectorQuad`, `sectorQuad_entry_continuous`, `sectorQuad_posSemidef`; **`sectorQuad_zero_zero`** (the sector `0`
  at `β = 0` is `ResonanceDoor.heatQuad` there, rank one), **`sectorQuad_zero_ne`** (an excited sector at `β = 0` is
  the zero matrix).
* **`SectorResonanceFree hzq i p β r'`** (open): for all fine quadratures, in every sector, along `[0, β]`, the
  threshold `r'` times the top of the sector `0` is never a singular value of the sector's quadrature matrix.
* **`sliceRatio_of_sectorResonanceFree`**: it gives `SliceRatio` at every `r > r'`.
* **`sectorQuad_neg`** (red with red is red with anti-red, `TwistMirror`, at the level of the matrices): the sector
  `−e` is the complex conjugate of the sector `e`, because their kernel is real; **`resonanceFree_neg`**: so the
  sectors `e` and `−e` cross the threshold together, and the open input needs only one of each pair.
* **`FamilySectorResonanceFree`** (open): along the family, a rate `Δ > 0` and, at all large lattices, a sheet and a
  central element with `SectorResonanceFree` at `e^{−Δ a}`. **`familySliceGapInput_of_sectorResonanceFree`**; doors
  **`jointExistenceWithGap_of_sectorResonanceFree`** (with T7) and `_sectorResonanceFree_thermal`.

## What it means, and what it does not do

The input of R9 is split into one non-crossing per flux sector. In the excited sectors the start is empty, so the
question there is only whether a state with flux `e` rises to `e^{−Δa}` times the vacuum along the coupling: the
energy of an electric flux line in lattice time units staying above `Δa`, a string tension times the length of the
torus at their couplings. That is the confinement problem of `VortexDecay` (the vortex deficit is the excited share
`Σ_{e≠0} Z_e / Z`, `VortexBlock.xvortexDeficit_eq_noFlux`), now asked as a non-crossing of the threshold in each sector.
It is not proved, and it is not weaker than the gap of the flux sectors along `[0, β]`.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills

open MeasureTheory Filter Set Matrix Module Function
open YangMills.TraceConcentration YangMills.InertiaFlow
open scoped Topology NNReal ComplexOrder

namespace SectorResonance

section Slice

open YM YM.Lattice YM.Wilson YM.Slice YM.Slice.Time YM.TimeKernel YM.Analysis
open YangMills.SliceGaussLaw YangMills.FluxSectors YangMills.FluxCost YangMills.ResonanceDoor
open scoped Matrix.Norms.Frobenius

/-! ### The sectors of a kernel add up to it -/

/-- **The sector partition functions add up to the partition function**, for an invariant continuous kernel. -/
theorem sum_sector_closed {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X] [CompactSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {q : ℕ} [NeZero q] {ρ : Twists μ q} {T : K X} (h : Invariant ρ T)
    (hT : Continuous (uncurry T)) (N : ℕ) :
    ∑ e : ZMod q, closed μ (List.replicate (N + 1) (sector ρ T e)) = closed μ (List.replicate (N + 1) T) := by
  simp_rw [closed_sector h hT N]
  rw [sum_flux, show ρ.act 0 = id from funext ρ.act_zero, twTrace_id]

/-! ### Their kernel, its sectors, and their quadrature matrices along the coupling -/

section Quad

variable {G : YM.Gauge} {n : YM.Lattice.Side} {q : ℕ} [NeZero q]

local instance instBorelLeafMetric' : @BorelSpace (Leaf G YM.timeAxis n)
    (MetricSpace.toPseudoMetricSpace (α := Leaf G YM.timeAxis n)).toUniformSpace.toTopologicalSpace
    (inferInstance : MeasurableSpace _) := instBorelSpaceLeaf _

local instance instSecondCountableLeafMetric' : @SecondCountableTopology (Leaf G YM.timeAxis n)
    (MetricSpace.toPseudoMetricSpace (α := Leaf G YM.timeAxis n)).toUniformSpace.toTopologicalSpace :=
  instSecondCountableTopologyLeaf _

local instance instCompactLeafMetric' : @CompactSpace (Leaf G YM.timeAxis n)
    (MetricSpace.toPseudoMetricSpace (α := Leaf G YM.timeAxis n)).toUniformSpace.toTopologicalSpace :=
  (inferInstance : CompactSpace (Leaf G YM.timeAxis n))

variable {z : G.El}

/-- Their kernel is invariant under the centre twists of a sheet. -/
theorem heat_invariant (hz : ∀ h, z * h = h * z) (hzq : z ^ q = 1) (i : Flat YM.timeAxis) (p : Per n) (β : ℝ) :
    Invariant (centreTwists YM.timeAxis hzq i p) (heat (G := G) (n := n) YM.timeAxis β) := by
  intro k X Y
  rw [centreTwists_act, centreTwists_act]
  exact heat_sheet (pow_central hz k.val) i p β X Y

/-- **At zero coupling the sector kernel is `1` in the sector `0` and `0` in the others**: the constant kernel
carries no flux. -/
theorem sector_heat_zero (hzq : z ^ q = 1) (i : Flat YM.timeAxis) (p : Per n) (e : ZMod q)
    (X Y : Leaf G YM.timeAxis n) :
    sector (centreTwists YM.timeAxis hzq i p) (heat (G := G) (n := n) YM.timeAxis 0) e X Y =
      if e = 0 then 1 else 0 := by
  unfold sector
  simp only [heat_zero, mul_one]
  rw [← Finset.mul_sum]
  have h : ∑ k : ZMod q, chi q (-(k * e)) = if e = 0 then (q : ℂ) else 0 := by
    have := sum_chi_neg (q := q) e
    simpa [mul_comm] using this
  rw [h]
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  split_ifs
  · exact inv_mul_cancel₀ hq
  · exact mul_zero _

/-- The `k`-th quadrature matrix of the sector `e` of their kernel at coupling `s`. -/
def sectorQuad (hzq : z ^ q = 1) (i : Flat YM.timeAxis) (p : Per n) (k : ℕ) (e : ZMod q) (s : ℝ) :
    Matrix (Fin (Quad.shrink (Leaf G YM.timeAxis n) k).size)
      (Fin (Quad.shrink (Leaf G YM.timeAxis n) k).size) ℂ :=
  sample (trans n G YM.timeAxis) (Quad.shrink (Leaf G YM.timeAxis n) k)
    (sector (centreTwists YM.timeAxis hzq i p) (heat (G := G) (n := n) YM.timeAxis s) e)

theorem sectorQuad_entry_continuous (hzq : z ^ q = 1) (i : Flat YM.timeAxis) (p : Per n) (k : ℕ) (e : ZMod q)
    (x y : Fin (Quad.shrink (Leaf G YM.timeAxis n) k).size) :
    Continuous fun s => sectorQuad hzq i p k e s x y := by
  unfold sectorQuad sample sector
  simp only [Matrix.of_apply]
  refine (continuous_const.mul ?_).mul continuous_const
  exact continuous_finset_sum _ fun k' _ => continuous_const.mul (heat_continuous_beta _ _)

theorem sectorQuad_posSemidef (hz : ∀ h, z * h = h * z) (hzq : z ^ q = 1) (i : Flat YM.timeAxis) (p : Per n)
    (k : ℕ) (e : ZMod q) {s : ℝ} (hs : 0 ≤ s) : (sectorQuad hzq i p k e s).PosSemidef :=
  safe (trans n G YM.timeAxis) (Quad.shrink (Leaf G YM.timeAxis n) k) _
    (sector_nn (heat_invariant hz hzq i p s) (step_positive YM.timeAxis hs) e)

/-- At zero coupling the sector `0` is the quadrature matrix of the whole kernel there (rank one). -/
theorem sectorQuad_zero_zero (hzq : z ^ q = 1) (i : Flat YM.timeAxis) (p : Per n) (k : ℕ) :
    sectorQuad hzq i p k 0 0 = heatQuad G n k 0 := by
  ext x y
  simp [sectorQuad, heatQuad, sample, sector_heat_zero, heat_zero]

/-- **At zero coupling an excited sector is the zero matrix.** -/
theorem sectorQuad_zero_ne (hzq : z ^ q = 1) (i : Flat YM.timeAxis) (p : Per n) (k : ℕ) {e : ZMod q}
    (he : e ≠ 0) : sectorQuad hzq i p k e 0 = 0 := by
  ext x y
  simp [sectorQuad, sample, sector_heat_zero, he]

/-! ### The sectors `e` and `−e` are conjugate -/

lemma sector_neg (hzq : z ^ q = 1) (i : Flat YM.timeAxis) (p : Per n) (e : ZMod q) (s : ℝ)
    (X Y : Leaf G YM.timeAxis n) :
    sector (centreTwists YM.timeAxis hzq i p) (heat (G := G) (n := n) YM.timeAxis s) (-e) X Y =
      star (sector (centreTwists YM.timeAxis hzq i p) (heat (G := G) (n := n) YM.timeAxis s) e X Y) := by
  unfold sector
  rw [star_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [star_mul', star_mul', chi_star, EigenRatio.heat_eq_ofReal G YM.timeAxis s, Complex.star_def,
    Complex.conj_ofReal, map_inv₀, Complex.conj_natCast,
    show -(k * -e) = - -(k * e) by ring]

/-- **The sector `−e` is the complex conjugate of the sector `e`** (their kernel is real). -/
theorem sectorQuad_neg (hzq : z ^ q = 1) (i : Flat YM.timeAxis) (p : Per n) (k : ℕ) (e : ZMod q) (s : ℝ) :
    sectorQuad hzq i p k (-e) s = (sectorQuad hzq i p k e s).map star := by
  ext x y
  simp only [sectorQuad, sample, Matrix.of_apply, Matrix.map_apply, sector_neg, star_mul', piece,
    Complex.star_def, Complex.conj_ofReal, map_mul]

lemma mulVec_map_star {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (v : ι → ℂ) :
    (A.map star) *ᵥ v = star (A *ᵥ star v) := by
  ext j
  simp [Matrix.mulVec, dotProduct, star_sum, mul_comm]

/-- **No resonance in a matrix gives none in its conjugate**, at a real threshold. -/
theorem resonanceFree_map_star {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ} {c : ℝ}
    (h : ∀ x : EuclideanSpace ℂ ι, InertiaFlow.op A (InertiaFlow.op A x) = (c : ℂ) • x → x = 0)
    (x : EuclideanSpace ℂ ι) (hx : InertiaFlow.op (A.map star) (InertiaFlow.op (A.map star) x) = (c : ℂ) • x) :
    x = 0 := by
  rw [InertiaFlow.op_apply, InertiaFlow.op_apply] at hx
  have hv := congrArg WithLp.ofLp hx
  simp only [WithLp.ofLp_toLp, WithLp.ofLp_smul] at hv
  rw [mulVec_map_star, mulVec_map_star, star_star] at hv
  have hy : InertiaFlow.op A (InertiaFlow.op A (WithLp.toLp 2 (star x.ofLp))) =
      (c : ℂ) • WithLp.toLp 2 (star x.ofLp) := by
    rw [InertiaFlow.op_apply, InertiaFlow.op_apply]
    simp only [WithLp.ofLp_toLp]
    have h2 := congrArg star hv
    rw [star_star] at h2
    rw [h2]
    ext j
    simp [Complex.star_def]
  have h0 := h _ hy
  have h1 := congrArg WithLp.ofLp h0
  simp only [WithLp.ofLp_toLp, WithLp.ofLp_zero] at h1
  have h3 : x.ofLp = 0 := by simpa using congrArg star h1
  exact (WithLp.ofLp_eq_zero 2).mp h3

/-! ### The open input, and what it gives -/

/-- **No resonance in any flux sector (open).** For all fine enough quadratures, in every sector `e` of the sheet
`(i, p)` and along `[0, β]`, the threshold `r'` times the top of the sector `0` is never a singular value of the
sector's quadrature matrix. -/
def SectorResonanceFree (hzq : z ^ q = 1) (i : Flat YM.timeAxis) (p : Per n) (β r' : ℝ) : Prop :=
  ∀ᶠ k in atTop, ∀ e : ZMod q, ∀ s ∈ Icc (0 : ℝ) β,
    ∀ x : EuclideanSpace ℂ (Fin (Quad.shrink (Leaf G YM.timeAxis n) k).size),
      InertiaFlow.op (sectorQuad hzq i p k e s) (InertiaFlow.op (sectorQuad hzq i p k e s) x) =
        (((r' * ‖InertiaFlow.op (sectorQuad hzq i p k 0 s)‖) ^ 2 : ℝ) : ℂ) • x → x = 0

/-- **The sectors `e` and `−e` cross together** (`TwistMirror`, red with red is red with anti-red): no resonance in
the sector `e` at a quadrature and a coupling gives none in the sector `−e` there. -/
theorem resonanceFree_neg (hzq : z ^ q = 1) (i : Flat YM.timeAxis) (p : Per n) (k : ℕ) (e : ZMod q) (s c : ℝ)
    (h : ∀ x : EuclideanSpace ℂ (Fin (Quad.shrink (Leaf G YM.timeAxis n) k).size),
      InertiaFlow.op (sectorQuad hzq i p k e s) (InertiaFlow.op (sectorQuad hzq i p k e s) x) = (c : ℂ) • x →
        x = 0)
    (x : EuclideanSpace ℂ (Fin (Quad.shrink (Leaf G YM.timeAxis n) k).size))
    (hx : InertiaFlow.op (sectorQuad hzq i p k (-e) s) (InertiaFlow.op (sectorQuad hzq i p k (-e) s) x) =
      (c : ℂ) • x) : x = 0 := by
  rw [sectorQuad_neg] at hx
  exact resonanceFree_map_star h x hx

/-- The union of the sector spectra of one quadrature: one spectrum on the pairs (sector, index), with the top of the
sector `0` as its top. -/
def unionSpec {m : ℕ} (H : ZMod q → Matrix (Fin m) (Fin m) ℂ) (hH : ∀ e, (H e).PosSemidef) (t₀ : Fin m)
    (htop : ∀ e j, (hH e).isHermitian.eigenvalues j ≤ (hH 0).isHermitian.eigenvalues t₀)
    (hpos : 0 < (hH 0).isHermitian.eigenvalues t₀) : Spectrum (Σ _ : ZMod q, Fin m) where
  lam x := (hH x.1).isHermitian.eigenvalues x.2
  nonneg x := (hH x.1).eigenvalues_nonneg x.2
  top := ⟨0, t₀⟩
  top_pos := hpos
  le_top x := htop x.1 x.2

lemma unionSpec_Z {m : ℕ} (H : ZMod q → Matrix (Fin m) (Fin m) ℂ) (hH : ∀ e, (H e).PosSemidef) (t₀ : Fin m)
    (htop : ∀ e j, (hH e).isHermitian.eigenvalues j ≤ (hH 0).isHermitian.eigenvalues t₀)
    (hpos : 0 < (hH 0).isHermitian.eigenvalues t₀) (N : ℕ) :
    ((unionSpec H hH t₀ htop hpos).Z N : ℂ) = ∑ e, ((H e) ^ N).trace := by
  simp only [Spectrum.Z, unionSpec, Fintype.sum_sigma]
  push_cast
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [trace_pow_eq_sum_eigenvalues (hH e).isHermitian N]
  push_cast
  rfl

/-- **No resonance in any sector gives the slice ratio**, for every `r > r'`, on every family of spectra. -/
theorem sliceRatio_of_sectorResonanceFree (hz : ∀ h, z * h = h * z) (hzq : z ^ q = 1) (i : Flat YM.timeAxis)
    (p : Per n) {β : ℝ} (hβ : 0 ≤ β) {r' r : ℝ} (hr'0 : 0 ≤ r') (hr'1 : r' < 1) (hr' : r' < r)
    (h : SectorResonanceFree hzq i p β r') : TimeDefectRoute.SliceRatio G β n r := by
  have hpos := step_positive YM.timeAxis (G := G) (n := n) hβ
  set ρ := centreTwists YM.timeAxis hzq i p with hρ
  have hinv : Invariant ρ (heat (G := G) (n := n) YM.timeAxis β) := heat_invariant hz hzq i p β
  have hcont : Continuous (uncurry (heat (G := G) (n := n) YM.timeAxis β)) := heat_cont YM.timeAxis β
  have hsc : ∀ e, Continuous (uncurry (sector ρ (heat (G := G) (n := n) YM.timeAxis β) e)) :=
    fun e => sector_cont hcont e
  -- the traces of the sector matrices add up to their partition functions
  have hlim : ∀ N, 0 < N → Tendsto (fun k => ∑ e : ZMod q, ((sectorQuad hzq i p k e β) ^ N).trace) atTop
      (𝓝 (periodZ (G := G) (n := n) YM.timeAxis β N)) := by
    intro N hN
    obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    have h1 := tendsto_finset_sum (Finset.univ : Finset (ZMod q)) fun e _ =>
      quad_trace_tendsto (trans n G YM.timeAxis) _ (hsc e) hN
    rw [sum_sector_closed hinv hcont N'] at h1
    exact h1
  have hZpos : 0 < (periodZ (G := G) (n := n) YM.timeAxis β (n : ℕ)).re :=
    SliceDoubling.periodZ_pos (G := G) (n := n) YM.timeAxis β hβ n.pos
  have hne : periodZ (G := G) (n := n) YM.timeAxis β (n : ℕ) ≠ 0 := fun h0 => by
    rw [h0, Complex.zero_re] at hZpos; exact lt_irrefl 0 hZpos
  -- at every good quadrature, the union spectrum with the ratio `r'`
  have hev : ∀ᶠ k in atTop, ∃ S : Spectrum (Σ _ : ZMod q, Fin (Quad.shrink (Leaf G YM.timeAxis n) k).size),
      (∀ N, (S.Z N : ℂ) = ∑ e : ZMod q, ((sectorQuad hzq i p k e β) ^ N).trace) ∧
      ∀ x, x ≠ S.top → S.lam x ≤ r' * S.lam S.top := by
    filter_upwards [(hlim n n.pos).eventually_ne hne, h] with k hk hres
    set m := (Quad.shrink (Leaf G YM.timeAxis n) k).size
    have hH : ∀ e, (sectorQuad hzq i p k e β).PosSemidef := fun e => sectorQuad_posSemidef hz hzq i p k e hβ
    set ev : ZMod q → Fin m → ℝ := fun e j => (hH e).isHermitian.eigenvalues j with hev
    -- some eigenvalue is positive, since the total trace is not zero
    have hex : ∃ e j, 0 < ev e j := by
      by_contra hcon
      push Not at hcon
      apply hk
      refine Finset.sum_eq_zero fun e _ => ?_
      rw [trace_pow_eq_sum_eigenvalues (hH e).isHermitian]
      refine Finset.sum_eq_zero fun j _ => ?_
      have h0 : ev e j = 0 := le_antisymm (hcon e j) ((hH e).eigenvalues_nonneg j)
      simp only [hev] at h0
      rw [h0, zero_pow n.pos.ne']
      simp
    obtain ⟨e₁, j₁, hj₁⟩ := hex
    haveI : Nonempty (Fin m) := ⟨j₁⟩
    obtain ⟨t₀, ht₀⟩ := Finite.exists_max (ev 0)
    have hnorm : ‖InertiaFlow.op (sectorQuad hzq i p k 0 β)‖ = ev 0 t₀ := norm_op_eq (hH 0) ht₀
    -- the excited sectors stay below `r'` times the top of the sector `0`
    have hexc : ∀ e, e ≠ 0 → ∀ j, ev e j ≤ r' * ev 0 t₀ := by
      intro e he j
      have hw : ContinuousOn (fun s => r' * ‖InertiaFlow.op (sectorQuad hzq i p k 0 s)‖) (Icc 0 β) :=
        continuousOn_const.mul (continuous_norm.comp_continuousOn
          (continuous_op.comp_continuousOn
            (continuous_matrix fun x y => sectorQuad_entry_continuous hzq i p k 0 x y).continuousOn))
      have h1 := eigenvalue_le_of_path_from_zero (M := fun s => sectorQuad hzq i p k e s) hβ
        (continuous_matrix fun x y => sectorQuad_entry_continuous hzq i p k e x y).continuousOn
        (fun s hs => (sectorQuad_posSemidef hz hzq i p k e hs.1).isHermitian) hw
        (fun s hs => hres e s hs) (sectorQuad_zero_ne hzq i p k he) (hH e).isHermitian
        (mul_nonneg hr'0 (norm_nonneg _)) j
      rw [hnorm] at h1
      exact (le_abs_self _).trans h1
    have ht0pos : 0 < ev 0 t₀ := by
      by_cases he₁ : e₁ = 0
      · subst he₁; exact lt_of_lt_of_le hj₁ (ht₀ j₁)
      · have := hexc e₁ he₁ j₁
        by_contra hc
        push Not at hc
        nlinarith
    have htop : ∀ e j, ev e j ≤ ev 0 t₀ := by
      intro e j
      by_cases he : e = 0
      · subst he; exact ht₀ j
      · exact (hexc e he j).trans (by nlinarith)
    refine ⟨unionSpec _ hH t₀ htop ht0pos, unionSpec_Z _ hH t₀ htop ht0pos, ?_⟩
    rintro ⟨e, j⟩ hx
    show ev e j ≤ r' * ev 0 t₀
    by_cases he : e = 0
    · subst he
      have hjt : j ≠ t₀ := fun hj => hx (by simp [unionSpec, hj])
      have hstart : finrank ℂ (LinearMap.range (InertiaFlow.op (sectorQuad hzq i p k 0 0) :
          EuclideanSpace ℂ (Fin m) →ₗ[ℂ] EuclideanSpace ℂ (Fin m))) ≤ 1 := by
        rw [sectorQuad_zero_zero]; exact heatQuad_zero_rank k
      exact eigenvalue_ratio_of_path (M := fun s => sectorQuad hzq i p k 0 s) hβ
        (continuous_matrix fun x y => sectorQuad_entry_continuous hzq i p k 0 x y).continuousOn
        (fun s hs => sectorQuad_posSemidef hz hzq i p k 0 hs.1) hstart hr'0 hr'1
        (fun s hs => hres 0 s hs) (hH 0) ht₀ ht0pos hjt
    · exact hexc e he j
  obtain ⟨K₀, hK⟩ := eventually_atTop.mp hev
  choose S hS hr using fun k : ℕ => hK (k + K₀) (Nat.le_add_left _ _)
  intro d S₁ hS₁
  refine ratio_of_family (fun N hN => SliceDoubling.periodZ_pos (G := G) (n := n) YM.timeAxis β hβ hN)
    S (fun N hN => ?_) hr'0 hr' (fun k x hx => hr k x hx) S₁ hS₁
  have h1 := (Complex.continuous_re.tendsto _).comp ((tendsto_add_atTop_iff_nat K₀).mpr (hlim N hN))
  refine h1.congr fun k => ?_
  simp only [Function.comp_apply]
  rw [← hS k N, Complex.ofReal_re]

end Quad

end Slice

/-! ### Along the family -/

section Family

open YM YM.Spec YM.OPE YM.OPE.Orbits YM.Boundary YM.Lattice

/-- **No resonance in any flux sector along the family (open).** For every family carrying their history and every
`Final` on it, a rate `Δ > 0` such that at all large lattices some sheet and some central element of finite order
have no resonance in any of its flux sectors at the threshold `e^{−Δ a_N}`. -/
def FamilySectorResonanceFree : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∀ C : YM.Family g.core, C.Makes →
    ∀ (o : Extraction.Order) (S : Table C.book), Final C o S → ∃ Δ : ℝ, 0 < Δ ∧
      ∀ᶠ x in o.fuse, ∃ (q : ℕ) (z : g.core.El) (_ : ∀ h, z * h = h * z) (hzq : z ^ (q + 1) = 1)
        (i : YM.Slice.Flat YM.timeAxis) (p : YM.Lattice.Per (C.side x.1 x.2)),
        SectorResonanceFree (G := g.core) (n := C.side x.1 x.2) hzq i p (C.beta x.1 x.2)
          (Real.exp (-(Δ * C.S.a x.1)))

/-- **No resonance in the flux sectors along the family gives the gap of the slice spectra** (at half the rate). -/
theorem familySliceGapInput_of_sectorResonanceFree (h : FamilySectorResonanceFree) :
    TimeDefectRoute.FamilySliceGapInput := by
  intro g hg C hm o S F
  obtain ⟨Δ, hΔ, hev⟩ := h g hg C hm o S F
  refine ⟨Δ / 2, by positivity, hev.mono fun x hx => ?_⟩
  obtain ⟨q, z, hz, hzq, i, p, hres⟩ := hx
  have ha := C.S.a_pos x.1
  have h1 : Real.exp (-(Δ * C.S.a x.1)) < Real.exp (-(Δ / 2 * C.S.a x.1)) :=
    Real.exp_lt_exp.mpr (by nlinarith)
  have h2 : Real.exp (-(Δ * C.S.a x.1)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  exact sliceRatio_of_sectorResonanceFree hz hzq i p (TimeDefectRoute.beta_nonneg hm x.1 x.2)
    (Real.exp_pos _).le h2 h1 hres

end Family

end SectorResonance

open YM YM.Spec YM.OPE YM.OPE.Orbits YM.Boundary
open SectorResonance TimeDefectRoute

/-- **The terminal from no resonance in the flux sectors along the family and T7.** -/
theorem jointExistenceWithGap_of_sectorResonanceFree (hA : FamilySectorResonanceFree) (hB : SliceTransferBridge) :
    JointExistenceWithGap :=
  jointExistenceWithGap_of_sliceGap (familySliceGapInput_of_sectorResonanceFree hA) hB

/-- **The terminal from no resonance in the flux sectors along the family and the thermal input of T7.** -/
theorem jointExistenceWithGap_of_sectorResonanceFree_thermal (hA : FamilySectorResonanceFree)
    (hC : ThermalVanishes) : JointExistenceWithGap :=
  jointExistenceWithGap_of_sliceGap_thermal (familySliceGapInput_of_sectorResonanceFree hA) hC

end YangMills
