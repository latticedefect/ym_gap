import YMGap.CubeSector

/-!
# The lattice form of the cube-invariant gap (2026-11-19)

## Where this comes from

Tom, 2026-11-19: "Yes, lattice form". `CubeSector` reduced the terminal to `MixedCubeGap`: the gap inequality on
the cube-invariant vectors of the mixed theory. Line A works on the lattice and ends in their lattice gap
inequality (`LatticeGapAbove`), asked of every family of tests. This file writes the same inequality asked only of
cube-symmetric families, and proves it is exactly `MixedCubeGap`.

## The statement

For a family of tests `W₁, …, W_m` with coefficients `c`, its orbit family is the 48 moved tests `g·Wᵢ`, each with
coefficient `cᵢ` (`orbitTests`, `orbitCoeffs`, indexed by `Fin` through `Cube × Fin m`). A test is moved in the
limit's coordinates: the function is composed with `g⁻¹` on configurations, and the tokens are moved by their
`Register.move` (`moveTest`). `LatticeCubeGapAbove` is their lattice inequality, word for word, on the orbit families.
No symmetry of the lattice is used: the moved tests are tests like any others.

## The mechanism

* **Covariance in the limit.** Volume on configurations is the inner-product volume, so the componentwise
  isometries preserve it (`pmove`). The vector of a moved word is the moved vector (`wordVec_move`, from their
  `RealSpin.mirror` through `ParitySwap.rep`). So the vector of a moved test is the moved vector
  (`smearedVec_move`, by a change of variables). The vector of an orbit family is therefore `∑_g R_g v`, where `v` is
  the family's own vector (`orbit_vec`).
* **Density.** The vectors of peaked tests converge to the vector of the word (`tendsto_smearedVec_bulb`). The norm
  comes from their `tendsto_smeared_bulbs`, and the cross term from an approximate identity at the peak
  (`tendsto_mean_bulb_at`). So the smeared vectors span a dense subspace (`mem_closure_smeared`).
* **Both directions.** The smeared form of a family is the gap combination of its vector's norms
  (`smearedForm_eq`). From the orbit families, the inequality holds at `∑_g R_g v` for `v` in a dense set, hence for
  every `v` by continuity. On a cube-invariant `u` that vector is `48 u`, and the form is homogeneous
  (`gapAboveOn_of_smearedCube`). Conversely `∑_g R_g v` is cube-invariant (`smearedCube_of_gapAboveOn`). Their limit
  of the lattice pairs (`tendsto_latticeGapForm`) carries the inequality between the lattice and the smeared limit
  in both directions.

## What is here

* Moves: `pmove`, `pmove_inv`, `single_pmove`, **`moveTest`**; `realize_move`, `wordVec_move`, **`smearedVec_move`**.
* Density: `tendsto_mean_bulb_at`, **`tendsto_smearedVec_bulb`**, **`mem_closure_smeared`**.
* Orbits: `orbitN`, `orbitEquiv`, `orbitTests`, `orbitCoeffs`; `smearedForm`, `SmearedCubeGapAbove`,
  `smearedForm_eq`, `orbit_vec`, **`gapAboveOn_of_smearedCube`**, `smearedCube_of_gapAboveOn`.
* The lattice: **`LatticeCubeGapAbove`**, `latticeCubeGapAbove_of_latticeGapAbove`, `smearedCube_of_lattice`,
  `latticeCube_of_smeared`, and **`latticeCubeGapAbove_iff`**: on their construction, the lattice form at the time
  `2ℓ` is the gap inequality on the mixed cube-invariant vectors at `ℓ`.
* The door: **`LatticeCubeGap`** (open), `mixedCubeGap_of_latticeCubeGap`,
  **`jointExistenceWithGap_of_latticeCubeGap`**, and **`latticeCubeGap_of_oneScaleGap`**: it is weaker than
  `OneScaleGap`.

## What it does not do

`LatticeCubeGap` is open. Line A's bridge from the A₁g part of the slice spectrum to it is not written. That bridge
would need the lattice's own cube symmetry: the moved tests sample moved cells, and the transfer form's weights
must then sit on the cube-invariant states. Nothing here proves an inequality on the lattice.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.CubeLattice

open YM YM.Spec YM.OPE YM.OPE.Orbits YM.Boundary YM.OS YM.Word YM.Table YM.Table.Pairing YangMills.ParitySwap
  YangMills.CubeCluster YangMills.CubeGap YangMills.CubeChessboard YangMills.CubeSchwarz YangMills.GroundCube
  YangMills.CubeSector Filter Topology MeasureTheory
open scoped NNReal InnerProductSpace

/-! ## Moving configurations and tests -/

section moves

variable {n : ℕ}

/-- The componentwise isometry of configurations. -/
def pmove (K : Ortho) (n : ℕ) : Points n ≃ₗᵢ[ℝ] Points n :=
  LinearIsometryEquiv.piLpCongrRight 2 fun _ => Ortho.motion K

lemma pmove_apply (K : Ortho) (x : Points n) : pmove K n x = Points.move K x := rfl

lemma ortho_inv (s : Signed) : s⁻¹.ortho = (s.ortho)⁻¹ := map_inv Signed.inclusionO s

lemma pmove_inv (s : Signed) (x : Points n) : pmove s⁻¹.ortho n (pmove s.ortho n x) = x := by
  apply PiLp.ext
  intro i
  show Ortho.move s⁻¹.ortho (Ortho.move s.ortho (x i)) = x i
  rw [ortho_inv, Ortho.inv_move]

lemma pmove_inv' (s : Signed) (x : Points n) : pmove s.ortho n (pmove s⁻¹.ortho n x) = x := by
  apply PiLp.ext
  intro i
  show Ortho.move s.ortho (Ortho.move s⁻¹.ortho (x i)) = x i
  rw [ortho_inv, Ortho.move_inv]

lemma single_pmove_of {s : Signed} (hs : Spatial s) {x : Points n} (h : single x timeAxis) :
    single (pmove s.ortho n x) timeAxis := by
  refine ⟨Points.move_in s.ortho h.1, fun i => ?_⟩
  show 0 < Ortho.move s.ortho (x i) timeAxis
  rw [move_time_spatial hs]
  exact h.2 i

lemma single_pmove {s : Signed} (hs : Spatial s) {x : Points n} :
    single (pmove s.ortho n x) timeAxis ↔ single x timeAxis := by
  refine ⟨fun h => ?_, single_pmove_of hs⟩
  have := single_pmove_of hs.inv h
  rwa [pmove_inv] at this

variable {G : Gauge} {L : Register G}

/-- **A test moved by a spatial signed permutation**: the function composed with the inverse, the tokens moved. -/
def moveTest (s : Signed) (hs : Spatial s) (W : PastTest L timeAxis) : PastTest L timeAxis where
  n := W.n
  v := L.move s ∘ W.v
  f := ⟨fun y => W.f (pmove s⁻¹.ortho W.n y), W.f.contDiff.comp (pmove s⁻¹.ortho W.n).contDiff,
    W.f.hasCompactSupport.comp_homeomorph (pmove s⁻¹.ortho W.n).toHomeomorph,
    fun y hy => by
      have h : pmove s⁻¹.ortho W.n y ∈ tsupport W.f :=
        tsupport_comp_subset_preimage W.f (pmove s⁻¹.ortho W.n).continuous hy
      have hc : pmove s⁻¹.ortho W.n y ∈ conf W.n := W.f.tsupport_subset h
      have h2 := Points.move_in s.ortho hc
      rw [← pmove_apply, pmove_inv'] at h2
      exact h2⟩
  past := fun y hy i => by
    have h : pmove s⁻¹.ortho W.n y ∈ tsupport W.f :=
      tsupport_comp_subset_preimage W.f (pmove s⁻¹.ortho W.n).continuous hy
    have hp := W.past _ h i
    rw [pmove_apply, Points.move_coord, move_time_spatial hs.inv] at hp
    exact hp

lemma moveTest_f (s : Signed) (hs : Spatial s) (W : PastTest L timeAxis) (y : Points W.n) :
    (moveTest s hs W).f y = W.f (pmove s⁻¹.ortho W.n y) := rfl

end moves

/-! ## The vectors of moved words and tests -/

section vectors

variable {G : YM.Gauge} {C : YM.Family G} {S : YM.Table C.book} (V : YM.OS.Chamber S YM.timeAxis)
  (H : S.RealSpin) {n : ℕ}

lemma realize_move (s : Signed) (v : Fin n → C.book.Token) (x : Points n) :
    realize (C.book.move s ∘ v) (pmove s.ortho n x) = act s (realize v x) := by
  simp [realize, act, List.map_ofFn, Function.comp_def, pmove_apply]

/-- **The vector of a moved word is the moved vector.** -/
lemma wordVec_move {s : Signed} (hs : Spatial s) (v : Fin n → C.book.Token) (x : Points n) :
    wordVec V (C.book.move s ∘ v) (pmove s.ortho n x) = rep V H s hs (wordVec V v x) := by
  by_cases h : single x timeAxis
  · have h' : single (pmove s.ortho n x) timeAxis := (single_pmove hs).mpr h
    rw [wordVec_of_single (V := V) _ h', wordVec_of_single (V := V) _ h, rep_plant]
    congr 1
    apply Subtype.ext
    exact realize_move s v x
  · have h' : ¬ single (pmove s.ortho n x) timeAxis := fun h' => h ((single_pmove hs).mp h')
    unfold wordVec
    rw [dif_neg h', dif_neg h, map_zero]

/-- **The vector of a moved test is the moved vector**: a change of variables by the isometry. -/
lemma smearedVec_move (hs : S.Symmetric) (hsm : S.Smooth) {s : Signed} (hsp : Spatial s)
    (W : PastTest C.book timeAxis) :
    smearedVec V (moveTest s hsp W) = rep V H s hsp (smearedVec V W) := by
  unfold smearedVec
  have hmp : MeasurePreserving (pmove s.ortho W.n) volume volume := (pmove s.ortho W.n).measurePreserving
  have h1 := hmp.integral_comp (pmove s.ortho W.n).toHomeomorph.measurableEmbedding
    (fun y => (moveTest s hsp W).f y • wordVec V (moveTest s hsp W).v y)
  have h2 : ∀ x, (moveTest s hsp W).f (pmove s.ortho W.n x)
        • wordVec V (moveTest s hsp W).v (pmove s.ortho W.n x)
      = rep V H s hsp (W.f x • wordVec V W.v x) := by
    intro x
    rw [moveTest_f, pmove_inv, map_smul]
    congr 1
    exact wordVec_move V H hsp W.v x
  calc _ = ∫ x, (moveTest s hsp W).f (pmove s.ortho W.n x)
        • wordVec V (moveTest s hsp W).v (pmove s.ortho W.n x) := h1.symm
    _ = ∫ x, rep V H s hsp (W.f x • wordVec V W.v x) := integral_congr_ae (Eventually.of_forall h2)
    _ = _ := (rep V H s hsp).integral_comp_comm (integrable_smearedIntegrand hs hsm W)

end vectors

/-! ## Smeared vectors are dense -/

section density

variable {G : YM.Gauge} {C : YM.Family G} {S : YM.Table C.book} (V : YM.OS.Chamber S YM.timeAxis) {n : ℕ}

/-- A peaked test integrates a kernel continuous at the peak to its value there (`tendsto_mean_bulb`, with
continuity at the peak only). -/
theorem tendsto_mean_bulb_at {K : Points n → ℂ} (v : Fin n → C.book.Token) {x₀ : Points n}
    {B : ℕ → Bulb x₀ timeAxis} (hcont : ContinuousAt K x₀)
    (hP : ∀ i, Integrable (fun z => ((B i).tests (L := C.book) v).f z * K z))
    (he : Tendsto (fun i => (B i).bump.rOut) atTop (𝓝 0)) :
    Tendsto (fun i => ((B i).tests (L := C.book) v).f.applyTo K) atTop (𝓝 (K x₀)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨r, hr, ht⟩ := Metric.continuousAt_iff.mp hcont (ε / 2) (by linarith)
  filter_upwards [he.eventually (gt_mem_nhds hr)] with i h
  have hB : Integrable ((B i).r) volume := (B i).bump.integrable_normed
  have ht' : ∫ z, (B i).r z = 1 := (B i).bump.integral_normed
  have hz (z : Points n) : 0 ≤ (B i).r z := (B i).bump.nonneg_normed _
  let P := fun z : Points n => ((B i).tests (L := C.book) v).f z * K z
  have hP' : Integrable P := hP i
  have hPz : ∀ z, P z = (B i).r z • K z := fun z => by
    change (↑((B i).r z) : ℂ) * K z = _
    rw [Complex.real_smul]
  rw [dist_eq_norm]
  change ‖(∫ z, P z) - K x₀‖ < ε
  calc ‖(∫ z, P z) - K x₀‖ = ‖∫ z, (P z - (B i).r z • K x₀)‖ := by
        rw [integral_sub hP' (hB.smul_const _), integral_smul_const, ht', one_smul]
    _ ≤ ∫ z, ‖P z - (B i).r z • K x₀‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ z, (B i).r z * (ε / 2) := by
      apply integral_mono (hP'.sub (hB.smul_const _)).norm (hB.mul_const _)
      intro z
      change ‖P z - (B i).r z • K x₀‖ ≤ (B i).r z * (ε / 2)
      rw [hPz, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hz z)]
      by_cases hzero : (B i).r z = 0
      · rw [hzero, zero_mul, zero_mul]
      have ha : dist z x₀ < r :=
        lt_of_lt_of_le (Metric.mem_ball.mp ((B i).bump.support_normed_eq (μ := volume) ▸ hzero)) h.le
      exact mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact (ht ha).le) (hz z)
    _ < ε := by rw [integral_mul_const, ht', one_mul]; linarith

/-- **The vectors of peaked tests converge to the vector of the word.** -/
theorem tendsto_smearedVec_bulb (hs : S.Symmetric) (hsm : S.Smooth) (u : Future C.book timeAxis) :
    ∃ W : ℕ → PastTest C.book timeAxis, Tendsto (fun k => smearedVec V (W k)) atTop (𝓝 (V.GNS.plant u)) := by
  obtain ⟨B, hB⟩ := Bulb.available u.val u.property
  have hx : single (positions u.val) timeAxis := ⟨u.property.1, fun k => u.property.2 _ (List.get_mem ..)⟩
  refine ⟨fun k => (B k).tests (tokens u.val), ?_⟩
  set z := V.GNS.plant u with hzdef
  have hz0 : wordVec V (tokens u.val) (positions u.val) = z := by
    rw [wordVec_of_single (V := V) _ hx, hzdef]
    congr 1
    exact Subtype.ext (rebuilt u.val)
  have hn : Tendsto (fun k => ‖smearedVec V ((B k).tests (tokens u.val))‖ ^ 2) atTop (𝓝 (‖z‖ ^ 2)) := by
    have h := tendsto_smeared_bulbs hs hsm (tokens u.val) (tokens u.val) hx hx hB hB
    rw [rebuilt] at h
    have e : ∀ k, ‖smearedVec V ((B k).tests (tokens u.val))‖ ^ 2
        = (∫ z', S.smeared timeAxis ((B k).tests (tokens u.val)) ((B k).tests (tokens u.val)) z').re := by
      intro k
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_smearedVec hs hsm]
      rfl
    have e2 : ‖z‖ ^ 2 = (S.gram timeAxis u.val u.val).re := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), hzdef, V.GNS.measure]
      rfl
    simp only [e, e2]
    exact (Complex.continuous_re.tendsto _).comp h
  have hc : Tendsto (fun k => inner ℂ z (smearedVec V ((B k).tests (tokens u.val)))) atTop
      (𝓝 (inner ℂ z z)) := by
    have hK : ContinuousAt (fun x => inner ℂ z (wordVec V (tokens u.val) x)) (positions u.val) :=
      ((innerSL ℂ z).continuous.continuousAt).comp
        ((continuousOn_wordVec hs hsm (tokens u.val)).continuousAt ((isOpen_single _).mem_nhds hx))
    have hP : ∀ k, Integrable (fun x => ((B k).tests (L := C.book) (tokens u.val)).f x
        * inner ℂ z (wordVec V (tokens u.val) x)) := fun k => by
      have := (innerSL ℂ z).integrable_comp
        (integrable_smearedIntegrand (V := V) hs hsm ((B k).tests (tokens u.val)))
      refine this.congr (Eventually.of_forall fun x => ?_)
      simp
      exact Or.inl rfl
    have h := tendsto_mean_bulb_at (K := fun x => inner ℂ z (wordVec V (tokens u.val) x)) (tokens u.val) hK hP hB
    simp only [hz0] at h
    refine h.congr fun k => ?_
    unfold Test.applyTo smearedVec
    rw [inner_integral_right (integrable_smearedIntegrand hs hsm _)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp
    exact Or.inl rfl
  have hsq : Tendsto (fun k => ‖smearedVec V ((B k).tests (tokens u.val)) - z‖ ^ 2) atTop (𝓝 0) := by
    have e : ∀ k, ‖smearedVec V ((B k).tests (tokens u.val)) - z‖ ^ 2
        = ‖smearedVec V ((B k).tests (tokens u.val))‖ ^ 2
          - 2 * (inner ℂ z (smearedVec V ((B k).tests (tokens u.val)))).re + ‖z‖ ^ 2 := by
      intro k
      rw [norm_sub_sq (𝕜 := ℂ), ← inner_conj_symm (smearedVec V ((B k).tests (tokens u.val))) z, RCLike.conj_re]
      rfl
    simp only [e]
    have h3 := (hn.sub (((Complex.continuous_re.tendsto _).comp hc).const_mul 2)).add_const (‖z‖ ^ 2)
    have h4 : ‖z‖ ^ 2 - 2 * (inner ℂ z z).re + ‖z‖ ^ 2 = 0 := by
      have hzz : (inner ℂ z z).re = ‖z‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) z
      rw [hzz]
      ring
    rw [h4] at h3
    exact h3
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h5 := hsq.sqrt
  simp only [Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] at h5
  exact h5

/-- **The smeared vectors span a dense subspace.** -/
theorem mem_closure_smeared (hs : S.Symmetric) (hsm : S.Smooth) (x : V.H) :
    x ∈ closure (Submodule.span ℂ (Set.range (smearedVec V)) : Set V.H) := by
  set T := (Submodule.span ℂ (Set.range (smearedVec V))).topologicalClosure with hT
  have hspan : Submodule.span ℂ (Set.range V.GNS.plant) ≤ T := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨u, rfl⟩
    obtain ⟨W, hW⟩ := tendsto_smearedVec_bulb V hs hsm u
    show V.GNS.plant u ∈ (T : Set V.H)
    rw [hT, Submodule.topologicalClosure_coe]
    exact mem_closure_of_tendsto hW (Eventually.of_forall fun k => Submodule.subset_span ⟨W k, rfl⟩)
  have h1 : x ∈ closure (Submodule.span ℂ (Set.range V.GNS.plant) : Set V.H) := V.GNS.dense x
  have h2 : closure (Submodule.span ℂ (Set.range V.GNS.plant) : Set V.H) ⊆ (T : Set V.H) :=
    closure_minimal hspan (Submodule.isClosed_topologicalClosure _)
  have h3 := h2 h1
  rwa [hT, Submodule.topologicalClosure_coe] at h3

end density

/-! ## The 48 images of a family of tests -/

section orbit

variable {G : Gauge} {L : Register G}

/-- The number of the 48 images of `m` tests. -/
def orbitN (m : ℕ) : ℕ := Fintype.card (Cube × Fin m)

/-- The images indexed by `Fin`. -/
def orbitEquiv (m : ℕ) : Fin (orbitN m) ≃ Cube × Fin m := (Fintype.equivFin _).symm

/-- **The 48 images of a family of tests.** -/
def orbitTests {m : ℕ} (W : Fin m → PastTest L timeAxis) : Fin (orbitN m) → PastTest L timeAxis :=
  fun k => moveTest (orbitEquiv m k).1.val (cube_spatial _) (W (orbitEquiv m k).2)

/-- The coefficients of the 48 images. -/
def orbitCoeffs {m : ℕ} (c : Fin m → ℂ) : Fin (orbitN m) → ℂ := fun k => c (orbitEquiv m k).2

end orbit

/-! ## The smeared form of the gap inequality on the orbit families -/

section smeared

variable {G : YM.Gauge} {C : YM.Family G} {S : YM.Table C.book}

/-- The gap combination of the smeared pairs of a family. -/
def smearedForm (S : YM.Table C.book) (s : ℝ≥0) (κ : ℝ) {m : ℕ} (W : Fin m → PastTest C.book timeAxis)
    (c : Fin m → ℂ) : ℝ :=
  κ * (∑ i, ∑ j, star (c i) * c j * smearedPair S (W i) (W j)).re
    - (1 + κ) * (∑ i, ∑ j, star (c i) * c j * smearedPair S (W i) (shiftTest s (W j))).re
    + (∑ i, ∑ j, star (c i) * c j * smearedPair S (W i) (shiftTest (s + s) (W j))).re

/-- **The smeared gap inequality on the 48 images of every family.** -/
def SmearedCubeGapAbove (S : YM.Table C.book) (s : ℝ≥0) (κ : ℝ) : Prop :=
  ∀ (m : ℕ) (W : Fin m → PastTest C.book timeAxis) (c : Fin m → ℂ),
    0 ≤ smearedForm S s κ (orbitTests W) (orbitCoeffs c)

variable (V : YM.OS.Chamber S YM.timeAxis) (H : S.RealSpin)

/-- The smeared form is the gap combination of the norms of the family's vector. -/
lemma smearedForm_eq (hs : S.Symmetric) (hsm : S.Smooth) (ℓ : ℝ≥0) (κ : ℝ) {m : ℕ}
    (W : Fin m → PastTest C.book timeAxis) (c : Fin m → ℂ) :
    smearedForm S (ℓ + ℓ) κ W c
      = κ * ‖∑ i, c i • smearedVec V (W i)‖ ^ 2 - (1 + κ) * ‖V.flow.E ℓ (∑ i, c i • smearedVec V (W i))‖ ^ 2
        + ‖V.flow.E (ℓ + ℓ) (∑ i, c i • smearedVec V (W i))‖ ^ 2 := by
  obtain ⟨v, hv⟩ : ∃ v : V.H, v = ∑ i, c i • smearedVec V (W i) := ⟨_, rfl⟩
  have hA : ∀ t : ℝ≥0, inner ℂ v (V.flow.E t v)
      = ∑ i, ∑ j, star (c i) * c j * smearedPair S (W i) (shiftTest t (W j)) := by
    intro t
    have hEv : V.flow.E t v = ∑ j, c j • smearedVec V (shiftTest t (W j)) := by
      rw [hv]
      simp only [map_sum, map_smul, E_smearedVec hs hsm]
    rw [hEv, hv, inner_sum_smul_sum_smul]
    simp only [inner_smearedVec hs hsm]
  have hB : inner ℂ v v = ∑ i, ∑ j, star (c i) * c j * smearedPair S (W i) (W j) := by
    rw [hv, inner_sum_smul_sum_smul]
    simp only [inner_smearedVec hs hsm]
  have h0 : (∑ i, ∑ j, star (c i) * c j * smearedPair S (W i) (W j)).re = ‖v‖ ^ 2 := by
    rw [← hB, inner_self_eq_norm_sq_to_K]
    norm_cast
  have h1 : (∑ i, ∑ j, star (c i) * c j * smearedPair S (W i) (shiftTest (ℓ + ℓ) (W j))).re
      = ‖V.flow.E ℓ v‖ ^ 2 := by
    rw [← hA, inner_E_add_self, Complex.ofReal_re]
  have h2 : (∑ i, ∑ j, star (c i) * c j * smearedPair S (W i) (shiftTest (ℓ + ℓ + (ℓ + ℓ)) (W j))).re
      = ‖V.flow.E (ℓ + ℓ) v‖ ^ 2 := by
    rw [← hA, inner_E_add_self, Complex.ofReal_re]
  unfold smearedForm
  rw [h0, h1, h2, ← hv]

/-- The vector of the 48 images of a family is the sum of the 48 images of its vector. -/
lemma orbit_vec (hs : S.Symmetric) (hsm : S.Smooth) {m : ℕ} (W : Fin m → PastTest C.book timeAxis)
    (c : Fin m → ℂ) :
    ∑ k, orbitCoeffs c k • smearedVec V (orbitTests W k)
      = ∑ g : Cube, rep V H g.val (cube_spatial g) (∑ i, c i • smearedVec V (W i)) := by
  have e1 : ∀ k, orbitCoeffs c k • smearedVec V (orbitTests W k)
      = (fun q : Cube × Fin m => c q.2 • rep V H q.1.val (cube_spatial q.1) (smearedVec V (W q.2)))
          (orbitEquiv m k) := fun k => by
    show c (orbitEquiv m k).2 • smearedVec V (moveTest _ _ _) = _
    rw [smearedVec_move V H hs hsm]
  simp only [e1]
  rw [Equiv.sum_comp (orbitEquiv m) (fun q : Cube × Fin m => c q.2 • rep V H q.1.val (cube_spatial q.1)
    (smearedVec V (W q.2))), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [map_sum]
  simp only [map_smul]

/-- **The smeared gap inequality on the orbit families gives the gap inequality on the cube-invariant
vectors**: the smeared vectors are dense, and the form of an orbit family is the form of the sum of the 48 images
of its vector. -/
theorem gapAboveOn_of_smearedCube (hs : S.Symmetric) (hsm : S.Smooth) {ℓ : ℝ≥0} {κ : ℝ}
    (h : SmearedCubeGapAbove S (ℓ + ℓ) κ) : GapAboveOn V (CubeFixed V H) ℓ κ := by
  set Rs : V.H →L[ℂ] V.H := ∑ g : Cube, rep V H g.val (cube_spatial g) with hRs
  set Q : V.H → ℝ := fun u => κ * ‖Rs u‖ ^ 2 - (1 + κ) * ‖V.flow.E ℓ (Rs u)‖ ^ 2
    + ‖V.flow.E (ℓ + ℓ) (Rs u)‖ ^ 2 with hQ
  have hQc : Continuous Q := by
    refine ((continuous_const.mul (Rs.continuous.norm.pow 2)).sub
      (continuous_const.mul (((V.flow.E ℓ).continuous.comp Rs.continuous).norm.pow 2))).add
      (((V.flow.E (ℓ + ℓ)).continuous.comp Rs.continuous).norm.pow 2)
  have hRsapp : ∀ u, Rs u = ∑ g : Cube, rep V H g.val (cube_spatial g) u := fun u => by
    rw [hRs, sum_apply]
  have hspan : ∀ u ∈ Submodule.span ℂ (Set.range (smearedVec V)), 0 ≤ Q u := by
    intro u hu
    obtain ⟨m, c, W', rfl⟩ := Submodule.mem_span_set'.mp hu
    choose W hW using fun i => (W' i).2
    have heq : (∑ i, c i • (W' i : V.H)) = ∑ i, c i • smearedVec V (W i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hW i]
    rw [heq]
    have h1 := h m W c
    rw [smearedForm_eq V hs hsm ℓ κ, orbit_vec V H hs hsm] at h1
    simp only [hQ, hRsapp]
    exact h1
  have hall : ∀ u : V.H, 0 ≤ Q u := by
    intro u
    have hcl : IsClosed {u : V.H | 0 ≤ Q u} := isClosed_le continuous_const hQc
    exact closure_minimal hspan hcl (mem_closure_smeared V hs hsm u)
  intro u hu
  have hfix : Rs u = (48 : ℂ) • u := by
    rw [hRsapp, Finset.sum_congr rfl fun g _ => hu g, Finset.sum_const, Finset.card_univ, card_cube,
      ← Nat.cast_smul_eq_nsmul ℂ]
    norm_num
  have h48 := hall u
  simp only [hQ, hfix, map_smul, norm_smul] at h48
  have hn : ‖(48 : ℂ)‖ = 48 := by norm_num
  rw [hn] at h48
  nlinarith [sq_nonneg ‖u‖, sq_nonneg ‖V.flow.E ℓ u‖, sq_nonneg ‖V.flow.E (ℓ + ℓ) u‖]

/-- The converse: the gap inequality on the cube-invariant vectors gives the smeared inequality on the orbit
families. -/
theorem smearedCube_of_gapAboveOn (hs : S.Symmetric) (hsm : S.Smooth) {ℓ : ℝ≥0} {κ : ℝ}
    (h : GapAboveOn V (CubeFixed V H) ℓ κ) : SmearedCubeGapAbove S (ℓ + ℓ) κ := by
  intro m W c
  rw [smearedForm_eq V hs hsm ℓ κ, orbit_vec V H hs hsm]
  exact h _ (CubeSector.cubeFixed_sum V H _)

end smeared

/-! ## The lattice form -/

section lattice

variable {G : YM.Gauge} {C : YM.Family G} {S : YM.Table C.book} {f : YM.Extraction.Order}

/-- **The lattice gap inequality on the 48 images of every family of tests.** The tests are moved in the limit's
coordinates (`moveTest`); no symmetry of the lattice is used. -/
def LatticeCubeGapAbove (C : YM.Family G) (f : YM.Extraction.Order) (s : ℝ≥0) (κ : ℝ) : Prop :=
  ∀ (m : ℕ) (W : Fin m → PastTest C.book timeAxis) (c : Fin m → ℂ) (ε : ℝ), 0 < ε →
    ∀ᶠ x in f.fuse,
      -ε ≤ κ * (∑ i, ∑ j, star (orbitCoeffs c i) * orbitCoeffs c j
            * latticePair C x.1 x.2 (orbitTests W i) (orbitTests W j)).re
        - (1 + κ) * (∑ i, ∑ j, star (orbitCoeffs c i) * orbitCoeffs c j
            * latticePair C x.1 x.2 (orbitTests W i) (shiftTest s (orbitTests W j))).re
        + (∑ i, ∑ j, star (orbitCoeffs c i) * orbitCoeffs c j
            * latticePair C x.1 x.2 (orbitTests W i) (shiftTest (s + s) (orbitTests W j))).re

/-- The lattice gap inequality asks it of every family, so of the orbit families. -/
lemma latticeCubeGapAbove_of_latticeGapAbove {s : ℝ≥0} {κ : ℝ} (h : LatticeGapAbove C f s κ) :
    LatticeCubeGapAbove C f s κ := fun _ W c ε hε => h _ (orbitTests W) (orbitCoeffs c) ε hε

theorem smearedCube_of_lattice (H : f.Ordered C S) (hs : S.Symmetric) (hsm : S.Smooth) {s : ℝ≥0} {κ : ℝ}
    (h : LatticeCubeGapAbove C f s κ) : SmearedCubeGapAbove S s κ := by
  intro m W c
  have hlim := tendsto_latticeGapForm H hs hsm s κ (orbitTests W) (orbitCoeffs c)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h1 := ge_of_tendsto hlim (h m W c ε hε)
  unfold smearedForm
  linarith

theorem latticeCube_of_smeared (H : f.Ordered C S) (hs : S.Symmetric) (hsm : S.Smooth) {s : ℝ≥0} {κ : ℝ}
    (h : SmearedCubeGapAbove S s κ) : LatticeCubeGapAbove C f s κ := by
  intro m W c ε hε
  have hlim := tendsto_latticeGapForm H hs hsm s κ (orbitTests W) (orbitCoeffs c)
  have hlt : -ε < smearedForm S s κ (orbitTests W) (orbitCoeffs c) :=
    lt_of_lt_of_le (neg_lt_zero.mpr hε) (h m W c)
  unfold smearedForm at hlt
  filter_upwards [hlim.eventually (lt_mem_nhds hlt)] with x hx
  exact hx.le

end lattice

/-! ## The lattice form is the mixed cube-invariant gap, and the door -/

section final

variable {g : GaugeGroup} {C : Family g.core} {p : Extraction.Order} {S : Table C.book} (F : Final C p S)

/-- **The lattice gap inequality on the orbit families is the gap inequality on the cube-invariant vectors of the
mixed theory.** -/
theorem latticeCubeGapAbove_iff {ℓ : ℝ≥0} {κ : ℝ} :
    LatticeCubeGapAbove C p (ℓ + ℓ) κ ↔ GapAboveOn F.α.room (CubeFixed F.α.room F.room.kernel.spin) ℓ κ := by
  have hs := F.room.kernel.laws.toSymmetric
  have hsm := F.room.kernel.smooth
  constructor
  · intro h
    exact gapAboveOn_of_smearedCube F.α.room F.room.kernel.spin hs hsm
      (smearedCube_of_lattice F.room.ordered hs hsm h)
  · intro h
    exact latticeCube_of_smeared F.room.ordered hs hsm
      (smearedCube_of_gapAboveOn F.α.room F.room.kernel.spin hs hsm h)

end final

/-- **The lattice gap on cube-symmetric tests (open).** For every family with the data of the construction, the
lattice gap inequality at some time `2ℓ > 0` with `0 ≤ κ < 1` on the 48 images of every family of tests. -/
def LatticeCubeGap : Prop :=
  ∀ (g : GaugeGroup), g.IsSimple → ∀ (C : YM.Family g.core) (o : YM.Extraction.Order) (S : YM.Table C.book),
    YM.Spec.Final C o S → ∃ (ℓ : ℝ≥0) (κ : ℝ), 0 < ℓ ∧ 0 ≤ κ ∧ κ < 1 ∧ LatticeCubeGapAbove C o (ℓ + ℓ) κ

/-- **The lattice form gives the mixed cube-invariant gap.** -/
theorem mixedCubeGap_of_latticeCubeGap (h : LatticeCubeGap) : MixedCubeGap := by
  intro g hg C o S F
  obtain ⟨ℓ, κ, hℓ, hκ0, hκ1, hlat⟩ := h g hg C o S F
  have hon := (latticeCubeGapAbove_iff F).mp hlat
  exact ⟨ℓ, max κ (1 / 2), hℓ, lt_max_of_lt_right (by norm_num), max_lt hκ1 (by norm_num),
    gapAboveOn_mono (le_max_left _ _) hon⟩

/-- **The door**: the lattice gap inequality on cube-symmetric tests gives the terminal. -/
theorem jointExistenceWithGap_of_latticeCubeGap (h : LatticeCubeGap) : JointExistenceWithGap :=
  jointExistenceWithGap_of_mixedCubeGap (mixedCubeGap_of_latticeCubeGap h)

/-- **The lattice form is weaker than the gap statement** (`OneScaleGap`, every family of tests). -/
theorem latticeCubeGap_of_oneScaleGap (h : OneScaleGap) : LatticeCubeGap := by
  intro g hg C o S F
  obtain ⟨ℓ, κ, hℓ, hκ0, hκ1, hlat⟩ := h g hg C o S F
  exact ⟨ℓ, κ, hℓ, hκ0, hκ1, latticeCubeGapAbove_of_latticeGapAbove hlat⟩

end YangMills.CubeLattice
