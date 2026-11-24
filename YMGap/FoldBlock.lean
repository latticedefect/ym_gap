import YMGap.FoldCycle
import YMGap.TriangleHodge

/-!
# The fold as their blocking, with a loss, and the defect as a hyperbolic triangle (2026-11-24)

Tom, 2026-11-24: "make progress on the proof"; "have we not wired up all the triangle theory".

`FoldCycle` split R10ᶠ into the cycle (`RatioCompressionAt`, from an exact blocking, `PerfectCycleAt`) and the defect
(`RatioBaseAt`, the gap at `bar`). An exact blocking is not expected for the Wilson action. This file weakens the
cycle's input twice and puts the triangle theory on the defect's.

## What is here

1. **A fold carries the gap** (`sliceRatio_of_fold`). The coarse level need not see every state of the fine one: if
   every spectral representation of the fine level, raised to the block and scaled, keeps a set of its states (the top
   among them) that represents the coarse level, and every state it drops lies below a kept excited one, a ratio
   `e^{−δ}` of the coarse spectra gives `e^{−δ/b}` of the fine. This is the fold of `FoldCycle`: the `H₄` slice kept,
   the twin dropped, and the twin below the slice. **`FoldBlockAt g`** (open) along their trajectory;
   **`ratioCompressionAt_of_foldBlock`**; **`foldBlockAt_of_perfectCycle`**: it is weaker than `PerfectCycleAt`
   (keep every state).
2. **A block may lose part of the gap** (`RatioCompressionCorrAt`, open): a ratio `e^{−δ}` at level `m` gives
   `e^{−(1 − η_m)δ/b_m}` at level `m + 1`, a relative loss `η_m` of the gap in physical units per block, with the
   partial products `∏_{j<k}(1 − η_j)` bounded below by `ρ > 0`. **`ratio_down_corr`**: the ratio
   `e^{−δ₀ ∏_{j<k}(1 − η_j)/den(k)}` at every level; **`sliceGapAt_of_foldCorr`**: the gap of the spectra with
   `Δ = ρ δ₀`. `ratioCompressionCorrAt_of_ratioCompression` (`η = 0`): weaker than R10ᶠ's compression.
3. **The defect is a hyperbolic triangle** (`TriangleHodge`). **`StarBaseAt g`** (open): at `bar`, on every torus of
   side a large period, the transfer form maps isometrically into minus the star of a triangle `(2, 3, m)`, `m > 6`,
   with the vacuum on a class of negative square. **`ratioBaseAt_iff_starBase`**: it is exactly `RatioBaseAt`
   (`sliceStarIsometry_iff_sliceHodge`, `sliceHodge_iff_sliceRatio`). A flat or spherical star, `m ≤ 6`,
   has no class of negative square (`TriangleHodge.starN_neg_iff`, **`no_negative_of_flat`**): the curvature of the
   triangle, `excess m = π(1/m − 1/6)` (`LadderGap`), is what the gap needs, and the flat `(2, 3, 6)` (the torus of the
   half-step, affine `E₈`, `TriangleLattice.star_affine_null`) carries none.
4. **Doors.** `FamilyFoldStar` (the fold and the hyperbolic triangle at `bar`), `FamilyFoldCorrStar` (the lossy block
   and the hyperbolic triangle), each with `TrajectoryDoor.FamilyTrajectoryLocal` for S5:
   **`jointExistenceWithGapConnected_of_foldStar`**, **`jointExistenceWithGapConnected_of_foldCorrStar`**.

## What it says

R10ᶠ now asks, at every simple connected group: one block of their schedule is a fold, or loses at most a summable
part of the gap; and at the one coupling `bar` their transfer form lives on a hyperbolic triangle. The first is the
renormalisation step, the second the defect. Neither is proved.

## What it does not

`FoldBlockAt` still asks the kept states to match the coarse ones exactly; `RatioCompressionCorrAt` asks nothing of
the states, only of the ratio, and is the form an approximate blocking would prove. Nothing here builds the fold from
their kernel or the isometry from the gauge field: `StarBaseAt` is `RatioBaseAt` restated, with an explicit target.

Standard axioms (checked 2026-11-24).
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.FoldBlock

open Filter
open scoped Topology
open YM YM.Lattice YangMills.TimeDefectRoute YangMills.ConnectedStart YangMills.PeriodRateConnected
open YangMills.SliceGaussLaw YangMills.TraceConcentration

/-! ## 1. A fold carries the gap -/

/-- **A fold carries a ratio of the spectra**: if every spectral representation of the fine level keeps, raised to `b`
and scaled by `c`, a set of states (with the top) representing the coarse level, and every dropped state lies below a
kept excited one, a ratio `e^{−δ}` of the coarse spectra gives `e^{−δ/b}` of the fine. -/
theorem sliceRatio_of_fold {G : YM.Gauge} {β β' : ℝ} {n n' : Side} {b : ℕ} (hb : 0 < b) {c : ℝ} (hc : 0 < c)
    (hK : ∀ (d : ℕ → ℕ) (S : ∀ j, Spectrum (Fin (d j))),
      (∀ M, 0 < M → Tendsto (fun j => (S j).Z M) atTop (𝓝 (periodZ (G := G) (n := n') YM.timeAxis β' M).re)) →
      ∃ K : ∀ j, Finset (Fin (d j)), (∀ j, (S j).top ∈ K j) ∧
        (∀ M, 0 < M → Tendsto (fun j => ∑ i ∈ K j, (c * (S j).lam i ^ b) ^ M) atTop
          (𝓝 (periodZ (G := G) (n := n) YM.timeAxis β M).re)) ∧
        ∀ᶠ j in atTop, ∀ i, i ∉ K j → ∃ k ∈ K j, k ≠ (S j).top ∧ (S j).lam i ≤ (S j).lam k)
    {δ : ℝ} (h : SliceRatio G β n (Real.exp (-δ))) : SliceRatio G β' n' (Real.exp (-(δ / b))) := by
  intro d S hS
  obtain ⟨K, htop, hrep, hdisc⟩ := hK d S hS
  let e : ∀ j, (K j) ≃ Fin (K j).card := fun j => (K j).equivFin
  let S' : ∀ j, Spectrum (Fin (K j).card) := fun j =>
    { lam := fun i => c * (S j).lam ((e j).symm i).1 ^ b
      nonneg := fun i => mul_nonneg hc.le (pow_nonneg ((S j).nonneg _) b)
      top := e j ⟨(S j).top, htop j⟩
      top_pos := by
        show 0 < c * (S j).lam ((e j).symm (e j ⟨(S j).top, htop j⟩)).1 ^ b
        rw [Equiv.symm_apply_apply]
        exact mul_pos hc (pow_pos (S j).top_pos b)
      le_top := fun i => by
        show c * (S j).lam ((e j).symm i).1 ^ b ≤ c * (S j).lam ((e j).symm (e j ⟨(S j).top, htop j⟩)).1 ^ b
        rw [Equiv.symm_apply_apply]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ((S j).nonneg _) ((S j).le_top _) b) hc.le }
  have hZ' : ∀ j M, (S' j).Z M = ∑ i ∈ K j, (c * (S j).lam i ^ b) ^ M := by
    intro j M
    show ∑ i, (c * (S j).lam ((e j).symm i).1 ^ b) ^ M = _
    rw [Equiv.sum_comp (e j).symm (fun x : K j => (c * (S j).lam x.1 ^ b) ^ M)]
    exact Finset.sum_coe_sort (K j) (fun i => (c * (S j).lam i ^ b) ^ M)
  have hS' : ∀ M, 0 < M → Tendsto (fun j => (S' j).Z M) atTop
      (𝓝 (periodZ (G := G) (n := n) YM.timeAxis β M).re) := fun M hM => by
    simp only [hZ']
    exact hrep M hM
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have hyb : Real.exp (-(δ / b)) ^ b = Real.exp (-δ) := by
    rw [← Real.exp_nat_mul]
    congr 1
    field_simp
  filter_upwards [h (fun j => (K j).card) S' hS', hdisc] with j hj hd i hi
  have htp : 0 < (S j).lam (S j).top := (S j).top_pos
  have kept : ∀ k ∈ K j, k ≠ (S j).top → (S j).lam k / (S j).lam (S j).top ≤ Real.exp (-(δ / b)) := by
    intro k hk hkt
    have hne : e j ⟨k, hk⟩ ≠ e j ⟨(S j).top, htop j⟩ := by
      intro heq
      exact hkt (congrArg Subtype.val ((e j).injective heq))
    have h1 := hj (e j ⟨k, hk⟩) hne
    change c * (S j).lam ((e j).symm (e j ⟨k, hk⟩)).1 ^ b /
      (c * (S j).lam ((e j).symm (e j ⟨(S j).top, htop j⟩)).1 ^ b) ≤ Real.exp (-δ) at h1
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, mul_div_mul_left _ _ hc.ne', ← div_pow, ← hyb] at h1
    exact (pow_le_pow_iff_left₀ (div_nonneg ((S j).nonneg k) htp.le) (Real.exp_pos _).le hb.ne').mp h1
  by_cases hiK : i ∈ K j
  · exact kept i hiK hi
  · obtain ⟨k, hk, hkt, hle⟩ := hd i hiK
    exact le_trans (div_le_div_of_nonneg_right hle htp.le) (kept k hk hkt)

variable {g : GaugeGroup}

/-- **One block of their schedule is a fold** (open): along every family of `g` at kernel penalty one, beyond some
period, at every cutoff `N`, period `p` and level `m < N`, a scale `c > 0` such that every spectral representation of
level `m + 1`, raised to the block `b_m` and scaled by `c`, keeps a set of its states (the top among them) representing
level `m`, and every state it drops lies below a kept excited one. -/
def FoldBlockAt (g : GaugeGroup) : Prop :=
  ∀ C : YM.Family g.core, C.Makes → C.path.levels.clock.kernel.penalty = 1 → ∃ P₁ : ℕ,
    ∀ N p m : ℕ, P₁ ≤ (C.S.period p).val → m < N → ∃ c : ℝ, 0 < c ∧
      ∀ (d : ℕ → ℕ) (S : ∀ j, Spectrum (Fin (d j))),
        (∀ M, 0 < M → Tendsto (fun j => (S j).Z M) atTop
          (𝓝 (periodZ (G := g.core) (n := C.S.side (m + 1) p) YM.timeAxis (C.path.β N p (m + 1)) M).re)) →
        ∃ K : ∀ j, Finset (Fin (d j)), (∀ j, (S j).top ∈ K j) ∧
          (∀ M, 0 < M → Tendsto (fun j => ∑ i ∈ K j, (c * (S j).lam i ^ ((C.S.block m : ℕ+) : ℕ)) ^ M) atTop
            (𝓝 (periodZ (G := g.core) (n := C.S.side m p) YM.timeAxis (C.path.β N p m) M).re)) ∧
          ∀ᶠ j in atTop, ∀ i, i ∉ K j → ∃ k ∈ K j, k ≠ (S j).top ∧ (S j).lam i ≤ (S j).lam k

/-- **The fold is R10ᶠ's compression.** -/
theorem ratioCompressionAt_of_foldBlock (h : FoldBlockAt g) : FoldTrajectory.RatioCompressionAt g := by
  intro C hm hpen
  obtain ⟨P₁, hP⟩ := h C hm hpen
  refine ⟨P₁, fun N p m hp hmN δ _ hS => ?_⟩
  obtain ⟨c, hc, hK⟩ := hP N p m hp hmN
  exact sliceRatio_of_fold (C.S.block m).pos hc hK hS

/-- **The perfect cycle is a fold that drops nothing.** -/
theorem foldBlockAt_of_perfectCycle (h : FoldCycle.PerfectCycleAt g) : FoldBlockAt g := by
  intro C hm hpen
  obtain ⟨P₁, hP⟩ := h C hm hpen
  refine ⟨P₁, fun N p m hp hmN => ?_⟩
  obtain ⟨c, hc, hZ⟩ := hP N p m hp hmN
  refine ⟨c, hc, fun d S hS => ⟨fun _ => Finset.univ, fun _ => Finset.mem_univ _, fun M hM => ?_,
    Eventually.of_forall fun j i hi => absurd (Finset.mem_univ i) hi⟩⟩
  have e : ∀ j, ∑ i ∈ Finset.univ, (c * (S j).lam i ^ ((C.S.block m : ℕ+) : ℕ)) ^ M =
      c ^ M * (S j).Z (((C.S.block m : ℕ+) : ℕ) * M) := by
    intro j
    simp only [Spectrum.Z, mul_pow, ← pow_mul, Finset.mul_sum]
  simp only [e]
  rw [hZ M hM]
  exact (hS _ (Nat.mul_pos (C.S.block m).pos hM)).const_mul _

/-! ## 2. A block may lose part of the gap -/

/-- **One block of their schedule loses at most a part `η_m` of the gap** (open): along every family, beyond some
period, a ratio `e^{−δ}` at level `m` gives `e^{−(1 − η_m)δ/b_m}` at level `m + 1`, with `∏_{j<k}(1 − η_j) ≥ ρ > 0`. -/
def RatioCompressionCorrAt (g : GaugeGroup) : Prop :=
  ∀ C : YM.Family g.core, C.Makes → C.path.levels.clock.kernel.penalty = 1 →
    ∃ (P₁ : ℕ) (η : ℕ → ℝ) (ρ : ℝ), 0 < ρ ∧ (∀ k, ρ ≤ ∏ j ∈ Finset.range k, (1 - η j)) ∧
      ∀ N p m : ℕ, P₁ ≤ (C.S.period p).val → m < N → ∀ δ : ℝ, 0 < δ →
        SliceRatio g.core (C.path.β N p m) (C.S.side m p) (Real.exp (-δ)) →
          SliceRatio g.core (C.path.β N p (m + 1)) (C.S.side (m + 1) p)
            (Real.exp (-((1 - η m) * δ / ((C.S.block m : ℕ+) : ℕ))))

/-- R10ᶠ's compression loses nothing: `η = 0`, `ρ = 1`. -/
theorem ratioCompressionCorrAt_of_ratioCompression (h : FoldTrajectory.RatioCompressionAt g) :
    RatioCompressionCorrAt g := by
  intro C hm hpen
  obtain ⟨P₁, hP⟩ := h C hm hpen
  refine ⟨P₁, fun _ => 0, 1, one_pos, fun k => by simp, fun N p m hp hmN δ hδ hS => ?_⟩
  simpa using hP N p m hp hmN δ hδ hS

/-- **Down their trajectory with losses**: from the gap `e^{−δ₀}` at `bar`, the ratio
`e^{−δ₀ ∏_{j<k}(1 − η_j)/den(k)}` at every level `k ≤ N`. -/
theorem ratio_down_corr {C : YM.Family g.core} (hm : C.Makes) {P₁ : ℕ} {η : ℕ → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hprod : ∀ k, ρ ≤ ∏ j ∈ Finset.range k, (1 - η j))
    (hR : ∀ N p m : ℕ, P₁ ≤ (C.S.period p).val → m < N → ∀ δ : ℝ, 0 < δ →
      SliceRatio g.core (C.path.β N p m) (C.S.side m p) (Real.exp (-δ)) →
        SliceRatio g.core (C.path.β N p (m + 1)) (C.S.side (m + 1) p)
          (Real.exp (-((1 - η m) * δ / ((C.S.block m : ℕ+) : ℕ)))))
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) {P₀ : ℕ}
    (hB : ∀ p : ℕ, P₀ ≤ (C.S.period p).val →
      SliceRatio g.core C.path.levels.clock.bar (C.S.period p) (Real.exp (-δ₀))) :
    ∀ N p : ℕ, max P₁ P₀ ≤ (C.S.period p).val → ∀ k : ℕ, k ≤ N →
      SliceRatio g.core (C.path.β N p k) (C.S.side k p)
        (Real.exp (-(δ₀ * (∏ j ∈ Finset.range k, (1 - η j)) / (((C.S.denominator k : ℕ+) : ℕ) : ℝ)))) := by
  intro N p hp k
  induction k with
  | zero =>
    intro _
    have h0 := hB p (le_trans (le_max_right _ _) hp)
    rw [hm.wilson.reaches N p, TrajectoryDoor.side_zero, C.S.den_zero]
    simpa using h0
  | succ k ih =>
    intro hk
    have hden : (0 : ℝ) < (((C.S.denominator k : ℕ+) : ℕ) : ℝ) := by exact_mod_cast (C.S.denominator k).pos
    have hpos : 0 < δ₀ * (∏ j ∈ Finset.range k, (1 - η j)) / (((C.S.denominator k : ℕ+) : ℕ) : ℝ) :=
      div_pos (mul_pos hδ₀ (lt_of_lt_of_le hρ (hprod k))) hden
    have h1 := hR N p k (le_trans (le_max_left _ _) hp) (by omega) _ hpos (ih (by omega))
    have hb : (0 : ℝ) < (((C.S.block k : ℕ+) : ℕ) : ℝ) := by exact_mod_cast (C.S.block k).pos
    rw [FoldTrajectory.den_succ_cast, Finset.prod_range_succ]
    convert h1 using 3
    field_simp

/-- **The gap of the spectra from a lossy compression and the gap at `bar`**: `Δ = ρ δ₀`. -/
theorem sliceGapAt_of_foldCorr (hR : RatioCompressionCorrAt g) (hB : FoldTrajectory.RatioBaseAt g) :
    DoorWiring.SliceGapAt g := by
  intro C hm hpen o S F
  obtain ⟨δ₀, hδ₀, P₀, hb⟩ := hB C hm
  obtain ⟨P₁, η, ρ, hρ, hprod, hc⟩ := hR C hm hpen
  have hdown := ratio_down_corr hm hρ hprod hc hδ₀ hb
  refine ⟨ρ * δ₀, mul_pos hρ hδ₀, ?_⟩
  filter_upwards [YangMills.eventually_period_ge C o (max P₁ P₀)] with x hx
  have h := hdown x.1 x.2 hx x.1 le_rfl
  have hden : (0 : ℝ) < (((C.S.denominator x.1 : ℕ+) : ℕ) : ℝ) := by exact_mod_cast (C.S.denominator x.1).pos
  show SliceRatio g.core (C.path.β x.1 x.2 x.1) (C.S.side x.1 x.2) (Real.exp (-(ρ * δ₀ * C.S.a x.1)))
  refine sliceRatio_mono h (Real.exp_le_exp.mpr ?_)
  have ha : ρ * δ₀ * C.S.a x.1 = ρ * δ₀ / (((C.S.denominator x.1 : ℕ+) : ℕ) : ℝ) := by
    unfold YM.Schedule.a; rw [div_eq_mul_inv]
  rw [ha, neg_le_neg_iff]
  apply div_le_div_of_nonneg_right _ hden.le
  rw [mul_comm ρ δ₀]
  exact mul_le_mul_of_nonneg_left (hprod x.1) hδ₀.le

/-! ## 3. The defect is a hyperbolic triangle -/

/-- **The defect at `bar` is a hyperbolic triangle** (open): at every family a `δ₀ > 0` and, on every torus of side a
large period at the coupling `bar`, an isometry of the transfer form at `e^{−δ₀}` into minus the star of a triangle
`(2, 3, m)`, `m > 6`, with the vacuum on a class of negative square (`SliceStarIsometry`). -/
def StarBaseAt (g : GaugeGroup) : Prop :=
  ∀ C : YM.Family g.core, C.Makes → ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ P₀ : ℕ, ∀ p : ℕ, P₀ ≤ (C.S.period p).val →
    SliceStarIsometry g.core C.path.levels.clock.bar (C.S.period p) (Real.exp (-δ₀))

/-- **R10ᶠ's defect is exactly the hyperbolic triangle at `bar`.** -/
theorem ratioBaseAt_iff_starBase : FoldTrajectory.RatioBaseAt g ↔ StarBaseAt g := by
  have hlt : ∀ δ₀ : ℝ, 0 < δ₀ → Real.exp (-δ₀) < 1 := fun δ₀ h => Real.exp_lt_one_iff.mpr (neg_neg_of_pos h)
  constructor
  · intro h C hm
    obtain ⟨δ₀, hδ₀, P₀, hb⟩ := h C hm
    exact ⟨δ₀, hδ₀, P₀, fun p hp => (sliceStarIsometry_iff_sliceHodge (hlt δ₀ hδ₀)).mpr
      ((sliceHodge_iff_sliceRatio (hlt δ₀ hδ₀)).mpr (hb p hp))⟩
  · intro h C hm
    obtain ⟨δ₀, hδ₀, P₀, hb⟩ := h C hm
    exact ⟨δ₀, hδ₀, P₀, fun p hp => (sliceHodge_iff_sliceRatio (hlt δ₀ hδ₀)).mp
      ((sliceStarIsometry_iff_sliceHodge (hlt δ₀ hδ₀)).mp (hb p hp))⟩

/-- **A flat or spherical triangle has no class of negative square**: for `m ≤ 6` the star of `(2, 3, m)` cannot carry
the vacuum as the isometry needs (`TriangleHodge.starN_neg_iff`). The flat `(2, 3, 6)` carries no gap. -/
theorem no_negative_of_flat {m : ℕ} (hm : 0 < m) (h6 : m ≤ 6) :
    ¬ ∃ H : TriangleHodge.Arms, TriangleHodge.starBilN m H H < 0 := fun h =>
  absurd ((TriangleHodge.starN_neg_iff hm).mp h) (not_lt.mpr h6)

/-! ## 4. Doors -/

/-- **The fold and the hyperbolic triangle at every simple connected group** (open). -/
def FamilyFoldStar : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ConnectedGroup g → FoldBlockAt g ∧ StarBaseAt g

/-- **The lossy block and the hyperbolic triangle at every simple connected group** (open). -/
def FamilyFoldCorrStar : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ConnectedGroup g → RatioCompressionCorrAt g ∧ StarBaseAt g

theorem familyFoldTrajectory_of_foldStar (h : FamilyFoldStar) : FoldTrajectory.FamilyFoldTrajectory :=
  fun g hg hc => ⟨ratioCompressionAt_of_foldBlock (h g hg hc).1, ratioBaseAt_iff_starBase.mpr (h g hg hc).2⟩

/-- **The connected terminal from the fold and the hyperbolic triangle**, with S5 from `TrajectoryDoor`. -/
theorem jointExistenceWithGapConnected_of_foldStar (h : FamilyFoldStar)
    (hD : TrajectoryDoor.FamilyTrajectoryLocal) : JointExistenceWithGapConnected :=
  FoldTrajectory.jointExistenceWithGapConnected_of_fold_defect (familyFoldTrajectory_of_foldStar h) hD

theorem familyFoldCorrStar_of_foldStar (h : FamilyFoldStar) : FamilyFoldCorrStar :=
  fun g hg hc => ⟨ratioCompressionCorrAt_of_ratioCompression (ratioCompressionAt_of_foldBlock (h g hg hc).1),
    (h g hg hc).2⟩

/-- **The connected terminal from the lossy block and the hyperbolic triangle**, with S5 from `TrajectoryDoor`. -/
theorem jointExistenceWithGapConnected_of_foldCorrStar (h : FamilyFoldCorrStar)
    (hD : TrajectoryDoor.FamilyTrajectoryLocal) : JointExistenceWithGapConnected :=
  TrajectoryDoor.jointExistenceWithGapConnected_of_trajectoryLocal_sliceGap hD
    fun g hg hc => sliceGapAt_of_foldCorr (h g hg hc).1 (ratioBaseAt_iff_starBase.mpr (h g hg hc).2)

end YangMills.FoldBlock
