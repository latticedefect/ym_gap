import YMGap.HodgeIndex
import YMGap.TriangleLattice

/-!
# The Hodge index of the transfer form and of the triangle's lattice (2026-11-18)

Tom, 2026-11-18: "now connect it to the hodge index for the transfer form".

## Where it comes from

* `HodgeIndex.lean`: the transfer form `B(u, v) = Σ (μᵢ − κ) uᵢ vᵢ` of a finite spectrum, the top state `H`,
  `HasIndex S κ` (`B(v, v) B(H, H) ≤ B(H, v)²` for every `v`), `hasIndex_iff_gap` (the index is the gap),
  `FamilyHodge` (open; it is `FamilySliceGapInput`, line A's input on the spectra) and the door
  `jointExistenceWithGap_of_hodge`.
* `E8Hodge.lean` (rh-lean's, adapted to this pin): `HodgeHyp B H` (no class orthogonal to `H` of positive square),
  `hodge_inequality`, and `lattice_hodgeHyp`, the Hodge hypothesis of the model `U ⊕ E₈(−1)` with its ample class
  `H = e + f`.
* `TriangleLattice.lean`: the star of `(2, 3, 7)` is the model up to sign (`e10_hodge`), its ample class the one
  negative direction (`e10_ample`).

## What is here

* `shiftBilin`, `shiftBilin_apply`, `shiftForm_symm`: the transfer form as a symmetric bilinear form.
  **`hasIndex_iff_hodgeHyp`**: for `κ < 1` the Hodge index of the transfer form is rh-lean's `HodgeHyp` with the top
  state as the class. The transfer form's index and the lattice's are one predicate, the top state of the transfer
  step (the photon) in the place of the ample class.
* `fromStarL`, `starBilin`, `starBilin_self`: the `(2, 3, 7)` star's form as a bilinear form, carried from the model.
  **`star7_hodgeHyp`**: minus it has the Hodge hypothesis with the model's ample class.
* **`hasIndex_of_isometry`**: a linear isometry of the transfer form into any form with the Hodge hypothesis, sending
  the top state to the class, gives the transfer form's index, hence its gap. `hasIndex_of_star7`: the same into the
  `(2, 3, 7)` star with the ample class. **`hasIndex_iff_isometry`**: conversely the index gives such an isometry.
* `SliceIsometry`, `sliceIsometry_iff_sliceHodge`, `FamilyIsometry`, **`familyIsometry_iff_familyHodge`**, and the
  door **`jointExistenceWithGap_of_isometry : FamilyIsometry → FamilyPeriodDefect → JointExistenceWithGap`**.
* **The stars of `(2, 3, n)` for every `n`** (Tom: "Yes, all n"). `Arms` (three arms and a centre), `pathBil`, `starFun`,
  **`starBilN n`**: the bilinear form of the star for every `n`, symmetric (`starBilN_symm`), its diagonal the star's
  form (`starBilN_self`). `starBilN_nonneg_of_centre`: nonnegative where the centre is zero, for every `n`.
  **`hodgeHyp_of_oneNeg`**: a symmetric form nonnegative on the kernel of a linear functional and negative on `H` has
  one negative direction: minus it has the Hodge hypothesis with `H`. **`starN_hodgeHyp`**: for `n > 6`, every class of
  negative square of the star is an ample class. **`starN_neg_iff`**: a class of negative square exists exactly when
  `n > 6` (`starBilN_marks`: the marks, with weight `excess n / π`). **`hasIndex_of_starN`**: an isometry of the
  transfer form into minus the star of `(2, 3, n)`, `n > 6`, the top state on a class of negative square, gives the
  index. `SliceStarIsometry`, `sliceHodge_of_sliceStarIsometry`, `FamilyStarIsometry`,
  `familyHodge_of_familyStarIsometry`, and the door **`jointExistenceWithGap_of_starIsometry`**.

## What this settles and what it does not

Settled: the Hodge index of the transfer form (line A's input, routes R2 and R4 of PLAN.md) and the Hodge index of
rh-lean's model, which is the lattice of the `(2, 3, 7)` triangle, are one statement, `HodgeHyp`, with the top state
of the transfer step in the place of the ample class; an isometry of the transfer spectra into Hodge lattices with the
photon on the ample class is a door to the terminal.

Not settled. `FamilyIsometry` is `FamilyHodge` (`familyIsometry_iff_familyHodge`), and it is open. Over `ℝ` an isometry
exists exactly when the index holds (`hasIndex_iff_isometry`), so this door restates the input; content could only
come from an isometry built from the gauge theory, for example an integral one into a lattice. Minus the `(2, 3, 7)`
star has one positive and nine negative directions, so it can receive transfer forms with at most nine negative
directions; the spectra of a family grow, and the stars of `(2, 3, n)` for large `n` are the targets (`starBilN`,
`starN_hodgeHyp`, `jointExistenceWithGap_of_starIsometry`). The converse of that door (the index gives an isometry
into a large enough star, the long arm supplying the orthogonal directions) is classical and not proved here, so
`FamilyStarIsometry` is shown to imply `FamilyHodge`, not to be equivalent to it. Nothing here
proves the gap.
-/

open Finset Matrix

noncomputable section

namespace YangMills.TriangleHodge

open YangMills.TraceConcentration YangMills.TimeDefectRoute YangMills.HodgeIndex
open RH.Plans.E8Hodge

section spectrum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The transfer form `B(u, v) = Σ (μᵢ − κ) uᵢ vᵢ` as a bilinear form. -/
def shiftBilin (S : Spectrum ι) (κ : ℝ) : LinearMap.BilinForm ℝ (ι → ℝ) :=
  Matrix.toBilin' (Matrix.diagonal fun i => mu S i - κ)

theorem shiftBilin_apply (S : Spectrum ι) (κ : ℝ) (u v : ι → ℝ) :
    shiftBilin S κ u v = shiftForm S κ u v := by
  rw [shiftBilin, Matrix.toBilin'_apply']
  simp only [dotProduct, shiftForm, Matrix.mulVec_diagonal]
  exact sum_congr rfl fun i _ => by ring

theorem shiftForm_symm (S : Spectrum ι) (κ : ℝ) (u v : ι → ℝ) : shiftForm S κ u v = shiftForm S κ v u := by
  simp only [shiftForm]
  exact sum_congr rfl fun i _ => by ring

/-- **The Hodge index of the transfer form is rh-lean's Hodge hypothesis**, with the top state as the class: no
vector orthogonal to the top state has positive square. The transfer form's index and the lattice's are one
predicate, the top state (the photon) in the place of the ample class. -/
theorem hasIndex_iff_hodgeHyp (S : Spectrum ι) {κ : ℝ} (hκ : κ < 1) :
    HasIndex S κ ↔ HodgeHyp (shiftBilin S κ) (vac S) := by
  have hH : shiftForm S κ (vac S) (vac S) = 1 - κ := shiftForm_vac_vac S κ
  have hpos : 0 < 1 - κ := by linarith
  constructor
  · intro h D hD
    rw [shiftBilin_apply] at hD ⊢
    have h1 := h D
    rw [hH, shiftForm_symm S κ (vac S) D, hD] at h1
    by_contra hc
    nlinarith
  · intro h v
    have hsym : ∀ x y, shiftBilin S κ x y = shiftBilin S κ y x := fun x y => by
      rw [shiftBilin_apply, shiftBilin_apply, shiftForm_symm]
    have hHp : 0 < shiftBilin S κ (vac S) (vac S) := by rw [shiftBilin_apply, hH]; exact hpos
    have h1 := hodge_inequality hsym hHp h v
    rw [shiftBilin_apply, shiftBilin_apply, shiftBilin_apply] at h1
    rw [shiftForm_symm S κ (vac S) v]
    exact h1

/-- **An isometry into a Hodge lattice with the photon on the ample class gives the index**: a linear map of the
transfer form into a form with the Hodge hypothesis, preserving the form and sending the top state to the class, gives
the Hodge index of the transfer form, hence its gap (`HodgeIndex.hasIndex_iff_gap`). -/
theorem hasIndex_of_isometry (S : Spectrum ι) {κ : ℝ} (hκ : κ < 1) {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : LinearMap.BilinForm ℝ V) (H : V) (hB : HodgeHyp B H) (f : (ι → ℝ) →ₗ[ℝ] V)
    (hf : ∀ u v, B (f u) (f v) = shiftForm S κ u v) (hH : f (vac S) = H) : HasIndex S κ := by
  rw [hasIndex_iff_hodgeHyp S hκ]
  intro D hD
  rw [shiftBilin_apply, ← hf, hH] at hD
  rw [shiftBilin_apply, ← hf]
  exact hB (f D) hD

/-- **Over `ℝ` the isometry is the index, not more**: the index gives one (the transfer form into itself). -/
theorem hasIndex_iff_isometry (S : Spectrum ι) {κ : ℝ} (hκ : κ < 1) :
    HasIndex S κ ↔ ∃ (B : LinearMap.BilinForm ℝ (ι → ℝ)) (H : ι → ℝ) (f : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)),
      HodgeHyp B H ∧ (∀ u v, B (f u) (f v) = shiftForm S κ u v) ∧ f (vac S) = H := by
  constructor
  · intro h
    exact ⟨shiftBilin S κ, vac S, LinearMap.id, (hasIndex_iff_hodgeHyp S hκ).1 h,
      fun u v => shiftBilin_apply S κ u v, rfl⟩
  · rintro ⟨B, H, f, hB, hf, hH⟩
    exact hasIndex_of_isometry S hκ B H hB f hf hH

end spectrum

/-- `TriangleLattice.fromStar` as a linear map over `ℝ`. -/
def fromStarL : (Fin 10 → ℝ) →ₗ[ℝ] (Idx → ℝ) where
  toFun := TriangleLattice.fromStar
  map_add' v w := by
    funext i
    rcases i with i | j
    · fin_cases i <;> simp [TriangleLattice.fromStar] <;> ring
    · fin_cases j <;> simp [TriangleLattice.fromStar] <;> ring
  map_smul' c v := by
    funext i
    rcases i with i | j
    · fin_cases i <;> simp [TriangleLattice.fromStar] <;> ring
    · fin_cases j <;> simp [TriangleLattice.fromStar] <;> ring

/-- The form of the star of `(2, 3, 7)` as a bilinear form, carried from the Hodge model:
`−B(fromStar v, fromStar w)`. -/
def starBilin : LinearMap.BilinForm ℝ (Fin 10 → ℝ) := -(latB.compl₁₂ fromStarL fromStarL)

theorem starBilin_apply (v w : Fin 10 → ℝ) :
    starBilin v w = -latB (TriangleLattice.fromStar v) (TriangleLattice.fromStar w) := rfl

/-- On the diagonal it is the star's form `TriangleLattice.e10Form`. -/
theorem starBilin_self (v : Fin 10 → ℝ) : starBilin v v = TriangleLattice.e10Form v := by
  have h := TriangleLattice.e10_hodge (TriangleLattice.fromStar v)
  rw [TriangleLattice.toStar_fromStar] at h
  rw [starBilin_apply, h]

/-- **The `(2, 3, 7)` star has the Hodge index with the model's ample class**: minus its form (signature `(1, 9)`)
has no vector of positive square orthogonal to `toStar H` (`E8Hodge.lattice_hodgeHyp`, carried by `e10_hodge`). -/
theorem star7_hodgeHyp : HodgeHyp (-starBilin) (TriangleLattice.toStar Hcls) := by
  intro D hD
  have hD' : latB (TriangleLattice.fromStar D) Hcls = 0 := by
    have := hD
    simp only [LinearMap.neg_apply, starBilin_apply, neg_neg, TriangleLattice.fromStar_toStar] at this
    exact this
  have h := lattice_hodgeHyp (TriangleLattice.fromStar D) hD'
  simp only [LinearMap.neg_apply, starBilin_apply, neg_neg]
  exact h

/-- An isometry of the transfer form into minus the `(2, 3, 7)` star, the top state on the ample class, gives the
index. -/
theorem hasIndex_of_star7 {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Spectrum ι) {κ : ℝ} (hκ : κ < 1)
    (f : (ι → ℝ) →ₗ[ℝ] (Fin 10 → ℝ)) (hf : ∀ u v, -starBilin (f u) (f v) = shiftForm S κ u v)
    (hH : f (vac S) = TriangleLattice.toStar Hcls) : HasIndex S κ :=
  hasIndex_of_isometry S hκ (-starBilin) _ star7_hodgeHyp f (fun u v => by rw [LinearMap.neg_apply]; exact hf u v) hH

end YangMills.TriangleHodge

namespace YangMills

open YM YM.Spec
open MeasureTheory Filter
open YangMills.SliceGaussLaw YangMills.TraceConcentration
open BlockRoute TimeDefectRoute BlockPeriod ChessRoute HodgeIndex
open scoped Topology
open RH.Plans.E8Hodge TriangleHodge

/-- **At one lattice, the transfer spectra map isometrically into Hodge lattices with the photon on the ample class**:
for every family of finite spectra whose traces converge to the Wilson partition functions, eventually such an
isometry of the transfer form at `r`. -/
def SliceIsometry (G : YM.Gauge) (β : ℝ) (n : YM.Lattice.Side) (r : ℝ) : Prop :=
  ∀ (d : ℕ → ℕ) (S : ∀ j, Spectrum (Fin (d j))),
    (∀ N, 0 < N → Tendsto (fun j => (S j).Z N) atTop
      (𝓝 (periodZ (G := G) (n := n) YM.timeAxis β N).re)) →
    ∀ᶠ j in atTop, ∃ (m : ℕ) (B : LinearMap.BilinForm ℝ (Fin m → ℝ)) (H : Fin m → ℝ)
      (f : (Fin (d j) → ℝ) →ₗ[ℝ] (Fin m → ℝ)),
      HodgeHyp B H ∧ (∀ u v, B (f u) (f v) = shiftForm (S j) r u v) ∧ f (vac (S j)) = H

/-- It is the Hodge index at that lattice. -/
theorem sliceIsometry_iff_sliceHodge {G : YM.Gauge} {β : ℝ} {n : YM.Lattice.Side} {r : ℝ} (hr : r < 1) :
    SliceIsometry G β n r ↔ SliceHodge G β n r := by
  constructor
  · intro h d S hS
    exact (h d S hS).mono fun j ⟨m, B, H, f, hB, hf, hH⟩ => hasIndex_of_isometry (S j) hr B H hB f hf hH
  · intro h d S hS
    exact (h d S hS).mono fun j hj => ⟨d j, shiftBilin (S j) r, vac (S j), LinearMap.id,
      (hasIndex_iff_hodgeHyp (S j) hr).1 hj, fun u v => shiftBilin_apply (S j) r u v, rfl⟩

/-- **Along the family (open)**: a `Δ > 0` with such isometries at `exp(−Δ a_N)` at all large lattices. -/
def FamilyIsometry : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∀ C : YM.Family g.core, C.Makes →
    ∀ (o : YM.Extraction.Order) (S : YM.Table C.book), Final C o S → ∃ Δ : ℝ, 0 < Δ ∧
      ∀ᶠ x in o.fuse, SliceIsometry g.core (C.beta x.1 x.2) (C.side x.1 x.2) (Real.exp (-(Δ * C.S.a x.1)))

/-- **It is `FamilyHodge`**, so the input of line A on the spectra (`familyHodge_iff_sliceGapInput`). -/
theorem familyIsometry_iff_familyHodge : FamilyIsometry ↔ FamilyHodge := by
  have hlt : ∀ {G : YM.Gauge} (C : YM.Family G) (Δ : ℝ), 0 < Δ → ∀ N : ℕ,
      Real.exp (-(Δ * C.S.a N)) < 1 := fun C Δ hΔ N =>
    Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hΔ (C.S.a_pos N)))
  constructor
  · intro h g hg C hm o S F
    obtain ⟨Δ, hΔ, hev⟩ := h g hg C hm o S F
    exact ⟨Δ, hΔ, hev.mono fun x hx => (sliceIsometry_iff_sliceHodge (hlt C Δ hΔ x.1)).mp hx⟩
  · intro h g hg C hm o S F
    obtain ⟨Δ, hΔ, hev⟩ := h g hg C hm o S F
    exact ⟨Δ, hΔ, hev.mono fun x hx => (sliceIsometry_iff_sliceHodge (hlt C Δ hΔ x.1)).mpr hx⟩

/-- **The terminal from isometries into Hodge lattices with the photon on the ample class** and a vanishing time
defect at the torus's own period (`jointExistenceWithGap_of_hodge`). Both inputs are open. -/
theorem jointExistenceWithGap_of_isometry (h : FamilyIsometry) (hD : FamilyPeriodDefect) :
    JointExistenceWithGap :=
  jointExistenceWithGap_of_hodge (familyIsometry_iff_familyHodge.mp h) hD

end YangMills


namespace YangMills.TriangleHodge

/-! ## The stars of `(2, 3, n)` for every `n`

Tom, 2026-11-18: "Yes, all n". -/

open YangMills.TraceConcentration YangMills.TimeDefectRoute YangMills.HodgeIndex
open RH.Plans.E8Hodge YangMills.TriangleLattice

/-- A point of a star: the three arms (each read from its free end) and the centre. -/
abbrev Arms := (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) × ℝ

/-- The bilinear form of a path joined at its end to `z m`. -/
def pathBil (m : ℕ) (z w : ℕ → ℝ) : ℝ := ∑ i ∈ range m, (2 * z i * w i - z i * w (i + 1) - w i * z (i + 1))

/-- On the diagonal it is the path's form. -/
theorem pathBil_self (m : ℕ) (z : ℕ → ℝ) : pathBil m z z = pathForm m z := by
  simp only [pathBil, pathForm]
  exact sum_congr rfl fun i _ => by ring

theorem pathBil_symm (m : ℕ) (z w : ℕ → ℝ) : pathBil m z w = pathBil m w z := by
  simp only [pathBil]
  exact sum_congr rfl fun i _ => by ring

theorem pathBil_add_left (m : ℕ) (z z' w : ℕ → ℝ) : pathBil m (z + z') w = pathBil m z w + pathBil m z' w := by
  simp only [pathBil, Pi.add_apply, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem pathBil_smul_left (m : ℕ) (t : ℝ) (z w : ℕ → ℝ) : pathBil m (t • z) w = t * pathBil m z w := by
  simp only [pathBil, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun i _ => by ring

theorem arm_add (m : ℕ) (z z' : ℕ → ℝ) (c c' : ℝ) : arm m (z + z') (c + c') = arm m z c + arm m z' c' := by
  funext i
  simp only [arm, Pi.add_apply]
  split_ifs <;> rfl

theorem arm_smul (m : ℕ) (t : ℝ) (z : ℕ → ℝ) (c : ℝ) : arm m (t • z) (t * c) = t • arm m z c := by
  funext i
  simp only [arm, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> rfl

/-- The bilinear form of the star of `(2, 3, n)` on `Arms`: `2 c c'` and the three path forms, each arm ending at the
centre. -/
def starFun (n : ℕ) (x y : Arms) : ℝ :=
  2 * x.2.2.2 * y.2.2.2 + pathBil (2 - 1) (arm (2 - 1) x.1 x.2.2.2) (arm (2 - 1) y.1 y.2.2.2) +
    pathBil (3 - 1) (arm (3 - 1) x.2.1 x.2.2.2) (arm (3 - 1) y.2.1 y.2.2.2) +
    pathBil (n - 1) (arm (n - 1) x.2.2.1 x.2.2.2) (arm (n - 1) y.2.2.1 y.2.2.2)

theorem starFun_symm (n : ℕ) (x y : Arms) : starFun n x y = starFun n y x := by
  simp only [starFun, pathBil_symm (2 - 1) (arm _ x.1 _), pathBil_symm (3 - 1) (arm _ x.2.1 _),
    pathBil_symm (n - 1) (arm _ x.2.2.1 _)]
  ring

theorem starFun_add_left (n : ℕ) (x x' y : Arms) : starFun n (x + x') y = starFun n x y + starFun n x' y := by
  simp only [starFun, Prod.fst_add, Prod.snd_add, arm_add, pathBil_add_left]
  ring

theorem starFun_smul_left (n : ℕ) (t : ℝ) (x y : Arms) : starFun n (t • x) y = t * starFun n x y := by
  simp only [starFun, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, arm_smul, pathBil_smul_left]
  ring

theorem starFun_add_right (n : ℕ) (x y y' : Arms) : starFun n x (y + y') = starFun n x y + starFun n x y' := by
  rw [starFun_symm, starFun_add_left, starFun_symm n y, starFun_symm n y']

theorem starFun_smul_right (n : ℕ) (t : ℝ) (x y : Arms) : starFun n x (t • y) = t * starFun n x y := by
  rw [starFun_symm, starFun_smul_left, starFun_symm n y]

/-- **The bilinear form of the star of `(2, 3, n)`, for every `n`.** -/
def starBilN (n : ℕ) : LinearMap.BilinForm ℝ Arms :=
  LinearMap.mk₂ ℝ (starFun n) (starFun_add_left n) (fun t x y => by rw [starFun_smul_left, smul_eq_mul])
    (starFun_add_right n) (fun t x y => by rw [starFun_smul_right, smul_eq_mul])

theorem starBilN_apply (n : ℕ) (x y : Arms) : starBilN n x y = starFun n x y := rfl

/-- On the diagonal it is the star's form `TriangleLattice.starForm`. -/
theorem starBilN_self (n : ℕ) (x : Arms) : starBilN n x x = starForm 2 3 n x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  rw [starBilN_apply, starFun, starForm, pathBil_self, pathBil_self, pathBil_self]
  ring

theorem starBilN_symm (n : ℕ) (x y : Arms) : starBilN n x y = starBilN n y x := starFun_symm n x y

/-- With the centre at zero the star's form is the squares: nonnegative, for every `n`. -/
theorem starBilN_nonneg_of_centre {n : ℕ} (hn : 0 < n) (x : Arms) (hx : x.2.2.2 = 0) : 0 ≤ starBilN n x x := by
  rw [starBilN_self, star_23n hn, hx]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero, starSquares]
  have := pathSquares_nonneg (2 - 1) (arm (2 - 1) x.1 0)
  have := pathSquares_nonneg (3 - 1) (arm (3 - 1) x.2.1 0)
  have := pathSquares_nonneg (n - 1) (arm (n - 1) x.2.2.1 0)
  positivity

/-- **One negative direction gives the Hodge hypothesis.** A symmetric form nonnegative on the kernel of a linear
functional `γ`, and negative on `H`: minus it has the Hodge hypothesis with `H`. -/
theorem hodgeHyp_of_oneNeg {V : Type*} [AddCommGroup V] [Module ℝ V] (B : LinearMap.BilinForm ℝ V)
    (hsym : ∀ x y, B x y = B y x) (γ : V →ₗ[ℝ] ℝ) (hker : ∀ P, γ P = 0 → 0 ≤ B P P) (H : V) (hH : B H H < 0) :
    HodgeHyp (-B) H := by
  have hγH : γ H ≠ 0 := fun h0 => absurd (hker H h0) (not_le.mpr hH)
  intro D hD
  simp only [LinearMap.neg_apply, neg_eq_zero] at hD
  simp only [LinearMap.neg_apply, neg_nonpos]
  set t := γ D / γ H with ht
  set P := D - t • H with hP
  have hγP : γ P = 0 := by
    rw [hP, map_sub, map_smul, smul_eq_mul, ht, div_mul_cancel₀ _ hγH, sub_self]
  have hPP := hker P hγP
  have hPH : B P H = -(t * B H H) := by
    rw [hP, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hD]
    ring
  have hDdec : D = P + t • H := by rw [hP]; abel
  have expand : B D D = B P P + 2 * t * B P H + t ^ 2 * B H H := by
    rw [hDdec]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [hsym H P]
    ring
  rw [expand, hPH]
  nlinarith [sq_nonneg t]

/-- The centre of a point of a star, as a linear functional. -/
def centreL : Arms →ₗ[ℝ] ℝ where
  toFun x := x.2.2.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **Every class of negative square of a hyperbolic star is an ample class**: for `n > 6`, minus the star's form has
the Hodge hypothesis with any `H` of negative square. -/
theorem starN_hodgeHyp {n : ℕ} (hn : 6 < n) (H : Arms) (hH : starBilN n H H < 0) : HodgeHyp (-starBilN n) H :=
  hodgeHyp_of_oneNeg (starBilN n) (starBilN_symm n) centreL
    (fun P hP => starBilN_nonneg_of_centre (by omega) P hP) H hH

/-- The marks with centre `1`. -/
def marksN (n : ℕ) : Arms := (marks 1 1, marks 2 1, marks (n - 1) 1, 1)

theorem starBilN_marks {n : ℕ} (hn : 0 < n) : starBilN n (marksN n) (marksN n) = LadderGap.excess n / Real.pi := by
  rw [starBilN_self]
  have h := star_23n_marks hn 1
  rw [one_pow, mul_one] at h
  exact h

/-- **A star has a class of negative square exactly when its triangle is hyperbolic.** -/
theorem starN_neg_iff {n : ℕ} (hn : 0 < n) : (∃ H : Arms, starBilN n H H < 0) ↔ 6 < n := by
  constructor
  · rintro ⟨H, hH⟩
    by_contra h6
    have he : 0 ≤ LadderGap.excess n := by
      rcases Nat.lt_or_ge n 6 with h | h
      · exact ((LadderGap.excess_pos_iff hn).2 h).le
      · exact ((LadderGap.excess_eq_zero_iff hn).2 (by omega)).ge
    have hc : 0 ≤ LadderGap.excess n / Real.pi := div_nonneg he Real.pi_pos.le
    rw [starBilN_self, star_23n hn, starSquares] at hH
    have := pathSquares_nonneg (2 - 1) (arm (2 - 1) H.1 H.2.2.2)
    have := pathSquares_nonneg (3 - 1) (arm (3 - 1) H.2.1 H.2.2.2)
    have := pathSquares_nonneg (n - 1) (arm (n - 1) H.2.2.1 H.2.2.2)
    nlinarith [sq_nonneg H.2.2.2, mul_nonneg hc (sq_nonneg H.2.2.2)]
  · intro h
    refine ⟨marksN n, ?_⟩
    rw [starBilN_marks hn]
    exact div_neg_of_neg_of_pos ((LadderGap.excess_neg_iff hn).2 h) Real.pi_pos

/-- **The transfer form maps into a hyperbolic star with the photon on a class of negative square: the index.** -/
theorem hasIndex_of_starN {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Spectrum ι) {κ : ℝ} (hκ : κ < 1)
    {n : ℕ} (hn : 6 < n) (f : (ι → ℝ) →ₗ[ℝ] Arms) (H : Arms) (hH : starBilN n H H < 0)
    (hf : ∀ u v, -starBilN n (f u) (f v) = shiftForm S κ u v) (hv : f (vac S) = H) : HasIndex S κ :=
  hasIndex_of_isometry S hκ (-starBilN n) H (starN_hodgeHyp hn H hH) f
    (fun u v => by rw [LinearMap.neg_apply]; exact hf u v) hv

end YangMills.TriangleHodge

namespace YangMills

open YM YM.Spec
open MeasureTheory Filter
open YangMills.SliceGaussLaw YangMills.TraceConcentration
open BlockRoute TimeDefectRoute BlockPeriod ChessRoute HodgeIndex
open scoped Topology
open TriangleHodge

/-- **At one lattice, the transfer spectra map isometrically into hyperbolic stars**: for every family of finite
spectra whose traces converge to the Wilson partition functions, eventually a rung `m > 6` and an isometry of the
transfer form at `r` into minus the star of `(2, 3, m)`, the top state on a class of negative square. -/
def SliceStarIsometry (G : YM.Gauge) (β : ℝ) (n : YM.Lattice.Side) (r : ℝ) : Prop :=
  ∀ (d : ℕ → ℕ) (S : ∀ j, Spectrum (Fin (d j))),
    (∀ N, 0 < N → Tendsto (fun j => (S j).Z N) atTop
      (𝓝 (periodZ (G := G) (n := n) YM.timeAxis β N).re)) →
    ∀ᶠ j in atTop, ∃ (m : ℕ) (H : Arms) (f : (Fin (d j) → ℝ) →ₗ[ℝ] Arms),
      6 < m ∧ starBilN m H H < 0 ∧ (∀ u v, -starBilN m (f u) (f v) = shiftForm (S j) r u v) ∧ f (vac (S j)) = H

/-- It gives the Hodge index at that lattice. -/
theorem sliceHodge_of_sliceStarIsometry {G : YM.Gauge} {β : ℝ} {n : YM.Lattice.Side} {r : ℝ} (hr : r < 1)
    (h : SliceStarIsometry G β n r) : SliceHodge G β n r := by
  intro d S hS
  exact (h d S hS).mono fun j ⟨m, H, f, hm, hH, hf, hv⟩ => hasIndex_of_starN (S j) hr hm f H hH hf hv

/-- **Along the family (open)**: a `Δ > 0` with such isometries at `exp(−Δ a_N)` at all large lattices. -/
def FamilyStarIsometry : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∀ C : YM.Family g.core, C.Makes →
    ∀ (o : YM.Extraction.Order) (S : YM.Table C.book), Final C o S → ∃ Δ : ℝ, 0 < Δ ∧
      ∀ᶠ x in o.fuse, SliceStarIsometry g.core (C.beta x.1 x.2) (C.side x.1 x.2) (Real.exp (-(Δ * C.S.a x.1)))

/-- It gives `FamilyHodge`. -/
theorem familyHodge_of_familyStarIsometry (h : FamilyStarIsometry) : FamilyHodge := by
  have hlt : ∀ {G : YM.Gauge} (C : YM.Family G) (Δ : ℝ), 0 < Δ → ∀ N : ℕ,
      Real.exp (-(Δ * C.S.a N)) < 1 := fun C Δ hΔ N =>
    Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hΔ (C.S.a_pos N)))
  intro g hg C hm o S F
  obtain ⟨Δ, hΔ, hev⟩ := h g hg C hm o S F
  exact ⟨Δ, hΔ, hev.mono fun x hx => sliceHodge_of_sliceStarIsometry (hlt C Δ hΔ x.1) hx⟩

/-- **The terminal from isometries of the transfer spectra into the hyperbolic stars**, the photon on a class of
negative square, and a vanishing time defect at the torus's own period. Both inputs are open. -/
theorem jointExistenceWithGap_of_starIsometry (h : FamilyStarIsometry) (hD : FamilyPeriodDefect) :
    JointExistenceWithGap :=
  jointExistenceWithGap_of_hodge (familyHodge_of_familyStarIsometry h) hD

end YangMills
