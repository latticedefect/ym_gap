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
* **The converse** (Tom: "Yes, prove it"). `eArm`, **`starBilN_eArm`** (the vertices of the long arm pair as the
  Cartan matrix of a path), **`starBilN_marks_eArm`** (the marks are harmonic along the long arm: they pair to zero with
  each of its vertices). **`starIsometry_of_hasIndex`**: the index gives an isometry into the star of `(2, 3, 2N + 7)`,
  `N` the number of states: the top state to `t ·` marks, the others to multiples of the even vertices of the long arm,
  `t = √((1 − κ)/(−excess/π))` and `√((κ − μᵢ)/2)` (the gap makes `κ − μᵢ ≥ 0`). **`hasIndex_iff_starIsometry`**,
  `sliceStarIsometry_iff_sliceHodge`, **`familyStarIsometry_iff_familyHodge`**: the star door is exactly the index.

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
`starN_hodgeHyp`, `jointExistenceWithGap_of_starIsometry`). The converse holds (`starIsometry_of_hasIndex`): `FamilyStarIsometry` is
`FamilyHodge` (`familyStarIsometry_iff_familyHodge`), so the star door, like the general one, restates line A's
input, now with an explicit target of every size. Nothing here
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


namespace YangMills.TriangleHodge

/-! ## The converse: the index gives an isometry into a large star

Tom, 2026-11-18: "Yes, prove it". -/

open YangMills.TraceConcentration YangMills.TimeDefectRoute YangMills.HodgeIndex
open RH.Plans.E8Hodge YangMills.TriangleLattice

/-- The unit vector at the vertex `v` of the long arm (counted from its free end). -/
def eArm (v : ℕ) : Arms := (0, 0, fun k => if k = v then 1 else 0, 0)

theorem pathBil_zero_right (m : ℕ) (z : ℕ → ℝ) : pathBil m z 0 = 0 := by simp [pathBil]

theorem arm_zero (m : ℕ) : arm m (0 : ℕ → ℝ) 0 = 0 := by
  funext i
  simp [arm]

theorem arm_single {m v : ℕ} (hv : v < m) :
    arm m (fun k => if k = v then (1 : ℝ) else 0) 0 = fun k => if k = v then 1 else 0 := by
  funext i
  simp only [arm]
  split_ifs with h1 h2 <;> first | rfl | omega

theorem sum_single_left (M v : ℕ) (hv : v < M) (g : ℕ → ℝ) :
    ∑ i ∈ range M, (if i = v then (1 : ℝ) else 0) * g i = g v := by
  simp [ite_mul, Finset.sum_ite_eq', mem_range, hv]

theorem sum_single_succ (M v : ℕ) (hv : v < M) (g : ℕ → ℝ) :
    ∑ i ∈ range M, g i * (if i + 1 = v then (1 : ℝ) else 0) = if v = 0 then 0 else g (v - 1) := by
  rcases v with _ | w
  · simp
  · have hw : w < M := by omega
    simp [mul_ite, Finset.sum_ite_eq', mem_range, hw]

/-- The arm vertices pair as the Cartan matrix of a path. -/
theorem starBilN_eArm {m v w : ℕ} (hv : v < m - 1) (hw : w < m - 1) :
    starBilN m (eArm v) (eArm w) =
      2 * (if v = w then 1 else 0) - (if v + 1 = w then 1 else 0) - (if w + 1 = v then 1 else 0) := by
  rw [starBilN_apply, starFun]
  simp only [eArm, arm_zero, pathBil_zero_right, arm_single hv, arm_single hw, mul_zero, zero_add, add_zero]
  simp only [pathBil, Finset.sum_sub_distrib]
  have e1 : ∑ i ∈ range (m - 1), 2 * (if i = v then (1 : ℝ) else 0) * (if i = w then 1 else 0) =
      2 * (if v = w then 1 else 0) := by
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [sum_single_left _ _ hv]
  have e2 : ∑ i ∈ range (m - 1), (if i = v then (1 : ℝ) else 0) * (if i + 1 = w then 1 else 0) =
      if v + 1 = w then 1 else 0 := by
    rw [sum_single_left _ _ hv]
  have e3 : ∑ i ∈ range (m - 1), (if i = w then (1 : ℝ) else 0) * (if i + 1 = v then 1 else 0) =
      if w + 1 = v then 1 else 0 := by
    rw [sum_single_left _ _ hw]
  rw [e1, e2, e3]

/-- The marks of the long arm with centre `1`: `(i + 1)/m` at the vertex `i`, the centre included. -/
theorem armMarks_val {m : ℕ} (hm : 0 < m) {i : ℕ} (hi : i ≤ m - 1) :
    arm (m - 1) (marks (m - 1) 1) 1 i = (i + 1 : ℝ) / m := by
  have hc : ((m - 1 : ℕ) : ℝ) + 1 = m := by rw [Nat.cast_sub hm]; simp
  have hm' : (m : ℝ) ≠ 0 := by positivity
  simp only [arm, marks]
  split_ifs with h
  · rw [hc, mul_one]
  · have : i = m - 1 := by omega
    subst this
    rw [Nat.cast_sub hm]
    field_simp
    ring

/-- **The marks are harmonic along the long arm**: they pair to zero with every vertex of it. -/
theorem starBilN_marks_eArm {m v : ℕ} (hm : 0 < m) (hv : v < m - 1) : starBilN m (marksN m) (eArm v) = 0 := by
  rw [starBilN_apply, starFun]
  simp only [eArm, marksN, arm_zero, pathBil_zero_right, arm_single hv, mul_zero, zero_add, add_zero]
  simp only [pathBil, Finset.sum_sub_distrib]
  have e1 : ∑ i ∈ range (m - 1), 2 * arm (m - 1) (marks (m - 1) 1) 1 i * (if i = v then (1 : ℝ) else 0) =
      2 * arm (m - 1) (marks (m - 1) 1) 1 v := by
    have := sum_single_left (m - 1) v hv (fun i => 2 * arm (m - 1) (marks (m - 1) 1) 1 i)
    rw [← this]
    exact sum_congr rfl fun i _ => by ring
  have e2 := sum_single_succ (m - 1) v hv (fun i => arm (m - 1) (marks (m - 1) 1) 1 i)
  have e3 : ∑ i ∈ range (m - 1), (if i = v then (1 : ℝ) else 0) * arm (m - 1) (marks (m - 1) 1) 1 (i + 1) =
      arm (m - 1) (marks (m - 1) 1) 1 (v + 1) := sum_single_left (m - 1) v hv _
  rw [e1, e2, e3, armMarks_val hm (by omega : v ≤ m - 1), armMarks_val hm (by omega : v + 1 ≤ m - 1)]
  have hm' : (m : ℝ) ≠ 0 := by positivity
  split_ifs with h0
  · subst h0; field_simp; ring
  · rw [armMarks_val hm (by omega : v - 1 ≤ m - 1), Nat.cast_sub (by omega : 1 ≤ v)]
    field_simp
    push_cast
    ring

section converse

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem mu_top (S : Spectrum ι) : mu S S.top = 1 := div_self S.top_pos.ne'

/-- **The converse: the index gives an isometry into a large star.** The top state goes to a multiple of the marks, the
other states to multiples of the vertices `0, 2, 4, …` of the long arm of the star of `(2, 3, 2N + 7)`, `N` the number of
states: the marks pair to zero with the arm, the even vertices with each other. -/
theorem starIsometry_of_hasIndex (S : Spectrum ι) {κ : ℝ} (hκ : κ < 1) (h : HasIndex S κ) :
    ∃ (m : ℕ) (H : Arms) (f : (ι → ℝ) →ₗ[ℝ] Arms), 6 < m ∧ starBilN m H H < 0 ∧
      (∀ u v, -starBilN m (f u) (f v) = shiftForm S κ u v) ∧ f (vac S) = H := by
  have hgap := (hasIndex_iff_gap S hκ).1 h
  let e := Fintype.equivFin ι
  let m := 2 * Fintype.card ι + 7
  have hm6 : 6 < m := by omega
  have hm0 : 0 < m := by omega
  let vI : ι → ℕ := fun i => 2 * (e i).val
  have hvI : ∀ i, vI i < m - 1 := fun i => by
    have := (e i).isLt
    simp only [vI, m]
    omega
  have hinj : ∀ i j, vI i = vI j → i = j := fun i j hij =>
    e.injective (Fin.ext (by simp only [vI] at hij; omega))
  have hadj : ∀ i j, vI i + 1 ≠ vI j := fun i j hij => by simp only [vI] at hij; omega
  have hexneg : LadderGap.excess m / Real.pi < 0 :=
    div_neg_of_neg_of_pos ((LadderGap.excess_neg_iff hm0).2 hm6) Real.pi_pos
  let t := Real.sqrt ((1 - κ) / (-(LadderGap.excess m / Real.pi)))
  have ht2 : t * t = (1 - κ) / (-(LadderGap.excess m / Real.pi)) :=
    Real.mul_self_sqrt (div_nonneg (by linarith) (by linarith))
  let s : ι → ℝ := fun i => Real.sqrt ((κ - mu S i) / 2)
  have hs2 : ∀ i, i ≠ S.top → s i * s i = (κ - mu S i) / 2 := fun i hi =>
    Real.mul_self_sqrt (div_nonneg (by linarith [hgap i hi]) (by norm_num))
  have hex0 : LadderGap.excess m / Real.pi ≠ 0 := hexneg.ne
  have htop : t * (t * (LadderGap.excess m / Real.pi)) = κ - 1 := by
    rw [← mul_assoc, ht2, div_mul_eq_mul_div, div_eq_iff (neg_ne_zero.mpr hex0)]
    ring
  let w : ι → Arms := fun i => if i = S.top then t • marksN m else s i • eArm (vI i)
  have hw : ∀ i j, starBilN m (w i) (w j) = if i = j then κ - mu S i else 0 := by
    intro i j
    by_cases hi : i = S.top <;> by_cases hj : j = S.top
    · subst hi
      subst hj
      simp only [w, if_true, map_smul, LinearMap.smul_apply, smul_eq_mul, starBilN_marks hm0, mu_top]
      exact htop
    · subst hi
      have hne : (S.top = j) = False := by simp [Ne.symm hj]
      simp only [w, if_true, if_neg hj, map_smul, LinearMap.smul_apply, smul_eq_mul,
        starBilN_marks_eArm hm0 (hvI j), mul_zero, hne, if_false]
    · subst hj
      have hne : (i = S.top) = False := by simp [hi]
      simp only [w, if_neg hi, if_true, map_smul, LinearMap.smul_apply, smul_eq_mul, hne, if_false]
      rw [starBilN_symm, starBilN_marks_eArm hm0 (hvI i), mul_zero, mul_zero]
    · simp only [w, if_neg hi, if_neg hj, map_smul, LinearMap.smul_apply, smul_eq_mul,
        starBilN_eArm (hvI i) (hvI j), if_neg (hadj i j), if_neg (hadj j i)]
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl, if_pos rfl, ← mul_assoc, hs2 i hi]
        ring
      · rw [if_neg (fun h => hij (hinj i j h)), if_neg hij]
        ring
  let f : (ι → ℝ) →ₗ[ℝ] Arms :=
    { toFun := fun u => ∑ i, u i • w i
      map_add' := fun u u' => by simp only [Pi.add_apply, add_smul, sum_add_distrib]
      map_smul' := fun c u => by simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  refine ⟨m, t • marksN m, f, hm6, ?_, ?_, ?_⟩
  · simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, starBilN_marks hm0]
    rw [htop]
    linarith
  · intro u v
    show -starBilN m (∑ i, u i • w i) (∑ j, v j • w j) = shiftForm S κ u v
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hw, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp only [shiftForm, ← Finset.sum_neg_distrib]
    exact sum_congr rfl fun i _ => by ring
  · show ∑ i, vac S i • w i = t • marksN m
    simp only [vac, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true, w]

/-- **The star door is the index**: an isometry into a hyperbolic star, the top state on a class of negative square,
exists exactly when the transfer form has its Hodge index. -/
theorem hasIndex_iff_starIsometry (S : Spectrum ι) {κ : ℝ} (hκ : κ < 1) :
    HasIndex S κ ↔ ∃ (m : ℕ) (H : Arms) (f : (ι → ℝ) →ₗ[ℝ] Arms), 6 < m ∧ starBilN m H H < 0 ∧
      (∀ u v, -starBilN m (f u) (f v) = shiftForm S κ u v) ∧ f (vac S) = H :=
  ⟨starIsometry_of_hasIndex S hκ, fun ⟨_, H, f, hm, hH, hf, hv⟩ => hasIndex_of_starN S hκ hm f H hH hf hv⟩

end converse

end YangMills.TriangleHodge

namespace YangMills

open YM YM.Spec
open MeasureTheory Filter
open YangMills.SliceGaussLaw YangMills.TraceConcentration
open BlockRoute TimeDefectRoute BlockPeriod ChessRoute HodgeIndex
open scoped Topology
open TriangleHodge

theorem sliceStarIsometry_iff_sliceHodge {G : YM.Gauge} {β : ℝ} {n : YM.Lattice.Side} {r : ℝ} (hr : r < 1) :
    SliceStarIsometry G β n r ↔ SliceHodge G β n r :=
  ⟨sliceHodge_of_sliceStarIsometry hr, fun h d S hS =>
    (h d S hS).mono fun j hj => starIsometry_of_hasIndex (S j) hr hj⟩

theorem familyStarIsometry_iff_familyHodge : FamilyStarIsometry ↔ FamilyHodge := by
  have hlt : ∀ {G : YM.Gauge} (C : YM.Family G) (Δ : ℝ), 0 < Δ → ∀ N : ℕ,
      Real.exp (-(Δ * C.S.a N)) < 1 := fun C Δ hΔ N =>
    Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hΔ (C.S.a_pos N)))
  refine ⟨familyHodge_of_familyStarIsometry, fun h g hg C hm o S F => ?_⟩
  obtain ⟨Δ, hΔ, hev⟩ := h g hg C hm o S F
  exact ⟨Δ, hΔ, hev.mono fun x hx => (sliceStarIsometry_iff_sliceHodge (hlt C Δ hΔ x.1)).mpr hx⟩

end YangMills
