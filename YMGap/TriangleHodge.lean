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

## What this settles and what it does not

Settled: the Hodge index of the transfer form (line A's input, routes R2 and R4 of PLAN.md) and the Hodge index of
rh-lean's model, which is the lattice of the `(2, 3, 7)` triangle, are one statement, `HodgeHyp`, with the top state
of the transfer step in the place of the ample class; an isometry of the transfer spectra into Hodge lattices with the
photon on the ample class is a door to the terminal.

Not settled. `FamilyIsometry` is `FamilyHodge` (`familyIsometry_iff_familyHodge`), and it is open. Over `ℝ` an isometry
exists exactly when the index holds (`hasIndex_iff_isometry`), so this door restates the input; content could only
come from an isometry built from the gauge theory, for example an integral one into a lattice. Minus the `(2, 3, 7)`
star has one positive and nine negative directions, so it can receive transfer forms with at most nine negative
directions; the spectra of a family grow, so the stars of `(2, 3, n)` for large `n` (signature `(n + 2, 1)`,
`TriangleLattice.star_lorentzian`) would be the targets, and their bilinear forms are not written here. Nothing here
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
