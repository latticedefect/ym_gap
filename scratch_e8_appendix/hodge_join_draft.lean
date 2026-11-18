import YMGap.HodgeIndex
import YMGap.TriangleLattice

/-! Draft (2026-11-18): the Hodge index of the transfer form and the Hodge index of the `(2, 3, 7)` star. -/

open Finset Matrix

noncomputable section

namespace YangMills.TriangleHodge

open YangMills.TraceConcentration YangMills.TimeDefectRoute YangMills.HodgeIndex
open RH.Plans.E8Hodge

section spectrum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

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

theorem hasIndex_of_isometry (S : Spectrum ι) {κ : ℝ} (hκ : κ < 1) {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : LinearMap.BilinForm ℝ V) (H : V) (hB : HodgeHyp B H) (f : (ι → ℝ) →ₗ[ℝ] V)
    (hf : ∀ u v, B (f u) (f v) = shiftForm S κ u v) (hH : f (vac S) = H) : HasIndex S κ := by
  rw [hasIndex_iff_hodgeHyp S hκ]
  intro D hD
  rw [shiftBilin_apply, ← hf, hH] at hD
  rw [shiftBilin_apply, ← hf]
  exact hB (f D) hD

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

def starBilin : LinearMap.BilinForm ℝ (Fin 10 → ℝ) := -(latB.compl₁₂ fromStarL fromStarL)

theorem starBilin_apply (v w : Fin 10 → ℝ) :
    starBilin v w = -latB (TriangleLattice.fromStar v) (TriangleLattice.fromStar w) := rfl

theorem starBilin_self (v : Fin 10 → ℝ) : starBilin v v = TriangleLattice.e10Form v := by
  have h := TriangleLattice.e10_hodge (TriangleLattice.fromStar v)
  rw [TriangleLattice.toStar_fromStar] at h
  rw [starBilin_apply, h]

theorem star7_hodgeHyp : HodgeHyp (-starBilin) (TriangleLattice.toStar Hcls) := by
  intro D hD
  have hD' : latB (TriangleLattice.fromStar D) Hcls = 0 := by
    have := hD
    simp only [LinearMap.neg_apply, starBilin_apply, neg_neg, TriangleLattice.fromStar_toStar] at this
    exact this
  have h := lattice_hodgeHyp (TriangleLattice.fromStar D) hD'
  simp only [LinearMap.neg_apply, starBilin_apply, neg_neg]
  exact h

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

def SliceIsometry (G : YM.Gauge) (β : ℝ) (n : YM.Lattice.Side) (r : ℝ) : Prop :=
  ∀ (d : ℕ → ℕ) (S : ∀ j, Spectrum (Fin (d j))),
    (∀ N, 0 < N → Tendsto (fun j => (S j).Z N) atTop
      (𝓝 (periodZ (G := G) (n := n) YM.timeAxis β N).re)) →
    ∀ᶠ j in atTop, ∃ (m : ℕ) (B : LinearMap.BilinForm ℝ (Fin m → ℝ)) (H : Fin m → ℝ)
      (f : (Fin (d j) → ℝ) →ₗ[ℝ] (Fin m → ℝ)),
      HodgeHyp B H ∧ (∀ u v, B (f u) (f v) = shiftForm (S j) r u v) ∧ f (vac (S j)) = H

theorem sliceIsometry_iff_sliceHodge {G : YM.Gauge} {β : ℝ} {n : YM.Lattice.Side} {r : ℝ} (hr : r < 1) :
    SliceIsometry G β n r ↔ SliceHodge G β n r := by
  constructor
  · intro h d S hS
    exact (h d S hS).mono fun j ⟨m, B, H, f, hB, hf, hH⟩ => hasIndex_of_isometry (S j) hr B H hB f hf hH
  · intro h d S hS
    exact (h d S hS).mono fun j hj => ⟨d j, shiftBilin (S j) r, vac (S j), LinearMap.id,
      (hasIndex_iff_hodgeHyp (S j) hr).1 hj, fun u v => shiftBilin_apply (S j) r u v, rfl⟩

def FamilyIsometry : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∀ C : YM.Family g.core, C.Makes →
    ∀ (o : YM.Extraction.Order) (S : YM.Table C.book), Final C o S → ∃ Δ : ℝ, 0 < Δ ∧
      ∀ᶠ x in o.fuse, SliceIsometry g.core (C.beta x.1 x.2) (C.side x.1 x.2) (Real.exp (-(Δ * C.S.a x.1)))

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

theorem jointExistenceWithGap_of_isometry (h : FamilyIsometry) (hD : FamilyPeriodDefect) :
    JointExistenceWithGap :=
  jointExistenceWithGap_of_hodge (familyIsometry_iff_familyHodge.mp h) hD

end YangMills
