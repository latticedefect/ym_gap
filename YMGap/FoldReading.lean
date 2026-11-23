import YMGap.ProofPath
import YMGap.FoldTrajectory

/-!
# The fold reading is exactly the gap of the spectra (2026-11-23)

Tom, 2026-11-23: "the compression is the fold wick rotation can you tie it in the proof we've done all this".

`ProofPath.familySliceVelocity_of_readsBoost` proves one direction: their transfer reading the `E₈` squeeze
(`SliceReadsBoost`: every (vacuum, excited) pair boosted per step at least as far as an `E₈` point raised `k` levels,
`k` linear in the physical time) gives the velocity floor `tanh(Δ a/2)` along the family. Here is the other:
**`readsBoost_of_familySliceVelocity`**, a velocity floor gives the reading, with the unit icosian (touch `0`) raised
`k ≈ Δ a N/(4 log φ)` levels. So `SliceReadsBoost` is the velocity floor (`readsBoost_iff`), which is the gap of the spectra
(`SurfaceGravity.familySliceGap_iff_velocity`), which the fold down their trajectory gives (`FoldTrajectory`):
**`readsBoost_of_foldTrajectory`**.

This module imports `ProofPath`, which has `sorry`s, so like `ProofPath` it is outside the default target. Nothing here
uses a `sorry`.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.FoldReading

open YangMills.E8Block YangMills.SurfaceGravity YangMills.CubeSkeleton YangMills.ProofPath
open Filter
open scoped goldenRatio

/-- The unit icosian `1`: both squared lengths are `1`, its touch is `0`. -/
def icoUnit : Ico := ⟨1, 0, 0, 0, 0, 0, 0, 0⟩

lemma icoUnit_ne_zero : icoUnit ≠ icoZero := by
  intro h
  have := congrArg Ico.a0 h
  simp [icoUnit, icoZero] at this

lemma icoUnit_perp_eq_par : Ico.perp icoUnit = Ico.par icoUnit := by
  simp [icoUnit, Ico.par, Ico.perp, Ico.A, Ico.B]

lemma touchE_icoUnit : touchE icoUnit = 0 := by
  unfold touchE
  rw [icoUnit_perp_eq_par, div_self (par_pos icoUnit icoUnit_ne_zero).ne', Real.log_one, zero_div]

/-- **The velocity floor gives the fold reading back.** With `familySliceVelocity_of_readsBoost`, the reading of the
`E₈` squeeze is exactly the velocity floor, the gap of the spectra. -/
theorem readsBoost_of_familySliceVelocity {g : GaugeGroup} {C : YM.Family g.core} {o : YM.Extraction.Order}
    {Δ : ℝ} (hΔ : 0 < Δ) (h : FamilySliceVelocity C o Δ) : SliceReadsBoost C o := by
  have hlog : 0 < Real.log φ := Real.log_pos Real.one_lt_goldenRatio
  set c := Δ / (4 * Real.log φ) with hc
  have hc0 : 0 < c := by positivity
  refine ⟨c, icoUnit, hc0, icoUnit_ne_zero, icoUnit_perp_eq_par.le, ?_⟩
  filter_upwards [h] with x hx
  set a := C.S.a x.1 with ha
  have ha0 : 0 < a := by
    rw [ha]; unfold YM.Schedule.a
    exact inv_pos.mpr (by exact_mod_cast (C.S.denominator x.1).pos)
  set N : ℕ := ⌈8 * Real.log φ / (Δ * a)⌉₊ + 1 with hN
  have hN0 : 0 < N := Nat.succ_pos _
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hNge : 8 * Real.log φ / (Δ * a) ≤ N := by
    have := Nat.le_ceil (8 * Real.log φ / (Δ * a))
    have h1 : ((⌈8 * Real.log φ / (Δ * a)⌉₊ : ℕ) : ℝ) ≤ N := by rw [hN]; push_cast; linarith
    linarith
  set k : ℕ := ⌈c * a * N / 2⌉₊ with hk
  have hk1 : c * a * N / 2 ≤ k := Nat.le_ceil _
  have hk2 : (k : ℝ) < c * a * N / 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  refine ⟨N, hN0, k, by linarith, ?_⟩
  refine sliceVelocity_mono hx (tanh_mono ?_)
  rw [touchE_iterate icoUnit (par_pos icoUnit icoUnit_ne_zero) (perp_pos icoUnit icoUnit_ne_zero) k, touchE_icoUnit,
    zero_add, div_le_iff₀ hNr]
  -- `2k log φ ≤ (c a N + 2) log φ = Δ a N/4 + 2 log φ ≤ Δ a N/2`
  have h8 : 8 * Real.log φ ≤ Δ * a * N := by
    have hΔa : 0 < Δ * a := mul_pos hΔ ha0
    have := (div_le_iff₀ hΔa).mp hNge
    linarith
  have hca : c * Real.log φ = Δ / 4 := by rw [hc]; field_simp
  have h2k : 2 * (k : ℝ) * Real.log φ ≤ (c * a * N + 2) * Real.log φ := by
    have : 2 * (k : ℝ) ≤ c * a * N + 2 := by linarith
    exact mul_le_mul_of_nonneg_right this hlog.le
  have e : (c * a * N + 2) * Real.log φ = Δ * a * N / 4 + 2 * Real.log φ := by
    have : (c * a * N) * Real.log φ = (c * Real.log φ) * (a * N) := by ring
    rw [add_mul, this, hca]; ring
  nlinarith

/-- **The fold reading is exactly the velocity floor.** -/
theorem readsBoost_iff {g : GaugeGroup} (C : YM.Family g.core) (o : YM.Extraction.Order) :
    SliceReadsBoost C o ↔ ∃ Δ : ℝ, 0 < Δ ∧ FamilySliceVelocity C o Δ :=
  ⟨familySliceVelocity_of_readsBoost, fun ⟨_, hΔ, h⟩ => readsBoost_of_familySliceVelocity hΔ h⟩

/-- **Compression as the fold down their trajectory gives the `E₈` reading** at every family of penalty one. -/
theorem readsBoost_of_foldTrajectory {g : GaugeGroup} (hR : FoldTrajectory.RatioCompressionAt g)
    (hB : FoldTrajectory.RatioBaseAt g) (C : YM.Family g.core) (hm : C.Makes)
    (hpen : C.path.levels.clock.kernel.penalty = 1) (o : YM.Extraction.Order) (S : YM.Table C.book)
    (F : YM.Spec.Final C o S) : SliceReadsBoost C o := by
  obtain ⟨Δ, hΔ, hgap⟩ := FoldTrajectory.sliceGapAt_of_foldTrajectory hR hB C hm hpen o S F
  exact readsBoost_of_familySliceVelocity hΔ ((familySliceGap_iff_velocity C o Δ).mp hgap)

end YangMills.FoldReading
