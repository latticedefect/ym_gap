import YMGap.StrongSlice
import YMGap.FoldTrajectory

/-!
# The compression door in ratio form, with the strong slice gap as its base (2026-11-23)

Tom, 2026-11-23: "is everything wired or sitting fuckign scratch"; on the two proved results no door used, "Build the
doors".

`StrongSlice.sliceRatio_strong` (the gap of the transfer spectra at every coupling `β ≤ b₁`, `18 tanh b₁ < 1`, uniformly
in the side) had no door. Here it is the base of R10 (`CompressionDoor`) in the form of the ratio instead of the
defect:

* **`RatioBlockAt g q R`** (open): one block by `q`, from the lattice of side `q n` at the coupling `β` to the lattice
  of side `n` at the coupling `R β`, divides the pair rapidity by at most `q`: a ratio `e^{−δ}` of the coarse spectra
  gives the ratio `e^{−δ/q}` of the fine ones. It is `FoldTrajectory.RatioCompressionAt` for blocks of one size at
  every coupling, and `CompressionDoor.CompressionCorrAt` with the ratio in place of the defect.
* **`ratioBlock_iterate`**: `j` blocks give `e^{−δ/qʲ}` at side `qʲ n` from `e^{−δ}` at side `n` and coupling `Rʲ β`.
* **`sliceGapAt_of_ratioBlock`**: with R10's descent as it stands (`CompressionDoor.DescentQAt`: the side is `qʲ m`,
  the `j` blocks bring the coupling to at most `b₁`, `m ≥ c · period`), the strong base gives the ratio `e^{−r}` at the
  coarse side `m`, the blocks carry it back to `e^{−r/qʲ}` at the family's own coupling and side, and `c · period ≤ m`
  with `a · side = period` makes it at most `e^{−r c a}`: the gap of the spectra along every family
  (`DoorWiring.SliceGapAt`), with `Δ = r c`.
* Doors: **`jointExistenceWithGapConnected_of_ratioCompression_defect`** (with S5 from their trajectory,
  `TrajectoryDoor.FamilyTrajectoryLocal`) and **`jointExistenceWithGapConnected_of_ratioCompression_half`** (with the
  half-period bound, `HalfPeriodDoor.FamilyHalfTrajectory`).

What it asks. `RatioBlockAt` is the step of the renormalisation group in the form of the spectra: one block must not
shrink the gap in physical units. The descent is R10's, asymptotic freedom run toward the coarse lattices. Neither is
proved here; the base is.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.RatioCompressionDoor

open Filter
open YM YM.Lattice YangMills.TimeDefectRoute YangMills.ConnectedStart

variable {g : GaugeGroup}

/-- **One block in the form of the spectra (open).** From side `q n` at coupling `β` to side `n` at coupling `R β`,
the pair rapidity is divided by at most `q`. -/
def RatioBlockAt (g : GaugeGroup) (q : ℕ+) (R : ℝ → ℝ) : Prop :=
  ∀ β : ℝ, 0 ≤ β → 0 ≤ R β ∧ ∀ (n : Side) (δ : ℝ), 0 < δ →
    SliceRatio g.core (R β) n (Real.exp (-δ)) →
      SliceRatio g.core β (q * n) (Real.exp (-(δ / ((q : ℕ) : ℝ))))

lemma iterate_nonneg {q : ℕ+} {R : ℝ → ℝ} (hR : RatioBlockAt g q R) (j : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    0 ≤ R^[j] β := by
  induction j with
  | zero => exact hβ
  | succ j ih => rw [Function.iterate_succ_apply']; exact (hR _ ih).1

/-- **`j` blocks**: `e^{−δ}` at side `n` and coupling `Rʲ β` gives `e^{−δ/qʲ}` at side `qʲ n` and coupling `β`. -/
theorem ratioBlock_iterate {q : ℕ+} {R : ℝ → ℝ} (hR : RatioBlockAt g q R) (j : ℕ) :
    ∀ {β : ℝ}, 0 ≤ β → ∀ (n : Side) (δ : ℝ), 0 < δ →
      SliceRatio g.core (R^[j] β) n (Real.exp (-δ)) →
        SliceRatio g.core β (q ^ j * n) (Real.exp (-(δ / ((q : ℕ) : ℝ) ^ j))) := by
  induction j with
  | zero =>
    intro β _ n δ _ h
    simpa using h
  | succ j ih =>
    intro β hβ n δ hδ h
    have hq0 : (0 : ℝ) < ((q : ℕ) : ℝ) := by exact_mod_cast q.pos
    rw [Function.iterate_succ_apply] at h
    have h1 := ih (hR β hβ).1 n δ hδ h
    have h2 := (hR β hβ).2 (q ^ j * n) (δ / ((q : ℕ) : ℝ) ^ j) (div_pos hδ (pow_pos hq0 j)) h1
    have e1 : q * (q ^ j * n) = q ^ (j + 1) * n := by rw [pow_succ', mul_assoc]
    have e2 : δ / ((q : ℕ) : ℝ) ^ j / ((q : ℕ) : ℝ) = δ / ((q : ℕ) : ℝ) ^ (j + 1) := by
      rw [pow_succ, div_div]
    rw [e1, e2] at h2
    exact h2

/-- **The gap of the spectra from the strong base**, through one size of block and R10's descent. -/
theorem sliceGapAt_of_ratioBlock {q : ℕ+} {R : ℝ → ℝ} {b₁ c : ℝ} (hb0 : 0 ≤ b₁) (hb₁ : 18 * Real.tanh b₁ < 1)
    (hc : 0 < c) (hR : RatioBlockAt g q R) (hD : CompressionDoor.DescentQAt g q R b₁ c) :
    DoorWiring.SliceGapAt g := by
  obtain ⟨r, hr, n₀, hbase⟩ := StrongSlice.sliceRatio_strong (g := g) hb0 hb₁
  intro C hm hpen o S F
  obtain ⟨P₀, hP₀⟩ := exists_nat_gt ((n₀ : ℝ) / c)
  refine ⟨r * c, mul_pos hr hc, ?_⟩
  filter_upwards [hD C hm hpen o S F, YangMills.eventually_period_ge C o P₀] with x hx hper
  obtain ⟨j, m, hside, _, hRj, hcm⟩ := hx
  have hβ : 0 ≤ C.beta x.1 x.2 := beta_nonneg hm x.1 x.2
  set Pp : ℝ := (((C.S.period x.2 : ℕ+) : ℕ) : ℝ) with hPp
  have hper' : (P₀ : ℝ) ≤ Pp := by rw [hPp]; exact_mod_cast hper
  have hmn : n₀ ≤ m.val := by
    have h1 : (n₀ : ℝ) < c * P₀ := by have := (div_lt_iff₀ hc).mp hP₀; linarith
    have h2 : c * P₀ ≤ c * Pp := mul_le_mul_of_nonneg_left hper' hc.le
    have h3 : (n₀ : ℝ) < m.val := by linarith
    exact_mod_cast h3.le
  have h1 := hbase (R^[j] (C.beta x.1 x.2)) (iterate_nonneg hR j hβ) hRj m hmn
  have h2 := ratioBlock_iterate hR j hβ m r hr h1
  rw [← hside] at h2
  show SliceRatio g.core (C.beta x.1 x.2) (C.side x.1 x.2) (Real.exp (-(r * c * C.S.a x.1)))
  refine sliceRatio_mono h2 (Real.exp_le_exp.mpr ?_)
  -- `r c a ≤ r/qʲ`: `a · side = period`, `side = qʲ m`, `c · period ≤ m`
  have hspan : C.S.a x.1 * (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ) = Pp := C.S.span_side x.1 x.2
  have hsideR : (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ) = ((q : ℕ) : ℝ) ^ j * (m.val : ℝ) := by
    rw [hside, PNat.mul_coe, PNat.pow_coe]; push_cast; ring
  have hq0 : (0 : ℝ) < ((q : ℕ) : ℝ) ^ j := pow_pos (by exact_mod_cast q.pos) j
  have hm0 : (0 : ℝ) < m.val := by exact_mod_cast m.pos
  have ha0 : 0 ≤ C.S.a x.1 := by
    unfold YM.Schedule.a
    exact inv_nonneg.mpr (Nat.cast_nonneg _)
  have key : c * C.S.a x.1 * (((q : ℕ) : ℝ) ^ j * (m.val : ℝ)) ≤ (m.val : ℝ) := by
    rw [← hsideR, mul_assoc, hspan]
    exact hcm
  have hca : c * C.S.a x.1 ≤ 1 / ((q : ℕ) : ℝ) ^ j := by
    rw [le_div_iff₀ hq0]
    have : c * C.S.a x.1 * ((q : ℕ) : ℝ) ^ j * (m.val : ℝ) ≤ 1 * (m.val : ℝ) := by
      rw [one_mul]; linarith [key]
    exact le_of_mul_le_mul_right this hm0
  have : r * c * C.S.a x.1 ≤ r / ((q : ℕ) : ℝ) ^ j := by
    have := mul_le_mul_of_nonneg_left hca hr.le
    rw [mul_one_div] at this
    linarith [this]
  linarith

/-- **The ratio compression at every simple connected group** (open): one size of block in ratio form and R10's
descent to the flip's range. -/
def FamilyRatioCompression : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ConnectedGroup g →
    ∃ (q : ℕ+) (R : ℝ → ℝ) (b₁ c : ℝ), 0 ≤ b₁ ∧ 18 * Real.tanh b₁ < 1 ∧ 0 < c ∧
      RatioBlockAt g q R ∧ CompressionDoor.DescentQAt g q R b₁ c

theorem sliceGapConnected_of_ratioCompression (h : FamilyRatioCompression) : DoorWiring.FamilySliceGapConnected := by
  intro g hg hc
  obtain ⟨q, R, b₁, c, hb0, hb₁, hc0, hR, hD⟩ := h g hg hc
  exact sliceGapAt_of_ratioBlock hb0 hb₁ hc0 hR hD

/-- **The door with S5 from their trajectory.** -/
theorem jointExistenceWithGapConnected_of_ratioCompression_defect (h : FamilyRatioCompression)
    (hD : TrajectoryDoor.FamilyTrajectoryLocal) : JointExistenceWithGapConnected :=
  TrajectoryDoor.jointExistenceWithGapConnected_of_trajectoryLocal_sliceGap hD (sliceGapConnected_of_ratioCompression h)

/-- **The door with the half-period bound.** -/
theorem jointExistenceWithGapConnected_of_ratioCompression_half (h : FamilyRatioCompression)
    (hH : HalfPeriodDoor.FamilyHalfTrajectory) : JointExistenceWithGapConnected :=
  HalfPeriodDoor.jointExistenceWithGapConnected_of_sliceGap_halfTrajectory (sliceGapConnected_of_ratioCompression h) hH

end YangMills.RatioCompressionDoor
