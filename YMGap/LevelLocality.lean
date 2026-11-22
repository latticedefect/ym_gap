import YMGap.ProjectedLocality

/-!
# Line B's door restated at the levels where the descent stops (2026-11-22)

Tom, 2026-11-22: "Restate the door", after `LevelSpacing` showed that their multi-insertion descent reaches, for a
group of physical separation `η`, the levels from some `j₀(η)` on and not the fixed reference level `0`.

**What changes.** `ProjectedLocality` reduced the projected input (B2) to the slab gap at level `0`
(`ReferenceSlabClusters`) and the locality of the descent to level `0` (`DescentLocal`). Here both are stated at a
general level `j`, and the locality is asked only at the levels from some `j₀` on, chosen per shape, which is what
`ProjectedDecay` allows (one level per shape):

* `SlabClustersAt C j Δ`: the slab gap at level `j` (two observables bounded by `1` reading the level-`j` links on
  sets at physical `μ`-distance at least `s` have truncated correlation at most `K e^{−Δ s}` under the level-`j` law,
  uniformly in the cutoff `N ≥ j` and the volume). `referenceSlabClusters_iff_zero`: at `j = 0` it is
  `ReferenceSlabClusters`.
* `DescentLocalAt C κ j v w M η`: the locality of the descent from the cutoff `j + k` to level `j`, for two groups of
  given tokens and shape (the body of `DescentLocal` with `0` replaced by `j`). `DescentLocalAbove C κ`: for every
  shape there is `j₀` with `DescentLocalAt` at every `j ≥ j₀`. `descentLocalAt_zero`: `DescentLocal` is its form at
  `j = 0`.
* **`projected_le_at`**: at one level, the slab gap and the locality give the projected bound at rate
  `min(Δ/4, κ/8)`, uniformly in the volume and the cutoff (the proof of `projectedDecay_of_slab`, at level `j`).
* **`projectedDecay_of_levels`**: the slab gap at every level from some level on, with one rate, and
  `DescentLocalAbove` give `ProjectedDecay`. `projectedInputRef_of_levels`.
* **`jointExistenceWithGap_of_levelLocality`**: the slab gap at every level with one rate, `DescentLocalAbove` and the
  conditional input give the terminal (through `jointExistenceWithGap_of_descentAbove`; level `0` of the slab gap
  gives the reference gap).

**What the inputs are.** `DescentLocalAbove` is what their descent can serve: by `LevelSpacing.rolling_of_separated`
their `Rolling` exists down to every level from `j₀(η)` on, and by `QuietReadout.modeReadout_quiet_local` the readouts
there are local up to tails at fields with no flags. Still open in it: fields with flags (the pinned-pack ratio of
covered sums); lattice separation to physical distance at level `j`; and points of the finest lattice that are not
carried from the level-`j` lattice (their `Rolling` needs the points on that lattice, the form `OnLevel`). The slab gap
is now asked at arbitrarily fine levels with one rate: that is the content of the record's `LevelTransfer`, open, and
it needs reflection positivity of the level laws (PLAN, F2) as at level `0`. Nothing here proves an input.

**This door asks more than the level-`0` door** (read the same day, "Look at LevelTransfer"). By their exact identity
`covariance_descent`, the slab gap at level `j` from the one at level `0` needs, for every bounded local observable,
both the locality of the descent from `j` to `0` and the decay of the mean conditional covariance between them. The
level-`0` door (`ProjectedLocality.jointExistenceWithGap_of_slabLocality`) needs only the locality of that descent,
for the readouts: `TwoStageDescent.condDown_insertions_split` splits its `DescentLocal` into their `Rolling` from the
cutoff to `j₀` and the descent from `j₀` to `0`. The level-`0` door is the one to pursue.
-/

set_option autoImplicit false
noncomputable section

namespace YangMills.LevelLocality

open MeasureTheory Filter
open YM YM.Lattice YM.Wilson YM.RG
open YangMills.ProjectedLocality

variable {g : GaugeGroup}

/-! ## 1. The two statements at a level -/

/-- **The slab gap at level `j` (open).** Along every axis `μ`, two observables bounded by `1` that read the level-`j`
links on sets at physical `μ`-distance at least `s` have truncated correlation at most `K e^{−Δ s}` under the
level-`j` law, uniformly in the cutoff `N ≥ j` and the volume. -/
def SlabClustersAt (C : YM.Family g.core) (j : ℕ) (Δ : ℝ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ (N : ℕ), j ≤ N → ∀ (p : ℕ) (μ : Axis)
    (X Y : Finset (YM.Lattice.Site (C.path.S.side j p))) (s : ℝ)
    (Φ Ψ : Config g.core (C.path.S.side j p) → ℂ),
    Measurable Φ → Measurable Ψ → (∀ V, ‖Φ V‖ ≤ 1) → (∀ V, ‖Ψ V‖ ≤ 1) →
    LocalOn (X : Set (YM.Lattice.Site (C.path.S.side j p))) Φ →
    LocalOn (Y : Set (YM.Lattice.Site (C.path.S.side j p))) Ψ →
    (∀ z ∈ X, ∀ z' ∈ Y, s ≤ |((wilsonFamily C).place j p (z - z')) μ|) →
    ‖cov (C.path.levelLaw N p j) Φ Ψ‖ ≤ K * Real.exp (-(Δ * s))

/-- At level `0` the slab gap is `ReferenceSlabClusters`. -/
theorem referenceSlabClusters_iff_zero (C : YM.Family g.core) (Δ : ℝ) :
    ReferenceSlabClusters C Δ ↔ SlabClustersAt C 0 Δ :=
  ⟨fun ⟨K, hK, h⟩ => ⟨K, hK, fun N _ => h N⟩, fun ⟨K, hK, h⟩ => ⟨K, hK, fun N => h N (Nat.zero_le N)⟩⟩

/-- **The locality of the descent to level `j` (open).** For two groups of insertions of given tokens and shape at
physical distance `d`, and every `r ≥ 0`, their conditional expectations at level `j`, from the cutoff `j + k`, are
within `K e^{−κ r}` of observables bounded by `B` that read the level-`j` links on two sets at physical `μ`-distance at
least `d/2 − 2(M + r)` along some axis `μ`. -/
def DescentLocalAt (C : YM.Family g.core) (κ : ℝ) (j : ℕ) {n m : ℕ} (v : Fin n → C.book.Token)
    (w : Fin m → C.book.Token) (M η : ℝ) : Prop :=
  ∃ K B : ℝ, 0 ≤ K ∧ 0 < B ∧ ∀ᶠ p : ℕ in atTop, ∀ᶠ k : ℕ in atTop,
      ∀ (x : Fin n → Site ((wilsonFamily C).period p * (wilsonFamily C).denominator (j + k)))
        (y : Fin m → Site ((wilsonFamily C).period p * (wilsonFamily C).denominator (j + k)))
        (o : Site ((wilsonFamily C).period p * (wilsonFamily C).denominator (j + k))),
        (wilsonFamily C).Shaped (j + k) p M η 0 x → (wilsonFamily C).Shaped (j + k) p M η o y →
        2 * M + η ≤ ‖(wilsonFamily C).place (j + k) p o‖ →
        ∀ r : ℝ, 0 ≤ r →
          ∃ (μ : Axis) (X Y : Finset (YM.Lattice.Site (C.path.S.side j p)))
            (Φ Ψ : Config g.core (C.path.S.side j p) → ℂ),
            Measurable Φ ∧ Measurable Ψ ∧ (∀ V, ‖Φ V‖ ≤ B) ∧ (∀ V, ‖Ψ V‖ ≤ B) ∧
            LocalOn (X : Set (YM.Lattice.Site (C.path.S.side j p))) Φ ∧
            LocalOn (Y : Set (YM.Lattice.Site (C.path.S.side j p))) Ψ ∧
            (∀ z ∈ X, ∀ z' ∈ Y, ‖(wilsonFamily C).place (j + k) p o‖ / 2 - 2 * (M + r)
                ≤ |((wilsonFamily C).place j p (z - z')) μ|) ∧
            (∀ V, ‖C.path.condDown (j + k) p j k (groupObs C (j + k) p v x) V - Φ V‖
                ≤ K * Real.exp (-(κ * r))) ∧
            (∀ V, ‖C.path.condDown (j + k) p j k (groupObs C (j + k) p w y) V - Ψ V‖
                ≤ K * Real.exp (-(κ * r)))

/-- **The locality of the descent from some level on (open)**: for every shape there is a level `j₀` such that the
descent to every level `j ≥ j₀` is local up to tails. This is the form their descent can serve
(`LevelSpacing.rolling_of_separated`). -/
def DescentLocalAbove (C : YM.Family g.core) (κ : ℝ) : Prop :=
  ∀ (n m : ℕ), 0 < n → 0 < m → ∀ (v : Fin n → C.book.Token) (w : Fin m → C.book.Token) (M η : ℝ),
    0 ≤ M → 0 < η → ∃ j₀ : ℕ, ∀ j : ℕ, j₀ ≤ j → DescentLocalAt C κ j v w M η

/-- `DescentLocal` is the locality of the descent at level `0`. -/
theorem descentLocalAt_zero {C : YM.Family g.core} {κ : ℝ} (h : DescentLocal C κ) {n m : ℕ} (hn : 0 < n)
    (hm : 0 < m) (v : Fin n → C.book.Token) (w : Fin m → C.book.Token) {M η : ℝ} (hM : 0 ≤ M) (hη : 0 < η) :
    DescentLocalAt C κ 0 v w M η :=
  h n m hn hm v w M η hM hη

/-! ## 2. The projected term at a level -/

/-- **At one level, the slab gap and the locality of the descent bound the projected term**, at rate
`min(Δ/4, κ/8)`, uniformly in the volume and the cutoff: the proof of `projectedDecay_of_slab`, at level `j`. -/
theorem projected_le_at (C : YM.Family g.core) (hm : C.Makes) {Δ κ : ℝ} (hκ : 0 < κ) {j : ℕ}
    (hS : SlabClustersAt C j Δ) {n m : ℕ} {v : Fin n → C.book.Token} {w : Fin m → C.book.Token} {M η : ℝ}
    (hL : DescentLocalAt C κ j v w M η) :
    ∃ K' : ℝ, ∀ᶠ p : ℕ in atTop, ∀ᶠ k : ℕ in atTop,
      ∀ (x : Fin n → Site ((wilsonFamily C).period p * (wilsonFamily C).denominator (j + k)))
        (y : Fin m → Site ((wilsonFamily C).period p * (wilsonFamily C).denominator (j + k)))
        (o : Site ((wilsonFamily C).period p * (wilsonFamily C).denominator (j + k))),
        (wilsonFamily C).Shaped (j + k) p M η 0 x → (wilsonFamily C).Shaped (j + k) p M η o y →
        2 * M + η ≤ ‖(wilsonFamily C).place (j + k) p o‖ →
        ‖C.path.projectedTerm (j + k) p j k (groupObs C (j + k) p v x) (groupObs C (j + k) p w y)‖
          ≤ K' * Real.exp (-(min (Δ / 4) (κ / 8)) * ‖(wilsonFamily C).place (j + k) p o‖) := by
  obtain ⟨KS, hKS, hS⟩ := hS
  obtain ⟨K, B, hK, hB, hev⟩ := hL
  refine ⟨B ^ 2 * KS * Real.exp (2 * Δ * M) + 4 * (B + K) * K, ?_⟩
  filter_upwards [hev] with p hp
  filter_upwards [hp] with k hk
  intro x y o hx hy hd
  set d := ‖(wilsonFamily C).place (j + k) p o‖ with hd_def
  have hd0 : 0 ≤ d := norm_nonneg _
  obtain ⟨μ, X, Y, Φ, Ψ, mΦ, mΨ, bΦ, bΨ, lX, lY, sep, eΦ, eΨ⟩ := hk x y o hx hy hd (d / 8) (by positivity)
  haveI := C.path.levelLaw_isProbabilityMeasure hm.wilson (N := j + k) (p := p) (m := j) (Nat.le_add_right j k)
  -- the conditional expectations: measurable and bounded
  have gx := (groupObs_regular C (j + k) p v x).1
  have gy := (groupObs_regular C (j + k) p w y).1
  have mcx := C.path.condDown_measurable hm.wilson (N := j + k) (p := p) (j := j) k le_rfl gx
  have mcy := C.path.condDown_measurable hm.wilson (N := j + k) (p := p) (j := j) k le_rfl gy
  have hε : K * Real.exp (-(κ * (d / 8))) ≤ K := by
    have : Real.exp (-(κ * (d / 8))) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    nlinarith
  have bcx : ∀ V, ‖C.path.condDown (j + k) p j k (groupObs C (j + k) p v x) V‖ ≤ B + K := fun V => by
    have := norm_le_norm_add_norm_sub' (C.path.condDown (j + k) p j k (groupObs C (j + k) p v x) V) (Φ V)
    have h2 := eΦ V
    linarith [bΦ V]
  have bcy : ∀ V, ‖C.path.condDown (j + k) p j k (groupObs C (j + k) p w y) V‖ ≤ B + K := fun V => by
    have := norm_le_norm_add_norm_sub' (C.path.condDown (j + k) p j k (groupObs C (j + k) p w y) V) (Ψ V)
    have h2 := eΨ V
    linarith [bΨ V]
  have hBK : B ≤ B + K := by linarith
  -- the approximation
  have happrox := norm_cov_sub_le (μ := C.path.levelLaw (j + k) p j) mcx mΦ mcy mΨ bcx
    (fun V => (bΦ V).trans hBK) bcy (fun V => (bΨ V).trans hBK) eΦ eΨ (by linarith)
    (mul_nonneg hK (Real.exp_pos _).le)
  -- the slab gap on the approximants, scaled to norm one
  have hBne : (B : ℂ) ≠ 0 := by exact_mod_cast hB.ne'
  have nΦ : ∀ V, ‖(B : ℂ)⁻¹ * Φ V‖ ≤ 1 := fun V => by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hB.le]
    exact (inv_mul_le_one₀ hB).mpr (bΦ V)
  have nΨ : ∀ V, ‖(B : ℂ)⁻¹ * Ψ V‖ ≤ 1 := fun V => by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hB.le]
    exact (inv_mul_le_one₀ hB).mpr (bΨ V)
  have lX' : LocalOn (X : Set (YM.Lattice.Site (C.path.S.side j p))) fun V => (B : ℂ)⁻¹ * Φ V :=
    fun U V hUV => by simp only [lX U V hUV]
  have lY' : LocalOn (Y : Set (YM.Lattice.Site (C.path.S.side j p))) fun V => (B : ℂ)⁻¹ * Ψ V :=
    fun U V hUV => by simp only [lY U V hUV]
  have hslab := hS (j + k) (Nat.le_add_right j k) p μ X Y (d / 2 - 2 * (M + d / 8)) (fun V => (B : ℂ)⁻¹ * Φ V)
    (fun V => (B : ℂ)⁻¹ * Ψ V) (measurable_const.mul mΦ) (measurable_const.mul mΨ) nΦ nΨ lX' lY' sep
  rw [cov_const_mul] at hslab
  have hcovΦΨ : ‖cov (C.path.levelLaw (j + k) p j) Φ Ψ‖ ≤ B ^ 2 * (KS * Real.exp (-(Δ * (d / 2 - 2 * (M + d / 8))))) := by
    have e : cov (C.path.levelLaw (j + k) p j) Φ Ψ
        = (B : ℂ) * B * ((B : ℂ)⁻¹ * (B : ℂ)⁻¹ * cov (C.path.levelLaw (j + k) p j) Φ Ψ) := by
      field_simp
    rw [e, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hB.le]
    nlinarith [hslab, norm_nonneg ((B : ℂ)⁻¹ * (B : ℂ)⁻¹ * cov (C.path.levelLaw (j + k) p j) Φ Ψ)]
  -- the projected term is the truncated correlation of the conditional expectations
  have hproj : C.path.projectedTerm (j + k) p j k (groupObs C (j + k) p v x) (groupObs C (j + k) p w y)
      = cov (C.path.levelLaw (j + k) p j) (C.path.condDown (j + k) p j k (groupObs C (j + k) p v x))
          (C.path.condDown (j + k) p j k (groupObs C (j + k) p w y)) := rfl
  rw [hproj]
  -- the exponents
  set Δ' := min (Δ / 4) (κ / 8) with hΔ'
  have e1 : Real.exp (-(Δ * (d / 2 - 2 * (M + d / 8)))) = Real.exp (2 * Δ * M) * Real.exp (-(Δ / 4 * d)) := by
    rw [← Real.exp_add]; congr 1; ring
  have e2 : Real.exp (-(Δ / 4 * d)) ≤ Real.exp (-(Δ' * d)) :=
    Real.exp_le_exp.mpr (by nlinarith [min_le_left (Δ / 4) (κ / 8)])
  have e3 : Real.exp (-(κ * (d / 8))) ≤ Real.exp (-(Δ' * d)) :=
    Real.exp_le_exp.mpr (by nlinarith [min_le_right (Δ / 4) (κ / 8)])
  have hexp0 : 0 ≤ Real.exp (2 * Δ * M) := (Real.exp_pos _).le
  calc ‖cov (C.path.levelLaw (j + k) p j) (C.path.condDown (j + k) p j k (groupObs C (j + k) p v x))
          (C.path.condDown (j + k) p j k (groupObs C (j + k) p w y))‖
      ≤ ‖cov (C.path.levelLaw (j + k) p j) Φ Ψ‖ + 4 * (B + K) * (K * Real.exp (-(κ * (d / 8)))) := by
        have := norm_le_norm_add_norm_sub' (cov (C.path.levelLaw (j + k) p j)
          (C.path.condDown (j + k) p j k (groupObs C (j + k) p v x))
          (C.path.condDown (j + k) p j k (groupObs C (j + k) p w y))) (cov (C.path.levelLaw (j + k) p j) Φ Ψ)
        linarith
    _ ≤ B ^ 2 * (KS * (Real.exp (2 * Δ * M) * Real.exp (-(Δ' * d))))
        + 4 * (B + K) * (K * Real.exp (-(Δ' * d))) := by
        rw [e1] at hcovΦΨ
        have hBK0 : 0 ≤ 4 * (B + K) * K := by positivity
        have : 4 * (B + K) * (K * Real.exp (-(κ * (d / 8)))) ≤ 4 * (B + K) * (K * Real.exp (-(Δ' * d))) := by
          nlinarith
        have h' : B ^ 2 * (KS * (Real.exp (2 * Δ * M) * Real.exp (-(Δ / 4 * d))))
            ≤ B ^ 2 * (KS * (Real.exp (2 * Δ * M) * Real.exp (-(Δ' * d)))) := by
          have := mul_le_mul_of_nonneg_left e2 hexp0
          have := mul_le_mul_of_nonneg_left this hKS
          exact mul_le_mul_of_nonneg_left this (sq_nonneg B)
        linarith
    _ = (B ^ 2 * KS * Real.exp (2 * Δ * M) + 4 * (B + K) * K) * Real.exp (-Δ' * d) := by
        rw [show -Δ' * d = -(Δ' * d) by ring]; ring
/-! ## 3. The projected input and the door -/

/-- **The projected decay from the levels**: the slab gap at every level from some level on, with one rate, and the
locality of the descent from some level on (per shape) give `ProjectedDecay` at rate `min(Δ/4, κ/8)`. -/
theorem projectedDecay_of_levels (C : YM.Family g.core) (hm : C.Makes) {Δ κ : ℝ} (hκ : 0 < κ)
    (hS : ∀ᶠ j in atTop, SlabClustersAt C j Δ) (hL : DescentLocalAbove C κ) :
    ProjectedDecay C (min (Δ / 4) (κ / 8)) := by
  intro n m hn hm' v w M η hM hη
  obtain ⟨j₀, hj₀⟩ := hL n m hn hm' v w M η hM hη
  obtain ⟨j₁, hj₁⟩ := eventually_atTop.mp hS
  obtain ⟨K', hK'⟩ := projected_le_at C hm hκ (hj₁ (max j₀ j₁) (le_max_right _ _)) (hj₀ _ (le_max_left _ _))
  exact ⟨max j₀ j₁, K', hK'⟩

/-- **The projected input from the levels.** -/
theorem projectedInputRef_of_levels
    (hS : ∀ g : GaugeGroup, g.IsSimple → ∀ C : YM.Family g.core, C.Makes →
      ∃ Δ : ℝ, 0 < Δ ∧ ∀ᶠ j in atTop, SlabClustersAt C j Δ)
    (hL : ∀ g : GaugeGroup, g.IsSimple → ∀ C : YM.Family g.core, C.Makes →
      ∃ κ : ℝ, 0 < κ ∧ DescentLocalAbove C κ) :
    ProjectedInputRef := by
  intro g hg C hm _ _ _
  obtain ⟨Δ, hΔ, hS'⟩ := hS g hg C hm
  obtain ⟨κ, hκ, hL'⟩ := hL g hg C hm
  exact ⟨min (Δ / 4) (κ / 8), lt_min (by positivity) (by positivity), projectedDecay_of_levels C hm hκ hS' hL'⟩

/-- **The door of line B at the levels where the descent stops**: the slab gap at every level with one rate, the
locality of the descent from some level on, and the conditional input give the terminal. -/
theorem jointExistenceWithGap_of_levelLocality
    (hS : ∀ g : GaugeGroup, g.IsSimple → ∀ C : YM.Family g.core, C.Makes →
      ∃ Δ : ℝ, 0 < Δ ∧ ∀ j : ℕ, SlabClustersAt C j Δ)
    (hL : ∀ g : GaugeGroup, g.IsSimple → ∀ C : YM.Family g.core, C.Makes →
      ∃ κ : ℝ, 0 < κ ∧ DescentLocalAbove C κ)
    (h2 : ConditionalInput) : JointExistenceWithGap := by
  have hS0 : ∀ g : GaugeGroup, g.IsSimple → ∀ C : YM.Family g.core, C.Makes →
      ∃ Δ : ℝ, 0 < Δ ∧ ReferenceSlabClusters C Δ := fun g hg C hm => by
    obtain ⟨Δ, hΔ, h⟩ := hS g hg C hm
    exact ⟨Δ, hΔ, (referenceSlabClusters_iff_zero C Δ).mpr (h 0)⟩
  have hSe : ∀ g : GaugeGroup, g.IsSimple → ∀ C : YM.Family g.core, C.Makes →
      ∃ Δ : ℝ, 0 < Δ ∧ ∀ᶠ j in atTop, SlabClustersAt C j Δ := fun g hg C hm => by
    obtain ⟨Δ, hΔ, h⟩ := hS g hg C hm
    exact ⟨Δ, hΔ, Eventually.of_forall h⟩
  exact jointExistenceWithGap_of_descentAbove (referenceGapAbove_of_slab hS0)
    (projectedInputRef_of_levels hSe hL) h2

end YangMills.LevelLocality
