import YMGap.ReferenceCoupling

/-!
# Line B's projected input from the slab gap and the locality of the descent (2026-11-19)

## Where this comes from

Tom, 2026-11-19: "Do this task here: Line B: carry clustering below their reference level"; to "Do the B2 reduction,
or stop here?": "Do the B2 reduction"; to "Do the corrected B2 reduction (reference gap in θ = 1 form)": "Do the
corrected one".

Line B (`ReferenceCoupling.jointExistenceWithGap_of_descentAbove`) asks three things: the reference gap
`ReferenceGapAbove`, the conditional input `ConditionalInput` (B1), and the projected input `ProjectedInputRef` (B2):
reference clustering makes the projected term of the descent decay. The descent itself is proved
(`History.covariance_stepC`, `covariance_descent`).

## Why B2 needs the gap in operator form

`History.ReferenceClusters` bounds a truncated correlation by `K θ^{|X|+|Y|} e^{−Δt}` with `θ` free. The conditional
expectation of a local observable is not local; it is local up to tails, by observables whose supports grow as the
tails shrink. If `θ > 1` the factor `θ^{|X|}` grows faster than the tails fall (in four dimensions like `θ^{r⁴}`
against `e^{−κr}`), so the cluster-expansion form of the reference gap cannot be carried through the descent. The
transfer-operator form can: a gap of the reference-level transfer operator bounds the correlation of two observables
in separated slabs by `‖Φ‖ ‖Ψ‖ e^{−Δ s}` whatever their supports (`θ = 1`). That form needs reflection positivity of
the level law, which is not in their library (PLAN, F2).

## What is here

* `cov`, `cov_const_mul`, **`norm_cov_sub_le`**: the truncated two-point function under a probability measure, and
  `‖cov(Φ, Ψ) − cov(Φ', Ψ')‖ ≤ 4 B ε` for observables bounded by `B` and within `ε` of each other.
* `ReferenceSlabClusters` (the reference gap in operator form): along every axis `μ`, two observables bounded by `1`
  reading the reference-level links on sets at physical `μ`-distance at least `s` have truncated correlation at most
  `K e^{−Δ s}`, uniformly in the cutoff and the volume. **`referenceClusters_of_slab`**: it gives
  `History.ReferenceClusters` (with `θ = 1`, the time axis, the rate in level-`0` lattice units); so
  `referenceGapAbove_of_slab`.
* `DescentLocal` (the locality of the descent, a statement about the renormalisation group alone): for two groups of
  insertions of given shapes at physical distance `d`, and every `r ≥ 0`, the conditional expectations at the
  reference level are within `K e^{−κ r}` of bounded observables reading the reference-level links on two sets whose
  `μ`-distance, along some axis `μ`, is at least `d/2 − 2(M + r)` (the supports within `M + r` of the groups,
  measured along the axis that carries half the distance).
* **`projectedDecay_of_slab`**: `ReferenceSlabClusters` and `DescentLocal` give `ProjectedDecay` at the reference
  level (`j = 0`) with rate `min(Δ/4, κ/8)`: take `r = d/8`. **`projectedInputRef_of_slab`**.
* **`jointExistenceWithGap_of_slabLocality`**: the operator-form reference gap, the locality of the descent and the
  conditional input give the terminal (`jointExistenceWithGap_of_descentAbove`).

## What it changes

Line B's three inputs are now `ReferenceSlabClusters` (stronger than `ReferenceGapAbove`: `θ = 1`, every axis),
`DescentLocal` (in place of `ProjectedInputRef`; no clustering in it, only the renormalisation-group step) and
`ConditionalInput` (unchanged).

## What is not here

* `DescentLocal` is stated for the two groups together, with the separation of the two supports along one axis. The
  form per group (the support within physical distance `M + r` of the group) gives it by the triangle inequality for
  the centred representatives (`ZMod.valMinAbs`) and the embedding of the reference sites in the fine ones; not done.
* The four axes are asked of `ReferenceSlabClusters` directly; their axis covariance of the level laws
  (`BlockControl.symmetric`, PLAN F2) would give them from the time axis; not done.
* No proof of any of the three inputs. Nothing on `WordLossContraction`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.ProjectedLocality

open MeasureTheory Filter
open YM YM.Lattice YM.Wilson YM.RG

/-! ## 1. The truncated two-point function and its approximation -/

section Cov

variable {α : Type*} [MeasurableSpace α]

/-- The truncated two-point function of two complex observables. -/
def cov (μ : Measure α) (Φ Ψ : α → ℂ) : ℂ := ∫ V, Φ V * Ψ V ∂μ - (∫ V, Φ V ∂μ) * ∫ V, Ψ V ∂μ

lemma cov_const_mul (μ : Measure α) (c c' : ℂ) (Φ Ψ : α → ℂ) :
    cov μ (fun V => c * Φ V) (fun V => c' * Ψ V) = c * c' * cov μ Φ Ψ := by
  unfold cov
  have e : (fun V => c * Φ V * (c' * Ψ V)) = fun V => (c * c') * (Φ V * Ψ V) := by
    funext V; ring
  rw [e, integral_const_mul, integral_const_mul, integral_const_mul]
  ring

lemma integrable_of_le {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℂ} (hf : Measurable f) {B : ℝ}
    (hB : ∀ V, ‖f V‖ ≤ B) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable B (Eventually.of_forall hB)

lemma norm_integral_le_of {μ : Measure α} [IsProbabilityMeasure μ] {f : α → ℂ} {B : ℝ} (hB : ∀ V, ‖f V‖ ≤ B) :
    ‖∫ V, f V ∂μ‖ ≤ B := by
  have h := norm_integral_le_of_norm_le_const (μ := μ) (f := f) (C := B) (Eventually.of_forall hB)
  simpa [probReal_univ] using h

/-- **Close observables have close truncated correlations**: for observables bounded by `B`, pairwise within `ε`,
`‖cov(Φ, Ψ) − cov(Φ', Ψ')‖ ≤ 4 B ε`. -/
theorem norm_cov_sub_le {μ : Measure α} [IsProbabilityMeasure μ] {Φ Φ' Ψ Ψ' : α → ℂ}
    (hΦ : Measurable Φ) (hΦ' : Measurable Φ') (hΨ : Measurable Ψ) (hΨ' : Measurable Ψ') {B ε : ℝ}
    (h1 : ∀ V, ‖Φ V‖ ≤ B) (h1' : ∀ V, ‖Φ' V‖ ≤ B) (h2 : ∀ V, ‖Ψ V‖ ≤ B) (h2' : ∀ V, ‖Ψ' V‖ ≤ B)
    (e1 : ∀ V, ‖Φ V - Φ' V‖ ≤ ε) (e2 : ∀ V, ‖Ψ V - Ψ' V‖ ≤ ε) (hB : 0 ≤ B) (hε : 0 ≤ ε) :
    ‖cov μ Φ Ψ - cov μ Φ' Ψ'‖ ≤ 4 * B * ε := by
  have iΦ := integrable_of_le (μ := μ) hΦ h1
  have iΦ' := integrable_of_le (μ := μ) hΦ' h1'
  have iΨ := integrable_of_le (μ := μ) hΨ h2
  have iΨ' := integrable_of_le (μ := μ) hΨ' h2'
  have iΦΨ := integrable_of_le (μ := μ) (f := fun V => Φ V * Ψ V) (hΦ.mul hΨ) (B := B * B) fun V => by
    rw [norm_mul]; exact mul_le_mul (h1 V) (h2 V) (norm_nonneg _) hB
  have iΦΨ' := integrable_of_le (μ := μ) (f := fun V => Φ' V * Ψ' V) (hΦ'.mul hΨ') (B := B * B) fun V => by
    rw [norm_mul]; exact mul_le_mul (h1' V) (h2' V) (norm_nonneg _) hB
  -- the product term
  have hprod : ‖∫ V, Φ V * Ψ V ∂μ - ∫ V, Φ' V * Ψ' V ∂μ‖ ≤ 2 * B * ε := by
    rw [← integral_sub iΦΨ iΦΨ']
    refine norm_integral_le_of fun V => ?_
    have : Φ V * Ψ V - Φ' V * Ψ' V = (Φ V - Φ' V) * Ψ V + Φ' V * (Ψ V - Ψ' V) := by ring
    rw [this]
    calc ‖(Φ V - Φ' V) * Ψ V + Φ' V * (Ψ V - Ψ' V)‖
        ≤ ‖Φ V - Φ' V‖ * ‖Ψ V‖ + ‖Φ' V‖ * ‖Ψ V - Ψ' V‖ := by
          rw [← norm_mul, ← norm_mul]; exact norm_add_le _ _
      _ ≤ ε * B + B * ε := add_le_add (mul_le_mul (e1 V) (h2 V) (norm_nonneg _) hε)
          (mul_le_mul (h1' V) (e2 V) (norm_nonneg _) hB)
      _ = 2 * B * ε := by ring
  -- the product of the means
  have m1 : ‖∫ V, Φ V ∂μ - ∫ V, Φ' V ∂μ‖ ≤ ε := by
    rw [← integral_sub iΦ iΦ']; exact norm_integral_le_of e1
  have m2 : ‖∫ V, Ψ V ∂μ - ∫ V, Ψ' V ∂μ‖ ≤ ε := by
    rw [← integral_sub iΨ iΨ']; exact norm_integral_le_of e2
  have b2 : ‖∫ V, Ψ V ∂μ‖ ≤ B := norm_integral_le_of h2
  have b1' : ‖∫ V, Φ' V ∂μ‖ ≤ B := norm_integral_le_of h1'
  have hmeans : ‖(∫ V, Φ V ∂μ) * (∫ V, Ψ V ∂μ) - (∫ V, Φ' V ∂μ) * ∫ V, Ψ' V ∂μ‖ ≤ 2 * B * ε := by
    have : (∫ V, Φ V ∂μ) * (∫ V, Ψ V ∂μ) - (∫ V, Φ' V ∂μ) * ∫ V, Ψ' V ∂μ
        = (∫ V, Φ V ∂μ - ∫ V, Φ' V ∂μ) * (∫ V, Ψ V ∂μ)
          + (∫ V, Φ' V ∂μ) * (∫ V, Ψ V ∂μ - ∫ V, Ψ' V ∂μ) := by ring
    rw [this]
    calc _ ≤ ‖∫ V, Φ V ∂μ - ∫ V, Φ' V ∂μ‖ * ‖∫ V, Ψ V ∂μ‖
          + ‖∫ V, Φ' V ∂μ‖ * ‖∫ V, Ψ V ∂μ - ∫ V, Ψ' V ∂μ‖ := by
          rw [← norm_mul, ← norm_mul]; exact norm_add_le _ _
      _ ≤ ε * B + B * ε := add_le_add (mul_le_mul m1 b2 (norm_nonneg _) hε)
          (mul_le_mul b1' m2 (norm_nonneg _) hB)
      _ = 2 * B * ε := by ring
  unfold cov
  have : (∫ V, Φ V * Ψ V ∂μ - (∫ V, Φ V ∂μ) * ∫ V, Ψ V ∂μ)
      - (∫ V, Φ' V * Ψ' V ∂μ - (∫ V, Φ' V ∂μ) * ∫ V, Ψ' V ∂μ)
      = (∫ V, Φ V * Ψ V ∂μ - ∫ V, Φ' V * Ψ' V ∂μ)
        - ((∫ V, Φ V ∂μ) * (∫ V, Ψ V ∂μ) - (∫ V, Φ' V ∂μ) * ∫ V, Ψ' V ∂μ) := by ring
  rw [this]
  calc _ ≤ ‖∫ V, Φ V * Ψ V ∂μ - ∫ V, Φ' V * Ψ' V ∂μ‖
        + ‖(∫ V, Φ V ∂μ) * (∫ V, Ψ V ∂μ) - (∫ V, Φ' V ∂μ) * ∫ V, Ψ' V ∂μ‖ := norm_sub_le _ _
    _ ≤ 2 * B * ε + 2 * B * ε := add_le_add hprod hmeans
    _ = 4 * B * ε := by ring

end Cov

/-! ## 2. The reference gap in operator form, and the locality of the descent -/

variable {g : GaugeGroup}

/-- **The reference gap in operator form (open).** Along every axis `μ`, two observables bounded by `1` that read the
reference-level links on sets at physical `μ`-distance at least `s` have truncated correlation at most `K e^{−Δ s}`
under the reference-level law, uniformly in the cutoff `N` and the volume `p`, whatever the size of their supports
(`θ = 1`): the form a gap of the reference-level transfer operator gives. -/
def ReferenceSlabClusters (C : YM.Family g.core) (Δ : ℝ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ (N p : ℕ) (μ : Axis) (X Y : Finset (YM.Lattice.Site (C.path.S.side 0 p))) (s : ℝ)
    (Φ Ψ : Config g.core (C.path.S.side 0 p) → ℂ),
    Measurable Φ → Measurable Ψ → (∀ V, ‖Φ V‖ ≤ 1) → (∀ V, ‖Ψ V‖ ≤ 1) →
    LocalOn (X : Set (YM.Lattice.Site (C.path.S.side 0 p))) Φ →
    LocalOn (Y : Set (YM.Lattice.Site (C.path.S.side 0 p))) Ψ →
    (∀ z ∈ X, ∀ z' ∈ Y, s ≤ |((wilsonFamily C).place 0 p (z - z')) μ|) →
    ‖cov (C.path.levelLaw N p 0) Φ Ψ‖ ≤ K * Real.exp (-(Δ * s))

/-- **The locality of the descent (open; the renormalisation group alone).** For two groups of insertions of given
shapes at physical distance `d` and every `r ≥ 0`, their conditional expectations at the reference level are within
`K e^{−κ r}` of observables bounded by `B` that read the reference-level links on two sets at physical `μ`-distance at
least `d/2 − 2(M + r)` along some axis `μ`. -/
def DescentLocal (C : YM.Family g.core) (κ : ℝ) : Prop :=
  ∀ (n m : ℕ), 0 < n → 0 < m → ∀ (v : Fin n → C.book.Token) (w : Fin m → C.book.Token) (M η : ℝ),
    0 ≤ M → 0 < η → ∃ K B : ℝ, 0 ≤ K ∧ 0 < B ∧ ∀ᶠ p : ℕ in atTop, ∀ᶠ k : ℕ in atTop,
      ∀ (x : Fin n → Site ((wilsonFamily C).period p * (wilsonFamily C).denominator (0 + k)))
        (y : Fin m → Site ((wilsonFamily C).period p * (wilsonFamily C).denominator (0 + k)))
        (o : Site ((wilsonFamily C).period p * (wilsonFamily C).denominator (0 + k))),
        (wilsonFamily C).Shaped (0 + k) p M η 0 x → (wilsonFamily C).Shaped (0 + k) p M η o y →
        2 * M + η ≤ ‖(wilsonFamily C).place (0 + k) p o‖ →
        ∀ r : ℝ, 0 ≤ r →
          ∃ (μ : Axis) (X Y : Finset (YM.Lattice.Site (C.path.S.side 0 p)))
            (Φ Ψ : Config g.core (C.path.S.side 0 p) → ℂ),
            Measurable Φ ∧ Measurable Ψ ∧ (∀ V, ‖Φ V‖ ≤ B) ∧ (∀ V, ‖Ψ V‖ ≤ B) ∧
            LocalOn (X : Set (YM.Lattice.Site (C.path.S.side 0 p))) Φ ∧
            LocalOn (Y : Set (YM.Lattice.Site (C.path.S.side 0 p))) Ψ ∧
            (∀ z ∈ X, ∀ z' ∈ Y, ‖(wilsonFamily C).place (0 + k) p o‖ / 2 - 2 * (M + r)
                ≤ |((wilsonFamily C).place 0 p (z - z')) μ|) ∧
            (∀ V, ‖C.path.condDown (0 + k) p 0 k (groupObs C (0 + k) p v x) V - Φ V‖
                ≤ K * Real.exp (-(κ * r))) ∧
            (∀ V, ‖C.path.condDown (0 + k) p 0 k (groupObs C (0 + k) p w y) V - Ψ V‖
                ≤ K * Real.exp (-(κ * r)))

/-! ## 3. The projected term from the two -/

/-- **The projected term decays at the reference level**: from the operator-form reference gap and the locality of
the descent, `ProjectedDecay` with `j = 0` at rate `min(Δ/4, κ/8)`. -/
theorem projectedDecay_of_slab (C : YM.Family g.core) (hm : C.Makes) {Δ κ : ℝ} (hκ : 0 < κ)
    (hS : ReferenceSlabClusters C Δ) (hL : DescentLocal C κ) :
    ProjectedDecay C (min (Δ / 4) (κ / 8)) := by
  obtain ⟨KS, hKS, hS⟩ := hS
  intro n m hn hm' v w M η hM hη
  obtain ⟨K, B, hK, hB, hev⟩ := hL n m hn hm' v w M η hM hη
  refine ⟨0, B ^ 2 * KS * Real.exp (2 * Δ * M) + 4 * (B + K) * K, ?_⟩
  filter_upwards [hev] with p hp
  filter_upwards [hp] with k hk
  intro x y o hx hy hd
  set d := ‖(wilsonFamily C).place (0 + k) p o‖ with hd_def
  have hd0 : 0 ≤ d := norm_nonneg _
  obtain ⟨μ, X, Y, Φ, Ψ, mΦ, mΨ, bΦ, bΨ, lX, lY, sep, eΦ, eΨ⟩ := hk x y o hx hy hd (d / 8) (by positivity)
  haveI := C.path.levelLaw_isProbabilityMeasure hm.wilson (N := 0 + k) (p := p) (m := 0) (Nat.zero_le _)
  -- the conditional expectations: measurable and bounded
  have gx := (groupObs_regular C (0 + k) p v x).1
  have gy := (groupObs_regular C (0 + k) p w y).1
  have mcx := C.path.condDown_measurable hm.wilson (N := 0 + k) (p := p) (j := 0) k le_rfl gx
  have mcy := C.path.condDown_measurable hm.wilson (N := 0 + k) (p := p) (j := 0) k le_rfl gy
  have hε : K * Real.exp (-(κ * (d / 8))) ≤ K := by
    have : Real.exp (-(κ * (d / 8))) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    nlinarith
  have bcx : ∀ V, ‖C.path.condDown (0 + k) p 0 k (groupObs C (0 + k) p v x) V‖ ≤ B + K := fun V => by
    have := norm_le_norm_add_norm_sub' (C.path.condDown (0 + k) p 0 k (groupObs C (0 + k) p v x) V) (Φ V)
    have h2 := eΦ V
    linarith [bΦ V]
  have bcy : ∀ V, ‖C.path.condDown (0 + k) p 0 k (groupObs C (0 + k) p w y) V‖ ≤ B + K := fun V => by
    have := norm_le_norm_add_norm_sub' (C.path.condDown (0 + k) p 0 k (groupObs C (0 + k) p w y) V) (Ψ V)
    have h2 := eΨ V
    linarith [bΨ V]
  have hBK : B ≤ B + K := by linarith
  -- the approximation
  have happrox := norm_cov_sub_le (μ := C.path.levelLaw (0 + k) p 0) mcx mΦ mcy mΨ bcx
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
  have lX' : LocalOn (X : Set (YM.Lattice.Site (C.path.S.side 0 p))) fun V => (B : ℂ)⁻¹ * Φ V :=
    fun U V hUV => by simp only [lX U V hUV]
  have lY' : LocalOn (Y : Set (YM.Lattice.Site (C.path.S.side 0 p))) fun V => (B : ℂ)⁻¹ * Ψ V :=
    fun U V hUV => by simp only [lY U V hUV]
  have hslab := hS (0 + k) p μ X Y (d / 2 - 2 * (M + d / 8)) (fun V => (B : ℂ)⁻¹ * Φ V)
    (fun V => (B : ℂ)⁻¹ * Ψ V) (measurable_const.mul mΦ) (measurable_const.mul mΨ) nΦ nΨ lX' lY' sep
  rw [cov_const_mul] at hslab
  have hcovΦΨ : ‖cov (C.path.levelLaw (0 + k) p 0) Φ Ψ‖ ≤ B ^ 2 * (KS * Real.exp (-(Δ * (d / 2 - 2 * (M + d / 8))))) := by
    have e : cov (C.path.levelLaw (0 + k) p 0) Φ Ψ
        = (B : ℂ) * B * ((B : ℂ)⁻¹ * (B : ℂ)⁻¹ * cov (C.path.levelLaw (0 + k) p 0) Φ Ψ) := by
      field_simp
    rw [e, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hB.le]
    nlinarith [hslab, norm_nonneg ((B : ℂ)⁻¹ * (B : ℂ)⁻¹ * cov (C.path.levelLaw (0 + k) p 0) Φ Ψ)]
  -- the projected term is the truncated correlation of the conditional expectations
  have hproj : C.path.projectedTerm (0 + k) p 0 k (groupObs C (0 + k) p v x) (groupObs C (0 + k) p w y)
      = cov (C.path.levelLaw (0 + k) p 0) (C.path.condDown (0 + k) p 0 k (groupObs C (0 + k) p v x))
          (C.path.condDown (0 + k) p 0 k (groupObs C (0 + k) p w y)) := rfl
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
  calc ‖cov (C.path.levelLaw (0 + k) p 0) (C.path.condDown (0 + k) p 0 k (groupObs C (0 + k) p v x))
          (C.path.condDown (0 + k) p 0 k (groupObs C (0 + k) p w y))‖
      ≤ ‖cov (C.path.levelLaw (0 + k) p 0) Φ Ψ‖ + 4 * (B + K) * (K * Real.exp (-(κ * (d / 8)))) := by
        have := norm_le_norm_add_norm_sub' (cov (C.path.levelLaw (0 + k) p 0)
          (C.path.condDown (0 + k) p 0 k (groupObs C (0 + k) p v x))
          (C.path.condDown (0 + k) p 0 k (groupObs C (0 + k) p w y))) (cov (C.path.levelLaw (0 + k) p 0) Φ Ψ)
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

/-- **The projected input from the slab gap and the locality of the descent.** -/
theorem projectedInputRef_of_slab
    (hS : ∀ g : GaugeGroup, g.IsSimple → ∀ C : YM.Family g.core, C.Makes →
      ∃ Δ : ℝ, 0 < Δ ∧ ReferenceSlabClusters C Δ)
    (hL : ∀ g : GaugeGroup, g.IsSimple → ∀ C : YM.Family g.core, C.Makes →
      ∃ κ : ℝ, 0 < κ ∧ DescentLocal C κ) :
    ProjectedInputRef := by
  intro g hg C hm _ _ _
  obtain ⟨Δ, hΔ, hS'⟩ := hS g hg C hm
  obtain ⟨κ, hκ, hL'⟩ := hL g hg C hm
  exact ⟨min (Δ / 4) (κ / 8), lt_min (by positivity) (by positivity),
    projectedDecay_of_slab C hm hκ hS' hL'⟩

/-! ## 4. The slab gap gives their reference clustering, and the door -/

lemma mesh0_pos (C : YM.Family g.core) : 0 < (wilsonFamily C).mesh 0 := by
  unfold WilsonFamily.mesh
  have : (0 : ℝ) < ((wilsonFamily C).denominator 0).val := by exact_mod_cast ((wilsonFamily C).denominator 0).pos
  exact inv_pos.mpr this

/-- **The slab gap gives `History.ReferenceClusters`**, along the time axis, with `θ = 1` and the rate in level-`0`
lattice units. -/
theorem referenceClusters_of_slab (C : YM.Family g.core) {Δ : ℝ}
    (hS : ReferenceSlabClusters C Δ) :
    C.path.ReferenceClusters (Δ * (wilsonFamily C).mesh 0) := by
  obtain ⟨K, hK, hS⟩ := hS
  refine ⟨K, 1, fun N p X Y t Φ Ψ mΦ mΨ bΦ bΨ lX lY hXY => ?_⟩
  have hmesh := mesh0_pos C
  have h := hS N p YM.timeAxis X Y ((wilsonFamily C).mesh 0 * t) (fun V => (Φ V : ℂ)) (fun V => (Ψ V : ℂ))
    (Complex.measurable_ofReal.comp mΦ) (Complex.measurable_ofReal.comp mΨ)
    (fun V => by rw [Complex.norm_real, Real.norm_eq_abs]; exact bΦ V)
    (fun V => by rw [Complex.norm_real, Real.norm_eq_abs]; exact bΨ V)
    (fun U V hUV => by simp only [lX U V hUV]) (fun U V hUV => by simp only [lY U V hUV])
    (fun z hz z' hz' => by
      have ht := hXY z hz z' hz'
      simp only [WilsonFamily.place, PiLp.toLp_apply]
      rw [abs_mul, abs_of_pos hmesh]
      refine mul_le_mul_of_nonneg_left ?_ hmesh.le
      have : ((lift (z - z') YM.timeAxis).natAbs : ℝ) = |((ZMod.valMinAbs ((z - z') YM.timeAxis) : ℤ) : ℝ)| := by
        rw [Nat.cast_natAbs, Int.cast_abs]; rfl
      exact_mod_cast (Nat.cast_le.mpr ht).trans this.le)
  have hcov : cov (C.path.levelLaw N p 0) (fun V => (Φ V : ℂ)) (fun V => (Ψ V : ℂ))
      = ((∫ V, Φ V * Ψ V ∂C.path.levelLaw N p 0
          - (∫ V, Φ V ∂C.path.levelLaw N p 0) * ∫ V, Ψ V ∂C.path.levelLaw N p 0 : ℝ) : ℂ) := by
    unfold cov
    simp only [← Complex.ofReal_mul]
    rw [integral_complex_ofReal, integral_complex_ofReal, integral_complex_ofReal]
    push_cast
    ring
  rw [hcov, Complex.norm_real, Real.norm_eq_abs] at h
  rw [one_pow, mul_one]
  refine h.trans (le_of_eq ?_)
  congr 1
  ring_nf

/-- **The reference gap from the slab gap.** -/
theorem referenceGapAbove_of_slab
    (hS : ∀ g : GaugeGroup, g.IsSimple → ∀ C : YM.Family g.core, C.Makes →
      ∃ Δ : ℝ, 0 < Δ ∧ ReferenceSlabClusters C Δ) :
    ReferenceGapAbove := by
  intro g hg C hm _
  obtain ⟨Δ, hΔ, hS'⟩ := hS g hg C hm
  exact ⟨Δ * (wilsonFamily C).mesh 0, mul_pos hΔ (mesh0_pos C), referenceClusters_of_slab C hS'⟩

/-- **The door of line B with the projected input reduced**: the reference gap in operator form, the locality of
the descent and the conditional input give the terminal. -/
theorem jointExistenceWithGap_of_slabLocality
    (hS : ∀ g : GaugeGroup, g.IsSimple → ∀ C : YM.Family g.core, C.Makes →
      ∃ Δ : ℝ, 0 < Δ ∧ ReferenceSlabClusters C Δ)
    (hL : ∀ g : GaugeGroup, g.IsSimple → ∀ C : YM.Family g.core, C.Makes →
      ∃ κ : ℝ, 0 < κ ∧ DescentLocal C κ)
    (h2 : ConditionalInput) : JointExistenceWithGap :=
  jointExistenceWithGap_of_descentAbove (referenceGapAbove_of_slab hS) (projectedInputRef_of_slab hS hL) h2

end YangMills.ProjectedLocality
