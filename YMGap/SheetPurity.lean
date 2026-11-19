import YMGap.SheetKernel

/-!
# `ω ≤ 0` from the excited weight: the twisted sector carries less along the sheet (2026-11-18)

Tom, 2026-11-18: "commit it and prove ω ≤ 0 take a look at the rh work".

## What the rh work gives, and what the exact tori say

rh-lean's Hawking–Page intake (`plans_2026-11-16/hawking_page/HawkingPage.lean`, `NOTES.md` §5, §5b) proves that the
twisted sector never goes soft: `polyakovMass_twisted`, the mass of the Polyakov loop with the fermion sign
`(3D − 4)/(2(D − 1)√(D − 1))` stays positive on every rung where the untwisted one vanishes; `z_twisted_lt_one`,
`z(−w) < 1`; the twist is the exchange of the horizons (`twist_dual_rung`). In the letters' form: the twisted letter
sum is the smaller.

`ω = W_k − W` (`SheetKernel`) compares two positive kernels along the sheet only through their own spectra:
`W = b log(1 + s(L)) − log(1 + s(bL))`, `s(L) = Σ_{n>0} (λ_n/λ_0)^L` the excited weight (`wb_eq_s`). The exact
`ℤ₂` spectra along the sheet (`scratch_vortex_letter/sheet_spectra.py`, `sheet_weight.py`, `.out`):

* `ω ≤ 0` is **not** true without a hypothesis. It fails at and past the transition, and at sheet length `L = 1`
  even at strong coupling (`ω = +6.3·10⁻⁷` at `β = 0.1` on the `2 × 2` slice), where the twisted kernel carries
  slightly more excited weight (`s′(1) ≥ s(1)`).
* The rh statement in its spectral form, the twisted kernel's ratios below the untwisted ones level by level, is
  false here past the first level (`u₁′ < u₁` always; higher levels cross). So it cannot be the hypothesis.
* Its trace form holds: in the confined phase at `L ≥ 2` the twisted kernel carries less excited weight,
  `s′(L) < s(L)`, and exactly then `ω < 0`. The condition of `wb_le_of_weight` below,
  `s′ ≤ s − s^b (1 + s)/b`, holds in most of those cases (every case at `L ≥ 3` for `β ≤ 0.5`, and at `L = 2` on the
  `2 × 2` slice for `β ≤ 0.3`), and `ω < 0` in every case where it holds.

## What is here

* `wb_eq_s`: the winding defect of a finite spectrum through its excited weight.
* **`wb_le_of_weight`**: if `s′(L) ≤ s(L) − s(L)^b (1 + s(L))/b`, the winding defect of `S′` is at most that of `S`.
* `WeightBelow`: the same, eventually for the quadrature spectra of two positive kernels;
  **`wind_le_of_weightBelow`**: then `wind T′ ≤ wind T` (`BoxWinding.wind`, the limit of the quadrature defects).
* **`twistDefect_nonpos`**: on the way (a step inside its proof, not a declaration of its own), `ω_k` is
  `wind(T_k) − wind(T)` for the kernels along the sheet's direction `j` at the period `x_j`; then `WeightBelow` for
  the twisted kernel against the untwisted one gives `ω_k ≤ 0`, and then the sheet's input of
  `SheetKernel.FamilyVortexTwists` holds with room (`twistDefect_le_of_nonpos`).

## What it does not do

`WeightBelow` is not proved for the Wilson kernels: it is the twisted sector's smaller excited weight along the
sheet, the rh mechanism in trace form, tested on the exact `ℤ₂` tori, not derived. The condition is on the
quadrature spectra; the excited weight of the kernel itself (its top eigenvalue) is not defined in this library.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.SheetPurity

open MeasureTheory Function Filter
open YM YM.Lattice YM.Wilson YM.Slice YM.TimeKernel YM.Analysis
open YangMills.TraceConcentration YangMills.BoxWinding YangMills.BlockRoute YangMills.SliceGaussLaw
  YangMills.SpaceTick
open scoped Topology

/-! ## Finite spectra -/

section Finite

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **The winding defect through the excited weight**: `wb(L) = b log(1 + s(L)) − log(1 + s(bL))`; the top
eigenvalue cancels. -/
lemma wb_eq_s (S : Spectrum ι) (b L : ℕ) :
    wb S b L = b * Real.log (1 + S.s L) - Real.log (1 + S.s (b * L)) := by
  unfold wb
  have h1 : 0 < 1 + S.s L := by linarith [S.s_nonneg L]
  have h2 : 0 < 1 + S.s (b * L) := by linarith [S.s_nonneg (b * L)]
  have ht := S.top_pos
  rw [S.Z_eq L, S.Z_eq (b * L), Real.log_mul (pow_pos ht _).ne' h1.ne', Real.log_mul (pow_pos ht _).ne' h2.ne',
    Real.log_pow, Real.log_pow]
  push_cast
  ring

/-- **Less excited weight, less defect of winding.** If the excited weight of `S′` at the period `L` is below that
of `S` by `s(L)^b (1 + s(L))/b`, then `wb S′ b L ≤ wb S b L`. -/
theorem wb_le_of_weight (S : Spectrum ι) (S' : Spectrum κ) {b L : ℕ} (hb : 1 ≤ b)
    (h : S'.s L ≤ S.s L - S.s L ^ b * (1 + S.s L) / b) : wb S' b L ≤ wb S b L := by
  rw [wb_eq_s, wb_eq_s]
  set s := S.s L
  set s' := S'.s L
  have hs := S.s_nonneg L
  have hs' := S'.s_nonneg L
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb
  -- the twisted side: `wb S′ ≤ b log(1 + s′)`
  have h1 : 0 ≤ Real.log (1 + S'.s (b * L)) := Real.log_nonneg (by linarith [S'.s_nonneg (b * L)])
  -- the untwisted side: `log(1 + s(bL)) ≤ s(bL) ≤ s^b`
  have h2 : Real.log (1 + S.s (b * L)) ≤ s ^ b := by
    have hx := S.s_nonneg (b * L)
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + S.s (b * L) by linarith)
    have hm := s_mul_le S b L hb
    linarith
  -- `log(1 + s) − log(1 + s′) ≥ (s − s′)/(1 + s) ≥ s^b / b`
  have h3 : (s - s') / (1 + s) ≤ Real.log (1 + s) - Real.log (1 + s') := by
    rw [← Real.log_div (by linarith) (by linarith)]
    have hpos : 0 < (1 + s) / (1 + s') := div_pos (by linarith) (by linarith)
    have := Real.one_sub_inv_le_log_of_pos hpos
    rw [inv_div] at this
    have h1s : (1 + s) ≠ 0 := by linarith
    have e : 1 - (1 + s') / (1 + s) = (s - s') / (1 + s) := by
      rw [eq_div_iff h1s, sub_mul, div_mul_cancel₀ _ h1s]; ring
    linarith
  have h4 : s ^ b / b ≤ (s - s') / (1 + s) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    have : s ^ b * (1 + s) / b ≤ s - s' := by linarith
    rw [div_le_iff₀ (by linarith)] at this
    linarith
  have h5 : s ^ b ≤ b * (Real.log (1 + s) - Real.log (1 + s')) := by
    have := h4.trans h3
    rw [div_le_iff₀ (by linarith)] at this
    linarith
  linarith

end Finite

/-! ## Two positive kernels -/

section Kernels

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  [MetricSpace X] [BorelSpace X] [CompactSpace X] [SecondCountableTopology X]

/-- **The excited weight of `T′` is below that of `T` at the period `L`**, eventually for the quadrature spectra:
the hypothesis of `wb_le_of_weight` for every pair of spectra the `k`-th quadrature matrices have. -/
def WeightBelow (T T' : K X) (h : NNKernel T) (h' : NNKernel T') (b L : ℕ) : Prop :=
  ∀ᶠ k in atTop, ∀ (S S' : Spectrum (Fin (Quad.shrink X k).size)),
    (∀ N, S.Z N = quadZ μ T h k N) → (∀ N, S'.Z N = quadZ μ T' h' k N) →
      S'.s L ≤ S.s L - S.s L ^ b * (1 + S.s L) / b

/-- **Less excited weight, less defect of winding, for two kernels**: `WeightBelow` gives `wind T′ ≤ wind T`. -/
theorem wind_le_of_weightBelow (T T' : K X) (h : NNKernel T) (h' : NNKernel T') (hT : Continuous (uncurry T))
    (hT' : Continuous (uncurry T')) (hpos : ∀ M, 0 < M → 0 < Zc μ T M) (hpos' : ∀ M, 0 < M → 0 < Zc μ T' M)
    {b L : ℕ} (hb : 1 ≤ b) (hL : 0 < L) (hw : WeightBelow (μ := μ) T T' h h' b L) :
    wind μ T' b L ≤ wind μ T b L := by
  have hne : ∀ (R : K X), (∀ M, 0 < M → 0 < Zc μ R M) → closed μ (List.replicate L R) ≠ 0 := by
    intro R hR h0
    have := hR L hL
    unfold Zc at this
    rw [h0] at this
    simp at this
  have hS := eventually_spectrum μ T h hT hL (hne T hpos)
  have hS' := eventually_spectrum μ T' h' hT' hL (hne T' hpos')
  refine le_of_tendsto_of_tendsto (tendsto_wb T' h' hT' hpos' hb hL) (tendsto_wb T h hT hpos hb hL) ?_
  filter_upwards [hS, hS', hw] with k hSk hSk' hwk
  obtain ⟨S, hZ⟩ := hSk
  obtain ⟨S', hZ'⟩ := hSk'
  have := wb_le_of_weight S S' hb (hwk S S' hZ hZ')
  unfold wb at this
  simp only [hZ, hZ'] at this
  exact this

end Kernels

/-! ## `ω ≤ 0` along the sheet -/

section Sheet

open YangMills.TorusLeaf YangMills.TorusLattice YangMills.TorusTwist YangMills.VortexBlock YangMills.SheetKernel
open scoped Matrix.Norms.Frobenius

variable {G : Gauge} {a j : Axis} {q : ℕ} [NeZero q] {z : G.El}

/-- The cyclic integrals of the twisted kernel along `j` are positive: each is a twisted partition function of a
torus. -/
lemma gtwHeat_Zc_pos (β : ℝ) (w : G.El) (i : Flat a) (ha : a ≠ j) (hi : i.val ≠ j) (x : Axis → Side) {M : ℕ}
    (hM : 0 < M) :
    0 < (closed (gtrans G j (rest j x))
      (List.replicate M (gtwHeat j (gsliceTwist j w i ha hi (y := rest j x) (-1)) β))).re := by
  set xM : Axis → Side := Function.update x j ⟨M, hM⟩ with hxM
  have hr : rest j xM = rest j x := by
    funext e
    simp [rest, hxM, e.property]
  have hj : ((xM j : ℕ+) : ℕ) = M := by simp [hxM]
  have e := xtwistZ_eq_sheet (x := xM) β w i ha hi (-1)
  have key : ∀ v v' : Flat j → Side, v' = v →
      (closed (gtrans G j v') (List.replicate ((xM j : ℕ+) : ℕ)
        (gtwHeat j (gsliceTwist j w i ha hi (y := v') (-1)) β))).re
      = (closed (gtrans G j v) (List.replicate M (gtwHeat j (gsliceTwist j w i ha hi (y := v) (-1)) β))).re := by
    intro v v' h
    subst v'
    rw [hj]
  rw [← key _ _ hr, ← e, Complex.ofReal_re]
  exact xtwistZ_pos xM _ β

/-- **The excited weight along the sheet**: `WeightBelow` for the twisted kernel `T_τ` against the untwisted
`T` of the cross-section `y`, at the period `L` (the instances of the leaf's metric topology supplied). -/
def SheetWeightBelow (G : Gauge) (j : Axis) (y : Flat j → Side) {β : ℝ} (hβ : 0 ≤ β)
    (τ : GSmallFace j y → G.El) (b L : ℕ) : Prop := by
  letI : @BorelSpace (GLeaf G j y) (MetricSpace.toPseudoMetricSpace (α := GLeaf G j y)).toUniformSpace.toTopologicalSpace (inferInstance : MeasurableSpace _) := borelGLeaf _
  letI : @SecondCountableTopology (GLeaf G j y) (MetricSpace.toPseudoMetricSpace (α := GLeaf G j y)).toUniformSpace.toTopologicalSpace := secondGLeaf _
  letI : @CompactSpace (GLeaf G j y) (MetricSpace.toPseudoMetricSpace (α := GLeaf G j y)).toUniformSpace.toTopologicalSpace := (inferInstance : CompactSpace (GLeaf G j y))
  exact WeightBelow (μ := gtrans G j y) (gheat j (G := G) (y := y) β) (gtwHeat j τ β) (gstep_positive j hβ)
    (gtwHeat_positive j τ hβ) b L

/-- **`ω ≤ 0` from the excited weight.** If along the sheet the twisted kernel `T_k` carries less excited weight
than `T` at the period `x_j` (`SheetWeightBelow`), then `ω_k ≤ 0`. On the way: `ω_k = wind(T_k) − wind(T)`, the
two winding defects along the sheet at the period `x_j`. -/
theorem twistDefect_nonpos {β : ℝ} (hβ : 0 ≤ β) (i : Flat a) (ha : a ≠ j) (hi : i.val ≠ j) (x x' : Axis → Side)
    (hrest : rest j x' = rest j x) {b : ℕ} (hb : 1 ≤ b) (hj : ((x' j : ℕ+) : ℕ) = b * ((x j : ℕ+) : ℕ))
    (k : ZMod q)
    (hw : SheetWeightBelow G j (rest j x) hβ (gsliceTwist j (z ^ k.val) i ha hi (y := rest j x) (-1)) b
      ((x j : ℕ+) : ℕ)) :
    twistDefect G q a β z i x x' b k ≤ 0 := by
  letI : @BorelSpace (GLeaf G j (rest j x)) (MetricSpace.toPseudoMetricSpace (α := GLeaf G j (rest j x))).toUniformSpace.toTopologicalSpace (inferInstance : MeasurableSpace _) := borelGLeaf _
  letI : @SecondCountableTopology (GLeaf G j (rest j x)) (MetricSpace.toPseudoMetricSpace (α := GLeaf G j (rest j x))).toUniformSpace.toTopologicalSpace := secondGLeaf _
  letI : @CompactSpace (GLeaf G j (rest j x)) (MetricSpace.toPseudoMetricSpace (α := GLeaf G j (rest j x))).toUniformSpace.toTopologicalSpace := (inferInstance : CompactSpace (GLeaf G j (rest j x)))
  set τ := gsliceTwist j (z ^ k.val) i ha hi (y := rest j x) (-1) with hτ
  -- the four traces
  have e1 := xtwistZ_eq_sheet (x := x) β (z ^ k.val) i ha hi (-1)
  have e2 := xtwistZ_eq_sheet (x := x') β (z ^ k.val) i ha hi (-1)
  have f1 := boxZ_eq_gZ (G := G) (x := x) j β
  have f2 := boxZ_eq_gZ (G := G) (x := x') j β
  have key : ∀ v v' : Flat j → Side, v' = v →
      (closed (gtrans G j v') (List.replicate ((x' j : ℕ+) : ℕ)
          (gtwHeat j (gsliceTwist j (z ^ k.val) i ha hi (y := v') (-1)) β))).re
        = (closed (gtrans G j v) (List.replicate (b * ((x j : ℕ+) : ℕ))
          (gtwHeat j (gsliceTwist j (z ^ k.val) i ha hi (y := v) (-1)) β))).re ∧
      (gZ G j v' β ((x' j : ℕ+) : ℕ)).re = (gZ G j v β (b * ((x j : ℕ+) : ℕ))).re := by
    intro v v' h
    subst v'
    rw [hj]
    exact ⟨rfl, rfl⟩
  have r1 : xtwistZ G x (xsheetTwist a (z ^ k.val) i (-1)) β
      = Zc (gtrans G j (rest j x)) (gtwHeat j τ β) ((x j : ℕ+) : ℕ) := by
    unfold Zc; rw [← e1, Complex.ofReal_re]
  have r2 : boxZ G x β = Zc (gtrans G j (rest j x)) (gheat j (G := G) (y := rest j x) β) ((x j : ℕ+) : ℕ) := by
    unfold Zc
    have h := congrArg Complex.re f1
    rw [Complex.ofReal_re] at h
    exact h
  have r3 : xtwistZ G x' (xsheetTwist a (z ^ k.val) i (-1)) β
      = Zc (gtrans G j (rest j x)) (gtwHeat j τ β) (b * ((x j : ℕ+) : ℕ)) := by
    unfold Zc; rw [← (key _ _ hrest).1, ← e2, Complex.ofReal_re]
  have r4 : boxZ G x' β
      = Zc (gtrans G j (rest j x)) (gheat j (G := G) (y := rest j x) β) (b * ((x j : ℕ+) : ℕ)) := by
    unfold Zc
    have h := congrArg Complex.re f2
    rw [Complex.ofReal_re] at h
    rw [h]
    exact (key _ _ hrest).2
  have hω : twistDefect G q a β z i x x' b k
      = wind (gtrans G j (rest j x)) (gtwHeat j τ β) b ((x j : ℕ+) : ℕ)
        - wind (gtrans G j (rest j x)) (gheat j (G := G) (y := rest j x) β) b ((x j : ℕ+) : ℕ) := by
    unfold twistDefect wind
    rw [r1, r2, r3, r4]
  rw [hω]
  have hpos : ∀ M, 0 < M → 0 < Zc (gtrans G j (rest j x)) (gheat j (G := G) (y := rest j x) β) M :=
    fun M hM => gZ_pos j β hβ hM
  have hpos' : ∀ M, 0 < M → 0 < Zc (gtrans G j (rest j x)) (gtwHeat j τ β) M :=
    fun M hM => gtwHeat_Zc_pos β (z ^ k.val) i ha hi x hM
  unfold SheetWeightBelow at hw
  have hw' : WeightBelow (μ := gtrans G j (rest j x)) (gheat j (G := G) (y := rest j x) β) (gtwHeat j τ β)
      (gstep_positive j hβ) (gtwHeat_positive j τ hβ) b ((x j : ℕ+) : ℕ) := hw
  have := wind_le_of_weightBelow (gheat j (G := G) (y := rest j x) β) (gtwHeat j τ β) (gstep_positive j hβ)
    (gtwHeat_positive j τ hβ) (gheat_cont j β) (gtwHeat_cont j τ β) hpos hpos' hb (x j).pos hw'
  linarith

/-- With `ω_k ≤ 0`, the sheet's input of `FamilyVortexTwists` holds with room. -/
lemma twistDefect_le_of_nonpos {ω M : ℝ} (hω : ω ≤ 0) (hM : 0 ≤ M) : ω ≤ M := hω.trans hM

end Sheet

end YangMills.SheetPurity
