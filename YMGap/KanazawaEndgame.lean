import YMGap.KanazawaTheorem2

/-!
# The endgame of the Tomboulis–Yaffe chain, repaired: the inequality for every gauge group (2026-11-18)

Tom, 2026-11-18: "okay yeah keep pushing".

`KanazawaTheorem2` closed the chain at the filled plane `n × n` with Kanazawa's (40), the closing
`|⟨(1 − F⁰[V]) W(n × n)⟩| ≤ 1 − ⟨F⁰⟩`; that closing is false for `Q8` (the docstring of `DeficitClosing`), so the
nonabelian inequality was left with a closing constant as its input (`kanazawa_theorem2_with`). This module removes the
input. The chain stops one doubling early, at the half-filled plane `n × L`:

* **`rect_half`**: `W(n × L) = (1/d) tr(Q₀ S Q_L⁻¹ S⁻¹)`, the winding loops `Q₀`, `Q_L` at times `0` and `L` (both on the
  shared links of the reflection) and the time segment `S` from `0` to `L`.
* **`half_schwarz`**: one Schwarz step with the entries of `Q₀` and `Q_L⁻¹` as the coefficients (`Σ |c|² = 1`):
  `|E[O · W(n × L)]|² ≤ Re E[O · conj (O ∘ θ) · ‖tr P‖²]`. The segment and its mirror image close to the Polyakov loop
  `P` (`seg_reflect`, `poly_eq`, `sum_quad`).
* **`re_deficit_poly_le`**: for `O = 1 − F⁰[V]`, `Re E[O conj (O ∘ θ) ‖tr P‖²] ≤ d² (1 − ⟨F⁰⟩)`. The mirror vortex merges
  with `V` (`integral_deficit_reflected_pair`; every central twist multiplies a holonomy by a power of the centre, so
  `‖tr P‖²` is left alone, `trSq_linkTwist`); exchanging time and `i` turns `P` into the winding loop `Q₀`
  (`integral_deficit_poly_swap`); the vortex moves to time `0` (`integral_deficit_time_zero`); and `‖tr Q₀‖² ∈ [0, d²]`,
  a function of the shared links, is a weight in a reflected expectation (`shared_weight`, `re_deficit_wind_le`).
* **`deficit_chain_half`, `deficit_area_law`**: the chain to `n × L` and the area law
  `|⟨(1 − F⁰[V]) W(R × T)⟩| ≤ (d² (1 − ⟨F⁰⟩))^{RT/n²}`.
* **`tomboulis_yaffe`**: `|⟨W(R × T)⟩| ≤ ((d²)^{RT/n²} + 1) (1 − ⟨F⁰⟩)^{RT/n²}` for every gauge group with a scalar
  centre element of order `q ≥ 2`, every `β`, and every `R × T` with `n = 2^p R = 2^{q'} T`, `q' ≥ 1`. For an abelian
  group `kanazawa_theorem2_comm` has the constant `2`; here `d²` pays for the twist eaters the `Q8` count found.

What it does not give: a bound on `1 − ⟨F⁰⟩` (the vortex free energy). The inequality is an area law for the Wilson
loop exactly when the vortex free energy is bounded away from `1` uniformly in the volume, and that is the
Tomboulis–Yaffe open problem, not touched here.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills

open MeasureTheory
open scoped BigOperators ComplexConjugate

/-! ## A weight on the shared links in a reflected expectation -/

namespace WilsonReflection

variable {g : GaugeGroup} {l : ℕ+} {haar : Measure g.image} (R : WilsonReflection g l haar)

/-- **A weight on the shared links**: for a function `0 ≤ c ≤ M` of the shared part, `E[c · B(pos) · conj B(neg)]`
is real and lies in `[0, M · Re E[B(pos) conj B(neg)]]`. -/
theorem shared_weight [IsProbabilityMeasure haar] [IsFiniteMeasure R.νShared] [IsFiniteMeasure R.νHalf]
    (β Mh : ℝ) (hM : ∀ x, |R.halfEnergy x| ≤ Mh) (c : R.Shared → ℝ) (hc : Measurable c) (hc0 : ∀ x, 0 ≤ c x)
    (M : ℝ) (hcM : ∀ x, c x ≤ M) (B : R.Shared × R.Half → ℂ) (hB : Measurable B) (CB : ℝ)
    (hBC : ∀ z, ‖B z‖ ≤ CB) :
    (∫ U : Configuration g l, ((c (R.pos U).1 : ℝ) : ℂ) * B (R.pos U) * conj (B (R.neg U))
        ∂wilsonLaw g l β haar).im = 0 ∧
    0 ≤ (∫ U : Configuration g l, ((c (R.pos U).1 : ℝ) : ℂ) * B (R.pos U) * conj (B (R.neg U))
        ∂wilsonLaw g l β haar).re ∧
    (∫ U : Configuration g l, ((c (R.pos U).1 : ℝ) : ℂ) * B (R.pos U) * conj (B (R.neg U))
        ∂wilsonLaw g l β haar).re
      ≤ M * (∫ U : Configuration g l, B (R.pos U) * conj (B (R.neg U)) ∂wilsonLaw g l β haar).re := by
  set f : R.Shared × R.Half → ℂ := fun z => ((c z.1 : ℝ) : ℂ) * B z with hfdef
  have hfm : Measurable f := (Complex.measurable_ofReal.comp (hc.comp measurable_fst)).mul hB
  have hfC : ∀ z, ‖f z‖ ≤ |M| * |CB| := fun z => by
    rw [hfdef, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hc0 z.1)]
    exact mul_le_mul ((hcM z.1).trans (le_abs_self M)) ((hBC z).trans (le_abs_self CB)) (norm_nonneg _)
      (abs_nonneg M)
  have hhalf : ∀ x₀, R.halfInt β f x₀ = ((c x₀ : ℝ) : ℂ) * R.halfInt β B x₀ := fun x₀ => by
    unfold halfInt
    rw [← integral_const_mul]
    congr 1
    funext x₁
    simp only [hfdef]
    ring
  have hΦm : Measurable fun x₀ => ‖R.halfInt β B x₀‖ := (R.measurable_halfInt β hB).norm
  set D : ℝ := |CB| * Real.exp (|β| * Mh) * (R.νHalf).real Set.univ with hD
  have hΦb : ∀ x₀, ‖R.halfInt β B x₀‖ ≤ D := fun x₀ =>
    (R.norm_halfInt_le β Mh hM (fun z => (hBC z).trans (le_abs_self CB)) x₀)
  have hI : ∫ U : Configuration g l, f (R.pos U) * conj (B (R.neg U)) ∂wilsonLaw g l β haar
      = (((wilsonZ l β haar)⁻¹ * ∫ x₀, c x₀ * ‖R.halfInt β B x₀‖ ^ 2 ∂(R.νShared) : ℝ) : ℂ) := by
    rw [R.integral_pos_neg β f B hfm hB _ _ hfC hBC]
    simp_rw [hhalf, mul_assoc, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul]
    rw [integral_complex_ofReal, ← Complex.ofReal_mul]
  have hsq : ∀ x₀, ‖R.halfInt β B x₀‖ ^ 2 ≤ D ^ 2 := fun x₀ =>
    pow_le_pow_left₀ (norm_nonneg _) (hΦb x₀) 2
  have hint1 : Integrable (fun x₀ => c x₀ * ‖R.halfInt β B x₀‖ ^ 2) (R.νShared) :=
    Integrable.of_bound (hc.mul (hΦm.pow_const 2)).aestronglyMeasurable (|M| * D ^ 2) (ae_of_all _ fun x₀ => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hc0 x₀), abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul ((hcM x₀).trans (le_abs_self M)) (hsq x₀) (sq_nonneg _) (abs_nonneg _))
  have hint2 : Integrable (fun x₀ => ‖R.halfInt β B x₀‖ ^ 2) (R.νShared) :=
    Integrable.of_bound (hΦm.pow_const 2).aestronglyMeasurable (D ^ 2) (ae_of_all _ fun x₀ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hsq x₀)
  have hZ : 0 < wilsonZ l β haar := integral_exp_pos (integrable_wilsonWeight (l := l) β haar)
  refine ⟨?_, ?_, ?_⟩
  · show (∫ U : Configuration g l, f (R.pos U) * conj (B (R.neg U)) ∂wilsonLaw g l β haar).im = 0
    rw [hI, Complex.ofReal_im]
  · show 0 ≤ (∫ U : Configuration g l, f (R.pos U) * conj (B (R.neg U)) ∂wilsonLaw g l β haar).re
    rw [hI, Complex.ofReal_re]
    exact mul_nonneg (inv_nonneg.mpr hZ.le) (integral_nonneg fun x₀ => mul_nonneg (hc0 x₀) (sq_nonneg _))
  · show (∫ U : Configuration g l, f (R.pos U) * conj (B (R.neg U)) ∂wilsonLaw g l β haar).re ≤ _
    rw [hI, Complex.ofReal_re, R.re_integral_pos_neg_self β B hB CB hBC]
    have hmono := integral_mono hint1 (hint2.const_mul M)
      (fun x₀ => mul_le_mul_of_nonneg_right (hcM x₀) (sq_nonneg _))
    rw [integral_const_mul] at hmono
    calc (wilsonZ l β haar)⁻¹ * ∫ x₀, c x₀ * ‖R.halfInt β B x₀‖ ^ 2 ∂(R.νShared)
        ≤ (wilsonZ l β haar)⁻¹ * (M * ∫ x₀, ‖R.halfInt β B x₀‖ ^ 2 ∂(R.νShared)) :=
          mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hZ.le)
      _ = _ := by ring

end WilsonReflection

variable {g : GaugeGroup} {l : ℕ+} {L : ℕ}

/-- **A weight on the shared links, on the public lattice**: for `0 ≤ c ≤ M` reading only the shared links and `B`
reading only the shared and positive links, `E[c · B · conj (B ∘ θ)]` is real and in `[0, M · Re E[B · conj (B ∘ θ)]]`. -/
theorem shared_weight_wilsonLaw (hL : l.val = 2 * L) (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsInvInvariant] (β : ℝ) (c : Configuration g l → ℝ)
    (hcl : ∀ U V : Configuration g l, (∀ e, IsFixedLink L e → U e = V e) → c U = c V) (hcm : Measurable c)
    (hc0 : ∀ U, 0 ≤ c U) (M : ℝ) (hcM : ∀ U, c U ≤ M) (B : Configuration g l → ℂ) (hBl : HalfLocal L B)
    (hBm : Measurable B) (CB : ℝ) (hBC : ∀ U, ‖B U‖ ≤ CB) :
    (∫ U, ((c U : ℝ) : ℂ) * B U * conj (B (reflectConfig U)) ∂wilsonLaw g l β haar).im = 0 ∧
    0 ≤ (∫ U, ((c U : ℝ) : ℂ) * B U * conj (B (reflectConfig U)) ∂wilsonLaw g l β haar).re ∧
    (∫ U, ((c U : ℝ) : ℂ) * B U * conj (B (reflectConfig U)) ∂wilsonLaw g l β haar).re
      ≤ M * (∫ U, B U * conj (B (reflectConfig U)) ∂wilsonLaw g l β haar).re := by
  haveI : IsFiniteMeasure (wilsonReflection hL haar).νShared :=
    inferInstanceAs (IsFiniteMeasure (Measure.pi fun _ : FixedIdx l L => haar))
  haveI : IsFiniteMeasure (wilsonReflection hL haar).νHalf :=
    inferInstanceAs (IsFiniteMeasure (Measure.pi fun _ : PosIdx l L => haar))
  let one : PosIdx l L → g.image := fun _ => 1
  have h := (wilsonReflection hL haar).shared_weight β (2 * (Fintype.card (Site l × Directions) : ℝ))
    abs_halfEnergy_le (fun x₀ => c (glueHalf (L := L) (x₀, one)))
    (hcm.comp (measurable_glueHalf.comp (measurable_id.prodMk measurable_const))) (fun x₀ => hc0 _) M
    (fun x₀ => hcM _) (fun z => B (glueHalf (L := L) z)) (hBm.comp measurable_glueHalf) CB (fun z => hBC _)
  have hsh : ∀ (U : Configuration g l) (e : Site l × Axis), IsFixedLink L e →
      glueHalf (L := L) ((fun f : FixedIdx l L => U f.1), one) e = U e := fun U e he => by
    rw [glueHalf_fixed _ he]
  have e1 : ∀ U : Configuration g l, ((c U : ℝ) : ℂ) * B U * conj (B (reflectConfig U))
      = ((c (glueHalf (L := L) ((fun f : FixedIdx l L => U f.1), one)) : ℝ) : ℂ)
        * B (glueHalf (L := L) (fun f => U f.1, fun p => U p.1))
        * conj (B (glueHalf (L := L) (fun f => U f.1, fun p => reflectConfig U p.1))) := fun U => by
    rw [hcl U _ fun e he => (hsh U e he).symm, hBl U _ fun e he => (glueHalf_restrict U e he).symm,
      hBl (reflectConfig U) _ fun e he => (glueHalf_restrict_reflect hL U e he).symm]
  have e2 : ∀ U : Configuration g l, B U * conj (B (reflectConfig U))
      = B (glueHalf (L := L) (fun f => U f.1, fun p => U p.1))
        * conj (B (glueHalf (L := L) (fun f => U f.1, fun p => reflectConfig U p.1))) := fun U => by
    rw [hBl U _ fun e he => (glueHalf_restrict U e he).symm,
      hBl (reflectConfig U) _ fun e he => (glueHalf_restrict_reflect hL U e he).symm]
  simp_rw [e1, e2]
  exact h

/-! ## The half-filled rectangle and the Schwarz step with both legs as coefficients -/

namespace KanazawaEndgame

open YangMills.FluxSectors YangMills.VortexMerge YangMills.WilsonDoubling YangMills.VortexChain
  YangMills.KanazawaTheorem2

/-- The winding loop in the direction `i` through `x`. -/
abbrev wind (i : Axis) (x : Site l) (U : Configuration g l) : g.core.El :=
  YM.Lattice.travel (K := g.core.El) U x (List.replicate l.val (YM.Lattice.posDir i))

/-- The time segment of length `L` from the origin. -/
abbrev seg (L : ℕ) (U : Configuration g l) : g.core.El :=
  YM.Lattice.travel (K := g.core.El) U 0 (List.replicate L (YM.Lattice.posDir timeAxis))

/-- The Polyakov loop through the origin. -/
abbrev poly (U : Configuration g l) : g.core.El := wind timeAxis 0 U

lemma trace_mul4 {n : ℕ} (A B C D : Matrix (Fin n) (Fin n) ℂ) :
    (A * B * C * D).trace = ∑ α, ∑ β, ∑ γ, ∑ δ, A α β * B β γ * C γ δ * D δ α := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun α _ => ?_
  calc ∑ δ, ∑ γ, ∑ β, A α β * B β γ * C γ δ * D δ α
      = ∑ δ, ∑ β, ∑ γ, A α β * B β γ * C γ δ * D δ α :=
        Finset.sum_congr rfl fun δ _ => Finset.sum_comm
    _ = ∑ β, ∑ δ, ∑ γ, A α β * B β γ * C γ δ * D δ α := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun β _ => Finset.sum_comm

/-- **The half-filled rectangle** `l × L` is `(1/d) tr(Q₀ S Q_L⁻¹ S⁻¹)`: the winding loops at times `0` and `L` and the
time segment from `0` to `L`. -/
lemma rect_half (i : Axis) (U : Configuration g l) :
    rect U 0 i timeAxis l.val L
      = (g.core.mat (wind i 0 U * seg L U * (wind i (L • YM.Lattice.step timeAxis) U)⁻¹ * (seg L U)⁻¹)).trace
        / g.core.repDim := by
  have hdown : YM.Lattice.travel (K := g.core.El) U (L • YM.Lattice.step timeAxis)
      (List.replicate L (YM.Lattice.negDir timeAxis)) = (seg L U)⁻¹ := by
    have h := YM.Lattice.travel_reverse (R := ZMod l.val) (K := g.core.El)
      (List.replicate L (YM.Lattice.posDir timeAxis)) U 0
    rw [stop_replicate, zero_add, YM.Lattice.Step.vec_pos] at h
    rw [← h]
    simp [YM.Lattice.reverse, List.reverse_replicate, List.map_replicate]
  unfold rect YangMills.TomboulisYaffe.wilsonRect YangMills.TomboulisYaffe.rectWalk
  rw [YM.Lattice.travel_append, YM.Lattice.travel_append, YM.Lattice.travel_append]
  simp only [YM.Lattice.stop_append, stop_replicate, YM.Lattice.Step.vec_pos, YM.Lattice.Step.vec_neg,
    nsmul_side, smul_neg, add_zero, neg_zero, zero_add]
  rw [travel_winding_back U (L • YM.Lattice.step timeAxis) i, hdown]

lemma seg_pos (hL : l.val = 2 * L) :
    ∀ e ∈ usedLinks (0 : Site l) (List.replicate L (YM.Lattice.posDir timeAxis)), IsPosLink L e := by
  intro e he
  obtain ⟨k, hk, rfl⟩ := mem_usedLinks_replicate he
  rw [used_pos]
  have h : ((0 : Site l) + k • (YM.Lattice.posDir timeAxis).vec : Site l) timeAxis = ((k : ℕ) : ZMod l.val) := by
    simp
  have hv := timeVal_of_coord _ k (by omega) h
  unfold IsPosLink
  rw [if_pos rfl, hv]
  exact hk

lemma wind_fixed_L (hL : l.val = 2 * L) {i : Axis} (hi : i ≠ timeAxis) :
    ∀ e ∈ usedLinks (L • YM.Lattice.step timeAxis : Site l) (List.replicate l.val (YM.Lattice.posDir i)),
      IsFixedLink L e := by
  intro e he
  obtain ⟨k, -, rfl⟩ := mem_usedLinks_replicate he
  rw [used_pos]
  refine ⟨hi, Or.inr ?_⟩
  have h : ((L • YM.Lattice.step timeAxis : Site l) + k • (YM.Lattice.posDir i).vec : Site l) timeAxis
      = ((L : ℕ) : ZMod l.val) := by
    simp [Ne.symm hi]
  exact timeVal_of_coord _ L (by have := L_pos hL; omega) h

/-- The reflection of the time segment is the segment from `L` to `2L`, walked backwards. -/
lemma seg_reflect (hL : l.val = 2 * L) (U : Configuration g l) :
    seg L (reflectConfig U)
      = (YM.Lattice.travel (K := g.core.El) U (L • YM.Lattice.step timeAxis)
          (List.replicate L (YM.Lattice.posDir timeAxis)))⁻¹ := by
  unfold seg
  rw [travel_reflectConfig, reflectSite_of_time_zero (by simp), List.map_replicate, flipT_pos_time]
  have h := YM.Lattice.travel_reverse (R := ZMod l.val) (K := g.core.El)
    (List.replicate L (YM.Lattice.posDir timeAxis)) U (L • YM.Lattice.step timeAxis)
  have hstop : YM.Lattice.stop (L • YM.Lattice.step timeAxis : Site l) (List.replicate L (YM.Lattice.posDir timeAxis))
      = 0 := by
    rw [stop_replicate, YM.Lattice.Step.vec_pos, ← add_nsmul, show L + L = l.val by omega, nsmul_side]
  rw [hstop] at h
  rw [← h]
  simp [YM.Lattice.reverse, List.reverse_replicate, List.map_replicate]

/-- The Polyakov loop is the segment followed by the segment from `L` to `2L`. -/
lemma poly_eq (hL : l.val = 2 * L) (U : Configuration g l) :
    poly U = seg L U * YM.Lattice.travel (K := g.core.El) U (L • YM.Lattice.step timeAxis)
      (List.replicate L (YM.Lattice.posDir timeAxis)) := by
  have hrep : List.replicate l.val (YM.Lattice.posDir timeAxis)
      = List.replicate L (YM.Lattice.posDir timeAxis) ++ List.replicate L (YM.Lattice.posDir timeAxis) := by
    rw [← List.replicate_add, show L + L = l.val by omega]
  unfold poly wind seg
  rw [hrep, YM.Lattice.travel_append, stop_replicate, YM.Lattice.Step.vec_pos, zero_add]

lemma entry_inv (u : g.core.El) (a b : Fin g.core.repDim) :
    g.core.mat u⁻¹ a b = conj (g.core.mat u b a) := by
  rw [YM.Gauge.mat_inv, Matrix.star_apply]
  rfl

lemma continuous_entry_inv (w : YM.Lattice.Walk) (y : Site l) (a b : Fin g.core.repDim) :
    Continuous fun U : Configuration g l => g.core.mat (YM.Lattice.travel (K := g.core.El) U y w)⁻¹ a b := by
  simp_rw [entry_inv]
  exact Complex.continuous_conj.comp (continuous_entry w y b a)

lemma sum_quad {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℂ) :
    ∑ p : (Fin n × Fin n) × (Fin n × Fin n),
        X p.1.2 p.2.1 * Y p.2.1 p.1.2 * (conj (X p.1.1 p.2.2) * conj (Y p.2.2 p.1.1))
      = (X * Y).trace * conj (X * Y).trace := by
  calc _ = ∑ α, ∑ β, ∑ γ, ∑ δ, X β γ * Y γ β * (conj (X α δ) * conj (Y δ α)) := by
          simp only [Fintype.sum_prod_type]
    _ = ∑ α, ∑ δ, ∑ β, ∑ γ, X β γ * Y γ β * (conj (X α δ) * conj (Y δ α)) :=
          Finset.sum_congr rfl fun α _ => (Finset.sum_congr rfl fun β _ => Finset.sum_comm).trans Finset.sum_comm
    _ = _ := by
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, map_sum, map_mul, Finset.sum_mul,
            Finset.mul_sum]

lemma sum_entry_sq_inv (u : g.core.El) :
    ∑ α, ∑ β, ‖g.core.mat u⁻¹ α β‖ ^ 2 = g.core.repDim := sum_norm_sq g.core u⁻¹

/-- **The Schwarz step with both legs as coefficients.** On the lattice of side `2L`, for a bounded measurable `O`
of the shared and positive links: `|E[O · W(l × L)]|² ≤ Re E[O · conj (O ∘ θ) · ‖tr P‖²]`, `P` the Polyakov loop
through the origin. The two winding loops at times `0` and `L` are the coefficients (`Σ |c|² = 1`); the time segment
and its reflection close to the Polyakov loop. -/
theorem half_schwarz (hL : l.val = 2 * L) (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsInvInvariant] (β : ℝ) {i : Axis} (hi : i ≠ timeAxis) (O : Configuration g l → ℂ)
    (hOl : HalfLocal L O) (hOm : Measurable O) (C : ℝ) (hOC : ∀ U, ‖O U‖ ≤ C) :
    ‖∫ U, O U * rect U 0 i timeAxis l.val L ∂wilsonLaw g l β haar‖ ^ 2
      ≤ (∫ U, O U * conj (O (reflectConfig U)) * ((‖(g.core.mat (poly U)).trace‖ ^ 2 : ℝ) : ℂ)
          ∂wilsonLaw g l β haar).re := by
  haveI := isProbabilityMeasure_wilsonLaw (l := l) β haar
  have hd0 : (0 : ℝ) < (g.core.repDim : ℝ) := by exact_mod_cast g.core.dimPos
  have hdC : ((g.core.repDim : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hd0.ne'
  have hC : 0 ≤ C := (norm_nonneg _).trans (hOC fun _ => 1)
  set yL : Site l := L • YM.Lattice.step timeAxis with hyL
  let c : (Fin g.core.repDim × Fin g.core.repDim) × (Fin g.core.repDim × Fin g.core.repDim) →
      Configuration g l → ℂ := fun p U =>
    g.core.mat (wind i 0 U) p.1.1 p.1.2 * g.core.mat (wind i yL U)⁻¹ p.2.1 p.2.2 / (g.core.repDim : ℂ)
  let A : (Fin g.core.repDim × Fin g.core.repDim) × (Fin g.core.repDim × Fin g.core.repDim) →
      Configuration g l → ℂ := fun p U =>
    O U * g.core.mat (seg L U) p.1.2 p.2.1 * g.core.mat (seg L U)⁻¹ p.2.2 p.1.1
  have hcl : ∀ p, SharedLocal L (c p) := fun p U V h => by
    simp only [c, wind]
    rw [YangMills.WilsonDoubling.travel_congr (K := g.core.El) (U := U) (V := V) 0 _
        fun e he => h e (bottom_fixed hi (x := 0) (by simp) l.val e he),
      YangMills.WilsonDoubling.travel_congr (K := g.core.El) (U := U) (V := V) yL _
        fun e he => h e (wind_fixed_L hL hi e he)]
  have hAl : ∀ p, HalfLocal L (A p) := fun p U V h => by
    simp only [A, seg]
    rw [hOl U V h, YangMills.WilsonDoubling.travel_congr (K := g.core.El) (U := U) (V := V) 0 _
      fun e he => h e (Or.inr (seg_pos hL e he))]
  have hcm : ∀ p, Measurable (c p) := fun p =>
    (((continuous_entry _ 0 p.1.1 p.1.2).mul (continuous_entry_inv _ yL p.2.1 p.2.2)).div_const _).measurable
  have hAm : ∀ p, Measurable (A p) := fun p =>
    (hOm.mul (continuous_entry _ 0 p.1.2 p.2.1).measurable).mul (continuous_entry_inv _ 0 p.2.2 p.1.1).measurable
  have hK : ∀ U, ∑ p, ‖c p U‖ ^ 2 ≤ 1 := fun U => by
    refine le_of_eq ?_
    simp only [c, norm_div, norm_mul, Complex.norm_natCast, div_pow, mul_pow]
    rw [← Finset.sum_div, Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, sum_norm_sq, sum_entry_sq_inv]
    field_simp
  have hAC : ∀ p U, ‖A p U‖ ≤ C := fun p U => by
    simp only [A, norm_mul]
    calc ‖O U‖ * ‖g.core.mat (seg L U) p.1.2 p.2.1‖ * ‖g.core.mat (seg L U)⁻¹ p.2.2 p.1.1‖ ≤ C * 1 * 1 :=
          mul_le_mul (mul_le_mul (hOC U) (norm_entry_le_one _ _ _ _) (norm_nonneg _) hC)
            (norm_entry_le_one _ _ _ _) (norm_nonneg _) (by linarith)
      _ = C := by ring
  have hS := schwarz_sum_one hL haar β c A hcl hAl hcm hAm 1 C hK hAC
  have hLHS : ∀ U : Configuration g l, O U * rect U 0 i timeAxis l.val L = ∑ p, c p U * A p U := fun U => by
    rw [rect_half i U, YM.Gauge.mat_mul, YM.Gauge.mat_mul, YM.Gauge.mat_mul, trace_mul4]
    simp only [c, A, Fintype.sum_prod_type]
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun δ _ => ?_
    ring
  have hint : ∀ p, Integrable (fun U => A p U * conj (A p (reflectConfig U))) (wilsonLaw g l β haar) :=
    fun p => Integrable.of_bound
      (((hAm p).mul (Complex.continuous_conj.measurable.comp
        ((hAm p).comp measurable_reflectConfig))).aestronglyMeasurable) (C * C)
      (ae_of_all _ fun U => by
        rw [norm_mul, RCLike.norm_conj]
        exact mul_le_mul (hAC p U) (hAC p _) (norm_nonneg _) hC)
  have hpt : ∀ U : Configuration g l, ∑ p, A p U * conj (A p (reflectConfig U))
      = O U * conj (O (reflectConfig U)) * ((‖(g.core.mat (poly U)).trace‖ ^ 2 : ℝ) : ℂ) := by
    intro U
    have hq := sum_quad (g.core.mat (seg L U))
      (g.core.mat (YM.Lattice.travel (K := g.core.El) U yL (List.replicate L (YM.Lattice.posDir timeAxis))))
    rw [poly_eq hL U, YM.Gauge.mat_mul, Complex.ofReal_pow, ← Complex.mul_conj', ← hq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [A]
    rw [seg_reflect hL U, inv_inv, entry_inv, entry_inv, ← hyL]
    simp only [map_mul, Complex.conj_conj]
    ring
  have hRHS : 1 * ∑ p, (∫ U, A p U * conj (A p (reflectConfig U)) ∂wilsonLaw g l β haar).re
      = (∫ U, O U * conj (O (reflectConfig U)) * ((‖(g.core.mat (poly U)).trace‖ ^ 2 : ℝ) : ℂ)
          ∂wilsonLaw g l β haar).re := by
    rw [one_mul, ← Complex.re_sum, ← integral_finsetSum _ fun p _ => hint p]
    congr 1
    exact integral_congr_ae (ae_of_all _ hpt)
  rw [hRHS] at hS
  calc ‖∫ U, O U * rect U 0 i timeAxis l.val L ∂wilsonLaw g l β haar‖ ^ 2
      = ‖∫ U, ∑ p, c p U * A p U ∂wilsonLaw g l β haar‖ ^ 2 := by
        congr 3
        funext U
        rw [hLHS U]
    _ ≤ _ := hS

/-! ## The square of the trace of a loop, and what the vortex moves leave of it -/

/-- `‖tr U(w)‖²` for the walk `w` from `x`. -/
def trSq (x : Site l) (w : YM.Lattice.Walk) (U : Configuration g l) : ℝ :=
  ‖(g.core.mat (YM.Lattice.travel (K := g.core.El) U x w)).trace‖ ^ 2

lemma continuous_trSq (x : Site l) (w : YM.Lattice.Walk) : Continuous (trSq (g := g) x w) := by
  unfold trSq
  exact ((g.core.continuous_mat.comp (YM.Wilson.continuous_travel (G := g.core) w x)).matrix_trace.norm).pow 2

lemma trSq_nonneg (x : Site l) (w : YM.Lattice.Walk) (U : Configuration g l) : 0 ≤ trSq x w U := sq_nonneg _

lemma trSq_le (x : Site l) (w : YM.Lattice.Walk) (U : Configuration g l) :
    trSq x w U ≤ (g.core.repDim : ℝ) ^ 2 := by
  unfold trSq
  exact pow_le_pow_left₀ (norm_nonneg _) (YangMills.WilsonDoubling.norm_trace_le _ _) 2

/-- **A central twist multiplies every holonomy by a power of the centre element.** -/
lemma travel_linkTwist_central {z : g.image} (hc : ∀ h : g.image, z * h = h * z) (k : Site l × Axis → ℤ)
    (U : Configuration g l) :
    ∀ (w : YM.Lattice.Walk) (x : Site l), ∃ m : ℤ,
      YM.Lattice.travel (K := g.core.El) (linkTwist z k U) x w
        = (show g.core.El from z) ^ m * YM.Lattice.travel (K := g.core.El) U x w
  | [], x => ⟨0, by simp [YM.Lattice.travel]⟩
  | d :: w, x => by
    obtain ⟨m, hm⟩ := travel_linkTwist_central hc k U w (x + d.vec)
    have hcz : ∀ (n : ℤ) (h : g.core.El),
        (show g.core.El from z) ^ n * h = h * (show g.core.El from z) ^ n := fun n h =>
      YangMills.zpow_central hc n h
    rcases d with ⟨i, _ | _⟩
    · refine ⟨k (x, i) + m, ?_⟩
      have h1 : YM.Lattice.travel (K := g.core.El) (linkTwist z k U) x (⟨i, false⟩ :: w)
          = ((show g.core.El from z) ^ (k (x, i)) * (show g.core.El from U (x, i)))
            * YM.Lattice.travel (K := g.core.El) (linkTwist z k U) (x + YM.Lattice.Step.vec ⟨i, false⟩) w := rfl
      have h2 : YM.Lattice.travel (K := g.core.El) U x (⟨i, false⟩ :: w)
          = (show g.core.El from U (x, i))
            * YM.Lattice.travel (K := g.core.El) U (x + YM.Lattice.Step.vec ⟨i, false⟩) w := rfl
      rw [h1, h2, hm, zpow_add, mul_assoc, ← mul_assoc (show g.core.El from U (x, i)),
        ← hcz m (show g.core.El from U (x, i))]
      simp only [mul_assoc]
    · refine ⟨m - k (x - YM.Lattice.step i, i), ?_⟩
      have h1 : YM.Lattice.travel (K := g.core.El) (linkTwist z k U) x (⟨i, true⟩ :: w)
          = ((show g.core.El from z) ^ (k (x - YM.Lattice.step i, i))
              * (show g.core.El from U (x - YM.Lattice.step i, i)))⁻¹
            * YM.Lattice.travel (K := g.core.El) (linkTwist z k U) (x + YM.Lattice.Step.vec ⟨i, true⟩) w := rfl
      have h2 : YM.Lattice.travel (K := g.core.El) U x (⟨i, true⟩ :: w)
          = (show g.core.El from U (x - YM.Lattice.step i, i))⁻¹
            * YM.Lattice.travel (K := g.core.El) U (x + YM.Lattice.Step.vec ⟨i, true⟩) w := rfl
      rw [h1, h2, hm, mul_inv_rev, ← zpow_neg, mul_assoc,
        ← mul_assoc ((show g.core.El from z) ^ (-k (x - YM.Lattice.step i, i))), ← zpow_add, ← mul_assoc,
        ← hcz _ ((show g.core.El from U (x - YM.Lattice.step i, i)))⁻¹, mul_assoc, neg_add_eq_sub]

/-- **`‖tr U(w)‖²` is invariant under every central twist.** -/
lemma trSq_linkTwist {z : g.image} {ω : ℂ} (hz : IsScalar z ω) (k : Site l × Axis → ℤ) (x : Site l)
    (w : YM.Lattice.Walk) (U : Configuration g l) : trSq x w (linkTwist z k U) = trSq x w U := by
  obtain ⟨m, hm⟩ := travel_linkTwist_central hz.central k U w x
  have hmat : g.core.mat ((show g.core.El from z) ^ m)
      = (ω ^ m) • (1 : Matrix (Fin g.core.repDim) (Fin g.core.repDim) ℂ) := hz.zpow m
  unfold trSq
  rw [hm, YM.Gauge.mat_mul, hmat, Matrix.smul_mul, one_mul, Matrix.trace_smul, smul_eq_mul, norm_mul, norm_zpow,
    hz.norm_eq_one, one_zpow, one_mul]

/-! ## The bound `Re E[(1 − F⁰) conj ((1 − F⁰) ∘ θ) ‖tr P‖²] ≤ d² (1 − ⟨F⁰⟩)` -/

/-- **The deficit at the vortex and at its mirror image merge** past an observable that every central twist leaves
alone: `E[(1 − F⁰[V]) (1 − F⁰[V′]) X] = E[(1 − F⁰[V]) X]`, `V` at time `a < L` and `V′` at time `−a − 1`. -/
theorem integral_deficit_reflected_pair (hL : l.val = 2 * L) (β : ℝ) (haar : Measure g.image)
    [IsProbabilityMeasure haar] [haar.IsMulLeftInvariant] {z : g.image} {ω : ℂ} (hz : IsScalar z ω) {q : ℕ}
    [NeZero q] (hωq : ω ^ q = 1) {i : Axis} (hi : i ≠ timeAxis) (s₁ : ZMod l.val) (a : ℕ) (haL : a < L)
    (X : Configuration g l → ℂ) (hX : Measurable X) {C : ℝ} (hXC : ∀ U, ‖X U‖ ≤ C)
    (hinv : ∀ (k : Site l × Axis → ℤ) (U : Configuration g l), X (linkTwist z k U) = X U) :
    ∫ U, deficitObs β ω q (sheet i s₁ (a : ZMod l.val)) U * deficitObs β ω q (sheet i s₁ (-(a : ZMod l.val) - 1)) U
        * X U ∂wilsonLaw g l β haar
      = ∫ U, deficitObs β ω q (sheet i s₁ (a : ZMod l.val)) U * X U ∂wilsonLaw g l β haar := by
  set V := sheet (l := l) i s₁ (a : ZMod l.val) with hV
  set V' := sheet (l := l) i s₁ (-(a : ZMod l.val) - 1) with hV'
  set μ := slabs (l := l) i s₁ (-(a : ZMod l.val) - 1) (2 * a + 1) with hμ
  have hmove : V = V' + plaqCoboundary μ := by
    rw [hV, hV', hμ, ← sheet_move hi]
    congr 1
    push_cast
    ring
  have hdisj : ∀ p, V' p = 0 ∨ (V' + plaqCoboundary μ) p = 0 := by
    rw [← hmove]
    intro p
    refine sheet_disjoint ?_ p
    intro h
    apply zmod_ne_zero_of_lt (l := l) (u := 2 * (a : ℤ) + 1) (by omega) (by omega)
    push_cast
    linear_combination -h
  have hinv' : ∀ (j : ℤ) (U : Configuration g l), X (linkTwist z (j • μ) U) = X U := fun j U => hinv _ U
  have hmerge := integral_deficit_mul_deficit β haar hz hωq V' μ hdisj X hX hXC hinv'
  rw [← hmove] at hmerge
  have hback := integral_deficit_coboundary β haar hz q V' μ X hX hXC hinv'
  rw [← hmove] at hback
  calc _ = ∫ U, deficitObs β ω q V' U * deficitObs β ω q V U * X U ∂wilsonLaw g l β haar := by
        congr 1
        funext U
        ring
    _ = _ := by rw [hmerge, ← hback]

lemma travel_pull_replicate (σ : Equiv.Perm Axis) (U : YM.Wilson.Config g.core l) (a : Axis) (n : ℕ) :
    YM.Lattice.travel (K := g.core.El) (YM.Lattice.pull (K := g.core.El) (perm σ) (0 : Site l) U) 0
        (List.replicate n (YM.Lattice.posDir a))
      = YM.Lattice.travel (K := g.core.El) U 0 (List.replicate n (YM.Lattice.posDir (σ a))) := by
  rw [YM.Lattice.travel_pull]
  simp [YM.Lattice.affine, List.map_replicate, YM.Lattice.Step.rotate, perm, YM.Lattice.posDir]

/-- **Exchanging time and `i`** carries the Polyakov loop to the winding loop in the direction `i` at time `0`, and the
vortex at (`b`, `a`) to (`a`, `b`). -/
theorem integral_deficit_poly_swap (β : ℝ) {z : g.image} {ω : ℂ} (hz : IsScalar z ω) {q : ℕ} [NeZero q]
    (hωq : ω ^ q = 1) (i : Axis) (b a : ZMod l.val) :
    ∫ U, deficitObs β ω q (sheet i b a) U
        * ((trSq 0 (List.replicate l.val (YM.Lattice.posDir timeAxis)) U : ℝ) : ℂ) ∂wilsonLaw g l β (coreHaar g)
      = ∫ U, deficitObs β ω q (sheet i a b) U
        * ((trSq 0 (List.replicate l.val (YM.Lattice.posDir i)) U : ℝ) : ℂ) ∂wilsonLaw g l β (coreHaar g) := by
  have hω := hz.norm_eq_one
  have hω0 := hz.ne_zero
  have hF := YM.Wilson.moment_pull (G := g.core) (n := l) β (perm (Equiv.swap i timeAxis)) 0
    (fun U : YM.Wilson.Config g.core l => deficitObs β ω q (sheet i b a) U
      * ((trSq 0 (List.replicate l.val (YM.Lattice.posDir timeAxis)) U : ℝ) : ℂ))
    (YM.Wilson.continuous_integrable β ((continuous_deficitObs β ω q _).mul
      (Complex.continuous_ofReal.comp (continuous_trSq _ _))))
  unfold YM.Wilson.moment at hF
  have hpt : ∀ U : YM.Wilson.Config g.core l,
      ((fun U : YM.Wilson.Config g.core l => deficitObs β ω q (sheet i b a) U
          * ((trSq 0 (List.replicate l.val (YM.Lattice.posDir timeAxis)) U : ℝ) : ℂ))
        ∘ YM.Lattice.pull (K := g.core.El) (perm (Equiv.swap i timeAxis)) (0 : Site l)) U
      = deficitObs β ω q (sheet i a b) U
        * ((trSq 0 (List.replicate l.val (YM.Lattice.posDir i)) U : ℝ) : ℂ) := fun U => by
    simp only [Function.comp_apply]
    rw [deficitObs_pull_sheet hω hω0 hωq β i]
    unfold trSq
    rw [travel_pull_replicate, Equiv.swap_apply_right]
  rw [law_coreHaar]
  exact hF.symm.trans (integral_congr_ae (ae_of_all _ hpt))

/-- **Moving the vortex to time `0`** past an observable that every central twist leaves alone. -/
theorem integral_deficit_time_zero (β : ℝ) (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsMulLeftInvariant] {z : g.image} {ω : ℂ} (hz : IsScalar z ω) {q : ℕ} [NeZero q] {i : Axis}
    (hi : i ≠ timeAxis) (s₁ c : ZMod l.val) (X : Configuration g l → ℂ) (hX : Measurable X) {C : ℝ}
    (hXC : ∀ U, ‖X U‖ ≤ C) (hinv : ∀ (k : Site l × Axis → ℤ) (U : Configuration g l), X (linkTwist z k U) = X U) :
    ∫ U, deficitObs β ω q (sheet i s₁ c) U * X U ∂wilsonLaw g l β haar
      = ∫ U, deficitObs β ω q (sheet i s₁ 0) U * X U ∂wilsonLaw g l β haar := by
  have h := integral_deficit_coboundary β haar hz q (sheet (l := l) i s₁ 0) (slabs i s₁ 0 c.val) X hX hXC
    (fun j U => hinv _ U)
  rw [← sheet_move hi, zero_add, ZMod.natCast_zmod_val] at h
  exact h

lemma norm_ofReal_trSq_le (x : Site l) (w : YM.Lattice.Walk) (U : Configuration g l) :
    ‖((trSq x w U : ℝ) : ℂ)‖ ≤ (g.core.repDim : ℝ) ^ 2 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (trSq_nonneg _ _ _)]
  exact trSq_le _ _ _

/-- **The winding loop at time `0` weighs the vortex at time `0` by at most `d²`**, by reflection positivity with the
winding loop as a weight on the shared links: `Re E[(1 − F⁰[V]) ‖tr Q₀‖²] ≤ d² · Re E[1 − F⁰[V]]`. -/
theorem re_deficit_wind_le (hL : l.val = 2 * L) (β : ℝ) (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsInvInvariant] [haar.IsMulLeftInvariant] {z : g.image} {ω : ℂ} (hz : IsScalar z ω) {q : ℕ} [NeZero q]
    (hωq : ω ^ q = 1) {i : Axis} (hi : i ≠ timeAxis) (s₁ : ZMod l.val) :
    (∫ U, deficitObs β ω q (sheet i s₁ 0) U * ((trSq 0 (List.replicate l.val (YM.Lattice.posDir i)) U : ℝ) : ℂ)
        ∂wilsonLaw g l β haar).re
      ≤ (g.core.repDim : ℝ) ^ 2 * (∫ U, deficitObs β ω q (sheet i s₁ 0) U ∂wilsonLaw g l β haar).re := by
  have hω := hz.norm_eq_one
  have hω0 := hz.ne_zero
  have hL0 := L_pos hL
  set c := trSq (g := g) (l := l) 0 (List.replicate l.val (YM.Lattice.posDir i)) with hc
  set B := deficitObs (g := g) (l := l) β ω q (sheet i s₁ 0) with hB
  have hBl : HalfLocal L B := halfLocal_deficitObs hL β ω q _ (by
    have h := sheet_half hL i s₁ (a := 0) hL0
    simpa only [Nat.cast_zero] using h)
  have hcl : ∀ U V : Configuration g l, (∀ e, IsFixedLink L e → U e = V e) → c U = c V := fun U V h => by
    simp only [hc, trSq]
    rw [YangMills.WilsonDoubling.travel_congr (K := g.core.El) (U := U) (V := V) 0 _
      fun e he => h e (bottom_fixed hi (x := (0 : Site l)) (by simp) l.val e he)]
  obtain ⟨-, -, hle⟩ := shared_weight_wilsonLaw hL haar β c hcl (continuous_trSq _ _).measurable
    (trSq_nonneg _ _) _ (trSq_le _ _) B hBl (continuous_deficitObs β ω q _).measurable _
    (norm_deficitObs_le hω β q _)
  have hconj : ∀ U : Configuration g l, conj (B (reflectConfig U)) = deficitObs β ω q (sheet i s₁ (-1)) U :=
    fun U => by
      have h := conj_deficitObs_reflect hω hω0 hωq β hi s₁ 0 U
      rwa [neg_zero, zero_sub] at h
  have hX := integral_deficit_reflected_pair hL β haar hz hωq hi s₁ 0 hL0 (fun U => ((c U : ℝ) : ℂ))
    (Complex.continuous_ofReal.comp (continuous_trSq _ _)).measurable (norm_ofReal_trSq_le _ _)
    (fun k U => by simp only [hc, trSq_linkTwist hz])
  have h1 := integral_deficit_reflected_pair hL β haar hz hωq hi s₁ 0 hL0 (fun _ => (1 : ℂ)) measurable_const
    (C := 1) (fun _ => by simp) (fun _ _ => rfl)
  simp only [Nat.cast_zero, neg_zero, zero_sub, mul_one] at hX h1
  have eX : ∫ U, ((c U : ℝ) : ℂ) * B U * conj (B (reflectConfig U)) ∂wilsonLaw g l β haar
      = ∫ U, B U * ((c U : ℝ) : ℂ) ∂wilsonLaw g l β haar := by
    rw [← hX]
    congr 1
    funext U
    rw [hconj U]
    ring
  have e1 : ∫ U, B U * conj (B (reflectConfig U)) ∂wilsonLaw g l β haar = ∫ U, B U ∂wilsonLaw g l β haar := by
    rw [← h1]
    congr 1
    funext U
    rw [hconj U]
  rw [eX, e1] at hle
  exact hle

lemma integral_deficitObs (haar : Measure g.image) [IsProbabilityMeasure haar] (β : ℝ) {ω : ℂ} (hω : ‖ω‖ = 1)
    (q : ℕ) [NeZero q] (n : Site l × Directions → ℤ) :
    ∫ U, deficitObs β ω q n U ∂wilsonLaw g l β haar = 1 - ∫ U, electricObs β ω q n 0 U ∂wilsonLaw g l β haar := by
  haveI := isProbabilityMeasure_wilsonLaw (l := l) β haar
  unfold deficitObs
  rw [integral_sub (integrable_const _)
    (integrable_of_bound haar β (continuous_electricObs β ω q n 0).measurable (norm_electricObs_le hω β q n 0)),
    integral_const, probReal_univ, one_smul]

/-- **The closing with the Polyakov loop**: on the lattice of side `2L`, for the vortex at time `a < L`,
`Re E[(1 − F⁰[V]) · conj ((1 − F⁰[V]) ∘ θ) · ‖tr P‖²] ≤ d² (1 − Re ⟨F⁰⟩)`. The mirror vortex merges with `V`; exchanging
time and `i` turns `P` into the winding loop `Q₀` on the shared links; the vortex moves to time `0` (a central twist
leaves `‖tr Q₀‖²` alone); and reflection positivity with `‖tr Q₀‖² ∈ [0, d²]` as a weight on the shared links. -/
theorem re_deficit_poly_le (hL : l.val = 2 * L) (β : ℝ) {z : g.image} {ω : ℂ} (hz : IsScalar z ω) {q : ℕ}
    [NeZero q] (hωq : ω ^ q = 1) {i : Axis} (hi : i ≠ timeAxis) (b : ZMod l.val) (a : ℕ) (haL : a < L) :
    (∫ U, deficitObs β ω q (sheet i b a) U * conj (deficitObs β ω q (sheet i b a) (reflectConfig U))
        * ((trSq 0 (List.replicate l.val (YM.Lattice.posDir timeAxis)) U : ℝ) : ℂ) ∂wilsonLaw g l β (coreHaar g)).re
      ≤ (g.core.repDim : ℝ) ^ 2
        * (1 - (∫ U, electricObs β ω q (sheet i 0 0) 0 U ∂wilsonLaw g l β (coreHaar g)).re) := by
  have hω := hz.norm_eq_one
  have hω0 := hz.ne_zero
  have hconj : ∀ U : Configuration g l, conj (deficitObs β ω q (sheet i b a) (reflectConfig U))
      = deficitObs β ω q (sheet i b (-(a : ZMod l.val) - 1)) U := fun U =>
    conj_deficitObs_reflect hω hω0 hωq β hi b (a : ZMod l.val) U
  simp_rw [hconj]
  rw [integral_deficit_reflected_pair hL β (coreHaar g) hz hωq hi b a haL
      (fun U => ((trSq 0 (List.replicate l.val (YM.Lattice.posDir timeAxis)) U : ℝ) : ℂ))
      (Complex.continuous_ofReal.comp (continuous_trSq _ _)).measurable (norm_ofReal_trSq_le _ _)
      (fun k U => by rw [trSq_linkTwist hz]),
    integral_deficit_poly_swap β hz hωq i b (a : ZMod l.val),
    integral_deficit_time_zero β (coreHaar g) hz hi (a : ZMod l.val) b
      (fun U => ((trSq 0 (List.replicate l.val (YM.Lattice.posDir i)) U : ℝ) : ℂ))
      (Complex.continuous_ofReal.comp (continuous_trSq _ _)).measurable (norm_ofReal_trSq_le _ _)
      (fun k U => by rw [trSq_linkTwist hz])]
  refine (re_deficit_wind_le hL β (coreHaar g) hz hωq hi (a : ZMod l.val)).trans (le_of_eq ?_)
  rw [integral_deficitObs (coreHaar g) β hω, integral_electric_sheet_shift (coreHaar g) β ω q hi 0 0 _ 0 0,
    Complex.sub_re, Complex.one_re]

/-! ## The chain to the half-filled plane, and the inequality for every gauge group -/

/-- **The closing at the half-filled plane**: `|⟨(1 − F⁰[V]) W(n × L)⟩|² ≤ d² (1 − Re ⟨F⁰⟩)`, for the vortex at time
`a < L`. -/
theorem deficit_half_closing (hL : l.val = 2 * L) (β : ℝ) {z : g.image} {ω : ℂ} (hz : IsScalar z ω) {q : ℕ}
    [NeZero q] (hωq : ω ^ q = 1) {i : Axis} (hi : i ≠ timeAxis) (b : ZMod l.val) (a : ℕ) (haL : a < L) :
    deficitLoop l (coreHaar g) β ω q i l.val L b (a : ZMod l.val) ^ 2
      ≤ (g.core.repDim : ℝ) ^ 2
        * (1 - (∫ U, electricObs β ω q (sheet i 0 0) 0 U ∂wilsonLaw g l β (coreHaar g)).re) := by
  have hω := hz.norm_eq_one
  unfold deficitLoop
  exact (half_schwarz hL (coreHaar g) β hi (deficitObs β ω q (sheet i b (a : ZMod l.val)))
    (halfLocal_deficitObs hL β ω q _ (sheet_half hL i b haL)) (continuous_deficitObs β ω q _).measurable _
    (norm_deficitObs_le hω β q _)).trans (re_deficit_poly_le hL β hz hωq hi b a haL)

/-- **The chain with the deficit carried through, stopped at the half-filled plane**: for `n = 2^p R = 2^{k+1} T`,
`|⟨(1 − F⁰[V]) W(R × T)⟩|^{2^{p+k+1}} ≤ d² (1 − Re ⟨F⁰⟩)`. -/
theorem deficit_chain_half (hL : l.val = 2 * L) (β : ℝ) {z : g.image} {ω : ℂ} (hz : IsScalar z ω) {q : ℕ}
    [NeZero q] (hωq : ω ^ q = 1) {i : Axis} (hi : i ≠ timeAxis) (p k R T a b : ℕ) (hR : 2 ^ p * R = l.val)
    (hT : 2 ^ (k + 1) * T = l.val) (haT : a < T) (hbR : b < R) :
    deficitLoop l (coreHaar g) β ω q i R T (b : ZMod l.val) (a : ZMod l.val) ^ (2 ^ (p + (k + 1)))
      ≤ (g.core.repDim : ℝ) ^ 2
        * (1 - (∫ U, electricObs β ω q (sheet i 0 0) 0 U ∂wilsonLaw g l β (coreHaar g)).re) := by
  have hkT : 2 ^ k * T = L := by
    have : 2 ^ (k + 1) * T = 2 * (2 ^ k * T) := by rw [pow_succ]; ring
    omega
  have hTL : T ≤ L := hkT ▸ Nat.le_mul_of_pos_left T (by positivity)
  have h2 := deficit_space_iter hL β hz hωq hi R T b hbR (a : ZMod l.val) p hR.le
  rw [hR] at h2
  set b' : ZMod l.val := ((b + (l.val - R) : ℕ) : ZMod l.val) with hb'
  have h1 := deficit_time_iter hL β hz hωq hi l.val T a haT b' k (by omega)
  rw [hkT] at h1
  have h0 := deficit_half_closing hL β hz hωq hi b' (a + (L - T)) (by omega)
  have hn := deficitLoop_nonneg l (coreHaar g) β ω q i R T (b : ZMod l.val) (a : ZMod l.val)
  have hn' := deficitLoop_nonneg l (coreHaar g) β ω q i l.val T b' (a : ZMod l.val)
  calc deficitLoop l (coreHaar g) β ω q i R T (b : ZMod l.val) (a : ZMod l.val) ^ (2 ^ (p + (k + 1)))
      = ((deficitLoop l (coreHaar g) β ω q i R T (b : ZMod l.val) (a : ZMod l.val) ^ (2 ^ p)) ^ (2 ^ k)) ^ 2 := by
        rw [← pow_mul, ← pow_mul]
        congr 1
        rw [pow_add, pow_succ]
    _ ≤ (deficitLoop l (coreHaar g) β ω q i l.val T b' (a : ZMod l.val) ^ (2 ^ k)) ^ 2 :=
        pow_le_pow_left₀ (pow_nonneg (pow_nonneg hn _) _) (pow_le_pow_left₀ (pow_nonneg hn _) h2 _) _
    _ ≤ deficitLoop l (coreHaar g) β ω q i l.val L b' ((a + (L - T) : ℕ) : ZMod l.val) ^ 2 :=
        pow_le_pow_left₀ (pow_nonneg hn' _) h1 _
    _ ≤ _ := h0

/-- **The area law for the deficit, for every gauge group**: `|⟨(1 − F⁰[V]) W(R × T)⟩| ≤ (d² (1 − Re ⟨F⁰⟩))^{RT/n²}`. -/
theorem deficit_area_law (hL : l.val = 2 * L) (β : ℝ) {z : g.image} {ω : ℂ} (hz : IsScalar z ω) {q : ℕ}
    [NeZero q] (hωq : ω ^ q = 1) {i : Axis} (hi : i ≠ timeAxis) (p k R T a b : ℕ) (hR : 2 ^ p * R = l.val)
    (hT : 2 ^ (k + 1) * T = l.val) (haT : a < T) (hbR : b < R) :
    deficitLoop l (coreHaar g) β ω q i R T (b : ZMod l.val) (a : ZMod l.val)
      ≤ ((g.core.repDim : ℝ) ^ 2
        * (1 - (∫ U, electricObs β ω q (sheet i 0 0) 0 U ∂wilsonLaw g l β (coreHaar g)).re))
          ^ ((R * T : ℝ) / ((l.val : ℝ) * l.val)) := by
  have h := deficit_chain_half hL β hz hωq hi p k R T a b hR hT haT hbR
  set q' := k + 1 with hq'
  have hN0 : (2 ^ (p + q') : ℕ) ≠ 0 := by positivity
  have hprod : ((2 ^ (p + q') : ℕ) : ℝ) * (R * T) = (l.val : ℝ) * l.val := by
    have : (2 ^ p * R) * (2 ^ q' * T) = l.val * l.val := by rw [hR, hT]
    have h' : ((2 ^ p * R : ℕ) : ℝ) * ((2 ^ q' * T : ℕ) : ℝ) = (l.val : ℝ) * l.val := by exact_mod_cast this
    push_cast at h' ⊢
    rw [← h', pow_add]
    ring
  have hexp : (R * T : ℝ) / ((l.val : ℝ) * l.val) = (((2 ^ (p + q') : ℕ) : ℝ))⁻¹ := by
    rw [← hprod]
    have : (R : ℝ) * T ≠ 0 := by
      intro h0
      have hl0 : (0 : ℝ) < l.val := by exact_mod_cast l.pos
      rw [h0, mul_zero] at hprod
      nlinarith
    field_simp
    exact div_self this
  rw [hexp]
  calc _ = (deficitLoop l (coreHaar g) β ω q i R T (b : ZMod l.val) (a : ZMod l.val) ^ (2 ^ (p + q')))
        ^ (((2 ^ (p + q') : ℕ) : ℝ))⁻¹ :=
        (Real.pow_rpow_inv_natCast (deficitLoop_nonneg _ _ _ _ _ _ _ _ _ _) hN0).symm
    _ ≤ _ := Real.rpow_le_rpow (pow_nonneg (deficitLoop_nonneg _ _ _ _ _ _ _ _ _ _) _) h (by positivity)

/-- **The Tomboulis–Yaffe inequality (Kanazawa's Theorem 2, (27)), for every gauge group, with the constant
`(d²)^{RT/n²} + 1`.** On the cubic torus of side `n = 2L`, with the centre element `z = χ(1) · 1` of order `q ≥ 2` and
the vortex of the plane (`i`, time): for every rectangle `R × T` in that plane with `n = 2^p R = 2^{q'} T`, `q' ≥ 1`,
`|⟨W(R × T)⟩| ≤ ((d²)^{RT/n²} + 1) (1 − ⟨F^{[0]}[V]⟩)^{RT/n²}`, `d` the dimension of the representation.

No closing hypothesis: the chain stops at the half-filled plane `n × L`, where both horizontal legs are shared links and
serve as the coefficients of one Schwarz step (`half_schwarz`); the time segment and its mirror image close to the
Polyakov loop, and `re_deficit_poly_le` bounds what is left by `d² (1 − ⟨F⁰⟩)`. The second term is as in
`kanazawa_theorem2_with`. -/
theorem tomboulis_yaffe {L : ℕ} (hL : l.val = 2 * L) (β : ℝ) {z : g.image} {ω : ℂ} (hz : IsScalar z ω)
    {q : ℕ} [NeZero q] (hq : 1 < q) (hωχ : ω = chi q 1) {i : Axis} (hi : i ≠ timeAxis) (p q' R T : ℕ)
    (hR : 2 ^ p * R = l.val) (hT : 2 ^ q' * T = l.val) (hq' : 1 ≤ q') :
    ‖∫ U, rect U 0 i timeAxis R T ∂wilsonLaw g l β (coreHaar g)‖
      ≤ (((g.core.repDim : ℝ) ^ 2) ^ ((R * T : ℝ) / ((l.val : ℝ) * l.val)) + 1)
        * (1 - (∫ U, electricObs β ω q (sheet i 0 0) 0 U ∂wilsonLaw g l β (coreHaar g)).re)
          ^ ((R * T : ℝ) / ((l.val : ℝ) * l.val)) := by
  have hω := hz.norm_eq_one
  have hω0 := hz.ne_zero
  have hωq := pow_q_of_chi hωχ
  haveI : Fact (1 < q) := ⟨hq⟩
  haveI := isProbabilityMeasure_wilsonLaw (l := l) β (coreHaar g)
  set δ := 1 - (∫ U, electricObs β ω q (sheet i 0 0) 0 U ∂wilsonLaw g l β (coreHaar g)).re with hδ
  set e : ℝ := (R * T : ℝ) / ((l.val : ℝ) * l.val) with he
  have hl0 : 0 < l.val := l.pos
  have hL0 : 0 < L := L_pos hL
  have hvB : 0 ≤ vortexBound l β := (Real.exp_pos _).le
  have hR1 : 1 ≤ R := by
    rcases Nat.eq_zero_or_pos R with h | h
    · rw [h, mul_zero] at hR; omega
    · exact h
  have hT1 : 1 ≤ T := by
    rcases Nat.eq_zero_or_pos T with h | h
    · rw [h, mul_zero] at hT; omega
    · exact h
  have hRl : R ≤ l.val := hR ▸ Nat.le_mul_of_pos_left R (by positivity)
  have hTL : T ≤ L := by
    have h2 : 2 ≤ 2 ^ q' := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ q' := Nat.pow_le_pow_right (by norm_num) hq'
    have : 2 * T ≤ 2 ^ q' * T := Nat.mul_le_mul_right T h2
    omega
  have hTl : T < l.val := by omega
  have hWm : Measurable fun U : Configuration g l => rect U 0 i timeAxis R T := (continuous_rect _ _ _ _ _).measurable
  have hW1 : ∀ U : Configuration g l, ‖rect U 0 i timeAxis R T‖ ≤ 1 := fun U => norm_rect_le_one U _ _ _ _ _
  -- the split (29)
  have hG : Integrable (fun U => deficitObs β ω q (sheet i 0 0) U * rect U 0 i timeAxis R T)
      (wilsonLaw g l β (coreHaar g)) :=
    integrable_of_bound (coreHaar g) β ((continuous_deficitObs β ω q _).measurable.mul hWm)
      (C := (1 + vortexBound l β) * 1) fun U => by
        rw [norm_mul]
        exact mul_le_mul (norm_deficitObs_le hω β q _ U) (hW1 U) (norm_nonneg _)
          (by linarith [hvB])
  have hF := integrable_electric_mul (coreHaar g) β hω q (sheet (l := l) i 0 0) 0 hWm hW1
  have hsplit : ∫ U, rect U 0 i timeAxis R T ∂wilsonLaw g l β (coreHaar g)
      = ∫ U, deficitObs β ω q (sheet i 0 0) U * rect U 0 i timeAxis R T ∂wilsonLaw g l β (coreHaar g)
        + ∫ U, electricObs β ω q (sheet i 0 0) 0 U * rect U 0 i timeAxis R T ∂wilsonLaw g l β (coreHaar g) := by
    rw [← integral_add hG hF]
    congr 1
    funext U
    unfold deficitObs
    ring
  -- the vortex deficit, its sign, and where the vortex is
  have hF0 : 0 ≤ (∫ U, electricObs β ω q (sheet i 0 0) 0 U ∂wilsonLaw g l β (coreHaar g)).re := by
    have h := re_integral_electric_nonneg hL (coreHaar g) β hz hωq hi (0 : ZMod l.val) (a := 0) hL0 0
    simpa only [Nat.cast_zero] using h
  have hB0' := re_integral_electric_nonneg hL (coreHaar g) β hz hωq hi (0 : ZMod l.val) (a := 0) hL0 (-1)
  simp only [Nat.cast_zero] at hB0'
  have hBδ' := re_electric_le_deficit hL (coreHaar g) β hz hωq hi (0 : ZMod l.val) (a := 0) hL0
    (m := -1) (neg_ne_zero.mpr one_ne_zero)
  simp only [Nat.cast_zero] at hBδ'
  have hδ0 : 0 ≤ δ := hB0'.trans hBδ'
  have hδ1 : δ ≤ 1 := by linarith
  -- the first term, by the chain to the half-filled plane and the closing with the Polyakov loop
  have hterm1 : ‖∫ U, deficitObs β ω q (sheet i 0 0) U * rect U 0 i timeAxis R T ∂wilsonLaw g l β (coreHaar g)‖
      ≤ ((g.core.repDim : ℝ) ^ 2) ^ e * δ ^ e := by
    obtain ⟨k, rfl⟩ : ∃ k, q' = k + 1 := ⟨q' - 1, by omega⟩
    have h := deficit_area_law hL β hz hωq hi p k R T 0 0 hR hT (by omega) (by omega)
    unfold deficitLoop at h
    simp only [Nat.cast_zero] at h
    rw [← Real.mul_rpow (by positivity) hδ0]
    exact h
  -- the second term: move the vortex across the bottom leg, then separate it from the loop
  have hmove := integral_electric_move β (coreHaar g) hz hωχ hi R T hR1 hRl (by omega) hTl (-1)
  rw [neg_add_cancel] at hmove
  have hBl := halfLocal_electricObs (g := g) hL β ω q (sheet (l := l) i 0 0) (by
    have h := sheet_half hL i (0 : ZMod l.val) (a := 0) hL0
    simpa only [Nat.cast_zero] using h) (-1)
  have hsep := doubling_step_sep hL (coreHaar g) β hi (x := 0) rfl R T hTL (fun _ => 1)
    (electricObs β ω q (sheet i 0 0) (-1)) (fun _ _ _ => rfl) hBl measurable_const
    (continuous_electricObs β ω q _ _).measurable (1 + vortexBound l β)
    (fun _ => by
      rw [norm_one]
      linarith [hvB])
    (fun U => by linarith [norm_electricObs_le hω β q (sheet (l := l) i 0 0) (-1) U])
  have hrefl := integral_electric_eq_reflected hL (coreHaar g) β hz hωq hi (0 : ZMod l.val) (a := 0) hL0 (-1)
  simp only [Nat.cast_zero] at hrefl
  rw [← hrefl] at hsep
  simp only [one_mul, map_one, mul_one] at hsep
  have hconj : ∀ U : Configuration g l,
      conj (electricObs β ω q (sheet i 0 0) (-1) (reflectConfig U)) = electricObs β ω q (sheet i 0 (-1)) (-1) U :=
    fun U => by
      have h := conj_electricObs_reflect hω hω0 hωq β hi (0 : ZMod l.val) 0 (-1) U
      rwa [neg_zero, zero_sub] at h
  simp_rw [hconj] at hsep
  have hW2 : (∫ U, rect U (0 - T • YM.Lattice.step timeAxis) i timeAxis R (2 * T)
      ∂wilsonLaw g l β (coreHaar g)).re ≤ 1 := by
    refine (Complex.re_le_norm _).trans ?_
    refine (norm_integral_le_of_norm_le_const (ae_of_all _ fun U => norm_rect_le_one U _ _ _ _ _)).trans ?_
    simp
  have hB0 := re_integral_electric_nonneg hL (coreHaar g) β hz hωq hi (0 : ZMod l.val) (a := 0) hL0 (-1)
  simp only [Nat.cast_zero] at hB0
  have hBδ := re_electric_le_deficit hL (coreHaar g) β hz hωq hi (0 : ZMod l.val) (a := 0) hL0
    (m := -1) (neg_ne_zero.mpr one_ne_zero)
  simp only [Nat.cast_zero] at hBδ
  have hsq : ‖∫ U, electricObs β ω q (sheet i 0 0) 0 U * rect U 0 i timeAxis R T ∂wilsonLaw g l β (coreHaar g)‖ ^ 2
      ≤ δ := by
    rw [← hmove]
    have hc : ∫ U, electricObs β ω q (sheet i 0 (-1)) (-1) U * rect U 0 i timeAxis R T ∂wilsonLaw g l β (coreHaar g)
        = ∫ U, rect U 0 i timeAxis R T * electricObs β ω q (sheet i 0 (-1)) (-1) U ∂wilsonLaw g l β (coreHaar g) := by
      congr 1; funext U; ring
    rw [hc]
    refine hsep.trans ?_
    calc _ ≤ 1 * (∫ U, electricObs β ω q (sheet i 0 0) (-1) U ∂wilsonLaw g l β (coreHaar g)).re :=
          mul_le_mul_of_nonneg_right hW2 hB0
      _ ≤ δ := by rw [one_mul]; exact hBδ
  have hterm2 : ‖∫ U, electricObs β ω q (sheet i 0 0) 0 U * rect U 0 i timeAxis R T ∂wilsonLaw g l β (coreHaar g)‖
      ≤ δ ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    have := Real.abs_le_sqrt hsq
    rwa [abs_norm] at this
  -- the exponents
  have he0 : 0 ≤ e := by positivity
  have hehalf : e ≤ 1 / 2 := by
    rw [he, div_le_iff₀ (by positivity)]
    have hR' : (R : ℝ) ≤ l.val := by exact_mod_cast hRl
    have hT' : (T : ℝ) * 2 ≤ l.val := by
      have : T * 2 ≤ l.val := by omega
      exact_mod_cast this
    nlinarith [(Nat.cast_nonneg T : (0 : ℝ) ≤ T), (Nat.cast_nonneg R : (0 : ℝ) ≤ R)]
  have hhalf : δ ^ (1 / 2 : ℝ) ≤ δ ^ e := Real.rpow_le_rpow_of_exponent_ge' hδ0 hδ1 he0 hehalf
  calc ‖∫ U, rect U 0 i timeAxis R T ∂wilsonLaw g l β (coreHaar g)‖
      ≤ ‖∫ U, deficitObs β ω q (sheet i 0 0) U * rect U 0 i timeAxis R T ∂wilsonLaw g l β (coreHaar g)‖
        + ‖∫ U, electricObs β ω q (sheet i 0 0) 0 U * rect U 0 i timeAxis R T ∂wilsonLaw g l β (coreHaar g)‖ := by
        rw [hsplit]; exact norm_add_le _ _
    _ ≤ ((g.core.repDim : ℝ) ^ 2) ^ e * δ ^ e + δ ^ e := add_le_add hterm1 (hterm2.trans hhalf)
    _ = (((g.core.repDim : ℝ) ^ 2) ^ e + 1) * δ ^ e := by ring


end KanazawaEndgame

end YangMills
