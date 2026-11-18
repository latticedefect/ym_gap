import YMGap.VortexBlock

/-!
# The twisted kernel along the twist's sheet, and the sheet's defect (2026-11-18)

Tom, 2026-11-18: "commit it and build the sheet defect".

`VortexBlock` reduced the vortex chain on their blocks to one input along the sheet: the defect
`sheetDefect = max 0 (W₀ − W)`, `W₀` and `W` the defects of the no-flux and the full traces when a direction of the
sheet is wound, and `sheetDefect_le_of_twist` bounds it by the largest defect of one twist,
`ω_k = (b log Z_k − log Z_k') − (b log Z − log Z')`. This module builds the object `ω_k` is made of.

## The cut along the sheet

Cut the torus along a direction `j` of the sheet (`j ≠ a`, `j ≠ i`). The twist sits on the plaquettes of the plane
`(i, a)` at `(x_a, x_i) = (−1, s)`; every one of them lies in a slice transverse to `j`, and the same ones in every
slice; no plaquette joining two slices is twisted. So along `j` the twisted torus is the trace of one kernel, the
kernel of the cross-section with its potential twisted, and that kernel is their kernel `gheat` multiplied on both
sides by a positive function of the leaf.

## What is here

* `gsliceTwist`: the twist on the plaquettes of a cross-section transverse to `j`. `gtwPotential`, `gtwFactor`
  (`e^{−β(V_τ − V)/2}`), **`gtwHeat`** (`ρ(X) · gheat(X, Y) · ρ(Y)`), `gtwWeight`.
* **`gtwHeat_positive`**: a positive kernel for `β ≥ 0` (the Schur product of `gheat` with the Gram kernel of `ρ`);
  `gtwHeat_cont`; `gtwHeat_eq_integral`.
* `xsheetTwist_spatialFace`, `xsheetTwist_timely`: cut along `j`, the twist is the slice twist on the plaquettes of
  every slice and `1` on the plaquettes joining slices. **`xtwEnergy_sheet`**, `xtwBare_sheet`: the twisted energy
  and weight, layer by layer.
* **`xtwistZ_eq_sheet`**: `Z_k(x) = Tr(T_k^{x_j})`, the twisted partition function is the cyclic integral of the
  twisted kernel along the sheet's direction `j`.
* **`xtwistZ_mul_le`**: winding the sheet's direction `b` times, `Z_k(x') ≤ Z_k(x)^b`, for every twist: the defect
  of each twisted trace along the sheet is nonnegative (`twistWind_nonneg`). **`twistDefect_le_twistWind`**,
  **`neg_wind_le_twistDefect`**: `−W ≤ ω_k ≤ W_k`, `W_k = b log Z_k(x) − log Z_k(x')`.
* `blockSheet_le_of_twist`: the sheet's input of a block of `VortexBlock` from the defects of the twists.

## The test

`scratch_vortex_letter/analyse_sheet.py` (`.out`), on the exact `ℤ₂` tori of three dimensions (`q = 2`,
`r = Z_1/Z = 1 − 2Φ`, the sheet's direction wound from `2` to `4`): `ω` and `W₀ − W` are **negative** in the confined
phase, at every `β ≤ 0.3` and every cross-section and period tried, and at `β = 0.5` except on the thinnest
cross-section (`n_i = 2`) at long periods; so there `sheetDefect = 0` and `Φ(2L) ≤ 2Φ(L)`. They turn positive at and
past the transition (`β ≈ 0.76`).

## What it does not do

It does not bound `ω_k` above by anything area-small. Positivity gives `W_k ≥ 0` and `W ≥ 0`, hence
`−W ≤ ω_k ≤ W_k`, both sides at the linear rate only; the input `ω_k ≤ e^{−W_m² λ₀}` (or `ω_k ≤ 0`, as the
exact tori have it in the confined phase) compares two positive kernels, `T_k` and `T`, and is open.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.SheetKernel

open MeasureTheory Function Filter
open YM YM.Lattice YM.Wilson YM.Slice YM.TimeKernel YM.Analysis
open YangMills.TorusLeaf YangMills.TorusLattice YangMills.TorusTwist YangMills.VortexBlock
open scoped BigOperators Matrix.Norms.Frobenius ComplexConjugate

/-! ## The twisted kernel of a cross-section -/

section Leaf

variable {G : Gauge} (j : Axis) {y : Flat j → Side}

/-- **The twist on the plaquettes of a cross-section transverse to `j`**: `w⁻¹` on the plaquettes of the plane
`(i, a)` with corner at `(x_a, x_i) = (−1, s)`, `w` oriented `(a, i)`, `1` elsewhere. -/
def gsliceTwist (w : G.El) {a : Axis} (i : Flat a) (ha : a ≠ j) (hi : i.val ≠ j) (s : Per (y ⟨i.val, hi⟩))
    (f : GSmallFace j y) : G.El :=
  if f.1 ⟨a, ha⟩ = -1 ∧ f.1 ⟨i.val, hi⟩ = s then
    (if (f.2.val.1.val, f.2.val.2.val) = (i.val, a) then w⁻¹
      else if (f.2.val.1.val, f.2.val.2.val) = (a, i.val) then w else 1)
  else 1

/-- The potential of a leaf with a twist on its plaquettes. -/
def gtwPotential (τ : GSmallFace j y → G.El) (X : GLeaf G j y) : ℝ := ∑ f, G.price (τ f * gsmallLoop j X f)

/-- The factor the twist puts on a leaf: `e^{−β(V_τ − V)/2}`. -/
def gtwFactor (τ : GSmallFace j y → G.El) (β : ℝ) (X : GLeaf G j y) : ℝ :=
  Real.exp (-β * (gtwPotential j τ X - gpotential j X) / 2)

/-- **The twisted kernel of the cross-section**: `T_τ(X, Y) = ρ(X) · gheat(X, Y) · ρ(Y)`. -/
def gtwHeat (τ : GSmallFace j y → G.El) (β : ℝ) (X Y : GLeaf G j y) : ℂ :=
  (gtwFactor j τ β X : ℂ) * gheat j β X Y * (gtwFactor j τ β Y : ℂ)

/-- The twisted weight of one step. -/
def gtwWeight (τ : GSmallFace j y → G.El) (β : ℝ) (X Y : GLeaf G j y) (u : GThread G j y) : ℝ :=
  gtwFactor j τ β X * gweight j β X Y u * gtwFactor j τ β Y

@[fun_prop] lemma gtwFactor_cont (τ : GSmallFace j y → G.El) (β : ℝ) :
    Continuous fun X : GLeaf G j y => gtwFactor j τ β X := by
  unfold gtwFactor gtwPotential gpotential
  fun_prop

lemma gtwWeight_cont (τ : GSmallFace j y → G.El) (β : ℝ) :
    Continuous fun z : GLeaf G j y × GLeaf G j y × GThread G j y => gtwWeight j τ β z.1 z.2.1 z.2.2 := by
  unfold gtwWeight gtwFactor gtwPotential gweight gevenPart gtransition gconnect gpotential
  fun_prop

theorem gtwHeat_cont (τ : GSmallFace j y → G.El) (β : ℝ) :
    Continuous fun p : GLeaf G j y × GLeaf G j y => gtwHeat j τ β p.1 p.2 := by
  unfold gtwHeat
  have hf := gtwFactor_cont j (G := G) (y := y) τ β
  have h1 : Continuous fun p : GLeaf G j y × GLeaf G j y => ((gtwFactor j τ β p.1 : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (hf.comp continuous_fst)
  have h3 : Continuous fun p : GLeaf G j y × GLeaf G j y => ((gtwFactor j τ β p.2 : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (hf.comp continuous_snd)
  exact (h1.mul (gheat_cont j β)).mul h3

/-- **The twisted kernel is positive**, for `β ≥ 0`: the Schur product of their kernel with the Gram kernel of the
factor. -/
theorem gtwHeat_positive (τ : GSmallFace j y → G.El) {β : ℝ} (hβ : 0 ≤ β) :
    NNKernel (gtwHeat j (G := G) (y := y) τ β) := by
  have h := (NNKernel.gram (fun X : GLeaf G j y => ((gtwFactor j τ β X : ℝ) : ℂ))).times (gstep_positive j hβ)
  convert h using 1
  funext X Y
  unfold gtwHeat
  rw [Complex.star_def, Complex.conj_ofReal]
  ring

/-- The twisted kernel is the integral of the twisted weight over the threads. -/
lemma gtwHeat_eq_integral (τ : GSmallFace j y → G.El) (β : ℝ) (X Y : GLeaf G j y) :
    gtwHeat j τ β X Y = ((∫ u, gtwWeight j τ β X Y u ∂(gthreads G j y) : ℝ) : ℂ) := by
  unfold gtwHeat gtwWeight
  rw [gheat_eq_heatR, gheatR]
  have e : (fun u => gtwFactor j τ β X * gweight j β X Y u * gtwFactor j τ β Y)
      = fun u => gtwFactor j τ β X * gtwFactor j τ β Y * gweight j β X Y u := by
    funext u; ring
  rw [e, integral_const_mul]
  push_cast
  ring

/-- The twisted weight as one exponential. -/
lemma gtwWeight_eq_exp (τ : GSmallFace j y → G.El) (β : ℝ) (X Y : GLeaf G j y) (u : GThread G j y) :
    gtwWeight j τ β X Y u
      = Real.exp (-β * gtwPotential j τ X / 2 + -β * gtransition j X Y u + -β * gtwPotential j τ Y / 2) := by
  unfold gtwWeight gtwFactor
  rw [gweight_eq_exp, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

end Leaf

/-! ## The twisted torus cut along the sheet -/

section Cut

variable {G : Gauge} {x : Axis → Side} {a j : Axis}

/-- **Cut along `j`, the twist on a plaquette of a slice is the slice twist**, the same in every slice. -/
lemma xsheetTwist_spatialFace (w : G.El) (i : Flat a) (ha : a ≠ j) (hi : i.val ≠ j) (s : Per (rest a x i))
    (t : Per (x j)) (f : GSmallFace j (rest j x)) :
    xsheetTwist a w i s (xspatialFace j t f) = gsliceTwist j w i ha hi (y := rest j x) s f := by
  have e1 : xplane j t f.1 a = f.1 ⟨a, ha⟩ := xplane_row j t f.1 ⟨a, ha⟩
  have e2 : xplane j t f.1 i.val = f.1 ⟨i.val, hi⟩ := xplane_row j t f.1 ⟨i.val, hi⟩
  unfold xsheetTwist xspatialFace gsliceTwist
  simp only [e1, e2]

/-- **Cut along `j`, no plaquette joining two slices is twisted**: their planes contain `j`, which is neither `i` nor
`a`. -/
lemma xsheetTwist_timely (w : G.El) (i : Flat a) (ha : a ≠ j) (hi : i.val ≠ j) (s : Per (rest a x i))
    (t : Per (x j)) (v : GTile j (rest j x)) : xsheetTwist a w i s (xtimely j t v) = 1 := by
  have hj := xord_has j v.2
  unfold xsheetTwist xtimely
  have h1 : (xord j v.2).val ≠ (i.val, a) := by
    intro e
    rcases hj with h | h
    · exact hi (by rw [← h, e])
    · exact ha (by rw [← h, e])
  have h2 : (xord j v.2).val ≠ (a, i.val) := by
    intro e
    rcases hj with h | h
    · exact ha (by rw [← h, e])
    · exact hi (by rw [← h, e])
  simp [h1, h2]

/-- **The twisted energy, layer by layer along `j`**: the twisted potential of each slice and the transition to the
next. -/
theorem xtwEnergy_sheet (w : G.El) (i : Flat a) (ha : a ≠ j) (hi : i.val ≠ j) (s : Per (rest a x i))
    (F : XCircle G j x) :
    xtwEnergy (xsheetTwist a w i s) (xchain j F) = ∑ t : Per (x j),
      (gtwPotential j (gsliceTwist j w i ha hi (y := rest j x) s) (F t).1
        + gtransition j (F t).1 (F (t + 1)).1 (F t).2) := by
  rw [xtwEnergy, ← Equiv.sum_comp (Equiv.ofBijective _ (xcalendar (x := x) j)), Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type, Equiv.ofBijective_apply, Sum.elim_inl, Sum.elim_inr,
    xsheetTwist_spatialFace w i ha hi s, xsheetTwist_timely w i ha hi s, one_mul, xraw_cost, xrecurring]
  simp [gtwPotential, gtransition, Fintype.sum_prod_type, Finset.sum_add_distrib]

/-- **The twisted weight is the product of the twisted weights of consecutive slices.** -/
theorem xtwBare_sheet (w : G.El) (i : Flat a) (ha : a ≠ j) (hi : i.val ≠ j) (s : Per (rest a x i))
    (F : XCircle G j x) (β : ℝ) :
    Real.exp (-β * xtwEnergy (xsheetTwist a w i s) (xchain j F))
      = ∏ t, gtwWeight j (gsliceTwist j w i ha hi (y := rest j x) s) β (F t).1 (F (t + 1)).1 (F t).2 := by
  simp_rw [gtwWeight_eq_exp]
  rw [xtwEnergy_sheet w i ha hi s, ← Real.exp_sum]
  congr 1
  have he : ∑ t : Per (x j), gtwPotential j (gsliceTwist j w i ha hi (y := rest j x) s) (F (t + 1)).1
      = ∑ t, gtwPotential j (gsliceTwist j w i ha hi (y := rest j x) s) (F t).1 :=
    Equiv.sum_comp (Equiv.addRight (1 : Per (x j)))
      fun t => gtwPotential j (gsliceTwist j w i ha hi (y := rest j x) s) (F t).1
  simp only [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, he]
  ring

/-- **The twisted partition function is the cyclic integral of the twisted kernel along the sheet**:
`Z_τ(x) = Tr(T_τ^{x_j})` over the cross-section `rest j x`. -/
theorem xtwistZ_eq_sheet (β : ℝ) (w : G.El) (i : Flat a) (ha : a ≠ j) (hi : i.val ≠ j) (s : Per (rest a x i)) :
    (xtwistZ G x (xsheetTwist a w i s) β : ℂ)
      = closed (gtrans G j (rest j x))
          (List.replicate (x j).val (gtwHeat j (gsliceTwist j w i ha hi (y := rest j x) s) β)) := by
  have h1 : xtwistZ G x (xsheetTwist a w i s) β
      = ∫ F, Real.exp (-β * xtwEnergy (xsheetTwist a w i s) (xchain j F)) ∂(xspread G j x) := by
    unfold xtwistZ
    exact ((xchain_volume (G := G) (x := x) j).integral_comp
      (xhomeo (G := G) (x := x) j).toMeasurableEquiv.measurableEmbedding
      (fun U => Real.exp (-β * xtwEnergy (xsheetTwist a w i s) U))).symm
  have h2 : xtwistZ G x (xsheetTwist a w i s) β
      = ∫ F : XCircle G j x, ∏ t, gtwWeight j (gsliceTwist j w i ha hi (y := rest j x) s) β
          (F t).1 (F (t + 1)).1 (F t).2 ∂(xspread G j x) := by
    rw [h1]
    exact integral_congr_ae (Eventually.of_forall fun F => xtwBare_sheet w i ha hi s F β)
  have h3 := closed_eq_integral_circle (gtrans G j (rest j x)) (gthreads G j (rest j x)) (x j).val
    (gtwWeight j (gsliceTwist j w i ha hi (y := rest j x) s) β) (gtwWeight_cont j _ β)
    (gtwHeat j (gsliceTwist j w i ha hi (y := rest j x) s) β)
    (fun X Y => gtwHeat_eq_integral j _ β X Y)
  rw [h2]
  exact h3.symm

/-- **Winding the sheet's direction `b` times, for each twist**: `Z_τ(x') ≤ Z_τ(x)^b` when `x'` is `x` with its
period along `j` times `b`. -/
theorem xtwistZ_mul_le {β : ℝ} (hβ : 0 ≤ β) (w : G.El) (i : Flat a) (ha : a ≠ j) (hi : i.val ≠ j)
    (x x' : Axis → Side) (hrest : rest j x' = rest j x) {b : ℕ} (hb : 1 ≤ b)
    (hj : ((x' j : ℕ+) : ℕ) = b * ((x j : ℕ+) : ℕ)) :
    xtwistZ G x' (xsheetTwist a w i (-1)) β ≤ xtwistZ G x (xsheetTwist a w i (-1)) β ^ b := by
  have e1 := xtwistZ_eq_sheet (x := x) β w i ha hi (-1)
  have e2 := xtwistZ_eq_sheet (x := x') β w i ha hi (-1)
  have r1 : xtwistZ G x (xsheetTwist a w i (-1)) β = (closed (gtrans G j (rest j x))
      (List.replicate (x j).val (gtwHeat j (gsliceTwist j w i ha hi (y := rest j x) (-1)) β))).re := by
    rw [← e1, Complex.ofReal_re]
  have r2 : xtwistZ G x' (xsheetTwist a w i (-1)) β = (closed (gtrans G j (rest j x'))
      (List.replicate (x' j).val (gtwHeat j (gsliceTwist j w i ha hi (y := rest j x') (-1)) β))).re := by
    rw [← e2, Complex.ofReal_re]
  rw [r1, r2]
  have key : ∀ v v' : Flat j → Side, v' = v →
      (closed (gtrans G j v') (List.replicate (x' j).val (gtwHeat j (gsliceTwist j w i ha hi (y := v') (-1)) β))).re
        ≤ (closed (gtrans G j v) (List.replicate (x j).val
            (gtwHeat j (gsliceTwist j w i ha hi (y := v) (-1)) β))).re ^ b := by
    intro v v' h
    subst v'
    letI : @BorelSpace (GLeaf G j v) (MetricSpace.toPseudoMetricSpace (α := GLeaf G j v)).toUniformSpace.toTopologicalSpace (inferInstance : MeasurableSpace _) := borelGLeaf _
    letI : @SecondCountableTopology (GLeaf G j v) (MetricSpace.toPseudoMetricSpace (α := GLeaf G j v)).toUniformSpace.toTopologicalSpace := secondGLeaf _
    letI : @CompactSpace (GLeaf G j v) (MetricSpace.toPseudoMetricSpace (α := GLeaf G j v)).toUniformSpace.toTopologicalSpace := (inferInstance : CompactSpace (GLeaf G j v))
    have hc : (x' j).val = b * (x j).val := hj
    rw [hc]
    exact closed_replicate_mul_le (gtrans G j v) _ (gtwHeat_positive j _ hβ) (gtwHeat_cont j _ β) (x j).pos hb
  exact key _ _ hrest

end Cut

/-! ## The defects of the twists along the sheet -/

section Defects

variable {G : Gauge} {a j : Axis} {q : ℕ} [NeZero q] {z : G.El}

/-- The defect of the twisted trace `z^k` along the sheet: `W_k = b log Z_k(x) − log Z_k(x')`. -/
def twistWind (G : Gauge) (a : Axis) (β : ℝ) (z : G.El) (i : Flat a) (x x' : Axis → Side) (b : ℕ) (k : ℕ) : ℝ :=
  b * Real.log (xtwistZ G x (xsheetTwist a (z ^ k) i (-1)) β) - Real.log (xtwistZ G x' (xsheetTwist a (z ^ k) i (-1)) β)

/-- **Each twisted trace has a nonnegative defect along the sheet.** -/
theorem twistWind_nonneg {β : ℝ} (hβ : 0 ≤ β) (i : Flat a) (ha : a ≠ j) (hi : i.val ≠ j)
    (x x' : Axis → Side) (hrest : rest j x' = rest j x) {b : ℕ} (hb : 1 ≤ b)
    (hj : ((x' j : ℕ+) : ℕ) = b * ((x j : ℕ+) : ℕ)) (k : ℕ) : 0 ≤ twistWind G a β z i x x' b k := by
  unfold twistWind
  have h := xtwistZ_mul_le hβ (z ^ k) i ha hi x x' hrest hb hj
  have hp := xtwistZ_pos x (xsheetTwist a (z ^ k) i (-1)) β
  have hp' := xtwistZ_pos x' (xsheetTwist a (z ^ k) i (-1)) β
  have hl := Real.log_le_log hp' h
  rw [Real.log_pow] at hl
  linarith

/-- **The defect of one twist is at most its trace's own defect along the sheet**: `ω_k ≤ W_k`. -/
theorem twistDefect_le_twistWind {β : ℝ} (hβ : 0 ≤ β) (i : Flat a) (x x' : Axis → Side)
    (hrest : rest j x' = rest j x) {b : ℕ} (hb : 1 ≤ b) (hj : ((x' j : ℕ+) : ℕ) = b * ((x j : ℕ+) : ℕ))
    (k : ZMod q) : twistDefect G q a β z i x x' b k ≤ twistWind G a β z i x x' b k.val := by
  unfold twistDefect twistWind
  have h := boxZ_mul_le (G := G) j hβ x x' hrest hb hj
  have hl := Real.log_le_log (boxZ_pos (G := G) a hβ x') h
  rw [Real.log_pow] at hl
  linarith

/-- **And at least minus the trace's defect**: `ω_k ≥ −W`. -/
theorem neg_wind_le_twistDefect {β : ℝ} (hβ : 0 ≤ β) (i : Flat a) (ha : a ≠ j) (hi : i.val ≠ j)
    (x x' : Axis → Side) (hrest : rest j x' = rest j x) {b : ℕ} (hb : 1 ≤ b)
    (hj : ((x' j : ℕ+) : ℕ) = b * ((x j : ℕ+) : ℕ)) (k : ZMod q) :
    -(b * Real.log (boxZ G x β) - Real.log (boxZ G x' β)) ≤ twistDefect G q a β z i x x' b k := by
  have h := twistWind_nonneg (z := z) hβ i ha hi x x' hrest hb hj k.val
  unfold twistWind at h
  unfold twistDefect
  linarith

/-- **The sheet's input of one block, from the twists**: if every twist's defect is at most `M` on both steps along
the sheet (`j`, then `k`), the block's sheet input `blockSheet` is at most `(b + 1) M`. -/
theorem blockSheet_le_of_twist {β : ℝ} (hβ : 0 ≤ β) (i : Flat a) (j' k' : Axis) (c B : ℕ → Side) (m : ℕ)
    {M : ℝ} (hM : 0 ≤ M)
    (h1 : ∀ e : ZMod q, twistDefect G q a β z i (wound (c m) (B m) ∅) (wound (c m) (B m) {j'}) (B m) e ≤ M)
    (h2 : ∀ e : ZMod q, twistDefect G q a β z i (wound (c m) (B m) {j'}) (wound (c m) (B m) {k', j'}) (B m) e ≤ M) :
    blockSheet G q a β z i j' k' c B m ≤ ((B m : ℝ) + 1) * M := by
  unfold blockSheet
  have s1 := sheetDefect_le_of_twist (q := q) (z := z) hβ i _ _ (B m) hM h1
  have s2 := sheetDefect_le_of_twist (q := q) (z := z) hβ i _ _ (B m) hM h2
  have hb : (0 : ℝ) ≤ (B m : ℝ) := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left s1 hb]

end Defects

/-! ## The door, with the sheet's input twist by twist -/

section Door

open YangMills.VortexDecay

variable {g : GaugeGroup}

/-- **The inputs of the vortex chain along the family, the sheet's twist by twist.** As
`VortexBlock.FamilyVortexBlocks`, with the sheet's input asked of each twist on each step along the sheet:
`ω_e ≤ e^{−W_m² λ₀}/(b_m + 1)`. (On the exact `ℤ₂` tori, in the confined phase, `ω_e ≤ 0`.) -/
def FamilyVortexTwists (C : YM.Family g.core) (o : YM.Extraction.Order) (D : CentreData g) : Prop :=
  ∃ ρ : ℝ, 0 < ρ ∧ ∃ j k : Axis, j ≠ D.a ∧ j ≠ D.i.val ∧ k ≠ D.a ∧ k ≠ D.i.val ∧ j ≠ k ∧
    ∀ᶠ x in o.fuse, ∃ (K : ℕ) (c B : ℕ → Side) (lam0 : ℝ),
      (∀ m, c (m + 1) = B m * c m) ∧ c K = C.side x.1 x.2 ∧ B K = 2 ∧
      xvortexDeficit (q := D.q + 1) (G := g.core) (x := fun _ => c 0) D.a (C.beta x.1 x.2) D.z D.i (-1)
        ≤ Real.exp (-lam0) ∧
      (∀ m < K + 1, ∀ e : ZMod (D.q + 1),
        twistDefect g.core (D.q + 1) D.a (C.beta x.1 x.2) D.z D.i (wound (c m) (B m) ∅) (wound (c m) (B m) {j})
            (B m) e
          ≤ Real.exp (-((BlockRoute.W (fun m => (B m : ℕ)) m : ℝ) ^ 2 * lam0)) / ((B m : ℝ) + 1) ∧
        twistDefect g.core (D.q + 1) D.a (C.beta x.1 x.2) D.z D.i (wound (c m) (B m) {j})
            (wound (c m) (B m) {k, j}) (B m) e
          ≤ Real.exp (-((BlockRoute.W (fun m => (B m : ℕ)) m : ℝ) ^ 2 * lam0)) / ((B m : ℝ) + 1)) ∧
      ρ * (C.S.a x.1 * ((c 0 : ℕ+) : ℕ)) ^ 2 ≤ lam0 - chainLoss g.core (C.beta x.1 x.2) j k c B (K + 1)

/-- **The twists' inputs give the blocks' inputs** (`blockSheet_le_of_twist`). -/
theorem familyVortexBlocks_of_twists (C : YM.Family g.core) (hm : C.Makes) (o : YM.Extraction.Order)
    (D : CentreData g) (h : FamilyVortexTwists C o D) : FamilyVortexBlocks C o D := by
  obtain ⟨ρ, hρ, j, k, hja, hji, hka, hki, hjk, hev⟩ := h
  refine ⟨ρ, hρ, j, k, hja, hji, hka, hki, hjk, hev.mono fun x hx => ?_⟩
  obtain ⟨K, c, B, lam0, hc, hcK, hBK, h0, htw, hloss⟩ := hx
  refine ⟨K, c, B, lam0, hc, hcK, hBK, h0, fun m hm' => ?_, hloss⟩
  have hβ := TimeDefectRoute.beta_nonneg hm x.1 x.2
  have hb1 : (0 : ℝ) < (B m : ℝ) + 1 := by positivity
  have hM : 0 ≤ Real.exp (-((BlockRoute.W (fun m => (B m : ℕ)) m : ℝ) ^ 2 * lam0)) / ((B m : ℝ) + 1) :=
    div_nonneg (Real.exp_pos _).le hb1.le
  have := blockSheet_le_of_twist (q := D.q + 1) (z := D.z) hβ D.i j k c B m hM
    (fun e => (htw m hm' e).1) (fun e => (htw m hm' e).2)
  rwa [mul_div_cancel₀ _ hb1.ne'] at this

/-- **The door, twist by twist: `FamilyVortexTwists` gives the vortex area law** (`vortexArea_of_blocks`). -/
theorem vortexArea_of_twists (C : YM.Family g.core) (hm : C.Makes) (o : YM.Extraction.Order) (D : CentreData g)
    (hDa : D.a = timeAxis) {ω : ℂ} (hz : IsScalar D.z ω) (hωq : ω ^ (D.q + 1) = 1)
    (h : FamilyVortexTwists C o D) : VortexArea C o D :=
  vortexArea_of_blocks C hm o D hDa hz hωq (familyVortexBlocks_of_twists C hm o D h)

/-- **And the area law of every Wilson rectangle.** -/
theorem familyWilsonArea_of_twists (C : YM.Family g.core) (hm : C.Makes) (o : YM.Extraction.Order)
    (D : CentreData g) (hDa : D.a = timeAxis) {ω : ℂ} (hz : IsScalar D.z ω)
    (hωχ : ω = FluxSectors.chi (D.q + 1) 1) (hq : 1 ≤ D.q) (h : FamilyVortexTwists C o D) :
    WilsonAreaLaw.FamilyWilsonArea C o D.i.val :=
  familyWilsonArea_of_blocks C hm o D hDa hz hωχ hq (familyVortexBlocks_of_twists C hm o D h)

end Door

end YangMills.SheetKernel
