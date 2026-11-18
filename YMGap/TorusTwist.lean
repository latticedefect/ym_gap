import YMGap.TorusLeaf
import YMGap.VortexSquare

/-!
# The 't Hooft twist on the tori with four periods, and the `i` half of the vortex area exponent (2026-11-18)

Tom, 2026-11-18: "Build the twist".

`FluxSectors` builds the 't Hooft twist and its flux sectors on their cubic slices; `TorusLeaf` and `TorusLattice`
build the kernel of a cross-section with any three periods and the torus with four periods, without the twist
(`BoxFromDirections`: "the tori with four periods exist (`TorusLattice`, `TorusExtension`), the 't Hooft twist on them
does not"). This module builds it, by the proofs of `FluxSectors` with `Row a n` replaced by `GRow a y`.

## What is here

**1. On every cross-section `y`.** `gsheetField`, `gsmallLoop_sheet`, `gpotential_sheet`, `gconnect_sheet`,
`gconnect_sheet_right`, `gweight_sheet`, **`gheat_sheet`** (the centre twist is a symmetry of the kernel),
`gsheetPow`, **`gcentreTwists`** (the action of `ZMod q` on the leaves). `gPeriodDeficit`, the vortex deficit of the
torus with spatial periods `y` and time period `P`; **`gPeriodDeficit_double_le`**: it squares when `P` doubles, up to
`Z(P)²/Z(2P)` (`VortexSquare.excited_share_double_le` on this kernel).

**2. On the torus with four periods.** `xsheetTwist` (the twist on the faces of the plane `(i, a)` at the step `−1 → 0`
along `a`), `xtwEnergy`, `xtwistZ`; `xtwCost_spatial`, `xtwCost_timely`, `xtwEnergy_chain`, `xtwBare_chain`;
**`xtwistZ_eq_twTrace`**: the twisted partition function of the torus with periods `x` is the twisted trace of the
kernel of `rest a x` along `a`, for every axis `a`. `xvortexDeficit`; **`xvortexDeficit_eq_period`**: cut along `a` it
is `gPeriodDeficit` at the period `x a`.

**3. The exchange of `i` and `a`.** **`xsheetTwist_swap`**: the sheet at `(xᵢ, x_a) = (−1, −1)` seen from `i` is the
sheet of the axis `i` in the direction `a`, with `w⁻¹`; **`xvortexDeficit_swap`**: the vortex deficit is the same cut
along `a` or along `i` (the identity `scratch_vortex_letter/` finds in all 153 pairs of the exact `ℤ₂` tori).

**4. Both halves of the area exponent.** **`xvortexDeficit_double_a`** (doubling the period along `a`) and
**`xvortexDeficit_double_i`** (doubling the period along `i`): for two tori that agree off that axis,
`Φ(x') ≤ Φ(x)² · Z(x)²/Z(x')`, at every `β ≥ 0`, every central `z` of finite order. So the cross-section `(i, a)` of
the twist squares the deficit in both of its directions, each doubling paid for by the defect of that direction.

**5. The chain** (Tom: "commit it and wire it up"). `xvortexDeficit_nonneg`; **`xvortexDeficit_quad`**: both
doublings of the cross-section, `Φ(x'') ≤ Φ(x)⁴ · (Z(x)²/Z(x'))² · Z(x')²/Z(x'')`; **`pow_four_chain`**: the recursion
`φ_{k+1} ≤ φ_k⁴ r_k` gives `φ_K ≤ φ_0^{4^K} ∏ r_k^{4^{K−1−k}}`; **`xvortexDeficit_chain`**: along a chain of tori whose
cross-section `(i, a)` doubles in both directions at each step, `Φ(x K) ≤ Φ(x 0)^{4^K} ∏_k R_k^{4^{K−1−k}}`. The
cross-section of `x K` has `4^K` times the plaquettes of that of `x 0`, so this is the area letter on the twist's sheet
(`VortexLetter`), with the start torus's deficit as the letter: `p = (Φ(x 0) e^δ)^{1/A_0}` when `R_k ≤ e^{d_k}` and
`δ = Σ 4^{−k−1} d_k`.

## What it does not do, and what wires it to `VortexArea`

* The sheet's own directions `(j, k)`: there positivity bounds the deficit from below only, so the chain holds them
  fixed; a bound on the growth of the deficit along the sheet is not here.
* The defects `R_k` of the steps are not bounded here.
* The family's sides are their blocks times the start cube (`FluxCost.FamilyVortexStart`: `side = W_k · n₀`, the blocks
  odd), not doublings; the `b`-fold form of the squaring (each sector's `Z_e(bN) ≤ Z_e(N)^b`, as `BoxWinding.wind_nonneg`
  has it for any positive kernel) would put the chain on their blocks, with `FamilyVortexStart` (from `FamilyOwnStart`)
  as its start. Not done here.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.TorusTwist

open MeasureTheory Function
open YM YM.Lattice YM.Wilson YM.Slice YM.TimeKernel YM.Analysis
open YangMills.TorusLeaf YangMills.FluxSectors YangMills.FluxCost YangMills.VortexSquare
open scoped BigOperators Matrix.Norms.Frobenius

variable {G : Gauge} (a : Axis) {y : Flat a → Side}

/-- **The sheet field on the cross-section `y`**: `w` on the links along `i` in the plane `xᵢ = s`, `1` elsewhere. -/
def gsheetField (w : G.El) (i : Flat a) (s : Per (y i)) : GLeaf G a y :=
  fun p => if p.2 = i ∧ p.1 i = s then w else 1

variable {a}

lemma gsheetField_central {w : G.El} (hw : ∀ h, w * h = h * w) (i : Flat a) (s : Per (y i)) (p : GTile a y)
    (h : G.El) : gsheetField a w i s p * h = h * gsheetField a w i s p := by
  unfold gsheetField
  split_ifs
  · exact hw h
  · simp

lemma gsheetField_forward (w : G.El) (i : Flat a) (s : Per (y i)) (v : GRow a y) {b c : Flat a} (hbc : b ≠ c) :
    gsheetField a w i s (gforward a v c, b) = gsheetField a w i s (v, b) := by
  unfold gsheetField
  by_cases hb : b = i
  · subst hb
    have h1 : gforward a v c b = v b := by
      simp [gforward, hbc]
    simp only [h1]
  · simp [hb]

theorem gsmallLoop_sheet {w : G.El} (hw : ∀ h, w * h = h * w) (i : Flat a) (s : Per (y i)) (X : GLeaf G a y)
    (f : GSmallFace a y) : gsmallLoop a (gsheetField a w i s * X) f = gsmallLoop a X f := by
  obtain ⟨v, ⟨⟨b, c⟩, hbc⟩⟩ := f
  have hne : b ≠ c := by
    intro h
    rw [h] at hbc
    exact lt_irrefl _ hbc
  simp only [gsmallLoop, Pi.mul_apply]
  rw [gsheetField_forward w i s v hne, gsheetField_forward w i s v (Ne.symm hne)]
  exact loop_central (gsheetField_central hw i s _) (gsheetField_central hw i s _) _ _ _ _

theorem gpotential_sheet {w : G.El} (hw : ∀ h, w * h = h * w) (i : Flat a) (s : Per (y i)) (X : GLeaf G a y) :
    gpotential a (gsheetField a w i s * X) = gpotential a X := by
  unfold gpotential
  simp_rw [gsmallLoop_sheet hw i s X]

theorem gconnect_sheet {w : G.El} (hw : ∀ h, w * h = h * w) (i : Flat a) (s : Per (y i)) (X Y : GLeaf G a y)
    (u : GThread G a y) (p : GTile a y) :
    gconnect a (gsheetField a w i s * X) (gsheetField a w i s * Y) u p = gconnect a X Y u p := by
  simp only [gconnect, Pi.mul_apply]
  exact loop_central_one (gsheetField_central hw i s p) _ _ _ _

theorem gweight_sheet {w : G.El} (hw : ∀ h, w * h = h * w) (i : Flat a) (s : Per (y i)) (β : ℝ)
    (X Y : GLeaf G a y) (u : GThread G a y) :
    gweight a β (gsheetField a w i s * X) (gsheetField a w i s * Y) u = gweight a β X Y u := by
  unfold gweight gevenPart gtransition
  simp_rw [gpotential_sheet hw i s, gconnect_sheet hw i s]

/-- **The centre twist is a symmetry of the kernel of every cross-section**: `K(κX, κY) = K(X, Y)`. -/
theorem gheat_sheet {w : G.El} (hw : ∀ h, w * h = h * w) (i : Flat a) (s : Per (y i)) (β : ℝ)
    (X Y : GLeaf G a y) : gheat a β (gsheetField a w i s * X) (gsheetField a w i s * Y) = gheat a β X Y := by
  unfold gheat
  simp_rw [gweight_sheet hw i s]

/-- **The centre twist of the later slice is the 't Hooft twist of the temporal plaquettes on the sheet.** -/
theorem gconnect_sheet_right {w : G.El} (hw : ∀ h, w * h = h * w) (i : Flat a) (s : Per (y i))
    (X Y : GLeaf G a y) (u : GThread G a y) (p : GTile a y) :
    gconnect a X (gsheetField a w i s * Y) u p = (gsheetField a w i s p)⁻¹ * gconnect a X Y u p := by
  simp only [gconnect, Pi.mul_apply]
  exact loop_central_right (gsheetField_central hw i s p) _ _ _ _

lemma gsheetField_one (i : Flat a) (s : Per (y i)) : gsheetField a (1 : G.El) i s = 1 := by
  funext p
  simp [gsheetField]

/-! ### The action of `ZMod q` -/

variable {q : ℕ} [NeZero q] {z : G.El}

def gsheetPow (z : G.El) (i : Flat a) (s : Per (y i)) (k : ZMod q) : GLeaf G a y := gsheetField a (z ^ k.val) i s

lemma gsheetPow_add (hzq : z ^ q = 1) (i : Flat a) (s : Per (y i)) (j k : ZMod q) :
    gsheetPow (a := a) z i s (j + k) = gsheetPow z i s j * gsheetPow z i s k := by
  funext p
  simp only [gsheetPow, gsheetField, Pi.mul_apply]
  split_ifs
  · rw [ZMod.val_add, pow_mod_of_pow_eq_one hzq, pow_add]
  · simp

lemma gsheetPow_zero (i : Flat a) (s : Per (y i)) : gsheetPow (a := a) (q := q) z i s 0 = 1 := by
  funext p
  simp [gsheetPow, gsheetField]

variable (a)

/-- **The centre twists on a sheet of the cross-section `y`.** -/
def gcentreTwists (hzq : z ^ q = 1) (i : Flat a) (s : Per (y i)) : Twists (gtrans G a y) q where
  act k X := gsheetPow z i s k * X
  act_add j k X := by rw [gsheetPow_add hzq, mul_assoc]
  act_zero X := by rw [gsheetPow_zero, one_mul]
  cont k := continuous_const_mul _
  preserves k := MeasureTheory.measurePreserving_mul_left (gtrans G a y) _

variable {a}

lemma gcentreTwists_act (hzq : z ^ q = 1) (i : Flat a) (s : Per (y i)) (k : ZMod q) (X : GLeaf G a y) :
    (gcentreTwists a hzq i s).act k X = gsheetField a (z ^ k.val) i s * X := rfl

/-! ### The vortex deficit of the torus with spatial periods `y` and time period `P` -/

/-- `Φ(y; N + 1) = Σ_{e≠0} Z_e(N + 1) / Z(y; N + 1)`. -/
def gPeriodDeficit (β : ℝ) (hzq : z ^ q = 1) (i : Flat a) (s : Per (y i)) (N : ℕ) : ℝ :=
  (∑ e ∈ Finset.univ.erase (0 : ZMod q), (flux (gcentreTwists a hzq i s) (gheat a β) N e).re)
    / (gZ G a y β (N + 1)).re

/-- **On every cross-section the vortex deficit squares when the period doubles, up to the time defect**. -/
theorem gPeriodDeficit_double_le {β : ℝ} (hβ : 0 ≤ β) (hz : ∀ h, z * h = h * z) (hzq : z ^ q = 1)
    (i : Flat a) (s : Per (y i)) (N : ℕ) :
    gPeriodDeficit (G := G) β hzq i s (2 * N + 1)
      ≤ gPeriodDeficit (G := G) β hzq i s N ^ 2
        * ((gZ G a y β (N + 1)).re ^ 2 / (gZ G a y β (2 * (N + 1))).re) := by
  letI : @BorelSpace (GLeaf G a y) (MetricSpace.toPseudoMetricSpace (α := GLeaf G a y)).toUniformSpace.toTopologicalSpace (inferInstance : MeasurableSpace _) := borelGLeaf _
  letI : @SecondCountableTopology (GLeaf G a y) (MetricSpace.toPseudoMetricSpace (α := GLeaf G a y)).toUniformSpace.toTopologicalSpace := secondGLeaf _
  letI : @CompactSpace (GLeaf G a y) (MetricSpace.toPseudoMetricSpace (α := GLeaf G a y)).toUniformSpace.toTopologicalSpace := (inferInstance : CompactSpace (GLeaf G a y))
  set ρ := gcentreTwists a hzq i s with hρ
  have hinv : Invariant ρ (gheat a β) := by
    intro k X Y
    rw [hρ, gcentreTwists_act, gcentreTwists_act]
    exact gheat_sheet (pow_central hz k.val) i s β X Y
  have hZ2 : 0 < (closed (gtrans G a y) (List.replicate (2 * (N + 1)) (gheat a β))).re :=
    gZ_pos a β hβ (by omega)
  have h := excited_share_double_le hinv (gstep_positive a hβ) (gheat_cont a β) N hZ2
  unfold gPeriodDeficit
  rw [show 2 * N + 1 + 1 = 2 * (N + 1) by ring]
  exact h

/-! ## The twist on the torus with four periods -/

section XTorus

open YangMills.TorusLattice

variable {G : Gauge} {x : Axis → Side} (a : Axis)

/-- **The 't Hooft twist on the faces of the torus with periods `x`**: the plaquettes of the plane `(i, a)` at the
step from `−1` to `0` along `a`, with corner at `xᵢ = s`, carry `w⁻¹` oriented `(i, a)` and `w` oriented `(a, i)`. -/
def xsheetTwist (w : G.El) (i : Flat a) (s : Per (rest a x i)) (f : XSite x × AxPair) : G.El :=
  if f.1 a = -1 ∧ f.1 i.val = s then
    (if f.2.val = (i.val, a) then w⁻¹ else if f.2.val = (a, i.val) then w else 1)
  else 1

/-- The Wilson energy with a twist on every face. -/
def xtwEnergy (τ : XSite x × AxPair → G.El) (U : XConfig G x) : ℝ := ∑ f, G.price (τ f * xface U f)

/-- **The partition function of the torus with periods `x` and a twist.** -/
def xtwistZ (G : Gauge) (x : Axis → Side) (τ : XSite x × AxPair → G.El) (β : ℝ) : ℝ :=
  ∫ U, Real.exp (-β * xtwEnergy τ U) ∂(xprior G x)

variable {a}

lemma xsheetTwist_spatial (w : G.El) (i : Flat a) (s : Per (rest a x i)) (t : Per (x a))
    (f : GSmallFace a (rest a x)) : xsheetTwist a w i s (xspatialFace a t f) = 1 := by
  obtain ⟨v, ⟨⟨b, c⟩, h⟩⟩ := f
  have h1 : ((b.val, c.val) : Axis × Axis) ≠ (i.val, a) := fun e => c.property (congrArg Prod.snd e)
  have h2 : ((b.val, c.val) : Axis × Axis) ≠ (a, i.val) := fun e => b.property (congrArg Prod.fst e)
  unfold xsheetTwist xspatialFace
  simp [h1, h2]

lemma xtwCost_spatial (w : G.El) (i : Flat a) (s : Per (rest a x i)) (F : XCircle G a x) (t : Per (x a))
    (f : GSmallFace a (rest a x)) :
    G.price (xsheetTwist a w i s (xspatialFace a t f) * xface (xchain a F) (xspatialFace a t f))
      = G.price (gsmallLoop a (F t).1 f) := by
  rw [xsheetTwist_spatial, one_mul, xraw_cost]

/-- **A temporal plaquette with the twist is the temporal plaquette of a twisted later slice.** -/
lemma xtwCost_timely {w : G.El} (hw : ∀ h, w * h = h * w) (i : Flat a) (s : Per (rest a x i)) (F : XCircle G a x)
    (t : Per (x a)) (v : GTile a (rest a x)) :
    G.price (xsheetTwist a w i s (xtimely a t v) * xface (xchain a F) (xtimely a t v))
      = G.price (gconnect a (F t).1 (gsheetField a (if t = -1 then w else 1) i s * (F (t + 1)).1) (F t).2 v) := by
  obtain ⟨u, b⟩ := v
  have hc := gsheetField_central (ite_central hw (t = -1)) i s (u, b)
  rw [gconnect_sheet_right (ite_central hw (t = -1)) i s]
  have hbi : ((b : Axis) = (i : Axis)) ↔ b = i := Subtype.val_inj
  by_cases h : b.val < a
  · have hf : xface (xchain a F) (xtimely a t (u, b)) = gconnect a (F t).1 (F (t + 1)).1 (F t).2 (u, b) := by
      unfold xtimely xord
      rw [dif_pos h]
      simp [xface, gconnect]
    have hτ : xsheetTwist a w i s (xtimely a t (u, b))
        = (gsheetField a (if t = -1 then w else 1) i s (u, b))⁻¹ := by
      unfold xsheetTwist xtimely xord gsheetField
      rw [dif_pos h]
      simp only [xplane_pos, xplane_row]
      have hne : ((b : Axis), a) ≠ (a, (i : Axis)) := fun e => b.property (congrArg Prod.fst e)
      by_cases ht : t = -1 <;> by_cases hb : b = i <;> by_cases hu : u i = s <;>
        simp [ht, hb, hu, hne, Prod.ext_iff, hbi]
    rw [hτ, hf]
  · have hf : xface (xchain a F) (xtimely a t (u, b)) = (gconnect a (F t).1 (F (t + 1)).1 (F t).2 (u, b))⁻¹ := by
      unfold xtimely xord
      rw [dif_neg h]
      simp [xface, gconnect, mul_assoc]
    have hτ : xsheetTwist a w i s (xtimely a t (u, b)) = gsheetField a (if t = -1 then w else 1) i s (u, b) := by
      unfold xsheetTwist xtimely xord gsheetField
      rw [dif_neg h]
      simp only [xplane_pos, xplane_row]
      have hne : (a, (b : Axis)) ≠ ((i : Axis), a) := fun e => i.property (congrArg Prod.fst e).symm
      have hia : (i : Axis) ≠ a := i.property
      by_cases ht : t = -1 <;> by_cases hb : b = i <;> by_cases hu : u i = s <;>
        simp [ht, hb, hu, hne, Prod.ext_iff, hbi, hia, Ne.symm hia]
    rw [hτ, hf]
    set c := gsheetField a (if t = -1 then w else 1) i s (u, b)
    set X := gconnect a (F t).1 (F (t + 1)).1 (F t).2 (u, b)
    rw [show c * X⁻¹ = (X * c⁻¹)⁻¹ by group, G.price_inv, ← inv_central hc]

/-- **The twisted energy is the sum over the layers, with the later slice of the last step twisted.** -/
theorem xtwEnergy_chain {w : G.El} (hw : ∀ h, w * h = h * w) (i : Flat a) (s : Per (rest a x i))
    (F : XCircle G a x) :
    xtwEnergy (xsheetTwist a w i s) (xchain a F) = ∑ t : Per (x a), (gpotential a (F t).1
      + gtransition a (F t).1 (gsheetField a (if t = -1 then w else 1) i s * (F (t + 1)).1) (F t).2) := by
  rw [xtwEnergy, ← Equiv.sum_comp (Equiv.ofBijective _ (xcalendar (x := x) a)), Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type, Equiv.ofBijective_apply, Sum.elim_inl, Sum.elim_inr, xtwCost_spatial,
    xtwCost_timely hw]
  simp [gpotential, gtransition, Fintype.sum_prod_type, Finset.sum_add_distrib]

/-- **The twisted weight is the product of the layer weights, the last one twisted.** -/
theorem xtwBare_chain {w : G.El} (hw : ∀ h, w * h = h * w) (i : Flat a) (s : Per (rest a x i))
    (F : XCircle G a x) (β : ℝ) :
    Real.exp (-β * xtwEnergy (xsheetTwist a w i s) (xchain a F))
      = ∏ t, (if t = -1 then (fun X Y u => gweight a β X (gsheetField a w i s * Y) u)
          else gweight a β) (F t).1 (F (t + 1)).1 (F t).2 := by
  have hW : ∀ t : Per (x a), (if t = -1 then (fun X Y u => gweight a β X (gsheetField a w i s * Y) u)
        else gweight a β) (F t).1 (F (t + 1)).1 (F t).2
      = gevenPart a β (F t).1 * Real.exp (-β * gtransition a (F t).1
          (gsheetField a (if t = -1 then w else 1) i s * (F (t + 1)).1) (F t).2) * gevenPart a β (F (t + 1)).1 := by
    intro t
    by_cases ht : t = -1
    · simp only [ht, if_true]
      unfold gweight
      rw [show gevenPart a β (gsheetField a w i s * (F (-1 + 1)).1) = gevenPart a β (F (-1 + 1)).1 by
        unfold gevenPart; rw [gpotential_sheet hw]]
    · simp only [ht, if_false, gsheetField_one, one_mul]
      rfl
  simp_rw [hW]
  rw [xtwEnergy_chain hw]
  unfold gevenPart
  simp_rw [← Real.exp_add, ← Real.exp_sum]
  congr 1
  have he : ∑ t : Per (x a), gpotential a (F (t + 1)).1 = ∑ t, gpotential a (F t).1 :=
    Equiv.sum_comp (Equiv.addRight (1 : Per (x a))) fun t => gpotential a (F t).1
  simp only [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, he]
  ring

lemma closedF_last {X : Type*} [MeasurableSpace X] (μ : Measure X) (k k' : K X) (N : ℕ) :
    closedF μ (fun i : Fin (N + 1) => if (i : ℕ) = N + 1 - 1 then k' else k)
      = closedF μ (Fin.snoc (α := fun _ => K X) (fun _ : Fin N => k) k') := by
  congr 1
  funext j
  induction j using Fin.lastCases with
  | last => simp [Fin.snoc_last]
  | cast j =>
    rw [Fin.snoc_castSucc, if_neg]
    simp only [Fin.val_castSucc, Nat.add_sub_cancel]
    exact j.isLt.ne

variable (a)

/-- **The twisted partition function of the torus with periods `x` is the twisted trace along any axis `a`**:
`Z_twisted = Tr(κᵏ K^{x a})` for the kernel of the cross-section `rest a x`. -/
theorem xtwistZ_eq_twTrace (β : ℝ) {q : ℕ} [NeZero q] {z : G.El} (hz : ∀ h, z * h = h * z) (hzq : z ^ q = 1)
    (i : Flat a) (s : Per (rest a x i)) (k : ZMod q) {N : ℕ} (hN : ((x a : ℕ+) : ℕ) = N + 1) :
    (xtwistZ G x (xsheetTwist a (z ^ k.val) i s) β : ℂ)
      = twTrace (gtrans G a (rest a x)) (gheat a β) ((gcentreTwists a hzq i s).act k) N := by
  have hw : ∀ h, z ^ k.val * h = h * z ^ k.val := pow_central hz k.val
  have h1 : xtwistZ G x (xsheetTwist a (z ^ k.val) i s) β
      = ∫ F, Real.exp (-β * xtwEnergy (xsheetTwist a (z ^ k.val) i s) (xchain a F)) ∂(xspread G a x) := by
    unfold xtwistZ
    exact ((xchain_volume (G := G) (x := x) a).integral_comp
      (xhomeo (G := G) (x := x) a).toMeasurableEquiv.measurableEmbedding
      (fun U => Real.exp (-β * xtwEnergy (xsheetTwist a (z ^ k.val) i s) U))).symm
  have h2 : xtwistZ G x (xsheetTwist a (z ^ k.val) i s) β
      = ∫ F : XCircle G a x, ∏ t, (if t = -1 then
          (fun X Y u => gweight a β X (gsheetField a (z ^ k.val) i s * Y) u)
          else gweight a β) (F t).1 (F (t + 1)).1 (F t).2 ∂(xspread G a x) := by
    rw [h1]
    exact integral_congr_ae (Filter.Eventually.of_forall fun F => xtwBare_chain hw i s F β)
  haveI : NeZero ((x a : ℕ+) : ℕ) := ⟨(x a).pos.ne'⟩
  have hcw : Continuous fun p : GLeaf G a (rest a x) × GLeaf G a (rest a x) × GThread G a (rest a x) =>
      gweight a β p.1 (gsheetField a (z ^ k.val) i s * p.2.1) p.2.2 := by
    unfold gweight gevenPart gtransition gconnect gpotential
    fun_prop
  have hk1 : ∀ X Y : GLeaf G a (rest a x),
      gheat a β X Y = ((∫ u, gweight a β X Y u ∂(gthreads G a (rest a x)) : ℝ) : ℂ) :=
    fun X Y => gheat_eq_heatR a β X Y
  have hk2 : ∀ X Y : GLeaf G a (rest a x), tw (gheat a β) ((gcentreTwists a hzq i s).act k) X Y
      = ((∫ u, gweight a β X (gsheetField a (z ^ k.val) i s * Y) u ∂(gthreads G a (rest a x)) : ℝ) : ℂ) :=
    fun X Y => gheat_eq_heatR a β X _
  have h3 := integral_circle_twisted (gtrans G a (rest a x)) (gthreads G a (rest a x)) ((x a : ℕ+) : ℕ)
    (gweight a β) (fun X Y u => gweight a β X (gsheetField a (z ^ k.val) i s * Y) u)
    (gweight_cont a β) hcw (gheat a β) (tw (gheat a β) ((gcentreTwists a hzq i s).act k)) hk1 hk2
  rw [h2]
  unfold xspread xlayerLaw at *
  rw [h3]
  unfold twTrace
  have key : ∀ M : ℕ, M = N + 1 → ∀ [NeZero M],
      closedF (gtrans G a (rest a x)) (fun j : Fin M => if (j : ℕ) = M - 1
        then tw (gheat a β) ((gcentreTwists a hzq i s).act k) else gheat a β)
      = closedF (gtrans G a (rest a x)) (Fin.snoc (α := fun _ => K (GLeaf G a (rest a x)))
          (fun _ : Fin N => gheat a β) (tw (gheat a β) ((gcentreTwists a hzq i s).act k))) := by
    intro M hM _
    subst hM
    exact closedF_last _ _ _ N
  exact key _ hN

/-! ### The vortex deficit of the torus with four periods, and the exchange of `i` and `a` -/

variable {q : ℕ} [NeZero q]

/-- **The vortex deficit of the torus with periods `x`** for the twist on the sheet of the plane `(i, a)`. -/
def xvortexDeficit (β : ℝ) (z : G.El) (i : Flat a) (s : Per (rest a x i)) : ℝ :=
  1 - (q : ℝ)⁻¹ * ∑ k : ZMod q, xtwistZ G x (xsheetTwist a (z ^ k.val) i s) β / boxZ G x β

variable {a}

/-- **Cut along `a`, it is the vortex deficit of the kernel of the cross-section `rest a x` at the period `x a`.** -/
theorem xvortexDeficit_eq_period {β : ℝ} (hβ : 0 ≤ β) {z : G.El} (hz : ∀ h, z * h = h * z) (hzq : z ^ q = 1) (i : Flat a)
    (s : Per (rest a x i)) {N : ℕ} (hN : ((x a : ℕ+) : ℕ) = N + 1) :
    xvortexDeficit (q := q) (G := G) (x := x) a β z i s = gPeriodDeficit (G := G) (y := rest a x) β hzq i s N := by
  letI : @BorelSpace (GLeaf G a (rest a x)) (MetricSpace.toPseudoMetricSpace (α := GLeaf G a (rest a x))).toUniformSpace.toTopologicalSpace (inferInstance : MeasurableSpace _) := borelGLeaf _
  letI : @SecondCountableTopology (GLeaf G a (rest a x)) (MetricSpace.toPseudoMetricSpace (α := GLeaf G a (rest a x))).toUniformSpace.toTopologicalSpace := secondGLeaf _
  letI : @CompactSpace (GLeaf G a (rest a x)) (MetricSpace.toPseudoMetricSpace (α := GLeaf G a (rest a x))).toUniformSpace.toTopologicalSpace := (inferInstance : CompactSpace (GLeaf G a (rest a x)))
  set ρ := gcentreTwists a hzq i s with hρ
  have hZ : (gZ G a (rest a x) β (N + 1)).re = boxZ G x β := by
    have h1 := boxZ_eq_gZ (G := G) (x := x) a β
    rw [hN] at h1
    rw [← h1, Complex.ofReal_re]
  have hsum : (gZ G a (rest a x) β (N + 1)).re
      = (∑ e ∈ Finset.univ.erase (0 : ZMod q), (flux ρ (gheat a β) N e).re) + (flux ρ (gheat a β) N 0).re := by
    rw [gZ, closed_eq_sum_flux (ρ := ρ), Complex.re_sum, Finset.sum_erase_add _ _ (Finset.mem_univ _)]
    rfl
  have h0 : (flux ρ (gheat a β) N 0).re
      = (q : ℝ)⁻¹ * ∑ k : ZMod q, xtwistZ G x (xsheetTwist a (z ^ k.val) i s) β := by
    unfold flux
    have hk : ∀ k : ZMod q, twTrace (gtrans G a (rest a x)) (gheat a β) (ρ.act k) N
        = (xtwistZ G x (xsheetTwist a (z ^ k.val) i s) β : ℂ) :=
      fun k => (xtwistZ_eq_twTrace a β hz hzq i s k hN).symm
    simp_rw [hk, mul_zero, neg_zero, AddChar.map_zero_eq_one, one_mul]
    rw [show ((q : ℂ)⁻¹) = (((q : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul, Complex.re_sum]
    simp
  have hZpos : 0 < boxZ G x β := by
    rw [← hZ]
    exact gZ_pos a β hβ (by omega)
  unfold xvortexDeficit gPeriodDeficit
  rw [← hρ, hZ]
  have hex : (∑ e ∈ Finset.univ.erase (0 : ZMod q), (flux ρ (gheat a β) N e).re)
      = boxZ G x β - (flux ρ (gheat a β) N 0).re := by linarith
  rw [hex, h0, ← Finset.sum_div]
  field_simp

/-- **The sheet at `−1` seen from `i`**: the twist on the faces of the plane `(i, a)` at the corner `(xᵢ, x_a) = (−1, −1)`
is the twist of the sheet of the axis `i` in the direction `a`, with `w⁻¹`. -/
lemma xsheetTwist_swap (w : G.El) (i : Flat a) :
    xsheetTwist (x := x) a w i (-1) = xsheetTwist (x := x) i.val w⁻¹ ⟨a, Ne.symm i.property⟩ (-1) := by
  have hia : i.val ≠ a := i.property
  funext f
  unfold xsheetTwist
  split_ifs <;> simp_all [Prod.ext_iff]

lemma pow_val_neg {z : G.El} (hzq : z ^ q = 1) (k : ZMod q) : (z ^ k.val)⁻¹ = z ^ (-k).val := by
  have h : z ^ (-k).val * z ^ k.val = 1 := by
    rw [← pow_add, ← pow_mod_of_pow_eq_one hzq, ← ZMod.val_add, neg_add_cancel, ZMod.val_zero, pow_zero]
  exact (eq_inv_of_mul_eq_one_left h).symm

/-- **The vortex deficit is the same cut along `a` or along `i`**, for the sheet at `−1`. -/
theorem xvortexDeficit_swap (β : ℝ) {z : G.El} (hzq : z ^ q = 1) (i : Flat a) :
    xvortexDeficit (q := q) (G := G) (x := x) a β z i (-1)
      = xvortexDeficit (q := q) (G := G) (x := x) i.val β z ⟨a, Ne.symm i.property⟩ (-1) := by
  unfold xvortexDeficit
  congr 2
  rw [show (∑ k : ZMod q, xtwistZ G x (xsheetTwist a (z ^ k.val) i (-1)) β / boxZ G x β)
      = ∑ k : ZMod q, xtwistZ G x (xsheetTwist i.val (z ^ (-k).val) ⟨a, Ne.symm i.property⟩ (-1)) β / boxZ G x β from
    Finset.sum_congr rfl fun k _ => by rw [xsheetTwist_swap, pow_val_neg hzq]]
  exact Equiv.sum_comp (Equiv.neg (ZMod q))
    (fun k => xtwistZ G x (xsheetTwist i.val (z ^ k.val) ⟨a, Ne.symm i.property⟩ (-1)) β / boxZ G x β)

/-- **The `i` half: doubling the period along `i` squares the vortex deficit, up to the defect along `i`.** For two
tori with the same periods across `i` and `x'ᵢ = 2xᵢ`: `Φ(x') ≤ Φ(x)² · Z(x)²/Z(x')`. With
`VortexSquare.periodDeficit_double_le` (the time half) the twist's cross-section `(i, a)` squares in both of its
directions. -/
theorem xvortexDeficit_double_i {β : ℝ} (hβ : 0 ≤ β) {z : G.El} (hz : ∀ h, z * h = h * z) (hzq : z ^ q = 1)
    (i : Flat a) (x x' : Axis → Side) (hrest : rest i.val x' = rest i.val x) {N : ℕ}
    (hN : ((x i.val : ℕ+) : ℕ) = N + 1) (hN' : ((x' i.val : ℕ+) : ℕ) = 2 * (N + 1)) :
    xvortexDeficit (q := q) (G := G) (x := x') a β z i (-1)
      ≤ xvortexDeficit (q := q) (G := G) (x := x) a β z i (-1) ^ 2 * (boxZ G x β ^ 2 / boxZ G x' β) := by
  rw [xvortexDeficit_swap (x := x') β hzq i, xvortexDeficit_swap (x := x) β hzq i,
    xvortexDeficit_eq_period hβ hz hzq ⟨a, Ne.symm i.property⟩ (-1) (N := 2 * N + 1) (by omega),
    xvortexDeficit_eq_period hβ hz hzq ⟨a, Ne.symm i.property⟩ (-1) hN]
  have hZ : (gZ G i.val (rest i.val x) β (N + 1)).re = boxZ G x β := by
    have h1 := boxZ_eq_gZ (G := G) (x := x) i.val β
    rw [hN] at h1
    rw [← h1, Complex.ofReal_re]
  have hZ' : (gZ G i.val (rest i.val x') β (2 * (N + 1))).re = boxZ G x' β := by
    have h1 := boxZ_eq_gZ (G := G) (x := x') i.val β
    rw [hN'] at h1
    rw [← h1, Complex.ofReal_re]
  rw [← hZ, ← hZ']
  have key : ∀ y y' : Flat i.val → Side, y' = y →
      gPeriodDeficit (G := G) (y := y') β hzq ⟨a, Ne.symm i.property⟩ (-1) (2 * N + 1)
        ≤ gPeriodDeficit (G := G) (y := y) β hzq ⟨a, Ne.symm i.property⟩ (-1) N ^ 2
          * ((gZ G i.val y β (N + 1)).re ^ 2 / (gZ G i.val y' β (2 * (N + 1))).re) := by
    intro y y' h
    subst h
    exact gPeriodDeficit_double_le hβ hz hzq _ _ N
  exact key _ _ hrest

/-- **The time half on the torus with four periods: doubling the period along `a` squares the vortex deficit**, up to
the defect along `a`. For two tori with the same periods across `a` and `x'_a = 2x_a`. -/
theorem xvortexDeficit_double_a {β : ℝ} (hβ : 0 ≤ β) {z : G.El} (hz : ∀ h, z * h = h * z) (hzq : z ^ q = 1)
    (i : Flat a) (x x' : Axis → Side) (hrest : rest a x' = rest a x) {N : ℕ}
    (hN : ((x a : ℕ+) : ℕ) = N + 1) (hN' : ((x' a : ℕ+) : ℕ) = 2 * (N + 1)) :
    xvortexDeficit (q := q) (G := G) (x := x') a β z i (-1)
      ≤ xvortexDeficit (q := q) (G := G) (x := x) a β z i (-1) ^ 2 * (boxZ G x β ^ 2 / boxZ G x' β) := by
  rw [xvortexDeficit_eq_period (x := x') hβ hz hzq i (-1) (N := 2 * N + 1) (by omega),
    xvortexDeficit_eq_period (x := x) hβ hz hzq i (-1) hN]
  have hZ : (gZ G a (rest a x) β (N + 1)).re = boxZ G x β := by
    have h1 := boxZ_eq_gZ (G := G) (x := x) a β
    rw [hN] at h1
    rw [← h1, Complex.ofReal_re]
  have hZ' : (gZ G a (rest a x') β (2 * (N + 1))).re = boxZ G x' β := by
    have h1 := boxZ_eq_gZ (G := G) (x := x') a β
    rw [hN'] at h1
    rw [← h1, Complex.ofReal_re]
  rw [← hZ, ← hZ']
  have key : ∀ y y' : Flat a → Side, y' = y →
      gPeriodDeficit (G := G) (y := y') β hzq i (-1) (2 * N + 1)
        ≤ gPeriodDeficit (G := G) (y := y) β hzq i (-1) N ^ 2
          * ((gZ G a y β (N + 1)).re ^ 2 / (gZ G a y' β (2 * (N + 1))).re) := by
    intro y y' h
    subst h
    exact gPeriodDeficit_double_le hβ hz hzq _ _ N
  exact key _ _ hrest

/-! ### The chain: both doublings, iterated, give the area letter on the twist's sheet -/

/-- The vortex deficit of a torus with four periods is nonnegative. -/
lemma xvortexDeficit_nonneg {β : ℝ} (hβ : 0 ≤ β) {z : G.El} (hz : ∀ h, z * h = h * z) (hzq : z ^ q = 1)
    (i : Flat a) (s : Per (rest a x i)) {N : ℕ} (hN : ((x a : ℕ+) : ℕ) = N + 1) :
    0 ≤ xvortexDeficit (q := q) (G := G) (x := x) a β z i s := by
  letI : @BorelSpace (GLeaf G a (rest a x)) (MetricSpace.toPseudoMetricSpace (α := GLeaf G a (rest a x))).toUniformSpace.toTopologicalSpace (inferInstance : MeasurableSpace _) := borelGLeaf _
  letI : @SecondCountableTopology (GLeaf G a (rest a x)) (MetricSpace.toPseudoMetricSpace (α := GLeaf G a (rest a x))).toUniformSpace.toTopologicalSpace := secondGLeaf _
  letI : @CompactSpace (GLeaf G a (rest a x)) (MetricSpace.toPseudoMetricSpace (α := GLeaf G a (rest a x))).toUniformSpace.toTopologicalSpace := (inferInstance : CompactSpace (GLeaf G a (rest a x)))
  rw [xvortexDeficit_eq_period hβ hz hzq i s hN]
  unfold gPeriodDeficit
  have hinv : Invariant (gcentreTwists a hzq i s) (gheat a β) := by
    intro k X Y
    rw [gcentreTwists_act, gcentreTwists_act]
    exact gheat_sheet (pow_central hz k.val) i s β X Y
  exact div_nonneg (Finset.sum_nonneg fun e _ => flux_re_nonneg hinv (gstep_positive a hβ) (gheat_cont a β) N e)
    (gZ_pos a β hβ (by omega)).le

/-- **Both directions of the twist's cross-section doubled**: `x'` doubles the period along `i` of `x`, and `x''` the
period along `a` of `x'`; then `Φ(x'') ≤ Φ(x)⁴ · (Z(x)²/Z(x'))² · Z(x')²/Z(x'')`. -/
theorem xvortexDeficit_quad {β : ℝ} (hβ : 0 ≤ β) {z : G.El} (hz : ∀ h, z * h = h * z) (hzq : z ^ q = 1)
    (i : Flat a) (x x' x'' : Axis → Side) (h1 : rest i.val x' = rest i.val x) (h2 : rest a x'' = rest a x')
    {N M : ℕ} (hN : ((x i.val : ℕ+) : ℕ) = N + 1) (hN' : ((x' i.val : ℕ+) : ℕ) = 2 * (N + 1))
    (hM : ((x' a : ℕ+) : ℕ) = M + 1) (hM' : ((x'' a : ℕ+) : ℕ) = 2 * (M + 1)) :
    xvortexDeficit (q := q) (G := G) (x := x'') a β z i (-1)
      ≤ xvortexDeficit (q := q) (G := G) (x := x) a β z i (-1) ^ 4
        * ((boxZ G x β ^ 2 / boxZ G x' β) ^ 2 * (boxZ G x' β ^ 2 / boxZ G x'' β)) := by
  have hi := xvortexDeficit_double_i hβ hz hzq i x x' h1 hN hN'
  have ha := xvortexDeficit_double_a hβ hz hzq i x' x'' h2 hM hM'
  have h0 := xvortexDeficit_nonneg (x := x') hβ hz hzq i (-1) hM
  have hpos : ∀ y : Axis → Side, 0 < boxZ G y β := fun y => by
    have h := boxZ_eq_gZ (G := G) (x := y) a β
    have hp := gZ_pos (G := G) (y := rest a y) a β hβ (N := ((y a : ℕ+) : ℕ)) (y a).pos
    rw [← h, Complex.ofReal_re] at hp
    exact hp
  have hra : 0 ≤ boxZ G x' β ^ 2 / boxZ G x'' β := div_nonneg (sq_nonneg _) (hpos x'').le
  calc xvortexDeficit (q := q) (G := G) (x := x'') a β z i (-1)
      ≤ xvortexDeficit (q := q) (G := G) (x := x') a β z i (-1) ^ 2 * (boxZ G x' β ^ 2 / boxZ G x'' β) := ha
    _ ≤ (xvortexDeficit (q := q) (G := G) (x := x) a β z i (-1) ^ 2 * (boxZ G x β ^ 2 / boxZ G x' β)) ^ 2
          * (boxZ G x' β ^ 2 / boxZ G x'' β) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 hi 2) hra
    _ = _ := by ring

end XTorus

/-! ### The iteration -/

/-- **The recursion of the area exponent**: `φ_{k+1} ≤ φ_k⁴ r_k` gives `φ_K ≤ φ_0^{4^K} ∏_{k<K} r_k^{4^{K−1−k}}`. -/
theorem pow_four_chain (φ r : ℕ → ℝ) (hφ : ∀ k, 0 ≤ φ k) (hr : ∀ k, 0 ≤ r k)
    (h : ∀ k, φ (k + 1) ≤ φ k ^ 4 * r k) :
    ∀ K, φ K ≤ φ 0 ^ (4 ^ K) * ∏ k ∈ Finset.range K, r k ^ (4 ^ (K - 1 - k))
  | 0 => by simp
  | K + 1 => by
    have ih := pow_four_chain φ r hφ hr h K
    have hP : 0 ≤ ∏ k ∈ Finset.range K, r k ^ (4 ^ (K - 1 - k)) :=
      Finset.prod_nonneg fun k _ => pow_nonneg (hr k) _
    calc φ (K + 1) ≤ φ K ^ 4 * r K := h K
      _ ≤ (φ 0 ^ (4 ^ K) * ∏ k ∈ Finset.range K, r k ^ (4 ^ (K - 1 - k))) ^ 4 * r K :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hφ K) ih 4) (hr K)
      _ = φ 0 ^ (4 ^ (K + 1)) * ∏ k ∈ Finset.range (K + 1), r k ^ (4 ^ (K + 1 - 1 - k)) := by
          rw [Finset.prod_range_succ, mul_pow, ← pow_mul, ← pow_succ, ← Finset.prod_pow,
            show K + 1 - 1 - K = 0 by omega, pow_zero, pow_one]
          have hc : ∏ k ∈ Finset.range K, (r k ^ (4 ^ (K - 1 - k))) ^ 4
              = ∏ k ∈ Finset.range K, r k ^ (4 ^ (K + 1 - 1 - k)) :=
            Finset.prod_congr rfl fun k hk => by
              rw [Finset.mem_range] at hk
              rw [← pow_mul, ← pow_succ, show K - 1 - k + 1 = K + 1 - 1 - k by omega]
          rw [hc, mul_assoc]

section XChain

open YangMills.TorusLattice

variable {G : Gauge} {a : Axis} {q : ℕ} [NeZero q]

/-- **The area letter on the twist's sheet, from the doublings.** A chain of tori `x k`, each obtained from the last
by doubling the period along `i` (to `y k`) and then along `a`: the vortex deficit falls as
`Φ(x K) ≤ Φ(x 0)^{4^K} ∏_{k<K} R_k^{4^{K−1−k}}`, with `R_k` the product of the two defect factors of the step. The
cross-section `(i, a)` of `x K` has `4^K` times the plaquettes of that of `x 0`, so with `R_k ≤ e^{d_k}` this is the
area letter `p^{A_K}`, `p = (Φ(x 0) e^{δ})^{1/A_0}`, `δ = Σ 4^{−k−1} d_k`: the letter of the start torus, once per
plaquette of the twist's cross-section (`VortexLetter`). -/
theorem xvortexDeficit_chain {β : ℝ} (hβ : 0 ≤ β) {z : G.El} (hz : ∀ h, z * h = h * z) (hzq : z ^ q = 1)
    (i : Flat a) (x y : ℕ → Axis → Side)
    (h1 : ∀ k, rest i.val (y k) = rest i.val (x k)) (h2 : ∀ k, rest a (x (k + 1)) = rest a (y k))
    (N M : ℕ → ℕ) (hN : ∀ k, (((x k) i.val : ℕ+) : ℕ) = N k + 1)
    (hN' : ∀ k, (((y k) i.val : ℕ+) : ℕ) = 2 * (N k + 1))
    (hM : ∀ k, (((y k) a : ℕ+) : ℕ) = M k + 1) (hM' : ∀ k, (((x (k + 1)) a : ℕ+) : ℕ) = 2 * (M k + 1))
    (hx0 : ∀ k, ∃ P, (((x k) a : ℕ+) : ℕ) = P + 1) (K : ℕ) :
    xvortexDeficit (q := q) (G := G) (x := x K) a β z i (-1)
      ≤ xvortexDeficit (q := q) (G := G) (x := x 0) a β z i (-1) ^ (4 ^ K)
        * ∏ k ∈ Finset.range K, ((boxZ G (x k) β ^ 2 / boxZ G (y k) β) ^ 2
            * (boxZ G (y k) β ^ 2 / boxZ G (x (k + 1)) β)) ^ (4 ^ (K - 1 - k)) := by
  have hpos : ∀ w : Axis → Side, 0 < boxZ G w β := fun w => by
    have h := boxZ_eq_gZ (G := G) (x := w) a β
    have hp := gZ_pos (G := G) (y := rest a w) a β hβ (N := ((w a : ℕ+) : ℕ)) (w a).pos
    rw [← h, Complex.ofReal_re] at hp
    exact hp
  refine pow_four_chain (fun k => xvortexDeficit (q := q) (G := G) (x := x k) a β z i (-1))
    (fun k => (boxZ G (x k) β ^ 2 / boxZ G (y k) β) ^ 2 * (boxZ G (y k) β ^ 2 / boxZ G (x (k + 1)) β))
    (fun k => by
      obtain ⟨P, hP⟩ := hx0 k
      exact xvortexDeficit_nonneg hβ hz hzq i (-1) hP)
    (fun k => mul_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _) (hpos _).le))
    (fun k => xvortexDeficit_quad hβ hz hzq i (x k) (y k) (x (k + 1)) (h1 k) (h2 k) (hN k) (hN' k) (hM k)
      (hM' k)) K

end XChain

end YangMills.TorusTwist
