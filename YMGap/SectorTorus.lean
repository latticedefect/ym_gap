import YMGap.SectorFourier
import YMGap.TorusTwist

/-!
# The joint flux sectors as twisted partition functions of the torus with four periods (2026-11-19)

## Where this comes from

Tom, 2026-11-19: "Yes, continue" (step (A) of `scratch_z2sectors/PLAN.md`, its four-dimensional half).
`SectorFourier.joint_fourier` writes a joint sector of the slice as a character sum of twisted traces with three
sheet twists. `TorusTwist.xtwistZ_eq_twTrace` identifies a twisted trace with one sheet twist with the twisted
partition function of the torus with four periods. This file does it for three sheets, and joins the two.

## How

The one-sheet proof works for any twist of the later slice by a leaf `σ` whose values are central and which leaves
the spatial plaquettes unchanged (`gpotential (σ * Y) = gpotential Y`). Such a `σ` gives a twist of the faces of the
torus (`xleafTwist`): at the step from `−1` to `0` along `a`, the temporal plaquette over the link `(u, b)` carries
`σ(u, b)⁻¹` oriented `(b, a)` and `σ(u, b)` oriented `(a, b)`. The product of three sheet fields is such a `σ`, and its
face twist is the product of the three 't Hooft twists (`xleafTwist_mul_apply`, `xleafTwist_sheet`).

## What is here

* `xleafTwist`, `xleafTwist_spatial`, `xleafCost_timely`, `xleafEnergy_chain`, `xleafBare_chain`: the one-sheet steps
  of `TorusTwist` for a central leaf.
* **`xleafZ_eq_twTrace`**: `Z_twisted(x; σ) = Tr(σ K^{x a})` on the cross-section `rest a x`.
* `xleafTwist_mul_apply`, `xleafTwist_sheet`, **`xtripleTwist`**, `xtripleTwist_eq`: three sheets.
* **`xtripleZ_eq_twTrace`**: the twisted partition function with three 't Hooft twists in the planes `(i, a)`,
  `(j, a)`, `(l, a)` is the twisted trace with the three sheet fields.
* `leafCast`, `perCast`, `twTrace_eq_xleafZ_of_rest`, `leafCast_sheets`: the same on any cross-section `y` equal to
  `rest a x` (here, the cube `fun _ => n`).
* `slabX`: the periods `(M; n, n, n)` with `M` along their time axis.
* **`joint_xtwist`**, **`brickSectorZ_xtwist`**: the joint sector of their kernel at the period `M`,
  `Z_e = (1/q³) Σ_r χ(−(r₀e₀ + r₁e₁ + r₂e₂)) Z_twisted(r)`, with `Z_twisted(r)` the partition function of the torus
  with periods `(M; n, n, n)` and the twists `z^{r₀}`, `z^{r₁}`, `z^{r₂}` on the sheets of the planes
  `(i, t)`, `(j, t)`, `(l, t)` at the coordinate `s`.

So step (A) of the plan is done: a sector's partition function is a character sum of twisted partition functions of
the four-dimensional torus.

## Not here

(B)–(E) of the plan: for `ℤ/2` the twisted partition functions as sums over closed plaquette fields, the
closed-polymer gas, the covering in time, the constants.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.SectorTorus

open MeasureTheory Function
open YM YM.Lattice YM.Wilson YM.Slice YM.TimeKernel YM.Analysis
open YangMills.TorusLeaf YangMills.TorusLattice YangMills.TorusTwist YangMills.FluxSectors YangMills.FluxCost
open YangMills.VortexSquare YangMills.JointFlux
open scoped BigOperators Matrix.Norms.Frobenius

/-! ## A central leaf on the cross-section -/

section Leaf

variable {G : Gauge} (a : Axis) {y : Flat a → Side}

variable {a}

lemma central_mul {σ τ : GLeaf G a y} (hσ : ∀ p h, σ p * h = h * σ p) (hτ : ∀ p h, τ p * h = h * τ p) :
    ∀ p h, (σ * τ) p * h = h * (σ * τ) p := by
  intro p h
  simp only [Pi.mul_apply]
  rw [mul_assoc, hτ p h, ← mul_assoc, hσ p h, mul_assoc]

lemma potential_mul {σ τ : GLeaf G a y} (hσ : ∀ Y, gpotential a (σ * Y) = gpotential a Y)
    (hτ : ∀ Y, gpotential a (τ * Y) = gpotential a Y) : ∀ Y, gpotential a (σ * τ * Y) = gpotential a Y := by
  intro Y
  rw [mul_assoc, hσ, hτ]

/-- **A central leaf on the later slice is the twist of the temporal plaquettes by its values.** -/
theorem gconnect_central_right {σ : GLeaf G a y} (hσ : ∀ p h, σ p * h = h * σ p) (X Y : GLeaf G a y)
    (u : GThread G a y) (p : GTile a y) :
    gconnect a X (σ * Y) u p = (σ p)⁻¹ * gconnect a X Y u p := by
  simp only [gconnect, Pi.mul_apply]
  exact loop_central_right (hσ p) _ _ _ _

end Leaf

/-! ## The face twist of a central leaf on the torus with four periods -/

section XTorus

variable {G : Gauge} {x : Axis → Side} (a : Axis)

/-- **The face twist of a leaf `σ` of the cross-section**: at the step from `−1` to `0` along `a`, the temporal
plaquette over the link `(u, b)` carries `σ(u, b)⁻¹` oriented `(b, a)` and `σ(u, b)` oriented `(a, b)`. -/
def xleafTwist (σ : GLeaf G a (rest a x)) (f : XSite x × AxPair) : G.El :=
  if f.1 a = -1 then
    (if h : f.2.val.2 = a then (σ (xdrop a f.1, ⟨f.2.val.1, by rw [← h]; exact f.2.property.ne⟩))⁻¹
      else if h' : f.2.val.1 = a then σ (xdrop a f.1, ⟨f.2.val.2, by rw [← h']; exact f.2.property.ne'⟩)
      else 1)
  else 1

variable {a}

lemma xleafTwist_spatial (σ : GLeaf G a (rest a x)) (t : Per (x a)) (f : GSmallFace a (rest a x)) :
    xleafTwist a σ (xspatialFace a t f) = 1 := by
  obtain ⟨v, ⟨⟨b, c⟩, h⟩⟩ := f
  simp [xleafTwist, xspatialFace, b.property, c.property]

lemma xleafCost_spatial (σ : GLeaf G a (rest a x)) (F : XCircle G a x) (t : Per (x a))
    (f : GSmallFace a (rest a x)) :
    G.price (xleafTwist a σ (xspatialFace a t f) * xface (xchain a F) (xspatialFace a t f))
      = G.price (gsmallLoop a (F t).1 f) := by
  rw [xleafTwist_spatial, one_mul, xraw_cost]

/-- **A temporal plaquette with the face twist is the temporal plaquette of the later slice twisted by `σ`.** -/
lemma xleafCost_timely {σ : GLeaf G a (rest a x)} (hσ : ∀ p h, σ p * h = h * σ p) (F : XCircle G a x)
    (t : Per (x a)) (v : GTile a (rest a x)) :
    G.price (xleafTwist a σ (xtimely a t v) * xface (xchain a F) (xtimely a t v))
      = G.price (gconnect a (F t).1 ((if t = -1 then σ else 1) * (F (t + 1)).1) (F t).2 v) := by
  obtain ⟨u, b⟩ := v
  set σ' : GLeaf G a (rest a x) := if t = -1 then σ else 1 with hσ'
  have hc' : ∀ p h, σ' p * h = h * σ' p := by
    intro p h
    rw [hσ']
    split_ifs
    · exact hσ p h
    · simp
  have hc := hc' (u, b)
  rw [gconnect_central_right hc']
  by_cases h : b.val < a
  · have hf : xface (xchain a F) (xtimely a t (u, b)) = gconnect a (F t).1 (F (t + 1)).1 (F t).2 (u, b) := by
      unfold xtimely xord
      rw [dif_pos h]
      simp [xface, gconnect]
    have hτ : xleafTwist a σ (xtimely a t (u, b)) = (σ' (u, b))⁻¹ := by
      by_cases ht : t = -1
      · simp [xleafTwist, xtimely, xord, h, ht, hσ']
      · simp [xleafTwist, xtimely, xord, h, ht, hσ']
    rw [hτ, hf]
  · have hf : xface (xchain a F) (xtimely a t (u, b)) = (gconnect a (F t).1 (F (t + 1)).1 (F t).2 (u, b))⁻¹ := by
      unfold xtimely xord
      rw [dif_neg h]
      simp [xface, gconnect, mul_assoc]
    have hτ : xleafTwist a σ (xtimely a t (u, b)) = σ' (u, b) := by
      by_cases ht : t = -1
      · simp [xleafTwist, xtimely, xord, h, ht, hσ', b.property]
      · simp [xleafTwist, xtimely, xord, h, ht, hσ']
    rw [hτ, hf]
    set c := σ' (u, b)
    set X := gconnect a (F t).1 (F (t + 1)).1 (F t).2 (u, b)
    rw [show c * X⁻¹ = (X * c⁻¹)⁻¹ by group, G.price_inv, ← inv_central hc]

/-- **The energy with the face twist is the sum over the layers, the later slice of the last step twisted.** -/
theorem xleafEnergy_chain {σ : GLeaf G a (rest a x)} (hσ : ∀ p h, σ p * h = h * σ p) (F : XCircle G a x) :
    xtwEnergy (xleafTwist a σ) (xchain a F) = ∑ t : Per (x a), (gpotential a (F t).1
      + gtransition a (F t).1 ((if t = -1 then σ else 1) * (F (t + 1)).1) (F t).2) := by
  rw [xtwEnergy, ← Equiv.sum_comp (Equiv.ofBijective _ (xcalendar (x := x) a)), Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type, Equiv.ofBijective_apply, Sum.elim_inl, Sum.elim_inr, xleafCost_spatial,
    xleafCost_timely hσ]
  simp [gpotential, gtransition, Fintype.sum_prod_type, Finset.sum_add_distrib]

/-- **The weight with the face twist is the product of the layer weights, the last one twisted by `σ`.** -/
theorem xleafBare_chain {σ : GLeaf G a (rest a x)} (hσ : ∀ p h, σ p * h = h * σ p)
    (hp : ∀ Y, gpotential a (σ * Y) = gpotential a Y) (F : XCircle G a x) (β : ℝ) :
    Real.exp (-β * xtwEnergy (xleafTwist a σ) (xchain a F))
      = ∏ t, (if t = -1 then (fun X Y u => gweight a β X (σ * Y) u)
          else gweight a β) (F t).1 (F (t + 1)).1 (F t).2 := by
  have hW : ∀ t : Per (x a), (if t = -1 then (fun X Y u => gweight a β X (σ * Y) u)
        else gweight a β) (F t).1 (F (t + 1)).1 (F t).2
      = gevenPart a β (F t).1 * Real.exp (-β * gtransition a (F t).1
          ((if t = -1 then σ else 1) * (F (t + 1)).1) (F t).2) * gevenPart a β (F (t + 1)).1 := by
    intro t
    by_cases ht : t = -1
    · simp only [ht, if_true]
      unfold gweight
      rw [show gevenPart a β (σ * (F (-1 + 1)).1) = gevenPart a β (F (-1 + 1)).1 by
        unfold gevenPart; rw [hp]]
    · simp only [ht, if_false, one_mul]
      rfl
  simp_rw [hW]
  rw [xleafEnergy_chain hσ]
  unfold gevenPart
  simp_rw [← Real.exp_add, ← Real.exp_sum]
  congr 1
  have he : ∑ t : Per (x a), gpotential a (F (t + 1)).1 = ∑ t, gpotential a (F t).1 :=
    Equiv.sum_comp (Equiv.addRight (1 : Per (x a))) fun t => gpotential a (F t).1
  simp only [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, he]
  ring

variable (a)

/-- **The twisted partition function of the torus with periods `x` and the face twist of a central leaf `σ` that
keeps the spatial plaquettes is the twisted trace** `Tr(σ K^{x a})` on the cross-section `rest a x`. -/
theorem xleafZ_eq_twTrace (β : ℝ) {σ : GLeaf G a (rest a x)} (hσ : ∀ p h, σ p * h = h * σ p)
    (hp : ∀ Y, gpotential a (σ * Y) = gpotential a Y) {N : ℕ} (hN : ((x a : ℕ+) : ℕ) = N + 1) :
    (xtwistZ G x (xleafTwist a σ) β : ℂ)
      = twTrace (gtrans G a (rest a x)) (gheat a β) (fun Y => σ * Y) N := by
  have h1 : xtwistZ G x (xleafTwist a σ) β
      = ∫ F, Real.exp (-β * xtwEnergy (xleafTwist a σ) (xchain a F)) ∂(xspread G a x) := by
    unfold xtwistZ
    exact ((xchain_volume (G := G) (x := x) a).integral_comp
      (xhomeo (G := G) (x := x) a).toMeasurableEquiv.measurableEmbedding
      (fun U => Real.exp (-β * xtwEnergy (xleafTwist a σ) U))).symm
  have h2 : xtwistZ G x (xleafTwist a σ) β
      = ∫ F : XCircle G a x, ∏ t, (if t = -1 then (fun X Y u => gweight a β X (σ * Y) u)
          else gweight a β) (F t).1 (F (t + 1)).1 (F t).2 ∂(xspread G a x) := by
    rw [h1]
    exact integral_congr_ae (Filter.Eventually.of_forall fun F => xleafBare_chain hσ hp F β)
  haveI : NeZero ((x a : ℕ+) : ℕ) := ⟨(x a).pos.ne'⟩
  have hcw : Continuous fun p : GLeaf G a (rest a x) × GLeaf G a (rest a x) × GThread G a (rest a x) =>
      gweight a β p.1 (σ * p.2.1) p.2.2 := by
    unfold gweight gevenPart gtransition gconnect gpotential
    fun_prop
  have hk1 : ∀ X Y : GLeaf G a (rest a x),
      gheat a β X Y = ((∫ u, gweight a β X Y u ∂(gthreads G a (rest a x)) : ℝ) : ℂ) :=
    fun X Y => gheat_eq_heatR a β X Y
  have hk2 : ∀ X Y : GLeaf G a (rest a x), tw (gheat a β) (fun Y => σ * Y) X Y
      = ((∫ u, gweight a β X (σ * Y) u ∂(gthreads G a (rest a x)) : ℝ) : ℂ) :=
    fun X Y => gheat_eq_heatR a β X _
  have h3 := integral_circle_twisted (gtrans G a (rest a x)) (gthreads G a (rest a x)) ((x a : ℕ+) : ℕ)
    (gweight a β) (fun X Y u => gweight a β X (σ * Y) u)
    (gweight_cont a β) hcw (gheat a β) (tw (gheat a β) (fun Y => σ * Y)) hk1 hk2
  rw [h2]
  unfold xspread xlayerLaw at *
  rw [h3]
  unfold twTrace
  have key : ∀ M : ℕ, M = N + 1 → ∀ [NeZero M],
      closedF (gtrans G a (rest a x)) (fun j : Fin M => if (j : ℕ) = M - 1
        then tw (gheat a β) (fun Y => σ * Y) else gheat a β)
      = closedF (gtrans G a (rest a x)) (Fin.snoc (α := fun _ => K (GLeaf G a (rest a x)))
          (fun _ : Fin N => gheat a β) (tw (gheat a β) (fun Y => σ * Y))) := by
    intro M hM _
    subst hM
    exact closedF_last _ _ _ N
  exact key _ hN

/-! ### Three sheets -/

variable {a}

lemma xleafTwist_mul_apply {σ τ : GLeaf G a (rest a x)} (hσ : ∀ p h, σ p * h = h * σ p)
    (f : XSite x × AxPair) : xleafTwist a (σ * τ) f = xleafTwist a σ f * xleafTwist a τ f := by
  unfold xleafTwist
  split_ifs
  · simp only [Pi.mul_apply, mul_inv_rev]
    exact (inv_central (hσ _) _).symm
  · rfl
  · simp
  · simp

/-- **The face twist of a sheet field is the 't Hooft twist of the sheet.** -/
lemma xleafTwist_sheet (w : G.El) (i : Flat a) (s : Per (rest a x i)) :
    xleafTwist a (gsheetField a w i s) = xsheetTwist a w i s := by
  funext f
  obtain ⟨u, ⟨⟨b, c⟩, hbc⟩⟩ := f
  have hia : i.val ≠ a := i.property
  have hbc' : b < c := hbc
  unfold xleafTwist xsheetTwist gsheetField
  by_cases ht : u a = -1
  · by_cases hc : c = a
    · have hba : b ≠ a := hc ▸ hbc'.ne
      simp only [ht, hc, true_and, dite_true, Subtype.ext_iff, xdrop, Prod.ext_iff, and_true]
      by_cases hb : b = i.val
      · by_cases hs : u i.val = s <;> simp [hb, hs]
      · simp [hb, hba]
    · by_cases hb : b = a
      · have hca : c ≠ a := hc
        simp only [ht, hb, hc, true_and, dite_true, dite_false, Subtype.ext_iff, xdrop, Prod.ext_iff]
        by_cases hci : c = i.val
        · by_cases hs : u i.val = s <;> simp [hci, hs, Ne.symm hia]
        · simp [hci, Ne.symm hia]
      · simp [ht, hb, hc, Prod.ext_iff]
  · simp [ht]

/-- **The face twist of three sheets**: the product of the 't Hooft twists of the planes `(i, a)`, `(j, a)`,
`(l, a)` at the coordinates `s₀`, `s₁`, `s₂`, with the central elements `w₀`, `w₁`, `w₂`. -/
def xtripleTwist (a : Axis) (w₀ w₁ w₂ : G.El) (i j l : Flat a) (s₀ : Per (rest a x i)) (s₁ : Per (rest a x j))
    (s₂ : Per (rest a x l)) (f : XSite x × AxPair) : G.El :=
  xsheetTwist a w₂ l s₂ f * xsheetTwist a w₁ j s₁ f * xsheetTwist a w₀ i s₀ f

/-- The three sheet fields, multiplied, on the cross-section `y`. -/
def threeSheets {y : Flat a → Side} (w₀ w₁ w₂ : G.El) (i j l : Flat a) (s₀ : Per (y i)) (s₁ : Per (y j))
    (s₂ : Per (y l)) : GLeaf G a y :=
  gsheetField a w₂ l s₂ * gsheetField a w₁ j s₁ * gsheetField a w₀ i s₀

lemma threeSheets_central {y : Flat a → Side} {w₀ w₁ w₂ : G.El} (h₀ : ∀ h, w₀ * h = h * w₀)
    (h₁ : ∀ h, w₁ * h = h * w₁) (h₂ : ∀ h, w₂ * h = h * w₂) (i j l : Flat a) (s₀ : Per (y i)) (s₁ : Per (y j))
    (s₂ : Per (y l)) : ∀ p h, threeSheets (G := G) w₀ w₁ w₂ i j l s₀ s₁ s₂ p * h
      = h * threeSheets (G := G) w₀ w₁ w₂ i j l s₀ s₁ s₂ p :=
  central_mul (central_mul (gsheetField_central h₂ l s₂) (gsheetField_central h₁ j s₁))
    (gsheetField_central h₀ i s₀)

lemma threeSheets_potential {y : Flat a → Side} {w₀ w₁ w₂ : G.El} (h₀ : ∀ h, w₀ * h = h * w₀)
    (h₁ : ∀ h, w₁ * h = h * w₁) (h₂ : ∀ h, w₂ * h = h * w₂) (i j l : Flat a) (s₀ : Per (y i)) (s₁ : Per (y j))
    (s₂ : Per (y l)) (Y : GLeaf G a y) :
    gpotential a (threeSheets (G := G) w₀ w₁ w₂ i j l s₀ s₁ s₂ * Y) = gpotential a Y :=
  potential_mul (potential_mul (gpotential_sheet h₂ l s₂) (gpotential_sheet h₁ j s₁)) (gpotential_sheet h₀ i s₀) Y

/-- **The face twist of the three sheet fields is the product of the three 't Hooft twists.** -/
lemma xtripleTwist_eq {w₀ w₁ w₂ : G.El} (h₁ : ∀ h, w₁ * h = h * w₁) (h₂ : ∀ h, w₂ * h = h * w₂)
    (i j l : Flat a) (s₀ : Per (rest a x i)) (s₁ : Per (rest a x j)) (s₂ : Per (rest a x l)) :
    xleafTwist a (threeSheets (G := G) w₀ w₁ w₂ i j l s₀ s₁ s₂) = xtripleTwist a w₀ w₁ w₂ i j l s₀ s₁ s₂ := by
  funext f
  unfold threeSheets xtripleTwist
  rw [xleafTwist_mul_apply (central_mul (gsheetField_central h₂ l s₂) (gsheetField_central h₁ j s₁)),
    xleafTwist_mul_apply (gsheetField_central h₂ l s₂), xleafTwist_sheet, xleafTwist_sheet, xleafTwist_sheet]

variable (a)

/-- **The twisted partition function with three 't Hooft twists is the twisted trace with the three sheet
fields.** -/
theorem xtripleZ_eq_twTrace (β : ℝ) {w₀ w₁ w₂ : G.El} (h₀ : ∀ h, w₀ * h = h * w₀) (h₁ : ∀ h, w₁ * h = h * w₁)
    (h₂ : ∀ h, w₂ * h = h * w₂) (i j l : Flat a) (s₀ : Per (rest a x i)) (s₁ : Per (rest a x j))
    (s₂ : Per (rest a x l)) {N : ℕ} (hN : ((x a : ℕ+) : ℕ) = N + 1) :
    (xtwistZ G x (xtripleTwist a w₀ w₁ w₂ i j l s₀ s₁ s₂) β : ℂ)
      = twTrace (gtrans G a (rest a x)) (gheat a β) (fun Y => threeSheets w₀ w₁ w₂ i j l s₀ s₁ s₂ * Y) N := by
  rw [← xtripleTwist_eq h₁ h₂]
  exact xleafZ_eq_twTrace a β (threeSheets_central h₀ h₁ h₂ i j l s₀ s₁ s₂)
    (threeSheets_potential h₀ h₁ h₂ i j l s₀ s₁ s₂) hN

/-! ### Any cross-section equal to `rest a x` -/

/-- A leaf of a cross-section `y` equal to `rest a x`, as a leaf of `rest a x`. -/
def leafCast {y : Flat a → Side} (hy : rest a x = y) (σ : GLeaf G a y) : GLeaf G a (rest a x) :=
  cast (congrArg (GLeaf G a) hy).symm σ

/-- A coordinate of a cross-section `y` equal to `rest a x`, as a coordinate of `rest a x`. -/
def perCast {y : Flat a → Side} (hy : rest a x = y) (i : Flat a) (s : Per (y i)) : Per (rest a x i) :=
  cast (congrArg Per (congrFun hy i)).symm s

variable {a}

/-- **The twisted trace on a cross-section equal to `rest a x` is the twisted partition function of the torus.** -/
theorem twTrace_eq_xleafZ_of_rest {y : Flat a → Side} (hy : rest a x = y) (β : ℝ) {σ : GLeaf G a y}
    (hσ : ∀ p h, σ p * h = h * σ p) (hp : ∀ Y, gpotential a (σ * Y) = gpotential a Y) {N : ℕ}
    (hN : ((x a : ℕ+) : ℕ) = N + 1) :
    twTrace (gtrans G a y) (gheat a β) (fun Y => σ * Y) N = xtwistZ G x (xleafTwist a (leafCast a hy σ)) β := by
  subst hy
  exact (xleafZ_eq_twTrace a β hσ hp hN).symm

lemma leafCast_sheets {y : Flat a → Side} (hy : rest a x = y) {w₀ w₁ w₂ : G.El} (h₁ : ∀ h, w₁ * h = h * w₁)
    (h₂ : ∀ h, w₂ * h = h * w₂) (i j l : Flat a) (s₀ : Per (y i)) (s₁ : Per (y j)) (s₂ : Per (y l)) :
    xleafTwist a (leafCast a hy (threeSheets (G := G) w₀ w₁ w₂ i j l s₀ s₁ s₂))
      = xtripleTwist a w₀ w₁ w₂ i j l (perCast a hy i s₀) (perCast a hy j s₁) (perCast a hy l s₂) := by
  subst hy
  exact xtripleTwist_eq h₁ h₂ i j l s₀ s₁ s₂

end XTorus

/-! ## Their kernel: the joint sectors as twisted partition functions -/

section Cube

variable {G : Gauge} {n : Side} {q : ℕ} [NeZero q] {z : G.El}

/-- **The periods `(M; n, n, n)`**, `M` along their time axis. -/
def slabX (n M : Side) : Axis → Side := fun b => if b = YM.timeAxis then M else n

lemma rest_slabX (n M : Side) : rest YM.timeAxis (slabX n M) = fun _ => n :=
  funext fun i => if_neg i.property

lemma slabX_time (n M : Side) : slabX n M YM.timeAxis = M := if_pos rfl

/-- The three centre twists of their slice, composed, are the product of the three sheet fields. -/
lemma act_three (hzq : z ^ q = 1) (i j l : Flat YM.timeAxis) (s : Per n) (r₀ r₁ r₂ : ZMod q) :
    ((centreTwists YM.timeAxis hzq l s).act r₂ ∘ (centreTwists YM.timeAxis hzq j s).act r₁)
        ∘ (centreTwists YM.timeAxis hzq i s).act r₀
      = fun Y => threeSheets (y := fun _ => n) (G := G) (z ^ r₀.val) (z ^ r₁.val) (z ^ r₂.val) i j l s s s * Y := by
  funext Y
  simp only [Function.comp, centreTwists_act, threeSheets, mul_assoc]
  rfl

/-- **Each twisted trace of their kernel with the three sheet fields is a twisted partition function of the torus
with periods `x`**, for any `x` with `x t = N + 1` and the cube of side `n` as cross-section. -/
theorem twTrace_three_eq_xtwistZ (β : ℝ) (hz : ∀ h, z * h = h * z) (i j l : Flat YM.timeAxis) (s : Per n)
    (r₀ r₁ r₂ : ZMod q) {x : Axis → Side} {N : ℕ} (hN : ((x YM.timeAxis : ℕ+) : ℕ) = N + 1)
    (hy : rest YM.timeAxis x = fun _ => n) :
    twTrace (trans n G YM.timeAxis) (heat (G := G) (n := n) YM.timeAxis β)
        (fun Y => threeSheets (y := fun _ => n) (G := G) (z ^ r₀.val) (z ^ r₁.val) (z ^ r₂.val) i j l s s s * Y) N
      = xtwistZ G x (xtripleTwist YM.timeAxis (z ^ r₀.val) (z ^ r₁.val) (z ^ r₂.val) i j l
          (perCast YM.timeAxis hy i s) (perCast YM.timeAxis hy j s) (perCast YM.timeAxis hy l s)) β := by
  have h₀ := pow_central hz r₀.val
  have h₁ := pow_central hz r₁.val
  have h₂ := pow_central hz r₂.val
  rw [← leafCast_sheets hy h₁ h₂]
  have hc := threeSheets_central (G := G) (y := fun _ => n) h₀ h₁ h₂ i j l s s s
  have hp := threeSheets_potential (G := G) (y := fun _ => n) h₀ h₁ h₂ i j l s s s
  have key := twTrace_eq_xleafZ_of_rest (G := G) (a := YM.timeAxis) (y := fun _ => n) hy β hc hp hN
  rw [gtrans_const, gheat_const] at key
  exact key

/-- **The joint sector of their kernel is a character sum of twisted partition functions of the torus with four
periods**: at the period `N + 1`, `Z_e = (1/q³) Σ_r χ(−(r₀e₀ + r₁e₁ + r₂e₂)) Z(x; z^{r₀}, z^{r₁}, z^{r₂})`, the twists
on the sheets of the planes `(i, t)`, `(j, t)`, `(l, t)` at the coordinate `s`. -/
theorem joint_xtwist {β : ℝ} (hβ : 0 ≤ β) (hz : ∀ h, z * h = h * z) (hzq : z ^ q = 1) (i j l : Flat YM.timeAxis)
    (s : Per n) (e : ZMod q × ZMod q × ZMod q) {x : Axis → Side} {N : ℕ} (hN : ((x YM.timeAxis : ℕ+) : ℕ) = N + 1)
    (hy : rest YM.timeAxis x = fun _ => n) :
    closed (trans n G YM.timeAxis) (List.replicate (N + 1) (jointKernel (centreTwists YM.timeAxis hzq i s)
      (centreTwists YM.timeAxis hzq j s) (centreTwists YM.timeAxis hzq l s) (heat (G := G) (n := n) YM.timeAxis β) e))
      = (q : ℂ)⁻¹ * ∑ r₂ : ZMod q, chi q (-(r₂ * e.2.2)) * ((q : ℂ)⁻¹ * ∑ r₁ : ZMod q, chi q (-(r₁ * e.2.1))
        * ((q : ℂ)⁻¹ * ∑ r₀ : ZMod q, chi q (-(r₀ * e.1))
          * (xtwistZ G x (xtripleTwist YM.timeAxis (z ^ r₀.val) (z ^ r₁.val) (z ^ r₂.val) i j l
              (perCast YM.timeAxis hy i s) (perCast YM.timeAxis hy j s) (perCast YM.timeAxis hy l s)) β : ℂ))) := by
  letI : @BorelSpace (Leaf G YM.timeAxis n) (MetricSpace.toPseudoMetricSpace (α := Leaf G YM.timeAxis n)).toUniformSpace.toTopologicalSpace (inferInstance : MeasurableSpace _) := instBorelSpaceLeaf _
  letI : @SecondCountableTopology (Leaf G YM.timeAxis n) (MetricSpace.toPseudoMetricSpace (α := Leaf G YM.timeAxis n)).toUniformSpace.toTopologicalSpace := instSecondCountableTopologyLeaf _
  letI : @CompactSpace (Leaf G YM.timeAxis n) (MetricSpace.toPseudoMetricSpace (α := Leaf G YM.timeAxis n)).toUniformSpace.toTopologicalSpace := (inferInstance : CompactSpace (Leaf G YM.timeAxis n))
  rw [SectorFourier.joint_fourier _ _ _ (SectorBrick.triple hβ hz hzq i j l s s s) N e]
  simp_rw [act_three hzq i j l s, twTrace_three_eq_xtwistZ β hz i j l s _ _ _ hN hy]

/-- **The sector partition function of `SectorRatio` at the period `M` as a character sum of twisted partition
functions** of the torus with periods `(M; n, n, n)`. -/
theorem brickSectorZ_xtwist {β : ℝ} (hβ : 0 ≤ β) (hz : ∀ h, z * h = h * z) (hzq : z ^ q = 1)
    (i j l : Flat YM.timeAxis) (s : Per n) (e : ZMod q × ZMod q × ZMod q) (M : Side) :
    SectorRatio.brickSectorZ (G := G) (n := n) β hzq i j l s e M
      = ((q : ℂ)⁻¹ * ∑ r₂ : ZMod q, chi q (-(r₂ * e.2.2)) * ((q : ℂ)⁻¹ * ∑ r₁ : ZMod q, chi q (-(r₁ * e.2.1))
        * ((q : ℂ)⁻¹ * ∑ r₀ : ZMod q, chi q (-(r₀ * e.1))
          * (xtwistZ G (slabX n M) (xtripleTwist YM.timeAxis (z ^ r₀.val) (z ^ r₁.val) (z ^ r₂.val) i j l
              (perCast YM.timeAxis (rest_slabX n M) i s) (perCast YM.timeAxis (rest_slabX n M) j s)
              (perCast YM.timeAxis (rest_slabX n M) l s)) β : ℂ)))).re := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (M : ℕ) = N + 1 := ⟨(M : ℕ) - 1, by have := M.pos; omega⟩
  unfold SectorRatio.brickSectorZ
  rw [hN, joint_xtwist hβ hz hzq i j l s e (x := slabX n M) (by rw [slabX_time]; exact hN) (rest_slabX n M)]

end Cube

end YangMills.SectorTorus
