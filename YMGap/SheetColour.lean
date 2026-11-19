import YMGap.SheetArea

/-!
# The exchange of the sheet's colour (2026-11-18)

Tom, 2026-11-18: "we have all the twists from the wilson wick half step and its the pairs comming together and
exchanging"; "it traces the torus as well and the inside becomes the outside the sheet swap"; "we have colour on the
miller planes so that is what is being exchanged"; to "write the sheet-colour exchange into Lean": "Write it in Lean".

## The colours and the exchange

On the torus a twist is one centre charge per coordinate plane. The three colours of the jitterbug picture are the
three coordinate (Miller `{100}`) planes; a twist with `z² = 1` is a point of `F₂³`, the untwisted one and the seven
of the Fano plane, whose lines are the triples that close, `n + n′ + n″ = 0`. For two copies, a line compares one copy
carrying two colours with the two colours split one per copy; moving one colour across exchanges them (swapping the
copies inside a band round the torus, the inside becoming the outside).

The **sheet's colour** is the twist in the twist's own plane `(i, a)`; a **colour** `c` is the twist in a plane `(c, j)`
that contains the sheet's direction `j`. The exchange of the sheet's colour with the colour `c` is the Fano line
through the sheet's colour: `Z(sheet) · Z(c) ≤ Z(sheet + c) · Z`.

## What is here

* **`exchange_iff`** (numbers): with even and odd traces `Q₊, Q₋` and `P₊, P₋`,
  `(Q₊ + Q₋)(P₊ − P₋) ≤ (Q₊ − Q₋)(P₊ + P₋)` exactly when `Q₋ P₊ ≤ Q₊ P₋`.
* `chi_two_one`, `twTrace_zero_eq`, `twTrace_one_eq`: for a twist of order two the traces with and without it are
  the even trace plus and minus the odd one. **`colourExchange_identity`**, **`colourExchange_iff`**: for two kernels
  with one twist of order two, `tr(κT′)·tr(T) − tr(T′)·tr(κT) = 2 (Z′₀ Z₁ − Z′₁ Z₀)` in the flux sectors, so the
  exchange holds exactly when `T′` carries relatively less in the odd sector than `T`.
* `mulTwist`; **`ColourExchangeAt`** (the exchange of the sheet's colour `w` on `(i, a)` with the colour `z` on
  `(c, j)`, on the torus `x`); **`SheetColourExchange`**: for every colour `c ≠ j`.
* `gtwPotential_sheet`, `xtwEnergy_colour`, `xtwBare_colour`, **`xtwistZ_colour_eq`**: cut along `j`, the torus with
  the sheet's colour and the colour `c` is the twisted trace of the sheet kernel `gtwHeat` with the centre twist of
  `c`: the sheet's colour inside every slice, `c` inserted once round the sheet.
* **`colourExchangeAt_iff`**, **`sheetColourExchange_iff`**: on every torus, at every `β`, for `z² = 1` central, the
  exchange of the sheet's colour with `c` holds exactly when the twisted sheet kernel carries relatively less weight
  in the sector of `c` that is odd: `Z′₁ Z₀ ≤ Z′₀ Z₁` for the flux sectors of `gtwHeat` (`Z′`) and `gheat` (`Z`)
  under the centre twist of `c` (`TorusTwist.gcentreTwists`).

## The tests

`scratch_vortex_letter/sheet_fano.out` (exact `ℤ₂`, slices `2 × 2`, `2 × 3`, `3 × 2`, `β` from `0.1` to `1`, `L = 1` to
`4`): the three lines through the sheet's colour hold in every case. `fano_nonabelian.out` (`Q8`, binary tetrahedral
`2T`, centre `±1`): they hold in every case; the line exchanging two other colours fails for `2T` at `β ≥ 2`.
`fano_random.out`: positivity with the symmetries does not force any line (about half of random kernels violate it).

## What it does not do

It proves no side of the equivalence for the Wilson kernels. It is not joined to `SheetArea`'s item (x) (which
compares sheet lengths `L` and `2L`; the exchange compares sectors at one length).

## Since (same day): not an input

The tests above have tori with three periods, so the colour off the sheet's sublattice does not occur in them. On tori
with four periods (`TwistFano`, header; `scratch_vortex_letter/ell_*`) the exchange with that colour, the exchange
through `ℓ` into odd 't Hooft intersection (`TwistFano.exchange_kappa`), **fails** for `Q8`, `2T` and `Δ(27)` at every
coupling and sheet length tested, and holds with equality for `ℤ₂`, `ℤ₃`; the exchanges with the other two colours
hold. So `SheetColourExchange` (every colour) is false for those groups there and is not an open input of any route.
The exchange cannot tell a colour from its anti-colour (`TwistMirror.colourExchangeAt_inv`). The vortex line reaches
the terminal through `SheetPurity`'s input instead (`SheetDoor.jointExistenceWithGap_of_sheetPurity`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.SheetColour

open MeasureTheory Function Filter
open YM YM.Lattice YM.Wilson YM.Slice YM.TimeKernel YM.Analysis
open YangMills.FluxSectors YangMills.FluxCost
open scoped BigOperators

/-! ## 1. Numbers -/

lemma exchange_identity (Qp Qm Pp Pm : ℝ) :
    (Qp - Qm) * (Pp + Pm) - (Qp + Qm) * (Pp - Pm) = 2 * (Qp * Pm - Qm * Pp) := by ring

/-- **The exchange in even and odd traces**: `(Q₊ + Q₋)(P₊ − P₋) ≤ (Q₊ − Q₋)(P₊ + P₋)` exactly when
`Q₋ P₊ ≤ Q₊ P₋`. -/
theorem exchange_iff {Qp Qm Pp Pm : ℝ} :
    (Qp + Qm) * (Pp - Pm) ≤ (Qp - Qm) * (Pp + Pm) ↔ Qm * Pp ≤ Qp * Pm := by
  have h := exchange_identity Qp Qm Pp Pm
  constructor <;> intro hh <;> linarith

/-! ## 2. Two kernels with one twist of order two -/

lemma chi_two_one : chi 2 1 = -1 := by
  have h := sum_chi_neg (q := 2) (1 : ZMod 2)
  rw [if_neg (by decide)] at h
  have e : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [e, Finset.sum_pair (by decide)] at h
  have e1 : -((1 : ZMod 2) * 1) = 1 := by decide
  rw [mul_zero, neg_zero, AddChar.map_zero_eq_one, e1] at h
  linear_combination h

section Kernel

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] {μ : Measure X}

lemma sum_two (f : ZMod 2 → ℂ) : ∑ e, f e = f 0 + f 1 := by
  have e : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [e, Finset.sum_pair (by decide)]

/-- With no twist: the even trace plus the odd one. -/
lemma twTrace_zero_eq (ρ : Twists μ 2) (T : K X) (N : ℕ) :
    twTrace μ T (ρ.act 0) N = flux ρ T N 0 + flux ρ T N 1 := by
  rw [twTrace_eq_sum_flux, sum_two]
  simp

/-- With the twist: the even trace minus the odd one. -/
lemma twTrace_one_eq (ρ : Twists μ 2) (T : K X) (N : ℕ) :
    twTrace μ T (ρ.act 1) N = flux ρ T N 0 - flux ρ T N 1 := by
  rw [twTrace_eq_sum_flux, sum_two]
  have e : ((1 : ZMod 2) * 1) = 1 := by decide
  rw [mul_zero, AddChar.map_zero_eq_one, e, chi_two_one]
  ring

/-- **The exchange for two kernels with one twist of order two, in the flux sectors**:
`tr(κT′) tr(T) − tr(T′) tr(κT) = 2 (Z′₀ Z₁ − Z′₁ Z₀)`. -/
theorem colourExchange_identity (ρ : Twists μ 2) (T T' : K X) (N : ℕ) :
    twTrace μ T' (ρ.act 1) N * twTrace μ T (ρ.act 0) N - twTrace μ T' (ρ.act 0) N * twTrace μ T (ρ.act 1) N
      = 2 * (flux ρ T' N 0 * flux ρ T N 1 - flux ρ T' N 1 * flux ρ T N 0) := by
  rw [twTrace_zero_eq, twTrace_one_eq, twTrace_zero_eq, twTrace_one_eq]
  ring

/-- **The exchange holds exactly when `T′` carries relatively less in the odd sector** (real parts):
`tr(T′) tr(κT) ≤ tr(κT′) tr(T)` ⟺ `Z′₁ Z₀ ≤ Z′₀ Z₁`. -/
theorem colourExchange_iff (ρ : Twists μ 2) (T T' : K X) (N : ℕ) :
    (twTrace μ T' (ρ.act 0) N).re * (twTrace μ T (ρ.act 1) N).re
        ≤ (twTrace μ T' (ρ.act 1) N).re * (twTrace μ T (ρ.act 0) N).re ↔
      (flux ρ T' N 1).re * (flux ρ T N 0).re ≤ (flux ρ T' N 0).re * (flux ρ T N 1).re := by
  rw [twTrace_zero_eq, twTrace_one_eq, twTrace_zero_eq, twTrace_one_eq]
  simp only [Complex.add_re, Complex.sub_re]
  exact exchange_iff

end Kernel

/-! ## 3. On the torus: the sheet's colour and a colour `c`, cut along the sheet's direction -/

section Torus

open YangMills.TorusLeaf YangMills.TorusLattice YangMills.TorusTwist YangMills.SheetKernel YangMills.VortexBlock
open scoped Matrix.Norms.Frobenius

variable {G : Gauge} {x : Axis → Side} {a j : Axis}

/-- Two twists at once: the product on every face (their faces are disjoint in use). -/
def mulTwist (τ σ : XSite x × AxPair → G.El) : XSite x × AxPair → G.El := fun f => τ f * σ f

/-- **The exchange of the sheet's colour with the colour `c`** on the torus `x`: the sheet's colour is the twist
`w` on the plane `(i, a)`, the colour `c` the twist `z` on the plane `(c, j)`; the Fano line through the sheet's colour,
`Z(sheet) · Z(c) ≤ Z(sheet + c) · Z`. -/
def ColourExchangeAt (G : Gauge) (x : Axis → Side) (β : ℝ) (w z : G.El) (i : Flat a) (c : Flat j) : Prop :=
  xtwistZ G x (xsheetTwist a w i (-1)) β * xtwistZ G x (xsheetTwist j z c (-1)) β
    ≤ xtwistZ G x (mulTwist (xsheetTwist a w i (-1)) (xsheetTwist j z c (-1))) β * boxZ G x β

/-- **The sheet's colour exchanges with every colour**: `ColourExchangeAt` for every colour `c ≠ j`. -/
def SheetColourExchange (G : Gauge) (x : Axis → Side) (β : ℝ) (w z : G.El) (i : Flat a) (j : Axis) : Prop :=
  ∀ c : Flat j, ColourExchangeAt G x β w z i c

lemma gtwPotential_sheet {y : Flat j → Side} {w : G.El} (hw : ∀ h, w * h = h * w) (c : Flat j) (s : Per (y c))
    (τ : GSmallFace j y → G.El) (X : GLeaf G j y) :
    gtwPotential j τ (gsheetField j w c s * X) = gtwPotential j τ X := by
  unfold gtwPotential
  simp_rw [gsmallLoop_sheet hw c s X]

/-- **The energy with both colours, layer by layer along `j`**: the sheet's colour in the potential of every slice,
the colour `c` on the step from `−1` to `0`. -/
theorem xtwEnergy_colour {w' : G.El} (hw' : ∀ h, w' * h = h * w') (w : G.El) (i : Flat a) (ha : a ≠ j)
    (hi : i.val ≠ j) (c : Flat j) (F : XCircle G j x) :
    xtwEnergy (mulTwist (xsheetTwist a w i (-1)) (xsheetTwist j w' c (-1))) (xchain j F) = ∑ t : Per (x j),
      (gtwPotential j (gsliceTwist j w i ha hi (y := rest j x) (-1)) (F t).1
        + gtransition j (F t).1 (gsheetField j (if t = -1 then w' else 1) c (-1) * (F (t + 1)).1) (F t).2) := by
  rw [xtwEnergy, ← Equiv.sum_comp (Equiv.ofBijective _ (xcalendar (x := x) j)), Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type, Equiv.ofBijective_apply, Sum.elim_inl, Sum.elim_inr, mulTwist,
    xsheetTwist_spatialFace w i ha hi (-1), xsheetTwist_spatial, mul_one, xsheetTwist_timely w i ha hi (-1), one_mul,
    xraw_cost, xtwCost_timely hw' c (-1)]
  simp [gtwPotential, gtransition, Fintype.sum_prod_type, Finset.sum_add_distrib]

/-- **The weight with both colours is the product of the twisted weights of the slices, the last step carrying `c`.** -/
theorem xtwBare_colour {w' : G.El} (hw' : ∀ h, w' * h = h * w') (w : G.El) (i : Flat a) (ha : a ≠ j)
    (hi : i.val ≠ j) (c : Flat j) (F : XCircle G j x) (β : ℝ) :
    Real.exp (-β * xtwEnergy (mulTwist (xsheetTwist a w i (-1)) (xsheetTwist j w' c (-1))) (xchain j F))
      = ∏ t, (if t = -1 then (fun X Y u => gtwWeight j (gsliceTwist j w i ha hi (y := rest j x) (-1)) β X
            (gsheetField j w' c (-1) * Y) u)
          else gtwWeight j (gsliceTwist j w i ha hi (y := rest j x) (-1)) β) (F t).1 (F (t + 1)).1 (F t).2 := by
  set τ := gsliceTwist j w i ha hi (y := rest j x) (-1) with hτ
  have hW : ∀ t : Per (x j), (if t = -1 then (fun X Y u => gtwWeight j τ β X (gsheetField j w' c (-1) * Y) u)
        else gtwWeight j τ β) (F t).1 (F (t + 1)).1 (F t).2
      = Real.exp (-β * gtwPotential j τ (F t).1 / 2 + -β * gtransition j (F t).1
          (gsheetField j (if t = -1 then w' else 1) c (-1) * (F (t + 1)).1) (F t).2
          + -β * gtwPotential j τ (F (t + 1)).1 / 2) := by
    intro t
    by_cases ht : t = -1
    · simp only [ht, if_true]
      rw [gtwWeight_eq_exp, gtwPotential_sheet hw' c (-1)]
    · simp only [ht, if_false, gsheetField_one, one_mul]
      rw [gtwWeight_eq_exp]
  simp_rw [hW]
  rw [xtwEnergy_colour hw' w i ha hi c F, ← Real.exp_sum]
  congr 1
  have he : ∑ t : Per (x j), gtwPotential j τ (F (t + 1)).1 = ∑ t, gtwPotential j τ (F t).1 :=
    Equiv.sum_comp (Equiv.addRight (1 : Per (x j))) fun t => gtwPotential j τ (F t).1
  simp only [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, he]
  ring

/-- **The torus with the sheet's colour and the colour `c` is a twisted trace of the sheet kernel**: cut along `j`,
`Z(sheet + c^k) = Tr(κᵏ T_sheet^{x_j})`, the sheet's colour in the kernel `gtwHeat` of every slice and the centre twist
of `c` inserted once. -/
theorem xtwistZ_colour_eq (β : ℝ) {q : ℕ} [NeZero q] {z : G.El} (hz : ∀ h, z * h = h * z) (hzq : z ^ q = 1)
    (w : G.El) (i : Flat a) (ha : a ≠ j) (hi : i.val ≠ j) (c : Flat j) (k : ZMod q) {N : ℕ}
    (hN : ((x j : ℕ+) : ℕ) = N + 1) :
    (xtwistZ G x (mulTwist (xsheetTwist a w i (-1)) (xsheetTwist j (z ^ k.val) c (-1))) β : ℂ)
      = twTrace (gtrans G j (rest j x)) (gtwHeat j (gsliceTwist j w i ha hi (y := rest j x) (-1)) β)
          ((gcentreTwists j hzq c (-1)).act k) N := by
  have hw : ∀ h, z ^ k.val * h = h * z ^ k.val := pow_central hz k.val
  set τ := gsliceTwist j w i ha hi (y := rest j x) (-1) with hτ
  have h1 : xtwistZ G x (mulTwist (xsheetTwist a w i (-1)) (xsheetTwist j (z ^ k.val) c (-1))) β
      = ∫ F, Real.exp (-β * xtwEnergy (mulTwist (xsheetTwist a w i (-1)) (xsheetTwist j (z ^ k.val) c (-1)))
          (xchain j F)) ∂(xspread G j x) := by
    unfold xtwistZ
    exact ((xchain_volume (G := G) (x := x) j).integral_comp
      (xhomeo (G := G) (x := x) j).toMeasurableEquiv.measurableEmbedding
      (fun U => Real.exp (-β * xtwEnergy (mulTwist (xsheetTwist a w i (-1)) (xsheetTwist j (z ^ k.val) c (-1))) U))).symm
  have h2 : xtwistZ G x (mulTwist (xsheetTwist a w i (-1)) (xsheetTwist j (z ^ k.val) c (-1))) β
      = ∫ F : XCircle G j x, ∏ t, (if t = -1 then
          (fun X Y u => gtwWeight j τ β X (gsheetField j (z ^ k.val) c (-1) * Y) u)
          else gtwWeight j τ β) (F t).1 (F (t + 1)).1 (F t).2 ∂(xspread G j x) := by
    rw [h1]
    exact integral_congr_ae (Filter.Eventually.of_forall fun F => xtwBare_colour hw w i ha hi c F β)
  haveI : NeZero ((x j : ℕ+) : ℕ) := ⟨(x j).pos.ne'⟩
  have hcw : Continuous fun p : GLeaf G j (rest j x) × GLeaf G j (rest j x) × GThread G j (rest j x) =>
      gtwWeight j τ β p.1 (gsheetField j (z ^ k.val) c (-1) * p.2.1) p.2.2 := by
    unfold gtwWeight gtwFactor gtwPotential gweight gevenPart gtransition gconnect gpotential
    fun_prop
  have hk1 : ∀ X Y : GLeaf G j (rest j x),
      gtwHeat j τ β X Y = ((∫ u, gtwWeight j τ β X Y u ∂(gthreads G j (rest j x)) : ℝ) : ℂ) :=
    fun X Y => gtwHeat_eq_integral j τ β X Y
  have hk2 : ∀ X Y : GLeaf G j (rest j x), tw (gtwHeat j τ β) ((gcentreTwists j hzq c (-1)).act k) X Y
      = ((∫ u, gtwWeight j τ β X (gsheetField j (z ^ k.val) c (-1) * Y) u ∂(gthreads G j (rest j x)) : ℝ) : ℂ) :=
    fun X Y => gtwHeat_eq_integral j τ β X _
  have h3 := integral_circle_twisted (gtrans G j (rest j x)) (gthreads G j (rest j x)) ((x j : ℕ+) : ℕ)
    (gtwWeight j τ β) (fun X Y u => gtwWeight j τ β X (gsheetField j (z ^ k.val) c (-1) * Y) u)
    (gtwWeight_cont j τ β) hcw (gtwHeat j τ β) (tw (gtwHeat j τ β) ((gcentreTwists j hzq c (-1)).act k)) hk1 hk2
  rw [h2]
  unfold xspread xlayerLaw at *
  rw [h3]
  unfold twTrace
  have key : ∀ M : ℕ, M = N + 1 → ∀ [NeZero M],
      closedF (gtrans G j (rest j x)) (fun l : Fin M => if (l : ℕ) = M - 1
        then tw (gtwHeat j τ β) ((gcentreTwists j hzq c (-1)).act k) else gtwHeat j τ β)
      = closedF (gtrans G j (rest j x)) (Fin.snoc (α := fun _ => K (GLeaf G j (rest j x)))
          (fun _ : Fin N => gtwHeat j τ β) (tw (gtwHeat j τ β) ((gcentreTwists j hzq c (-1)).act k))) := by
    intro M hM _
    subst hM
    exact closedF_last _ _ _ N
  exact key _ hN

/-- **The exchange of the sheet's colour, in the flux sectors of the sheet kernels.** On every torus, at every `β`,
for a central `z` with `z² = 1`: `ColourExchangeAt` holds exactly when the twisted sheet kernel `gtwHeat` carries
relatively less weight than `gheat` in the sector of the colour `c` that is odd, `Z′₁ Z₀ ≤ Z′₀ Z₁`. -/
theorem colourExchangeAt_iff (β : ℝ) {z : G.El} (hz : ∀ h, z * h = h * z) (hzq : z ^ 2 = 1) (w : G.El)
    (i : Flat a) (ha : a ≠ j) (hi : i.val ≠ j) (c : Flat j) {N : ℕ} (hN : ((x j : ℕ+) : ℕ) = N + 1) :
    ColourExchangeAt G x β w z i c ↔
      (flux (gcentreTwists (G := G) (y := rest j x) j hzq c (-1)) (gtwHeat j (gsliceTwist j w i ha hi (y := rest j x) (-1)) β) N 1).re
          * (flux (gcentreTwists (G := G) (y := rest j x) j hzq c (-1)) (gheat j (G := G) (y := rest j x) β) N 0).re
        ≤ (flux (gcentreTwists (G := G) (y := rest j x) j hzq c (-1)) (gtwHeat j (gsliceTwist j w i ha hi (y := rest j x) (-1)) β) N 0).re
          * (flux (gcentreTwists (G := G) (y := rest j x) j hzq c (-1)) (gheat j (G := G) (y := rest j x) β) N 1).re := by
  set ρ := gcentreTwists (G := G) (y := rest j x) j hzq c (-1) with hρ
  set τ := gsliceTwist j w i ha hi (y := rest j x) (-1) with hτ
  have hz1 : z ^ (1 : ZMod 2).val = z := by rw [show (1 : ZMod 2).val = 1 from rfl, pow_one]
  have hid : ρ.act 0 = id := funext ρ.act_zero
  have e1 : xtwistZ G x (mulTwist (xsheetTwist a w i (-1)) (xsheetTwist j z c (-1))) β
      = (twTrace (gtrans G j (rest j x)) (gtwHeat j τ β) (ρ.act 1) N).re := by
    have h := xtwistZ_colour_eq β hz hzq w i ha hi c (1 : ZMod 2) hN
    rw [hz1] at h
    rw [← h, Complex.ofReal_re]
  have e2 : xtwistZ G x (xsheetTwist j z c (-1)) β
      = (twTrace (gtrans G j (rest j x)) (gheat j β) (ρ.act 1) N).re := by
    have h := xtwistZ_eq_twTrace j β hz hzq c (-1) (1 : ZMod 2) hN
    rw [hz1] at h
    rw [← h, Complex.ofReal_re]
  have e3 : xtwistZ G x (xsheetTwist a w i (-1)) β
      = (twTrace (gtrans G j (rest j x)) (gtwHeat j τ β) (ρ.act 0) N).re := by
    have h := xtwistZ_eq_sheet (x := x) β w i ha hi (-1)
    rw [hid, twTrace_id, ← hN, ← h, Complex.ofReal_re]
  have e4 : boxZ G x β = (twTrace (gtrans G j (rest j x)) (gheat j β) (ρ.act 0) N).re := by
    have h := boxZ_eq_gZ (G := G) (x := x) j β
    rw [hid, twTrace_id, ← hN]
    rw [← Complex.ofReal_re (boxZ G x β), h]
    rfl
  unfold ColourExchangeAt
  rw [e1, e2, e3, e4]
  exact colourExchange_iff ρ (gheat j β) (gtwHeat j τ β) N

/-- **The sheet's colour exchanges with every colour** exactly when, for every colour `c`, the twisted sheet kernel
carries relatively less weight in the odd sector of `c`. -/
theorem sheetColourExchange_iff (β : ℝ) {z : G.El} (hz : ∀ h, z * h = h * z) (hzq : z ^ 2 = 1) (w : G.El)
    (i : Flat a) (ha : a ≠ j) (hi : i.val ≠ j) {N : ℕ} (hN : ((x j : ℕ+) : ℕ) = N + 1) :
    SheetColourExchange G x β w z i j ↔ ∀ c : Flat j,
      (flux (gcentreTwists (G := G) (y := rest j x) j hzq c (-1))
          (gtwHeat j (gsliceTwist j w i ha hi (y := rest j x) (-1)) β) N 1).re
          * (flux (gcentreTwists (G := G) (y := rest j x) j hzq c (-1)) (gheat j (G := G) (y := rest j x) β) N 0).re
        ≤ (flux (gcentreTwists (G := G) (y := rest j x) j hzq c (-1))
            (gtwHeat j (gsliceTwist j w i ha hi (y := rest j x) (-1)) β) N 0).re
          * (flux (gcentreTwists (G := G) (y := rest j x) j hzq c (-1)) (gheat j (G := G) (y := rest j x) β) N 1).re :=
  forall_congr' fun c => colourExchangeAt_iff β hz hzq w i ha hi c hN

end Torus

end YangMills.SheetColour
