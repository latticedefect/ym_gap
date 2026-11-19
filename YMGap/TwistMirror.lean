import YMGap.SheetColour

/-!
# The mirror: red with red is red with anti-red (2026-11-18)

## Where this comes from

Tom, 2026-11-18: "only red with red, blue with blue, green with green.. actually anti"; "Test Δ(27)"; "they only swap
in their color"; to "Formalize the κ classification and the mirror in Lean": "Formalize both".

`scratch_vortex_letter/ell_delta27.out`: for a centre of order three (`Δ(27) ⊂ SU(3)`, and `ℤ₃`) the torus with a
twist `z` on one plane and `z` on another is the torus with `z` and `z⁻¹`, to `4·10⁻¹⁵`, for every pair of planes: on
these tori a colour and its anti-colour are not told apart. The reason given there: the reflection of an axis reverses
every plane through it, and two different planes always differ in an axis. This file proves it for the exchanges of
`SheetColour`, the sheet's colour on `{i, a}` and a colour on `{c, j}`, through the reflection of the sheet's direction
`j`, which reverses `{c, j}` and not `{i, a}`.

## How

Cut along `j`, the torus with both colours is the twisted trace of the sheet kernel `gtwHeat` with the centre twist
`κᵏ` of `c` inserted once (`SheetColour.xtwistZ_colour_eq`). The reflection of `j` is, on the kernel, the reversal of
the circle of slices together with the exchange of the two arguments of every step: a Hermitian kernel is its own
reflection. So:

* **`star_twTrace`**: for a Hermitian kernel `T` with `T(φx, y) = T(x, ψy)`, `conj tr(φ T^{N+1}) = tr(ψ T^{N+1})`:
  conjugate the cyclic integral, exchange the arguments of every step (`star (T x y) = T y x`), and run the circle
  backwards (`Fin.rev`, measure preserving on the product; `rot_rev_rot`, `rev_rot_eq_last`, `integral_rev`).
* **`twTrace_neg`**: for a twist action `ρ` that is a symmetry of `T`, `tr(κ⁻ᵏ T^{N+1}) = conj tr(κᵏ T^{N+1})`.
* `gtwFactor_sheet`, **`gtwHeat_sheet`**: the centre twist is a symmetry of the twisted sheet kernel
  (`TorusTwist.gheat_sheet`, `SheetColour.gtwPotential_sheet`); **`gtwHeat_star`**: it is Hermitian, for `β ≥ 0`
  (`SheetKernel.gtwHeat_positive`).
* **`xtwistZ_colour_neg`**: on every torus with four periods, at every `β ≥ 0`, for `z` central with `zᵠ = 1`, the
  sheet's colour `w` on `{i, a}` and the colour `zᵏ` on `{c, j}` give the same partition function as `w` and `z⁻ᵏ`:
  the torus is real, so equal to its conjugate.
* **`red_eq_antired`** (`k = 1`): **red with red is red with anti-red**, `Z(w, z) = Z(w, z⁻¹)`; `xtwistZ_colour_inv`:
  the colour alone (`xsheetTwist_one`, `mulTwist_one_left`); **`colourExchangeAt_inv`**: the exchange of the sheet's
  colour with `z` holds exactly when it holds with `z⁻¹`. The exchange cannot tell a colour from its anti-colour.

## What is not here

* The mirrors of the other axes: only the reflection of `j` (on the kernel along `j`) is done, which is the one that
  reverses the colour's plane and not the sheet's; the measured equality for the other pairs of planes is not proved
  here.
* The tilted torus (`ell_tilt_brute.out`: a tilt that cuts the sheet's colour splits colour from anti-colour); there
  is no tilted torus in Lean.
* The suppression of the sector of odd intersection and the failure of the exchange through `ℓ`
  (`TwistFano.exchange_kappa` sorts the exchanges; the failure is numerical).
* Nothing on `WordLossContraction`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.TwistMirror

open MeasureTheory Function
open YM YM.Lattice YM.Wilson YM.Slice YM.TimeKernel YM.Analysis
open YangMills.FluxSectors
open scoped ComplexOrder

/-! ## 1. The circle run backwards -/

lemma rot_castSucc {n : ℕ} (m : Fin n) : finRotate (n + 1) m.castSucc = m.succ := by
  rw [finRotate_apply, Fin.coeSucc_eq_succ]

/-- Reversing, stepping and reversing again is stepping back: `rot (rev (rot j)) = rev j`. -/
lemma rot_rev_rot {n : ℕ} (j : Fin (n + 1)) :
    finRotate (n + 1) (Fin.rev (finRotate (n + 1) j)) = Fin.rev j := by
  refine Fin.lastCases ?_ (fun m => ?_) j
  · simp [Fin.rev_zero, Fin.rev_last]
  · rw [rot_castSucc, Fin.rev_succ, rot_castSucc, Fin.rev_castSucc]

lemma rev_rot_eq_last {n : ℕ} (j : Fin (n + 1)) :
    Fin.rev (finRotate (n + 1) j) = Fin.last n ↔ j = Fin.last n := by
  refine Fin.lastCases ?_ (fun m => ?_) j
  · simp [Fin.rev_zero]
  · rw [rot_castSucc, Fin.rev_succ]
    simp [Fin.castSucc_ne_last]

/-- **Running the circle backwards preserves the product measure.** -/
lemma integral_rev {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] (n : ℕ)
    (F : (Fin n → X) → ℂ) :
    ∫ p, F (fun j => p (Fin.rev j)) ∂(Measure.pi fun _ => μ) = ∫ p, F p ∂(Measure.pi fun _ => μ) := by
  have h := measurePreserving_piCongrLeft (fun _ : Fin n => μ) (Fin.revPerm (n := n))
  rw [← h.integral_comp' F]
  congr 1
  funext p
  congr 1
  funext i
  simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]

/-! ## 2. A Hermitian kernel is its own reflection -/

section Kernel

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] (μ : Measure X)

lemma snoc_slot (A B : K X) {N : ℕ} (i : Fin (N + 1)) :
    Fin.snoc (α := fun _ => K X) (fun _ : Fin N => A) B i = if i = Fin.last N then B else A := by
  refine Fin.lastCases ?_ (fun m => ?_) i
  · simp
  · simp [Fin.castSucc_ne_last]

/-- **The conjugate of a twisted trace is the trace with the inverse twist**: for a Hermitian kernel `T` with
`T(φx, y) = T(x, ψy)`, `conj tr(φ T^{N+1}) = tr(ψ T^{N+1})`. The circle run backwards. -/
theorem star_twTrace [SigmaFinite μ] (T : K X) (hH : ∀ x y, star (T x y) = T y x) {φ ψ : X → X}
    (hinv : ∀ x y, T (φ x) y = T x (ψ y)) (N : ℕ) :
    star (twTrace μ T φ N) = twTrace μ T ψ N := by
  unfold twTrace closedF
  set k := Fin.snoc (α := fun _ => K X) (fun _ : Fin N => T) (tw T φ) with hk
  set k' := Fin.snoc (α := fun _ => K X) (fun _ : Fin N => T) (tw T ψ) with hk'
  have hslot : ∀ i a b, star (k i a b) = k' i b a := by
    intro i a b
    rw [hk, hk', snoc_slot, snoc_slot]
    split_ifs
    · simp only [tw]
      rw [hH, hinv]
    · exact hH a b
  have hrev : ∀ j, k' (Fin.rev (finRotate (N + 1) j)) = k' j := by
    intro j
    rw [hk', snoc_slot, snoc_slot]
    simp only [rev_rot_eq_last]
  have hpt : ∀ p : Fin (N + 1) → X, star (cycle k p) = cycle k' (fun j => p (Fin.rev j)) := by
    intro p
    unfold cycle
    rw [star_prod]
    simp_rw [hslot]
    refine Fintype.prod_equiv ((finRotate (N + 1)).trans Fin.revPerm) _ _ (fun i => ?_)
    simp only [Equiv.trans_apply, Fin.revPerm_apply]
    rw [hrev, Fin.rev_rev, rot_rev_rot, Fin.rev_rev]
  have hconj : star (∫ p, cycle k p ∂(Measure.pi fun _ : Fin (N + 1) => μ))
      = ∫ p, star (cycle k p) ∂(Measure.pi fun _ : Fin (N + 1) => μ) := by
    simp only [Complex.star_def]
    exact integral_conj.symm
  rw [hconj]
  simp_rw [hpt]
  exact integral_rev μ (N + 1) (cycle k')

/-- **The inverse twist is the conjugate**: for a twist action that is a symmetry of a Hermitian kernel,
`tr(κ⁻ᵏ T^{N+1}) = conj tr(κᵏ T^{N+1})`. -/
theorem twTrace_neg [SigmaFinite μ] {q : ℕ} (ρ : Twists μ q) (T : K X) (hH : ∀ x y, star (T x y) = T y x)
    (hT : ∀ k x y, T (ρ.act k x) (ρ.act k y) = T x y) (k : ZMod q) (N : ℕ) :
    twTrace μ T (ρ.act (-k)) N = star (twTrace μ T (ρ.act k) N) := by
  refine (star_twTrace μ T hH (φ := ρ.act k) (ψ := ρ.act (-k)) (fun x y => ?_) N).symm
  calc T (ρ.act k x) y = T (ρ.act k x) (ρ.act k (ρ.act (-k) y)) := by rw [ρ.act_act_neg]
    _ = T x (ρ.act (-k) y) := hT k x _

end Kernel

/-! ## 3. The sheet kernel -/

section Torus

open YangMills.TorusLeaf YangMills.TorusLattice YangMills.TorusTwist YangMills.SheetKernel YangMills.SheetColour

variable {G : Gauge} {x : Axis → Side} {a j : Axis}

lemma gtwFactor_sheet {y : Flat j → Side} {w : G.El} (hw : ∀ h, w * h = h * w) (c : Flat j) (s : Per (y c))
    (τ : GSmallFace j y → G.El) (β : ℝ) (X : GLeaf G j y) :
    gtwFactor j τ β (gsheetField j w c s * X) = gtwFactor j τ β X := by
  unfold gtwFactor
  rw [gtwPotential_sheet hw c s τ X, gpotential_sheet hw c s X]

/-- **The centre twist is a symmetry of the twisted sheet kernel.** -/
theorem gtwHeat_sheet {y : Flat j → Side} {w : G.El} (hw : ∀ h, w * h = h * w) (c : Flat j) (s : Per (y c))
    (τ : GSmallFace j y → G.El) (β : ℝ) (X Y : GLeaf G j y) :
    gtwHeat j τ β (gsheetField j w c s * X) (gsheetField j w c s * Y) = gtwHeat j τ β X Y := by
  unfold gtwHeat
  rw [gtwFactor_sheet hw c s τ β X, gtwFactor_sheet hw c s τ β Y, gheat_sheet hw c s β X Y]

/-- **The twisted sheet kernel is Hermitian**, for `β ≥ 0`. -/
theorem gtwHeat_star {y : Flat j → Side} (τ : GSmallFace j y → G.El) {β : ℝ} (hβ : 0 ≤ β) (X Y : GLeaf G j y) :
    star (gtwHeat j τ β X Y) = gtwHeat j τ β Y X := by
  have h := (gtwHeat_positive j τ hβ 2 ![X, Y]).isHermitian.apply 1 0
  simpa using h

/-! ## 4. Red with red is red with anti-red -/

/-- **The colour `zᵏ` and its anti-colour `z⁻ᵏ` give the same torus**, with the sheet's colour `w` on `{i, a}`: on
every torus with four periods, at every `β ≥ 0`, for `z` central with `zᵠ = 1`. The reflection of the sheet's
direction `j`. -/
theorem xtwistZ_colour_neg {β : ℝ} (hβ : 0 ≤ β) {q : ℕ} [NeZero q] {z : G.El} (hz : ∀ h, z * h = h * z)
    (hzq : z ^ q = 1) (w : G.El) (i : Flat a) (ha : a ≠ j) (hi : i.val ≠ j) (c : Flat j) (k : ZMod q) :
    xtwistZ G x (mulTwist (xsheetTwist a w i (-1)) (xsheetTwist j (z ^ (-k).val) c (-1))) β
      = xtwistZ G x (mulTwist (xsheetTwist a w i (-1)) (xsheetTwist j (z ^ k.val) c (-1))) β := by
  obtain ⟨N, hN⟩ : ∃ N, ((x j : ℕ+) : ℕ) = N + 1 := ⟨((x j : ℕ+) : ℕ) - 1, by have := (x j).pos; omega⟩
  apply Complex.ofReal_injective
  rw [xtwistZ_colour_eq β hz hzq w i ha hi c (-k) hN,
    twTrace_neg (gtrans G j (rest j x)) (gcentreTwists j hzq c (-1))
      (gtwHeat j (gsliceTwist j w i ha hi (y := rest j x) (-1)) β) (gtwHeat_star _ hβ)
      (fun k' X Y => gtwHeat_sheet (pow_central hz k'.val) c (-1) _ β X Y) k N,
    ← xtwistZ_colour_eq β hz hzq w i ha hi c k hN, Complex.star_def, Complex.conj_ofReal]

/-- **Red with red is red with anti-red**: the sheet's colour `w` with the colour `z` gives the same torus as `w`
with `z⁻¹`. -/
theorem red_eq_antired {β : ℝ} (hβ : 0 ≤ β) {q : ℕ} [Fact (1 < q)] {z : G.El} (hz : ∀ h, z * h = h * z)
    (hzq : z ^ q = 1) (w : G.El) (i : Flat a) (ha : a ≠ j) (hi : i.val ≠ j) (c : Flat j) :
    xtwistZ G x (mulTwist (xsheetTwist a w i (-1)) (xsheetTwist j z⁻¹ c (-1))) β
      = xtwistZ G x (mulTwist (xsheetTwist a w i (-1)) (xsheetTwist j z c (-1))) β := by
  haveI : NeZero q := ⟨by have := Fact.out (p := 1 < q); omega⟩
  have h := xtwistZ_colour_neg (x := x) (q := q) hβ hz hzq w i ha hi c 1
  rwa [← pow_val_neg hzq, ZMod.val_one, pow_one] at h

lemma xsheetTwist_one (i : Flat a) (s : Per (rest a x i)) :
    xsheetTwist (G := G) (x := x) a 1 i s = fun _ => 1 := by
  funext f
  unfold xsheetTwist
  split_ifs <;> simp

lemma mulTwist_one_left (σ : XSite x × AxPair → G.El) : mulTwist (fun _ => (1 : G.El)) σ = σ := by
  funext f
  simp [mulTwist]

/-- **The colour alone**: `Z(z) = Z(z⁻¹)`. -/
theorem xtwistZ_colour_inv {β : ℝ} (hβ : 0 ≤ β) {q : ℕ} [Fact (1 < q)] {z : G.El} (hz : ∀ h, z * h = h * z)
    (hzq : z ^ q = 1) (i : Flat a) (ha : a ≠ j) (hi : i.val ≠ j) (c : Flat j) :
    xtwistZ G x (xsheetTwist j z⁻¹ c (-1)) β = xtwistZ G x (xsheetTwist j z c (-1)) β := by
  have h := red_eq_antired (x := x) (q := q) hβ hz hzq 1 i ha hi c
  rwa [xsheetTwist_one, mulTwist_one_left, mulTwist_one_left] at h

/-- **The exchange cannot tell a colour from its anti-colour**: the exchange of the sheet's colour with `z` holds
exactly when it holds with `z⁻¹`. -/
theorem colourExchangeAt_inv {β : ℝ} (hβ : 0 ≤ β) {q : ℕ} [Fact (1 < q)] {z : G.El} (hz : ∀ h, z * h = h * z)
    (hzq : z ^ q = 1) (w : G.El) (i : Flat a) (ha : a ≠ j) (hi : i.val ≠ j) (c : Flat j) :
    ColourExchangeAt G x β w z⁻¹ i c ↔ ColourExchangeAt G x β w z i c := by
  unfold ColourExchangeAt
  rw [xtwistZ_colour_inv hβ hz hzq i ha hi c, red_eq_antired hβ hz hzq w i ha hi c]

end Torus

end YangMills.TwistMirror
