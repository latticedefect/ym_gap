import YMGap.TorusTwist
import YMGap.WilsonAreaLaw

/-!
# The vortex chain on their blocks (2026-11-18)

Tom, 2026-11-18: "we should have this done already search for it again please"; "it should be but try it in lean it
will work or read rhlean I don't think you're looking".

The search (ym_gap first, then rh-lean): `TorusTwist` doubles the twist's cross-section; `FluxCost.FamilyVortexStart`
is the start at a cube of their blocks; `BoxWinding` has the `b`-fold law `Z(bN) ≤ Z(N)^b` for a whole positive
kernel (`wind_nonneg`) and the one-direction defects `W b L i x`; `TorusFactor.block_chain` bounds the box defect along
their blocks. No module applied the `b`-fold law to the flux sectors, and none grew the twist along its sheet. rh-lean
has no vortex or twist result (its `Cha21AreaLawComposition` states its conclusion as `True`).

## What is here

**1. The `b`-fold law for the sectors.** `quadZ_mul_le`, **`closed_replicate_mul_le`**: `Z(bN) ≤ Z(N)^b` for the cyclic
integrals of any positive kernel, with no positivity of the traces assumed. **`flux_mul_le`**: each flux sector
`Z_e(bP) ≤ Z_e(P)^b`; **`excited_mul_le`**, **`excited_share_mul_le`**: the excited share at `bP` is at most the
`b`-th power of the share at `P` times `Z(P)^b / Z(bP)`.

**2. On every cross-section and on the torus.** **`gPeriodDeficit_mul_le`**; **`xvortexDeficit_mul_a`** (the period
along `a` times `b`) and **`xvortexDeficit_mul_i`** (along `i`, by the exchange `xvortexDeficit_swap`):
`Φ(x') ≤ Φ(x)^b · Z(x)^b / Z(x')`. Their blocks are odd; these are the steps their lattice takes.

**3. Along the sheet.** `xnoFluxZ` (the no-flux trace `q⁻¹ Σ_k Z(z^k)`), `xvortexDeficit_eq_noFlux`
(`Φ = 1 − Z₀/Z`), `xnoFluxZ_pos`, `xnoFluxZ_le`, `xtwistZ_pos`. **`xvortexDeficit_sheet_le`**: for any two tori,
`Φ(x') ≤ b Φ(x) + max 0 (W₀ − W)`, `W = b log Z(x) − log Z(x')` and `W₀ = b log Z₀(x) − log Z₀(x')` the defects of
the full and the no-flux traces. Exact up to Bernoulli: `1 − Φ(x') = (1 − Φ(x))^b e^{W − W₀}` (`sheet_algebra`).
In the dilute picture the twist is extensive along its sheet, `Φ(x') ≈ b Φ(x)`, which the exact `ℤ₂` tests show
(`scratch_vortex_letter/`: `Φ / (T ℓ^A) → 1`, `T` the sheet's sites; in four dimensions, `z2_vortex_letter_4d.out`,
on the `2 × 2 × 2` slice at `β = 0.1`, `Φ / (T ℓ^A) = 1.00`–`1.03` with `T = 4` and `ℓ = tanh β`).
`twistDefect`, **`sheetDefect_le_of_twist`**: the sheet's defect is at most the largest defect of one twist,
`ω_k = (b log Z_k(x) − log Z_k(x')) − (b log Z(x) − log Z(x'))` (the power mean over the twists); `SheetKernel`
builds the twisted kernel along the sheet that `Z_k` is the trace of.

**4. The recursion along blocks.** **`block_letter_chain`**: if `φ₀ ≤ e^{−λ₀}` and at each block
`φ_{k+1} ≤ (b_k² φ_k + ε_k)^{b_k²} e^{d_k}` with `ε_k ≤ e^{−W_k² λ₀}` and `d_k ≥ 0`, then
`φ_K ≤ exp(−W_K² (λ₀ − δ_K))`, `δ_K = Σ_{k<K} (log(b_k² + 1)/W_k² + d_k/W_{k+1}²)`: the letter of the start,
once per plaquette of the cross-section, less a loss summed over the blocks.

**5. One block on the torus.** `wound c b S` (the cube of side `c` with the periods in `S` wound `b` times),
`sheetDefect`. **`xvortexDeficit_block_step`**: winding in turn the sheet's `j`, `k` and the cross-section's `i`, `a`,
`Φ(b c) ≤ (b² Φ(c) + b ε_j + ε_k)^{b²} · Z(v)^{b²}/Z(b c)`. **`xvortexDeficit_cube_chain`**: along cubes
`c_{m+1} = b_m c_m`, the recursion of 4 holds with `d_m = log(Z(v_m)^{b_m²}/Z(c_{m+1})) ≥ 0`.
**`crossDefect_le_box`**: `d_m ≤ b_m⁴ (log Z(c_m) − log Z(b_m c_m)/b_m⁴)`, their box defect per copy at the cube, the
quantity `TorusFactor.wilson_block_defect` and `StartExact.own_doubling_le` bound along their blocks. `boxZ_cube`: the
cube's partition function is `YM.Wilson.partition`.

**6. The cube is their torus.** **`xvortexDeficit_cube`**: at four equal periods the vortex deficit is
`TomboulisYaffe.vortexDeficit` (`rfl` after the cut, `TorusLeaf.gheat_const`). **`vortexDeficit_sheet_indep`**: for a
scalar centre element their vortex deficit does not depend on the sheet's position (translation invariance of the
Wilson law, `VortexChain.shiftTwist_sheet`).

**7. The door.** `blockSheet`, `chainLoss`, **`FamilyVortexBlocks`** (the inputs along the family: a chain of cubes
from a start cube to the family's side and its double, the start `Φ(c₀) ≤ e^{−λ₀}`, the sheet's defects at each block
at most `e^{−W_m² λ₀}`, and `ρ (a c₀)² ≤ λ₀ − loss`). **`vortexArea_of_blocks`**: it gives
`VortexDecay.VortexArea` at every sheet, on the torus and its double; **`familyWilsonArea_of_blocks`**: the area law
of every Wilson rectangle (`WilsonAreaLaw.familyWilsonArea_of_vortexArea`).

## What is open

* **The sheet's defects.** `ε_m ≤ e^{−W_m² λ₀}` asks that `W₀ − W` along the sheet be area-small: the no-flux trace
  and the full trace have the same defect of winding along the sheet, up to the area letter. By
  `sheetDefect_le_of_twist` it is enough that each twist's `ω_k` be; `SheetKernel` builds the twisted kernel along
  the sheet and proves `−W ≤ ω_k ≤ W_k`, both at the linear rate; an area-small bound on `ω_k` is not proved. On the
  exact `ℤ₂` tori `ω_k < 0` in the confined phase (`scratch_vortex_letter/analyse_sheet.out`).
  `BoxFromDirections.NoFluxDirections` asks `W₀` small at the linear rate, which is not enough here: the linear part
  of `W₀` must cancel against `W`.
* **The start and the loss from `FamilyOwnStart`.** `FluxCost.FamilyVortexStart` gives `Φ(c₀) ≤ c e^{−Δ a c₀}` for
  every `c > 0`, so `λ₀ = log(1/c) + Δ a c₀`; the loss is `log(b₀² + 1)` plus terms bounded by the calendar
  (`BoxDoor.log_block_le`) and by the box defects (`crossDefect_le_box`, `TorusFactor.block_chain`). Written out, this
  is bookkeeping; it is not written here. It leaves `ρ (a c₀)² ≤ 1 + Δ a c₀`, which holds with `ρ = Δ / L₀` when the
  start cube's physical size `a c₀` stays below `L₀`; `FamilyOwnStart` puts the start cube on a ladder of sizes
  (`BoxDoor`, note 3) and does not bound it.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.VortexBlock

open MeasureTheory Filter Function
open YM YM.TimeKernel YM.Analysis
open YangMills.FluxSectors YangMills.SliceGaussLaw YangMills.FluxCost YangMills.VortexSquare
open scoped Topology BigOperators ComplexOrder

/-! ## 1. The `b`-fold law for a positive kernel and its sectors -/

section Kernel

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
  [MetricSpace X] [BorelSpace X] [CompactSpace X] [SecondCountableTopology X]

omit [IsFiniteMeasure μ] [SecondCountableTopology X] in
/-- `Z(bN) ≤ Z(N)^b` for the eigenvalues of one quadrature matrix. -/
lemma quadZ_mul_le (T : K X) (h : NNKernel T) (k N b : ℕ) (hb : 1 ≤ b) :
    quadZ μ T h k (b * N) ≤ quadZ μ T h k N ^ b := by
  have hs := BlockRoute.sum_pow_le_pow_sum Finset.univ
    (fun i => (safe μ (Quad.shrink X k) T h).isHermitian.eigenvalues i ^ N)
    (fun i _ => pow_nonneg ((safe μ (Quad.shrink X k) T h).eigenvalues_nonneg i) N) b hb
  refine le_trans (le_of_eq ?_) hs
  unfold quadZ
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm, pow_mul]

/-- **Winding the period `b` times**: `Z(bN) ≤ Z(N)^b` for the cyclic integrals of a positive kernel. -/
theorem closed_replicate_mul_le (T : K X) (h : NNKernel T) (hT : Continuous (uncurry T)) {N : ℕ} (hN : 0 < N)
    {b : ℕ} (hb : 1 ≤ b) :
    (closed μ (List.replicate (b * N) T)).re ≤ (closed μ (List.replicate N T)).re ^ b :=
  le_of_tendsto_of_tendsto' (quadZ_tendsto μ T h hT (Nat.mul_pos (by omega) hN)) ((quadZ_tendsto μ T h hT hN).pow b)
    fun k => quadZ_mul_le μ T h k N b hb

variable {μ} {q : ℕ} [NeZero q] {ρ : Twists μ q} {T : K X}

/-- **Each sector gains the power `b`**: `Z_e(b(N + 1)) ≤ Z_e(N + 1)^b`. -/
lemma flux_mul_le (h : Invariant ρ T) (hN : NNKernel T) (hT : Continuous (uncurry T)) {N N' b : ℕ} (hb : 1 ≤ b)
    (hN' : N' + 1 = b * (N + 1)) (e : ZMod q) :
    (flux ρ T N' e).re ≤ (flux ρ T N e).re ^ b := by
  have h1 := closed_replicate_mul_le μ _ (sector_nn h hN e) (sector_cont hT e) (Nat.succ_pos N) hb
  rw [closed_sector h hT N e, ← hN', closed_sector h hT N' e] at h1
  exact h1

/-- **The excited sectors gain the power `b`**: `Σ_{e≠0} Z_e(b(N+1)) ≤ (Σ_{e≠0} Z_e(N+1))^b`. -/
theorem excited_mul_le (h : Invariant ρ T) (hN : NNKernel T) (hT : Continuous (uncurry T)) {N N' b : ℕ} (hb : 1 ≤ b)
    (hN' : N' + 1 = b * (N + 1)) :
    excited ρ T N' ≤ excited ρ T N ^ b :=
  (Finset.sum_le_sum fun e _ => flux_mul_le h hN hT hb hN' e).trans
    (BlockRoute.sum_pow_le_pow_sum _ _ (fun e _ => flux_re_nonneg h hN hT N e) b hb)

/-- **The excited share gains the power `b`, up to the defect of winding**:
`(Σ_{e≠0} Z_e / Z)(bP) ≤ (Σ_{e≠0} Z_e / Z)(P)^b · Z(P)^b / Z(bP)`, `P = N + 1`. -/
theorem excited_share_mul_le (h : Invariant ρ T) (hN : NNKernel T) (hT : Continuous (uncurry T)) {N N' b : ℕ}
    (hb : 1 ≤ b) (hN' : N' + 1 = b * (N + 1)) (hZ1 : 0 < (closed μ (List.replicate (N + 1) T)).re)
    (hZ2 : 0 < (closed μ (List.replicate (N' + 1) T)).re) :
    excited ρ T N' / (closed μ (List.replicate (N' + 1) T)).re
      ≤ (excited ρ T N / (closed μ (List.replicate (N + 1) T)).re) ^ b
        * ((closed μ (List.replicate (N + 1) T)).re ^ b / (closed μ (List.replicate (N' + 1) T)).re) := by
  have e : (excited ρ T N / (closed μ (List.replicate (N + 1) T)).re) ^ b
      * ((closed μ (List.replicate (N + 1) T)).re ^ b / (closed μ (List.replicate (N' + 1) T)).re)
      = excited ρ T N ^ b / (closed μ (List.replicate (N' + 1) T)).re := by
    rw [div_pow]
    field_simp
  rw [e]
  exact div_le_div_of_nonneg_right (excited_mul_le h hN hT hb hN') hZ2.le

end Kernel

/-! ## 2. On every cross-section and on the torus with four periods -/

section Torus

open YM.Lattice YM.Wilson YM.Slice YangMills.TorusLeaf YangMills.TorusLattice YangMills.TorusTwist
open scoped Matrix.Norms.Frobenius

variable {G : Gauge} {a : Axis} {q : ℕ} [NeZero q] {z : G.El}

/-- **On every cross-section, winding the period `b` times raises the vortex deficit to the power `b`**, up to the
defect of winding: `Φ(y; bP) ≤ Φ(y; P)^b · Z(y; P)^b / Z(y; bP)`, `P = N + 1`. -/
theorem gPeriodDeficit_mul_le {y : Flat a → Side} {β : ℝ} (hβ : 0 ≤ β) (hz : ∀ h, z * h = h * z)
    (hzq : z ^ q = 1) (i : Flat a) (s : Per (y i)) {N N' b : ℕ} (hb : 1 ≤ b) (hN' : N' + 1 = b * (N + 1)) :
    gPeriodDeficit (G := G) (y := y) β hzq i s N'
      ≤ gPeriodDeficit (G := G) (y := y) β hzq i s N ^ b
        * ((gZ G a y β (N + 1)).re ^ b / (gZ G a y β (N' + 1)).re) := by
  letI : @BorelSpace (GLeaf G a y) (MetricSpace.toPseudoMetricSpace (α := GLeaf G a y)).toUniformSpace.toTopologicalSpace (inferInstance : MeasurableSpace _) := borelGLeaf _
  letI : @SecondCountableTopology (GLeaf G a y) (MetricSpace.toPseudoMetricSpace (α := GLeaf G a y)).toUniformSpace.toTopologicalSpace := secondGLeaf _
  letI : @CompactSpace (GLeaf G a y) (MetricSpace.toPseudoMetricSpace (α := GLeaf G a y)).toUniformSpace.toTopologicalSpace := (inferInstance : CompactSpace (GLeaf G a y))
  set ρ := gcentreTwists a hzq i s with hρ
  have hinv : Invariant ρ (gheat a β) := by
    intro k X Y
    rw [hρ, gcentreTwists_act, gcentreTwists_act]
    exact gheat_sheet (pow_central hz k.val) i s β X Y
  have hZ1 : 0 < (closed (gtrans G a y) (List.replicate (N + 1) (gheat a β))).re := gZ_pos a β hβ (by omega)
  have hZ2 : 0 < (closed (gtrans G a y) (List.replicate (N' + 1) (gheat a β))).re := gZ_pos a β hβ (by omega)
  have h := excited_share_mul_le hinv (gstep_positive a hβ) (gheat_cont a β) hb hN' hZ1 hZ2
  unfold gPeriodDeficit
  exact h

/-- **Winding the period `b` times, for the whole trace**: `Z(y; bP) ≤ Z(y; P)^b`. -/
theorem gZ_mul_le {y : Flat a → Side} {β : ℝ} (hβ : 0 ≤ β) {N N' b : ℕ} (hb : 1 ≤ b) (hN' : N' = b * N)
    (hN : 0 < N) : (gZ G a y β N').re ≤ (gZ G a y β N).re ^ b := by
  letI : @BorelSpace (GLeaf G a y) (MetricSpace.toPseudoMetricSpace (α := GLeaf G a y)).toUniformSpace.toTopologicalSpace (inferInstance : MeasurableSpace _) := borelGLeaf _
  letI : @SecondCountableTopology (GLeaf G a y) (MetricSpace.toPseudoMetricSpace (α := GLeaf G a y)).toUniformSpace.toTopologicalSpace := secondGLeaf _
  letI : @CompactSpace (GLeaf G a y) (MetricSpace.toPseudoMetricSpace (α := GLeaf G a y)).toUniformSpace.toTopologicalSpace := (inferInstance : CompactSpace (GLeaf G a y))
  subst hN'
  exact closed_replicate_mul_le (gtrans G a y) (gheat a β) (gstep_positive a hβ) (gheat_cont a β) hN hb

lemma pred_mul_succ {b N : ℕ} (hb : 1 ≤ b) : b * (N + 1) - 1 + 1 = b * (N + 1) :=
  Nat.sub_add_cancel (Nat.mul_pos hb (Nat.succ_pos N))

/-- The partition function of every torus with four periods is positive. -/
lemma boxZ_pos (c : Axis) {β : ℝ} (hβ : 0 ≤ β) (w : Axis → Side) : 0 < boxZ G w β := by
  have h := boxZ_eq_gZ (G := G) (x := w) c β
  have hp := gZ_pos (G := G) (y := rest c w) c β hβ (N := ((w c : ℕ+) : ℕ)) (w c).pos
  rw [← h, Complex.ofReal_re] at hp
  exact hp

/-- **Winding one period of the torus `b` times**: `Z(x') ≤ Z(x)^b` when `x'` is `x` with its period along `c` times
`b`. -/
theorem boxZ_mul_le (c : Axis) {β : ℝ} (hβ : 0 ≤ β) (x x' : Axis → Side) (hrest : rest c x' = rest c x) {b : ℕ}
    (hb : 1 ≤ b) (hc : ((x' c : ℕ+) : ℕ) = b * ((x c : ℕ+) : ℕ)) : boxZ G x' β ≤ boxZ G x β ^ b := by
  have h1 := boxZ_eq_gZ (G := G) (x := x) c β
  have h2 := boxZ_eq_gZ (G := G) (x := x') c β
  have e1 : boxZ G x β = (gZ G c (rest c x) β ((x c : ℕ+) : ℕ)).re := by rw [← h1, Complex.ofReal_re]
  have e2 : boxZ G x' β = (gZ G c (rest c x') β ((x' c : ℕ+) : ℕ)).re := by rw [← h2, Complex.ofReal_re]
  rw [e1, e2]
  have key : ∀ y y' : Flat c → Side, y' = y →
      (gZ G c y' β ((x' c : ℕ+) : ℕ)).re ≤ (gZ G c y β ((x c : ℕ+) : ℕ)).re ^ b := by
    intro y y' h
    subst h
    exact gZ_mul_le hβ hb hc (x c).pos
  exact key _ _ hrest

/-- **The time half, `b`-fold: winding the period along `a` by `b` raises the vortex deficit to the power `b`**, up to
the defect along `a`: `Φ(x') ≤ Φ(x)^b · Z(x)^b / Z(x')`, for two tori with the same periods across `a`. -/
theorem xvortexDeficit_mul_a {β : ℝ} (hβ : 0 ≤ β) (hz : ∀ h, z * h = h * z) (hzq : z ^ q = 1)
    (i : Flat a) (x x' : Axis → Side) (hrest : rest a x' = rest a x) {N b : ℕ} (hb : 1 ≤ b)
    (hN : ((x a : ℕ+) : ℕ) = N + 1) (hN' : ((x' a : ℕ+) : ℕ) = b * (N + 1)) :
    xvortexDeficit (q := q) (G := G) (x := x') a β z i (-1)
      ≤ xvortexDeficit (q := q) (G := G) (x := x) a β z i (-1) ^ b * (boxZ G x β ^ b / boxZ G x' β) := by
  obtain ⟨N', hN''⟩ : ∃ N', N' + 1 = b * (N + 1) := ⟨_, pred_mul_succ hb⟩
  have hN'1 : ((x' a : ℕ+) : ℕ) = N' + 1 := by rw [hN', hN'']
  rw [xvortexDeficit_eq_period (x := x') hβ hz hzq i (-1) hN'1, xvortexDeficit_eq_period (x := x) hβ hz hzq i (-1) hN]
  have hZ : (gZ G a (rest a x) β (N + 1)).re = boxZ G x β := by
    have h1 := boxZ_eq_gZ (G := G) (x := x) a β
    rw [hN] at h1
    rw [← h1, Complex.ofReal_re]
  have hZ' : (gZ G a (rest a x') β (N' + 1)).re = boxZ G x' β := by
    have h1 := boxZ_eq_gZ (G := G) (x := x') a β
    rw [hN'1] at h1
    rw [← h1, Complex.ofReal_re]
  rw [← hZ, ← hZ']
  have key : ∀ y y' : Flat a → Side, y' = y →
      gPeriodDeficit (G := G) (y := y') β hzq i (-1) N'
        ≤ gPeriodDeficit (G := G) (y := y) β hzq i (-1) N ^ b
          * ((gZ G a y β (N + 1)).re ^ b / (gZ G a y' β (N' + 1)).re) := by
    intro y y' h
    subst h
    exact gPeriodDeficit_mul_le hβ hz hzq _ _ hb hN''
  exact key _ _ hrest

/-- **The `i` half, `b`-fold: winding the period along `i` by `b` raises the vortex deficit to the power `b`**, up to
the defect along `i` (through the exchange `xvortexDeficit_swap`). -/
theorem xvortexDeficit_mul_i {β : ℝ} (hβ : 0 ≤ β) (hz : ∀ h, z * h = h * z) (hzq : z ^ q = 1)
    (i : Flat a) (x x' : Axis → Side) (hrest : rest i.val x' = rest i.val x) {N b : ℕ} (hb : 1 ≤ b)
    (hN : ((x i.val : ℕ+) : ℕ) = N + 1) (hN' : ((x' i.val : ℕ+) : ℕ) = b * (N + 1)) :
    xvortexDeficit (q := q) (G := G) (x := x') a β z i (-1)
      ≤ xvortexDeficit (q := q) (G := G) (x := x) a β z i (-1) ^ b * (boxZ G x β ^ b / boxZ G x' β) := by
  rw [xvortexDeficit_swap (x := x') β hzq i, xvortexDeficit_swap (x := x) β hzq i]
  exact xvortexDeficit_mul_a (a := i.val) hβ hz hzq ⟨a, Ne.symm i.property⟩ x x' hrest hb hN hN'

/-! ### Along the sheet -/

/-- **The no-flux trace of the torus**: `Z₀ = q⁻¹ Σ_k Z(z^k)`. -/
def xnoFluxZ (x : Axis → Side) (a : Axis) (β : ℝ) (z : G.El) (i : Flat a) (s : Per (rest a x i)) : ℝ :=
  (q : ℝ)⁻¹ * ∑ k : ZMod q, xtwistZ G x (xsheetTwist a (z ^ k.val) i s) β

lemma xvortexDeficit_eq_noFlux (x : Axis → Side) (β : ℝ) (i : Flat a) (s : Per (rest a x i)) :
    xvortexDeficit (q := q) (G := G) (x := x) a β z i s = 1 - xnoFluxZ (q := q) x a β z i s / boxZ G x β := by
  unfold xvortexDeficit xnoFluxZ
  rw [← Finset.sum_div, mul_div_assoc]

lemma xtwistZ_nonneg (x : Axis → Side) (τ : XSite x × AxPair → G.El) (β : ℝ) : 0 ≤ xtwistZ G x τ β :=
  integral_nonneg fun _ => (Real.exp_pos _).le

/-- With no twist the twisted partition function is the partition function. -/
lemma xtwistZ_one (x : Axis → Side) (β : ℝ) (i : Flat a) (s : Per (rest a x i)) :
    xtwistZ G x (xsheetTwist a (1 : G.El) i s) β = boxZ G x β := by
  have h : xsheetTwist (x := x) a (1 : G.El) i s = fun _ => 1 := by
    funext f
    unfold xsheetTwist
    simp
  rw [h]
  unfold xtwistZ boxZ xbare xtwEnergy xenergy
  simp

lemma xnoFluxZ_pos {β : ℝ} (hβ : 0 ≤ β) (x : Axis → Side) (i : Flat a) (s : Per (rest a x i)) :
    0 < xnoFluxZ (q := q) x a β z i s := by
  unfold xnoFluxZ
  have hq : (0 : ℝ) < (q : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q)))
  refine mul_pos hq ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod q)), ZMod.val_zero, pow_zero, xtwistZ_one]
  exact add_pos_of_pos_of_nonneg (boxZ_pos a hβ x) (Finset.sum_nonneg fun k _ => xtwistZ_nonneg x _ β)

lemma xnoFluxZ_le {β : ℝ} (hβ : 0 ≤ β) (hz : ∀ h, z * h = h * z) (hzq : z ^ q = 1) (x : Axis → Side)
    (i : Flat a) (s : Per (rest a x i)) {N : ℕ} (hN : ((x a : ℕ+) : ℕ) = N + 1) :
    xnoFluxZ (q := q) x a β z i s ≤ boxZ G x β := by
  have h := xvortexDeficit_nonneg (x := x) hβ hz hzq i s hN
  rw [xvortexDeficit_eq_noFlux] at h
  have hZ := boxZ_pos (G := G) a hβ x
  rw [sub_nonneg, div_le_one hZ] at h
  exact h

/-- The algebra of a step along the sheet: with `r = Y/Z ≤ 1`, `Y'/Z' = r^b e^{−D}`, `D = W₀ − W`. -/
lemma sheet_algebra {Z Z' Y Y' : ℝ} (b : ℕ) (hZ : 0 < Z) (hZ' : 0 < Z') (hY : 0 < Y) (hY' : 0 < Y')
    (hYZ : Y ≤ Z) :
    1 - Y' / Z' ≤ b * (1 - Y / Z)
      + max 0 ((b * Real.log Y - Real.log Y') - (b * Real.log Z - Real.log Z')) := by
  set D := (b * Real.log Y - Real.log Y') - (b * Real.log Z - Real.log Z') with hD
  set r := Y / Z with hr
  have hr0 : 0 ≤ r := (div_pos hY hZ).le
  have hr1 : r ≤ 1 := (div_le_one hZ).mpr hYZ
  have hid : Y' / Z' = r ^ b * Real.exp (-D) := by
    have e : -D = (b * Real.log Z - b * Real.log Y) + (Real.log Y' - Real.log Z') := by rw [hD]; ring
    rw [e, Real.exp_add, Real.exp_sub, Real.exp_sub, Real.exp_log hY', Real.exp_log hZ', Real.exp_nat_mul,
      Real.exp_nat_mul, Real.exp_log hZ, Real.exp_log hY, hr, div_pow]
    have hYb : 0 < Y ^ b := pow_pos hY b
    have hZb : 0 < Z ^ b := pow_pos hZ b
    field_simp
  have hbern : 1 - r ^ b ≤ b * (1 - r) := by
    have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ r - 1 by linarith) b
    rw [show 1 + (r - 1) = r by ring] at h
    linarith
  have hrb0 : 0 ≤ r ^ b := pow_nonneg hr0 b
  have hrb1 : r ^ b ≤ 1 := pow_le_one₀ hr0 hr1
  rw [hid]
  rcases le_or_gt D 0 with hD0 | hD0
  · have he : 1 ≤ Real.exp (-D) := Real.one_le_exp (by linarith)
    have : r ^ b ≤ r ^ b * Real.exp (-D) := le_mul_of_one_le_right hrb0 he
    have hm : 0 ≤ max 0 D := le_max_left _ _
    linarith
  · have he : 1 - D ≤ Real.exp (-D) := by linarith [Real.add_one_le_exp (-D)]
    have he1 : Real.exp (-D) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hm : max 0 D = D := max_eq_right hD0.le
    rw [hm]
    nlinarith [mul_le_mul_of_nonneg_left he hrb0]

/-- **A step along the sheet.** For any two tori `x`, `x'` (in use: `x'` is `x` with a period of the sheet wound `b`
times), `Φ(x') ≤ b Φ(x) + max 0 (W₀ − W)`, with `W = b log Z(x) − log Z(x')` the defect of the trace and
`W₀ = b log Z₀(x) − log Z₀(x')` that of the no-flux trace. Exact up to Bernoulli:
`1 − Φ(x') = (1 − Φ(x))^b e^{W − W₀}`. -/
theorem xvortexDeficit_sheet_le {β : ℝ} (hβ : 0 ≤ β) (hz : ∀ h, z * h = h * z) (hzq : z ^ q = 1)
    (i : Flat a) (x x' : Axis → Side) (s : Per (rest a x i)) (s' : Per (rest a x' i)) (b : ℕ) {N : ℕ}
    (hN : ((x a : ℕ+) : ℕ) = N + 1) :
    xvortexDeficit (q := q) (G := G) (x := x') a β z i s'
      ≤ b * xvortexDeficit (q := q) (G := G) (x := x) a β z i s
        + max 0 ((b * Real.log (xnoFluxZ (q := q) x a β z i s) - Real.log (xnoFluxZ (q := q) x' a β z i s'))
          - (b * Real.log (boxZ G x β) - Real.log (boxZ G x' β))) := by
  rw [xvortexDeficit_eq_noFlux, xvortexDeficit_eq_noFlux]
  exact sheet_algebra b (boxZ_pos a hβ x) (boxZ_pos a hβ x') (xnoFluxZ_pos hβ x i s) (xnoFluxZ_pos hβ x' i s')
    (xnoFluxZ_le hβ hz hzq x i s hN)

end Torus

/-! ## 4. The recursion along blocks -/

open BlockRoute in
/-- The loss of the letter at the block `k`: `log(b_k² + 1)/W_k² + d_k/W_{k+1}²`. -/
def blockLoss (B : ℕ → ℕ) (d : ℕ → ℝ) (k : ℕ) : ℝ :=
  Real.log ((B k : ℝ) ^ 2 + 1) / (W B k : ℝ) ^ 2 + d k / (W B (k + 1) : ℝ) ^ 2

lemma blockLoss_nonneg (B : ℕ → ℕ) {d : ℕ → ℝ} (hd : ∀ k, 0 ≤ d k) (k : ℕ) : 0 ≤ blockLoss B d k :=
  add_nonneg (div_nonneg (Real.log_nonneg (by nlinarith [sq_nonneg (B k : ℝ)])) (sq_nonneg _))
    (div_nonneg (hd k) (sq_nonneg _))

open BlockRoute in
/-- **The letter along blocks.** If `φ₀ ≤ e^{−λ₀}` and at each block
`φ_{k+1} ≤ (b_k² φ_k + ε_k)^{b_k²} e^{d_k}`, with the sheet's defect `ε_k ≤ e^{−W_k² λ₀}` and `d_k ≥ 0`, then
`φ_K ≤ exp(−W_K² (λ₀ − Σ_{k<K} loss_k))`: the start's letter on the whole cross-section, `W_K²` times the start's,
less the summed loss of the blocks. -/
theorem block_letter_chain (B : ℕ → ℕ) (hB : ∀ k, 1 ≤ B k) (φ ε d : ℕ → ℝ) (lam0 : ℝ)
    (hφ : ∀ k, 0 ≤ φ k) (hε : ∀ k, 0 ≤ ε k) (hd : ∀ k, 0 ≤ d k)
    (h0 : φ 0 ≤ Real.exp (-lam0)) :
    ∀ K, (∀ k < K, φ (k + 1) ≤ ((B k : ℝ) ^ 2 * φ k + ε k) ^ (B k ^ 2) * Real.exp (d k)) →
      (∀ k < K, ε k ≤ Real.exp (-((W B k : ℝ) ^ 2 * lam0))) →
      φ K ≤ Real.exp (-((W B K : ℝ) ^ 2 * (lam0 - ∑ k ∈ Finset.range K, blockLoss B d k)))
  | 0 => fun _ _ => by simpa [W] using h0
  | K + 1 => fun hstep hεk => by
    have ih := block_letter_chain B hB φ ε d lam0 hφ hε hd h0 K (fun k hk => hstep k (by omega))
      (fun k hk => hεk k (by omega))
    set lamK := lam0 - ∑ k ∈ Finset.range K, blockLoss B d k with hlamK
    have hlam : lamK ≤ lam0 := by
      rw [hlamK]
      linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.range K) => blockLoss_nonneg B hd k]
    have hWpos : (0 : ℝ) < (W B K : ℝ) := by
      have : 0 < W B K := by
        unfold BlockRoute.W
        exact Finset.prod_pos fun j _ => by have := hB j; omega
      exact_mod_cast this
    have hb : (1 : ℝ) ≤ (B K : ℝ) := by exact_mod_cast hB K
    have hE : Real.exp (-((W B K : ℝ) ^ 2 * lam0)) ≤ Real.exp (-((W B K : ℝ) ^ 2 * lamK)) :=
      Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (W B K : ℝ)])
    set E := Real.exp (-((W B K : ℝ) ^ 2 * lamK)) with hEdef
    have hinner : (B K : ℝ) ^ 2 * φ K + ε K ≤ ((B K : ℝ) ^ 2 + 1) * E := by
      have := hεk K (by omega)
      nlinarith [sq_nonneg (B K : ℝ)]
    have hpow : ((B K : ℝ) ^ 2 * φ K + ε K) ^ (B K ^ 2) ≤ (((B K : ℝ) ^ 2 + 1) * E) ^ (B K ^ 2) :=
      pow_le_pow_left₀ (add_nonneg (mul_nonneg (sq_nonneg _) (hφ K)) (hε K)) hinner _
    refine (hstep K (by omega)).trans ((mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le).trans (le_of_eq ?_))
    have hWs : (W B (K + 1) : ℝ) = (W B K : ℝ) * (B K : ℝ) := by rw [BlockRoute.W_succ]; push_cast; ring
    have hp1 : (0 : ℝ) < (B K : ℝ) ^ 2 + 1 := by positivity
    have hX : ((B K : ℝ) ^ 2 + 1) * E = Real.exp (Real.log ((B K : ℝ) ^ 2 + 1) - (W B K : ℝ) ^ 2 * lamK) := by
      rw [Real.exp_sub, Real.exp_log hp1, hEdef, Real.exp_neg, div_eq_mul_inv]
    rw [hX, ← Real.exp_nat_mul, ← Real.exp_add, Finset.sum_range_succ]
    congr 1
    have hb2 : (((B K ^ 2 : ℕ) : ℝ)) = (B K : ℝ) ^ 2 := by push_cast; ring
    have hloss : blockLoss B d K = Real.log ((B K : ℝ) ^ 2 + 1) / (W B K : ℝ) ^ 2
        + d K / ((W B K : ℝ) * (B K : ℝ)) ^ 2 := by
      unfold blockLoss
      rw [hWs]
    rw [hb2, hWs, hloss, hlamK]
    have hB0 : (0 : ℝ) < (B K : ℝ) := by linarith
    field_simp
    ring

/-! ## 5. One block on the torus, and the chain of cubes -/

section Blocks

open YM.Lattice YM.Wilson YM.Slice YangMills.TorusLeaf YangMills.TorusLattice YangMills.TorusTwist
open scoped Matrix.Norms.Frobenius

variable {G : Gauge} {a : Axis} {q : ℕ} [NeZero q] {z : G.El}

/-- The torus with the periods in `S` wound `b` times from the cube of side `c`. -/
def wound (c b : Side) (S : Finset Axis) : Axis → Side := fun d => if d ∈ S then b * c else c

lemma wound_of_mem {c b : Side} {S : Finset Axis} {d : Axis} (h : d ∈ S) :
    ((wound c b S d : ℕ+) : ℕ) = (b : ℕ) * (c : ℕ) := by
  simp [wound, h]

lemma wound_of_not_mem {c b : Side} {S : Finset Axis} {d : Axis} (h : d ∉ S) :
    ((wound c b S d : ℕ+) : ℕ) = (c : ℕ) := by
  simp [wound, h]

lemma rest_wound_insert (c b : Side) {S : Finset Axis} {d : Axis} :
    rest d (wound c b (insert d S)) = rest d (wound c b S) := by
  funext e
  have he : e.val ≠ d := e.property
  simp [rest, wound, Finset.mem_insert, he]

lemma wound_insert_self (c b : Side) {S : Finset Axis} {d : Axis} (hd : d ∉ S) :
    ((wound c b (insert d S) d : ℕ+) : ℕ) = (b : ℕ) * ((wound c b S d : ℕ+) : ℕ) := by
  rw [wound_of_mem (Finset.mem_insert_self d S), wound_of_not_mem hd]

lemma wound_empty (c b : Side) : wound c b ∅ = fun _ => c := by
  funext d
  simp [wound]

lemma wound_univ (c b : Side) : wound c b Finset.univ = fun _ => b * c := by
  funext d
  simp [wound]

/-- **The defect of a step along the sheet**: `max 0 (W₀ − W)` for the tori `x → x'` wound `b` times. -/
def sheetDefect (G : Gauge) (q : ℕ) [NeZero q] (a : Axis) (β : ℝ) (z : G.El) (i : Flat a) (x x' : Axis → Side)
    (b : ℕ) : ℝ :=
  max 0 ((b * Real.log (xnoFluxZ (q := q) x a β z i (-1)) - Real.log (xnoFluxZ (q := q) x' a β z i (-1)))
    - (b * Real.log (boxZ G x β) - Real.log (boxZ G x' β)))

lemma sheetDefect_nonneg (G : Gauge) (q : ℕ) [NeZero q] (a : Axis) (β : ℝ) (z : G.El) (i : Flat a)
    (x x' : Axis → Side) (b : ℕ) : 0 ≤ sheetDefect G q a β z i x x' b := le_max_left _ _

lemma period_succ (x : Axis → Side) (d : Axis) : ((x d : ℕ+) : ℕ) = (x d).natPred + 1 :=
  (PNat.natPred_add_one _).symm

/-- **One block on the torus.** From the cube of side `c` to the cube of side `b c`, winding in turn the two
directions `j`, `k` of the sheet (`xvortexDeficit_sheet_le`) and the two directions `i`, `a` of its cross-section
(`xvortexDeficit_mul_i`, `xvortexDeficit_mul_a`):
`Φ(b c) ≤ (b² Φ(c) + b ε_j + ε_k)^{b²} · Z(v)^{b²} / Z(b c)`, `v` the torus with the sheet wound. -/
theorem xvortexDeficit_block_step {β : ℝ} (hβ : 0 ≤ β) (hz : ∀ h, z * h = h * z) (hzq : z ^ q = 1)
    (i : Flat a) (j k : Axis) (hja : j ≠ a) (hji : j ≠ i.val) (hka : k ≠ a) (hki : k ≠ i.val) (c b : Side) :
    xvortexDeficit (q := q) (G := G) (x := wound c b {a, i.val, k, j}) a β z i (-1)
      ≤ ((b : ℝ) ^ 2 * xvortexDeficit (q := q) (G := G) (x := wound c b ∅) a β z i (-1)
          + ((b : ℝ) * sheetDefect G q a β z i (wound c b ∅) (wound c b {j}) b
            + sheetDefect G q a β z i (wound c b {j}) (wound c b {k, j}) b)) ^ ((b : ℕ) ^ 2)
        * (boxZ G (wound c b {k, j}) β ^ ((b : ℕ) ^ 2) / boxZ G (wound c b {a, i.val, k, j}) β) := by
  have hia : i.val ≠ a := i.property
  have hb1 : 1 ≤ (b : ℕ) := b.pos
  have hbR : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg _
  set x := wound c b ∅ with hx
  set u := wound c b {j} with hu
  set v := wound c b {k, j} with hv
  set w := wound c b {i.val, k, j} with hw
  set x' := wound c b {a, i.val, k, j} with hx'
  -- the sheet
  have hs1 := xvortexDeficit_sheet_le (q := q) hβ hz hzq i x u (-1) (-1) b (period_succ x a)
  have hs2 := xvortexDeficit_sheet_le (q := q) hβ hz hzq i u v (-1) (-1) b (period_succ u a)
  have hΦv : xvortexDeficit (q := q) (G := G) (x := v) a β z i (-1)
      ≤ (b : ℝ) ^ 2 * xvortexDeficit (q := q) (G := G) (x := x) a β z i (-1)
        + ((b : ℝ) * sheetDefect G q a β z i x u b + sheetDefect G q a β z i u v b) := by
    unfold sheetDefect
    nlinarith [mul_le_mul_of_nonneg_left hs1 hbR]
  -- the cross-section: `i`, then `a`
  have hki' : i.val ∉ ({k, j} : Finset Axis) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨Ne.symm hki, Ne.symm hji⟩
  have ha' : a ∉ ({i.val, k, j} : Finset Axis) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨Ne.symm hia, Ne.symm hka, Ne.symm hja⟩
  have hNi := period_succ v i.val
  have hNi' : ((w i.val : ℕ+) : ℕ) = (b : ℕ) * ((v i.val).natPred + 1) := by
    rw [← hNi, hw, hv, wound_insert_self c b hki']
  have hmi := xvortexDeficit_mul_i (q := q) hβ hz hzq i v w (rest_wound_insert c b) hb1 hNi hNi'
  have hNa := period_succ w a
  have hNa' : ((x' a : ℕ+) : ℕ) = (b : ℕ) * ((w a).natPred + 1) := by
    rw [← hNa, hx', hw, wound_insert_self c b ha']
  have hma := xvortexDeficit_mul_a (q := q) hβ hz hzq i w x' (rest_wound_insert c b) hb1 hNa hNa'
  have hZv := boxZ_pos (G := G) a hβ v
  have hZw := boxZ_pos (G := G) a hβ w
  have hZx' := boxZ_pos (G := G) a hβ x'
  have h0v := xvortexDeficit_nonneg (x := v) hβ hz hzq i (-1) (period_succ v a)
  have h0w := xvortexDeficit_nonneg (x := w) hβ hz hzq i (-1) (period_succ w a)
  have hR1 : 0 ≤ boxZ G v β ^ (b : ℕ) / boxZ G w β := div_nonneg (pow_nonneg hZv.le _) hZw.le
  have hR2 : 0 ≤ boxZ G w β ^ (b : ℕ) / boxZ G x' β := div_nonneg (pow_nonneg hZw.le _) hZx'.le
  calc xvortexDeficit (q := q) (G := G) (x := x') a β z i (-1)
      ≤ xvortexDeficit (q := q) (G := G) (x := w) a β z i (-1) ^ (b : ℕ) * (boxZ G w β ^ (b : ℕ) / boxZ G x' β) := hma
    _ ≤ (xvortexDeficit (q := q) (G := G) (x := v) a β z i (-1) ^ (b : ℕ) * (boxZ G v β ^ (b : ℕ) / boxZ G w β))
          ^ (b : ℕ) * (boxZ G w β ^ (b : ℕ) / boxZ G x' β) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0w hmi _) hR2
    _ = xvortexDeficit (q := q) (G := G) (x := v) a β z i (-1) ^ ((b : ℕ) ^ 2)
          * (boxZ G v β ^ ((b : ℕ) ^ 2) / boxZ G x' β) := by
        rw [mul_pow, ← pow_mul, div_pow, ← pow_mul, sq]
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0v hΦv _)
          (div_nonneg (pow_nonneg hZv.le _) hZx'.le)

/-- The four axes, given the time axis `a`, the direction `i` of the cross-section and the two of the sheet. -/
lemma four_eq_univ {a : Axis} (i : Flat a) {j k : Axis} (hja : j ≠ a) (hji : j ≠ i.val) (hka : k ≠ a)
    (hki : k ≠ i.val) (hjk : j ≠ k) : ({a, i.val, k, j} : Finset Axis) = Finset.univ := by
  have hia : i.val ≠ a := i.property
  apply Finset.eq_univ_of_card
  rw [Finset.card_insert_of_notMem (by simp [Ne.symm hia, Ne.symm hka, Ne.symm hja]),
    Finset.card_insert_of_notMem (by simp [Ne.symm hki, Ne.symm hji]),
    Finset.card_insert_of_notMem (by simp [Ne.symm hjk]), Finset.card_singleton]
  rfl

/-- The partition function of the cube with four equal periods is theirs. -/
lemma boxZ_cube (m : Side) (β : ℝ) : boxZ G (fun _ => m) β = partition G m β := by
  have h := boxZ_eq_gZ (G := G) (x := fun _ => m) YM.timeAxis β
  have e : gZ G YM.timeAxis (rest YM.timeAxis (fun _ => m)) β (((fun _ => m : Axis → Side) YM.timeAxis : ℕ+) : ℕ)
      = (partition G m β : ℂ) := periodZ_side (G := G) (n := m) YM.timeAxis β
  rw [e] at h
  exact_mod_cast h

/-- **The chain of cubes.** Cubes of sides `c_k` with `c_{k+1} = b_k c_k`: if the vortex deficit of the first is at
most `e^{−λ₀}` and the defects of the sheet at each block are at most `e^{−W_k² λ₀}`, then at the cube `c_K`
`Φ ≤ exp(−W_K² (λ₀ − Σ_{k<K} loss_k))`, the loss with `d_k = log(Z(v_k)^{b_k²}/Z(c_{k+1}))`. -/
theorem xvortexDeficit_cube_chain {β : ℝ} (hβ : 0 ≤ β) (hz : ∀ h, z * h = h * z) (hzq : z ^ q = 1)
    (i : Flat a) (j k : Axis) (hja : j ≠ a) (hji : j ≠ i.val) (hka : k ≠ a) (hki : k ≠ i.val) (hjk : j ≠ k)
    (c B : ℕ → Side) (hc : ∀ m, c (m + 1) = B m * c m) (lam0 : ℝ)
    (h0 : xvortexDeficit (q := q) (G := G) (x := fun _ => c 0) a β z i (-1) ≤ Real.exp (-lam0))
    (K : ℕ) (hsheet : ∀ m < K, (B m : ℝ) * sheetDefect G q a β z i (wound (c m) (B m) ∅) (wound (c m) (B m) {j}) (B m)
        + sheetDefect G q a β z i (wound (c m) (B m) {j}) (wound (c m) (B m) {k, j}) (B m)
      ≤ Real.exp (-((BlockRoute.W (fun m => (B m : ℕ)) m : ℝ) ^ 2 * lam0))) :
    xvortexDeficit (q := q) (G := G) (x := fun _ => c K) a β z i (-1)
      ≤ Real.exp (-((BlockRoute.W (fun m => (B m : ℕ)) K : ℝ) ^ 2 * (lam0 - ∑ m ∈ Finset.range K,
          blockLoss (fun m => (B m : ℕ))
            (fun m => Real.log (boxZ G (wound (c m) (B m) {k, j}) β ^ ((B m : ℕ) ^ 2) / boxZ G (fun _ => c (m + 1)) β))
            m))) := by
  have hcube : ∀ m, wound (c m) (B m) {a, i.val, k, j} = fun _ => c (m + 1) := by
    intro m
    rw [four_eq_univ i hja hji hka hki hjk, wound_univ, hc]
  set d : ℕ → ℝ := fun m =>
    Real.log (boxZ G (wound (c m) (B m) {k, j}) β ^ ((B m : ℕ) ^ 2) / boxZ G (fun _ => c (m + 1)) β) with hd
  -- the defect of the cross-section is nonnegative: `Z(c_{m+1}) ≤ Z(v)^{b²}`
  have hratio : ∀ m, 1 ≤ boxZ G (wound (c m) (B m) {k, j}) β ^ ((B m : ℕ) ^ 2) / boxZ G (fun _ => c (m + 1)) β := by
    intro m
    have hia : i.val ≠ a := i.property
    have hki' : i.val ∉ ({k, j} : Finset Axis) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨Ne.symm hki, Ne.symm hji⟩
    have ha' : a ∉ ({i.val, k, j} : Finset Axis) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨Ne.symm hia, Ne.symm hka, Ne.symm hja⟩
    have h1 := boxZ_mul_le (G := G) i.val hβ (wound (c m) (B m) {k, j}) (wound (c m) (B m) {i.val, k, j})
      (rest_wound_insert _ _) (B m).pos (wound_insert_self _ _ hki')
    have h2 := boxZ_mul_le (G := G) a hβ (wound (c m) (B m) {i.val, k, j}) (wound (c m) (B m) {a, i.val, k, j})
      (rest_wound_insert _ _) (B m).pos (wound_insert_self _ _ ha')
    rw [hcube m] at h2
    have hZ := boxZ_pos (G := G) a hβ (fun _ => c (m + 1))
    rw [le_div_iff₀ hZ, one_mul, sq, pow_mul]
    exact h2.trans (pow_le_pow_left₀ (boxZ_pos (G := G) a hβ _).le h1 _)
  have hstep : ∀ m, xvortexDeficit (q := q) (G := G) (x := fun _ => c (m + 1)) a β z i (-1)
      ≤ (((B m : ℕ) : ℝ) ^ 2 * xvortexDeficit (q := q) (G := G) (x := fun _ => c m) a β z i (-1)
        + ((B m : ℝ) * sheetDefect G q a β z i (wound (c m) (B m) ∅) (wound (c m) (B m) {j}) (B m)
          + sheetDefect G q a β z i (wound (c m) (B m) {j}) (wound (c m) (B m) {k, j}) (B m))) ^ ((B m : ℕ) ^ 2)
        * Real.exp (d m) := by
    intro m
    have h := xvortexDeficit_block_step (q := q) (G := G) hβ hz hzq i j k hja hji hka hki (c m) (B m)
    rw [hcube m, wound_empty] at h
    rw [hd]
    dsimp only
    rw [Real.exp_log (lt_of_lt_of_le one_pos (hratio m))]
    exact h
  have := block_letter_chain (fun m => (B m : ℕ)) (fun m => (B m).pos)
    (fun m => xvortexDeficit (q := q) (G := G) (x := fun _ => c m) a β z i (-1))
    (fun m => (B m : ℝ) * sheetDefect G q a β z i (wound (c m) (B m) ∅) (wound (c m) (B m) {j}) (B m)
        + sheetDefect G q a β z i (wound (c m) (B m) {j}) (wound (c m) (B m) {k, j}) (B m))
    d lam0
    (fun m => xvortexDeficit_nonneg (x := fun _ => c m) hβ hz hzq i (-1) (period_succ (fun _ : Axis => c m) a))
    (fun m => add_nonneg (mul_nonneg (Nat.cast_nonneg _) (sheetDefect_nonneg _ _ _ _ _ _ _ _ _))
      (sheetDefect_nonneg _ _ _ _ _ _ _ _ _))
    (fun m => Real.log_nonneg (hratio m)) h0 K (fun m _ => hstep m) hsheet
  exact this

/-- **The defect of the cross-section is at most their box defect at the cube**:
`d = log(Z(v)^{b²}/Z(b c)) ≤ b⁴ (log Z(c) − log Z(b c)/b⁴)`, the quantity `TorusFactor.wilson_block_defect` and
`StartExact.own_doubling_le` bound along their blocks (`v` the cube `c` with the sheet `j`, `k` wound). -/
theorem crossDefect_le_box (a : Axis) (j k : Axis) (hjk : j ≠ k) {β : ℝ} (hβ : 0 ≤ β) (c b : Side) :
    Real.log (boxZ G (wound c b {k, j}) β ^ ((b : ℕ) ^ 2) / boxZ G (fun _ => b * c) β)
      ≤ ((b : ℕ) : ℝ) ^ 4 * (Real.log (partition G c β) - Real.log (partition G (b * c) β) / ((b : ℕ) : ℝ) ^ 4) := by
  have hj' : j ∉ (∅ : Finset Axis) := Finset.notMem_empty j
  have hk' : k ∉ ({j} : Finset Axis) := by simp [Ne.symm hjk]
  have h1 := boxZ_mul_le (G := G) j hβ (wound c b ∅) (wound c b {j}) (by
    rw [show ({j} : Finset Axis) = insert j ∅ from rfl]; exact rest_wound_insert _ _) b.pos (by
      rw [show ({j} : Finset Axis) = insert j ∅ from rfl]; exact wound_insert_self _ _ hj')
  have h2 := boxZ_mul_le (G := G) k hβ (wound c b {j}) (wound c b {k, j}) (rest_wound_insert _ _) b.pos
    (wound_insert_self _ _ hk')
  rw [wound_empty] at h1
  have hZc : boxZ G (fun _ => c) β = partition G c β := boxZ_cube c β
  have hZbc : boxZ G (fun _ => b * c) β = partition G (b * c) β := boxZ_cube (b * c) β
  have hpv := boxZ_pos (G := G) a hβ (wound c b {k, j})
  have hpc := boxZ_pos (G := G) a hβ (fun _ => c)
  have hpbc := boxZ_pos (G := G) a hβ (fun _ => b * c)
  have hv : boxZ G (wound c b {k, j}) β ≤ boxZ G (fun _ => c) β ^ ((b : ℕ) ^ 2) := by
    rw [sq, pow_mul]
    exact h2.trans (pow_le_pow_left₀ (boxZ_pos (G := G) a hβ _).le h1 _)
  have hb4 : ((b : ℕ) : ℝ) ^ 4 ≠ 0 := by positivity
  rw [Real.log_div (pow_pos hpv _).ne' hpbc.ne', Real.log_pow, ← hZc, ← hZbc, mul_sub, mul_div_cancel₀ _ hb4]
  have hlog := Real.log_le_log hpv hv
  rw [Real.log_pow] at hlog
  have hb2 : (0 : ℝ) ≤ (((b : ℕ) ^ 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have e : ((b : ℕ) : ℝ) ^ 4 = (((b : ℕ) ^ 2 : ℕ) : ℝ) * (((b : ℕ) ^ 2 : ℕ) : ℝ) := by push_cast; ring
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left hlog hb2]

end Blocks

/-! ### The sheet's defect, twist by twist -/

section SheetTwist

open YM.Lattice YM.Wilson YM.Slice YangMills.TorusLeaf YangMills.TorusLattice YangMills.TorusTwist

variable {G : Gauge} {a : Axis} {q : ℕ} [NeZero q] {z : G.El}

/-- Every twisted partition function of the torus is positive. -/
lemma xtwistZ_pos (x : Axis → Side) (τ : XSite x × AxPair → G.El) (β : ℝ) : 0 < xtwistZ G x τ β := by
  unfold xtwistZ
  have hc : Continuous fun U : XConfig G x => -β * xtwEnergy τ U := by
    unfold xtwEnergy xface
    fun_prop
  exact integral_exp_pos (hc.rexp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

/-- **The defect of one twist along the sheet**, less the trace's: for the twist `z^k`,
`ω_k = (b log Z_k(x) − log Z_k(x')) − (b log Z(x) − log Z(x'))`, so that `Z_k(x')/Z(x') = (Z_k(x)/Z(x))^b e^{−ω_k}`. -/
def twistDefect (G : Gauge) (q : ℕ) [NeZero q] (a : Axis) (β : ℝ) (z : G.El) (i : Flat a) (x x' : Axis → Side)
    (b : ℕ) (k : ZMod q) : ℝ :=
  (b * Real.log (xtwistZ G x (xsheetTwist a (z ^ k.val) i (-1)) β)
      - Real.log (xtwistZ G x' (xsheetTwist a (z ^ k.val) i (-1)) β))
    - (b * Real.log (boxZ G x β) - Real.log (boxZ G x' β))

/-- **The sheet's defect is at most the largest defect of one twist**: if every `ω_k ≤ M` and `M ≥ 0`, then
`sheetDefect ≤ M`. The mean of the `b`-th powers of the twisted ratios is at least the `b`-th power of their mean
(the power mean), so averaging over the twists never costs. -/
theorem sheetDefect_le_of_twist {β : ℝ} (hβ : 0 ≤ β) (i : Flat a) (x x' : Axis → Side) (b : ℕ) {M : ℝ}
    (hM : 0 ≤ M) (h : ∀ k : ZMod q, twistDefect G q a β z i x x' b k ≤ M) :
    sheetDefect G q a β z i x x' b ≤ M := by
  unfold sheetDefect
  refine max_le hM ?_
  set Z := boxZ G x β
  set Z' := boxZ G x' β
  have hZ : 0 < Z := boxZ_pos (G := G) a hβ x
  have hZ' : 0 < Z' := boxZ_pos (G := G) a hβ x'
  set Zk : ZMod q → ℝ := fun k => xtwistZ G x (xsheetTwist a (z ^ k.val) i (-1)) β with hZk
  set Zk' : ZMod q → ℝ := fun k => xtwistZ G x' (xsheetTwist a (z ^ k.val) i (-1)) β with hZk'
  have hpos : ∀ k, 0 < Zk k := fun k => xtwistZ_pos x _ β
  have hpos' : ∀ k, 0 < Zk' k := fun k => xtwistZ_pos x' _ β
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  -- each twist: `Z_k(x') ≥ e^{−M} Z(x') (Z_k(x)/Z(x))^b`
  have hk : ∀ k, Real.exp (-M) * Z' * (Zk k / Z) ^ b ≤ Zk' k := by
    intro k
    have hω := h k
    unfold twistDefect at hω
    have hr : 0 < Zk k / Z := div_pos (hpos k) hZ
    have hl : Real.log (Real.exp (-M) * Z' * (Zk k / Z) ^ b) ≤ Real.log (Zk' k) := by
      rw [Real.log_mul (mul_pos (Real.exp_pos _) hZ').ne' (pow_pos hr b).ne',
        Real.log_mul (Real.exp_pos _).ne' hZ'.ne', Real.log_exp, Real.log_pow, Real.log_div (hpos k).ne' hZ.ne']
      simp only [hZk, hZk'] at hω ⊢
      linarith
    exact (Real.log_le_log_iff (mul_pos (mul_pos (Real.exp_pos _) hZ') (pow_pos hr b)) (hpos' k)).mp hl
  -- the mean over the twists, and the power mean
  have hmean : (∑ k : ZMod q, (q : ℝ)⁻¹ * (Zk k / Z)) ^ b ≤ ∑ k : ZMod q, (q : ℝ)⁻¹ * (Zk k / Z) ^ b :=
    Real.pow_arith_mean_le_arith_mean_pow Finset.univ (fun _ => (q : ℝ)⁻¹) (fun k => Zk k / Z)
      (fun _ _ => (inv_pos.mpr hq).le) (by simp [Finset.card_univ, ZMod.card])
      (fun k _ => (div_pos (hpos k) hZ).le) b
  have hY : xnoFluxZ (q := q) x a β z i (-1) / Z = ∑ k : ZMod q, (q : ℝ)⁻¹ * (Zk k / Z) := by
    unfold xnoFluxZ
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hZk]
    ring
  have hY' : Real.exp (-M) * Z' * (xnoFluxZ (q := q) x a β z i (-1) / Z) ^ b
      ≤ xnoFluxZ (q := q) x' a β z i (-1) := by
    rw [hY]
    calc Real.exp (-M) * Z' * (∑ k : ZMod q, (q : ℝ)⁻¹ * (Zk k / Z)) ^ b
        ≤ Real.exp (-M) * Z' * ∑ k : ZMod q, (q : ℝ)⁻¹ * (Zk k / Z) ^ b :=
          mul_le_mul_of_nonneg_left hmean (by positivity)
      _ = ∑ k : ZMod q, (q : ℝ)⁻¹ * (Real.exp (-M) * Z' * (Zk k / Z) ^ b) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_; ring
      _ ≤ ∑ k : ZMod q, (q : ℝ)⁻¹ * Zk' k :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hk k) (inv_pos.mpr hq).le
      _ = xnoFluxZ (q := q) x' a β z i (-1) := by
          unfold xnoFluxZ; rw [Finset.mul_sum]
  have hYpos := xnoFluxZ_pos (q := q) (z := z) hβ x i (-1)
  have hYpos' := xnoFluxZ_pos (q := q) (z := z) hβ x' i (-1)
  have hrY : 0 < xnoFluxZ (q := q) x a β z i (-1) / Z := div_pos hYpos hZ
  have hl := Real.log_le_log (mul_pos (mul_pos (Real.exp_pos _) hZ') (pow_pos hrY b)) hY'
  rw [Real.log_mul (mul_pos (Real.exp_pos _) hZ').ne' (pow_pos hrY b).ne',
    Real.log_mul (Real.exp_pos _).ne' hZ'.ne', Real.log_exp, Real.log_pow, Real.log_div hYpos.ne' hZ.ne'] at hl
  linarith

end SheetTwist

/-! ## 6. The cube is their torus, and the sheet may sit anywhere -/

section Bridge

open YM.Lattice YM.Wilson YM.Slice YangMills.TorusLeaf YangMills.TorusLattice YangMills.TorusTwist
open scoped Matrix.Norms.Frobenius

variable {G : Gauge} {q : ℕ} [NeZero q] {z : G.El}

/-- **At four equal periods the vortex deficit is theirs**: the torus with periods `n` is their cubic torus, its
kernel theirs (`TorusLeaf.gheat_const`), the twist theirs. -/
theorem xvortexDeficit_cube {β : ℝ} (hβ : 0 ≤ β) (hz : ∀ h, z * h = h * z) (hzq : z ^ q = 1) (n : Side)
    (i : Flat YM.timeAxis) :
    xvortexDeficit (q := q) (G := G) (x := fun _ => n) YM.timeAxis β z i (-1)
      = TomboulisYaffe.vortexDeficit (q := q) (G := G) (n := n) YM.timeAxis β z i (-1) := by
  rw [xvortexDeficit_eq_period hβ hz hzq i (-1) (period_succ (fun _ : Axis => n) YM.timeAxis),
    ← periodDeficit_side β hz hzq i (-1) (period_succ (fun _ : Axis => n) YM.timeAxis)]
  rfl

end Bridge

section Translate

open MeasureTheory YangMills.VortexMerge YangMills.VortexChain YangMills.WilsonAreaLaw YangMills.WilsonDoubling

variable {g : GaugeGroup} {l : ℕ+}

/-- **The sheet may sit anywhere**: their vortex deficit of the cubic torus does not depend on the position `s` of the
sheet, for a scalar centre element (translation invariance of the Wilson law, `Translation`). -/
theorem vortexDeficit_sheet_indep (β : ℝ) {z : g.image} {ω : ℂ} (hz : IsScalar z ω) {q : ℕ} [NeZero q]
    (hωq : ω ^ q = 1) {i : Axis} (hi : i ≠ timeAxis) (s s' : ZMod l.val) :
    TomboulisYaffe.vortexDeficit (G := g.core) (n := l) (q := q) timeAxis β z ⟨i, hi⟩ s
      = TomboulisYaffe.vortexDeficit (G := g.core) (n := l) (q := q) timeAxis β z ⟨i, hi⟩ s' := by
  rw [vortexDeficit_eq_public β hz hωq hi s, vortexDeficit_eq_public β hz hωq hi s']
  have htr := integral_wilsonLaw_shiftConfig β (coreHaar g) ((s' - s).val • YM.Lattice.step i : Site l)
    (fun U => electricObs β ω q (sheet i s 0) 0 U) (continuous_electricObs β ω q _ 0).measurable
  simp only [electricObs_shiftConfig, shiftTwist_sheet] at htr
  have e1 : s + ((s' - s).val • YM.Lattice.step i : Site l) i = s' := by
    simp [YM.Lattice.step]
  have e2 : (0 : ZMod l.val) + ((s' - s).val • YM.Lattice.step i : Site l) timeAxis = 0 := by
    simp [YM.Lattice.step, Ne.symm hi]
  rw [e1, e2] at htr
  rw [htr]

end Translate

/-! ## 7. The door: the chain along the family gives the vortex area law -/

section Door

open YangMills.VortexDecay YM.Lattice YM.Wilson YM.Slice YangMills.TorusLattice YangMills.TorusTwist

variable {g : GaugeGroup}

/-- The two defects of the sheet at the block `m` of a chain of cubes. -/
def blockSheet (G : Gauge) (q : ℕ) [NeZero q] (a : Axis) (β : ℝ) (z : G.El) (i : Flat a) (j k : Axis)
    (c B : ℕ → Side) (m : ℕ) : ℝ :=
  (B m : ℝ) * sheetDefect G q a β z i (wound (c m) (B m) ∅) (wound (c m) (B m) {j}) (B m)
    + sheetDefect G q a β z i (wound (c m) (B m) {j}) (wound (c m) (B m) {k, j}) (B m)

/-- The loss of a chain of cubes over its first `K` blocks: `Σ_{m<K} (log(b_m² + 1)/W_m² + d_m/W_{m+1}²)`,
`d_m = log(Z(v_m)^{b_m²}/Z(c_{m+1}))` the defect of the cross-section (`v_m` the cube `c_m` with the sheet wound). -/
def chainLoss (G : Gauge) (β : ℝ) (j k : Axis) (c B : ℕ → Side) (K : ℕ) : ℝ :=
  ∑ m ∈ Finset.range K, blockLoss (fun m => (B m : ℕ))
    (fun m => Real.log (boxZ G (wound (c m) (B m) {k, j}) β ^ ((B m : ℕ) ^ 2) / boxZ G (fun _ => c (m + 1)) β)) m

lemma cube_side_eq (c B : ℕ → Side) (hc : ∀ m, c (m + 1) = B m * c m) (m : ℕ) :
    ((c m : ℕ+) : ℕ) = BlockRoute.W (fun m => (B m : ℕ)) m * ((c 0 : ℕ+) : ℕ) := by
  induction m with
  | zero => simp [BlockRoute.W]
  | succ m ih => rw [hc m, PNat.mul_coe, ih, BlockRoute.W_succ]; ring

/-- **The inputs of the vortex chain along the family.** A rate `ρ > 0`, and at all large lattices of the order a
chain of cubes `c₀, …, c_K = side, c_{K+1} = 2 · side`, `c_{m+1} = b_m c_m`, with a start `Φ(c₀) ≤ e^{−λ₀}`, the defects
of the sheet at each block at most `e^{−W_m² λ₀}`, and the start's letter above the loss by the tension on the start
cube, `ρ (a c₀)² ≤ λ₀ − loss`. -/
def FamilyVortexBlocks (C : YM.Family g.core) (o : YM.Extraction.Order) (D : CentreData g) : Prop :=
  ∃ ρ : ℝ, 0 < ρ ∧ ∃ j k : Axis, j ≠ D.a ∧ j ≠ D.i.val ∧ k ≠ D.a ∧ k ≠ D.i.val ∧ j ≠ k ∧
    ∀ᶠ x in o.fuse, ∃ (K : ℕ) (c B : ℕ → Side) (lam0 : ℝ),
      (∀ m, c (m + 1) = B m * c m) ∧ c K = C.side x.1 x.2 ∧ B K = 2 ∧
      xvortexDeficit (q := D.q + 1) (G := g.core) (x := fun _ => c 0) D.a (C.beta x.1 x.2) D.z D.i (-1)
        ≤ Real.exp (-lam0) ∧
      (∀ m < K + 1, blockSheet g.core (D.q + 1) D.a (C.beta x.1 x.2) D.z D.i j k c B m
        ≤ Real.exp (-((BlockRoute.W (fun m => (B m : ℕ)) m : ℝ) ^ 2 * lam0))) ∧
      ρ * (C.S.a x.1 * ((c 0 : ℕ+) : ℕ)) ^ 2 ≤ lam0 - chainLoss g.core (C.beta x.1 x.2) j k c B (K + 1)

lemma chainLoss_mono (G : Gauge) (β : ℝ) (hβ : 0 ≤ β) {a : Axis} (i : Flat a) (j k : Axis) (hja : j ≠ a)
    (hji : j ≠ i.val) (hka : k ≠ a) (hki : k ≠ i.val) (hjk : j ≠ k) (c B : ℕ → Side)
    (hc : ∀ m, c (m + 1) = B m * c m) (K : ℕ) :
    chainLoss G β j k c B K ≤ chainLoss G β j k c B (K + 1) := by
  unfold chainLoss
  rw [Finset.sum_range_succ]
  refine le_add_of_nonneg_right (blockLoss_nonneg _ (fun m => ?_) K)
  -- `d_m ≥ 0`: `Z(c_{m+1}) ≤ Z(v_m)^{b_m²}`
  have hia : i.val ≠ a := i.property
  have hki' : i.val ∉ ({k, j} : Finset Axis) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨Ne.symm hki, Ne.symm hji⟩
  have ha' : a ∉ ({i.val, k, j} : Finset Axis) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨Ne.symm hia, Ne.symm hka, Ne.symm hja⟩
  have h1 := boxZ_mul_le (G := G) i.val hβ (wound (c m) (B m) {k, j}) (wound (c m) (B m) {i.val, k, j})
    (rest_wound_insert _ _) (B m).pos (wound_insert_self _ _ hki')
  have h2 := boxZ_mul_le (G := G) a hβ (wound (c m) (B m) {i.val, k, j}) (wound (c m) (B m) {a, i.val, k, j})
    (rest_wound_insert _ _) (B m).pos (wound_insert_self _ _ ha')
  rw [four_eq_univ i hja hji hka hki hjk, wound_univ, ← hc] at h2
  have hZ := boxZ_pos (G := G) a hβ (fun _ => c (m + 1))
  apply Real.log_nonneg
  rw [le_div_iff₀ hZ, one_mul, sq, pow_mul]
  exact h2.trans (pow_le_pow_left₀ (boxZ_pos (G := G) a hβ _).le h1 _)

/-- **The door: the vortex chain along the family gives the vortex area law.** For scalar centre data in the time
axis, `FamilyVortexBlocks` gives `VortexDecay.VortexArea`: at every sheet, on the family's torus and on its double,
`Φ ≤ e^{−ρ L²}`. -/
theorem vortexArea_of_blocks (C : YM.Family g.core) (hm : C.Makes) (o : YM.Extraction.Order) (D : CentreData g)
    (hDa : D.a = timeAxis) {ω : ℂ} (hz : IsScalar D.z ω) (hωq : ω ^ (D.q + 1) = 1)
    (h : FamilyVortexBlocks C o D) : VortexArea C o D := by
  cases D with
  | mk a i q z hc hord =>
  dsimp only at hDa hz hωq h ⊢
  subst hDa
  obtain ⟨ρ, hρ, j, k, hja, hji, hka, hki, hjk, hev⟩ := h
  refine ⟨ρ, 1, hρ, one_pos, ?_⟩
  filter_upwards [hev] with x hx
  obtain ⟨K, c, B, lam0, hcs, hcK, hBK, h0, hsh, hloss⟩ := hx
  have hβ : 0 ≤ C.beta x.1 x.2 := TimeDefectRoute.beta_nonneg hm x.1 x.2
  set β := C.beta x.1 x.2 with hβdef
  set W := BlockRoute.W (fun m => (B m : ℕ)) with hW
  set ℓ := C.S.a x.1 * ((c 0 : ℕ+) : ℕ) with hℓ
  have hℓ0 : 0 ≤ ρ * ℓ ^ 2 := mul_nonneg hρ.le (sq_nonneg _)
  have hmono := chainLoss_mono g.core β hβ i j k hja hji hka hki hjk c B hcs K
  -- the chain at the torus and at its double
  have hchain : ∀ K', K' ≤ K + 1 →
      xvortexDeficit (q := q + 1) (G := g.core) (x := fun _ => c K') timeAxis β z i (-1)
        ≤ Real.exp (-((W K' : ℝ) ^ 2 * (lam0 - chainLoss g.core β j k c B K'))) := by
    intro K' hK'
    have hsh' : ∀ m < K', (B m : ℝ) * sheetDefect g.core (q + 1) timeAxis β z i (wound (c m) (B m) ∅)
          (wound (c m) (B m) {j}) (B m)
        + sheetDefect g.core (q + 1) timeAxis β z i (wound (c m) (B m) {j}) (wound (c m) (B m) {k, j}) (B m)
        ≤ Real.exp (-((W m : ℝ) ^ 2 * lam0)) := fun m hm' => hsh m (by omega)
    exact xvortexDeficit_cube_chain (q := q + 1) (G := g.core) hβ hc hord i j k hja hji hka hki hjk c B hcs lam0
      h0 K' hsh'
  have hPhys : physSide C x = (W K : ℝ) * ℓ := by
    unfold physSide
    rw [← hcK, cube_side_eq c B hcs K, hℓ]
    push_cast
    ring
  -- the bound on the cube `c K'`, in the tension of the family's side
  have hbound : ∀ K' (hK' : K' ≤ K + 1), K ≤ K' →
      xvortexDeficit (q := q + 1) (G := g.core) (x := fun _ => c K') timeAxis β z i (-1)
        ≤ Real.exp (-(ρ * physSide C x ^ 2)) := by
    intro K' hK' hKK'
    refine (hchain K' hK').trans (Real.exp_le_exp.mpr ?_)
    have hL : chainLoss g.core β j k c B K' ≤ chainLoss g.core β j k c B (K + 1) := by
      rcases Nat.lt_or_ge K' (K + 1) with hlt | hge
      · have : K' = K := by omega
        subst this
        exact hmono
      · have : K' = K + 1 := by omega
        rw [this]
    have hWle : (W K : ℝ) ≤ (W K' : ℝ) := by
      have hWm : W K ≤ W K' := by
        rcases Nat.lt_or_ge K' (K + 1) with hlt | hge
        · have : K' = K := by omega
          rw [this]
        · have : K' = K + 1 := by omega
          rw [this, hW, BlockRoute.W_succ]
          exact Nat.le_mul_of_pos_right _ (B K).pos
      exact_mod_cast hWm
    have hW0 : (0 : ℝ) ≤ (W K : ℝ) := Nat.cast_nonneg _
    have hlet : ρ * ℓ ^ 2 ≤ lam0 - chainLoss g.core β j k c B K' := by
      unfold chainLoss at hL hloss ⊢
      linarith
    rw [hPhys]
    have h1 : (W K : ℝ) ^ 2 ≤ (W K' : ℝ) ^ 2 := pow_le_pow_left₀ hW0 hWle 2
    have h2 : (W K' : ℝ) ^ 2 * (ρ * ℓ ^ 2) ≤ (W K' : ℝ) ^ 2 * (lam0 - chainLoss g.core β j k c B K') :=
      mul_le_mul_of_nonneg_left hlet (sq_nonneg _)
    unfold chainLoss at h2
    nlinarith [mul_le_mul_of_nonneg_right h1 hℓ0]
  -- their vortex deficit at every sheet is the cube's at `−1`
  have hthem : ∀ (n : Side) (K' : ℕ), n = c K' → K' ≤ K + 1 → K ≤ K' → ∀ s : Per n,
      phiAt (⟨timeAxis, i, q, z, hc, hord⟩ : CentreData g) n β s ≤ 1 * Real.exp (-(ρ * physSide C x ^ 2)) := by
    intro n K' hn hK' hKK' s
    subst hn
    unfold phiAt
    dsimp only
    rw [deficit_eq_vortexDeficit, one_mul,
      vortexDeficit_sheet_indep (l := c K') β hz hωq (i := i.val) i.property s (-1),
      ← xvortexDeficit_cube hβ hc hord (c K') i]
    exact hbound K' hK' hKK'
  intro s₁ s₂
  refine ⟨hthem _ K hcK.symm (by omega) le_rfl s₁, hthem _ (K + 1) ?_ le_rfl (by omega) s₂⟩
  rw [hcs K, hBK, hcK]

/-- **The vortex chain along the family gives the area law of every Wilson rectangle**
(`WilsonAreaLaw.familyWilsonArea_of_vortexArea`). -/
theorem familyWilsonArea_of_blocks (C : YM.Family g.core) (hm : C.Makes) (o : YM.Extraction.Order)
    (D : CentreData g) (hDa : D.a = timeAxis) {ω : ℂ} (hz : IsScalar D.z ω)
    (hωχ : ω = FluxSectors.chi (D.q + 1) 1) (hq : 1 ≤ D.q) (h : FamilyVortexBlocks C o D) :
    WilsonAreaLaw.FamilyWilsonArea C o D.i.val :=
  WilsonAreaLaw.familyWilsonArea_of_vortexArea C o D hDa hz hωχ hq
    (vortexArea_of_blocks C hm o D hDa hz (KanazawaTheorem2.pow_q_of_chi hωχ) h)

end Door

end YangMills.VortexBlock
