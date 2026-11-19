import YMGap.FluxTelescope

/-!
# The flux sectors along all three directions: the action of `(ZMod q)³` (2026-11-18)

Tom, 2026-11-18: "Yes, write them". `FluxSplit` (§ "What it does not do") splits the start by the electric flux along
one direction `i` and leaves the no-flux sector holding the flux along the other two: "the split by all three needs
the action of `(ZMod q)³`, not written". The lab `scratch_start_lab/` found that this is where the start fails on the
exact tori: at strong flux degeneracy the weight of the flux sector along `i` is carried by the flux along `j`, `k`
(for `ℤ₂` on the slice `1 × 1 × 1`, `Z_e/λ^L = t^L (1 + t^L)²`, `t = tanh β`, whose margin tends to `−log 4`), while the
flux along `i` alone has the margin `−L log t > 0` at every `β`.

## What is here

**1. On any positive kernel.** `Commutes ρ ρ'`, two commuting actions of `ZMod q`. **`sector_invariant`**: the
kernel of a sector of one twist, `T P_e`, is a symmetry of the other, so the sectors iterate. `Triple ρ₀ ρ₁ ρ₂ T`:
three commuting twists, symmetries of a continuous positive kernel. `jointKernel e = T P⁰_{e₀} P¹_{e₁} P²_{e₂}`, the
kernel of the joint sector `e ∈ (ZMod q)³`, and `joint N e` its trace at the period `N + 1`.

* **`Triple.nn_joint`**: the kernel of every joint sector is positive (`FluxCost.sector_nn` three times); so
  **`joint_nonneg`** (every joint sector is a nonnegative real) and **`joint_mul_le`** (each squares, and gains the
  power `b` when the period is wound `b` times; `VortexBlock.closed_replicate_mul_le`).
* **`marginal`**: `Σ_{e₁, e₂} Z_{(e₀, e₁, e₂)} = Z_{e₀}`, the sector of the first twist alone (`FluxSectors.flux`);
  **`sum_joint`**: `Σ_e Z_e = Z`; **`excited_eq`**: the excited sectors of the first twist are the joint sectors with
  `e₀ ≠ 0`, any flux along the other two.

**2. The time chain by sectors.** `per B N₀ k + 1 = W_k (N₀ + 1)`, the periods along their blocks.
**`time_sectors_le`**: with `θ` bounding every joint sector of the start with flux along the first twist against the
rate of the period `K` (`FluxTelescope.rate`),

`(Σ_{e₀≠0} Z_{e₀}(W_K P₀)) / Z(W_K P₀) ≤ (q − 1) q² · θ^{W_K}`.

So the start of the time chain is a **maximum** over the `(q − 1) q²` joint sectors, not their sum
(`FluxTelescope.sectors_le_card`): the factor `(1 + t^L)²` of the `ℤ₂` slice becomes the count `4`, outside the power.

**3. On their cross-sections.** The centre twists on three sheets of the cross-section `y` commute
(**`gcentreTwists_commutes`**: their fields are central) and are symmetries of their kernel (`TorusTwist.gheat_sheet`):
**`gtriple`**. `gjoint`, the joint flux sectors of the slice `y` at the time period `N + 1`; **`gjoint_nonneg`**,
**`gjoint_mul_le`**, **`sum_gjoint`** (they add up to `gZ`); **`gPeriodDeficit_eq_joint`**: the vortex deficit of the
torus with periods `y` and `N + 1` is the share of the joint sectors with flux along `i`;
**`gPeriodDeficit_sectors_le`**: the time chain by sectors on their kernel.

## What it means

The vortex deficit is a sum over `(q − 1) q²` flux sectors, each of which squares on its own when the period doubles.
The induction's start in time asks only that each of them, at the start period, be below the vacuum of the chain; the
degeneracy that stops the start on the exact tori (the flux along `j`, `k`, nearly free on a thin slice) enters as a
fixed count `q²` instead of a power. With the flux along `i` alone, the `ℤ₂` slice has the letter `tanh β` at every
coupling.

## What is not here

* **The door.** The time chain bounds the deficit at long time periods on a fixed slice. The family's tori are
  cubes, and the door `FluxTelescope.vortexArea_of_areaStart` takes the area chain, which also winds `i`. Along `i`
  the exchange `xvortexDeficit_swap` moves the cut, and the joint sectors of the new cut (flux along `a`, `j`, `k`)
  are not those of the old, so `sectors_le` does not apply. The area door uses the whole flux weight; a joint form of
  it is not written.
* **The start.** Nothing here bounds a sector; that every joint sector with flux along `i` is below the vacuum at
  the family's coupling is open.
* The three directions are not required to be distinct; the meaning needs them to be the three directions of the
  slice.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.JointFlux

open MeasureTheory Filter Function
open YM YM.TimeKernel YM.Analysis
open YangMills.FluxSectors YangMills.SliceGaussLaw YangMills.FluxCost YangMills.VortexSquare
open scoped Topology BigOperators ComplexOrder

/-! ## 1. Commuting twists and their joint sectors -/

section Defs

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] {μ : Measure X} {q : ℕ} [NeZero q]

/-- Two actions of `ZMod q` commute. -/
def Commutes (ρ ρ' : Twists μ q) : Prop := ∀ (j k : ZMod q) (x : X), ρ.act j (ρ'.act k x) = ρ'.act k (ρ.act j x)

variable (ρ₀ ρ₁ ρ₂ : Twists μ q) (T : K X)

/-- **Three commuting twists, symmetries of a continuous positive kernel.** -/
structure Triple : Prop where
  inv₀ : Invariant ρ₀ T
  inv₁ : Invariant ρ₁ T
  inv₂ : Invariant ρ₂ T
  c₀₁ : Commutes ρ₀ ρ₁
  c₀₂ : Commutes ρ₀ ρ₂
  c₁₂ : Commutes ρ₁ ρ₂
  nn : NNKernel T
  cont : Continuous (uncurry T)

/-- The kernel of the sector `e₀` of the first twist and `e₁` of the second, `T P⁰_{e₀} P¹_{e₁}`. -/
def kernel₂ (e₀ e₁ : ZMod q) : K X := sector ρ₁ (sector ρ₀ T e₀) e₁

/-- **The kernel of the joint sector** `e = (e₀, e₁, e₂)`: `T P⁰_{e₀} P¹_{e₁} P²_{e₂}`. -/
def jointKernel (e : ZMod q × ZMod q × ZMod q) : K X := sector ρ₂ (kernel₂ ρ₀ ρ₁ T e.1 e.2.1) e.2.2

/-- **The joint flux sector** at the period `N + 1`: the trace over the states with flux `e₀`, `e₁`, `e₂` along the
three twists. -/
def joint (N : ℕ) (e : ZMod q × ZMod q × ZMod q) : ℝ :=
  (closed μ (List.replicate (N + 1) (jointKernel ρ₀ ρ₁ ρ₂ T e))).re

/-- The joint sectors with flux along the first twist. -/
def S₁ (q : ℕ) [NeZero q] : Finset (ZMod q × ZMod q × ZMod q) :=
  (Finset.univ.erase (0 : ZMod q)) ×ˢ (Finset.univ : Finset (ZMod q × ZMod q))

/-- The period index of the block `k`: `per B N₀ k + 1 = W_k (N₀ + 1)`. -/
def per (B : ℕ → ℕ) (N₀ k : ℕ) : ℕ := BlockRoute.W B k * (N₀ + 1) - 1

end Defs

lemma card_S₁ (q : ℕ) [NeZero q] : (S₁ q).card = (q - 1) * (q * q) := by
  rw [S₁, Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Finset.card_univ,
    Fintype.card_prod, ZMod.card]

lemma per_zero (B : ℕ → ℕ) (N₀ : ℕ) : per B N₀ 0 = N₀ := by simp [per]

lemma per_succ (B : ℕ → ℕ) (hB : ∀ k, 1 ≤ B k) (N₀ k : ℕ) : per B N₀ (k + 1) + 1 = B k * (per B N₀ k + 1) := by
  have h1 := FluxTelescope.W_pos' hB k
  have h2 := FluxTelescope.W_pos' hB (k + 1)
  unfold per
  rw [Nat.sub_add_cancel (Nat.succ_le_of_lt (Nat.mul_pos h2 (Nat.succ_pos N₀))),
    Nat.sub_add_cancel (Nat.succ_le_of_lt (Nat.mul_pos h1 (Nat.succ_pos N₀))), BlockRoute.W_succ]
  ring

section Kernel

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X] [CompactSpace X]
  [SecondCountableTopology X] {μ : Measure X} [IsFiniteMeasure μ] {q : ℕ} [NeZero q]

/-- **A sector of one twist is a symmetry of a commuting twist.** -/
theorem sector_invariant {ρ ρ' : Twists μ q} {T : K X} (hc : Commutes ρ ρ') (h' : Invariant ρ' T) (e : ZMod q) :
    Invariant ρ' (sector ρ T e) := by
  intro k x y
  unfold sector
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hc j k y, h' k x (ρ.act j y)]

variable {ρ₀ ρ₁ ρ₂ : Twists μ q} {T : K X}

lemma Triple.inv_s₀ (h : Triple ρ₀ ρ₁ ρ₂ T) (e₀ : ZMod q) : Invariant ρ₁ (sector ρ₀ T e₀) :=
  sector_invariant h.c₀₁ h.inv₁ e₀

lemma Triple.inv_k₂ (h : Triple ρ₀ ρ₁ ρ₂ T) (e₀ e₁ : ZMod q) : Invariant ρ₂ (kernel₂ ρ₀ ρ₁ T e₀ e₁) :=
  sector_invariant h.c₁₂ (sector_invariant h.c₀₂ h.inv₂ e₀) e₁

lemma Triple.nn_s₀ (h : Triple ρ₀ ρ₁ ρ₂ T) (e₀ : ZMod q) : NNKernel (sector ρ₀ T e₀) := sector_nn h.inv₀ h.nn e₀

lemma Triple.nn_k₂ (h : Triple ρ₀ ρ₁ ρ₂ T) (e₀ e₁ : ZMod q) : NNKernel (kernel₂ ρ₀ ρ₁ T e₀ e₁) :=
  sector_nn (h.inv_s₀ e₀) (h.nn_s₀ e₀) e₁

/-- **The kernel of every joint sector is positive.** -/
lemma Triple.nn_joint (h : Triple ρ₀ ρ₁ ρ₂ T) (e : ZMod q × ZMod q × ZMod q) :
    NNKernel (jointKernel ρ₀ ρ₁ ρ₂ T e) :=
  sector_nn (h.inv_k₂ e.1 e.2.1) (h.nn_k₂ e.1 e.2.1) e.2.2

lemma Triple.cont_s₀ (h : Triple ρ₀ ρ₁ ρ₂ T) (e₀ : ZMod q) : Continuous (uncurry (sector ρ₀ T e₀)) :=
  sector_cont h.cont e₀

lemma Triple.cont_k₂ (h : Triple ρ₀ ρ₁ ρ₂ T) (e₀ e₁ : ZMod q) : Continuous (uncurry (kernel₂ ρ₀ ρ₁ T e₀ e₁)) :=
  sector_cont (h.cont_s₀ e₀) e₁

lemma Triple.cont_joint (h : Triple ρ₀ ρ₁ ρ₂ T) (e : ZMod q × ZMod q × ZMod q) :
    Continuous (uncurry (jointKernel ρ₀ ρ₁ ρ₂ T e)) :=
  sector_cont (h.cont_k₂ e.1 e.2.1) e.2.2

/-- **Every joint sector is a nonnegative real.** -/
theorem joint_nonneg (h : Triple ρ₀ ρ₁ ρ₂ T) (N : ℕ) (e : ZMod q × ZMod q × ZMod q) :
    0 ≤ joint ρ₀ ρ₁ ρ₂ T N e :=
  closed_replicate_nonneg μ _ (h.nn_joint e) (h.cont_joint e) (Nat.succ_pos N)

/-- **Each joint sector gains the power `b`** when the period is wound `b` times: `Z_e(b P) ≤ Z_e(P)^b`. -/
theorem joint_mul_le (h : Triple ρ₀ ρ₁ ρ₂ T) {N N' b : ℕ} (hb : 1 ≤ b) (hN' : N' + 1 = b * (N + 1))
    (e : ZMod q × ZMod q × ZMod q) : joint ρ₀ ρ₁ ρ₂ T N' e ≤ joint ρ₀ ρ₁ ρ₂ T N e ^ b := by
  unfold joint
  rw [hN']
  exact VortexBlock.closed_replicate_mul_le μ _ (h.nn_joint e) (h.cont_joint e) (Nat.succ_pos N) hb

/-- The sectors of a twist add up to the trace, in real parts. -/
lemma sum_sector_re {S : K X} {ρ : Twists μ q} (hS : Invariant ρ S) (hc : Continuous (uncurry S)) (N : ℕ) :
    ∑ e, (closed μ (List.replicate (N + 1) (sector ρ S e))).re = (closed μ (List.replicate (N + 1) S)).re := by
  simp_rw [closed_sector hS hc N]
  rw [closed_eq_sum_flux (ρ := ρ) N, Complex.re_sum]

/-- **The marginal of the joint sectors is the sector of the first twist**: `Σ_{e₁, e₂} Z_{(e₀, e₁, e₂)} = Z_{e₀}`. -/
theorem marginal (h : Triple ρ₀ ρ₁ ρ₂ T) (N : ℕ) (e₀ : ZMod q) :
    ∑ e₁, ∑ e₂, joint ρ₀ ρ₁ ρ₂ T N (e₀, e₁, e₂) = (flux ρ₀ T N e₀).re := by
  have h2 : ∀ e₁, ∑ e₂, joint ρ₀ ρ₁ ρ₂ T N (e₀, e₁, e₂)
      = (closed μ (List.replicate (N + 1) (kernel₂ ρ₀ ρ₁ T e₀ e₁))).re :=
    fun e₁ => sum_sector_re (h.inv_k₂ e₀ e₁) (h.cont_k₂ e₀ e₁) N
  rw [Finset.sum_congr rfl fun e₁ _ => h2 e₁]
  exact (sum_sector_re (h.inv_s₀ e₀) (h.cont_s₀ e₀) N).trans (by rw [closed_sector h.inv₀ h.cont N e₀])

/-- **The joint sectors add up to the trace.** -/
theorem sum_joint (h : Triple ρ₀ ρ₁ ρ₂ T) (N : ℕ) :
    ∑ e, joint ρ₀ ρ₁ ρ₂ T N e = (closed μ (List.replicate (N + 1) T)).re := by
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_congr rfl fun e₀ _ => marginal h N e₀, ← Complex.re_sum, ← closed_eq_sum_flux (ρ := ρ₀) N]

/-- **The states with flux along the first twist are the joint sectors with `e₀ ≠ 0`**, any flux along the others. -/
theorem excited_eq (h : Triple ρ₀ ρ₁ ρ₂ T) (N : ℕ) :
    excited ρ₀ T N = ∑ e ∈ S₁ q, joint ρ₀ ρ₁ ρ₂ T N e := by
  rw [S₁, Finset.sum_product]
  unfold excited
  refine Finset.sum_congr rfl fun e₀ _ => ?_
  rw [← marginal h N e₀]
  exact (Fintype.sum_prod_type (fun p : ZMod q × ZMod q => joint ρ₀ ρ₁ ρ₂ T N (e₀, p))).symm

/-- **The time chain by sectors.** Along the periods `W_k P₀` of their blocks, if every joint sector of the start with
flux along the first twist is at most `θ` times the rate of the period `K`, then the excited share at `W_K P₀` is at
most `(q − 1) q² θ^{W_K}`. -/
theorem time_sectors_le (h : Triple ρ₀ ρ₁ ρ₂ T) (B : ℕ → ℕ) (hB : ∀ k, 1 ≤ B k) (N₀ K : ℕ)
    (hZ : 0 < (closed μ (List.replicate (per B N₀ K + 1) T)).re) {θ : ℝ}
    (h0 : ∀ e ∈ S₁ q, joint ρ₀ ρ₁ ρ₂ T N₀ e
      ≤ θ * FluxTelescope.rate B (fun m => (closed μ (List.replicate (per B N₀ m + 1) T)).re) K) :
    excited ρ₀ T (per B N₀ K) / (closed μ (List.replicate (per B N₀ K + 1) T)).re
      ≤ ((q - 1) * (q * q) : ℕ) * θ ^ BlockRoute.W B K := by
  rw [excited_eq h, ← card_S₁ q]
  refine FluxTelescope.sectors_le_card (E := B)
    (Z := fun m => (closed μ (List.replicate (per B N₀ m + 1) T)).re) (S₁ q)
    (fun e m => joint ρ₀ ρ₁ ρ₂ T (per B N₀ m) e) (fun e m => joint_nonneg h _ e)
    (fun e m => joint_mul_le h (hB m) (per_succ B hB N₀ m) e) hB hZ ?_
  intro e he
  rw [per_zero]
  exact h0 e he

end Kernel

/-! ## 2. On their cross-sections -/

section Torus

open YM.Lattice YM.Wilson YM.Slice YangMills.TorusLeaf YangMills.TorusLattice YangMills.TorusTwist
open scoped Matrix.Norms.Frobenius

variable {G : Gauge} {a : Axis} {y : Flat a → Side} {q : ℕ} [NeZero q] {z : G.El}

/-- **The centre twists on two sheets commute**: their fields are central. -/
theorem gcentreTwists_commutes (hz : ∀ h, z * h = h * z) (hzq : z ^ q = 1) (i j : Flat a) (si : Per (y i))
    (sj : Per (y j)) : Commutes (gcentreTwists a hzq i si) (gcentreTwists a hzq j sj) := by
  intro m n X
  rw [gcentreTwists_act, gcentreTwists_act, gcentreTwists_act, gcentreTwists_act]
  funext p
  simp only [Pi.mul_apply]
  rw [← mul_assoc, ← mul_assoc, gsheetField_central (pow_central hz m.val) i si p]

/-- **Three sheets of the slice `y`, with their centre twists, are a triple on their kernel.** -/
theorem gtriple {β : ℝ} (hβ : 0 ≤ β) (hz : ∀ h, z * h = h * z) (hzq : z ^ q = 1) (i j k : Flat a)
    (si : Per (y i)) (sj : Per (y j)) (sk : Per (y k)) :
    Triple (gcentreTwists a hzq i si) (gcentreTwists a hzq j sj) (gcentreTwists a hzq k sk) (gheat a β) where
  inv₀ m X Y := by
    rw [gcentreTwists_act, gcentreTwists_act]
    exact gheat_sheet (pow_central hz m.val) i si β X Y
  inv₁ m X Y := by
    rw [gcentreTwists_act, gcentreTwists_act]
    exact gheat_sheet (pow_central hz m.val) j sj β X Y
  inv₂ m X Y := by
    rw [gcentreTwists_act, gcentreTwists_act]
    exact gheat_sheet (pow_central hz m.val) k sk β X Y
  c₀₁ := gcentreTwists_commutes hz hzq i j si sj
  c₀₂ := gcentreTwists_commutes hz hzq i k si sk
  c₁₂ := gcentreTwists_commutes hz hzq j k sj sk
  nn := gstep_positive a hβ
  cont := gheat_cont a β

/-- **The joint flux sectors of the slice `y`** at the time period `N + 1`: the trace over the states with flux
`e = (eᵢ, eⱼ, e_k)` along the three sheets. -/
def gjoint (β : ℝ) (hzq : z ^ q = 1) (i j k : Flat a) (si : Per (y i)) (sj : Per (y j)) (sk : Per (y k)) (N : ℕ)
    (e : ZMod q × ZMod q × ZMod q) : ℝ :=
  joint (gcentreTwists a hzq i si) (gcentreTwists a hzq j sj) (gcentreTwists a hzq k sk) (gheat a β) N e

theorem gjoint_nonneg {β : ℝ} (hβ : 0 ≤ β) (hz : ∀ h, z * h = h * z) (hzq : z ^ q = 1) (i j k : Flat a)
    (si : Per (y i)) (sj : Per (y j)) (sk : Per (y k)) (N : ℕ) (e : ZMod q × ZMod q × ZMod q) :
    0 ≤ gjoint (G := G) β hzq i j k si sj sk N e := by
  letI : @BorelSpace (GLeaf G a y) (MetricSpace.toPseudoMetricSpace (α := GLeaf G a y)).toUniformSpace.toTopologicalSpace (inferInstance : MeasurableSpace _) := borelGLeaf _
  letI : @SecondCountableTopology (GLeaf G a y) (MetricSpace.toPseudoMetricSpace (α := GLeaf G a y)).toUniformSpace.toTopologicalSpace := secondGLeaf _
  letI : @CompactSpace (GLeaf G a y) (MetricSpace.toPseudoMetricSpace (α := GLeaf G a y)).toUniformSpace.toTopologicalSpace := (inferInstance : CompactSpace (GLeaf G a y))
  exact joint_nonneg (gtriple hβ hz hzq i j k si sj sk) N e

theorem gjoint_mul_le {β : ℝ} (hβ : 0 ≤ β) (hz : ∀ h, z * h = h * z) (hzq : z ^ q = 1) (i j k : Flat a)
    (si : Per (y i)) (sj : Per (y j)) (sk : Per (y k)) {N N' b : ℕ} (hb : 1 ≤ b) (hN' : N' + 1 = b * (N + 1))
    (e : ZMod q × ZMod q × ZMod q) :
    gjoint (G := G) β hzq i j k si sj sk N' e ≤ gjoint (G := G) β hzq i j k si sj sk N e ^ b := by
  letI : @BorelSpace (GLeaf G a y) (MetricSpace.toPseudoMetricSpace (α := GLeaf G a y)).toUniformSpace.toTopologicalSpace (inferInstance : MeasurableSpace _) := borelGLeaf _
  letI : @SecondCountableTopology (GLeaf G a y) (MetricSpace.toPseudoMetricSpace (α := GLeaf G a y)).toUniformSpace.toTopologicalSpace := secondGLeaf _
  letI : @CompactSpace (GLeaf G a y) (MetricSpace.toPseudoMetricSpace (α := GLeaf G a y)).toUniformSpace.toTopologicalSpace := (inferInstance : CompactSpace (GLeaf G a y))
  exact joint_mul_le (gtriple hβ hz hzq i j k si sj sk) hb hN' e

/-- **The joint sectors of the slice add up to its trace**: `Σ_e Z_e(y; N + 1) = Z(y; N + 1)`. -/
theorem sum_gjoint {β : ℝ} (hβ : 0 ≤ β) (hz : ∀ h, z * h = h * z) (hzq : z ^ q = 1) (i j k : Flat a)
    (si : Per (y i)) (sj : Per (y j)) (sk : Per (y k)) (N : ℕ) :
    ∑ e, gjoint (G := G) β hzq i j k si sj sk N e = (gZ G a y β (N + 1)).re := by
  letI : @BorelSpace (GLeaf G a y) (MetricSpace.toPseudoMetricSpace (α := GLeaf G a y)).toUniformSpace.toTopologicalSpace (inferInstance : MeasurableSpace _) := borelGLeaf _
  letI : @SecondCountableTopology (GLeaf G a y) (MetricSpace.toPseudoMetricSpace (α := GLeaf G a y)).toUniformSpace.toTopologicalSpace := secondGLeaf _
  letI : @CompactSpace (GLeaf G a y) (MetricSpace.toPseudoMetricSpace (α := GLeaf G a y)).toUniformSpace.toTopologicalSpace := (inferInstance : CompactSpace (GLeaf G a y))
  exact sum_joint (gtriple hβ hz hzq i j k si sj sk) N

/-- **The vortex deficit is the share of the joint sectors with flux along `i`**:
`Φ(y; N + 1) = Σ_{eᵢ≠0} Z_e(y; N + 1) / Z(y; N + 1)`, any flux along `j`, `k`. -/
theorem gPeriodDeficit_eq_joint {β : ℝ} (hβ : 0 ≤ β) (hz : ∀ h, z * h = h * z) (hzq : z ^ q = 1) (i j k : Flat a)
    (si : Per (y i)) (sj : Per (y j)) (sk : Per (y k)) (N : ℕ) :
    gPeriodDeficit (G := G) β hzq i si N
      = (∑ e ∈ S₁ q, gjoint (G := G) β hzq i j k si sj sk N e) / (gZ G a y β (N + 1)).re := by
  letI : @BorelSpace (GLeaf G a y) (MetricSpace.toPseudoMetricSpace (α := GLeaf G a y)).toUniformSpace.toTopologicalSpace (inferInstance : MeasurableSpace _) := borelGLeaf _
  letI : @SecondCountableTopology (GLeaf G a y) (MetricSpace.toPseudoMetricSpace (α := GLeaf G a y)).toUniformSpace.toTopologicalSpace := secondGLeaf _
  letI : @CompactSpace (GLeaf G a y) (MetricSpace.toPseudoMetricSpace (α := GLeaf G a y)).toUniformSpace.toTopologicalSpace := (inferInstance : CompactSpace (GLeaf G a y))
  have he := excited_eq (gtriple hβ hz hzq i j k si sj sk) N
  unfold excited at he
  unfold gPeriodDeficit gjoint
  exact congrArg (fun t => t / (gZ G a y β (N + 1)).re) he

/-- **The time chain by sectors on their kernel.** Along the periods `W_k P₀` of their blocks, if every joint sector
of the slice with flux along `i` at the start period `P₀ = N₀ + 1` is at most `θ` times the rate of the period
`W_K P₀`, then `Φ(y; W_K P₀) ≤ (q − 1) q² θ^{W_K}`. -/
theorem gPeriodDeficit_sectors_le {β : ℝ} (hβ : 0 ≤ β) (hz : ∀ h, z * h = h * z) (hzq : z ^ q = 1)
    (i j k : Flat a) (si : Per (y i)) (sj : Per (y j)) (sk : Per (y k)) (B : ℕ → ℕ) (hB : ∀ m, 1 ≤ B m)
    (N₀ K : ℕ) {θ : ℝ}
    (h0 : ∀ e ∈ S₁ q, gjoint (G := G) β hzq i j k si sj sk N₀ e
      ≤ θ * FluxTelescope.rate B (fun m => (gZ G a y β (per B N₀ m + 1)).re) K) :
    gPeriodDeficit (G := G) β hzq i si (per B N₀ K) ≤ ((q - 1) * (q * q) : ℕ) * θ ^ BlockRoute.W B K := by
  letI : @BorelSpace (GLeaf G a y) (MetricSpace.toPseudoMetricSpace (α := GLeaf G a y)).toUniformSpace.toTopologicalSpace (inferInstance : MeasurableSpace _) := borelGLeaf _
  letI : @SecondCountableTopology (GLeaf G a y) (MetricSpace.toPseudoMetricSpace (α := GLeaf G a y)).toUniformSpace.toTopologicalSpace := secondGLeaf _
  letI : @CompactSpace (GLeaf G a y) (MetricSpace.toPseudoMetricSpace (α := GLeaf G a y)).toUniformSpace.toTopologicalSpace := (inferInstance : CompactSpace (GLeaf G a y))
  have hZ : 0 < (gZ G a y β (per B N₀ K + 1)).re := gZ_pos a β hβ (Nat.succ_pos _)
  exact time_sectors_le (gtriple hβ hz hzq i j k si sj sk) B hB N₀ K hZ h0

end Torus

end YangMills.JointFlux
