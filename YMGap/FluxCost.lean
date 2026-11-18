import YMGap.BoxDoor
import YMGap.TomboulisYaffe
import YMGap.TorusExtension
import YMGap.StiffnessDoor

/-!
# The start pays for the flux: the doubling defect bounds the vortex deficit from below (2026-11-18)

Tom, 2026-11-18: "you should solve some new math to prove this"; "Start inequality".

`FluxSplit.lean` (another session) splits the start's defect along 't Hooft's flux sectors from above:
`D ≤ D₀ + Φ/(1 − Φ)`, `D₀` the defect of the sector with no electric flux and `Φ` the mean vortex deficit. So the
vortex half is sufficient, with the no-flux half. This file proves that it is **necessary**: the defect bounds
the vortex deficit from below, on every cubic torus, at every coupling `β ≥ 0`, with no hypothesis.

## The inequality

For a positive kernel `T`, an action `κ` of `ZMod q` by symmetries of `T`, and the sectors
`Z_e(N) = Tr(P_e T^N)`, `P_e = (1/q) Σ_k χ(−k e) κᵏ`:

* each sector is the cyclic integral of its own kernel `T_e(x, y) = (1/q) Σ_k χ(−k e) T(x, κᵏ y)`
  (**`closed_sector`**), which is continuous and positive (`sector_cont`, **`sector_nn`**); so each sector is
  nonnegative and squares, `Z_e(2N) ≤ Z_e(N)²`, by the doubling of a positive kernel
  (`SliceGaussLaw.closed_replicate_double_le`);
* if every twisted trace `Z(κᵏ)` at the period `N` is a nonnegative real, the sector with no flux is the largest,
  `Z_e(N) ≤ Z₀(N)`, and

  **`Z(2N) = Σ_e Z_e(2N) ≤ Σ_e Z_e(N)² ≤ Z₀(N) · Σ_e Z_e(N) = Z₀(N) · Z(N)`** (**`double_le_noFlux`**).

The identity `closed_sector` rests on one change of variables (**`closedF_twisted`**): a cycle of kernels each
followed by a twist `κ^{s_i}` is the twisted trace with the twist `κ^{Σ s_i}` once, the twists moved onto the last
kernel by the offsets `−Σ_{j<i} s_j` and the symmetry `T(κx, κy) = T(x, y)`.

## On their lattice

The twist is the centre twist of `FluxSectors` on a sheet (a central `z` with `z^q = 1`, a direction `i`, a plane
`xᵢ = s`), a symmetry of their kernel (`heat_sheet`); at the period of the cubic torus the twisted traces are the
twisted partition functions of the whole torus (`twistZ_eq_twTrace`), which are positive. So, with
`Z₀(n) = (1/q) Σ_k Z_twisted(z^k)` the trace over the states with no electric flux along `i`:

* **`periodZ_double_le`**: `Z(n; 2n) ≤ Z₀(n) · Z(n)`, `Z(n; 2n)` the torus of spatial side `n` and time period
  `2n`;
* **`timeDefect_ge`**: `2 log Z(n) − log Z(n; 2n) ≥ log Z(n) − log Z₀(n) = −log(1 − Φ(n))`;
* **`doublingDefect_ge_time`**: through the four-period extension (`TorusExtension.torus_positivity`, the box defect
  is at least eight times the time defect), `log Z(n) − log Z(2n)/16 ≥ ½ (2 log Z(n) − log Z(n; 2n))`, hence
  `≥ ½ (log Z(n) − log Z₀(n))`;
* **`vortexDeficit_le`**: `Φ(n) ≤ 2 · (log Z(n) − log Z(2n)/16)`, with `Φ = TomboulisYaffe.vortexDeficit`,
  `1 − (1/q) Σ_k Z_twisted(z^k)/Z`.

## Along the family

* `FamilyVortexStart`: at the start cubes of `BoxDoor.FamilyOwnStart`, for every central element of finite order
  and every sheet, the vortex deficit is at most `c e^{−Δ n₀ a}`.
* **`familyVortexStart_of_ownStart : FamilyOwnStart → FamilyVortexStart`**.

## What it means

The start of line A cannot be proved without the decay of the vortex free energies: any proof of
`FamilyOwnStart` proves that a centre twist through the start cube costs at most `c e^{−Δ L}`, `L` the physical size
of the cube. That is the 't Hooft–Tomboulis–Yaffe criterion of confinement, at bounded physical size. With
`FluxSplit`'s upper bound the start is, up to constants and the doubled cube, the conjunction of the two halves:
confinement of the centre flux and the defect of the sector with no flux. A torus whose flux sectors are degenerate
(`Z₀ = Z/q`: the deconfined side, or a small cube at weak coupling) has defect at least `½ log q`; on the exact `ℤ₂`
tori (a different gauge group, so a comparison and not a case of the theorem) the time defect on the deconfined side
sits at `log 4` (`scratch_small_torus/RESULTS.md`), consistent with `log 2` for each of the two flux directions.

## What is not here

* The decay itself: neither half of the start is proved. This is a necessary condition, not a door.
* The equivalence as a theorem: `FluxSplit`'s upper bound is in another session's module and is not imported.
* All flux directions at once (the action of `(ZMod q)³`); one direction is enough for the necessity.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.FluxCost

open MeasureTheory Filter Function
open YM YM.TimeKernel YM.Analysis
open YangMills.FluxSectors YangMills.SliceGaussLaw
open scoped Topology BigOperators ComplexOrder

/-! ### Twists that are symmetries of the kernel -/

section Kernel

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X] [CompactSpace X]
  [SecondCountableTopology X] {μ : Measure X} [IsFiniteMeasure μ] {q : ℕ} [NeZero q]
  (ρ : Twists μ q) (T : K X)

/-- **The twists are symmetries of the kernel**: `T(κᵏx, κᵏy) = T(x, y)`. -/
def Invariant : Prop := ∀ (k : ZMod q) (x y : X), T (ρ.act k x) (ρ.act k y) = T x y

variable {ρ T}

/-- A symmetry moves a twist from one argument to the other: `T(κᵃx, κᵇy) = T(x, κ^{b−a}y)`. -/
lemma Invariant.shift (h : Invariant ρ T) (a b : ZMod q) (x y : X) :
    T (ρ.act a x) (ρ.act b y) = T x (ρ.act (b - a) y) := by
  have e := h (-a) (ρ.act a x) (ρ.act b y)
  rw [ρ.act_neg_act, ← ρ.act_add, neg_add_eq_sub] at e
  exact e.symm

/-- The offsets that carry the twists of a cycle onto its last kernel: `−Σ_{j<i} s_j`. -/
def offset {N : ℕ} (s : Fin (N + 1) → ZMod q) (i : Fin (N + 1)) : ZMod q :=
  -∑ j, if j.val < i.val then s j else 0

lemma offset_zero {N : ℕ} (s : Fin (N + 1) → ZMod q) : offset s 0 = 0 := by
  simp [offset]

lemma offset_succ {N : ℕ} (s : Fin (N + 1) → ZMod q) (j : Fin N) :
    offset s j.succ = offset s j.castSucc - s j.castSucc := by
  unfold offset
  have h : ∀ l : Fin (N + 1), (if l.val < j.succ.val then s l else 0)
      = (if l.val < j.castSucc.val then s l else 0) + (if l = j.castSucc then s l else 0) := by
    intro l
    by_cases h1 : l = j.castSucc
    · subst h1
      simp
    · have h2 : l.val ≠ j.val := fun h => h1 (Fin.ext h)
      rw [if_neg h1, add_zero]
      simp only [Fin.val_succ, Fin.val_castSucc]
      by_cases h3 : l.val < j.val
      · rw [if_pos h3, if_pos (by omega)]
      · rw [if_neg h3, if_neg (by omega)]
  rw [Finset.sum_congr rfl fun l _ => h l, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true]
  ring

lemma offset_last {N : ℕ} (s : Fin (N + 1) → ZMod q) :
    s (Fin.last N) - offset s (Fin.last N) = ∑ i, s i := by
  unfold offset
  rw [sub_neg_eq_add, Fin.sum_univ_castSucc (f := fun j => if j.val < (Fin.last N).val then s j else 0),
    Fin.sum_univ_castSucc (f := s)]
  simp only [Fin.val_castSucc, Fin.val_last, Fin.is_lt, if_true, lt_irrefl, if_false, add_zero]
  ring

/-- **The twists of a cycle add up.** A cycle of `N + 1` kernels, the `i`-th followed by the twist `κ^{s_i}`, is the
twisted trace with the twist `κ^{Σ s_i}` inserted once. -/
theorem closedF_twisted (h : Invariant ρ T) {N : ℕ} (s : Fin (N + 1) → ZMod q) :
    closedF μ (fun i => tw T (ρ.act (s i))) = twTrace μ T (ρ.act (∑ i, s i)) N := by
  rw [closedF_change μ _ (fun i => ρ.equiv (offset s i)) (fun i => ρ.preserves _)]
  unfold twTrace
  congr 1
  funext i x y
  induction i using Fin.lastCases with
  | last =>
    simp only [Twists.equiv_apply, tw, finRotate_last, Fin.snoc_last, offset_zero, ρ.act_zero]
    rw [h.shift, offset_last]
  | cast j =>
    have hr : finRotate (N + 1) j.castSucc = j.succ := by
      ext
      rw [coe_finRotate_of_ne_last (Fin.castSucc_ne_last j)]
      simp
    simp only [Twists.equiv_apply, tw, hr, Fin.snoc_castSucc]
    rw [← ρ.act_add, offset_succ, add_sub_cancel, h]

/-- A sum over the tuples of a function of their sum: `Σ_s F(Σ_i s_i) = q^N Σ_r F(r)`. -/
lemma sum_tuple_sum {N : ℕ} (F : ZMod q → ℂ) :
    ∑ s : Fin (N + 1) → ZMod q, F (∑ i, s i) = (q : ℂ) ^ N * ∑ r, F r := by
  rw [← (Fin.consEquiv fun _ : Fin (N + 1) => ZMod q).sum_comp]
  simp only [Fin.consEquiv_apply, Fin.sum_cons]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  have h : ∀ t : Fin N → ZMod q, ∑ a : ZMod q, F (a + ∑ i, t i) = ∑ r, F r := fun t =>
    Equiv.sum_comp (Equiv.addRight (∑ i, t i)) F
  simp_rw [h, Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- The character of a sum is the product of the characters. -/
lemma chi_sum {ι : Type*} (S : Finset ι) (f : ι → ZMod q) : chi q (∑ i ∈ S, f i) = ∏ i ∈ S, chi q (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

variable (ρ T)

/-- **The kernel of the sector `e`**: `T_e(x, y) = (1/q) Σ_k χ(−k e) T(x, κᵏy)`, the kernel of `T P_e`. -/
def sector (e : ZMod q) : K X := fun x y => ∑ k : ZMod q, ((q : ℂ)⁻¹ * chi q (-(k * e))) * T x (ρ.act k y)

variable {ρ T}

lemma tw_cont (hT : Continuous (uncurry T)) (k : ZMod q) : Continuous (uncurry (tw T (ρ.act k))) :=
  hT.comp (continuous_fst.prodMk ((ρ.cont k).comp continuous_snd))

/-- The kernel of a sector is continuous. -/
lemma sector_cont (hT : Continuous (uncurry T)) (e : ZMod q) : Continuous (uncurry (sector ρ T e)) := by
  change Continuous (fun p : X × X => ∑ k : ZMod q, ((q : ℂ)⁻¹ * chi q (-(k * e))) * T p.1 (ρ.act k p.2))
  exact continuous_finsetSum _ fun k _ => continuous_const.mul (tw_cont (ρ := ρ) hT k)

/-- **The sector is the cyclic integral of its own kernel**: `Tr((T P_e)^{N+1}) = Z_e`. -/
theorem closed_sector (h : Invariant ρ T) (hT : Continuous (uncurry T)) (N : ℕ) (e : ZMod q) :
    closed μ (List.replicate (N + 1) (sector ρ T e)) = flux ρ T N e := by
  set c : ZMod q → ℂ := fun k => (q : ℂ)⁻¹ * chi q (-(k * e)) with hc
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  rw [closed_replicate]
  unfold closedF
  have hexp : ∀ p : Fin (N + 1) → X, cycle (fun _ => sector ρ T e) p
      = ∑ s : Fin (N + 1) → ZMod q, (∏ i, c (s i)) * cycle (fun i => tw T (ρ.act (s i))) p := by
    intro p
    unfold cycle sector
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.prod_mul_distrib]
    rfl
  simp_rw [hexp]
  rw [integral_finsetSum _ (fun s _ => ((cont_cycle _ fun i => tw_cont (ρ := ρ) hT (s i)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)).const_mul _)]
  simp_rw [integral_const_mul]
  have hA : ∀ s : Fin (N + 1) → ZMod q,
      ∫ p, cycle (fun i => tw T (ρ.act (s i))) p ∂(Measure.pi fun _ : Fin (N + 1) => μ)
        = twTrace μ T (ρ.act (∑ i, s i)) N := fun s => closedF_twisted h s
  simp_rw [hA]
  have hP : ∀ s : Fin (N + 1) → ZMod q,
      ∏ i, c (s i) = (q : ℂ)⁻¹ ^ (N + 1) * chi q (-((∑ i, s i) * e)) := by
    intro s
    simp only [hc]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    rw [Finset.sum_mul, ← Finset.sum_neg_distrib, chi_sum]
  simp_rw [hP, mul_assoc]
  rw [← Finset.mul_sum, sum_tuple_sum (fun r => chi q (-(r * e)) * twTrace μ T (ρ.act r) N)]
  have hpow : (q : ℂ)⁻¹ ^ (N + 1) * (q : ℂ) ^ N = (q : ℂ)⁻¹ := by
    rw [pow_succ, inv_pow]
    field_simp
  rw [← mul_assoc, hpow]
  rfl

/-- **The kernel of a sector is positive**, for a positive kernel with the twists as symmetries. -/
theorem sector_nn (h : Invariant ρ T) (hN : NNKernel T) (e : ZMod q) : NNKernel (sector ρ T e) := by
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  apply NNKernel.criterion
  · intro x y
    unfold sector
    rw [star_sum]
    have hk : ∀ k : ZMod q, star (((q : ℂ)⁻¹ * chi q (-(k * e))) * T y (ρ.act k x))
        = ((q : ℂ)⁻¹ * chi q (-((-k) * e))) * T x (ρ.act (-k) y) := by
      intro k
      have hs := h.shift k 0 x y
      rw [ρ.act_zero, zero_sub] at hs
      have h1 : star ((q : ℂ)⁻¹) = (q : ℂ)⁻¹ := by simp
      rw [star_mul, star_mul, hN.swaps, chi_star, hs, h1]
      have hc : chi q (-(-(k * e))) = chi q (-((-k) * e)) := by
        congr 1
        ring
      rw [hc]
      ring
    simp_rw [hk]
    exact Equiv.sum_comp (Equiv.neg (ZMod q))
      (fun k => ((q : ℂ)⁻¹ * chi q (-(k * e))) * T x (ρ.act k y))
  · intro m x c
    have H := hN.positivity (fun p : Fin m × ZMod q => ρ.act p.2 (x p.1))
      (fun p => c p.1 * chi q (-(p.2 * e)))
    have key : ∑ p : Fin m × ZMod q, ∑ p' : Fin m × ZMod q,
        star (c p.1 * chi q (-(p.2 * e))) * T (ρ.act p.2 (x p.1)) (ρ.act p'.2 (x p'.1))
          * (c p'.1 * chi q (-(p'.2 * e)))
        = ((q : ℂ) * q) * ∑ i, ∑ j, star (c i) * sector ρ T e (x i) (x j) * c j := by
      simp_rw [Fintype.sum_prod_type]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hkl : ∀ k l : ZMod q, star (c i * chi q (-(k * e))) * T (ρ.act k (x i)) (ρ.act l (x j))
            * (c j * chi q (-(l * e)))
          = star (c i) * c j * (chi q (-((l - k) * e)) * T (x i) (ρ.act (l - k) (x j))) := by
        intro k l
        rw [h.shift, star_mul, chi_star, neg_neg]
        have hc : chi q (k * e) * chi q (-(l * e)) = chi q (-((l - k) * e)) := by
          rw [← AddChar.map_add_eq_mul]
          congr 1
          ring
        rw [← hc]
        ring
      simp_rw [hkl]
      have hk : ∀ k : ZMod q, ∑ l, star (c i) * c j * (chi q (-((l - k) * e)) * T (x i) (ρ.act (l - k) (x j)))
          = star (c i) * c j * ∑ r, chi q (-(r * e)) * T (x i) (ρ.act r (x j)) := by
        intro k
        rw [← Finset.mul_sum]
        congr 1
        exact Equiv.sum_comp (Equiv.subRight k) (fun r => chi q (-(r * e)) * T (x i) (ρ.act r (x j)))
      simp_rw [hk]
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      have hs : sector ρ T e (x i) (x j) = (q : ℂ)⁻¹ * ∑ r, chi q (-(r * e)) * T (x i) (ρ.act r (x j)) := by
        unfold sector
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ => by ring
      rw [hs]
      field_simp
    rw [key] at H
    have hS : ∑ i, ∑ j, star (c i) * sector ρ T e (x i) (x j) * c j
        = (((q : ℝ) * q)⁻¹ : ℝ) * (((q : ℂ) * q) * ∑ i, ∑ j, star (c i) * sector ρ T e (x i) (x j) * c j) := by
      push_cast
      field_simp
    rw [hS]
    exact mul_nonneg (Complex.zero_le_real.mpr (by positivity)) H

/-- The sectors add up to the trace. -/
lemma closed_eq_sum_flux (N : ℕ) : closed μ (List.replicate (N + 1) T) = ∑ e, flux ρ T N e := by
  rw [sum_flux, ← twTrace_id]
  congr 1
  funext x
  exact (ρ.act_zero x).symm

/-- **Doubling the period costs at least the flux.** For a positive kernel with the twists as symmetries, if every
twisted trace at the period `N + 1` is a nonnegative real, then `Z(2(N + 1)) ≤ Z₀(N + 1) · Z(N + 1)`, `Z₀` the
sector with no flux. -/
theorem double_le_noFlux (h : Invariant ρ T) (hN : NNKernel T) (hT : Continuous (uncurry T)) (N : ℕ)
    (r : ZMod q → ℝ) (hr : ∀ k, twTrace μ T (ρ.act k) N = (r k : ℂ)) (hr0 : ∀ k, 0 ≤ r k) :
    (closed μ (List.replicate (2 * (N + 1)) T)).re
      ≤ ((q : ℝ)⁻¹ * ∑ k, r k) * (closed μ (List.replicate (N + 1) T)).re := by
  have hNp : 0 < N + 1 := Nat.succ_pos N
  -- the sectors at the period `N + 1`
  set x : ZMod q → ℝ := fun e => (flux ρ T N e).re with hx
  have hsec : ∀ e, closed μ (List.replicate (N + 1) (sector ρ T e)) = flux ρ T N e :=
    fun e => closed_sector h hT N e
  have hx0 : ∀ e, 0 ≤ x e := by
    intro e
    rw [hx]
    simp only
    rw [← hsec e]
    exact closed_replicate_nonneg μ _ (sector_nn h hN e) (sector_cont hT e) hNp
  have hre : ∀ e, (flux ρ T N e).re = (q : ℝ)⁻¹ * ∑ k, r k * (chi q (-(k * e))).re := by
    intro e
    unfold flux
    simp_rw [hr]
    rw [show ((q : ℂ)⁻¹) = (((q : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul, Complex.re_sum]
    refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
    rw [mul_comm, Complex.re_ofReal_mul]
  have hxle : ∀ e, x e ≤ x 0 := by
    intro e
    simp only [hx, hre]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (by positivity)
    have h1 : (chi q (-(k * e))).re ≤ 1 := (Complex.re_le_norm _).trans_eq (norm_chi _)
    have h2 : (chi q (-(k * (0 : ZMod q)))).re = 1 := by simp
    rw [h2, mul_one]
    exact mul_le_of_le_one_right (hr0 k) h1
  -- each sector squares
  have hsq : ∀ e, (flux ρ T (2 * N + 1) e).re ≤ x e ^ 2 := by
    intro e
    have h1 := closed_replicate_double_le μ _ (sector_nn h hN e) (sector_cont hT e) hNp
    rw [hsec e, show 2 * (N + 1) = 2 * N + 1 + 1 by ring, closed_sector h hT (2 * N + 1) e] at h1
    exact h1
  have htwo : 2 * (N + 1) = 2 * N + 1 + 1 := by ring
  rw [htwo, closed_eq_sum_flux (ρ := ρ), closed_eq_sum_flux (ρ := ρ), Complex.re_sum, Complex.re_sum]
  calc ∑ e, (flux ρ T (2 * N + 1) e).re ≤ ∑ e, x e ^ 2 := Finset.sum_le_sum fun e _ => hsq e
    _ ≤ ∑ e, x 0 * x e := Finset.sum_le_sum fun e _ => by
        rw [sq]; exact mul_le_mul_of_nonneg_right (hxle e) (hx0 e)
    _ = (flux ρ T N 0).re * ∑ e, (flux ρ T N e).re := by rw [← Finset.mul_sum]
    _ = ((q : ℝ)⁻¹ * ∑ k, r k) * ∑ e, (flux ρ T N e).re := by
        rw [hre 0]
        simp

end Kernel

/-! ### On their lattice -/

section Wilson

open YM.Lattice YM.Wilson YM.Slice
open YangMills.TomboulisYaffe
open scoped Matrix.Norms.Frobenius

variable {G : Gauge} {n : Side} {q : ℕ} [NeZero q]

/-- **The trace over the states with no electric flux along `i`**: `Z₀(n) = (1/q) Σ_k Z_twisted(z^k)`, the twisted
partition functions of the cubic torus with the centre twist on the sheet `xᵢ = s`. -/
def noFluxZ (β : ℝ) (z : G.El) (i : Flat YM.timeAxis) (s : Per n) : ℝ :=
  (q : ℝ)⁻¹ * ∑ k : ZMod q, twistZ (G := G) (n := n) (sheetTwist YM.timeAxis (z ^ k.val) i s) β

lemma twistZ_pos (τ : Face (Per n) → G.El) (β : ℝ) : 0 < twistZ (G := G) (n := n) τ β := by
  unfold twistZ
  have hc : Continuous fun U : Config G n => Real.exp (-β * twEnergy τ U) :=
    Real.continuous_exp.comp (continuous_const.mul (twEnergy_cont _))
  refine (integral_pos_iff_support_of_nonneg (fun _ => (Real.exp_pos _).le)
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mpr ?_
  simp only [Function.support, ne_eq, (Real.exp_pos _).ne', not_false_eq_true, Set.setOf_true]
  simp

lemma noFluxZ_pos (β : ℝ) (z : G.El) (i : Flat YM.timeAxis) (s : Per n) :
    0 < noFluxZ (q := q) (G := G) (n := n) β z i s := by
  unfold noFluxZ
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  exact mul_pos (inv_pos.mpr hq) (Finset.sum_pos (fun k _ => twistZ_pos _ β) Finset.univ_nonempty)

/-- The mean vortex deficit is one minus the no-flux trace over the trace. -/
lemma vortexDeficit_eq (β : ℝ) (z : G.El) (i : Flat YM.timeAxis) (s : Per n) :
    vortexDeficit (q := q) (G := G) (n := n) YM.timeAxis β z i s
      = 1 - noFluxZ (q := q) (G := G) (n := n) β z i s / partition G n β := by
  unfold vortexDeficit noFluxZ vortex
  rw [mul_div_assoc, Finset.sum_div]

/-- **Doubling the time period of the cubic torus costs at least the flux**: `Z(n; 2n) ≤ Z₀(n) · Z(n)`. -/
theorem periodZ_double_le {β : ℝ} (hβ : 0 ≤ β) {z : G.El} (hz : ∀ h, z * h = h * z) (hzq : z ^ q = 1)
    (i : Flat YM.timeAxis) (s : Per n) :
    (periodZ (G := G) (n := n) YM.timeAxis β (2 * (n : ℕ))).re
      ≤ noFluxZ (q := q) (G := G) (n := n) β z i s * partition G n β := by
  letI : @BorelSpace (Leaf G YM.timeAxis n) (MetricSpace.toPseudoMetricSpace (α := Leaf G YM.timeAxis n)).toUniformSpace.toTopologicalSpace (inferInstance : MeasurableSpace _) := instBorelSpaceLeaf _
  letI : @SecondCountableTopology (Leaf G YM.timeAxis n) (MetricSpace.toPseudoMetricSpace (α := Leaf G YM.timeAxis n)).toUniformSpace.toTopologicalSpace := instSecondCountableTopologyLeaf _
  letI : @CompactSpace (Leaf G YM.timeAxis n) (MetricSpace.toPseudoMetricSpace (α := Leaf G YM.timeAxis n)).toUniformSpace.toTopologicalSpace := (inferInstance : CompactSpace (Leaf G YM.timeAxis n))
  obtain ⟨N, hN⟩ : ∃ N, (n : ℕ) = N + 1 := ⟨(n : ℕ) - 1, by have := n.pos; omega⟩
  set ρ := centreTwists YM.timeAxis hzq i s with hρ
  have hinv : Invariant ρ (heat YM.timeAxis β) := by
    intro k X Y
    rw [hρ, centreTwists_act, centreTwists_act]
    exact heat_sheet (pow_central hz k.val) i s β X Y
  set r : ZMod q → ℝ := fun k => twistZ (G := G) (n := n) (sheetTwist YM.timeAxis (z ^ k.val) i s) β with hrdef
  have hr : ∀ k, twTrace (trans n G YM.timeAxis) (heat YM.timeAxis β) (ρ.act k) N = (r k : ℂ) :=
    fun k => (twistZ_eq_twTrace YM.timeAxis β hz hzq i s k hN).symm
  have hle := double_le_noFlux hinv (step_positive YM.timeAxis hβ) (heat_cont YM.timeAxis β) N r hr
    (fun k => (twistZ_pos _ β).le)
  have hZ : (closed (trans n G YM.timeAxis) (List.replicate (N + 1) (heat YM.timeAxis β))).re = partition G n β := by
    have h1 := periodZ_side (G := G) (n := n) YM.timeAxis β
    rw [periodZ, hN] at h1
    rw [h1, Complex.ofReal_re]
  have hP : periodZ (G := G) (n := n) YM.timeAxis β (2 * (n : ℕ))
      = closed (trans n G YM.timeAxis) (List.replicate (2 * (N + 1)) (heat YM.timeAxis β)) := by
    rw [hN]
    rfl
  rw [hP]
  calc _ ≤ _ := hle
    _ = noFluxZ (q := q) (G := G) (n := n) β z i s * partition G n β := by rw [hZ]; rfl

/-- **The time defect of the cubic torus is at least the log of the flux**:
`2 log Z(n) − log Z(n; 2n) ≥ log Z(n) − log Z₀(n)`. -/
theorem timeDefect_ge {β : ℝ} (hβ : 0 ≤ β) {z : G.El} (hz : ∀ h, z * h = h * z) (hzq : z ^ q = 1)
    (i : Flat YM.timeAxis) (s : Per n) :
    Real.log (partition G n β) - Real.log (noFluxZ (q := q) (G := G) (n := n) β z i s)
      ≤ 2 * Real.log (partition G n β) - Real.log (periodZ (G := G) (n := n) YM.timeAxis β (2 * (n : ℕ))).re := by
  have h1 := periodZ_double_le (q := q) hβ hz hzq i s
  have h2 : 0 < (periodZ (G := G) (n := n) YM.timeAxis β (2 * (n : ℕ))).re :=
    SliceDoubling.periodZ_pos YM.timeAxis β hβ (by have := n.pos; omega)
  have h3 := Real.log_le_log h2 h1
  rw [Real.log_mul (noFluxZ_pos β z i s).ne' (partition_pos (G := G) (n := n) β).ne'] at h3
  linarith

end Wilson

/-! ### The box defect and the vortex deficit -/

section Box

open YM.Lattice YM.Wilson YM.Slice
open YangMills.TomboulisYaffe YangMills.TraceDoublingFour YangMills.TorusExtension

variable {q : ℕ} [NeZero q]

/-- **The box defect is at least half the time defect**: `log Z(n) − log Z(2n)/16 ≥ ½ (2 log Z(n) − log Z(n; 2n))`,
through the four-period extension of their partition functions. -/
theorem doublingDefect_ge_time (g : GaugeGroup) (n : Side) {β : ℝ} (hβ : 0 ≤ β) :
    (2 * Real.log (partition g.core n β)
        - Real.log (periodZ (G := g.core) (n := n) YM.timeAxis β (2 * (n : ℕ))).re) / 2
      ≤ StiffnessDoor.doublingDefect g n β := by
  set L := torusL g.core β with hL
  set x : Fin 4 → ℕ := fun _ => (n : ℕ) with hx
  have hpos := torus_positivity g.core β hβ
  -- the three spatial directions
  have hR : (0 : Fin 4) ∉ Finset.univ.erase (0 : Fin 4) := Finset.notMem_erase 0 _
  have e := B_insert_first L hR x
  rw [Finset.insert_erase (Finset.mem_univ 0)] at e
  have hcard : (Finset.univ.erase (0 : Fin 4)).card = 3 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fin]
  rw [hcard] at e
  have hB := B_nonneg hpos (Finset.univ.erase (0 : Fin 4)) (Function.update x 0 (2 * x 0))
  -- the values of the extension
  have hx1 : L x = Real.log (partition g.core n β) := by
    have h := torus_agrees g.core β n (n : ℕ) n.pos
    rw [CubicRoute.box_self] at h
    rw [hL, hx, h, periodZ_side, Complex.ofReal_re]
  have hx2 : L (Function.update x 0 (2 * x 0))
      = Real.log (periodZ (G := g.core) (n := n) YM.timeAxis β (2 * (n : ℕ))).re := by
    have h := torus_agrees g.core β n (2 * (n : ℕ)) (by have := n.pos; omega)
    rw [hL, ← h]
    rfl
  have hx3 : L (fun j => 2 * x j) = Real.log (partition g.core (2 * n) β) := by
    have h := torus_agrees g.core β (2 * n) (2 * (n : ℕ)) (by have := n.pos; omega)
    have hb : CubicRoute.box (2 * (n : ℕ)) ((2 * n : Side) : ℕ) = fun j => 2 * x j := by
      rw [PNat.mul_coe, PNat.val_ofNat, CubicRoute.box_self]
    rw [hb] at h
    rw [hL, h]
    have h2 := periodZ_side (G := g.core) (n := 2 * n) YM.timeAxis β
    rw [PNat.mul_coe, PNat.val_ofNat] at h2
    rw [h2, Complex.ofReal_re]
  have hΔ : B L Finset.univ x = 16 * L x - L (fun j => 2 * x j) := by
    have := delta_eq L x
    simp only [Fintype.card_fin] at this
    unfold TraceDoublingFour.Δ at this
    rw [this]
    norm_num
  unfold TraceDoublingFour.D at e
  rw [hΔ, hx1, hx2, hx3] at e
  unfold StiffnessDoor.doublingDefect
  rw [← hL] at hB
  norm_num at e
  linarith

/-- **The start bounds the vortex deficit**: on every cubic torus, at every `β ≥ 0`, for every central `z` of order
dividing `q`, every direction `i` and every sheet `xᵢ = s`,
`Φ(n) ≤ 2 (log Z(n) − log Z(2n)/16)`, `Φ = 1 − (1/q) Σ_k Z_twisted(z^k)/Z` the mean vortex deficit. -/
theorem vortexDeficit_le (g : GaugeGroup) (n : Side) {β : ℝ} (hβ : 0 ≤ β) {z : g.core.El}
    (hz : ∀ h, z * h = h * z) (hzq : z ^ q = 1) (i : Flat YM.timeAxis) (s : Per n) :
    vortexDeficit (q := q) (G := g.core) (n := n) YM.timeAxis β z i s ≤ 2 * StiffnessDoor.doublingDefect g n β := by
  have h1 := timeDefect_ge (q := q) (G := g.core) (n := n) hβ hz hzq i s
  have h2 := doublingDefect_ge_time g n hβ
  have hZ := partition_pos (G := g.core) (n := n) β
  have h0 := noFluxZ_pos (q := q) (G := g.core) (n := n) β z i s
  rw [vortexDeficit_eq]
  -- `1 − y ≤ −log y` for `y = Z₀/Z`
  have hy : 0 < noFluxZ (q := q) (G := g.core) (n := n) β z i s / partition g.core n β := div_pos h0 hZ
  have hlog := Real.log_le_sub_one_of_pos hy
  rw [Real.log_div h0.ne' hZ.ne'] at hlog
  linarith

end Box

end YangMills.FluxCost

namespace YangMills

open YM YM.Spec YM.Lattice YM.Slice
open FluxCost

/-- **The vortex deficit at the start cubes, along the family.** For every family with their history and every
`Final` on it, and every prefactor `c > 0`, a rate `Δ > 0` such that at all large lattices of the order there are a
number `k` of their coarsest blocks and a start cube of side `n₀`, with the family's side `n₀ · block 0 ⋯ block (k−1)`,
on which every centre twist through every sheet costs at most `c e^{−Δ n₀ a}`: the mean vortex deficit
`1 − (1/q) Σ_k Z_twisted(z^k)/Z` is that small, at the family's coupling. -/
def FamilyVortexStart : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∀ C : YM.Family g.core, C.Makes →
    ∀ (o : YM.Extraction.Order) (S : YM.Table C.book), YM.Spec.Final C o S →
      ∀ c : ℝ, 0 < c → ∃ Δ : ℝ, 0 < Δ ∧
        ∀ᶠ x in o.fuse, ∃ (k : ℕ) (n₀ : YM.Lattice.Side),
          ((C.side x.1 x.2 : ℕ+) : ℕ) = BlockRoute.W (fun j => ((C.S.block j : ℕ+) : ℕ)) k * n₀ ∧
          ∀ (q : ℕ) [NeZero q] (z : g.core.El), (∀ h, z * h = h * z) → z ^ q = 1 →
            ∀ (i : Flat YM.timeAxis) (s : Per n₀),
              TomboulisYaffe.vortexDeficit (q := q) (G := g.core) (n := n₀) YM.timeAxis (C.beta x.1 x.2) z i s
                ≤ c * Real.exp (-(Δ * (C.S.a x.1 * ((n₀ : ℕ) : ℝ))))

/-- **The start of line A forces the decay of the vortex free energies at the start cubes.** -/
theorem familyVortexStart_of_ownStart (h : FamilyOwnStart) : FamilyVortexStart := by
  intro g hg C hm o S F c hc
  obtain ⟨Δ, hΔ, hev⟩ := h g hg C hm o S F (c / 2) (by positivity)
  refine ⟨Δ, hΔ, hev.mono fun x hx => ?_⟩
  obtain ⟨k, n₀, n₁, hside, hn₁, hD⟩ := hx
  refine ⟨k, n₀, hside, fun q _ z hz hzq i s => ?_⟩
  have hβ := TimeDefectRoute.beta_nonneg hm x.1 x.2
  have hv := vortexDeficit_le (q := q) g n₀ hβ hz hzq i s
  have hn : n₁ = 2 * n₀ := PNat.eq (by rw [PNat.mul_coe, PNat.val_ofNat]; exact hn₁)
  have hdd : StiffnessDoor.doublingDefect g n₀ (C.beta x.1 x.2) ≤ c / 2 * Real.exp (-(Δ * (C.S.a x.1 * ((n₀ : ℕ) : ℝ)))) := by
    unfold StiffnessDoor.doublingDefect
    rw [← hn]
    exact hD
  linarith

end YangMills
