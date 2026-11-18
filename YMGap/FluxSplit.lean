import YMGap.FluxSectors
import YMGap.StiffnessDoor

/-!
# The start split by the centre: a flux part, which is the mean vortex deficit, and a no-flux part (2026-11-18)

Tom, 2026-11-18: "…/rh-lean/literature/papers/bootstrap.md has the anwer"; "read more of the paper and try and solve";
"Yes, write the split".

## Why the split

The spinless modular bootstrap (hexagon:2611.00174, read §1–§2.5, §6.1–§6.2, §11, the opening of appendix A) works with
one thing: a crossing equation between two expansions with nonnegative weights, through a Fourier transform. On the
lattice the axis exchange of a cubic torus with reflection positivity is such a structure, but it holds for the
abelian theory too: four-dimensional `U(1)` at weak coupling is reflection positive, symmetric under the axes, and
has no mass gap (Guth 1980; Fröhlich–Spencer 1982, recalled, not looked up). Its doubling defect does not decay (the
flux sectors and the photon leave terms of order one). So crossing and positivity alone cannot give the start
`BoxDoor.FamilyOwnStart`; what `SU(N)` has and `U(1)` does not is the centre `ℤ_N`, and its crossing is 't Hooft's:
the electric flux sectors are the finite Fourier transform of the twisted (magnetic) partition functions, with
nonnegative weights on both sides. `FluxSectors.lean` proves it on their transfer kernel (`flux`, `sum_flux`,
`twTrace_eq_sum_flux`, `wilson_flux_nonneg`, `twistZ_eq_twTrace`). This file splits the start along it.

## What is here

* **The algebra** (any `q`, any nonnegative sectors `s_e` and twisted values `w_r = Σ_e χ(re) s_e`):
  `sum_chi_mul`; **`sum_twisted`**: `Σ_k w_k = q · s₀` (inversion at the trivial sector); `deficit S w`, the **mean
  vortex deficit** `Φ = (1/q) Σ_k (1 − w_k/S)`; **`excited_eq`**: `S − s₀ = S · Φ` with `S = Σ_e s_e`: the excited flux
  sectors carry exactly the mean vortex deficit. `log_sub_le`, `log_sub_nonneg`, **`defect_split`**: for two sizes,
  `D₀ − ((S₂ − s₂)/s₂)/16 ≤ D ≤ D₀ + (S₁ − s₁)/s₁`, `D = log S₁ − log S₂/16`, `D₀ = log s₁ − log s₂/16`;
  `ratio_eq`: `(S − s₀)/s₀ = Φ/(1 − Φ)`.
* **On their lattice** (a central `z` with `z^q = 1`, a time axis `a`, a direction `i`, a sheet `s`, a cubic torus of
  even side): `sector`, `twisted` (`k ↦ Z_twisted(z^k)`, the 't Hooft twist on the sheet), `noFlux` (`= sector 0`, the
  trace over the states with no electric flux along `i`); `sector_ofReal`, `sector_nonneg`, **`twisted_eq_sum`**,
  **`sum_sector`** (the sectors add up to `partition`); **`excited_wilson`**: `Z − Z₀ = Z · Φ`, `Φ` the mean over the
  twists of `1 − Z_twisted/Z`, the vortex free energies; `noFlux_pos`, `noFlux_le`.
* **The split of the start** (`doublingDefect_split`): for the cubic torus of even side `n` and its double, with the
  mean vortex deficits `Φ(n), Φ(2n) < 1`,

  `D₀(n) − Φ(2n)/(16 (1 − Φ(2n))) ≤ log Z(n) − log Z(2n)/16 ≤ D₀(n) + Φ(n)/(1 − Φ(n))`,

  `D₀(n) = log Z₀(n) − log Z₀(2n)/16` the no-flux defect. **`doublingDefect_le_split`**: the upper half for
  `StiffnessDoor.doublingDefect`, the quantity of `PinnedMixing` and of the start.

## What it means

The start's defect is the no-flux defect plus at most `Φ/(1 − Φ)`, and `Φ` is a mean of vortex free energies,
`1 − Z_twisted/Z`: ratios of partition functions, which is the arena of line A, and the quantity whose decay in the
cross-section is the Tomboulis–Yaffe criterion of confinement (`TomboulisYaffe.lean`, `VortexMerge.lean`,
`VortexChain.lean`, another session's line). The flux states found carrying the defect on the exact tori
(`scratch_small_torus/`, ℤ₂ in three dimensions; `scratch_own_start/`, SU(2) in two, `e^{−(3/8)L²}`) are this part. In
`U(1)` there is no such split: the centre is the whole group.

## What it does not do

* **One direction.** The sectors are those of the electric flux along one direction `i` (one sheet, `ZMod q`). The
  no-flux sector here still contains the flux along the other two spatial directions; the split by all three needs
  the action of `(ZMod q)³`, not written.
* **Neither part is bounded.** The decay of the vortex deficit (confinement) and the decay of the no-flux defect (the
  glueball gap) are both open. This is a split of `PinnedMixingAt`, not a proof of either half.
* The hypothesis `Φ < 1` is the regime where the flux part is a correction; nothing here proves it.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.FluxSplit

open MeasureTheory Filter Function
open YM YM.Lattice YM.Wilson YM.Slice YM.TimeKernel YM.Analysis YangMills.SliceGaussLaw YangMills.FluxSectors
open scoped BigOperators ComplexOrder

/-! ## Finite Fourier inversion with nonnegative sectors -/

section Algebra

variable {q : ℕ} [NeZero q]

lemma sum_chi_mul (e : ZMod q) : ∑ k : ZMod q, chi q (k * e) = if e = 0 then (q : ℂ) else 0 := by
  rw [← sum_chi_neg e]
  exact Fintype.sum_equiv (Equiv.neg (ZMod q)) _ _ fun k => by
    simp only [Equiv.neg_apply]
    congr 1
    ring

/-- **Inversion at the trivial sector**: the twisted values add up to `q` times the trivial sector. -/
theorem sum_twisted (s w : ZMod q → ℝ) (hw : ∀ r, (w r : ℂ) = ∑ e, chi q (r * e) * (s e : ℂ)) :
    ∑ k, w k = q * s 0 := by
  have h : ((∑ k, w k : ℝ) : ℂ) = ((q * s 0 : ℝ) : ℂ) := by
    push_cast
    simp_rw [hw]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, sum_chi_mul, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact_mod_cast h

/-- **The mean vortex deficit**: `Φ = (1/q) Σ_k (1 − w_k/S)`. -/
def deficit (S : ℝ) (w : ZMod q → ℝ) : ℝ := (q : ℝ)⁻¹ * ∑ k, (1 - w k / S)

/-- **The excited flux sectors carry the mean vortex deficit**: `S − s₀ = S · Φ`, `S = Σ_e s_e`. -/
theorem excited_eq (s w : ZMod q → ℝ) (hw : ∀ r, (w r : ℂ) = ∑ e, chi q (r * e) * (s e : ℂ))
    (hS : (∑ e, s e) ≠ 0) : (∑ e, s e) - s 0 = (∑ e, s e) * deficit (∑ e, s e) w := by
  have h := sum_twisted s w hw
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  unfold deficit
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one,
    ← Finset.sum_div, h]
  field_simp

lemma log_sub_le {S s₀ : ℝ} (hS : 0 < S) (h0 : 0 < s₀) : Real.log S - Real.log s₀ ≤ (S - s₀) / s₀ := by
  rw [← Real.log_div hS.ne' h0.ne']
  have h := Real.log_le_sub_one_of_pos (div_pos hS h0)
  have e : (S - s₀) / s₀ = S / s₀ - 1 := by field_simp
  rw [e]
  exact h

lemma log_sub_nonneg {S s₀ : ℝ} (h0 : 0 < s₀) (hle : s₀ ≤ S) : 0 ≤ Real.log S - Real.log s₀ :=
  sub_nonneg.mpr (Real.log_le_log h0 hle)

/-- **The split of a doubling defect**: with `D = log S₁ − log S₂/16` and `D₀ = log s₁ − log s₂/16`,
`D₀ − ((S₂ − s₂)/s₂)/16 ≤ D ≤ D₀ + (S₁ − s₁)/s₁`. -/
theorem defect_split {S₁ s₁ S₂ s₂ : ℝ} (hS₁ : 0 < S₁) (hs₁ : 0 < s₁) (hle₁ : s₁ ≤ S₁) (hS₂ : 0 < S₂)
    (hs₂ : 0 < s₂) (hle₂ : s₂ ≤ S₂) :
    (Real.log s₁ - Real.log s₂ / 16) - ((S₂ - s₂) / s₂) / 16 ≤ Real.log S₁ - Real.log S₂ / 16 ∧
      Real.log S₁ - Real.log S₂ / 16 ≤ (Real.log s₁ - Real.log s₂ / 16) + (S₁ - s₁) / s₁ := by
  have a1 := log_sub_le hS₁ hs₁
  have a2 := log_sub_le hS₂ hs₂
  have b1 := log_sub_nonneg hs₁ hle₁
  have b2 := log_sub_nonneg hs₂ hle₂
  constructor <;> linarith

/-- `(S − s₀)/s₀ = Φ/(1 − Φ)` when `S − s₀ = S Φ`. -/
lemma ratio_eq {S s₀ Φ : ℝ} (hS : S ≠ 0) (h0 : s₀ ≠ 0) (h : S - s₀ = S * Φ) :
    (S - s₀) / s₀ = Φ / (1 - Φ) := by
  have hs : s₀ = S * (1 - Φ) := by linarith
  have h1 : 1 - Φ ≠ 0 := by
    intro h1
    apply h0
    rw [hs, h1, mul_zero]
  rw [h, hs]
  field_simp

end Algebra

/-! ## On their lattice -/

section Wilson

variable {G : Gauge} {n : Side} (a : Axis) {q : ℕ} [NeZero q] {z : G.El}

/-- The flux sector `e` of the cubic torus of side `n`, along the direction `i` (real part). -/
def sector (β : ℝ) (hzq : z ^ q = 1) (i : Flat a) (s : Per n) (e : ZMod q) : ℝ :=
  (flux (centreTwists a hzq i s) (heat a β) ((n : ℕ) - 1) e).re

/-- **The no-flux sector**: the trace over the states with no electric flux along `i`. -/
def noFlux (β : ℝ) (hzq : z ^ q = 1) (i : Flat a) (s : Per n) : ℝ := sector a β hzq i s 0

/-- The twisted partition functions: the 't Hooft twist `z^k` on the sheet. -/
def twisted (β : ℝ) (z : G.El) (i : Flat a) (s : Per n) (k : ZMod q) : ℝ :=
  twistZ (G := G) (n := n) (sheetTwist a (z ^ k.val) i s) β

lemma sector_ofReal {β : ℝ} (hβ : 0 ≤ β) (hzq : z ^ q = 1) (i : Flat a) (s : Per n) {m : ℕ}
    (hn : (n : ℕ) = 2 * m + 1 + 1) (e : ZMod q) :
    ((sector a β hzq i s e : ℝ) : ℂ) = flux (centreTwists a hzq i s) (heat a β) ((n : ℕ) - 1) e := by
  have hN : (n : ℕ) - 1 = 2 * m + 1 := by omega
  have h := wilson_flux_nonneg (a := a) hβ hzq i s m e
  rw [← hN] at h
  unfold sector
  apply Complex.ext
  · simp
  · simpa using (Complex.nonneg_iff.mp h).2

lemma sector_nonneg {β : ℝ} (hβ : 0 ≤ β) (hzq : z ^ q = 1) (i : Flat a) (s : Per n) {m : ℕ}
    (hn : (n : ℕ) = 2 * m + 1 + 1) (e : ZMod q) : 0 ≤ sector a β hzq i s e := by
  have hN : (n : ℕ) - 1 = 2 * m + 1 := by omega
  have h := wilson_flux_nonneg (a := a) hβ hzq i s m e
  rw [← hN] at h
  exact (Complex.nonneg_iff.mp h).1

/-- **The twisted partition functions are the Fourier transform of the sectors.** -/
theorem twisted_eq_sum {β : ℝ} (hβ : 0 ≤ β) (hz : ∀ h, z * h = h * z) (hzq : z ^ q = 1) (i : Flat a)
    (s : Per n) {m : ℕ} (hn : (n : ℕ) = 2 * m + 1 + 1) (r : ZMod q) :
    ((twisted (q := q) a β z i s r : ℝ) : ℂ) = ∑ e, chi q (r * e) * ((sector a β hzq i s e : ℝ) : ℂ) := by
  have hN : (n : ℕ) = ((n : ℕ) - 1) + 1 := by omega
  unfold twisted
  rw [twistZ_eq_twTrace a β hz hzq i s r hN, twTrace_eq_sum_flux]
  simp_rw [sector_ofReal a hβ hzq i s hn]

/-- **The sectors add up to the partition function.** -/
theorem sum_sector (β : ℝ) (hzq : z ^ q = 1) (i : Flat a) (s : Per n) :
    ∑ e, sector a β hzq i s e = partition G n β := by
  have h := wilson_sum_flux (a := a) β hzq i s ((n : ℕ) - 1)
  have hN : (n : ℕ) - 1 + 1 = n.val := by have := n.pos; change (n : ℕ) - 1 + 1 = (n : ℕ); omega
  rw [hN, periodZ_side] at h
  have h2 := congrArg Complex.re h
  simp only [Complex.re_sum, Complex.ofReal_re] at h2
  exact h2

/-- **The excited flux sectors carry the mean vortex deficit**, on the cubic torus of even side:
`Z − Z₀ = Z · Φ`, `Φ = (1/q) Σ_k (1 − Z_twisted(z^k)/Z)`. -/
theorem excited_wilson {β : ℝ} (hβ : 0 ≤ β) (hz : ∀ h, z * h = h * z) (hzq : z ^ q = 1) (i : Flat a)
    (s : Per n) {m : ℕ} (hn : (n : ℕ) = 2 * m + 1 + 1) :
    partition G n β - noFlux a β hzq i s = partition G n β * deficit (partition G n β) (twisted (q := q) a β z i s) := by
  have h := excited_eq (sector a β hzq i s) (twisted (q := q) a β z i s) (twisted_eq_sum a hβ hz hzq i s hn)
  rw [sum_sector] at h
  exact h (partition_pos β).ne'

lemma noFlux_le {β : ℝ} (hβ : 0 ≤ β) (hzq : z ^ q = 1) (i : Flat a) (s : Per n) {m : ℕ}
    (hn : (n : ℕ) = 2 * m + 1 + 1) : noFlux a β hzq i s ≤ partition G n β := by
  rw [← sum_sector a β hzq i s]
  exact Finset.single_le_sum (fun e _ => sector_nonneg a hβ hzq i s hn e) (Finset.mem_univ _)

lemma noFlux_pos {β : ℝ} (hβ : 0 ≤ β) (hz : ∀ h, z * h = h * z) (hzq : z ^ q = 1) (i : Flat a)
    (s : Per n) {m : ℕ} (hn : (n : ℕ) = 2 * m + 1 + 1)
    (hΦ : deficit (partition G n β) (twisted (q := q) a β z i s) < 1) : 0 < noFlux a β hzq i s := by
  have h := excited_wilson a hβ hz hzq i s hn
  have hZ := partition_pos (G := G) (n := n) β
  nlinarith

/-- **The split of the start, by the centre.** For the cubic torus of even side `n` and its double, with the mean
vortex deficits below one: the doubling defect is the no-flux defect, up to `Φ(n)/(1 − Φ(n))` above and
`Φ(2n)/(16(1 − Φ(2n)))` below. -/
theorem doublingDefect_split {β : ℝ} (hβ : 0 ≤ β) (hz : ∀ h, z * h = h * z) (hzq : z ^ q = 1) (i : Flat a)
    (s₁ : Per n) (s₂ : Per (2 * n)) {m : ℕ} (hn : (n : ℕ) = 2 * m + 1 + 1)
    (hΦ₁ : deficit (partition G n β) (twisted (q := q) a β z i s₁) < 1)
    (hΦ₂ : deficit (partition G (2 * n) β) (twisted (n := 2 * n) (q := q) a β z i s₂) < 1) :
    (Real.log (noFlux a β hzq i s₁) - Real.log (noFlux (n := 2 * n) a β hzq i s₂) / 16)
        - deficit (partition G (2 * n) β) (twisted (n := 2 * n) (q := q) a β z i s₂)
          / (1 - deficit (partition G (2 * n) β) (twisted (n := 2 * n) (q := q) a β z i s₂)) / 16
      ≤ Real.log (partition G n β) - Real.log (partition G (2 * n) β) / 16 ∧
    Real.log (partition G n β) - Real.log (partition G (2 * n) β) / 16
      ≤ (Real.log (noFlux a β hzq i s₁) - Real.log (noFlux (n := 2 * n) a β hzq i s₂) / 16)
        + deficit (partition G n β) (twisted (q := q) a β z i s₁) / (1 - deficit (partition G n β) (twisted (q := q) a β z i s₁)) := by
  have hn2 : ((2 * n : Side) : ℕ) = 2 * (2 * m + 1) + 1 + 1 := by rw [PNat.mul_coe]; simp; omega
  have hZ₁ := partition_pos (G := G) (n := n) β
  have hZ₂ := partition_pos (G := G) (n := 2 * n) β
  have hp₁ := noFlux_pos a hβ hz hzq i s₁ hn hΦ₁
  have hp₂ := noFlux_pos (n := 2 * n) a hβ hz hzq i s₂ hn2 hΦ₂
  have hl₁ := noFlux_le a hβ hzq i s₁ hn
  have hl₂ := noFlux_le (n := 2 * n) a hβ hzq i s₂ hn2
  have he₁ := excited_wilson a hβ hz hzq i s₁ hn
  have he₂ := excited_wilson (n := 2 * n) a hβ hz hzq i s₂ hn2
  have hr₁ := ratio_eq hZ₁.ne' hp₁.ne' he₁
  have hr₂ := ratio_eq hZ₂.ne' hp₂.ne' he₂
  have hs := defect_split hZ₁ hp₁ hl₁ hZ₂ hp₂ hl₂
  rw [hr₁, hr₂] at hs
  exact hs

/-- **The upper half for the start's defect** (`StiffnessDoor.doublingDefect`, the quantity of `PinnedMixing`). -/
theorem doublingDefect_le_split (g : GaugeGroup) {β : ℝ} (hβ : 0 ≤ β) {z : g.core.El}
    (hz : ∀ h, z * h = h * z) (hzq : z ^ q = 1) (i : Flat a) (n : Side) (s₁ : Per n) (s₂ : Per (2 * n))
    {m : ℕ} (hn : (n : ℕ) = 2 * m + 1 + 1)
    (hΦ₁ : deficit (partition g.core n β) (twisted (q := q) a β z i s₁) < 1)
    (hΦ₂ : deficit (partition g.core (2 * n) β) (twisted (n := 2 * n) (q := q) a β z i s₂) < 1) :
    StiffnessDoor.doublingDefect g n β ≤
      (Real.log (noFlux a β hzq i s₁) - Real.log (noFlux (n := 2 * n) a β hzq i s₂) / 16)
        + deficit (partition g.core n β) (twisted (q := q) a β z i s₁)
          / (1 - deficit (partition g.core n β) (twisted (q := q) a β z i s₁)) :=
  (doublingDefect_split a hβ hz hzq i s₁ s₂ hn hΦ₁ hΦ₂).2

end Wilson

end YangMills.FluxSplit
