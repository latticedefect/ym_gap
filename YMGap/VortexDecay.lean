import YMGap.SplitDoor
import YMGap.TomboulisYaffe

/-!
# The vortex deficit: the confinement criterion gives the flux half of the start (2026-11-18)

Tom, 2026-11-18: "attack the vortex deficit".

## Where it stands

The flux half of the start (`FluxSplit`, `SplitDoor`) is the mean vortex deficit
`Φ = (1/q) Σ_k (1 − Z_twisted(z^k)/Z)`. It is the same quantity as `TomboulisYaffe.vortexDeficit`, the base of the
Tomboulis–Yaffe bound that another session's `KanazawaTheorem2` turns into an area law (**`deficit_eq_vortexDeficit`**).
Its decay at the family's coupling is the confinement problem: nothing in this project or in the literature proves it
at weak coupling, and the other session has shown that the properties the Tomboulis–Yaffe chain uses cannot alone
close it (the `Q8` model, `KanazawaTheorem2`, "What is not here").

What can be proved is how much the start needs. `SplitDoor.FamilySplitStart` asks `Φ ≤ min(½, (c/4) e^{−ΔL})`: decay
**linear** in the physical side `L`. The Tomboulis–Yaffe criterion is decay with the **cross-section**,
`Φ ≤ K e^{−ρL²}` (the vortex free energy grows like `ρL²`). The second gives the first along the family, because the
family's physical side grows without bound (`eventually_period_ge`).

## What is here

* **`deficit_eq_vortexDeficit`**: `FluxSplit.deficit (partition) (twisted) = TomboulisYaffe.vortexDeficit`.
* `CentreData g`: a time axis, a direction, a central element of order `q + 1` (for `SU(N)`, `e^{2πi/N}`, `q + 1 = N`).
  `phiAt`, `noFluxDefect`, `physSide`.
* **`VortexArea`** (open): along the family, on its own torus and its double, every sheet, `Φ ≤ K e^{−ρL²}`; the
  confinement criterion. **`NoFluxDecay`** (open): the no-flux defect at most `c e^{−ΔL}`, every `c > 0`.
  `FamilyCentreHalves`: for every simple group and family, centre data with both.
* `area_le_min`: `K e^{−ρL²} ≤ min(½, (c/4) e^{−ΔL})` once `ρ(L − 1)` exceeds `log(4K/c)` and `log(2K)`, `Δ ≤ ρ`.
  `side_even`: their sides are even (`Schedule.side_four`).
* **`splitStart_of_halves`**: `FamilyCentreHalves` gives `SplitDoor.FamilySplitStart`;
  **`jointExistenceWithGap_of_halves`**: the terminal.

## What it means

The confinement criterion of Tomboulis–Yaffe and the flux half of the mass gap are one input: decay of the vortex free
energy with the cross-section gives the area law (`KanazawaTheorem2`, given its closing) and, with much room to spare
(linear decay would do), the flux half of the start. What remains for the gap beyond confinement is the no-flux half,
the gas of words (`NoFluxDecay`).

## What it does not do

Neither `VortexArea` nor `NoFluxDecay` is proved. The flux is along one direction. Nothing here is a step on
`WordLossContraction`.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.VortexDecay

open Filter
open YM YM.Lattice YM.Wilson YM.Slice YM.TimeKernel YM.Analysis YangMills.SliceGaussLaw YangMills.FluxSectors
  YangMills.FluxSplit

/-- **The flux half is the Tomboulis–Yaffe base**: the mean vortex deficit of `FluxSplit` is `vortexDeficit`. -/
theorem deficit_eq_vortexDeficit {G : Gauge} {n : Side} (a : Axis) {q : ℕ} [NeZero q] (β : ℝ) (z : G.El)
    (i : Flat a) (s : Per n) :
    deficit (partition G n β) (FluxSplit.twisted (q := q) a β z i s) = TomboulisYaffe.vortexDeficit (q := q) a β z i s := by
  unfold deficit TomboulisYaffe.vortexDeficit TomboulisYaffe.vortex FluxSplit.twisted
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one, mul_sub,
    inv_mul_cancel₀ hq]

/-- **Centre data**: a time axis, a direction, a central element of order `q + 1`. -/
structure CentreData (g : GaugeGroup) where
  a : Axis
  i : Flat a
  q : ℕ
  z : g.core.El
  central : ∀ h, z * h = h * z
  order : z ^ (q + 1) = 1

variable {g : GaugeGroup}

/-- The mean vortex deficit on the torus of side `n`. -/
def phiAt (D : CentreData g) (n : Side) (β : ℝ) (s : Per n) : ℝ :=
  deficit (partition g.core n β) (FluxSplit.twisted (q := D.q + 1) D.a β D.z D.i s)

/-- The no-flux defect of the torus of side `n` and its double. -/
def noFluxDefect (D : CentreData g) (n : Side) (β : ℝ) (s₁ : Per n) (s₂ : Per (2 * n)) : ℝ :=
  Real.log (noFlux D.a β D.order D.i s₁) - Real.log (noFlux (n := 2 * n) D.a β D.order D.i s₂) / 16

/-- The physical side of the family's torus at the lattice `x`. -/
def physSide (C : YM.Family g.core) (x : ℕ × ℕ) : ℝ := C.S.a x.1 * (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ)

/-- **The confinement criterion along the family (open)**: the vortex free energy grows with the cross-section,
`Φ ≤ K e^{−ρL²}`, on the family's own torus and its double, for every sheet. -/
def VortexArea (C : YM.Family g.core) (o : YM.Extraction.Order) (D : CentreData g) : Prop :=
  ∃ ρ K : ℝ, 0 < ρ ∧ 0 < K ∧ ∀ᶠ x in o.fuse,
    ∀ (s₁ : Per (C.side x.1 x.2)) (s₂ : Per (2 * C.side x.1 x.2)),
      phiAt D (C.side x.1 x.2) (C.beta x.1 x.2) s₁ ≤ K * Real.exp (-(ρ * physSide C x ^ 2)) ∧
      phiAt D (2 * C.side x.1 x.2) (C.beta x.1 x.2) s₂ ≤ K * Real.exp (-(ρ * physSide C x ^ 2))

/-- **The no-flux half along the family (open)**: the defect of the states with no flux decays with the physical
side. -/
def NoFluxDecay (C : YM.Family g.core) (o : YM.Extraction.Order) (D : CentreData g) : Prop :=
  ∀ c : ℝ, 0 < c → ∃ Δ : ℝ, 0 < Δ ∧ ∀ᶠ x in o.fuse,
    ∀ (s₁ : Per (C.side x.1 x.2)) (s₂ : Per (2 * C.side x.1 x.2)),
      noFluxDefect D (C.side x.1 x.2) (C.beta x.1 x.2) s₁ s₂ ≤ c * Real.exp (-(Δ * physSide C x))

/-- **The two halves, with one choice of centre data (open).** -/
def FamilyCentreHalves : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∀ C : YM.Family g.core, C.Makes →
    ∀ (o : YM.Extraction.Order) (S : YM.Table C.book), YM.Spec.Final C o S →
      ∃ D : CentreData g, VortexArea C o D ∧ NoFluxDecay C o D

/-- **Area decay beats linear decay**: `K e^{−ρL²} ≤ min(½, (c/4) e^{−ΔL})` once `ρ(L − 1) ≥ T` with
`T ≥ log(4K/c)`, `T ≥ log(2K)`, and `0 ≤ Δ ≤ ρ`. -/
lemma area_le_min {ρ K c L T Δ : ℝ} (hρ : 0 < ρ) (hK : 0 < K) (hc : 0 < c) (hL : 1 ≤ L)
    (hT : T ≤ ρ * (L - 1)) (hT1 : Real.log (4 * K / c) ≤ T) (hT2 : Real.log (2 * K) ≤ T) (_hΔ0 : 0 ≤ Δ)
    (hΔ : Δ ≤ ρ) : K * Real.exp (-(ρ * L ^ 2)) ≤ min (1 / 2) (c / 4 * Real.exp (-(Δ * L))) := by
  have hq : T ≤ ρ * L ^ 2 - ρ * L := by nlinarith [mul_nonneg hρ.le (sq_nonneg (L - 1))]
  have hq2 : T ≤ ρ * L ^ 2 := by nlinarith
  refine le_min ?_ ?_
  · have h1 : Real.exp (-(ρ * L ^ 2)) ≤ Real.exp (-Real.log (2 * K)) := Real.exp_le_exp.mpr (by linarith)
    have e : Real.exp (-Real.log (2 * K)) = (2 * K)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
    rw [e] at h1
    calc K * Real.exp (-(ρ * L ^ 2)) ≤ K * (2 * K)⁻¹ := mul_le_mul_of_nonneg_left h1 hK.le
      _ = 1 / 2 := by field_simp
  · have e1 : Real.exp (-(ρ * L ^ 2)) = Real.exp (-(ρ * L)) * Real.exp (-(ρ * L ^ 2 - ρ * L)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (-(ρ * L ^ 2 - ρ * L)) ≤ Real.exp (-Real.log (4 * K / c)) :=
      Real.exp_le_exp.mpr (by linarith)
    have e : Real.exp (-Real.log (4 * K / c)) = (4 * K / c)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
    rw [e] at h2
    have h3 : Real.exp (-(ρ * L)) ≤ Real.exp (-(Δ * L)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    rw [e1]
    calc K * (Real.exp (-(ρ * L)) * Real.exp (-(ρ * L ^ 2 - ρ * L)))
        ≤ K * (Real.exp (-(ρ * L)) * (4 * K / c)⁻¹) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le) hK.le
      _ = c / 4 * Real.exp (-(ρ * L)) := by field_simp
      _ ≤ c / 4 * Real.exp (-(Δ * L)) := mul_le_mul_of_nonneg_left h3 (by positivity)

/-- Their sides are even: `side = 2m + 2` (`Schedule.side_four`). -/
lemma side_even (C : YM.Family g.core) (x : ℕ × ℕ) : ∃ m : ℕ, ((C.side x.1 x.2 : ℕ+) : ℕ) = 2 * m + 1 + 1 := by
  obtain ⟨k, hk⟩ := C.S.side_four x.1 x.2
  have hpos := (C.side x.1 x.2).pos
  refine ⟨2 * k - 1, ?_⟩
  have : ((C.side x.1 x.2 : ℕ+) : ℕ) = 4 * k := hk
  omega

/-- **The two halves give the split start** (`SplitDoor.FamilySplitStart`). -/
theorem splitStart_of_halves (h : FamilyCentreHalves) : SplitDoor.FamilySplitStart := by
  intro g hg C hm o S F c hc
  obtain ⟨D, ⟨ρ, K, hρ, hK, hev⟩, hnf⟩ := h g hg C hm o S F
  obtain ⟨Δ₀, hΔ₀, hev₀⟩ := hnf (c / 2) (by positivity)
  set T : ℝ := |Real.log (4 * K / c)| + |Real.log (2 * K)| + 1 with hTdef
  obtain ⟨P, hP⟩ := exists_nat_ge (1 + T / ρ)
  refine ⟨min Δ₀ ρ, lt_min hΔ₀ hρ, ?_⟩
  filter_upwards [hev, hev₀, eventually_period_ge C o P] with x hx hx₀ hper
  obtain ⟨m, hn⟩ := side_even C x
  have hL : physSide C x = (((C.S.period x.2 : ℕ+) : ℕ) : ℝ) := C.S.span_side x.1 x.2
  have hLP : (P : ℝ) ≤ physSide C x := by rw [hL]; exact_mod_cast hper
  have hL1 : 1 + T / ρ ≤ physSide C x := hP.trans hLP
  have hT0 : 0 ≤ T := by positivity
  have hT : T ≤ ρ * (physSide C x - 1) := by
    have : T / ρ ≤ physSide C x - 1 := by linarith
    rw [div_le_iff₀ hρ] at this
    linarith
  have hLge : 1 ≤ physSide C x := by
    have : 0 ≤ T / ρ := div_nonneg hT0 hρ.le
    linarith
  have hT1 : Real.log (4 * K / c) ≤ T := by
    have h1 := le_abs_self (Real.log (4 * K / c))
    have h2 := abs_nonneg (Real.log (2 * K))
    rw [hTdef]; linarith
  have hT2 : Real.log (2 * K) ≤ T := by
    have h1 := le_abs_self (Real.log (2 * K))
    have h2 := abs_nonneg (Real.log (4 * K / c))
    rw [hTdef]; linarith
  have key := area_le_min hρ hK hc hLge hT hT1 hT2 (le_min hΔ₀.le hρ.le) (min_le_right _ _)
  obtain ⟨hΦ₁, hΦ₂⟩ := hx 0 0
  refine ⟨D.a, D.i, D.q, D.z, D.central, D.order, 0, 0, m, hn, ?_, ?_, ?_⟩
  · exact hΦ₁.trans key
  · have : min (1 / 2 : ℝ) (c / 4 * Real.exp (-(min Δ₀ ρ * physSide C x))) ≤ 1 / 2 := min_le_left _ _
    exact lt_of_le_of_lt (hΦ₂.trans (key.trans this)) (by norm_num)
  · have h1 := hx₀ 0 0
    have h2 : Real.exp (-(Δ₀ * physSide C x)) ≤ Real.exp (-(min Δ₀ ρ * physSide C x)) :=
      Real.exp_le_exp.mpr (by nlinarith [min_le_left Δ₀ ρ])
    unfold noFluxDefect at h1
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))

/-- **The terminal from the confinement criterion and the no-flux half.** -/
theorem jointExistenceWithGap_of_halves (h : FamilyCentreHalves) : JointExistenceWithGap :=
  SplitDoor.jointExistenceWithGap_of_split (splitStart_of_halves h)

end YangMills.VortexDecay
