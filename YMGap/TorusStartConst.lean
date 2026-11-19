import YMGap.CentrelessDoors

/-!
# Line A's start needs one constant, not every prefactor (2026-11-19)

## Where this comes from

Tom, 2026-11-19, the session goal "reduce or prove ym". `FamilyOwnTorusStart` (equivalent to `FamilyOwnStart`,
`ownStart_iff_ownTorusStart`) asks, at every family, for **every** prefactor `c > 0` a rate `Δ > 0` with the doubling
defect of the family's own torus below `c e^{−Δ L}`, `L` the physical side. The prefactor is there for the thresholds
of the doors. This file removes it.

## What is here

* `TorusStartConstAt C o`: some constant `K` and some rate `Δ > 0` with the doubling defect at most `K e^{−Δ L}`
  eventually along the order.
* **`torusStartAt_iff_const`**: at every family, `TorusStartAt C o ↔ TorusStartConstAt C o`. The physical side is the
  period (`span_side`), which grows without bound along every order (`eventually_period_ge`, in `BlockPeriod`), so
  `K e^{−ΔL} ≤ c e^{−(Δ/2)L}` once `(Δ/2) L ≥ log(max K 1 / c)`.
* `FamilyTorusStartConst`, **`ownTorusStart_iff_const`** (`FamilyOwnTorusStart ↔ FamilyTorusStartConst`),
  **`ownStart_iff_torusStartConst`**, and the door **`jointExistenceWithGap_of_torusStartConst`**.

## What it does not do

It does not prove the start. It removes a quantifier: line A's open input is one exponential bound with one constant
per family, at the family's own torus.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.CentrelessDoors

open Filter

variable {g : GaugeGroup}

/-- **Line A's start with one constant**, at one family: some `K` and some rate `Δ > 0` with the doubling defect of the
family's own torus at most `K e^{−Δ L}`, `L` its physical side. -/
def TorusStartConstAt (C : YM.Family g.core) (o : YM.Extraction.Order) : Prop :=
  ∃ K Δ : ℝ, 0 < Δ ∧ ∀ᶠ x in o.fuse,
    StiffnessDoor.doublingDefect g (C.side x.1 x.2) (C.beta x.1 x.2)
      ≤ K * Real.exp (-(Δ * (C.S.a x.1 * (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ))))

/-- **One constant is enough.** The physical side is the period, which grows along every order; half the rate pays
for any prefactor. -/
theorem torusStartAt_iff_const (C : YM.Family g.core) (o : YM.Extraction.Order) :
    TorusStartAt C o ↔ TorusStartConstAt C o := by
  constructor
  · intro h
    obtain ⟨Δ, hΔ, hev⟩ := h 1 one_pos
    exact ⟨1, Δ, hΔ, hev⟩
  · rintro ⟨K, Δ, hΔ, hev⟩ c hc
    set K' := max K 1 with hK'
    have hK'0 : 0 < K' := lt_of_lt_of_le one_pos (le_max_right _ _)
    obtain ⟨P₀, hP₀⟩ := exists_nat_ge ((2 / Δ) * Real.log (K' / c))
    refine ⟨Δ / 2, by positivity, ?_⟩
    filter_upwards [hev, YangMills.eventually_period_ge C o P₀] with x hx hp
    set L : ℝ := C.S.a x.1 * (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ) with hL
    have hper : L = (((C.S.period x.2 : ℕ+) : ℕ) : ℝ) := C.S.span_side x.1 x.2
    have hLP : (P₀ : ℝ) ≤ L := by rw [hper]; exact_mod_cast hp
    have hlog : Real.log (K' / c) ≤ Δ / 2 * L := by
      have h1 : (2 / Δ) * Real.log (K' / c) ≤ L := hP₀.trans hLP
      have h2 : Δ / 2 * ((2 / Δ) * Real.log (K' / c)) = Real.log (K' / c) := by field_simp
      have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ Δ / 2)
      linarith
    have hexp : K' * Real.exp (-(Δ / 2 * L)) ≤ c := by
      have h1 : Real.exp (-(Δ / 2 * L)) ≤ Real.exp (-Real.log (K' / c)) := Real.exp_le_exp.mpr (by linarith)
      have h2 : Real.exp (-Real.log (K' / c)) = c / K' := by
        rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
      rw [h2] at h1
      calc K' * Real.exp (-(Δ / 2 * L)) ≤ K' * (c / K') := mul_le_mul_of_nonneg_left h1 hK'0.le
        _ = c := by field_simp
    have hsplit : Real.exp (-(Δ * L)) = Real.exp (-(Δ / 2 * L)) * Real.exp (-(Δ / 2 * L)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hpos := Real.exp_pos (-(Δ / 2 * L))
    calc StiffnessDoor.doublingDefect g (C.side x.1 x.2) (C.beta x.1 x.2)
        ≤ K * Real.exp (-(Δ * L)) := hx
      _ ≤ K' * Real.exp (-(Δ * L)) := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
      _ = (K' * Real.exp (-(Δ / 2 * L))) * Real.exp (-(Δ / 2 * L)) := by rw [hsplit]; ring
      _ ≤ c * Real.exp (-(Δ / 2 * L)) := mul_le_mul_of_nonneg_right hexp hpos.le

/-- **Line A's start with one constant, along every family (open).** -/
def FamilyTorusStartConst : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∀ C : YM.Family g.core, C.Makes →
    ∀ (o : YM.Extraction.Order) (S : YM.Table C.book), YM.Spec.Final C o S → TorusStartConstAt C o

/-- `FamilyOwnTorusStart` is the start with one constant. -/
theorem ownTorusStart_iff_const : FamilyOwnTorusStart ↔ FamilyTorusStartConst := by
  rw [ownTorusStart_iff]
  exact ⟨fun h g hg C hm o S F => (torusStartAt_iff_const C o).mp (h g hg C hm o S F),
    fun h g hg C hm o S F => (torusStartAt_iff_const C o).mpr (h g hg C hm o S F)⟩

/-- `FamilyOwnStart` is the start with one constant. -/
theorem ownStart_iff_torusStartConst : FamilyOwnStart ↔ FamilyTorusStartConst :=
  ownStart_iff_ownTorusStart.trans ownTorusStart_iff_const

/-- **The door with one constant**: `FamilyTorusStartConst` gives `JointExistenceWithGap`. -/
theorem jointExistenceWithGap_of_torusStartConst (h : FamilyTorusStartConst) : JointExistenceWithGap :=
  jointExistenceWithGap_of_ownTorusStart (ownTorusStart_iff_const.mpr h)

end YangMills.CentrelessDoors
