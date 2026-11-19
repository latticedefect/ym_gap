import YMGap.Z2Peierls
import YMGap.TorusWinding
import YMGap.TraceDoublingFour

/-!
# The `ℤ/2` gauge field in their library: its doubling defect stays above `(29/16) log 2` (2026-11-19)

## Where this comes from

Tom, 2026-11-19, "Yes, prove it" (the two-component counterexample to line A's start). Their `YM.Gauge` is any
closed subgroup of a unitary group, finite ones included, and their positivity of the torus partition function
(`TorusExtension.torus_positivity`) holds for every `Gauge`. This file puts the `ℤ/2` field of `Z2Vacua` and
`Z2Peierls` into their `YM.Wilson.partition`.

## What is here

* `Z2G`: the gauge structure `{1, −1} ⊂ U(1)`; `sig : ZMod 2 → Z2G.El`, a group isomorphism.
* **`probHaar_single`**: their Haar probability gives each element `1/2`.
* **`faceValue_sig`**: the face value of `sig ∘ s` is `sig` of the plaquette field `d1 s`; `price_sig`: the price
  is `0` or `2`.
* **`partition_eq`**: `partition Z2G m β = (1/2)^{4m⁴} · Zs m (e^{−2β})`.
* **`defect_nonneg`**: for every `Gauge` `G`, `log Z(m) − log Z(2m)/16 ≥ 0` (their positivity, in cube form).
* **`z2_defect_ge`**: if `24 · 486² · e^{−2β} ≤ 1/2`, then for every side `m`,
  `log Z(m) − log Z(2m)/16 ≥ (29/16) log 2` for `Z2G` at coupling `β`. The proof: `vacuum_bound`, `Peven_ge`, and the
  positivity of `Z2G` at the dual coupling `β* = −(1/2) log((1 − q)/(1 + q))`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.Z2Gauge

open YM YM.Lattice YM.Wilson MeasureTheory Finset Matrix YangMills.Z2Torus YangMills.Z2Poisson

/-! ## The group `{1, −1}` -/

lemma coe_neg_one : ((-1 : GaugeU 0) : Matrix (Fin (0 + 1)) (Fin (0 + 1)) ℂ) = -1 := by
  rfl

lemma neg_one_ne_one : (-1 : GaugeU 0) ≠ 1 := by
  intro h
  have := congrArg (fun u : GaugeU 0 => (u : Matrix (Fin (0 + 1)) (Fin (0 + 1)) ℂ) 0 0) h
  change (-1 : Matrix (Fin (0 + 1)) (Fin (0 + 1)) ℂ) 0 0 = (1 : Matrix (Fin (0 + 1)) (Fin (0 + 1)) ℂ) 0 0 at this
  simp at this
  norm_num at this

def z2sub : Subgroup (GaugeU 0) where
  carrier := {u | u = 1 ∨ u = -1}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro a b (rfl | rfl) (rfl | rfl) <;> simp
  inv_mem' := by
    rintro a (rfl | rfl) <;> simp

lemma isClosed_z2 : IsClosed (z2sub : Set (GaugeU 0)) := by
  have : (z2sub : Set (GaugeU 0)) = {1, -1} := by
    ext u; simp [z2sub]
  rw [this]
  exact (Set.toFinite _).isClosed

/-- **The gauge structure `{1, −1} ⊂ U(1)`.** -/
def Z2G : Gauge := ⟨0, z2sub, isClosed_z2⟩

lemma mem_Z2G (u : GaugeU 0) : u ∈ Z2G.imageGroup ↔ u = 1 ∨ u = -1 := Iff.rfl

def negEl : Z2G.El := ⟨-1, (mem_Z2G _).mpr (Or.inr rfl)⟩

/-- `ZMod 2 → {1, −1}`. -/
def sig (a : ZMod 2) : Z2G.El := if a = 0 then 1 else negEl

lemma negEl_ne_one : negEl ≠ 1 := by
  intro h; exact neg_one_ne_one (congrArg Subtype.val h)

lemma negEl_mul_self : negEl * negEl = 1 := by
  apply Subtype.ext
  show (-1 : GaugeU 0) * (-1) = 1
  rw [neg_mul_neg, mul_one]

lemma sig_add (a b : ZMod 2) : sig (a + b) = sig a * sig b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
  · simp [sig]
  · simp [sig]
  · simp [sig]
  · rw [show (1 + 1 : ZMod 2) = 0 from rfl]; simp [sig, negEl_mul_self]

lemma sig_inv (a : ZMod 2) : (sig a)⁻¹ = sig a := by
  rcases zmod2_cases a with rfl | rfl
  · simp [sig]
  · simp only [sig, one_ne_zero, if_false]
    exact inv_eq_of_mul_eq_one_left negEl_mul_self

lemma el_cases (u : Z2G.El) : u = 1 ∨ u = negEl := by
  rcases (mem_Z2G u.1).mp u.2 with h | h
  · left; exact Subtype.ext h
  · right; exact Subtype.ext h

lemma sig_bijective : Function.Bijective sig := by
  constructor
  · intro a b h
    rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
    · rfl
    · simp [sig] at h; exact absurd h.symm negEl_ne_one
    · simp [sig] at h; exact absurd h negEl_ne_one
    · rfl
  · intro u
    rcases el_cases u with rfl | rfl
    · exact ⟨0, by simp [sig]⟩
    · exact ⟨1, by simp [sig]⟩

instance : Fintype Z2G.El := Fintype.ofBijective sig sig_bijective

lemma price_sig (a : ZMod 2) : Z2G.price (sig a) = if a = 0 then 0 else 2 := by
  rcases zmod2_cases a with rfl | rfl
  · simp [sig]
  · show 1 - ((-1 : Matrix (Fin (0 + 1)) (Fin (0 + 1)) ℂ)).trace.re / ((0 + 1 : ℕ) : ℝ) = if (1 : ZMod 2) = 0 then 0 else 2
    rw [if_neg one_ne_zero, Matrix.trace_neg, Matrix.trace_one]
    simp
    norm_num

lemma univ_el : (univ : Finset Z2G.El) = {1, negEl} := by
  ext u; rcases el_cases u with rfl | rfl <;> simp

/-! ## Their Haar measure is uniform -/

theorem probHaar_single (u : Z2G.El) : Z2G.probHaar {u} = 1 / 2 := by
  have hsym : Z2G.probHaar {(1 : Z2G.El)} = Z2G.probHaar {negEl} := by
    have := measure_preimage_mul Z2G.probHaar negEl {negEl}
    have hpre : (fun h => negEl * h) ⁻¹' {negEl} = {(1 : Z2G.El)} := by
      ext h
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · intro hh
        have : negEl⁻¹ * (negEl * h) = negEl⁻¹ * negEl := by rw [hh]
        simpa using this
      · rintro rfl; simp
    rw [hpre] at this; exact this
  have htot : Z2G.probHaar {(1 : Z2G.El)} + Z2G.probHaar {negEl} = 1 := by
    rw [← measure_union (Set.disjoint_singleton.mpr (Ne.symm negEl_ne_one)) (measurableSet_singleton _)]
    have : ({(1 : Z2G.El)} ∪ {negEl} : Set Z2G.El) = Set.univ := by
      ext u; rcases el_cases u with rfl | rfl <;> simp
    rw [this, measure_univ]
  have h1 : Z2G.probHaar {(1 : Z2G.El)} = 1 / 2 := by
    rw [← hsym] at htot
    have : 2 * Z2G.probHaar {(1 : Z2G.El)} = 1 := by rw [two_mul]; exact htot
    rw [ENNReal.eq_div_iff (by norm_num) (by norm_num)]
    exact this
  rcases el_cases u with rfl | rfl
  · exact h1
  · rw [← hsym, h1]

/-! ## The face value -/

lemma faceValue_sig (m : Side) (s : Edge (Site m) → ZMod 2) (p : Face (Per m)) :
    faceValue (sig ∘ s) p = sig ((d1 m *ᵥ s) p) := by
  obtain ⟨x, ⟨⟨a, b⟩, hab⟩⟩ := p
  rw [d1_mulVec]
  simp only [faceValue, square, travel, Step.read, posDir, negDir, Step.used, Step.vec, Function.comp,
    if_true, if_false, Bool.false_eq_true]
  have e1 : x + step a + step b - step a = x + step b := by abel
  have e2 : x + step a + step b + -step a - step b = x := by abel
  rw [e1, e2, sig_inv, sig_inv, mul_one, sig_add, sig_add, sig_add]
  simp only [e]
  rw [show (Pi.single a 1 : Site m) = step a from rfl, show (Pi.single b 1 : Site m) = step b from rfl]
  group

lemma energy_sig (m : Side) (s : Edge (Site m) → ZMod 2) :
    energy (G := Z2G) (sig ∘ s) = 2 * wt (d1 m *ᵥ s) := by
  simp only [energy, faceValue_sig, price_sig]
  rw [sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul, mul_comm]
  rfl

/-- **Their partition function of `Z2G` is the explicit `ℤ/2` sum.** -/
theorem partition_eq (m : Side) (β : ℝ) :
    partition Z2G m β = (1 / 2) ^ (4 * m.val ^ 4) * Zs m (Real.exp (-2 * β)) := by
  unfold partition
  rw [integral_fintype (bare_integrable β)]
  have hpt : ∀ U : Config Z2G m, (prior Z2G m).real {U} = (1 / 2) ^ (4 * m.val ^ 4) := by
    intro U
    rw [Measure.real, prior, ← Set.univ_pi_singleton, Measure.pi_pi]
    simp only [probHaar_single, prod_const, card_univ, card_edge]
    rw [ENNReal.toReal_pow]
    norm_num
  simp only [hpt, smul_eq_mul, ← mul_sum]
  congr 1
  rw [Zs]
  refine Fintype.sum_equiv (Equiv.ofBijective (fun s : Edge (Site m) → ZMod 2 => sig ∘ s) ?_).symm _ _ ?_
  · constructor
    · intro s t h; funext l; exact sig_bijective.1 (congrFun h l)
    · intro U
      refine ⟨fun l => Classical.choose (sig_bijective.2 (U l)), ?_⟩
      funext l; exact Classical.choose_spec (sig_bijective.2 (U l))
  · intro U
    obtain ⟨s, rfl⟩ : ∃ s : Edge (Site m) → ZMod 2, sig ∘ s = U :=
      ⟨fun l => Classical.choose (sig_bijective.2 (U l)), funext fun l =>
        Classical.choose_spec (sig_bijective.2 (U l))⟩
    have hsymm : (Equiv.ofBijective (fun s : Edge (Site m) → ZMod 2 => sig ∘ s) ⟨fun s t h => funext fun l =>
        sig_bijective.1 (congrFun h l), fun U => ⟨fun l => Classical.choose (sig_bijective.2 (U l)),
          funext fun l => Classical.choose_spec (sig_bijective.2 (U l))⟩⟩).symm (sig ∘ s) = s :=
      (Equiv.ofBijective _ _).symm_apply_apply s
    rw [hsymm, bare, energy_sig, ← Real.exp_nat_mul]
    congr 1
    ring

/-! ## Positivity in cube form, for every `Gauge` -/

theorem defect_nonneg (G : Gauge) (m : Side) {β : ℝ} (hβ : 0 ≤ β) :
    0 ≤ Real.log (partition G m β) - Real.log (partition G (2 * m) β) / 16 := by
  have h := TraceDoublingFour.delta_nonneg (TorusExtension.torus_positivity G β hβ) (fun _ : Fin 4 => (m : ℕ))
  rw [TraceDoublingFour.delta_eq, Fintype.card_fin] at h
  have h2 : (fun j : Fin 4 => 2 * (fun _ : Fin 4 => (m : ℕ)) j) = fun _ => ((2 * m : Side) : ℕ) := by
    funext j; simp [PNat.mul_coe]
  rw [h2, TorusWinding.torusL_cube, TorusWinding.torusL_cube] at h
  norm_num at h
  linarith

/-! ## The bound -/

lemma Zs_pos' (m : Side) {q : ℝ} (hq : 0 < q) : 0 < Zs m q := Zs_pos m hq

/-- **The doubling defect of the `ℤ/2` field stays above `(29/16) log 2`.** -/
theorem z2_defect_ge (m : Side) {β : ℝ} (hβ : 0 < β)
    (hsmall : 24 * ((486 : ℝ) ^ 2 * Real.exp (-2 * β)) ≤ 1 / 2) :
    (29 / 16) * Real.log 2 ≤ Real.log (partition Z2G m β) - Real.log (partition Z2G (2 * m) β) / 16 := by
  set q := Real.exp (-2 * β) with hqdef
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := by
    rw [hqdef, ← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
  set r := (1 - q) / (1 + q) with hrdef
  have hr0 : 0 < r := div_pos (by linarith) (by linarith)
  have hr1 : r < 1 := by rw [hrdef, div_lt_one (by linarith)]; linarith
  set βs := -(Real.log r) / 2 with hβs
  have hβs0 : 0 ≤ βs := by
    have : Real.log r < 0 := Real.log_neg hr0 hr1
    rw [hβs]; linarith
  have hrβ : Real.exp (-2 * βs) = r := by
    rw [hβs, show -2 * (-Real.log r / 2) = Real.log r by ring, Real.exp_log hr0]
  -- the defect is that of `Zs`
  have hcancel : ∀ y : ℝ, 0 < y → ∀ γ : ℝ, Real.exp (-2 * γ) = y →
      Real.log (partition Z2G m γ) - Real.log (partition Z2G (2 * m) γ) / 16
        = Real.log (Zs m y) - Real.log (Zs (2 * m) y) / 16 := by
    intro y hy γ hγ
    rw [partition_eq, partition_eq, hγ]
    have hV2 : (2 * m : Side).val ^ 4 = 16 * m.val ^ 4 := by simp [PNat.mul_coe]; ring
    rw [hV2, Real.log_mul (by positivity) (Zs_pos m hy).ne', Real.log_mul (by positivity) (Zs_pos _ hy).ne',
      Real.log_pow, Real.log_pow]
    push_cast; ring
  rw [hcancel q hq0 β rfl]
  have hvac := vacuum_bound m hq0 hq1
  have hdual : 0 ≤ Real.log (Zs m r) - Real.log (Zs (2 * m) r) / 16 := by
    rw [← hcancel r hr0 βs hrβ]; exact defect_nonneg Z2G m hβs0
  have hPe := Peven_ge m hq0 (by nlinarith [Real.exp_pos (-2 * β)])
  have hPe' : 1 / 2 ≤ Peven m q := by linarith
  have hlog : Real.log (1 / 2) ≤ Real.log (Peven m q) := Real.log_le_log (by norm_num) hPe'
  rw [one_div, Real.log_inv] at hlog
  linarith

end YangMills.Z2Gauge
