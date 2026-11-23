import YMGap.TwoComponent
import YMGap.FluxCost
import YMGap.PeriodRate

/-!
# The period rate is false for `SO(3) × ℤ/2` (2026-11-22)

Tom, 2026-11-22: "Prove the refutation" (of `FamilyPeriodRate` as stated, asked of every simple `GaugeGroup`; the
reason `PeriodRateConnected` asks it of connected groups).

**The argument.**
* The centre element `ε = Φ(1, −1)` of `SO(3) × ℤ/2` has order 2 and acts on the `ℤ/2` factor only. So the
  partition function with `ε` on a sheet factors like `TwoComponent.partition_eq₂`, the twist landing on the `ℤ/2`
  part (`twistZ₂_eq`).
* For the `ℤ/2` field the twisted sum is `Σ_s q^{|d1 s + c|}` with `c` the sheet (`twistZ_sheet_eq`), a translate of
  `Z2Torus.cotorus`: closed, with odd flux through a coordinate torus (`cotorusAt_mem_kerM`,
  `cotorusAt_dot_torus`). Every twisted plaquette field is then closed with odd flux, and Peierls
  (`Z2Torus.oddSum_le`, `G_le`) bounds the twisted sum by `|ker d1| · G · closedSum`; the untwisted sum is at least
  `8 · 2^V · Peven · closedSum` (`Zs_lower` with `closedSum_eq`). So the ratio is at most `G/Peven ≤ 8 C y`,
  uniformly in the volume (`ZsTw_le_mul`).
* `FluxCost.timeDefect_ge` turns that into the time defect at the torus's own period:
  `P(n) ≥ log 2 − log(1 + Z_tw/Z) ≥ log(4/3)` at every coupling `β ≥ 30`, on every torus (`periodDefect₂_ge`).
* Their family for `SO(3) × ℤ/2` has coupling above `30` everywhere, and its periods grow; `FamilyPeriodRate` asks
  `P ≤ e^{−Δ·period} → 0`. **`not_periodRate : ¬ FamilyPeriodRate`.**

**What it means.** The one statement of `PeriodRateConnected` has to be asked of connected groups: the degenerate
vacua of a discrete part keep the thermal state at the torus's own period mixed (two flux sectors of the sheet carry
equal weight, so the Rényi-2 entropy stays at least `log(4/3)`). The terminal itself is not touched: a deconfined
`ℤ/2` field is gapped in infinite volume, and the degeneracy lives on the torus.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

/-! ## 1. The translated co-tori -/

namespace YangMills.Z2Torus

open YM YM.Lattice Finset Matrix YangMills.Z2Poisson

variable (n : Side)

/-- **The co-torus of type `q` through `b`**: the faces of type `q` whose `q`-coordinates are those of `b`. -/
def cotorusAt (q : PlaqAxes) (b : Site n) : Face (Per n) → ZMod 2 := fun p =>
  if p.2 = q ∧ ∀ c, InQ c q → p.1 c = b c then 1 else 0

/-- **The translated co-tori are closed.** -/
theorem cotorusAt_mem_kerM (q : PlaqAxes) (b : Site n) : d2 n *ᵥ cotorusAt n q b = 0 := by
  funext c
  obtain ⟨x, m⟩ := c
  rw [d2_mulVec, Pi.zero_apply]
  refine sum_eq_zero fun r _ => ?_
  split_ifs with hm
  · rfl
  · simp only [cotorusAt]
    by_cases hr : r = q
    · subst hr
      have h3 := (thirdAx_spec m r hm).2
      have hsame : (∀ c, InQ c r → (x + e n (thirdAx m r)) c = b c) ↔ ∀ c, InQ c r → x c = b c := by
        refine forall_congr' fun c => imp_congr_right fun hc => ?_
        have : c ≠ thirdAx m r := by rintro rfl; exact h3 hc
        simp [e_apply_ne n this]
      simp only [true_and, hsame]
      split_ifs <;> decide
    · simp [hr]

/-- **A translated co-torus meets the torus of its type once.** -/
theorem cotorusAt_dot_torus (q : PlaqAxes) (b : Site n) : cotorusAt n q b ⬝ᵥ torus n q 0 = 1 := by
  rw [dotProduct_comm, dot_torus]
  rw [sum_eq_single (fun c => if InQ c q then b c else 0)]
  · have hP : Plane n q 0 (fun c => if InQ c q then b c else 0) := fun c hc => by simp [hc]
    rw [if_pos hP]
    simp only [cotorusAt, true_and]
    rw [if_pos fun c hc => by simp [hc]]
  · intro x _ hx
    simp only [cotorusAt, true_and]
    split_ifs with h1 h2
    · exfalso; apply hx; funext c
      by_cases hc : InQ c q
      · simp [hc, h2 c hc]
      · simp only [hc, if_false]; simpa using h1 c hc
    · rfl
    · rfl
  · simp

/-- **The twisted `ℤ/2` sum**: `Σ_s q^{|d1 s + c|}`. -/
def ZsTw (q : ℝ) (c : Face (Per n) → ZMod 2) : ℝ := ∑ s : Edge (Site n) → ZMod 2, q ^ wt (d1 n *ᵥ s + c)

/-- **A closed twist with odd flux sends every twisted field to the odd closed fields.** -/
theorem ZsTw_le_odd {q₀ : PlaqAxes} {c : Face (Per n) → ZMod 2} (hc : d2 n *ᵥ c = 0)
    (hflux : torus n q₀ 0 ⬝ᵥ c = 1) {y : ℝ} (hy : 0 ≤ y) :
    ZsTw n y c ≤ ((kerM (d1 n)).card : ℝ) * ∑ ω ∈ oddSet n q₀, y ^ wt ω := by
  unfold ZsTw
  rw [sum_comp_range (d1 n) (fun w => y ^ wt (w + c))]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [← sum_image (f := fun ω => y ^ wt ω) (g := fun u => u + c) (fun u _ v _ huv => add_right_cancel huv)]
  refine sum_le_sum_of_subset_of_nonneg ?_ fun ω _ _ => pow_nonneg hy _
  intro ω hω
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hω
  obtain ⟨s, -, rfl⟩ := mem_image.mp hu
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
  · rw [mulVec_add, d2_d1, hc, add_zero]
  · rw [dotProduct_add, hflux, dotProduct_mulVec, ← mulVec_transpose, torus_mem_kerT, zero_dotProduct, zero_add]

/-- **The untwisted sum from below**: `Zs ≥ 8 · 2^V · evenSum` (`Zs_lower` with `closedSum_eq`). -/
theorem Zs_ge_even {q : ℝ} (hq : 0 < q) (hq1 : q < 1) :
    8 * 2 ^ (n.val ^ 4) * evenSum n q ≤ Zs n q := by
  set r := (1 - q) / (1 + q) with hr
  set V := n.val ^ 4 with hV
  set X : ℝ := 2 ^ V with hXdef
  have hX : 0 < X := by positivity
  set K : ℝ := ((kerM (d1 n)).card : ℝ) with hKdef
  have hK : 0 < K := card_kerM_d1_pos n
  set R : ℝ := (1 + r) ^ (6 * V) with hRdef
  have hR : 0 < R := pow_pos (one_add_dual_pos hq.le hq1) _
  have hX2 : (2 : ℝ) ^ (2 * V) = X ^ 2 := by rw [hXdef, ← pow_mul, mul_comm]
  set C := closedSum n q with hC
  have hcl : K * X ^ 2 * Zs n r = K * R * C := by
    have := closedSum_eq n hq.le hq1; rw [card_kerM_d2, card_kerT_d2_eq, hX2] at this; exact this
  have hZr : Zs n r = R * C / X ^ 2 := by
    field_simp
    have h := hcl
    rw [show K * X ^ 2 * Zs n r = K * (X ^ 2 * Zs n r) by ring, show K * R * C = K * (R * C) by ring] at h
    have := mul_left_cancel₀ hK.ne' h
    linarith
  have hlow := Zs_lower n hq hq1
  have h3 : (2 : ℝ) ^ (3 + 3 * V) = 8 * X ^ 3 := by rw [pow_add, hXdef, ← pow_mul, mul_comm V 3]; norm_num
  have hC0 : 0 < C := closedSum_pos n hq
  have hPC : Peven n q * C = evenSum n q := by rw [Peven, div_mul_cancel₀ _ hC0.ne']
  rw [h3, hZr] at hlow
  have hlow' : R * (8 * X * (Peven n q * C)) ≤ R * Zs n q := by
    have e : 8 * X ^ 3 * Peven n q * (R * C / X ^ 2) = R * (8 * X * (Peven n q * C)) := by
      field_simp
    linarith
  have := le_of_mul_le_mul_left hlow' hR
  rw [hPC] at this
  linarith

/-- **The twisted sum against the untwisted one**: for a closed twist with odd flux through a coordinate torus,
`ZsTw ≤ (G/Peven) · Zs`, uniformly in the volume. -/
theorem ZsTw_le_mul {q₀ : PlaqAxes} {c : Face (Per n) → ZMod 2} (hc : d2 n *ᵥ c = 0)
    (hflux : torus n q₀ 0 ⬝ᵥ c = 1) {y : ℝ} (hy : 0 < y) (hy1 : y < 1) :
    ZsTw n y c ≤ G n q₀ y / Peven n y * Zs n y := by
  have h1 := ZsTw_le_odd n hc hflux hy.le
  have h2 := oddSum_le n q₀ hy.le
  have hK : ((kerM (d1 n)).card : ℝ) ≤ 8 * 2 ^ (n.val ^ 4) := by
    have := card_kerM_d1_le' n; rw [two_pow_V3] at this; exact this
  have hG0 : 0 ≤ G n q₀ y := sum_nonneg fun γ _ => pow_nonneg hy.le _
  have hC0 := closedSum_pos n hy
  have hPe := Peven_pos n hy
  have hZ := Zs_ge_even n hy hy1
  have hE : evenSum n y = Peven n y * closedSum n y := by rw [Peven, div_mul_cancel₀ _ hC0.ne']
  calc ZsTw n y c ≤ ((kerM (d1 n)).card : ℝ) * (G n q₀ y * closedSum n y) :=
        h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
    _ ≤ 8 * 2 ^ (n.val ^ 4) * (G n q₀ y * closedSum n y) :=
        mul_le_mul_of_nonneg_right hK (mul_nonneg hG0 hC0.le)
    _ = G n q₀ y / Peven n y * (8 * 2 ^ (n.val ^ 4) * evenSum n y) := by
        rw [hE]; field_simp
    _ ≤ G n q₀ y / Peven n y * Zs n y := mul_le_mul_of_nonneg_left hZ (div_nonneg hG0 hPe.le)

end YangMills.Z2Torus

/-! ## 2. The twisted `ℤ/2` field on their lattice, and `SO(3) × ℤ/2` -/

namespace YangMills.PeriodRateRefuted

open YM YM.Lattice YM.Wilson YM.Slice MeasureTheory Finset Matrix
open YangMills.Z2Torus YangMills.Z2Poisson YangMills.Z2Gauge YangMills.TwoComponent YangMills.FluxSectors
  YangMills.TomboulisYaffe YangMills.SliceGaussLaw

/-- The face type of the sheet of the flat axis `i`: `{i, time}`. -/
def qSheet (i : Flat YM.timeAxis) : PlaqAxes := ⟨(i.val, YM.timeAxis), lt_of_le_of_ne (Fin.le_last _) i.2⟩

/-- The base point of the sheet: `x_time = −1`, `x_i = s`. -/
def bSheet (m : Side) (i : Flat YM.timeAxis) (s : Per m) : Site m :=
  fun c => if c = YM.timeAxis then -1 else if c = i.val then s else 0

/-- **The sheet twist of the `ℤ/2` field is the translated co-torus.** -/
lemma sheetTwist_neg (m : Side) (i : Flat YM.timeAxis) (s : Per m) (p : Face (Per m)) :
    sheetTwist (G := Z2G) (n := m) YM.timeAxis negEl i s p = sig (cotorusAt m (qSheet i) (bSheet m i s) p) := by
  have hit : i.val ≠ YM.timeAxis := i.2
  have hiff : (p.2 = qSheet i ∧ ∀ c, InQ c (qSheet i) → p.1 c = bSheet m i s c)
      ↔ (p.1 YM.timeAxis = -1 ∧ p.1 i.val = s) ∧ p.2.val = (i.val, YM.timeAxis) := by
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨⟨?_, ?_⟩, by rw [h1]; rfl⟩
      · have := h2 YM.timeAxis (Or.inr rfl); simpa [bSheet] using this
      · have := h2 i.val (Or.inl rfl); simpa [bSheet, hit] using this
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨Subtype.ext h3, fun c hc => ?_⟩
      simp only [InQ, qSheet] at hc
      rcases hc with rfl | rfl
      · simp [bSheet, hit, h2]
      · simp [bSheet, h1]
  unfold sheetTwist cotorusAt
  by_cases h : (p.1 YM.timeAxis = -1 ∧ p.1 i.val = s) ∧ p.2.val = (i.val, YM.timeAxis)
  · rw [if_pos h.1, if_pos h.2, if_pos (hiff.mpr h)]
    have : negEl⁻¹ = negEl := by
      rw [inv_eq_iff_mul_eq_one]; exact negEl_mul_self
    rw [this]; rfl
  · rw [if_neg (fun h' => h (hiff.mp h'))]
    have hs0 : sig 0 = 1 := rfl
    rw [hs0]
    by_cases h1 : p.1 YM.timeAxis = -1 ∧ p.1 i.val = s
    · rw [if_pos h1, if_neg (fun h2 => h ⟨h1, h2⟩)]
      have hlt := p.2.2
      rw [if_neg]
      intro h3
      rw [h3] at hlt
      exact absurd (lt_of_lt_of_le hlt (Fin.le_last _)) (lt_irrefl _)
    · rw [if_neg h1]

lemma twEnergy_sig (m : Side) (i : Flat YM.timeAxis) (s : Per m) (σ : Edge (Site m) → ZMod 2) :
    twEnergy (G := Z2G) (n := m) (sheetTwist YM.timeAxis negEl i s) (sig ∘ σ)
      = 2 * wt (d1 m *ᵥ σ + cotorusAt m (qSheet i) (bSheet m i s)) := by
  simp only [twEnergy, faceValue_sig, sheetTwist_neg, ← sig_add, price_sig]
  rw [sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul, mul_comm]
  congr 2
  unfold wt
  congr 1
  ext p
  simp [add_comm]

/-- **Their twisted partition function of `Z2G` is the twisted `ℤ/2` sum.** -/
theorem twistZ_sheet_eq (m : Side) (i : Flat YM.timeAxis) (s : Per m) (β : ℝ) :
    twistZ (G := Z2G) (n := m) (sheetTwist YM.timeAxis negEl i s) β
      = (1 / 2) ^ (4 * m.val ^ 4) * ZsTw m (Real.exp (-2 * β)) (cotorusAt m (qSheet i) (bSheet m i s)) := by
  unfold twistZ
  rw [integral_fintype Integrable.of_finite]
  have hpt : ∀ U : Config Z2G m, (prior Z2G m).real {U} = (1 / 2) ^ (4 * m.val ^ 4) := by
    intro U
    rw [Measure.real, prior, ← Set.univ_pi_singleton, Measure.pi_pi]
    simp only [probHaar_single, prod_const, card_univ, card_edge]
    rw [ENNReal.toReal_pow]
    norm_num
  simp only [hpt, smul_eq_mul, ← mul_sum]
  congr 1
  rw [ZsTw]
  have hbij : Function.Bijective (fun σ : Edge (Site m) → ZMod 2 => sig ∘ σ) :=
    ⟨fun σ t h => funext fun l => sig_bijective.1 (congrFun h l),
      fun U => ⟨fun l => Classical.choose (sig_bijective.2 (U l)),
        funext fun l => Classical.choose_spec (sig_bijective.2 (U l))⟩⟩
  refine Fintype.sum_equiv (Equiv.ofBijective _ hbij).symm _ _ ?_
  intro U
  obtain ⟨σ, rfl⟩ := hbij.2 U
  dsimp only
  rw [show (Equiv.ofBijective _ hbij).symm (sig ∘ σ) = σ from (Equiv.ofBijective _ hbij).symm_apply_apply σ,
    twEnergy_sig, ← Real.exp_nat_mul]
  congr 1
  ring

/-- **The centre element `ε = Φ(1, −1)`.** -/
def eps : G₂.El := Phi (1, negEl)

lemma z2_comm (a b : Z2G.El) : a * b = b * a := by
  rcases el_cases a with rfl | rfl <;> rcases el_cases b with rfl | rfl <;> simp

lemma eps_central : ∀ h : G₂.El, eps * h = h * eps := by
  intro h
  obtain ⟨x, rfl⟩ := Phi_surjective h
  rw [eps, ← map_mul, ← map_mul]
  congr 1
  exact Prod.ext (by simp) (z2_comm _ _)

lemma eps_sq : eps ^ 2 = 1 := by
  rw [eps, ← map_pow, sq, Prod.mk_mul_mk, one_mul, negEl_mul_self]
  exact map_one Phi

lemma sheetTwist_eps (m : Side) (i : Flat YM.timeAxis) (s : Per m) (p : Face (Per m)) :
    sheetTwist (G := G₂) (n := m) YM.timeAxis eps i s p
      = Phi (1, sheetTwist (G := Z2G) (n := m) YM.timeAxis negEl i s p) := by
  unfold sheetTwist
  split_ifs
  · rw [eps, ← map_inv, Prod.inv_mk, inv_one]
  · rfl
  · exact (map_one Phi).symm
  · exact (map_one Phi).symm

lemma twEnergy_Psi (m : Side) (i : Flat YM.timeAxis) (s : Per m) (x : Config SO m × Config Z2G m) :
    twEnergy (G := G₂) (n := m) (sheetTwist YM.timeAxis eps i s) (Psi m x)
      = energy x.1 + 4 / 7 * twEnergy (G := Z2G) (n := m) (sheetTwist YM.timeAxis negEl i s) x.2 := by
  simp only [twEnergy, energy]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [sheetTwist_eps, show Psi m x = fun e => Phi (x.1 e, x.2 e) from rfl,
    faceValue_hom Phi (fun e => (x.1 e, x.2 e)) p, faceValue_pair, ← map_mul, Prod.mk_mul_mk, one_mul,
    price_Phi]

/-- **The twisted partition function of `SO(3) × ℤ/2` factors**, the twist on the `ℤ/2` part. -/
theorem twistZ₂_eq (m : Side) (i : Flat YM.timeAxis) (s : Per m) (β : ℝ) :
    twistZ (G := G₂) (n := m) (sheetTwist YM.timeAxis eps i s) β
      = partition SO m β * twistZ (G := Z2G) (n := m) (sheetTwist YM.timeAxis negEl i s) (4 / 7 * β) := by
  have hΨ := measurePreserving_Psi m
  have hcont : Continuous fun U : Config G₂ m =>
      Real.exp (-β * twEnergy (G := G₂) (n := m) (sheetTwist YM.timeAxis eps i s) U) :=
    Real.continuous_exp.comp (continuous_const.mul (twEnergy_cont _))
  unfold twistZ partition
  rw [← hΨ.map_eq, integral_map hΨ.measurable.aemeasurable hcont.aestronglyMeasurable]
  have hpt : ∀ x : Config SO m × Config Z2G m,
      Real.exp (-β * twEnergy (G := G₂) (n := m) (sheetTwist YM.timeAxis eps i s) (Psi m x))
        = bare β x.1 * Real.exp (-(4 / 7 * β) * twEnergy (G := Z2G) (n := m)
            (sheetTwist YM.timeAxis negEl i s) x.2) := by
    intro x
    rw [twEnergy_Psi, bare, ← Real.exp_add]
    congr 1
    ring
  simp_rw [hpt]
  exact integral_prod_mul (fun U => bare β U)
    (fun V => Real.exp (-(4 / 7 * β) * twEnergy (G := Z2G) (n := m) (sheetTwist YM.timeAxis negEl i s) V))

lemma sheetTwist_one {G : Gauge} (m : Side) (i : Flat YM.timeAxis) (s : Per m) :
    sheetTwist (G := G) (n := m) YM.timeAxis 1 i s = fun _ => 1 := by
  funext p
  unfold sheetTwist
  split_ifs <;> simp

/-- **The no-flux trace of `SO(3) × ℤ/2` for `ε`**: `Z₀ = (Z + Z_tw)/2`. -/
lemma noFluxZ₂_eq (m : Side) (i : Flat YM.timeAxis) (s : Per m) (β : ℝ) :
    FluxCost.noFluxZ (q := 2) (G := G₂) (n := m) β eps i s
      = (partition G₂ m β + twistZ (G := G₂) (n := m) (sheetTwist YM.timeAxis eps i s) β) / 2 := by
  unfold FluxCost.noFluxZ
  rw [show (∑ k : ZMod 2, twistZ (G := G₂) (n := m) (sheetTwist YM.timeAxis (eps ^ k.val) i s) β)
      = ∑ k : Fin 2, twistZ (G := G₂) (n := m) (sheetTwist YM.timeAxis (eps ^ k.val) i s) β from rfl,
    Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, sheetTwist_one, twistZ_one]
  push_cast
  ring

/-! ## 3. The time defect at the torus's own period stays above `log(4/3)` -/

lemma small_y {β : ℝ} (hβ : 30 ≤ β) : (486 : ℝ) ^ 2 * Real.exp (-2 * (4 / 7 * β)) ≤ 1 / 50 := by
  have h1 : Real.exp (-2 * (4 / 7 * β)) ≤ Real.exp (-34) := Real.exp_le_exp.mpr (by linarith)
  have h2 : Real.exp (-34) ≤ 1 / 20000000 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num), one_div, inv_inv]
    have h3 : (2.7 : ℝ) ^ 34 ≤ Real.exp 1 ^ 34 :=
      pow_le_pow_left₀ (by norm_num) (Real.exp_one_gt_d9.le.trans' (by norm_num)) _
    rw [← Real.exp_nat_mul] at h3
    norm_num at h3
    linarith
  nlinarith [Real.exp_pos (-2 * (4 / 7 * β))]

/-- **The `ε`-twisted partition function is at most half the untwisted one**, at every `β ≥ 30`, on every torus. -/
theorem twistZ₂_le_half (m : Side) (i : Flat YM.timeAxis) (s : Per m) {β : ℝ} (hβ : 30 ≤ β) :
    twistZ (G := G₂) (n := m) (sheetTwist YM.timeAxis eps i s) β ≤ partition G₂ m β / 2 := by
  set y := Real.exp (-2 * (4 / 7 * β)) with hy
  have hy0 : 0 < y := Real.exp_pos _
  have hy1 : y < 1 := by rw [hy, ← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
  have hCy := small_y hβ
  rw [← hy] at hCy
  have hc := cotorusAt_mem_kerM m (qSheet i) (bSheet m i s)
  have hfl := cotorusAt_dot_torus m (qSheet i) (bSheet m i s)
  have hT := ZsTw_le_mul m hc (by rw [dotProduct_comm]; exact hfl) hy0 hy1
  have hG := G_le m (qSheet i) hy0.le (by linarith)
  have hP := Peven_ge m hy0 (by linarith)
  have hPe := Peven_pos m hy0
  have hZs := Zs_pos m hy0
  have hratio : G m (qSheet i) y / Peven m y ≤ 1 / 2 := by
    rw [div_le_iff₀ hPe]
    nlinarith
  have hZtw : ZsTw m y (cotorusAt m (qSheet i) (bSheet m i s)) ≤ Zs m y / 2 := by
    calc _ ≤ G m (qSheet i) y / Peven m y * Zs m y := hT
      _ ≤ 1 / 2 * Zs m y := mul_le_mul_of_nonneg_right hratio hZs.le
      _ = Zs m y / 2 := by ring
  rw [twistZ₂_eq, partition_eq₂, twistZ_sheet_eq, Z2Gauge.partition_eq, ← hy]
  have hSO := partition_pos (G := SO) (n := m) β
  have hh : (0 : ℝ) < (1 / 2) ^ (4 * m.val ^ 4) := by positivity
  calc partition SO m β * ((1 / 2) ^ (4 * m.val ^ 4) * ZsTw m y (cotorusAt m (qSheet i) (bSheet m i s)))
      ≤ partition SO m β * ((1 / 2) ^ (4 * m.val ^ 4) * (Zs m y / 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hZtw hh.le) hSO.le
    _ = partition SO m β * ((1 / 2) ^ (4 * m.val ^ 4) * Zs m y) / 2 := by ring

/-- **The time defect of `SO(3) × ℤ/2` at the torus's own period is at least `log(4/3)`**, at every `β ≥ 30`, on
every torus: the two flux sectors of a sheet carry comparable weight. -/
theorem periodDefect₂_ge (m : Side) {β : ℝ} (hβ : 30 ≤ β) :
    Real.log (4 / 3) ≤ SliceDoubling.defect (G := G₂) (n := m) YM.timeAxis β (m : ℕ) := by
  let i : Flat YM.timeAxis := ⟨0, by decide⟩
  have h := FluxCost.timeDefect_ge (q := 2) (G := G₂) (n := m) (by linarith) eps_central eps_sq i 0
  have hside : (periodZ (G := G₂) (n := m) YM.timeAxis β (m : ℕ)).re = partition G₂ m β := by
    rw [show ((m : ℕ)) = m.val from rfl, periodZ_side, Complex.ofReal_re]
  unfold SliceDoubling.defect
  rw [hside]
  rw [noFluxZ₂_eq] at h
  have hZ := partition_pos (G := G₂) (n := m) β
  have hTw := twistZ₂_le_half m i 0 hβ
  have hTw0 := FluxCost.twistZ_pos (G := G₂) (n := m) (sheetTwist YM.timeAxis eps i 0) β
  have hZ0 : (partition G₂ m β + twistZ (G := G₂) (n := m) (sheetTwist YM.timeAxis eps i 0) β) / 2
      ≤ 3 / 4 * partition G₂ m β := by linarith
  have hlog : Real.log ((partition G₂ m β + twistZ (G := G₂) (n := m) (sheetTwist YM.timeAxis eps i 0) β) / 2)
      ≤ Real.log (3 / 4 * partition G₂ m β) := Real.log_le_log (by positivity) hZ0
  rw [Real.log_mul (by norm_num) hZ.ne'] at hlog
  have h43 : Real.log (4 / 3) = -Real.log (3 / 4) := by
    rw [show (4 / 3 : ℝ) = (3 / 4)⁻¹ by norm_num, Real.log_inv]
  linarith

/-! ## 4. The refutation -/

/-- **`FamilyPeriodRate` is false.** `SO(3) × ℤ/2` is a simple `GaugeGroup`; their construction returns a family
for it with coupling above `30` on every lattice; its time defect at the torus's own period stays above `log(4/3)`
while the period rate asks `e^{−Δ·period} → 0`. -/
theorem not_periodRate : ¬ FamilyPeriodRate := by
  intro h
  obtain ⟨C, hpen, hm, -, hord⟩ := YangMills.constructed.{0, 0} gauge₂ isSimple₂ 1 one_pos
  obtain ⟨q, S, F, -⟩ := hord YM.Extraction.Order.full
  obtain ⟨Δ, hΔ, hev⟩ := h gauge₂ isSimple₂ C hm _ S F
  have hbar := ReferenceCoupling.final_bar_gt F
  have hslope := YM.Gauge.slopeConstant_pos (GaugeGroup.coreSimple isSimple₂)
  have hβ : ∀ N p, 30 ≤ C.beta N p := by
    intro N p
    have hb := (hm.wilson.represents N p N le_rfl).band.1
    have hs := MixingExponent.scale_nonneg C N
    have hhat := MixingExponent.hatBeta_eq C N
    show 30 ≤ C.path.β N p N
    rw [hhat] at hb
    nlinarith
  obtain ⟨P₀, hP₀⟩ := exists_nat_gt (2 / Δ)
  have hfin : ∀ᶠ x in (YM.Extraction.Order.full.refine q).fuse, False := by
    filter_upwards [hev, YangMills.eventually_period_ge C _ P₀] with x hx hp
    have hD := periodDefect₂_ge (C.side x.1 x.2) (hβ x.1 x.2)
    have hper : (P₀ : ℝ) ≤ (((C.S.period x.2 : ℕ+) : ℕ) : ℝ) := by exact_mod_cast hp
    have h2 : 2 < Δ * (((C.S.period x.2 : ℕ+) : ℕ) : ℝ) := by
      have := (div_lt_iff₀ hΔ).mp hP₀
      nlinarith
    have he : Real.exp (-(Δ * (((C.S.period x.2 : ℕ+) : ℕ) : ℝ))) < Real.exp (-2) :=
      Real.exp_lt_exp.mpr (by linarith)
    have hl : Real.exp (-2) < Real.log (4 / 3) := by
      have h1 : 1 / 4 ≤ Real.log (4 / 3) := by
        have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 4 / 3)
        norm_num at this ⊢
        linarith
      have h3 : 4 < Real.exp 2 := by
        have h4 : (2.7 : ℝ) ^ 2 ≤ Real.exp 1 ^ 2 :=
          pow_le_pow_left₀ (by norm_num) (Real.exp_one_gt_d9.le.trans' (by norm_num)) _
        rw [← Real.exp_nat_mul] at h4
        norm_num at h4
        linarith
      have h5 : Real.exp (-2) < 1 / 4 := by
        rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
        norm_num
        linarith
      linarith
    have hpd : periodDefect C x = SliceDoubling.defect (G := G₂) (n := C.side x.1 x.2) YM.timeAxis
        (C.beta x.1 x.2) ((C.side x.1 x.2 : ℕ+) : ℕ) := rfl
    linarith
  obtain ⟨x, hx⟩ := hfin.exists
  exact hx

end YangMills.PeriodRateRefuted
