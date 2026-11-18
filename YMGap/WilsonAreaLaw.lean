import YMGap.KanazawaEndgame
import YMGap.VortexDecay
import YMGap.LatticeBridge
import YMGap.FluxCost

/-!
# The area law for Wilson loops along the family, from the vortex area law (2026-11-18)

Tom, 2026-11-18: "we have the area law join it".

## What was there

* `VortexDecay.VortexArea` (another session, the same day): along the family, on its own torus and its double, for
  every sheet, the mean vortex deficit `Φ = phiAt` is at most `K e^{−ρL²}`, `L` the physical side: the confinement
  criterion, stated on their lattice (`twistZ` of the 't Hooft sheet over their `partition`). With `NoFluxDecay` it
  reaches the terminal (`jointExistenceWithGap_of_halves`). Open.
* `KanazawaEndgame.tomboulis_yaffe`: `|⟨W(R × T)⟩| ≤ ((d²)^{RT/n²} + 1) (1 − ⟨F⁰[V]⟩)^{RT/n²}` on the public lattice,
  every gauge group, with `⟨F⁰⟩` the mean of our vortex observables `vortexObs` (public `twistedEnergy`). Proved.
* Not joined: the two deficits live on the two lattices, and nothing said they are one number.
* Their library (`YM/`) has no Wilson loop and no area law (the assessment's open item 4,
  `docs/OPENAI_SUBMISSION.md` §4). The other area statements here are other things: `ReplicaArea` and `KreinPencil`
  (Gram determinants of two copies, equivalent to the one-scale inequality), `WilsonSelection` and `RectangleSpans`
  (the order of vanishing in `β`, constant growing with the volume), `ZeroCoupling` (`β = 0`).

## What is here

* **`vortexDeficit_eq_public`**: their `TomboulisYaffe.vortexDeficit` at the sheet `s` is `1 − Re ⟨F⁰[V]⟩` for our
  sheet at `xᵢ = s`, time `0`. Through `integral_vortexObs_eq` (`⟨O[n]⟩ = Z_twisted(n)/Z`), `LatticeBridge`
  (`twistedPartition_eq_twistZ`, `zpow_sheetInt`), `sheetInt_eq` (their sheet at time `−1` is `−m` times ours: the
  plaquettes are oriented with the smaller axis first, `Directions`), the move to time `0` (`sheet_succ`,
  `twistedPartition_add_coboundary`), the power read modulo `q` (`twistedEnergy_congr`), and `k ↦ −k` in the sum.
* **`wilson_le_vortexDeficit`**: the inequality in their deficit, at every corner (`integral_rect_corner`), and for
  `q' = 0 < p` by exchanging the sides (`loopValue_symm`): every rectangle of the plane but the whole plane.
* `FamilyWilsonArea C o i`: the area law for Wilson loops along the family, a string tension `σ > 0` and a constant
  `K` with `|⟨W(R × T)⟩| ≤ K e^{−σ (aR)(aT)}` eventually, every corner, every such rectangle.
* **`familyWilsonArea_of_vortexArea`**: `VortexArea C o D` gives `FamilyWilsonArea C o D.i` with the same `ρ` and
  `K' = (d + 1) max(1, K)`, for centre data in the time axis whose element is the scalar `χ(1) · 1` of order
  `q + 1 ≥ 2` (for `SU(N)`: `e^{2πi/N}`). The exponent: `(K e^{−ρ(an)²})^{RT/n²} = K^{RT/n²} e^{−ρ (aR)(aT)}`, and
  `RT/n² ≤ 1/2` bounds `(d²)^{RT/n²} ≤ d`.

* `FamilyScalarCentreHalves`: `VortexDecay.FamilyCentreHalves` with the centre data scalar and in the time axis;
  `familyCentreHalves_of_scalar`. **`jointExistenceWithGap_and_wilsonArea`** (Tom, the same day: "join and keep
  looking we have this"): from that one input, the terminal and, along every family, `FamilyWilsonArea`.

* **`wilson_le_doublingDefect`** (Tom, the same day: "this where we stitch it all together", found by a type search
  of the compiled environment for statements about `vortexDeficit`): with `FluxCost.vortexDeficit_le`, the doubling
  defect of line A bounds every Wilson loop, `|⟨W(R × T)⟩| ≤ ((d²)^{RT/n²} + 1) (2 D(n))^{RT/n²}`, `β ≥ 0`.
  `FamilyStartWilson`, **`wilson_at_start_of_ownStart`**: `FamilyOwnStart` (through `FluxCost.familyVortexStart_of_ownStart`) gives the
  decay of the Wilson loops at the start cubes, `≤ ((d²)^{RT/n₀²} + 1)(c e^{−Δ a n₀})^{RT/n₀²}`.
  Already there, so not written again: the weak, linear-rate form of the two halves is `SplitDoor.FamilySplitStart`
  itself (`VortexDecay.splitStart_of_halves` reaches it from the area rate).

## Searched for a proof of `VortexArea` (2026-11-18), and what is there instead

* ym_gap: `FluxCost` (`vortexDeficit_le`: `Φ ≤ 2 ·` the doubling defect; `FamilyOwnStart → FamilyVortexStart`, a
  linear rate) makes the vortex deficit necessary for the start, not proved; `OpeningSize.defect_le_ratio_pow` bounds
  the time defect at every coupling, so with `FluxCost.timeDefect_ge` it bounds `Φ` at every coupling, but by
  `(1 − e^{−2β·#links})^{N−1}`, which tends to `1` with the volume; `TwistedTrace.twistedPartition_ratio_bounds` is the
  other direction (the twist costs at most the area of its sheet); `scratch_own_start/RESULTS.md` (two dimensions,
  exact: `e^{−(3/8)L²}`) and `scratch_small_torus/RESULTS.md` (`ℤ₂` tori: the flux ratio falls with the period on the
  confined side) are numbers. `PlaquetteAngle.areaLetter` is a number on the class model.
* Their `YM/`: no Wilson loop, vortex or flux sector. rh-lean: no Lean file on vortices, flux, loops or confinement
  (`thesis_holonomy/` is the RH light cone and Brandt series).
* The thesis: `15_self_energy_synthesis/lean/YMClosure/Cha21AreaLawComposition.lean` has `True` for its conclusion;
  `refs/2509.04688_dynamical_area_law.md` (Cao–Nissim–Sheffield) and Chatterjee 2021 are area laws at small `β` from a
  boundary-uniform gap; `Refs/_inbox/YM_UNIFIED_CURRENT.md` (S. Schultz) Theorem 4.3 is the vortex decay for `SU(2)` at
  `β ≤ 5879/2²⁰` by a cluster expansion. All are strong coupling; the family's `β` grows like `log(1/a)`.

## What it means

The vortex area law is one input with two consequences: the area law for Wilson loops (confinement, proved from it
here) and, with the no-flux half, the mass gap (`VortexDecay`). The rate it needs for the gap is much weaker than the
one it gives for the loops (linear decay in `L` would do there).

## What it does not do

`VortexArea` is not proved. The plane is the plane of the vortex (`i`, time), and the rectangles have sides `n/2^p`,
`n/2^{q'}`, not the whole plane. The centre data must be scalar and in the time axis; `VortexDecay.CentreData` asks
only a central element. Nothing here is a step on `WordLossContraction`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.WilsonAreaLaw

open MeasureTheory Filter
open YangMills.FluxSectors YangMills.VortexMerge YangMills.WilsonDoubling YangMills.VortexChain
  YangMills.KanazawaTheorem2 YangMills.KanazawaEndgame
open scoped BigOperators ComplexConjugate

variable {g : GaugeGroup} {l : ℕ+}

/-! ## The vortex deficit of the public lattice is theirs -/

/-- `⟨O[n]⟩ = Z_twisted(n) / Z`. -/
lemma integral_vortexObs_eq (β : ℝ) (haar : Measure g.image) [IsProbabilityMeasure haar] (ω : ℂ)
    (n : Site l × Directions → ℤ) :
    ∫ U, vortexObs β ω n U ∂wilsonLaw g l β haar
      = ((twistedPartition β haar ω n / wilsonZ l β haar : ℝ) : ℂ) := by
  have h := integral_vortexObs_mul β haar ω n (fun _ => (1 : ℂ))
  simp only [mul_one] at h
  rw [h, integral_complex_ofReal]
  unfold twistedPartition
  push_cast
  ring

lemma wilsonZ_eq_twistedPartition (β : ℝ) (haar : Measure g.image) (ω : ℂ) :
    wilsonZ l β haar = twistedPartition (l := l) β haar ω 0 := by
  unfold wilsonZ twistedPartition
  simp_rw [twistedEnergy_zero]

/-- The twisted energy depends on the twist only modulo the order of `ω`. -/
lemma twistedEnergy_congr {ω : ℂ} {q : ℕ} (hω0 : ω ≠ 0) (hωq : ω ^ q = 1) (n n' : Site l × Directions → ℤ)
    (h : ∀ p, ((n p : ℤ) : ZMod q) = ((n' p : ℤ) : ZMod q)) :
    twistedEnergy (g := g) ω n = twistedEnergy ω n' := by
  funext U
  unfold twistedEnergy
  refine Finset.sum_congr rfl fun p _ => ?_
  obtain ⟨t, ht⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (h p)
  have e : n' p = n p + (q : ℤ) * t := by linarith
  rw [e, zpow_add₀ hω0, zpow_mul, zpow_natCast, hωq, one_zpow, mul_one]

/-- Their sheet (`LatticeBridge.sheetInt`, time `−1`, `−m` on the plaquettes oriented (`i`, time)) is `−m` times
ours at time `−1`. -/
lemma sheetInt_eq {i : Axis} (hi : i ≠ timeAxis) (m : ℕ) (s : ZMod l.val) :
    YangMills.LatticeBridge.sheetInt (l := l) timeAxis m ⟨i, hi⟩ s = (-(m : ℤ)) • sheet (l := l) i s (-1) := by
  funext p
  have hne : p.2.val ≠ (timeAxis, i) := fun h => by
    have h2 := p.2.property
    rw [h] at h2
    exact absurd h2 (not_lt.mpr (Fin.le_last i))
  unfold YangMills.LatticeBridge.sheetInt sheet
  simp only [Pi.smul_apply, smul_eq_mul]
  by_cases h1 : p.2.val = (i, timeAxis)
  · by_cases h2 : p.1 timeAxis = -1 ∧ p.1 i = s
    · simp [h1, h2]
    · have h3 : ¬ (p.1 i = s ∧ p.1 timeAxis = -1) := fun h => h2 ⟨h.2, h.1⟩
      simp [h1, h2, h3]
  · simp [h1, hne]

/-- **Their twisted partition function at the sheet is ours**, moved to time `0` and with the power `−m` read
modulo `q`. -/
lemma twistedPartition_sheetInt (β : ℝ) (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsMulLeftInvariant] {z : g.image} {ω : ℂ} (hz : IsScalar z ω) {q : ℕ} [NeZero q] (hωq : ω ^ q = 1)
    {i : Axis} (hi : i ≠ timeAxis) (k : ZMod q) (s : ZMod l.val) :
    twistedPartition β haar ω (YangMills.LatticeBridge.sheetInt (l := l) timeAxis k.val ⟨i, hi⟩ s)
      = twistedPartition β haar ω (((-k).val : ℤ) • sheet (l := l) i s 0) := by
  have hω0 := hz.ne_zero
  rw [sheetInt_eq hi]
  have hmove : (-(k.val : ℤ)) • sheet (l := l) i s 0
      = (-(k.val : ℤ)) • sheet (l := l) i s (-1) + plaqCoboundary ((-(k.val : ℤ)) • slab i s 0) := by
    have h := sheet_succ (l := l) hi s (-1)
    rw [neg_add_cancel] at h
    rw [h, smul_add, plaqCoboundary_smul]
  rw [← twistedPartition_add_coboundary β haar hz, ← hmove]
  unfold twistedPartition
  rw [twistedEnergy_congr hω0 hωq]
  intro p
  simp only [Pi.smul_apply, smul_eq_mul]
  push_cast
  rw [ZMod.natCast_val, ZMod.cast_id', id, ZMod.natCast_val, ZMod.cast_id', id]

lemma partition_eq_wilsonZ (β : ℝ) {z : g.image} {ω : ℂ} (hz : IsScalar z ω) :
    YM.Wilson.partition g.core l β = wilsonZ l β (coreHaar g) := by
  rw [← twistZ_one, wilsonZ_eq_twistedPartition _ _ ω]
  have h := YangMills.LatticeBridge.twistedPartition_eq_twistZ (l := l) β hz 0
  simp only [Pi.zero_apply, zpow_zero] at h
  exact h.symm

lemma integral_electricObs_zero (β : ℝ) (haar : Measure g.image) [IsProbabilityMeasure haar] {ω : ℂ}
    (hω : ‖ω‖ = 1) (q : ℕ) [NeZero q] (n : Site l × Directions → ℤ) :
    ∫ U, electricObs β ω q n 0 U ∂wilsonLaw g l β haar
      = (((q : ℝ)⁻¹ * ∑ k : ZMod q, twistedPartition β haar ω ((k.val : ℤ) • n) / wilsonZ l β haar : ℝ) : ℂ) := by
  unfold electricObs
  simp only [zero_mul, AddChar.map_zero_eq_one, one_mul]
  rw [integral_const_mul, integral_finsetSum _ fun k _ =>
    integrable_of_bound haar β (continuous_vortexObs β ω _).measurable (norm_vortexObs_le hω β _)]
  simp_rw [integral_vortexObs_eq]
  push_cast
  rfl

/-- **The vortex deficit of the public lattice is theirs**: `TomboulisYaffe.vortexDeficit` (their `twistZ` of the
't Hooft sheet over their partition function) is `1 − Re ⟨F⁰[V]⟩` with `V` our sheet in the plane (`i`, time) at
time `0`. -/
theorem vortexDeficit_eq_public (β : ℝ) {z : g.image} {ω : ℂ} (hz : IsScalar z ω) {q : ℕ} [NeZero q]
    (hωq : ω ^ q = 1) {i : Axis} (hi : i ≠ timeAxis) (s : ZMod l.val) :
    YangMills.TomboulisYaffe.vortexDeficit (G := g.core) (n := l) (q := q) timeAxis β z ⟨i, hi⟩ s
      = 1 - (∫ U, electricObs β ω q (sheet i s 0) 0 U ∂wilsonLaw g l β (coreHaar g)).re := by
  have hω := hz.norm_eq_one
  have hZ := partition_eq_wilsonZ (l := l) β hz
  have hv : ∀ k : ZMod q,
      YangMills.TomboulisYaffe.vortex (G := g.core) (n := l) (q := q) timeAxis β z ⟨i, hi⟩ s k
        = twistedPartition β (coreHaar g) ω (((-k).val : ℤ) • sheet (l := l) i s 0) / wilsonZ l β (coreHaar g) := by
    intro k
    have h1 := YangMills.LatticeBridge.twistedPartition_eq_twistZ (l := l) β hz
      (YangMills.LatticeBridge.sheetInt timeAxis k.val ⟨i, hi⟩ s)
    rw [YangMills.LatticeBridge.zpow_sheetInt] at h1
    rw [← twistedPartition_sheetInt β (coreHaar g) hz hωq hi k s]
    unfold YangMills.TomboulisYaffe.vortex
    rw [hZ]
    congr 1
    exact h1.symm
  unfold YangMills.TomboulisYaffe.vortexDeficit
  simp_rw [hv]
  rw [integral_electricObs_zero β (coreHaar g) hω q, Complex.ofReal_re]
  congr 2
  exact Equiv.sum_comp (Equiv.neg (ZMod q))
    (fun k => twistedPartition β (coreHaar g) ω ((k.val : ℤ) • sheet (l := l) i s 0) / wilsonZ l β (coreHaar g))

/-! ## The inequality in their vortex deficit -/

lemma public_deficit_nonneg {L : ℕ} (hL : l.val = 2 * L) (β : ℝ) {z : g.image} {ω : ℂ} (hz : IsScalar z ω)
    {q : ℕ} [NeZero q] (hq : 1 < q) (hωq : ω ^ q = 1) {i : Axis} (hi : i ≠ timeAxis) :
    0 ≤ 1 - (∫ U, electricObs β ω q (sheet i 0 0) 0 U ∂wilsonLaw g l β (coreHaar g)).re := by
  haveI : Fact (1 < q) := ⟨hq⟩
  have hB0 := re_integral_electric_nonneg hL (coreHaar g) β hz hωq hi (0 : ZMod l.val) (a := 0) (L_pos hL) (-1)
  have hBδ := re_electric_le_deficit hL (coreHaar g) β hz hωq hi (0 : ZMod l.val) (a := 0) (L_pos hL)
    (m := -1) (neg_ne_zero.mpr one_ne_zero)
  simp only [Nat.cast_zero] at hB0 hBδ
  linarith

/-- **The Tomboulis–Yaffe inequality in their vortex deficit**, at every corner, for every rectangle in the plane
(`i`, time) with `n = 2^p R = 2^{q'} T` other than the whole plane (`p + q' ≥ 1`; the case `q' = 0 < p` by exchanging
the two sides, `loopValue_symm`): `|⟨W(R × T)⟩| ≤ ((d²)^{RT/n²} + 1) Φ^{RT/n²}`, `Φ = TomboulisYaffe.vortexDeficit`. -/
theorem wilson_le_vortexDeficit {L : ℕ} (hL : l.val = 2 * L) (β : ℝ) {z : g.image} {ω : ℂ} (hz : IsScalar z ω)
    {q : ℕ} [NeZero q] (hq : 1 < q) (hωχ : ω = chi q 1) {i : Axis} (hi : i ≠ timeAxis) (y : Site l)
    (p q' R T : ℕ) (hR : 2 ^ p * R = l.val) (hT : 2 ^ q' * T = l.val) (hpq : 1 ≤ p + q') :
    ‖∫ U, rect U y i timeAxis R T ∂wilsonLaw g l β (coreHaar g)‖
      ≤ (((g.core.repDim : ℝ) ^ 2) ^ ((R * T : ℝ) / ((l.val : ℝ) * l.val)) + 1)
        * YangMills.TomboulisYaffe.vortexDeficit (G := g.core) (n := l) (q := q) timeAxis β z ⟨i, hi⟩ 0
          ^ ((R * T : ℝ) / ((l.val : ℝ) * l.val)) := by
  rw [integral_rect_corner (coreHaar g) β y i timeAxis R T,
    vortexDeficit_eq_public β hz (pow_q_of_chi hωχ) hi 0]
  rcases Nat.eq_zero_or_pos q' with hq0 | hq1
  · subst hq0
    have hp : 1 ≤ p := by omega
    have h := tomboulis_yaffe hL β hz hq hωχ hi 0 p T R (by simpa using hT) hR hp
    have hs := loopValue_symm (g := g) (l := l) β i R T
    unfold loopValue at hs
    rw [hs, mul_comm (R : ℝ)]
    exact h
  · exact tomboulis_yaffe hL β hz hq hωχ hi p q' R T hR hT hq1

/-! ## The join: the vortex area law gives the area law for Wilson loops along the family -/

/-- **The area law for Wilson loops along the family**, in the plane (`i`, time): a string tension `σ > 0` and a
constant `K` such that eventually along the extraction, on the family's torus, every rectangle `R × T` at every
corner with `n = 2^p R = 2^{q'} T`, `p + q' ≥ 1`, has `|⟨W(R × T)⟩| ≤ K e^{−σ A}`, `A = (aR)(aT)` its physical area. -/
def FamilyWilsonArea (C : YM.Family g.core) (o : YM.Extraction.Order) (i : Axis) : Prop :=
  ∃ σ K : ℝ, 0 < σ ∧ 0 < K ∧ ∀ᶠ x in o.fuse,
    ∀ (y : Site (C.side x.1 x.2)) (p q' R T : ℕ), 2 ^ p * R = ((C.side x.1 x.2 : ℕ+) : ℕ) →
      2 ^ q' * T = ((C.side x.1 x.2 : ℕ+) : ℕ) → 1 ≤ p + q' →
      ‖∫ U, rect U y i timeAxis R T ∂wilsonLaw g (C.side x.1 x.2) (C.beta x.1 x.2) (coreHaar g)‖
        ≤ K * Real.exp (-(σ * ((C.S.a x.1 * R) * (C.S.a x.1 * T))))

/-- **The join.** The vortex area law of `VortexDecay` (`VortexArea`: `Φ ≤ K e^{−ρL²}` on the family's torus, the
confinement criterion), for centre data in the time axis whose element is the scalar `χ(1) · 1` of order `q + 1 ≥ 2`,
gives the area law for Wilson loops along the family with the same string tension `ρ` and the constant
`(d + 1) max(1, K)`. -/
theorem familyWilsonArea_of_vortexArea (C : YM.Family g.core) (o : YM.Extraction.Order)
    (D : YangMills.VortexDecay.CentreData g) (hDa : D.a = timeAxis) {ω : ℂ} (hz : IsScalar D.z ω)
    (hωχ : ω = chi (D.q + 1) 1) (hq : 1 ≤ D.q) (hV : YangMills.VortexDecay.VortexArea C o D) :
    FamilyWilsonArea C o D.i.val := by
  cases D with
  | mk a i q z hc hord =>
  dsimp only at hDa hz hωχ hq ⊢
  subst hDa
  obtain ⟨ρ, K, hρ, hK, hev⟩ := hV
  have hi : i.val ≠ timeAxis := i.property
  have hq1 : 1 < q + 1 := by omega
  have hd1 : (1 : ℝ) ≤ g.core.repDim := by exact_mod_cast g.core.dimPos
  refine ⟨ρ, ((g.core.repDim : ℝ) + 1) * max 1 K, hρ, by positivity, ?_⟩
  filter_upwards [hev] with x hx
  intro y p q' R T hR hT hpq
  obtain ⟨m, hn⟩ := YangMills.VortexDecay.side_even C x
  have hL : ((C.side x.1 x.2 : ℕ+) : ℕ) = 2 * (m + 1) := by omega
  have hΦ := (hx 0 0).1
  unfold YangMills.VortexDecay.phiAt YangMills.VortexDecay.physSide at hΦ
  rw [YangMills.VortexDecay.deficit_eq_vortexDeficit] at hΦ
  have hW := wilson_le_vortexDeficit hL (C.beta x.1 x.2) hz hq1 hωχ hi y p q' R T hR hT hpq
  set n : ℝ := (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ) with hndef
  set e : ℝ := (R * T : ℝ) / (n * n) with he
  set Φ := YangMills.TomboulisYaffe.vortexDeficit (G := g.core) (n := C.side x.1 x.2) (q := q + 1) timeAxis
    (C.beta x.1 x.2) z i 0 with hΦdef
  have hΦ0 : 0 ≤ Φ := by
    have h := public_deficit_nonneg hL (C.beta x.1 x.2) hz hq1 (pow_q_of_chi hωχ) hi
    rwa [← vortexDeficit_eq_public (C.beta x.1 x.2) hz (pow_q_of_chi hωχ) hi 0] at h
  have hn0 : 0 < n := by rw [hndef]; exact_mod_cast (C.side x.1 x.2).pos
  have hRn : (R : ℝ) ≤ n := by
    rw [hndef, ← hR]; push_cast
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_pow₀ (by norm_num))
  have hTn : (T : ℝ) ≤ n := by
    rw [hndef, ← hT]; push_cast
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_pow₀ (by norm_num))
  have hhalf : 2 * ((R : ℝ) * T) ≤ n * n := by
    rcases Nat.eq_zero_or_pos p with hp0 | hp1
    · have hq'1 : 1 ≤ q' := by omega
      have h2T : 2 * (T : ℝ) ≤ n := by
        rw [hndef, ← hT]; push_cast
        have : (2 : ℝ) ≤ 2 ^ q' := by
          calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
            _ ≤ 2 ^ q' := pow_le_pow_right₀ (by norm_num) hq'1
        nlinarith [(Nat.cast_nonneg T : (0 : ℝ) ≤ T)]
      nlinarith [(Nat.cast_nonneg T : (0 : ℝ) ≤ T), (Nat.cast_nonneg R : (0 : ℝ) ≤ R)]
    · have h2R : 2 * (R : ℝ) ≤ n := by
        rw [hndef, ← hR]; push_cast
        have : (2 : ℝ) ≤ 2 ^ p := by
          calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
            _ ≤ 2 ^ p := pow_le_pow_right₀ (by norm_num) hp1
        nlinarith [(Nat.cast_nonneg R : (0 : ℝ) ≤ R)]
      nlinarith [(Nat.cast_nonneg T : (0 : ℝ) ≤ T), (Nat.cast_nonneg R : (0 : ℝ) ≤ R)]
  have he0 : 0 ≤ e := by rw [he]; positivity
  have hehalf : e ≤ 1 / 2 := by
    rw [he, div_le_iff₀ (by positivity)]
    linarith
  have he1 : e ≤ 1 := by linarith
  -- the three factors
  have hdpow : ((g.core.repDim : ℝ) ^ 2) ^ e ≤ g.core.repDim := by
    calc ((g.core.repDim : ℝ) ^ 2) ^ e ≤ ((g.core.repDim : ℝ) ^ 2) ^ ((2 : ℕ) : ℝ)⁻¹ :=
          Real.rpow_le_rpow_of_exponent_le (by nlinarith) (by norm_num; linarith)
      _ = g.core.repDim := Real.pow_rpow_inv_natCast (by positivity) two_ne_zero
  have hKpow : K ^ e ≤ max 1 K :=
    calc K ^ e ≤ (max 1 K) ^ e := Real.rpow_le_rpow hK.le (le_max_right _ _) he0
      _ ≤ (max 1 K) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) he1
      _ = max 1 K := Real.rpow_one _
  have hexp : (Real.exp (-(ρ * (C.S.a x.1 * n) ^ 2))) ^ e
      = Real.exp (-(ρ * ((C.S.a x.1 * R) * (C.S.a x.1 * T)))) := by
    rw [← Real.exp_mul]
    congr 1
    rw [he]
    field_simp
  have hΦe : Φ ^ e ≤ K ^ e * Real.exp (-(ρ * ((C.S.a x.1 * R) * (C.S.a x.1 * T)))) := by
    rw [← hexp, ← Real.mul_rpow hK.le (Real.exp_pos _).le]
    exact Real.rpow_le_rpow hΦ0 hΦ he0
  calc ‖∫ U, rect U y i.val timeAxis R T ∂wilsonLaw g (C.side x.1 x.2) (C.beta x.1 x.2) (coreHaar g)‖
      ≤ (((g.core.repDim : ℝ) ^ 2) ^ e + 1) * Φ ^ e := hW
    _ ≤ ((g.core.repDim : ℝ) + 1) * (max 1 K * Real.exp (-(ρ * ((C.S.a x.1 * R) * (C.S.a x.1 * T))))) := by
        refine mul_le_mul (by linarith) (hΦe.trans ?_) (Real.rpow_nonneg hΦ0 _) (by positivity)
        exact mul_le_mul_of_nonneg_right hKpow (Real.exp_pos _).le
    _ = _ := by ring

/-! ## One input, two consequences: the terminal and the area law -/

/-- **The two halves with scalar centre data in the time axis (open)**: `VortexDecay.FamilyCentreHalves` with the
centre element the scalar `χ(1) · 1` of order `q + 1 ≥ 2` and the twist in the time axis (for `SU(N)`: `e^{2πi/N}`). -/
def FamilyScalarCentreHalves : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∀ C : YM.Family g.core, C.Makes →
    ∀ (o : YM.Extraction.Order) (S : YM.Table C.book), YM.Spec.Final C o S →
      ∃ (D : YangMills.VortexDecay.CentreData g) (ω : ℂ), D.a = timeAxis ∧ IsScalar D.z ω ∧
        ω = chi (D.q + 1) 1 ∧ 1 ≤ D.q ∧ YangMills.VortexDecay.VortexArea C o D ∧
        YangMills.VortexDecay.NoFluxDecay C o D

theorem familyCentreHalves_of_scalar (h : FamilyScalarCentreHalves) : YangMills.VortexDecay.FamilyCentreHalves :=
  fun g hg C hm o S F => by
    obtain ⟨D, -, -, -, -, -, hV, hN⟩ := h g hg C hm o S F
    exact ⟨D, hV, hN⟩

/-- **The terminal and confinement from one input.** The vortex area law with the no-flux half gives the mass gap
(`VortexDecay.jointExistenceWithGap_of_halves`), and the vortex area law alone gives, along every family, the area
law for Wilson loops in the plane of the vortex (`familyWilsonArea_of_vortexArea`). -/
theorem jointExistenceWithGap_and_wilsonArea (h : FamilyScalarCentreHalves) :
    JointExistenceWithGap ∧
      ∀ g : GaugeGroup, g.IsSimple → ∀ C : YM.Family g.core, C.Makes →
        ∀ (o : YM.Extraction.Order) (S : YM.Table C.book), YM.Spec.Final C o S →
          ∃ i : Axis, i ≠ timeAxis ∧ FamilyWilsonArea C o i := by
  refine ⟨YangMills.VortexDecay.jointExistenceWithGap_of_halves (familyCentreHalves_of_scalar h), ?_⟩
  intro g hg C hm o S F
  obtain ⟨D, ω, hDa, hz, hωχ, hq, hV, -⟩ := h g hg C hm o S F
  refine ⟨D.i.val, ?_, familyWilsonArea_of_vortexArea C o D hDa hz hωχ hq hV⟩
  exact fun h' => D.i.property (h'.trans hDa.symm)

/-! ## The doubling defect of line A bounds every Wilson loop -/

lemma pow_eq_one_of_scalar {z : g.image} {ω : ℂ} (hz : IsScalar z ω) {q : ℕ} (hωq : ω ^ q = 1) : z ^ q = 1 := by
  have h := hz.zpow (q : ℤ)
  rw [zpow_natCast, zpow_natCast, hωq] at h
  exact Subtype.ext (Subtype.ext (h.trans (IsScalar.one (g := g)).symm))

/-- **The doubling defect bounds every Wilson loop.** On the cubic torus of side `n = 2L`, at `β ≥ 0`, for the scalar
centre element `χ(1) · 1` of order `q ≥ 2`, every rectangle `R × T` of the plane (`i`, time) at every corner with
`n = 2^p R = 2^{q'} T`, `p + q' ≥ 1`: `|⟨W(R × T)⟩| ≤ ((d²)^{RT/n²} + 1) (2 D(n))^{RT/n²}`, `D(n) = log Z(n) − log Z(2n)/16`
the doubling defect of line A (`StiffnessDoor.doublingDefect`). The vortex deficit is at most `2 D(n)`
(`FluxCost.vortexDeficit_le`) and bounds the loop (`wilson_le_vortexDeficit`). -/
theorem wilson_le_doublingDefect {L : ℕ} (hL : l.val = 2 * L) {β : ℝ} (hβ : 0 ≤ β) {z : g.image} {ω : ℂ}
    (hz : IsScalar z ω) {q : ℕ} [NeZero q] (hq : 1 < q) (hωχ : ω = chi q 1) {i : Axis} (hi : i ≠ timeAxis)
    (y : Site l) (p q' R T : ℕ) (hR : 2 ^ p * R = l.val) (hT : 2 ^ q' * T = l.val) (hpq : 1 ≤ p + q') :
    ‖∫ U, rect U y i timeAxis R T ∂wilsonLaw g l β (coreHaar g)‖
      ≤ (((g.core.repDim : ℝ) ^ 2) ^ ((R * T : ℝ) / ((l.val : ℝ) * l.val)) + 1)
        * (2 * YangMills.StiffnessDoor.doublingDefect g l β) ^ ((R * T : ℝ) / ((l.val : ℝ) * l.val)) := by
  have hωq := pow_q_of_chi hωχ
  have hW := wilson_le_vortexDeficit hL β hz hq hωχ hi y p q' R T hR hT hpq
  have hΦ := YangMills.FluxCost.vortexDeficit_le (q := q) g l hβ (z := z) hz.central
    (pow_eq_one_of_scalar hz hωq) ⟨i, hi⟩ 0
  have hΦ0 : 0 ≤ YangMills.TomboulisYaffe.vortexDeficit (G := g.core) (n := l) (q := q) timeAxis β z ⟨i, hi⟩ 0 := by
    rw [vortexDeficit_eq_public β hz hωq hi 0]
    exact public_deficit_nonneg hL β hz hq hωq hi
  exact hW.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hΦ0 hΦ (by positivity)) (by positivity))

/-- **The decay of the Wilson loops at the start cubes** (the conclusion of `wilson_at_start_of_ownStart`): along every
family and for every `c > 0`, a rate `Δ > 0` and eventually a start cube `n₀` (the family's side is `W_k · n₀`) on
which, when `n₀ = 2L`, every rectangle of the plane (`i`, time) other than the whole plane has
`|⟨W(R × T)⟩| ≤ ((d²)^{RT/n₀²} + 1) (c e^{−Δ a n₀})^{RT/n₀²}`. The start of line A gives it, through
`FluxCost.familyVortexStart_of_ownStart` and `wilson_le_vortexDeficit`. -/
def FamilyStartWilson : Prop :=
    ∀ g : GaugeGroup, g.IsSimple → ∀ C : YM.Family g.core, C.Makes →
      ∀ (o : YM.Extraction.Order) (S : YM.Table C.book), YM.Spec.Final C o S →
        ∀ c : ℝ, 0 < c → ∃ Δ : ℝ, 0 < Δ ∧ ∀ᶠ x in o.fuse, ∃ (k : ℕ) (n₀ : YM.Lattice.Side),
          ((C.side x.1 x.2 : ℕ+) : ℕ) = BlockRoute.W (fun j => ((C.S.block j : ℕ+) : ℕ)) k * n₀ ∧
          ∀ (z : g.image) (ω : ℂ) (q : ℕ) [NeZero q], IsScalar z ω → 1 < q → ω = chi q 1 →
            ∀ (i : Axis) (_ : i ≠ timeAxis) (L : ℕ), (n₀ : ℕ) = 2 * L →
              ∀ (y : Site n₀) (p q' R T : ℕ), 2 ^ p * R = (n₀ : ℕ) → 2 ^ q' * T = (n₀ : ℕ) → 1 ≤ p + q' →
                ‖∫ U, rect U y i timeAxis R T ∂wilsonLaw g n₀ (C.beta x.1 x.2) (coreHaar g)‖
                  ≤ (((g.core.repDim : ℝ) ^ 2) ^ ((R * T : ℝ) / (((n₀ : ℕ) : ℝ) * ((n₀ : ℕ) : ℝ))) + 1)
                    * (c * Real.exp (-(Δ * (C.S.a x.1 * ((n₀ : ℕ) : ℝ)))))
                      ^ ((R * T : ℝ) / (((n₀ : ℕ) : ℝ) * ((n₀ : ℕ) : ℝ)))

/-- `FamilyOwnStart ⟹ FamilyStartWilson`. -/
theorem wilson_at_start_of_ownStart (h : FamilyOwnStart) : FamilyStartWilson := by
  intro g hg C hm o S F c hc
  obtain ⟨Δ, hΔ, hev⟩ := YangMills.familyVortexStart_of_ownStart h g hg C hm o S F c hc
  refine ⟨Δ, hΔ, ?_⟩
  filter_upwards [hev] with x hx
  obtain ⟨k, n₀, hside, hv⟩ := hx
  refine ⟨k, n₀, hside, ?_⟩
  intro z ω q _ hz hq hωχ i hi L hL y p q' R T hR hT hpq
  have hωq := pow_q_of_chi hωχ
  have hW := wilson_le_vortexDeficit hL (C.beta x.1 x.2) hz hq hωχ hi y p q' R T hR hT hpq
  have hΦ := hv q z hz.central (pow_eq_one_of_scalar hz hωq) ⟨i, hi⟩ 0
  have hΦ0 : 0 ≤ YangMills.TomboulisYaffe.vortexDeficit (G := g.core) (n := n₀) (q := q) timeAxis (C.beta x.1 x.2) z
      ⟨i, hi⟩ 0 := by
    rw [vortexDeficit_eq_public (C.beta x.1 x.2) hz hωq hi 0]
    exact public_deficit_nonneg hL (C.beta x.1 x.2) hz hq hωq hi
  exact hW.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hΦ0 hΦ (by positivity)) (by positivity))

end YangMills.WilsonAreaLaw
