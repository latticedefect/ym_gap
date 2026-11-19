import YMGap.ConnectedStart

/-!
# The bridge by electric-flux sectors: a door from a twist-kept start (2026-11-19)

## Where this comes from

Tom, 2026-11-19: "prove both" (the dual `ℤ/2` start, done in `DualStart`, and the door from a twist-kept start);
"Yes, start the door". His reading: the three planes through the time axis are the three-colour plane, `ZK` the
colour-neutral sector, and the gap is needed only on colour-neutral states, which local gauge-invariant observables
generate.

## Why line A's chain cannot take a twist-kept start

Every door of line A ends in their mass gap through `LatticeGapAbove`, the gap inequality of the reflected pairs of
past tests on the family's tori, and reaches it by `TimeDefectRoute.gap_form_ge`: **one** top state of the time
transfer spectrum, every other normalised eigenvalue at most `r` (`FamilySliceGap`), and the excited-state part of
the pairs at the torus's own period vanishing (`ThermalVanishes`). At `SO(3) × ℤ/2` the deconfined `ℤ/2` factor
gives the torus nearly degenerate vacua, one in each electric-flux sector (physics, not proved here; what is proved
is the failure of the start, `TwoComponent`), so neither input holds there, whatever the twist-kept start says.

The gap inequality itself does not need one top. Local words do not change the electric flux, so in the eigenbasis
of the transfer matrix their pair weights `w_{mn} = |A_{nm}|²` vanish between sectors; then the gap combination of
each pair `(m, n)` is `≥ 0` when `m` is the top **of its sector** and `n` lies in the same sector below it by the
ratio, and the vacua of the other sectors cost nothing, however close to the top they are.

## The reading corrected

Their pairs are taken on the torus of finite period, so every electric-flux sector enters the pairs with its weight
`Z_e / Z`; in the deconfined `ℤ/2` these weights are all near `1/8`. So the door asks the gap **in every sector**, each
about its own top: the colour-neutral sector (`ZK`, the sector `e = 0`, whose `ℤ/2` start `DualStart` proves) is one
of them, not all. In the confined phase (`SU(N)`) the sectors `e ≠ 0` carry vanishing weight, which is why line A's
one-top chain can work there.

## What is here

* `sectorThermal S w τ k R`: the excited part by sectors, the terms whose state `m` is not its sector's top `τ m`.
  **`gap_form_ge_sectors`**: if `w ≥ 0` vanishes between sectors (`τ m ≠ τ n → w m n = 0`) and each non-top state
  has `μ_i ≤ r μ_{τ i}`, `rᵏ ≤ κ ≤ 1`, the gap combination is at least `−sectorThermal/4`. Line A's
  `gap_form_ge` is the case of one sector.
* `SectorRep`: a transfer form (`PairRep`) with a sector map `τ` and weights that vanish between sectors;
  `ratio`, `excited`; **`SectorRep.gap`**. `PairRep.toSectorRep` (one sector) with `excited_toSectorRep`.
* `LatticeSectorRep`, `SectorGapFamily C o` (a rate `Δ > 0`; for every combination, at all large lattices, a
  transfer form by sectors with sector ratio `≤ e^{−Δa}` and excited part below any `ε`);
  **`latticeGapAbove_of_sectorGap`**: it gives `LatticeGapAbove C o 1 e^{−Δ}`.
* `SectorGapAt g`; **`jointExistenceWithGapAt_of_sectorGapAt`**: the terminal at one group
  (`ConnectedStart.JointExistenceWithGapAt`). `FamilySectorGap`; **`jointExistenceWithGap_of_sectorGap`**.
* `sectorGapFamily_of_pairs`: line A's bridge inputs (`FamilySliceGap` and the vanishing excited part) are the case
  of one sector; **`sectorGapAt_of_startAt`**: line A's start at a group gives the gap by sectors there. So this
  door asks less than line A's start, and is not refuted at `SO(3) × ℤ/2`, where the start is false.

## Not here

* **The construction**: their transfer form of the pairs, split by the joint flux sectors. The pieces on record:
  `JointFlux.gtriple` (the centre twists on three sheets of a cross-section commute and are symmetries of their
  kernel), `FluxSectors.twTrace_eq_sum_flux`; missing: that a local word commutes with the twists, and the
  quadrature pairs (`ChessRoute`'s `LatticeQuadPairs`) in a basis adapted to the sectors.
* **The inputs**: in every sector, the ratio and the vanishing of the excited part at the own period; the sector
  version of line A's chain from a start of each sector. `DualStart` gives the `ℤ/2` start of the sector `e = 0`
  at `SO(3) × ℤ/2`; the sectors `e ≠ 0` (the dual sum with characters) are not written.
## On the route (2026-11-19)

Valid, not used: the construction on their kernel gives a transfer form that is a sum over sectors (`SectorSum`), not
one form with a sector map. The route is `QuarterTwist.jointExistenceWithGap_of_sectorDefect`.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.SectorBridge

open YM YM.Spec Filter
open YangMills.TraceConcentration YangMills.TimeDefectRoute
open scoped Topology NNReal

section core

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The excited part by sectors**: the terms of the pair at shift zero whose state `m` is not the top `τ m` of its
sector. -/
def sectorThermal (S : Spectrum ι) (w : ι → ι → ℝ) (τ : ι → ι) (k R : ℕ) : ℝ :=
  ∑ m, ∑ n, if m ≠ τ m then w m n * mu S m ^ (R + 2 * k) else 0

/-- One term of the gap combination, against the excited part by sectors. -/
lemma term_ge (S : Spectrum ι) (w : ι → ι → ℝ) (hw : ∀ m n, 0 ≤ w m n) (τ : ι → ι)
    (hblock : ∀ m n, τ m ≠ τ n → w m n = 0) (k R : ℕ) {r κ : ℝ}
    (hr : ∀ i, i ≠ τ i → mu S i ≤ r * mu S (τ i)) (hκ : r ^ k ≤ κ) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (m n : ι) :
    -((if m ≠ τ m then w m n * mu S m ^ (R + 2 * k) else 0) / 4) ≤
      w m n * (mu S m ^ R * (κ * (mu S m ^ k) ^ 2 - (1 + κ) * (mu S n ^ k * mu S m ^ k) + (mu S n ^ k) ^ 2)) := by
  have ha : 0 ≤ mu S n ^ k := pow_nonneg (mu_nonneg S n) k
  have hb : 0 ≤ mu S m ^ k := pow_nonneg (mu_nonneg S m) k
  have hR : 0 ≤ mu S m ^ R := pow_nonneg (mu_nonneg S m) R
  by_cases hm : m = τ m
  · rw [if_neg (not_not.mpr hm), zero_div, neg_zero]
    by_cases hw0 : w m n = 0
    · rw [hw0, zero_mul]
    have hs : τ n = m := by
      by_contra h
      exact hw0 (hblock m n fun e => h (e.symm.trans hm.symm))
    refine mul_nonneg (hw m n) (mul_nonneg hR ?_)
    by_cases hn : n = m
    · rw [hn]; exact le_of_eq (by ring)
    · have hn' : n ≠ τ n := by rw [hs]; exact hn
      have h1 : mu S n ≤ r * mu S m := by have := hr n hn'; rwa [hs] at this
      have h2 : mu S n ^ k ≤ r ^ k * mu S m ^ k := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (mu_nonneg S n) h1 k
      have h3 : mu S n ^ k ≤ κ * mu S m ^ k := h2.trans (mul_le_mul_of_nonneg_right hκ hb)
      have h4 : κ * mu S m ^ k ≤ mu S m ^ k := by nlinarith
      have h5 := mul_nonneg (sub_nonneg.mpr (h3.trans h4)) (sub_nonneg.mpr h3)
      calc (0 : ℝ) ≤ (mu S m ^ k - mu S n ^ k) * (κ * mu S m ^ k - mu S n ^ k) := h5
        _ = κ * (mu S m ^ k) ^ 2 - (1 + κ) * (mu S n ^ k * mu S m ^ k) + (mu S n ^ k) ^ 2 := by ring
  · rw [if_pos hm]
    have hp : mu S m ^ (R + 2 * k) = mu S m ^ R * (mu S m ^ k) ^ 2 := by
      rw [pow_add, mul_comm 2 k, pow_mul]
    have hQ : -((mu S m ^ k) ^ 2 / 4) ≤
        κ * (mu S m ^ k) ^ 2 - (1 + κ) * (mu S n ^ k * mu S m ^ k) + (mu S n ^ k) ^ 2 := by
      nlinarith [sq_nonneg (mu S n ^ k - (1 + κ) * mu S m ^ k / 2),
        mul_nonneg (mul_nonneg (sq_nonneg (mu S m ^ k)) hκ0) (by linarith : (0 : ℝ) ≤ 2 - κ)]
    calc -(w m n * mu S m ^ (R + 2 * k) / 4) = w m n * (mu S m ^ R * -((mu S m ^ k) ^ 2 / 4)) := by
          rw [hp]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hQ hR) (hw m n)

/-- **The spectral core by sectors.** If the pair weights vanish between sectors and every state that is not its
sector's top lies below it by the ratio `r`, `rᵏ ≤ κ ≤ 1`, the gap combination of the pairs at the shifts `0`, `k`,
`2k` is at least minus a quarter of the excited part by sectors. -/
theorem gap_form_ge_sectors (S : Spectrum ι) (w : ι → ι → ℝ) (hw : ∀ m n, 0 ≤ w m n) (τ : ι → ι)
    (hblock : ∀ m n, τ m ≠ τ n → w m n = 0) (k R : ℕ) {r κ : ℝ}
    (hr : ∀ i, i ≠ τ i → mu S i ≤ r * mu S (τ i)) (hκ : r ^ k ≤ κ) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    -(sectorThermal S w τ k R / 4) ≤
      κ * form S w 0 (R + 2 * k) - (1 + κ) * form S w k (R + k) + form S w (2 * k) R := by
  have hterm : κ * form S w 0 (R + 2 * k) - (1 + κ) * form S w k (R + k) + form S w (2 * k) R
      = ∑ m, ∑ n, w m n * (mu S m ^ R * (κ * (mu S m ^ k) ^ 2
          - (1 + κ) * (mu S n ^ k * mu S m ^ k) + (mu S n ^ k) ^ 2)) := by
    simp only [form, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    ring
  have e : -(sectorThermal S w τ k R / 4)
      = ∑ m, ∑ n, -((if m ≠ τ m then w m n * mu S m ^ (R + 2 * k) else 0) / 4) := by
    unfold sectorThermal
    rw [Finset.sum_div, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_div, ← Finset.sum_neg_distrib]
  rw [hterm, e]
  exact Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun n _ =>
    term_ge S w hw τ hblock k R hr hκ hκ0 hκ1 m n

end core

/-! ## Transfer forms by sectors -/

/-- **A transfer form by sectors**: a transfer form of the pairs with a sector map `τ` (the top of each state's
sector), the pair weights vanishing between sectors. -/
structure SectorRep (G : YM.Gauge) (β : ℝ) (n : YM.Lattice.Side) (k : ℕ) (P0 P1 P2 : ℝ)
    extends PairRep G β n k P0 P1 P2 where
  τ : ∀ j, Fin (d j) → Fin (d j)
  block : ∀ j m n, τ j m ≠ τ j n → w j m n = 0

namespace SectorRep

variable {G : YM.Gauge} {β : ℝ} {n : YM.Lattice.Side} {k : ℕ} {P0 P1 P2 : ℝ}

/-- The ratio by sectors at the step `j`: every state that is not its sector's top lies below it by `r`. -/
def ratio (Q : SectorRep G β n k P0 P1 P2) (r : ℝ) (j : ℕ) : Prop :=
  ∀ i : Fin (Q.d j), i ≠ Q.τ j i → (Q.S j).lam i ≤ r * (Q.S j).lam (Q.τ j i)

/-- The excited part by sectors at the step `j`. -/
def excited (Q : SectorRep G β n k P0 P1 P2) (j : ℕ) : ℝ :=
  sectorThermal (Q.S j) (Q.w j) (Q.τ j) k Q.R

/-- **T7b by sectors**: the ratio by sectors, `rᵏ ≤ κ ≤ 1`, and an excited part by sectors eventually at most `4ε`
give the gap combination of the pairs `≥ −ε`. -/
theorem gap (Q : SectorRep G β n k P0 P1 P2) {r κ ε : ℝ} (hr : ∀ᶠ j in atTop, Q.ratio r j)
    (hκ : r ^ k ≤ κ) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hth : ∀ᶠ j in atTop, Q.excited j ≤ 4 * ε) :
    -ε ≤ κ * P0 - (1 + κ) * P1 + P2 := by
  have hlim : Tendsto (fun j => κ * form (Q.S j) (Q.w j) 0 (Q.R + 2 * k)
      - (1 + κ) * form (Q.S j) (Q.w j) k (Q.R + k) + form (Q.S j) (Q.w j) (2 * k) Q.R) atTop
      (𝓝 (κ * P0 - (1 + κ) * P1 + P2)) :=
    ((Q.tend0.const_mul κ).sub (Q.tend1.const_mul (1 + κ))).add Q.tend2
  refine ge_of_tendsto hlim ?_
  filter_upwards [hr, hth] with j hj hj'
  have hmu : ∀ i, i ≠ Q.τ j i → mu (Q.S j) i ≤ r * mu (Q.S j) (Q.τ j i) := fun i hi => by
    unfold mu
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right (hj i hi) (Q.S j).top_pos.le
  have := gap_form_ge_sectors (Q.S j) (Q.w j) (Q.w_nonneg j) (Q.τ j) (Q.block j) k Q.R hmu hκ hκ0 hκ1
  unfold excited at hj'
  linarith

end SectorRep

/-- **Line A's transfer form is the case of one sector**: every state's sector top is the top. -/
def _root_.YangMills.TimeDefectRoute.PairRep.toSectorRep {G : YM.Gauge} {β : ℝ} {n : YM.Lattice.Side} {k : ℕ}
    {P0 P1 P2 : ℝ} (Q : PairRep G β n k P0 P1 P2) : SectorRep G β n k P0 P1 P2 :=
  { Q with
    τ := fun j _ => (Q.S j).top
    block := fun _ _ _ h => absurd rfl h }

lemma excited_toSectorRep {G : YM.Gauge} {β : ℝ} {n : YM.Lattice.Side} {k : ℕ} {P0 P1 P2 : ℝ}
    (Q : PairRep G β n k P0 P1 P2) (j : ℕ) : Q.toSectorRep.excited j = Q.thermal j := by
  have h : ∀ m : Fin (Q.d j), (∑ n, if m ≠ (Q.S j).top then Q.w j m n * mu (Q.S j) m ^ (Q.R + 2 * k) else 0)
      = if m ≠ (Q.S j).top then ∑ n, Q.w j m n * mu (Q.S j) m ^ (Q.R + 2 * k) else 0 := fun m => by
    split_ifs <;> simp
  change (∑ m : Fin (Q.d j), ∑ n : Fin (Q.d j),
      if m ≠ (Q.S j).top then Q.w j m n * mu (Q.S j) m ^ (Q.R + 2 * k) else 0)
    = ∑ m ∈ Finset.univ.erase (Q.S j).top, ∑ n, Q.w j m n * mu (Q.S j) m ^ (Q.R + 2 * k)
  rw [Finset.sum_congr rfl fun m _ => h m, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_ne']

/-! ## The door -/

/-- A transfer form by sectors of the reflected pairs of `(W, c)` at the lattice `x` (shifts `0`, `1`, `2` in
physical time). -/
abbrev LatticeSectorRep {G : YM.Gauge} (C : YM.Family G) (x : ℕ × ℕ) {m : ℕ}
    (W : Fin m → YM.Table.PastTest C.book YM.timeAxis) (c : Fin m → ℂ) : Type :=
  SectorRep G (C.beta x.1 x.2) (C.side x.1 x.2) (C.S.denominator x.1).val
    (pairRe C x W W c) (pairRe C x W (fun j => shiftTest (half + half) (W j)) c)
    (pairRe C x W (fun j => shiftTest (half + half + (half + half)) (W j)) c)

/-- **The gap by sectors along a family**: a rate `Δ > 0` such that for every combination of past tests, at all large
lattices, the reflected pairs have a transfer form by sectors whose ratio by sectors is eventually at most `e^{−Δa}`
and whose excited part by sectors is eventually below any `ε`. -/
def SectorGapFamily {G : YM.Gauge} (C : YM.Family G) (o : Extraction.Order) : Prop :=
  ∃ Δ : ℝ, 0 < Δ ∧ ∀ (m : ℕ) (W : Fin m → YM.Table.PastTest C.book YM.timeAxis) (c : Fin m → ℂ) (ε : ℝ), 0 < ε →
    ∀ᶠ x in o.fuse, ∃ Q : LatticeSectorRep C x W c,
      (∀ᶠ j in atTop, Q.ratio (Real.exp (-(Δ * C.S.a x.1))) j) ∧ ∀ᶠ j in atTop, Q.excited j ≤ ε

/-- **The gap inequality from the gap by sectors.** -/
theorem latticeGapAbove_of_sectorGap {G : YM.Gauge} (C : YM.Family G) (o : Extraction.Order)
    (h : SectorGapFamily C o) :
    ∃ (ℓ : ℝ≥0) (κ : ℝ), 0 < ℓ ∧ 0 ≤ κ ∧ κ < 1 ∧ LatticeGapAbove C o (ℓ + ℓ) κ := by
  obtain ⟨Δ, hΔ, hfam⟩ := h
  refine ⟨half, Real.exp (-Δ), by unfold half; positivity, (Real.exp_pos _).le,
    Real.exp_lt_one_iff.mpr (by linarith), ?_⟩
  intro m W c ε hε
  filter_upwards [hfam m W c (4 * ε) (by positivity)] with x hx
  obtain ⟨Q, hr, hth⟩ := hx
  have hk : Real.exp (-(Δ * C.S.a x.1)) ^ (C.S.denominator x.1).val = Real.exp (-Δ) := by
    rw [← Real.exp_nat_mul]
    congr 1
    have hd : ((C.S.denominator x.1).val : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (C.S.denominator x.1).ne_zero
    show ((C.S.denominator x.1).val : ℝ) * -(Δ * ((C.S.denominator x.1).val : ℝ)⁻¹) = -Δ
    field_simp
  exact Q.gap hr hk.le (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by linarith)) hth

/-- **The gap by sectors at one group**, at the families their construction returns (kernel penalty one). -/
def SectorGapAt (g : GaugeGroup) : Prop :=
  ∀ C : YM.Family g.core, C.Makes → C.path.levels.clock.kernel.penalty = 1 →
    ∀ (o : YM.Extraction.Order) (S : YM.Table C.book), YM.Spec.Final C o S → SectorGapFamily C o

/-- **The door by sectors at one group**: the gap by sectors at `g` gives the terminal at `g`. -/
theorem jointExistenceWithGapAt_of_sectorGapAt (g : GaugeGroup) (hg : g.IsSimple) (h : SectorGapAt g) :
    ConnectedStart.JointExistenceWithGapAt g := by
  obtain ⟨C, hpen, hmakes, hreg, orders⟩ := YangMills.constructed.{0, 0} g hg 1 zero_lt_one
  refine ⟨wilsonFamily C, hreg, fun p hp => ?_⟩
  obtain ⟨q, S, F, L, Q, M, X, core, -⟩ := orders ⟨.full, ⟨p, hp⟩⟩
  obtain ⟨ℓ, κ, hℓ, -, hκ1, hc⟩ := latticeGapAbove_of_sectorGap C _ (h C hmakes hpen _ S F)
  obtain ⟨Δ', hΔ'⟩ := hasMassGap_of_gapAbove F Q core hℓ hκ1 (gapAbove_of_lattice F hc)
  exact ⟨q.per, q.per.monotone, hierarchy F Q, core, Δ', hΔ'⟩

/-- **Line A's bridge inputs give the gap by sectors** (one sector): the slice gap along the family and the vanishing
of the excited part of the pairs. -/
theorem sectorGapFamily_of_pairs {G : YM.Gauge} (C : YM.Family G) (o : Extraction.Order) {Δ : ℝ} (hΔ : 0 < Δ)
    (hfam : FamilySliceGap C o Δ)
    (hth : ∀ (m : ℕ) (W : Fin m → YM.Table.PastTest C.book YM.timeAxis) (c : Fin m → ℂ) (ε : ℝ), 0 < ε →
      ∀ᶠ x in o.fuse, ∃ Q : LatticePairRep C x W c, ∀ᶠ j in atTop, Q.thermal j ≤ ε) :
    SectorGapFamily C o := by
  refine ⟨Δ, hΔ, fun m W c ε hε => ?_⟩
  filter_upwards [hfam, hth m W c ε hε] with x hx hq
  obtain ⟨Q, hQ⟩ := hq
  refine ⟨Q.toSectorRep, ?_, ?_⟩
  · filter_upwards [hx Q.d Q.S Q.traces] with j hj
    intro i hi
    exact (div_le_iff₀ (Q.S j).top_pos).mp (hj i hi)
  · filter_upwards [hQ] with j hj
    rw [excited_toSectorRep]
    exact hj

/-- **Line A's start at a group gives the gap by sectors there** (the chain of `ConnectedStart`, one sector). So the
door by sectors asks less than line A's start; at `SO(3) × ℤ/2` the start is false (`ConnectedStart.startAt₂_false`)
and the gap by sectors is not refuted. -/
theorem sectorGapAt_of_startAt (g : GaugeGroup) (hg : g.IsSimple) (h : ConnectedStart.StartAt g) :
    SectorGapAt g := by
  intro C hmakes hpen o S F
  have hT := h C hmakes hpen o S F
  have hO := PenaltyOne.ownStartAt_of_torusStartAt C _ ((CentrelessDoors.torusStartAt_iff_const C _).mpr hT)
  have hR := PenaltyOne.periodRateAt_of_ownStartAt C hmakes _ hO
  obtain ⟨Δ, hΔ, hfam⟩ := PenaltyOne.sliceGapAt_of_periodRateAt C hmakes _ hR
  have hD := PenaltyOne.periodDefectAt_of_periodRateAt C _ hR
  have hCh := PenaltyOne.chessDefectAt hg C hmakes _ S F hD
  have hQ := PenaltyOne.quadThermalAt C hmakes _ hCh
  have hTh := PenaltyOne.thermalAt C _ hQ
  exact sectorGapFamily_of_pairs C o hΔ hfam hTh

/-- **The gap by sectors at every simple group (open).** -/
def FamilySectorGap : Prop := ∀ g : GaugeGroup, g.IsSimple → SectorGapAt g

/-- **The door by sectors.** -/
theorem jointExistenceWithGap_of_sectorGap (h : FamilySectorGap) : JointExistenceWithGap :=
  ConnectedStart.jointExistenceWithGap_iff.mpr fun g hg => jointExistenceWithGapAt_of_sectorGapAt g hg (h g hg)

end YangMills.SectorBridge
