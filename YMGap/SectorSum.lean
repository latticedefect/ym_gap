import YMGap.SectorBridge
import YMGap.BrickPairs

/-!
# The bridge by sectors as a sum, and quadrature data by sectors (2026-11-19)

## Where this comes from

Tom, 2026-11-19: "Yes, build it" (the transfer form of their pairs split by the joint electric-flux sectors, after
`SectorBridge`). Their transfer form (`BrickPairs.brickQuad`, `TransferTrace.QuadPairs.toPairRep`) diagonalises one
quadrature matrix `H` of `heat`. The twists do not permute the tiles of their quadrature (`YM.Analysis.Quad`), so the
sectors are split at the level of the kernels: each sector `e` gets its own kernel (`FluxCost.sector`,
`JointFlux.jointKernel`), its own quadrature matrices, its own spectrum and its own top. This file is the matrix
side: a transfer form that is a **sum over sectors**, each with its own spectrum, and the bridge for it.

## What is here

* `SumRep N k P0 P1 P2`: for each of `N` sectors, spectra and weights `≥ 0`; the pairs are the limits of the sums over
  the sectors of the transfer forms. `ratio` (in every sector, every non-top eigenvalue below `r` times that
  sector's top), `excited` (the sum of the sectors' excited parts); **`SumRep.gap`**.
* `LatticeSumRep`, `SumGapFamily`, **`latticeGapAbove_of_sumGap`**, `SumGapAt`,
  **`jointExistenceWithGapAt_of_sumGapAt`**, `FamilySumGap`, **`jointExistenceWithGap_of_sumGap`**.
  `PairRep.toSumRep` (one sector) and **`sumGapAt_of_startAt`**: line A's start at a group gives the input.
* `SectorQuad N k P0 P1 P2`: for each sector and step a positive semidefinite `H` and an `A` on one index type, a
  normalisation `z > 0`; the pairs are the limits of `Σ_e re tr(A_e* H_eᵘ A_e H_eᵛ)/z`. `specE` (the spectrum of
  `H_e` when its trace is positive, else a placeholder), `wE`; **`form_eqE`**: each sector's transfer form is its
  normalised trace (a sector of zero trace has `H_e = 0` and adds nothing); **`SectorQuad.toSumRep`**.

## Not here

The quadrature of their sector kernels and the identity that the sectors add up to the pair (`SectorKernel`).
## On the route (2026-11-19)

`SumRep`, `SectorQuad` and `jointExistenceWithGap_of_sumGap` are the last steps of the route
`QuarterTwist.jointExistenceWithGap_of_sectorDefect`.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.SectorSum

open YM YM.Spec Filter Matrix
open YangMills.TraceConcentration YangMills.TimeDefectRoute YangMills.TransferTrace
open scoped Topology NNReal ComplexOrder

/-! ## Transfer forms that are sums over sectors -/

/-- **A transfer form by sectors, as a sum.** For each of `N` sectors, spectra and weights `≥ 0`, each sector with its
own top; the pairs at the shifts `0`, `k`, `2k` are the limits of the sums over the sectors of the transfer forms. -/
structure SumRep (N k : ℕ) (P0 P1 P2 : ℝ) where
  d : Fin N → ℕ → ℕ
  S : ∀ e j, Spectrum (Fin (d e j))
  R : ℕ
  w : ∀ e j, Fin (d e j) → Fin (d e j) → ℝ
  w_nonneg : ∀ e j m n, 0 ≤ w e j m n
  tend0 : Tendsto (fun j => ∑ e, form (S e j) (w e j) 0 (R + 2 * k)) atTop (𝓝 P0)
  tend1 : Tendsto (fun j => ∑ e, form (S e j) (w e j) k (R + k)) atTop (𝓝 P1)
  tend2 : Tendsto (fun j => ∑ e, form (S e j) (w e j) (2 * k) R) atTop (𝓝 P2)

namespace SumRep

variable {N k : ℕ} {P0 P1 P2 : ℝ}

/-- The ratio by sectors at the step `j`: in every sector, every eigenvalue other than the sector's top lies below `r`
times it. -/
def ratio (Q : SumRep N k P0 P1 P2) (r : ℝ) (j : ℕ) : Prop :=
  ∀ e (i : Fin (Q.d e j)), i ≠ (Q.S e j).top → (Q.S e j).lam i / (Q.S e j).lam (Q.S e j).top ≤ r

/-- The excited part at the step `j`: the sum over the sectors of their excited parts. -/
def excited (Q : SumRep N k P0 P1 P2) (j : ℕ) : ℝ := ∑ e, thermalPart (Q.S e j) (Q.w e j) k Q.R

/-- **T7b for a sum over sectors**: the ratio in every sector, `rᵏ ≤ κ ≤ 1`, and an excited part eventually at most
`4ε` give the gap combination of the pairs `≥ −ε`. -/
theorem gap (Q : SumRep N k P0 P1 P2) {r κ ε : ℝ} (hr : ∀ᶠ j in atTop, Q.ratio r j) (hκ : r ^ k ≤ κ)
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hth : ∀ᶠ j in atTop, Q.excited j ≤ 4 * ε) :
    -ε ≤ κ * P0 - (1 + κ) * P1 + P2 := by
  have hlim : Tendsto (fun j => κ * ∑ e, form (Q.S e j) (Q.w e j) 0 (Q.R + 2 * k)
      - (1 + κ) * ∑ e, form (Q.S e j) (Q.w e j) k (Q.R + k) + ∑ e, form (Q.S e j) (Q.w e j) (2 * k) Q.R) atTop
      (𝓝 (κ * P0 - (1 + κ) * P1 + P2)) :=
    ((Q.tend0.const_mul κ).sub (Q.tend1.const_mul (1 + κ))).add Q.tend2
  refine ge_of_tendsto hlim ?_
  filter_upwards [hr, hth] with j hj hj'
  have hsec : ∀ e, -(thermalPart (Q.S e j) (Q.w e j) k Q.R / 4) ≤
      κ * form (Q.S e j) (Q.w e j) 0 (Q.R + 2 * k) - (1 + κ) * form (Q.S e j) (Q.w e j) k (Q.R + k)
        + form (Q.S e j) (Q.w e j) (2 * k) Q.R :=
    fun e => gap_form_ge (Q.S e j) (Q.w e j) (Q.w_nonneg e j) k Q.R (fun i hi => hj e i hi) hκ hκ0 hκ1
  have hs := Finset.sum_le_sum fun e (_ : e ∈ Finset.univ) => hsec e
  have key : κ * ∑ e, form (Q.S e j) (Q.w e j) 0 (Q.R + 2 * k)
      - (1 + κ) * ∑ e, form (Q.S e j) (Q.w e j) k (Q.R + k) + ∑ e, form (Q.S e j) (Q.w e j) (2 * k) Q.R
      = ∑ e, (κ * form (Q.S e j) (Q.w e j) 0 (Q.R + 2 * k) - (1 + κ) * form (Q.S e j) (Q.w e j) k (Q.R + k)
        + form (Q.S e j) (Q.w e j) (2 * k) Q.R) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  have h2 : ∑ e, -(thermalPart (Q.S e j) (Q.w e j) k Q.R / 4) = -(Q.excited j / 4) := by
    rw [Finset.sum_neg_distrib, excited, Finset.sum_div]
  linarith

end SumRep

/-- Line A's transfer form is the case of one sector. -/
def _root_.YangMills.TimeDefectRoute.PairRep.toSumRep {G : YM.Gauge} {β : ℝ} {n : YM.Lattice.Side} {k : ℕ}
    {P0 P1 P2 : ℝ} (Q : PairRep G β n k P0 P1 P2) : SumRep 1 k P0 P1 P2 where
  d := fun _ => Q.d
  S := fun _ => Q.S
  R := Q.R
  w := fun _ => Q.w
  w_nonneg := fun _ => Q.w_nonneg
  tend0 := by simpa only [Fin.sum_univ_one] using Q.tend0
  tend1 := by simpa only [Fin.sum_univ_one] using Q.tend1
  tend2 := by simpa only [Fin.sum_univ_one] using Q.tend2

/-! ## The door -/

/-- A transfer form by sectors, as a sum, of the reflected pairs of `(W, c)` at the lattice `x`. -/
abbrev LatticeSumRep {G : YM.Gauge} (C : YM.Family G) (x : ℕ × ℕ) {m : ℕ}
    (W : Fin m → YM.Table.PastTest C.book YM.timeAxis) (c : Fin m → ℂ) (N : ℕ) : Type :=
  SumRep N (C.S.denominator x.1).val
    (pairRe C x W W c) (pairRe C x W (fun j => shiftTest (half + half) (W j)) c)
    (pairRe C x W (fun j => shiftTest (half + half + (half + half)) (W j)) c)

/-- **The gap by sectors, as a sum, along a family**: a rate `Δ > 0` such that for every combination of past tests,
at all large lattices, the reflected pairs are a sum over sectors of transfer forms whose ratios are eventually at
most `e^{−Δa}` in every sector and whose excited part is eventually below any `ε`. -/
def SumGapFamily {G : YM.Gauge} (C : YM.Family G) (o : Extraction.Order) : Prop :=
  ∃ Δ : ℝ, 0 < Δ ∧ ∀ (m : ℕ) (W : Fin m → YM.Table.PastTest C.book YM.timeAxis) (c : Fin m → ℂ) (ε : ℝ), 0 < ε →
    ∀ᶠ x in o.fuse, ∃ (N : ℕ) (Q : LatticeSumRep C x W c N),
      (∀ᶠ j in atTop, Q.ratio (Real.exp (-(Δ * C.S.a x.1))) j) ∧ ∀ᶠ j in atTop, Q.excited j ≤ ε

/-- **The gap inequality from the gap by sectors.** -/
theorem latticeGapAbove_of_sumGap {G : YM.Gauge} (C : YM.Family G) (o : Extraction.Order) (h : SumGapFamily C o) :
    ∃ (ℓ : ℝ≥0) (κ : ℝ), 0 < ℓ ∧ 0 ≤ κ ∧ κ < 1 ∧ LatticeGapAbove C o (ℓ + ℓ) κ := by
  obtain ⟨Δ, hΔ, hfam⟩ := h
  refine ⟨half, Real.exp (-Δ), by unfold half; positivity, (Real.exp_pos _).le,
    Real.exp_lt_one_iff.mpr (by linarith), ?_⟩
  intro m W c ε hε
  filter_upwards [hfam m W c (4 * ε) (by positivity)] with x hx
  obtain ⟨N, Q, hr, hth⟩ := hx
  have hk : Real.exp (-(Δ * C.S.a x.1)) ^ (C.S.denominator x.1).val = Real.exp (-Δ) := by
    rw [← Real.exp_nat_mul]
    congr 1
    have hd : ((C.S.denominator x.1).val : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (C.S.denominator x.1).ne_zero
    show ((C.S.denominator x.1).val : ℝ) * -(Δ * ((C.S.denominator x.1).val : ℝ)⁻¹) = -Δ
    field_simp
  exact Q.gap hr hk.le (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by linarith)) hth

/-- The gap by sectors, as a sum, at one group, at the families their construction returns. -/
def SumGapAt (g : GaugeGroup) : Prop :=
  ∀ C : YM.Family g.core, C.Makes → C.path.levels.clock.kernel.penalty = 1 →
    ∀ (o : YM.Extraction.Order) (S : YM.Table C.book), YM.Spec.Final C o S → SumGapFamily C o

/-- **The door by sectors, as a sum, at one group.** -/
theorem jointExistenceWithGapAt_of_sumGapAt (g : GaugeGroup) (hg : g.IsSimple) (h : SumGapAt g) :
    ConnectedStart.JointExistenceWithGapAt g := by
  obtain ⟨C, hpen, hmakes, hreg, orders⟩ := YangMills.constructed.{0, 0} g hg 1 zero_lt_one
  refine ⟨wilsonFamily C, hreg, fun p hp => ?_⟩
  obtain ⟨q, S, F, L, Q, M, X, core, -⟩ := orders ⟨.full, ⟨p, hp⟩⟩
  obtain ⟨ℓ, κ, hℓ, -, hκ1, hc⟩ := latticeGapAbove_of_sumGap C _ (h C hmakes hpen _ S F)
  obtain ⟨Δ', hΔ'⟩ := hasMassGap_of_gapAbove F Q core hℓ hκ1 (gapAbove_of_lattice F hc)
  exact ⟨q.per, q.per.monotone, hierarchy F Q, core, Δ', hΔ'⟩

/-- The gap by sectors, as a sum, at every simple group (open). -/
def FamilySumGap : Prop := ∀ g : GaugeGroup, g.IsSimple → SumGapAt g

/-- **The door by sectors, as a sum.** -/
theorem jointExistenceWithGap_of_sumGap (h : FamilySumGap) : JointExistenceWithGap :=
  ConnectedStart.jointExistenceWithGap_iff.mpr fun g hg => jointExistenceWithGapAt_of_sumGapAt g hg (h g hg)

/-- **Line A's start at a group gives the gap by sectors there** (one sector). -/
theorem sumGapAt_of_startAt (g : GaugeGroup) (hg : g.IsSimple) (h : ConnectedStart.StartAt g) : SumGapAt g := by
  intro C hmakes hpen o S F
  have hT := h C hmakes hpen o S F
  have hO := PenaltyOne.ownStartAt_of_torusStartAt C _ ((CentrelessDoors.torusStartAt_iff_const C _).mpr hT)
  have hR := PenaltyOne.periodRateAt_of_ownStartAt C hmakes _ hO
  obtain ⟨Δ, hΔ, hfam⟩ := PenaltyOne.sliceGapAt_of_periodRateAt C hmakes _ hR
  have hD := PenaltyOne.periodDefectAt_of_periodRateAt C _ hR
  have hCh := PenaltyOne.chessDefectAt hg C hmakes _ S F hD
  have hQ := PenaltyOne.quadThermalAt C hmakes _ hCh
  have hTh := PenaltyOne.thermalAt C _ hQ
  refine ⟨Δ, hΔ, fun m W c ε hε => ?_⟩
  filter_upwards [hfam, hTh m W c ε hε] with x hx hq
  obtain ⟨Q, hQ'⟩ := hq
  refine ⟨1, Q.toSumRep, ?_, ?_⟩
  · filter_upwards [hx Q.d Q.S Q.traces] with j hj
    intro e i hi
    exact hj i hi
  · filter_upwards [hQ'] with j hj
    rw [SumRep.excited, Fin.sum_univ_one]
    exact hj

/-! ## Quadrature data by sectors -/

/-- **Quadrature data by sectors.** For each of `N` sectors and each step, a positive semidefinite matrix `H` and a
matrix `A` on one nonempty index type, a normalisation `z > 0` and a remaining period `R`; the pairs are the limits
of the sums over the sectors of `re tr(A_e* H_eᵘ A_e H_eᵛ) / z`, `u + v = R + 2k`. -/
structure SectorQuad (N k : ℕ) (P0 P1 P2 : ℝ) where
  d : ℕ → ℕ
  ne : ∀ j, 0 < d j
  H : Fin N → ∀ j, Matrix (Fin (d j)) (Fin (d j)) ℂ
  psd : ∀ e j, (H e j).PosSemidef
  A : Fin N → ∀ j, Matrix (Fin (d j)) (Fin (d j)) ℂ
  z : ℕ → ℝ
  z_pos : ∀ j, 0 < z j
  R : ℕ
  tend0 : Tendsto (fun j => ∑ e, (trace (star (A e j) * H e j ^ 0 * A e j * H e j ^ (R + 2 * k))).re / z j) atTop
    (𝓝 P0)
  tend1 : Tendsto (fun j => ∑ e, (trace (star (A e j) * H e j ^ k * A e j * H e j ^ (R + k))).re / z j) atTop
    (𝓝 P1)
  tend2 : Tendsto (fun j => ∑ e, (trace (star (A e j) * H e j ^ (2 * k) * A e j * H e j ^ R)).re / z j) atTop
    (𝓝 P2)

/-- The spectrum of one state (the others at `0`): the placeholder of a sector of trace `0`, with ratio `0`. -/
def unitSpec {d : ℕ} (h : 0 < d) : Spectrum (Fin d) where
  lam := fun i => if i = ⟨0, h⟩ then 1 else 0
  nonneg := fun i => by split_ifs <;> norm_num
  top := ⟨0, h⟩
  top_pos := by rw [if_pos rfl]; exact one_pos
  le_top := fun i => by rw [if_pos rfl]; split_ifs <;> norm_num

/-- A positive semidefinite matrix of trace `0` is `0`. -/
lemma eq_zero_of_trace {d : ℕ} {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.PosSemidef) (h : ¬ 0 < (trace H).re) :
    H = 0 := by
  have h0 : 0 ≤ trace H := hH.trace_nonneg
  have hre : (trace H).re = 0 := le_antisymm (not_lt.mp h) (Complex.nonneg_iff.mp h0).1
  have him : (trace H).im = 0 := ((Complex.nonneg_iff.mp h0).2).symm
  exact hH.trace_eq_zero_iff.mp (Complex.ext hre him)

namespace SectorQuad

variable {N k : ℕ} {P0 P1 P2 : ℝ} (Q : SectorQuad N k P0 P1 P2)

/-- The spectrum of the sector `e` at the step `j`: that of `H_e` when its trace is positive. -/
def specE (e : Fin N) (j : ℕ) : Spectrum (Fin (Q.d j)) :=
  if h : 0 < (trace (Q.H e j)).re then specOf (Q.H e j) (Q.psd e j) h else unitSpec (Q.ne j)

/-- The weights of the sector `e`: `|B_{nm}|² λ_topᴿ⁺²ᵏ / z`, `B = U* A U` in the eigenbasis of `H_e`; `0` for a sector
of trace `0`. -/
def wE (e : Fin N) (j : ℕ) (m n : Fin (Q.d j)) : ℝ :=
  if 0 < (trace (Q.H e j)).re then
    ‖conjB (Q.psd e j).1 (Q.A e j) n m‖ ^ 2 * (Q.specE e j).lam (Q.specE e j).top ^ (Q.R + 2 * k) / Q.z j
  else 0

lemma wE_nonneg (e : Fin N) (j : ℕ) (m n : Fin (Q.d j)) : 0 ≤ Q.wE e j m n := by
  unfold wE
  split_ifs
  · exact div_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg (Q.specE e j).top_pos.le _)) (Q.z_pos j).le
  · exact le_rfl

/-- **Each sector's transfer form is its normalised trace**, for `u + v = R + 2k ≥ 1`. -/
lemma form_eqE (e : Fin N) (j : ℕ) {u v : ℕ} (huv : u + v = Q.R + 2 * k) (h1 : 1 ≤ u + v) :
    form (Q.specE e j) (Q.wE e j) u v = (trace (star (Q.A e j) * Q.H e j ^ u * Q.A e j * Q.H e j ^ v)).re / Q.z j := by
  by_cases h : 0 < (trace (Q.H e j)).re
  · have hS : Q.specE e j = specOf (Q.H e j) (Q.psd e j) h := by unfold specE; rw [dif_pos h]
    rw [re_trace_pair (Q.H e j) (Q.psd e j).1 (Q.A e j) u v, Finset.sum_div]
    unfold form
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun n' _ => ?_
    have ht : (Q.specE e j).lam (Q.specE e j).top ≠ 0 := (Q.specE e j).top_pos.ne'
    have hz : Q.z j ≠ 0 := (Q.z_pos j).ne'
    have hlam : ∀ i, (Q.specE e j).lam i = (Q.psd e j).1.eigenvalues i := fun i => by rw [hS]; rfl
    unfold wE mu
    rw [if_pos h, ← huv, div_pow, div_pow, pow_add, hlam n', hlam m]
    rw [hlam] at ht ⊢
    field_simp
  · have hH := eq_zero_of_trace (Q.psd e j) h
    have hw : ∀ m n, Q.wE e j m n = 0 := fun m n => by unfold wE; rw [if_neg h]
    have hl : form (Q.specE e j) (Q.wE e j) u v = 0 := by
      unfold form; simp only [hw, zero_mul, Finset.sum_const_zero]
    rw [hl, hH]
    rcases Nat.eq_zero_or_pos v with hv | hv
    · have hu : 0 < u := by omega
      rw [hv, zero_pow hu.ne']
      simp
    · rw [zero_pow hv.ne']
      simp

/-- **A transfer form by sectors, as a sum, from quadrature data by sectors** (`k ≥ 1`). -/
def toSumRep (hk : 0 < k) : SumRep N k P0 P1 P2 where
  d := fun _ => Q.d
  S := Q.specE
  R := Q.R
  w := Q.wE
  w_nonneg := Q.wE_nonneg
  tend0 := Q.tend0.congr fun j => Finset.sum_congr rfl fun e _ => (Q.form_eqE e j (by ring) (by omega)).symm
  tend1 := Q.tend1.congr fun j => Finset.sum_congr rfl fun e _ => (Q.form_eqE e j (by ring) (by omega)).symm
  tend2 := Q.tend2.congr fun j => Finset.sum_congr rfl fun e _ => (Q.form_eqE e j (by ring) (by omega)).symm

end SectorQuad

end YangMills.SectorSum
