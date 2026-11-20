import YMGap.CubeLattice
import YMGap.SectorBridge

/-!
# Line A's bridge on the A₁g sector (2026-11-19)

## Where this comes from

Tom, 2026-11-19: "Yes, the bridge". `CubeLattice` gives the terminal from `LatticeCubeGap`: their lattice gap
inequality on the 48 images of every family of tests. Line A reaches its lattice inequality through transfer forms
(`TimeDefectRoute.PairRep`): the pairs are limits of `Σ_{m,n} w_{mn} μ_nᵘ μ_mᵛ` with `w ≥ 0` over finite spectra. The
gap combination needs the ratio for the states `n` that the top row reaches (term `(a − 1)(a − κ) ≥ 0`). The terms
of an excited `m` are the thermal part (`≥ −b²/4`). For a cube-symmetric family on a spectrum adapted to the cube,
the top state is cube-fixed and the insertion commutes with the cube. So the top row reaches only A₁g states, and the
ratio is needed only on them.

## The mechanism

`gap_form_ge_reach` is line A's T7b (`gap_form_ge`) with the ratio asked only on a set `A` of states containing every
state the top row reaches. `CubeRep` is a transfer form labelled by such a set at each step, and `CubeRep.gap` is the
limit form. `LatticeCubeRep` is one for the orbit families. `CubeSliceGapFamily` asks a rate `Δ`, the ratio
`e^{−Δa}` on the labelled states, and the excited part below any `ε`. Then `latticeCubeGapAbove_of_cubeSliceGap`
gives `CubeLattice.LatticeCubeGapAbove` at `ℓ = 1/2`, `κ = e^{−Δ}`, which `latticeCubeGapAbove_iff` and `CubeSector`
carry to the selected phase's A₁g gap and its mass gap. Line A's own transfer form, with every state labelled, gives
the input from line A's bridge inputs (`cubeSliceGapFamily_of_pairs`) and from line A's start (`cubeSliceGapAt_of_startAt`,
the chain of `ConnectedStart`). So this door asks no more than line A.

## What is here

* **`gap_form_ge_reach`**; `CubeRep`, `CubeRep.ratio`, **`CubeRep.gap`**; `PairRep.toCubeRep`.
* `LatticeCubeRep`, `CubeSliceGapFamily`, **`latticeCubeGapAbove_of_cubeSliceGap`**, **`cubeSliceGapFamily_of_pairs`**.
* `CubeSliceGapAt`, **`jointExistenceWithGapAt_of_cubeSliceGapAt`** (through `CubeLattice`, `CubeSector`, `CubeGap`),
  **`cubeSliceGapAt_of_startAt`**, `FamilyCubeSliceGap`, **`jointExistenceWithGap_of_cubeSliceGap`**.

## What is open

* **The construction**: a transfer form of the orbit families' pairs on a spectrum adapted to the cube, with `A` the
  A₁g states. Until it exists the input is satisfied only with every state labelled, which is line A's ratio. On
  record: their family is covariant under lattice signed permutations with the same token action as the limit
  (`LatticeFamily.oriented`: `numeric (g·v) (affine g t ∘ x) = numeric v x`), so the orbit family's insertion
  commutes with the lattice cube. Their transfer form diagonalises quadrature matrices of `heat`
  (`BrickPairs.brickQuad`). A cube move permutes the links and reverses some of them, so it need not permute the
  quadrature's tiles. As with the centre twists (`SectorSum`), the cube sectors would then need their own kernels and
  quadratures.
* **The thermal part** is unchanged: the trace at the period runs over every state, so the cube does not reduce it.
* **The A₁g ratio** along the family: the open mathematics, now on one sector.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.CubeBridge

open YM YM.Spec Filter
open YangMills.TraceConcentration YangMills.TimeDefectRoute YangMills.CubeLattice YangMills.CubeSector
  YangMills.CubeGap
open scoped Topology NNReal

/-! ## The spectral core on the states the top row reaches -/

section core

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **T7b on the states the top row reaches.** If the pair weights from the top state reach only states of a set
`A`, and every state of `A` other than the top lies below it by the ratio `r`, `rᵏ ≤ κ ≤ 1`, the gap combination of
the pairs is at least minus a quarter of the excited-state part. Nothing is asked of the states outside `A`. -/
theorem gap_form_ge_reach (S : Spectrum ι) (w : ι → ι → ℝ) (hw : ∀ m n, 0 ≤ w m n) (A : ι → Prop)
    (hreach : ∀ n, w S.top n ≠ 0 → A n) (k R : ℕ) {r κ : ℝ}
    (hr : ∀ i, A i → i ≠ S.top → mu S i ≤ r) (hκ : r ^ k ≤ κ) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    -(thermalPart S w k R / 4) ≤
      κ * form S w 0 (R + 2 * k) - (1 + κ) * form S w k (R + k) + form S w (2 * k) R := by
  have hterm : κ * form S w 0 (R + 2 * k) - (1 + κ) * form S w k (R + k) + form S w (2 * k) R
      = ∑ m, ∑ n, w m n * (mu S m ^ R * (κ * (mu S m ^ k) ^ 2
          - (1 + κ) * (mu S n ^ k * mu S m ^ k) + (mu S n ^ k) ^ 2)) := by
    simp only [form, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    ring
  rw [hterm, ← Finset.add_sum_erase _ _ (Finset.mem_univ S.top)]
  have h1 : 0 ≤ ∑ n, w S.top n * (mu S S.top ^ R * (κ * (mu S S.top ^ k) ^ 2
      - (1 + κ) * (mu S n ^ k * mu S S.top ^ k) + (mu S n ^ k) ^ 2)) := by
    refine Finset.sum_nonneg fun n _ => ?_
    by_cases hw0 : w S.top n = 0
    · rw [hw0, zero_mul]
    refine mul_nonneg (hw _ _) ?_
    simp only [mu_top, one_pow, one_mul, mul_one]
    by_cases hn : n = S.top
    · subst hn; simp only [mu_top, one_pow]; linarith
    · have ha0 : 0 ≤ mu S n ^ k := pow_nonneg (mu_nonneg S n) k
      have ha : mu S n ^ k ≤ κ :=
        (pow_le_pow_left₀ (mu_nonneg S n) (hr n (hreach n hw0) hn) k).trans hκ
      nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr (ha.trans hκ1))]
  have h2 : -(thermalPart S w k R / 4) ≤ ∑ m ∈ Finset.univ.erase S.top, ∑ n, w m n * (mu S m ^ R *
      (κ * (mu S m ^ k) ^ 2 - (1 + κ) * (mu S n ^ k * mu S m ^ k) + (mu S n ^ k) ^ 2)) := by
    have e : -(thermalPart S w k R / 4) =
        ∑ m ∈ Finset.univ.erase S.top, ∑ n, w m n * (mu S m ^ R * (-(1 / 4) * (mu S m ^ k) ^ 2)) := by
      unfold thermalPart
      rw [Finset.sum_div, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_div, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      ring
    rw [e]
    refine Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun n _ => ?_
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (mu_nonneg S m) R)) (hw _ _)
    nlinarith [sq_nonneg (mu S n ^ k - (1 + κ) / 2 * mu S m ^ k),
      mul_nonneg (mul_nonneg hκ0 (by linarith : (0 : ℝ) ≤ 2 - κ)) (sq_nonneg (mu S m ^ k))]
  linarith

end core

/-! ## Transfer forms labelled by the states the top row reaches -/

/-- **A labelled transfer form**: a transfer form of the pairs with a set `A` of states at each step that contains
every state the top row of the weights reaches. For a cube-symmetric family on a cube-adapted spectrum, `A` is the
A₁g states. -/
structure CubeRep (G : YM.Gauge) (β : ℝ) (n : YM.Lattice.Side) (k : ℕ) (P0 P1 P2 : ℝ)
    extends PairRep G β n k P0 P1 P2 where
  A : ∀ j, Fin (d j) → Prop
  reach : ∀ j m, w j (S j).top m ≠ 0 → A j m

namespace CubeRep

variable {G : YM.Gauge} {β : ℝ} {n : YM.Lattice.Side} {k : ℕ} {P0 P1 P2 : ℝ}

/-- The ratio on the labelled states at the step `j`. -/
def ratio (Q : CubeRep G β n k P0 P1 P2) (r : ℝ) (j : ℕ) : Prop :=
  ∀ i : Fin (Q.d j), Q.A j i → i ≠ (Q.S j).top → (Q.S j).lam i / (Q.S j).lam (Q.S j).top ≤ r

/-- **T7b on the labelled states**: the ratio on the labelled states, `rᵏ ≤ κ ≤ 1`, and an excited part eventually
at most `4ε` give the gap combination of the pairs `≥ −ε`. -/
theorem gap (Q : CubeRep G β n k P0 P1 P2) {r κ ε : ℝ} (hr : ∀ᶠ j in atTop, Q.ratio r j)
    (hκ : r ^ k ≤ κ) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hth : ∀ᶠ j in atTop, Q.toPairRep.thermal j ≤ 4 * ε) :
    -ε ≤ κ * P0 - (1 + κ) * P1 + P2 := by
  have hlim : Tendsto (fun j => κ * form (Q.S j) (Q.w j) 0 (Q.R + 2 * k)
      - (1 + κ) * form (Q.S j) (Q.w j) k (Q.R + k) + form (Q.S j) (Q.w j) (2 * k) Q.R) atTop
      (𝓝 (κ * P0 - (1 + κ) * P1 + P2)) :=
    ((Q.tend0.const_mul κ).sub (Q.tend1.const_mul (1 + κ))).add Q.tend2
  refine ge_of_tendsto hlim ?_
  filter_upwards [hr, hth] with j hj hj'
  have hmu : ∀ i, Q.A j i → i ≠ (Q.S j).top → mu (Q.S j) i ≤ r := fun i hA hi => hj i hA hi
  have := gap_form_ge_reach (Q.S j) (Q.w j) (Q.w_nonneg j) (Q.A j) (Q.reach j) k Q.R hmu hκ hκ0 hκ1
  unfold PairRep.thermal at hj'
  linarith

end CubeRep

/-- **Line A's transfer form is labelled by every state.** -/
def _root_.YangMills.TimeDefectRoute.PairRep.toCubeRep {G : YM.Gauge} {β : ℝ} {n : YM.Lattice.Side} {k : ℕ}
    {P0 P1 P2 : ℝ} (Q : PairRep G β n k P0 P1 P2) : CubeRep G β n k P0 P1 P2 :=
  { Q with
    A := fun _ _ => True
    reach := fun _ _ _ => trivial }

/-! ## The bridge to the lattice form -/

/-- A labelled transfer form of the reflected pairs of the 48 images of `(W, c)` at the lattice `x`. -/
abbrev LatticeCubeRep {G : YM.Gauge} (C : YM.Family G) (x : ℕ × ℕ) {m : ℕ}
    (W : Fin m → YM.Table.PastTest C.book YM.timeAxis) (c : Fin m → ℂ) : Type :=
  CubeRep G (C.beta x.1 x.2) (C.side x.1 x.2) (C.S.denominator x.1).val
    (pairRe C x (orbitTests W) (orbitTests W) (orbitCoeffs c))
    (pairRe C x (orbitTests W) (fun j => shiftTest (half + half) (orbitTests W j)) (orbitCoeffs c))
    (pairRe C x (orbitTests W) (fun j => shiftTest (half + half + (half + half)) (orbitTests W j)) (orbitCoeffs c))

/-- **The gap on the labelled states along a family**: a rate `Δ > 0` such that for the 48 images of every family of
tests, at all large lattices, the reflected pairs have a labelled transfer form whose ratio on the labelled states is
eventually at most `e^{−Δa}` and whose excited part is eventually below any `ε`. -/
def CubeSliceGapFamily {G : YM.Gauge} (C : YM.Family G) (o : Extraction.Order) : Prop :=
  ∃ Δ : ℝ, 0 < Δ ∧ ∀ (m : ℕ) (W : Fin m → YM.Table.PastTest C.book YM.timeAxis) (c : Fin m → ℂ) (ε : ℝ), 0 < ε →
    ∀ᶠ x in o.fuse, ∃ Q : LatticeCubeRep C x W c,
      (∀ᶠ j in atTop, Q.ratio (Real.exp (-(Δ * C.S.a x.1))) j) ∧ ∀ᶠ j in atTop, Q.toPairRep.thermal j ≤ ε

/-- **The lattice form of the cube-invariant gap from the gap on the labelled states.** -/
theorem latticeCubeGapAbove_of_cubeSliceGap {G : YM.Gauge} (C : YM.Family G) (o : Extraction.Order)
    (h : CubeSliceGapFamily C o) :
    ∃ (ℓ : ℝ≥0) (κ : ℝ), 0 < ℓ ∧ 0 ≤ κ ∧ κ < 1 ∧ LatticeCubeGapAbove C o (ℓ + ℓ) κ := by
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

/-- **Line A's bridge inputs give the gap on the labelled states** (every state labelled): the slice gap along the
family and the vanishing of the excited part of the pairs. -/
theorem cubeSliceGapFamily_of_pairs {G : YM.Gauge} (C : YM.Family G) (o : Extraction.Order) {Δ : ℝ} (hΔ : 0 < Δ)
    (hfam : FamilySliceGap C o Δ)
    (hth : ∀ (m : ℕ) (W : Fin m → YM.Table.PastTest C.book YM.timeAxis) (c : Fin m → ℂ) (ε : ℝ), 0 < ε →
      ∀ᶠ x in o.fuse, ∃ Q : LatticePairRep C x W c, ∀ᶠ j in atTop, Q.thermal j ≤ ε) :
    CubeSliceGapFamily C o := by
  refine ⟨Δ, hΔ, fun m W c ε hε => ?_⟩
  filter_upwards [hfam, hth (orbitN m) (orbitTests W) (orbitCoeffs c) ε hε] with x hx hq
  obtain ⟨Q, hQ⟩ := hq
  refine ⟨Q.toCubeRep, ?_, hQ⟩
  filter_upwards [hx Q.d Q.S Q.traces] with j hj
  intro i _ hi
  exact hj i hi

/-! ## The doors -/

/-- **The gap on the labelled states at one group**, at the families their construction returns (kernel penalty
one). -/
def CubeSliceGapAt (g : GaugeGroup) : Prop :=
  ∀ C : YM.Family g.core, C.Makes → C.path.levels.clock.kernel.penalty = 1 →
    ∀ (o : YM.Extraction.Order) (S : YM.Table C.book), YM.Spec.Final C o S → CubeSliceGapFamily C o

/-- **The door at one group**: the gap on the labelled states at `g` gives the terminal at `g`, through the lattice
form, the mixed cube-invariant sector and the selected A₁g sector. -/
theorem jointExistenceWithGapAt_of_cubeSliceGapAt (g : GaugeGroup) (hg : g.IsSimple) (h : CubeSliceGapAt g) :
    ConnectedStart.JointExistenceWithGapAt g := by
  obtain ⟨C, hpen, hmakes, hreg, orders⟩ := YangMills.constructed.{0, 0} g hg 1 zero_lt_one
  refine ⟨wilsonFamily C, hreg, fun p hp => ?_⟩
  obtain ⟨q, S, F, L, Q, M, X, core, -⟩ := orders ⟨.full, ⟨p, hp⟩⟩
  obtain ⟨ℓ, κ, hℓ, -, hκ1, hc⟩ := latticeCubeGapAbove_of_cubeSliceGap C _ (h C hmakes hpen _ S F)
  have hon := gapAboveOn_mono (le_max_left κ (1 / 2)) ((latticeCubeGapAbove_iff F).mp hc)
  have hm0 : (0 : ℝ) < max κ (1 / 2) := lt_max_of_lt_right (by norm_num)
  have hm1 : max κ (1 / 2) < 1 := max_lt hκ1 (by norm_num)
  have hs0 : 0 < Real.sqrt (max κ (1 / 2)) := Real.sqrt_pos.mpr hm0
  have hs1 : Real.sqrt (max κ (1 / 2)) < 1 := by
    calc Real.sqrt (max κ (1 / 2)) < Real.sqrt 1 := Real.sqrt_lt_sqrt hm0.le hm1
      _ = 1 := Real.sqrt_one
  obtain ⟨Δ, hΔ⟩ := hasMassGap_of_cubeGap F Q core hℓ hs0 hs1 (cubeGap_of_gapAboveOn F hℓ hm0 hm1 hon)
  exact ⟨q.per, q.per.monotone, hierarchy F Q, core, Δ, hΔ⟩

/-- **Line A's start at a group gives the gap on the labelled states there** (the chain of `ConnectedStart`, every
state labelled). So this door asks no more than line A's start. -/
theorem cubeSliceGapAt_of_startAt (g : GaugeGroup) (hg : g.IsSimple) (h : ConnectedStart.StartAt g) :
    CubeSliceGapAt g := by
  intro C hmakes hpen o S F
  have hT := h C hmakes hpen o S F
  have hO := PenaltyOne.ownStartAt_of_torusStartAt C _ ((CentrelessDoors.torusStartAt_iff_const C _).mpr hT)
  have hR := PenaltyOne.periodRateAt_of_ownStartAt C hmakes _ hO
  obtain ⟨Δ, hΔ, hfam⟩ := PenaltyOne.sliceGapAt_of_periodRateAt C hmakes _ hR
  have hD := PenaltyOne.periodDefectAt_of_periodRateAt C _ hR
  have hCh := PenaltyOne.chessDefectAt hg C hmakes _ S F hD
  have hQ := PenaltyOne.quadThermalAt C hmakes _ hCh
  have hTh := PenaltyOne.thermalAt C _ hQ
  exact cubeSliceGapFamily_of_pairs C o hΔ hfam hTh

/-- **The gap on the labelled states at every simple group (open).** -/
def FamilyCubeSliceGap : Prop := ∀ g : GaugeGroup, g.IsSimple → CubeSliceGapAt g

/-- **The door.** -/
theorem jointExistenceWithGap_of_cubeSliceGap (h : FamilyCubeSliceGap) : JointExistenceWithGap :=
  ConnectedStart.jointExistenceWithGap_iff.mpr fun g hg =>
    jointExistenceWithGapAt_of_cubeSliceGapAt g hg (h g hg)

end YangMills.CubeBridge
