import YMGap.OpeningTraceWilson
import YMGap.HolonomyTrace
import YMGap.PhaseGap

/-!
# The time-defect route to the terminal (2026-11-17)

Tom: "go back to your list there is so much new lean in the ym gap have you been wiring it together".

## Where this comes from

`OpeningTraceWilson.wilson_gap` proves, on the submission's own transfer kernel `heat`, a ratio of the time
transfer spectra that does not depend on the spatial side along a diagonal of boxes, from two inputs on the time
defect: `WilsonDiagonalGrowth` (a) and `WilsonTimeDefectSmall` (b) (plan row A4′). It stopped at a fixed coupling
`β`, and its docstring says it is "not on a route to `JointExistenceWithGap`": from the ratio at fixed `β` to
`LatticeGapAbove` for their family, whose `β` runs with the cutoff, is plan step T7, together with the choice of a
box of fixed physical size. This file states those two missing steps as named statements and writes the theorems
that join `wilson_gap` to the terminal through them. With it the chain under `wilson_gap` (`OpeningTrace`,
`SliceDoubling`, `SliceGap`, `SliceGaussLaw`, `TraceConcentration`) and `HolonomyTrace` are on a route
(`dag/ROUTES.md`, 2026-11-17: modules on a route 25 → 33 of 122).

## What is here

* `SliceRatio G β n r`: the time transfer spectra of `heat` at coupling `β` over the spatial torus of side `n` have
  every non-top eigenvalue eventually at most `r` times the top one, in the form `wilson_gap` returns (finite
  quadrature spectra whose traces converge to the Wilson partition functions at every time period).
  `sliceRatio_mono`: monotone in `r`.
* `FamilySliceGap C o Δ`: along the family, at all large lattices `(N, p)` of the order, `SliceRatio` at the
  family's coupling `C.beta N p` and side `C.side N p` with `r = exp(−Δ · a_N)`, `a_N = C.S.a N` the lattice
  spacing: a gap `Δ` in physical units.
* **`SliceTransferBridge` (T7; construction, not proved here).** For a family carrying their history (`Makes`) and a
  `Final`, `FamilySliceGap C o Δ` gives `LatticeGapAbove C o (ℓ + ℓ) κ` for some `ℓ > 0`, `0 ≤ κ < 1`. The content:
  the reflected two-point pairs of their smeared insertions on the torus `(N, p)` are matrix elements of powers of
  the transfer operator (reflection positivity and the transfer-matrix representation on their lattice), the
  quadrature spectra are its eigenvalues, the time period `C.side N p → ∞` removes the thermal correction (the slack
  `ε` of `LatticeGapAbove`), and a shift by a physical time not on the lattice is absorbed by the smoothness of the
  test functions. For `x ∈ {1} ∪ [0, κ]` one has `κ − (1 + κ) x + x² = (x − 1)(x − κ) ≥ 0`, which is why a ratio
  `≤ κ` at the time `ℓ + ℓ` gives the inequality with that `κ`.
* **`FamilyTimeDefect` (the input of row A4′ along the family; open).** At all large lattices of the order, a box
  `(N₀, n₀)` with `C.side N p = 2ᵏ n₀`, `log ρ / N₀ ≤ −Δ a_N` (the box has time extent at most `|log ρ| / Δ` in
  physical units: fixed physical size) and the inputs (a), (b) at the family's coupling.
* `beta_nonneg`: the family's coupling is positive at every lattice, from `Selected.represents` (the band
  `β ∈ [hatBeta/2, 2 hatBeta]`) and `Fits.delayed` (`1 < hatBeta`). Not an input.
* **`sliceRatio_of_timeDefect`**: `wilson_gap` at one lattice. **`familySliceGapInput_of_timeDefect`**: along the
  family.
* The second source of the ratio, track I (I1, plan row A5): `SliceDominated G β n r`, the spectra dominated by a
  confined holonomy integral (`HolonomyTrace.Dominated`) with letters `x_a ≤ r`; **`sliceRatio_of_dominated`**
  (`HolonomyTrace.ratio_le_max_letter` on each spectrum); `FamilyDominated` (open: letters at most `exp(−Δ a_N)` at
  every large lattice); **`familySliceGapInput_of_dominated`**. Bosonic letters only: pure Yang–Mills has no
  fermionic ones, so `EvenOddTrace.DominatedS` is not needed.
* **Doors:** `jointExistenceWithGap_of_sliceGap` (from `FamilySliceGapInput` and `SliceTransferBridge`),
  **`jointExistenceWithGap_of_timeDefect`** (from `FamilyTimeDefect` and `SliceTransferBridge`),
  **`jointExistenceWithGap_of_dominated`** (from `FamilyDominated` and `SliceTransferBridge`). Their proofs are
  those of `PhaseGap.jointExistenceWithGap_of_gap` with `OneScaleGap` replaced by the bridge, which is asked only
  for families with `Makes` (the family `YangMills.constructed` returns has it).
  `oneScaleGap_of_sliceGap_makes`: the same, as `OneScaleGap` restricted to such families. All three doors: axioms
  `propext`, `Classical.choice`, `Quot.sound`.

## What is open

`SliceTransferBridge` (T7: construction, no new idea, the transfer-matrix representation of their reflected pairs),
and one of the two inputs: `FamilyTimeDefect` ((a) along a diagonal and (b) at a box of fixed physical size, as the
coupling runs) or `FamilyDominated` (I1 at every large lattice). No `sorry` in this file: they are hypotheses of the
doors, named here.

## What it does not wire

`TraceFamily`, `TraceCountable` and `TraceDoublingFour` (the defect of a box in two or four directions) give a ratio
only for a partition function that is a trace in each direction (`hZ`, `hZ'`): their tori with unequal periods and
a transfer operator in a spatial direction (T6) are not built, so they do not feed `SliceRatio` yet.
`FiniteVolumeGap` bounds the operator `heat` itself, with a constant `1 − e^{−2β|tiles|}` that tends to one with the
volume; it is not a `FamilySliceGap`, and the identification of its eigenvalues with the quadrature spectra is part of
T7.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills

open YM YM.Spec YM.OPE YM.OPE.Orbits YM.Boundary
open MeasureTheory Filter
open YM.Slice YM.TimeKernel
open YangMills.SliceGaussLaw YangMills.TraceConcentration YangMills.OpeningTrace YangMills.OpeningTraceWilson
open scoped Topology NNReal

namespace TimeDefectRoute

/-- **The time transfer spectra at one lattice have relative ratio at most `r`**: finite spectra whose traces
converge to the Wilson partition functions over the spatial torus of side `n` at every time period, and whose every
non-top eigenvalue is eventually at most `r` times the top one. The form `OpeningTraceWilson.wilson_gap` returns. -/
def SliceRatio (G : YM.Gauge) (β : ℝ) (n : YM.Lattice.Side) (r : ℝ) : Prop :=
  ∃ (d : ℕ → ℕ) (S : ∀ j, Spectrum (Fin (d j))),
    (∀ N, 0 < N → Tendsto (fun j => (S j).Z N) atTop
      (𝓝 (periodZ (G := G) (n := n) YM.timeAxis β N).re)) ∧
    ∀ᶠ j in atTop, ∀ i : Fin (d j), i ≠ (S j).top → (S j).lam i / (S j).lam (S j).top ≤ r

lemma sliceRatio_mono {G : YM.Gauge} {β : ℝ} {n : YM.Lattice.Side} {r r' : ℝ} (h : SliceRatio G β n r)
    (hr : r ≤ r') : SliceRatio G β n r' := by
  obtain ⟨d, S, hS, hev⟩ := h
  exact ⟨d, S, hS, hev.mono fun j hj i hi => (hj i hi).trans hr⟩

/-- **A gap `Δ` of the time transfer spectra along the family, in physical units**: at all large lattices `(N, p)`
of the order, the ratio at the family's coupling and side is at most `exp(−Δ a_N)`, `a_N` the lattice spacing. -/
def FamilySliceGap {G : YM.Gauge} (C : YM.Family G) (o : Extraction.Order) (Δ : ℝ) : Prop :=
  ∀ᶠ x in o.fuse, SliceRatio G (C.beta x.1 x.2) (C.side x.1 x.2) (Real.exp (-(Δ * C.S.a x.1)))

/-- **The input on the spectra (open).** For every family carrying their history and every `Final` on it, a gap
`Δ > 0` of the time transfer spectra along the family. -/
def FamilySliceGapInput : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∀ C : YM.Family g.core, C.Makes →
    ∀ (o : Extraction.Order) (S : Table C.book), Final C o S → ∃ Δ : ℝ, 0 < Δ ∧ FamilySliceGap C o Δ

/-- **T7: from the transfer spectra to the lattice gap inequality (construction; not proved here).** For a family
carrying their history and a `Final` on it, a gap of the time transfer spectra along the family gives the lattice
gap inequality at some time `ℓ + ℓ > 0` with `κ < 1`. The reflected pairs of their smeared insertions are matrix
elements of powers of the transfer operator on each torus; the quadrature spectra are its eigenvalues; the time
period tends to infinity along the order, and the slack `ε` of `LatticeGapAbove` takes the thermal correction and
the shift by a time off the lattice. `(x − 1)(x − κ) ≥ 0` on `{1} ∪ [0, κ]`. -/
def SliceTransferBridge : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∀ C : YM.Family g.core, C.Makes →
    ∀ (o : Extraction.Order) (S : Table C.book), Final C o S → ∀ Δ : ℝ, 0 < Δ → FamilySliceGap C o Δ →
      ∃ (ℓ : ℝ≥0) (κ : ℝ), 0 < ℓ ∧ 0 ≤ κ ∧ κ < 1 ∧ LatticeGapAbove C o (ℓ + ℓ) κ

/-- **The input of row A4′ along the family (open).** At all large lattices `(N, p)` of the order: a box
`(N₀, n₀)` whose spatial side doubles `k` times to the family's side, whose time extent `N₀ a_N` is at most
`|log ρ| / Δ` (a box of fixed physical size), at which the time defect is small (b) and grows by at most `c` along
the diagonal (a), at the family's coupling. -/
def FamilyTimeDefect : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∀ C : YM.Family g.core, C.Makes →
    ∀ (o : Extraction.Order) (S : Table C.book), Final C o S → ∃ Δ : ℝ, 0 < Δ ∧
      ∀ᶠ x in o.fuse, ∃ (c ρ : ℝ) (N₀ n₀ k : ℕ), 0 < N₀ ∧ 0 < n₀ ∧ 1 ≤ c ∧ 0 < ρ ∧ ρ < 1 ∧
        ((C.side x.1 x.2 : ℕ+) : ℕ) = 2 ^ k * n₀ ∧ Real.log ρ / N₀ ≤ -(Δ * C.S.a x.1) ∧
        WilsonDiagonalGrowth (G := g.core) YM.timeAxis (C.beta x.1 x.2) c N₀ n₀ ∧
        WilsonTimeDefectSmall (G := g.core) YM.timeAxis (C.beta x.1 x.2) c ρ N₀ n₀

/-- **The family's coupling is positive** at every lattice: `Selected.represents` puts `β` in
`[hatBeta/2, 2 hatBeta]` and `Fits.delayed` gives `1 < hatBeta`. -/
theorem beta_nonneg {G : YM.Gauge} {C : YM.Family G} (H : C.Makes) (N p : ℕ) : 0 ≤ C.beta N p := by
  have hb := (H.wilson.represents N p N le_rfl).band.1
  have hd := C.path.levels.fits.delayed N
  show 0 ≤ C.path.β N p N
  linarith

/-- **`wilson_gap` at one lattice**: inputs (a) and (b) at a box whose spatial side doubles `k` times to `n` give
the ratio `exp(log ρ / N₀)` at the side `n`. -/
theorem sliceRatio_of_timeDefect {G : YM.Gauge} {β : ℝ} (hβ : 0 ≤ β) {c ρ : ℝ} (hc : 1 ≤ c) (hρ0 : 0 < ρ)
    (hρ : ρ < 1) {N₀ n₀ k : ℕ} (hN₀ : 0 < N₀) (hn₀ : 0 < n₀) {n : YM.Lattice.Side}
    (hn : (n : ℕ) = 2 ^ k * n₀)
    (hg : WilsonDiagonalGrowth (G := G) YM.timeAxis β c N₀ n₀)
    (hs : WilsonTimeDefectSmall (G := G) YM.timeAxis β c ρ N₀ n₀) :
    SliceRatio G β n (Real.exp (Real.log ρ / N₀)) := by
  have he : n = ⟨2 ^ k * n₀, side_pos k n₀ hn₀⟩ := PNat.eq hn
  subst he
  exact wilson_gap (G := G) YM.timeAxis β hβ hc hρ0 hρ hN₀ hn₀ hg hs k

/-- **The input of row A4′ along the family gives the gap of the spectra along the family.** -/
theorem familySliceGapInput_of_timeDefect (h : FamilyTimeDefect) : FamilySliceGapInput := by
  intro g hg C hm o S F
  obtain ⟨Δ, hΔ, hev⟩ := h g hg C hm o S F
  refine ⟨Δ, hΔ, hev.mono fun x hx => ?_⟩
  obtain ⟨c, ρ, N₀, n₀, k, hN₀, hn₀, hc, hρ0, hρ, hn, hrate, hgr, hsm⟩ := hx
  exact sliceRatio_mono
    (sliceRatio_of_timeDefect (beta_nonneg hm x.1 x.2) hc hρ0 hρ hN₀ hn₀ hn hgr hsm)
    (Real.exp_le_exp.mpr hrate)

/-! ### The second source of the ratio: a trace dominated by a confined holonomy integral (plan I1, A5) -/

/-- **The time transfer spectra at one lattice are dominated by a confined holonomy integral whose letters weigh at
most `r`**: finite spectra whose traces converge to the Wilson partition functions over the spatial torus of side
`n`, and, eventually along them, letters `x_a ≤ r` (finitely many) such that every trace at a large time period is
at most `λ₁ᴺ ∏_{k ≤ K} (1 − z((k+1)N))⁻¹` (`HolonomyTrace.Dominated`). Pure Yang–Mills has only bosonic letters, so
the signed form of `EvenOddTrace` is not used. -/
def SliceDominated (G : YM.Gauge) (β : ℝ) (n : YM.Lattice.Side) (r : ℝ) : Prop :=
  ∃ (d : ℕ → ℕ) (S : ∀ j, Spectrum (Fin (d j))),
    (∀ N, 0 < N → Tendsto (fun j => (S j).Z N) atTop
      (𝓝 (periodZ (G := G) (n := n) YM.timeAxis β N).re)) ∧
    ∀ᶠ j in atTop, ∃ (m : ℕ) (L : HolonomyTrace.Letters (Fin m)) (N₀ : ℕ),
      (∀ i, L.x i ≤ r) ∧ ∀ N, N₀ ≤ N → ∃ K, HolonomyTrace.Dominated L (S j) N K

/-- **A dominated trace has the ratio of its letters** (`HolonomyTrace.ratio_le_max_letter` on each spectrum). -/
theorem sliceRatio_of_dominated {G : YM.Gauge} {β : ℝ} {n : YM.Lattice.Side} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (h : SliceDominated G β n r) : SliceRatio G β n r := by
  obtain ⟨d, S, hS, hev⟩ := h
  refine ⟨d, S, hS, hev.mono fun j hj i hi => ?_⟩
  obtain ⟨m, L, N₀, hx, hdom⟩ := hj
  exact HolonomyTrace.ratio_le_max_letter L (S j) hr0 hr1 hx N₀ hdom i hi

/-- **The input of track I along the family (open).** For every family with their history and every `Final` on it,
a rate `Δ > 0` such that at all large lattices the time transfer spectra are dominated by a confined holonomy integral
whose letters weigh at most `exp(−Δ a_N)` per lattice time step. -/
def FamilyDominated : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∀ C : YM.Family g.core, C.Makes →
    ∀ (o : Extraction.Order) (S : Table C.book), Final C o S → ∃ Δ : ℝ, 0 < Δ ∧
      ∀ᶠ x in o.fuse, SliceDominated g.core (C.beta x.1 x.2) (C.side x.1 x.2) (Real.exp (-(Δ * C.S.a x.1)))

/-- **Domination along the family gives the gap of the spectra along the family.** -/
theorem familySliceGapInput_of_dominated (h : FamilyDominated) : FamilySliceGapInput := by
  intro g hg C hm o S F
  obtain ⟨Δ, hΔ, hev⟩ := h g hg C hm o S F
  refine ⟨Δ, hΔ, hev.mono fun x hx => sliceRatio_of_dominated (Real.exp_pos _) ?_ hx⟩
  exact Real.exp_lt_one_iff.mpr (by have := C.S.a_pos x.1; nlinarith)

/-- **`OneScaleGap` for the families with their history**, from the gap of the spectra and T7. -/
theorem oneScaleGap_of_sliceGap_makes (hA : FamilySliceGapInput) (hB : SliceTransferBridge) :
    ∀ g : GaugeGroup, g.IsSimple → ∀ C : YM.Family g.core, C.Makes →
      ∀ (o : Extraction.Order) (S : Table C.book), Final C o S →
        ∃ (ℓ : ℝ≥0) (κ : ℝ), 0 < ℓ ∧ 0 ≤ κ ∧ κ < 1 ∧ LatticeGapAbove C o (ℓ + ℓ) κ := by
  intro g hg C hm o S F
  obtain ⟨Δ, hΔ, hfam⟩ := hA g hg C hm o S F
  exact hB g hg C hm o S F Δ hΔ hfam

end TimeDefectRoute

open TimeDefectRoute

/-- **The terminal from the gap of the time transfer spectra along the family and T7.** The proof of
`jointExistenceWithGap_of_gap`, with the gap inequality supplied for the family `YangMills.constructed` returns,
which carries their history. -/
theorem jointExistenceWithGap_of_sliceGap (hA : FamilySliceGapInput) (hB : SliceTransferBridge) :
    JointExistenceWithGap := by
  intro g hg
  obtain ⟨C, -, hmakes, hreg, orders⟩ := YangMills.constructed.{0, 0} g hg 1 zero_lt_one
  refine ⟨wilsonFamily C, hreg, fun p hp => ?_⟩
  obtain ⟨q, S, F, L, Q, M, X, core, -⟩ := orders ⟨.full, ⟨p, hp⟩⟩
  obtain ⟨ℓ, κ, hℓ, hκ0, hκ1, hc⟩ := oneScaleGap_of_sliceGap_makes hA hB g hg C hmakes _ S F
  obtain ⟨Δ, hΔ⟩ := hasMassGap_of_gapAbove F Q core hℓ hκ1 (gapAbove_of_lattice F hc)
  exact ⟨q.per, q.per.monotone, hierarchy F Q, core, Δ, hΔ⟩

/-- **The terminal from the time-defect inputs along the family and T7.** Row A4′ of the plan, joined to the
terminal: `wilson_gap` at every large lattice of the family, at a box of fixed physical size, then T7. -/
theorem jointExistenceWithGap_of_timeDefect (hA : FamilyTimeDefect) (hB : SliceTransferBridge) :
    JointExistenceWithGap :=
  jointExistenceWithGap_of_sliceGap (familySliceGapInput_of_timeDefect hA) hB

/-- **The terminal from a confined holonomy integral along the family and T7.** Track I's input (I1) joined to the
terminal: `HolonomyTrace.ratio_le_max_letter` at every large lattice, then T7. -/
theorem jointExistenceWithGap_of_dominated (hA : FamilyDominated) (hB : SliceTransferBridge) :
    JointExistenceWithGap :=
  jointExistenceWithGap_of_sliceGap (familySliceGapInput_of_dominated hA) hB

end YangMills
