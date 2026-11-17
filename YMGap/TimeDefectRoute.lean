import YMGap.OpeningTraceWilson
import YMGap.HolonomyTrace
import YMGap.PhaseGap

/-!
# The time-defect route to the terminal (2026-11-17)

Tom: "go back to your list there is so much new lean in the ym gap have you been wiring it together"; then "Prove
T7 next", "Yes, split and prove", "its all easy now we have everything its just assemebling".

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

* `SliceRatio G β n r`: for every family of finite spectra whose traces converge to the Wilson partition functions
  over the spatial torus of side `n` at every time period (the quadrature spectra of `heat` are one such family),
  every non-top eigenvalue is eventually at most `r` times the top one. Universal over the families because T7 applies
  it to the spectra of a transfer form; the argument of `wilson_gap` gives it in this form. `sliceRatio_mono`.
* `FamilySliceGap C o Δ`: along the family, at all large lattices `(N, p)` of the order, `SliceRatio` at the
  family's coupling `C.beta N p` and side `C.side N p` with `r = exp(−Δ · a_N)`, `a_N = C.S.a N` the lattice
  spacing: a gap `Δ` in physical units.
* **`SliceTransferBridge` (T7).** For a family carrying their history (`Makes`) and a `Final`,
  `FamilySliceGap C o Δ` gives `LatticeGapAbove C o (ℓ + ℓ) κ` for some `ℓ > 0`, `0 ≤ κ < 1`. **Proved from T7c**
  (`sliceTransferBridge_of_thermalVanishes`, with `ℓ = 1/2`, `κ = e^{−Δ}`). It is not construction by itself (the
  first version of this file, commit `d8bf74944`, said it was; that was wrong): on a torus of finite period a pair is
  `Σ_{m,n} w_{mn} μ_nᵘ μ_m^{v}` over pairs of states, the ratio bounds `μ_n` only against the top state, and the
  gap combination of a term with an excited `m` can be negative. So T7 is split in three:
  - **T7a, `TransferForm` (construction; not proved here):** at all large lattices the reflected pairs at the shifts
    `0, 1, 2` (`k = denominator N` lattice steps per unit of time, since `a_N = 1/denominator N`; so no shift falls
    off the lattice) are limits of transfer forms `form 0 (R + 2k)`, `form k (R + k)`, `form (2k) R` with weights
    `w ≥ 0` over spectra whose traces converge to the Wilson partition functions (`PairRep`). Their `closed_eval`
    and `TimeKernel.learns` are the tools; reflection positivity gives `w = |A_{nm}|²/Z ≥ 0`.
  - **T7b, `gap_form_ge` (proved):** with every non-top `μ ≤ r`, `rᵏ ≤ κ ≤ 1`, `w ≥ 0`:
    `κ P₀ − (1 + κ) P₁ + P₂ ≥ −Θ/4`, `Θ` the excited-state part of the pair at shift zero (`thermalPart`). Per
    term: top state `(a − 1)(a − κ) ≥ 0`; excited state `a² − (1 + κ)ab + κb² ≥ −b²/4`.
    `PairRep.gap`: the same in the limit.
  - **T7c, `ThermalVanishes` (open; analysis):** at all large lattices a transfer form whose excited-state part is
    eventually at most `ε`. Contains T7a (`transferForm_of_thermalVanishes`). Existential in the transfer form, which is
    not unique. **`thermalPart_le`**: `Θ ≤ (row weight) · s(R + 2k)`, the excited trace at the remaining period; with
    `Spectrum.s_le` (`s ≤ p e^p`) this gives **`thermalVanishes_of_byDefect`**: T7c from `ThermalByDefect` (row
    weight `B` times `D e^D` below `ε`, `D` the time defect of the Wilson partition functions at the remaining
    period). That form is sufficient, not necessary: the row weight is that of their renormalised insertions, and
    whether it stays bounded as the cutoff is removed is not known here.
* **`FamilyTimeDefect` (the input of row A4′ along the family; open).** At all large lattices of the order, a box
  `(N₀, n₀)` with `C.side N p = 2ᵏ n₀`, `log ρ / N₀ ≤ −Δ a_N` (the box has time extent at most `|log ρ| / Δ` in
  physical units: fixed physical size) and the inputs (a), (b) at the family's coupling.
* `beta_nonneg`: the family's coupling is positive at every lattice, from `Selected.represents` (the band
  `β ∈ [hatBeta/2, 2 hatBeta]`) and `Fits.delayed` (`1 < hatBeta`). Not an input.
* **`sliceRatio_of_timeDefect`**: `wilson_gap` at one lattice. **`familySliceGapInput_of_timeDefect`**: along the
  family.
* The second source of the ratio, track I (I1, plan row A5): `SliceDominated G β n r`, every family of spectra with
  the Wilson traces eventually dominated by a confined holonomy integral (`HolonomyTrace.Dominated`) with letters
  `x_a ≤ r`; **`sliceRatio_of_dominated`**
  (`HolonomyTrace.ratio_le_max_letter` on each spectrum); `FamilyDominated` (open: letters at most `exp(−Δ a_N)` at
  every large lattice); **`familySliceGapInput_of_dominated`**. Bosonic letters only: pure Yang–Mills has no
  fermionic ones, so `EvenOddTrace.DominatedS` is not needed.
* **Doors:** `jointExistenceWithGap_of_sliceGap` (from `FamilySliceGapInput` and `SliceTransferBridge`),
  **`jointExistenceWithGap_of_timeDefect`** (from `FamilyTimeDefect` and `SliceTransferBridge`),
  **`jointExistenceWithGap_of_dominated`** (from `FamilyDominated` and `SliceTransferBridge`). Their proofs are
  those of `PhaseGap.jointExistenceWithGap_of_gap` with `OneScaleGap` replaced by the bridge, which is asked only
  for families with `Makes` (the family `YangMills.constructed` returns has it).
  `oneScaleGap_of_sliceGap_makes`: the same, as `OneScaleGap` restricted to such families. With T7 replaced by
  T7c: `jointExistenceWithGap_of_sliceGap_thermal`, **`jointExistenceWithGap_of_timeDefect_thermal`**,
  `jointExistenceWithGap_of_dominated_thermal`, and **`jointExistenceWithGap_of_timeDefect_byDefect`** (both inputs
  statements about the time defect of the Wilson partition functions: at a box of fixed physical size, and at the
  torus's remaining period against the insertion's weight). Every door: axioms `propext`, `Classical.choice`,
  `Quot.sound`.

## What is open

T7c (`ThermalVanishes`, or the sufficient `ThermalByDefect`), which contains the construction T7a, and one of the two
inputs on the spectra: `FamilyTimeDefect` ((a) along a diagonal and (b) at a box of fixed physical size, as the
coupling runs) or `FamilyDominated` (I1 at every large lattice). No `sorry` in this file: they are hypotheses of the
doors, named here.

## What it does not wire

`TraceFamily`, `TraceCountable` and `TraceDoublingFour` (the defect of a box in two or four directions) give a ratio
only for a partition function that is a trace in each direction (`hZ`, `hZ'`): their tori with unequal periods and
a transfer operator in a spatial direction (T6) are not built, so they do not feed `SliceRatio` yet.
`FiniteVolumeGap` bounds the operator `heat` itself, with a constant `1 − e^{−2β|tiles|}` that tends to one with the
volume; it is not a `FamilySliceGap`, and the identification of its eigenvalues with the quadrature spectra is part of
T7a.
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

/-- **The time transfer spectra at one lattice have relative ratio at most `r`**: for every family of finite
spectra whose traces converge to the Wilson partition functions over the spatial torus of side `n` at every time
period, every non-top eigenvalue is eventually at most `r` times the top one. Stated for every such family (such
families exist: `SliceGaussLaw.slice_spectrum`), because T7 applies it to the spectra of a transfer form
(`PairRep`); the argument of `OpeningTraceWilson.wilson_gap` uses only the convergence of the traces, so it gives
this form (`sliceRatio_of_timeDefect`). -/
def SliceRatio (G : YM.Gauge) (β : ℝ) (n : YM.Lattice.Side) (r : ℝ) : Prop :=
  ∀ (d : ℕ → ℕ) (S : ∀ j, Spectrum (Fin (d j))),
    (∀ N, 0 < N → Tendsto (fun j => (S j).Z N) atTop
      (𝓝 (periodZ (G := G) (n := n) YM.timeAxis β N).re)) →
    ∀ᶠ j in atTop, ∀ i : Fin (d j), i ≠ (S j).top → (S j).lam i / (S j).lam (S j).top ≤ r

lemma sliceRatio_mono {G : YM.Gauge} {β : ℝ} {n : YM.Lattice.Side} {r r' : ℝ} (h : SliceRatio G β n r)
    (hr : r ≤ r') : SliceRatio G β n r' :=
  fun d S hS => (h d S hS).mono fun _ hj i hi => (hj i hi).trans hr

/-- **A gap `Δ` of the time transfer spectra along the family, in physical units**: at all large lattices `(N, p)`
of the order, the ratio at the family's coupling and side is at most `exp(−Δ a_N)`, `a_N` the lattice spacing. -/
def FamilySliceGap {G : YM.Gauge} (C : YM.Family G) (o : Extraction.Order) (Δ : ℝ) : Prop :=
  ∀ᶠ x in o.fuse, SliceRatio G (C.beta x.1 x.2) (C.side x.1 x.2) (Real.exp (-(Δ * C.S.a x.1)))

/-- **The input on the spectra (open).** For every family carrying their history and every `Final` on it, a gap
`Δ > 0` of the time transfer spectra along the family. -/
def FamilySliceGapInput : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∀ C : YM.Family g.core, C.Makes →
    ∀ (o : Extraction.Order) (S : Table C.book), Final C o S → ∃ Δ : ℝ, 0 < Δ ∧ FamilySliceGap C o Δ

/-- **T7: from the transfer spectra to the lattice gap inequality.** For a family carrying their history and a
`Final` on it, a gap of the time transfer spectra along the family gives the lattice gap inequality at some time
`ℓ + ℓ > 0` with `κ < 1`. Not construction by itself: the ratio bounds only the eigenvalues against the top one,
and on a torus of finite period the excited states carry weight, on which the ratio says nothing. **Proved below
from `ThermalVanishes`** (`sliceTransferBridge_of_thermalVanishes`): the transfer form of the pairs (T7a,
`TransferForm`), the inequality for its top-state part (T7b, `gap_form_ge`, proved), and the vanishing of its
excited-state part along the family (T7c). -/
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

/-- **`wilson_gap` at one lattice, for every family of spectra**: inputs (a) and (b) at a box whose spatial side
doubles `k` times to `n` give the ratio `exp(log ρ / N₀)` at the side `n`. The proof is that of `wilson_gap`, which
uses only the convergence of the traces of the family it is given. -/
theorem sliceRatio_of_timeDefect {G : YM.Gauge} {β : ℝ} (hβ : 0 ≤ β) {c ρ : ℝ} (hc : 1 ≤ c) (hρ0 : 0 < ρ)
    (hρ : ρ < 1) {N₀ n₀ k : ℕ} (hN₀ : 0 < N₀) (hn₀ : 0 < n₀) {n : YM.Lattice.Side}
    (hn : (n : ℕ) = 2 ^ k * n₀)
    (hg : WilsonDiagonalGrowth (G := G) YM.timeAxis β c N₀ n₀)
    (hs : WilsonTimeDefectSmall (G := G) YM.timeAxis β c ρ N₀ n₀) :
    SliceRatio G β n (Real.exp (Real.log ρ / N₀)) := by
  classical
  have he : n = ⟨2 ^ k * n₀, side_pos k n₀ hn₀⟩ := PNat.eq hn
  subst he
  intro d S hS
  set m : YM.Lattice.Side := ⟨2 ^ k * n₀, side_pos k n₀ hn₀⟩ with hm
  set M := 2 ^ k * N₀ with hM
  have hM0 : 0 < M := by positivity
  have hit := wilson_defect_iterate (G := G) YM.timeAxis β hβ hc hρ0.le hρ hN₀ hn₀ hg hs k
  rw [← hm, ← hM] at hit
  set δ := SliceDoubling.defect (G := G) (n := m) YM.timeAxis β M with hδ
  set ε := ρ ^ (2 ^ k) with hε
  have hε0 : 0 < ε := pow_pos hρ0 _
  have hδ0 : 0 ≤ δ := SliceDoubling.defect_nonneg YM.timeAxis β hβ hM0
  have hδε : δ ≤ ε / 4 := by
    have : 4 * δ ≤ 4 * c * δ := by nlinarith
    linarith
  have hε1 : ε < 1 := pow_lt_one₀ hρ0.le hρ (by positivity)
  have hpos1 := SliceDoubling.periodZ_pos (G := G) (n := m) YM.timeAxis β hβ hM0
  have hpos2 := SliceDoubling.periodZ_pos (G := G) (n := m) YM.timeAxis β hβ (show 0 < 2 * M by omega)
  have hl1 := (hS M hM0).log hpos1.ne'
  have hl2 := (hS (2 * M) (by omega)).log hpos2.ne'
  have hp : Tendsto (fun j => (S j).p M) atTop (𝓝 δ) := by
    have := (hl1.const_mul 2).sub hl2
    simpa [Spectrum.p, hδ, SliceDoubling.defect] using this
  have hlim : δ < min (1 / 4) (ε / 2) := lt_min (by linarith) (by linarith)
  filter_upwards [hp.eventually (gt_mem_nhds hlim)] with j hj i hi
  have hj4 : (S j).p M ≤ 1 / 4 := le_trans hj.le (min_le_left _ _)
  have hj2 : (S j).p M < ε / 2 := lt_of_lt_of_le hj (min_le_right _ _)
  have hr := (S j).ratio_pow_le M hj4 i hi
  have hx0 : 0 ≤ (S j).lam i / (S j).lam (S j).top := div_nonneg ((S j).nonneg i) (S j).top_pos.le
  have h1 : ((S j).lam i / (S j).lam (S j).top) ^ M ≤ ε := by linarith
  have hexp : Real.exp (Real.log ρ / N₀) ^ M = ε := by
    rw [← Real.exp_nat_mul]
    have hN' : (N₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN₀.ne'
    have e : (M : ℝ) * (Real.log ρ / N₀) = ((2 ^ k : ℕ) : ℝ) * Real.log ρ := by
      rw [hM]; push_cast; field_simp
    rw [e, Real.exp_nat_mul, Real.exp_log hρ0]
  rw [← hexp] at h1
  exact (pow_le_pow_iff_left₀ hx0 (Real.exp_pos _).le hM0.ne').mp h1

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
most `r`**: every family of finite spectra whose traces converge to the Wilson partition functions over the spatial
torus of side `n` has, eventually along it, letters `x_a ≤ r` (finitely many) such that every trace at a large time
period is at most `λ₁ᴺ ∏_{k ≤ K} (1 − z((k+1)N))⁻¹` (`HolonomyTrace.Dominated`). Asked of every such family, as
`SliceRatio` is, because T7 applies the ratio to the spectra of a transfer form. Pure Yang–Mills has only bosonic
letters, so the signed form of `EvenOddTrace` is not used. -/
def SliceDominated (G : YM.Gauge) (β : ℝ) (n : YM.Lattice.Side) (r : ℝ) : Prop :=
  ∀ (d : ℕ → ℕ) (S : ∀ j, Spectrum (Fin (d j))),
    (∀ N, 0 < N → Tendsto (fun j => (S j).Z N) atTop
      (𝓝 (periodZ (G := G) (n := n) YM.timeAxis β N).re)) →
    ∀ᶠ j in atTop, ∃ (m : ℕ) (L : HolonomyTrace.Letters (Fin m)) (N₀ : ℕ),
      (∀ i, L.x i ≤ r) ∧ ∀ N, N₀ ≤ N → ∃ K, HolonomyTrace.Dominated L (S j) N K

/-- **A dominated trace has the ratio of its letters** (`HolonomyTrace.ratio_le_max_letter` on each spectrum). -/
theorem sliceRatio_of_dominated {G : YM.Gauge} {β : ℝ} {n : YM.Lattice.Side} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (h : SliceDominated G β n r) : SliceRatio G β n r := by
  intro d S hS
  refine (h d S hS).mono fun j hj i hi => ?_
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

/-! ### T7 in three parts

On a torus of finite time period the reflected pairs of a combination `F` of smeared words are, in the transfer
picture, `Σ_{m,n} w_{mn} μ_nᵘ μ_m^{R' − u}` with `w_{mn} ≥ 0` (reflection positivity: `w_{mn} = |A_{nm}|²/Z` for the
operator `A` of `F`), `μ = λ/λ_top` the normalised transfer eigenvalues, `u` the shift in lattice steps. The gap
combination is `Σ w_{mn} μ_m^R (κ b² − (1 + κ) a b + a²)` with `a = μ_nᵏ`, `b = μ_mᵏ`. For `m` the top state
(`b = 1`) it is `(a − 1)(a − κ) ≥ 0` once `a ≤ κ`, which the ratio gives; for an excited `m` it is only
`≥ −b²/4`. So the inequality holds up to a quarter of the excited-state part of the pair at shift zero. -/

section core

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The normalised eigenvalue `μ_i = λ_i / λ_top`. -/
noncomputable def mu (S : Spectrum ι) (i : ι) : ℝ := S.lam i / S.lam S.top

omit [DecidableEq ι] in
lemma mu_nonneg (S : Spectrum ι) (i : ι) : 0 ≤ mu S i := div_nonneg (S.nonneg i) S.top_pos.le

omit [DecidableEq ι] in
lemma mu_top (S : Spectrum ι) : mu S S.top = 1 := div_self S.top_pos.ne'

/-- **The transfer form of a pair**: `Σ_{m,n} w_{mn} μ_nᵘ μ_mᵛ`, the pair shifted by `u` lattice steps on a torus whose
remaining period, outside the two insertions, is `u + v`. -/
noncomputable def form (S : Spectrum ι) (w : ι → ι → ℝ) (u v : ℕ) : ℝ :=
  ∑ m, ∑ n, w m n * (mu S n ^ u * mu S m ^ v)

/-- **The excited-state part** of the pair at shift zero: the terms whose state `m` is not the top one. -/
noncomputable def thermalPart (S : Spectrum ι) (w : ι → ι → ℝ) (k R : ℕ) : ℝ :=
  ∑ m ∈ Finset.univ.erase S.top, ∑ n, w m n * mu S m ^ (R + 2 * k)

/-- **T7b, the spectral core (proved).** If every non-top normalised eigenvalue is at most `r`, `rᵏ ≤ κ ≤ 1` and
`w ≥ 0`, the gap combination of the pairs at the shifts `0`, `k`, `2k` is at least minus a quarter of the
excited-state part. -/
theorem gap_form_ge (S : Spectrum ι) (w : ι → ι → ℝ) (hw : ∀ m n, 0 ≤ w m n) (k R : ℕ) {r κ : ℝ}
    (hr : ∀ i, i ≠ S.top → mu S i ≤ r) (hκ : r ^ k ≤ κ) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) :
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
    refine Finset.sum_nonneg fun n _ => mul_nonneg (hw _ _) ?_
    simp only [mu_top, one_pow, one_mul, mul_one]
    by_cases hn : n = S.top
    · subst hn; simp only [mu_top, one_pow]; linarith
    · have ha0 : 0 ≤ mu S n ^ k := pow_nonneg (mu_nonneg S n) k
      have ha : mu S n ^ k ≤ κ := (pow_le_pow_left₀ (mu_nonneg S n) (hr n hn) k).trans hκ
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

/-- The excited trace of a spectrum is the sum of the excited normalised eigenvalues: `s N = Σ_{m ≠ top} μ_mᴺ`. -/
lemma sum_erase_mu_pow (S : Spectrum ι) (N : ℕ) :
    ∑ m ∈ Finset.univ.erase S.top, mu S m ^ N = S.s N := by
  have h : S.Z N / S.lam S.top ^ N = ∑ m, mu S m ^ N := by
    unfold Spectrum.Z mu
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => (div_pow _ _ _).symm
  rw [Spectrum.s, h, ← Finset.add_sum_erase _ _ (Finset.mem_univ S.top), mu_top, one_pow]
  ring

/-- **The excited-state part is at most the weight of the insertion times the excited trace**: if every row of `w`
sums to at most `W`, the excited-state part is at most `W · s(R + 2k)`, the excited trace at the remaining period. -/
theorem thermalPart_le (S : Spectrum ι) (w : ι → ι → ℝ) (k R : ℕ) {W : ℝ} (hW : ∀ m, ∑ n, w m n ≤ W) :
    thermalPart S w k R ≤ W * S.s (R + 2 * k) := by
  rw [← sum_erase_mu_pow, Finset.mul_sum]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (hW m) (pow_nonneg (mu_nonneg S m) _)

end core

/-- **A transfer form of the pairs at one lattice (T7a's object).** Finite spectra whose traces converge to the
Wilson partition functions at every time period, nonnegative weights, a remaining period `R`, such that the pairs at
the shifts `0`, `k`, `2k` lattice steps are the limits of the transfer forms `form 0 (R + 2k)`, `form k (R + k)`,
`form (2k) R`. -/
structure PairRep (G : YM.Gauge) (β : ℝ) (n : YM.Lattice.Side) (k : ℕ) (P0 P1 P2 : ℝ) where
  d : ℕ → ℕ
  S : ∀ j, Spectrum (Fin (d j))
  traces : ∀ N, 0 < N → Tendsto (fun j => (S j).Z N) atTop
    (𝓝 (periodZ (G := G) (n := n) YM.timeAxis β N).re)
  R : ℕ
  w : ∀ j, Fin (d j) → Fin (d j) → ℝ
  w_nonneg : ∀ j m n, 0 ≤ w j m n
  tend0 : Tendsto (fun j => form (S j) (w j) 0 (R + 2 * k)) atTop (𝓝 P0)
  tend1 : Tendsto (fun j => form (S j) (w j) k (R + k)) atTop (𝓝 P1)
  tend2 : Tendsto (fun j => form (S j) (w j) (2 * k) R) atTop (𝓝 P2)

/-- The excited-state part of a transfer form, along its spectra. -/
noncomputable def PairRep.thermal {G : YM.Gauge} {β : ℝ} {n : YM.Lattice.Side} {k : ℕ} {P0 P1 P2 : ℝ}
    (Q : PairRep G β n k P0 P1 P2) (j : ℕ) : ℝ :=
  thermalPart (Q.S j) (Q.w j) k Q.R

/-- **T7b on a transfer form**: the ratio at the lattice, `rᵏ ≤ κ ≤ 1`, and an excited-state part eventually at most
`4ε` give the gap combination of the pairs `≥ −ε`. -/
theorem PairRep.gap {G : YM.Gauge} {β : ℝ} {n : YM.Lattice.Side} {k : ℕ} {P0 P1 P2 : ℝ}
    (Q : PairRep G β n k P0 P1 P2) {r κ ε : ℝ} (hr : SliceRatio G β n r) (hκ : r ^ k ≤ κ) (hκ0 : 0 ≤ κ)
    (hκ1 : κ ≤ 1) (hth : ∀ᶠ j in atTop, Q.thermal j ≤ 4 * ε) :
    -ε ≤ κ * P0 - (1 + κ) * P1 + P2 := by
  have hlim : Tendsto (fun j => κ * form (Q.S j) (Q.w j) 0 (Q.R + 2 * k)
      - (1 + κ) * form (Q.S j) (Q.w j) k (Q.R + k) + form (Q.S j) (Q.w j) (2 * k) Q.R) atTop
      (𝓝 (κ * P0 - (1 + κ) * P1 + P2)) :=
    ((Q.tend0.const_mul κ).sub (Q.tend1.const_mul (1 + κ))).add Q.tend2
  refine ge_of_tendsto hlim ?_
  filter_upwards [hr Q.d Q.S Q.traces, hth] with j hj hj'
  have := gap_form_ge (Q.S j) (Q.w j) (Q.w_nonneg j) k Q.R (fun i hi => hj i hi) hκ hκ0 hκ1
  unfold PairRep.thermal at hj'
  linarith

/-- Half a unit of physical time: `ℓ = 1/2`, so the shifts of the gap inequality are `ℓ + ℓ = 1` and `2`, which are
whole numbers of lattice steps at every cutoff (`a_N = 1/denominator N`). -/
noncomputable def half : ℝ≥0 := 1 / 2

/-- The real part of the pair form `Σ c̄_i c_j ⟨(θW_i)^* V_j⟩` on the lattice `x` of the family. -/
noncomputable def pairRe {G : YM.Gauge} (C : YM.Family G) (x : ℕ × ℕ) {m : ℕ}
    (W V : Fin m → YM.Table.PastTest C.book YM.timeAxis) (c : Fin m → ℂ) : ℝ :=
  (∑ i, ∑ j, star (c i) * c j * latticePair C x.1 x.2 (W i) (V j)).re

/-- The transfer form of the reflected pairs of `(W, c)` at the lattice `x`: shifts `0`, `1`, `2` in physical
time, `k = denominator N` lattice steps per unit. -/
abbrev LatticePairRep {G : YM.Gauge} (C : YM.Family G) (x : ℕ × ℕ) {m : ℕ}
    (W : Fin m → YM.Table.PastTest C.book YM.timeAxis) (c : Fin m → ℂ) : Type :=
  PairRep G (C.beta x.1 x.2) (C.side x.1 x.2) (C.S.denominator x.1).val
    (pairRe C x W W c) (pairRe C x W (fun j => shiftTest (half + half) (W j)) c)
    (pairRe C x W (fun j => shiftTest (half + half + (half + half)) (W j)) c)

/-- **T7a, the transfer form (construction; not proved here).** For a family with their history and a `Final`,
for every combination of smeared words, at all large lattices of the order the reflected pairs have a transfer form.
Content: their `closed_eval` (`YM/Slice/Sequence.lean`) writes a Wilson expectation of a chronological product of
slab observables as the cyclic integral of `heat` with the insertions; `TimeKernel.learns` gives it as the limit of
traces of finite quadrature matrices; in the eigenbasis of the heat matrix the reflected pair is a sum of `|A_{nm}|²`
(reflection positivity) times powers of the eigenvalues. Implied by `ThermalVanishes`. -/
def TransferForm : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∀ C : YM.Family g.core, C.Makes →
    ∀ (o : Extraction.Order) (S : Table C.book), Final C o S →
      ∀ (m : ℕ) (W : Fin m → YM.Table.PastTest C.book YM.timeAxis) (c : Fin m → ℂ),
        ∀ᶠ x in o.fuse, Nonempty (LatticePairRep C x W c)

/-- **T7c, the excited-state part vanishes along the family (open; analysis, not construction).** For every
combination and every `ε > 0`, at all large lattices of the order the reflected pairs have a transfer form whose
excited-state part is eventually at most `ε`. Stated with an existential transfer form because a transfer form is
not unique. `thermalPart_le` and `thermalVanishes_of_byDefect`: it follows when the weight of the insertion times the
time defect at the remaining period tends to zero. -/
def ThermalVanishes : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∀ C : YM.Family g.core, C.Makes →
    ∀ (o : Extraction.Order) (S : Table C.book), Final C o S →
      ∀ (m : ℕ) (W : Fin m → YM.Table.PastTest C.book YM.timeAxis) (c : Fin m → ℂ) (ε : ℝ), 0 < ε →
        ∀ᶠ x in o.fuse, ∃ Q : LatticePairRep C x W c, ∀ᶠ j in atTop, Q.thermal j ≤ ε

/-- T7c contains T7a. -/
theorem transferForm_of_thermalVanishes (h : ThermalVanishes) : TransferForm := by
  intro g hg C hm o S F m W c
  exact (h g hg C hm o S F m W c 1 one_pos).mono fun x ⟨Q, _⟩ => ⟨Q⟩

/-- **T7c from the time defect at the remaining period**: at all large lattices a transfer form whose rows weigh at
most `W` and with `W · D e^D < ε`, `D` the time defect of the Wilson partition functions at the remaining period
`R + 2k`. -/
def ThermalByDefect : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∀ C : YM.Family g.core, C.Makes →
    ∀ (o : Extraction.Order) (S : Table C.book), Final C o S →
      ∀ (m : ℕ) (W : Fin m → YM.Table.PastTest C.book YM.timeAxis) (c : Fin m → ℂ) (ε : ℝ), 0 < ε →
        ∀ᶠ x in o.fuse, ∃ (Q : LatticePairRep C x W c) (B : ℝ),
          0 < Q.R + 2 * (C.S.denominator x.1).val ∧ (∀ j m', ∑ n', Q.w j m' n' ≤ B) ∧
          B * (SliceDoubling.defect (G := g.core) (n := C.side x.1 x.2) YM.timeAxis (C.beta x.1 x.2)
              (Q.R + 2 * (C.S.denominator x.1).val) *
            Real.exp (SliceDoubling.defect (G := g.core) (n := C.side x.1 x.2) YM.timeAxis (C.beta x.1 x.2)
              (Q.R + 2 * (C.S.denominator x.1).val))) < ε

/-- **The time defect at the remaining period bounds the excited-state part.** Along the spectra of a transfer form
the defects converge to the Wilson defect, the excited trace is at most `p e^p` (`Spectrum.s_le`), and the
excited-state part is at most the row weight times the excited trace (`thermalPart_le`). -/
theorem thermalVanishes_of_byDefect (h : ThermalByDefect) : ThermalVanishes := by
  intro g hg C hm o S F m W c ε hε
  filter_upwards [h g hg C hm o S F m W c ε hε] with x hx
  obtain ⟨Q, B, hP, hB, hlt⟩ := hx
  refine ⟨Q, ?_⟩
  set P := Q.R + 2 * (C.S.denominator x.1).val with hPdef
  set D := SliceDoubling.defect (G := g.core) (n := C.side x.1 x.2) YM.timeAxis (C.beta x.1 x.2) P with hD
  have hβ := beta_nonneg hm x.1 x.2
  have hpos1 := SliceDoubling.periodZ_pos (G := g.core) (n := C.side x.1 x.2) YM.timeAxis _ hβ hP
  have hpos2 := SliceDoubling.periodZ_pos (G := g.core) (n := C.side x.1 x.2) YM.timeAxis _ hβ
    (show 0 < 2 * P by omega)
  have hl1 := (Q.traces P hP).log hpos1.ne'
  have hl2 := (Q.traces (2 * P) (by omega)).log hpos2.ne'
  have hp : Tendsto (fun j => (Q.S j).p P) atTop (𝓝 D) := by
    have := (hl1.const_mul 2).sub hl2
    simpa [Spectrum.p, hD, SliceDoubling.defect] using this
  have hcont : Tendsto (fun j => B * ((Q.S j).p P * Real.exp ((Q.S j).p P))) atTop (𝓝 (B * (D * Real.exp D))) :=
    (hp.mul (hp.rexp)).const_mul B
  filter_upwards [hcont.eventually (gt_mem_nhds hlt)] with j hj
  have hB0 : 0 ≤ B := le_trans (Finset.sum_nonneg fun n' _ => Q.w_nonneg j (Q.S j).top n') (hB j (Q.S j).top)
  have h1 := thermalPart_le (Q.S j) (Q.w j) (C.S.denominator x.1).val Q.R (hB j)
  have h2 := mul_le_mul_of_nonneg_left ((Q.S j).s_le P) hB0
  unfold PairRep.thermal
  linarith

/-- **T7, proved from T7c** (with T7b): `ℓ = 1/2`, `κ = e^{−Δ}`. The ratio `exp(−Δ a_N)` over `k = denominator N`
lattice steps, one unit of physical time, is `e^{−Δ}`. -/
theorem sliceTransferBridge_of_thermalVanishes (h : ThermalVanishes) : SliceTransferBridge := by
  intro g hg C hm o S F Δ hΔ hfam
  refine ⟨half, Real.exp (-Δ), by unfold half; positivity, (Real.exp_pos _).le,
    Real.exp_lt_one_iff.mpr (by linarith), ?_⟩
  intro m W c ε hε
  filter_upwards [hfam, h g hg C hm o S F m W c (4 * ε) (by positivity)] with x hx hth
  obtain ⟨Q, hQ⟩ := hth
  have hk : Real.exp (-(Δ * C.S.a x.1)) ^ (C.S.denominator x.1).val = Real.exp (-Δ) := by
    rw [← Real.exp_nat_mul]
    congr 1
    have hd : ((C.S.denominator x.1).val : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (C.S.denominator x.1).ne_zero
    show ((C.S.denominator x.1).val : ℝ) * -(Δ * ((C.S.denominator x.1).val : ℝ)⁻¹) = -Δ
    field_simp
  exact Q.gap hx hk.le (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by linarith)) hQ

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

/-- **The terminal from the gap of the spectra along the family and T7c.** T7 is
`sliceTransferBridge_of_thermalVanishes`. -/
theorem jointExistenceWithGap_of_sliceGap_thermal (hA : FamilySliceGapInput) (hC : ThermalVanishes) :
    JointExistenceWithGap :=
  jointExistenceWithGap_of_sliceGap hA (sliceTransferBridge_of_thermalVanishes hC)

/-- **The terminal from the time-defect inputs along the family and T7c.** -/
theorem jointExistenceWithGap_of_timeDefect_thermal (hA : FamilyTimeDefect) (hC : ThermalVanishes) :
    JointExistenceWithGap :=
  jointExistenceWithGap_of_timeDefect hA (sliceTransferBridge_of_thermalVanishes hC)

/-- **The terminal from a confined holonomy integral along the family and T7c.** -/
theorem jointExistenceWithGap_of_dominated_thermal (hA : FamilyDominated) (hC : ThermalVanishes) :
    JointExistenceWithGap :=
  jointExistenceWithGap_of_dominated hA (sliceTransferBridge_of_thermalVanishes hC)

/-- **The terminal from the time-defect inputs and the defect at the remaining period.** The two inputs of this door
are both statements about the time defect of the Wilson partition functions: at a box of fixed physical size
(`FamilyTimeDefect`) and at the torus's own remaining period against the weight of the insertion
(`ThermalByDefect`). -/
theorem jointExistenceWithGap_of_timeDefect_byDefect (hA : FamilyTimeDefect) (hC : ThermalByDefect) :
    JointExistenceWithGap :=
  jointExistenceWithGap_of_timeDefect_thermal hA (thermalVanishes_of_byDefect hC)

end YangMills
