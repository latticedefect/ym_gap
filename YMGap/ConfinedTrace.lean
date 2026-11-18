import YMGap.ChessBound

/-!
# The confined trace: letters and words on the thermal door (2026-11-18)

Tom, 2026-11-18, on how the letters and words, the half-step and the thermal work mate with their proof: "so put it
in lean then and see"; "its there trust me".

## Where it mates

Their proof never joins its time-slice kernel to the semigroup of the limit (PLAN F5). The bridge across is ours and
is thermal: `YangMills.transferForm` (the reflected pairs are transfer forms of the kernel), `gap_form_ge` (the gap
combination is at least minus a quarter of the excited-state part), `ChessThermal` and `YangMills.familyChessBound`
(the excited-state part is at most a bounded chessboard expectation times the time defect at the torus's own
period). Since `ChessBound.lean` the terminal follows from two statements about the Wilson partition functions
(`jointExistenceWithGap_of_sliceGap_periodDefect`): a gap of the time transfer spectra along the family
(`FamilySliceGapInput`) and the vanishing of the time defect at the torus's own period (`FamilyPeriodDefect`).

The letters enter through Gauss's law. On a compact space the trace over the gauge singlets is an integral over the
holonomy round the time circle, and below the Hagedorn point it is `∏_k (1 − z(kn))⁻¹`, `z(n) = Σ_a x_aⁿ` the
letter function at time period `n` (`HolonomyTrace.lean`, from the Hawking–Page paper). `TimeDefectRoute.lean` has
half of the join: a trace dominated by such an integral at every large period, with letters of weight at most `r`,
has ratio `r` (`sliceRatio_of_dominated`, `FamilyDominated`), and its doors still asked for the bridge as a second
hypothesis. This file adds the other half and the converse, so that the letters reach the terminal alone.

## What is here

* **The letters of a spectrum.** `own S`: one letter for each state other than the top one, of weight `λ_i/λ_top`,
  its Boltzmann weight for one step of time. **`own_z`**: its letter function at the period `n` is the excited
  trace `S.s n`. **`dominated_own`**: where the excited trace is below one the spectrum is dominated by its own
  letters with one winding, `1 + s ≤ (1 − s)⁻¹`. The words of the confined gas of these letters contain every state.
* **At one lattice.** `SliceConfinedAt G β n N η`: the Wilson traces over the spatial torus of side `n` are
  dominated at the time period `N` by letters whose letter function there is at most `η`.
  **`defect_le_of_confinedAt`**: then the time defect at `N` is at most `2η/(1 − η)²` (letters to heat).
  **`confinedAt_of_defect`**: a time defect below `δ` gives it with `η = δ e^δ` (heat to letters).
  **`sliceDominated_iff_ratio`**: `SliceDominated` with letters at most `r` is exactly the ratio `r`.
* **Along the family.** `FamilyConfined`: at all large lattices the trace is dominated at every large period by
  letters weighing at most `e^{−Δ a}` a step, and at the torus's own period by letters whose letter function tends
  to zero. **`familyConfined_iff`**: it is `FamilySliceGapInput ∧ FamilyPeriodDefect`.
  **`jointExistenceWithGap_of_confined`**: the terminal from `FamilyConfined` alone.
  `familyConfined_of_blockStart`: the block start of `BlockPeriod.lean` gives it.

## What this settles and what it does not

Settled: the letter statement and the thermal statement are one statement. A state above the vacuum is a letter, its
weight is its Boltzmann weight, the letter function at the box's own period is the heat left in the box, and the
door to the terminal can be read either way.

Not settled, and said plainly because of the equivalence: `FamilyConfined` is of the same strength as the two inputs
it replaces. It is not a reduction. In `SliceDominated` and `SliceConfinedAt` the letters may depend on the spectrum
they dominate, and `own S` uses that: it takes every excited state as a letter. Content would come from letters
fixed in advance (the modes of the theory, with their count), which is `Dominated` as PLAN I1 means it and is not
proved for any transfer operator of the Wilson theory.

Not here: their renormalisation group. `BlockPeriod.periodZ_own_eq_level` carries the first term of the defect, the
partition function of the family's own torus, to every level by their `History.partition_eq`. The second term is
the torus of twice the time period at the same coupling, which is not a lattice of their family: their tori are
cubic, and their bare coupling `C.beta N p` is that of the pair `(N, p)` (only the reference coupling is shared,
`Selected.reaches`). So their exact channel does not carry the defect across the levels as these doors state it.

`WordLossContraction` is not reduced; this is the thermal door to the same terminal.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.ConfinedTrace

open YM YM.Spec
open MeasureTheory Filter
open YangMills.SliceGaussLaw YangMills.TraceConcentration YangMills.HolonomyTrace
open YangMills.TimeDefectRoute
open scoped Topology

/-! ### The letters of a spectrum -/

section spectrum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The letters of a spectrum**: one letter for each eigenvalue other than the top one, of weight
`λ_i / λ_top`; the top state weighs nothing. -/
def own (S : Spectrum ι) : Letters ι where
  x i := if i = S.top then 0 else mu S i
  nonneg i := by
    by_cases h : i = S.top
    · simp [h]
    · simp only [if_neg h]
      exact mu_nonneg S i

lemma own_x_top (S : Spectrum ι) : (own S).x S.top = 0 := by simp [own]

lemma own_x_of_ne (S : Spectrum ι) {i : ι} (h : i ≠ S.top) : (own S).x i = mu S i := by simp [own, h]

/-- The letters of a spectrum weigh at most its ratio. -/
lemma own_le (S : Spectrum ι) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : ∀ i, i ≠ S.top → S.lam i / S.lam S.top ≤ r) (i : ι) : (own S).x i ≤ r := by
  by_cases h : i = S.top
  · rw [h, own_x_top]
    exact hr0
  · rw [own_x_of_ne S h]
    exact hr i h

/-- **The letter function of a spectrum's own letters is its excited trace**: `z(n) = Σ_{i ≠ top} (λ_i/λ_top)ⁿ`,
the sum of the Boltzmann weights of the states above the vacuum at the time period `n`. -/
theorem own_z (S : Spectrum ι) {n : ℕ} (hn : 0 < n) : (own S).z n = S.s n := by
  unfold Letters.z
  rw [← sum_erase_mu_pow S n]
  rw [← Finset.sum_erase Finset.univ (f := fun a => (own S).x a ^ n) (a := S.top)
    (by simp only [own_x_top]; exact zero_pow hn.ne')]
  exact Finset.sum_congr rfl fun i hi => by rw [own_x_of_ne S (Finset.ne_of_mem_erase hi)]

/-- **A spectrum is dominated by its own letters**, with one winding, at every time period at which its excited
trace is below one: `1 + s ≤ (1 − s)⁻¹`. -/
theorem dominated_own (S : Spectrum ι) {n : ℕ} (hn : 0 < n) (hs : S.s n < 1) : Dominated (own S) S n 1 := by
  have h0 := S.s_nonneg n
  have hpos : 0 < 1 - S.s n := by linarith
  have h1 : 1 + S.s n ≤ (1 - S.s n)⁻¹ := by
    rw [← one_div, le_div_iff₀ hpos]
    nlinarith
  unfold Dominated Letters.confined
  rw [Finset.prod_range_one]
  simp only [zero_add, one_mul]
  rw [own_z S hn, S.Z_eq n]
  exact mul_le_mul_of_nonneg_left h1 (pow_nonneg S.top_pos.le n)

/-- With a ratio below one the excited trace is below one at every large time period. -/
lemma exists_s_lt_one (S : Spectrum ι) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hr : ∀ i, i ≠ S.top → S.lam i / S.lam S.top ≤ r) : ∃ N₀, 0 < N₀ ∧ ∀ N, N₀ ≤ N → S.s N < 1 := by
  have hc := S.s_nonneg 1
  have hc1 : (0 : ℝ) < S.s 1 + 1 := by linarith
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / (S.s 1 + 1) by positivity) hr1
  refine ⟨k + 1, Nat.succ_pos k, fun N hN => ?_⟩
  have h1 := BlockPeriod.s_le_ratio_pow S hr (show 1 ≤ N by omega)
  have h2 : r ^ (N - 1) ≤ r ^ k := pow_le_pow_of_le_one hr0 hr1.le (by omega)
  have h3 : r ^ (N - 1) * S.s 1 ≤ r ^ k * S.s 1 := mul_le_mul_of_nonneg_right h2 hc
  have h4 : r ^ k * (S.s 1 + 1) < 1 := by rwa [lt_div_iff₀ hc1] at hk
  have h5 : 0 ≤ r ^ k := pow_nonneg hr0 k
  nlinarith

end spectrum

/-! ### At one lattice -/

section Wilson

variable {G : YM.Gauge}

/-- **The Wilson traces over the spatial torus of side `n` are confined at the time period `N` with letter function
at most `η`**: every family of finite spectra whose traces converge to the Wilson partition functions is, eventually
along it, dominated at the period `N` by a confined holonomy integral (`HolonomyTrace.Dominated`) whose letter
function at `N` is at most `η`. Asked of every such family, as `SliceRatio` and `SliceDominated` are. -/
def SliceConfinedAt (G : YM.Gauge) (β : ℝ) (n : YM.Lattice.Side) (N : ℕ) (η : ℝ) : Prop :=
  ∀ (d : ℕ → ℕ) (S : ∀ j, Spectrum (Fin (d j))),
    (∀ M, 0 < M → Tendsto (fun j => (S j).Z M) atTop
      (𝓝 (periodZ (G := G) (n := n) YM.timeAxis β M).re)) →
    ∀ᶠ j in atTop, ∃ (m : ℕ) (L : Letters (Fin m)) (K : ℕ), L.z N ≤ η ∧ Dominated L (S j) N K

lemma sliceConfinedAt_mono {β : ℝ} {n : YM.Lattice.Side} {N : ℕ} {η η' : ℝ}
    (h : SliceConfinedAt G β n N η) (hη : η ≤ η') : SliceConfinedAt G β n N η' := by
  intro d S hS
  filter_upwards [h d S hS] with j hj
  obtain ⟨m, L, K, hz, hd⟩ := hj
  exact ⟨m, L, K, hz.trans hη, hd⟩

/-- The doubling defects of spectra with the Wilson traces converge to the time defect of the Wilson partition
functions. -/
lemma tendsto_p {β : ℝ} (hβ : 0 ≤ β) {n : YM.Lattice.Side} {d : ℕ → ℕ} {S : ∀ j, Spectrum (Fin (d j))}
    (hS : ∀ M, 0 < M → Tendsto (fun j => (S j).Z M) atTop
      (𝓝 (periodZ (G := G) (n := n) YM.timeAxis β M).re)) {M : ℕ} (hM : 0 < M) :
    Tendsto (fun j => (S j).p M) atTop (𝓝 (SliceDoubling.defect (G := G) (n := n) YM.timeAxis β M)) := by
  have hl1 := (hS M hM).log (SliceDoubling.periodZ_pos (G := G) (n := n) YM.timeAxis β hβ hM).ne'
  have hl2 := (hS (2 * M) (by omega)).log
    (SliceDoubling.periodZ_pos (G := G) (n := n) YM.timeAxis β hβ (show 0 < 2 * M by omega)).ne'
  have := (hl1.const_mul 2).sub hl2
  simpa [Spectrum.p, SliceDoubling.defect] using this

/-- **Letters to heat.** A trace confined at the time period `N` with letter function at most `η < 1` has time
defect at most `2η/(1 − η)²` there. -/
theorem defect_le_of_confinedAt {β : ℝ} (hβ : 0 ≤ β) {n : YM.Lattice.Side} {N : ℕ} (hN : 0 < N) {η : ℝ}
    (hη : η < 1) (h : SliceConfinedAt G β n N η) :
    SliceDoubling.defect (G := G) (n := n) YM.timeAxis β N ≤ 2 * (η / (1 - η) ^ 2) := by
  obtain ⟨d, S, hS⟩ := slice_spectrum (G := G) (n := n) YM.timeAxis β hβ
  refine le_of_tendsto (tendsto_p hβ hS hN) ?_
  filter_upwards [h d S hS] with j hj
  obtain ⟨m, L, K, hz, hdom⟩ := hj
  have hz0 := L.z_nonneg N
  have hz1 : L.z N < 1 := lt_of_le_of_lt hz hη
  have h1 := p_le_of_dominated L (S j) hz1 hdom
  have h1η : 0 < 1 - η := by linarith
  have hpos : 0 < (1 - η) ^ 2 := pow_pos h1η 2
  have hsq : (1 - η) ^ 2 ≤ (1 - L.z N) ^ 2 := by nlinarith
  have hB : L.B N ≤ η / (1 - η) ^ 2 := by
    unfold Letters.B
    calc L.z N / (1 - L.z N) ^ 2 ≤ L.z N / (1 - η) ^ 2 := div_le_div_of_nonneg_left hz0 hpos hsq
      _ ≤ η / (1 - η) ^ 2 := div_le_div_of_nonneg_right hz hpos.le
  linarith

/-- **Heat to letters.** A time defect below `δ` at the time period `N`, with `δ e^δ ≤ η < 1`: the trace is
confined at `N` with letter function at most `η`, by the spectrum's own letters. -/
theorem confinedAt_of_defect {β : ℝ} (hβ : 0 ≤ β) {n : YM.Lattice.Side} {N : ℕ} (hN : 0 < N) {δ η : ℝ}
    (hd : SliceDoubling.defect (G := G) (n := n) YM.timeAxis β N < δ) (hδ : δ * Real.exp δ ≤ η) (hη : η < 1) :
    SliceConfinedAt G β n N η := by
  intro d S hS
  filter_upwards [(tendsto_p hβ hS hN).eventually (gt_mem_nhds hd)] with j hj
  have hp0 := (S j).p_nonneg N
  have hs : (S j).s N ≤ η := by
    have h1 := (S j).s_le N
    have h2 : (S j).p N * Real.exp ((S j).p N) ≤ δ * Real.exp δ :=
      mul_le_mul hj.le (Real.exp_le_exp.mpr hj.le) (Real.exp_pos _).le (by linarith)
    linarith
  exact ⟨d j, own (S j), 1, by rw [own_z (S j) hN]; exact hs,
    dominated_own (S j) hN (lt_of_le_of_lt hs hη)⟩

/-- **The gap to letters.** Spectra with ratio `r < 1` are dominated at every large time period by their own
letters, which weigh at most `r`. -/
theorem sliceDominated_of_ratio {β : ℝ} {n : YM.Lattice.Side} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (h : SliceRatio G β n r) : SliceDominated G β n r := by
  intro d S hS
  filter_upwards [h d S hS] with j hj
  obtain ⟨N₀, hN₀, hs⟩ := exists_s_lt_one (S j) hr0.le hr1 hj
  exact ⟨d j, own (S j), N₀, own_le (S j) hr0.le hj,
    fun N hN => ⟨1, dominated_own (S j) (lt_of_lt_of_le hN₀ hN) (hs N hN)⟩⟩

/-- **Domination by letters of weight at most `r` is the ratio `r`.** -/
theorem sliceDominated_iff_ratio {β : ℝ} {n : YM.Lattice.Side} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    SliceDominated G β n r ↔ SliceRatio G β n r :=
  ⟨sliceRatio_of_dominated hr0 hr1, sliceDominated_of_ratio hr0 hr1⟩

end Wilson

end YangMills.ConfinedTrace

namespace YangMills

open YM YM.Spec
open MeasureTheory Filter
open TimeDefectRoute ChessRoute BlockRoute BlockPeriod ConfinedTrace
open scoped Topology

/-- **The trace is confined along the family (open).** For every family with their history and every `Final` on it:
a rate `Δ > 0` such that at all large lattices the time transfer spectra are dominated at every large time period
by a confined holonomy integral whose letters weigh at most `exp(−Δ a_N)` a lattice step (the clause of
`FamilyDominated`); and at the torus's own time period the letter function tends to zero along the family. -/
def FamilyConfined : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∀ C : YM.Family g.core, C.Makes →
    ∀ (o : YM.Extraction.Order) (S : YM.Table C.book), YM.Spec.Final C o S →
      (∃ Δ : ℝ, 0 < Δ ∧ ∀ᶠ x in o.fuse,
        SliceDominated g.core (C.beta x.1 x.2) (C.side x.1 x.2) (Real.exp (-(Δ * C.S.a x.1)))) ∧
      ∀ η : ℝ, 0 < η → ∀ᶠ x in o.fuse,
        SliceConfinedAt g.core (C.beta x.1 x.2) (C.side x.1 x.2) (C.side x.1 x.2).val η

/-- The first clause is `FamilyDominated`. -/
theorem familyDominated_of_confined (h : FamilyConfined) : FamilyDominated :=
  fun g hg C hm o S F => (h g hg C hm o S F).1

/-- **A confined trace has a gap of the transfer spectra along the family.** -/
theorem familySliceGapInput_of_confined (h : FamilyConfined) : FamilySliceGapInput :=
  familySliceGapInput_of_dominated (familyDominated_of_confined h)

/-- **A confined trace has a vanishing time defect at the torus's own period.** -/
theorem familyPeriodDefect_of_confined (h : FamilyConfined) : FamilyPeriodDefect := by
  intro g hg C hm o S F ε hε
  have hη0 : (0 : ℝ) < min (1 / 2) (ε / 16) := lt_min (by norm_num) (by positivity)
  have hη2 : min (1 / 2) (ε / 16) ≤ 1 / 2 := min_le_left _ _
  have hηε : min (1 / 2) (ε / 16) ≤ ε / 16 := min_le_right _ _
  filter_upwards [(h g hg C hm o S F).2 _ hη0] with x hx
  have hd := defect_le_of_confinedAt (beta_nonneg hm x.1 x.2) (C.side x.1 x.2).pos (by linarith) hx
  have h1η : 0 < 1 - min (1 / 2) (ε / 16) := by linarith
  have hpos : 0 < (1 - min (1 / 2) (ε / 16)) ^ 2 := pow_pos h1η 2
  have hsq : (1 / 4 : ℝ) ≤ (1 - min (1 / 2) (ε / 16)) ^ 2 := by nlinarith
  have hb : min (1 / 2) (ε / 16) / (1 - min (1 / 2) (ε / 16)) ^ 2 ≤ 4 * min (1 / 2) (ε / 16) := by
    rw [div_le_iff₀ hpos]
    nlinarith [mul_le_mul_of_nonneg_left hsq hη0.le]
  have hfin : periodDefect C x ≤ 2 * (min (1 / 2) (ε / 16) / (1 - min (1 / 2) (ε / 16)) ^ 2) := hd
  linarith

/-- **A gap of the transfer spectra and a vanishing time defect at the torus's own period make the trace
confined**, by the spectra's own letters. -/
theorem familyConfined_of_gap_periodDefect (hA : FamilySliceGapInput) (hD : FamilyPeriodDefect) :
    FamilyConfined := by
  intro g hg C hm o S F
  refine ⟨?_, fun η hη => ?_⟩
  · obtain ⟨Δ, hΔ, hev⟩ := hA g hg C hm o S F
    refine ⟨Δ, hΔ, Filter.Eventually.mono hev fun x hx =>
      sliceDominated_of_ratio (Real.exp_pos _) ?_ hx⟩
    exact Real.exp_lt_one_iff.mpr (by have := C.S.a_pos x.1; nlinarith)
  · have h0 : (0 : ℝ) < min η (1 / 2) := lt_min hη (by norm_num)
    have h2 : min η (1 / 2) ≤ 1 / 2 := min_le_right _ _
    have hexp : Real.exp (min η (1 / 2) / 2) ≤ 2 :=
      (Real.exp_le_exp.mpr (by linarith)).trans TraceConcentration.exp_half_le_two
    have hδ : min η (1 / 2) / 2 * Real.exp (min η (1 / 2) / 2) ≤ min η (1 / 2) := by
      have := mul_le_mul_of_nonneg_left hexp (show (0 : ℝ) ≤ min η (1 / 2) / 2 by positivity)
      linarith
    filter_upwards [hD g hg C hm o S F (min η (1 / 2) / 2) (by positivity)] with x hx
    have hx' : SliceDoubling.defect (G := g.core) (n := C.side x.1 x.2) YM.timeAxis (C.beta x.1 x.2)
        (C.side x.1 x.2).val < min η (1 / 2) / 2 := hx
    exact sliceConfinedAt_mono
      (confinedAt_of_defect (beta_nonneg hm x.1 x.2) (C.side x.1 x.2).pos hx' hδ (by linarith))
      (min_le_left _ _)

/-- **The letter statement and the thermal statement are one statement**: the trace is confined along the family
exactly when the time transfer spectra have a gap along it and the time defect at the torus's own period tends to
zero. -/
theorem familyConfined_iff : FamilyConfined ↔ FamilySliceGapInput ∧ FamilyPeriodDefect :=
  ⟨fun h => ⟨familySliceGapInput_of_confined h, familyPeriodDefect_of_confined h⟩,
    fun h => familyConfined_of_gap_periodDefect h.1 h.2⟩

/-- **The terminal from a confined trace alone.** `FamilyConfined` is open, and of the same strength as the two
inputs of `jointExistenceWithGap_of_sliceGap_periodDefect` (`familyConfined_iff`). -/
theorem jointExistenceWithGap_of_confined (h : FamilyConfined) : JointExistenceWithGap :=
  jointExistenceWithGap_of_sliceGap_periodDefect (familySliceGapInput_of_confined h)
    (familyPeriodDefect_of_confined h)

/-- **The block start makes the trace confined.** -/
theorem familyConfined_of_blockStart (h : FamilyBlockStart) : FamilyConfined :=
  familyConfined_of_gap_periodDefect
    (BlockRoute.familySliceGapInput_of_blockDefect (familyBlockDefect_of_start h))
    (familyPeriodDefect_of_blockStart h)

end YangMills
