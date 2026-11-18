import YMGap.ChessRoute
import YMGap.BlockRoute

/-!
# The time defect at the torus's own period, from the block route (2026-11-17)

Tom, 2026-11-17: "the other agent did that haalf assed.. maybe ltry more"; "Yes, derive it".

`ChessRoute.lean` reduced the excited-state part of the pairs (T7c) to a bounded chessboard expectation
(`FamilyChessBound`) and `FamilyPeriodDefect`: the time defect `2 log Z(n) − log Z(2n)` of the Wilson partition
functions at the torus's own time period tends to zero along the family. `CubicChess.lean` took the second from the
dyadic cubic start, which cannot hold on their lattices (`quarter_le_of_dyadic`: their sides are four times odd
numbers). This file takes it from `BlockRoute.lean`, whose factors are the family's own odd blocks.

## The argument

At one lattice, with the block inputs at a box `(N₀, n₀)` that reaches the side `n` through the factors:

* `BlockRoute.block_iterate` gives the time defect at the time period `M = W · N₀` on the full spatial torus:
  `A · D(M) ≤ ρ^W`, `A ≥ 4`.
* `BlockRoute.sliceRatio_of_block` gives the ratio: every excited eigenvalue is at most `r = exp(log ρ / N₀)` times
  the top one.
* New here, **`defect_le_of_ratio`**: for time periods `N ≤ N'`, `D(N') ≤ 2 r^{N' − N} · D(N) e^{D(N)}`. The excited
  trace at `N'` is at most `r^{N' − N}` times the excited trace at `N` (`s_le_ratio_pow`), the defect is at most
  twice the excited trace and the excited trace at most `D e^D`.
* With `N = M` and `N' = n` (the torus's own period; `M ≤ n` when the box is no taller than wide, `N₀ ≤ n₀`):
  `D(n) ≤ r^{n − M} ρ^W = exp(n · log ρ / N₀)` (**`periodDefect_le_of_block`**), and `log ρ / N₀ ≤ −Δ a` with
  `n a` the physical period: **`D(n) ≤ e^{−Δ · period}`**.

## What is proved

* `s_le_ratio_pow`, `p_le_ratio` (any spectrum), **`defect_le_of_ratio`** (the Wilson partition functions).
* **`periodDefect_le_of_block`**: at one lattice, the time defect at the torus's own period is at most
  `exp(n log ρ / N₀)`.
* `FamilyBlockStart`: `BlockRoute.FamilyBlockDefect` with the box no taller than wide, `N₀ ≤ n₀`.
  `familyBlockDefect_of_start`.
* **`periodDefect_le_exp`**: under `FamilyBlockStart`, at all large lattices `periodDefect ≤ e^{−Δ · period}`.
  **`familyPeriodDefect_of_blockStart`**: so `FamilyPeriodDefect`.
* **`sliceTransferBridge_of_blockStart_chessBound`**, **`jointExistenceWithGap_of_blockStart_chessBound`**: the
  bridge T7 and the terminal from the block start and the chessboard bound. The block start gives the gap of the
  spectra (`BlockRoute.familySliceGapInput_of_blockDefect`) and the time defect at the torus's own period; with the
  chessboard bound that gives the excited-state part (`ChessRoute`); the construction between the kernel and the
  lattice pairs is `YangMills.transferForm`.

## What is open

* **`FamilyBlockStart`**: the block inputs along the family. (a) `BlockGrowth`: at each step, multiplying the
  spatial side by the factor multiplies the time defect by at most `c`; (b) `BlockDefectSmall`: the time defect is
  small at a box of bounded physical time extent, no taller than wide. Its factors are free, so they may be the
  family's own blocks (`BlockRoute.side_eq_blocks`): unlike the dyadic start it is not excluded by their schedule.
  It is the open mathematics of this line.
* `FamilyChessBound` (the four-fold correlation `ChessRoute.chess` stays bounded along the family) is **proved
  since**, in `YMGap/ChessBound.lean` (`YangMills.familyChessBound`); the door from the block start alone is
  `YangMills.jointExistenceWithGap_of_blockStart` there.
* `WordLossContraction` is not reduced; this is a different door to the same terminal.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.BlockPeriod

open YM YM.Spec YM.OPE YM.OPE.Orbits YM.Boundary
open MeasureTheory Filter
open YM.Slice YM.TimeKernel
open YangMills.SliceGaussLaw YangMills.TraceConcentration YangMills.OpeningTrace YangMills.OpeningTraceWilson
open YangMills.TimeDefectRoute YangMills.BlockRoute
open scoped Topology NNReal

/-! ### A spectrum with a ratio -/

section spectrum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The excited trace decays at the ratio**: if every excited eigenvalue is at most `r` times the top one, then
for `N ≤ N'`, `s(N') ≤ r^{N' − N} s(N)`. -/
lemma s_le_ratio_pow (S : Spectrum ι) {r : ℝ}
    (hr : ∀ i, i ≠ S.top → S.lam i / S.lam S.top ≤ r) {N N' : ℕ} (h : N ≤ N') :
    S.s N' ≤ r ^ (N' - N) * S.s N := by
  rw [← sum_erase_mu_pow S N', ← sum_erase_mu_pow S N, Finset.mul_sum]
  refine Finset.sum_le_sum fun m hm => ?_
  have hm' : m ≠ S.top := Finset.ne_of_mem_erase hm
  have h0 := mu_nonneg S m
  have hle : mu S m ≤ r := hr m hm'
  have e : mu S m ^ N' = mu S m ^ (N' - N) * mu S m ^ N := by
    rw [← pow_add, Nat.sub_add_cancel h]
  rw [e]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 hle _) (pow_nonneg h0 _)

/-- **The doubling defect at a later time period**: `p(N') ≤ 2 r^{N' − N} · p(N) e^{p(N)}`. -/
lemma p_le_ratio (S : Spectrum ι) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : ∀ i, i ≠ S.top → S.lam i / S.lam S.top ≤ r) {N N' : ℕ} (h : N ≤ N') :
    S.p N' ≤ 2 * (r ^ (N' - N) * (S.p N * Real.exp (S.p N))) := by
  have h1 := BlockRoute.p_le_two_s S N'
  have h2 := s_le_ratio_pow S hr h
  have h3 : r ^ (N' - N) * S.s N ≤ r ^ (N' - N) * (S.p N * Real.exp (S.p N)) :=
    mul_le_mul_of_nonneg_left (S.s_le N) (pow_nonneg hr0 _)
  linarith

end spectrum

/-! ### The Wilson partition functions -/

section Wilson

variable {G : YM.Gauge}

/-- **The time defect at a later time period, from the ratio.** If the time transfer spectra over the spatial torus
of side `n` have ratio `r`, then for time periods `N ≤ N'` the time defect of the Wilson partition functions
satisfies `D(N') ≤ 2 r^{N' − N} · D(N) e^{D(N)}`. -/
theorem defect_le_of_ratio {n : YM.Lattice.Side} {β : ℝ} (hβ : 0 ≤ β) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : SliceRatio G β n r) {N N' : ℕ} (hN : 0 < N) (h : N ≤ N') :
    SliceDoubling.defect (G := G) (n := n) YM.timeAxis β N' ≤
      2 * (r ^ (N' - N) * (SliceDoubling.defect (G := G) (n := n) YM.timeAxis β N *
        Real.exp (SliceDoubling.defect (G := G) (n := n) YM.timeAxis β N))) := by
  obtain ⟨d, S, hS⟩ := slice_spectrum (G := G) (n := n) YM.timeAxis β hβ
  have hp : ∀ M, 0 < M → Tendsto (fun j => (S j).p M) atTop
      (𝓝 (SliceDoubling.defect (G := G) (n := n) YM.timeAxis β M)) := by
    intro M hM
    have hl1 := (hS M hM).log (SliceDoubling.periodZ_pos (G := G) (n := n) YM.timeAxis β hβ hM).ne'
    have hl2 := (hS (2 * M) (by omega)).log
      (SliceDoubling.periodZ_pos (G := G) (n := n) YM.timeAxis β hβ (show 0 < 2 * M by omega)).ne'
    have := (hl1.const_mul 2).sub hl2
    simpa [Spectrum.p, SliceDoubling.defect] using this
  have hL := hp N' (lt_of_lt_of_le hN h)
  have hR := ((((hp N hN).mul (hp N hN).rexp).const_mul (r ^ (N' - N))).const_mul 2)
  refine le_of_tendsto_of_tendsto hL hR ?_
  filter_upwards [hr d S hS] with j hj
  classical
  exact p_le_ratio (S j) hr0 (fun i hi => hj i hi) h

/-- **The time defect at the torus's own time period, at one lattice, from the block inputs.** Inputs (a) and (b)
at a box `(N₀, n₀)`, no taller than wide, whose spatial side reaches `n` through the factors: the time defect of the
Wilson partition functions at time period `n` over the spatial torus of side `n` is at most
`exp(n · log ρ / N₀)`. -/
theorem periodDefect_le_of_block {β : ℝ} (hβ : 0 ≤ β) {b : ℕ → ℕ} {c : ℕ → ℝ} {A ρ : ℝ} (hA : 4 ≤ A)
    (hρ0 : 0 < ρ) (hρ : ρ < 1) (hB : Budget b c A) {N₀ n₀ k : ℕ} (hN₀ : 0 < N₀) (hn₀ : 0 < n₀)
    (hle : N₀ ≤ n₀) {n : YM.Lattice.Side} (hn : (n : ℕ) = W b k * n₀)
    (hg : BlockGrowth (wilsonD (G := G) YM.timeAxis β) b c N₀ n₀ k)
    (hs : BlockDefectSmall (wilsonD (G := G) YM.timeAxis β) A ρ N₀ n₀) :
    SliceDoubling.defect (G := G) (n := n) YM.timeAxis β (n : ℕ)
      ≤ Real.exp (((n : ℕ) : ℝ) * (Real.log ρ / N₀)) := by
  have hratio := sliceRatio_of_block (G := G) hβ hA hρ0 hρ hB hN₀ hn₀ hn hg hs
  have hW : 0 < W b k := W_pos (fun j => (hB j).1) k
  have hside : 0 < W b k * n₀ := Nat.mul_pos hW hn₀
  have he : n = ⟨W b k * n₀, hside⟩ := PNat.eq hn
  subst he
  set m : YM.Lattice.Side := ⟨W b k * n₀, hside⟩ with hm
  set M := W b k * N₀ with hM
  have hM0 : 0 < M := Nat.mul_pos hW hN₀
  have hMn : M ≤ (m : ℕ) := Nat.mul_le_mul_left _ hle
  have hit := block_iterate (blockConcentrates (G := G) YM.timeAxis β hβ) (by linarith) hρ0.le hρ hB hN₀ hg hs
    k le_rfl
  unfold wilsonD at hit
  rw [dif_pos hside] at hit
  rw [← hm, ← hM] at hit
  set δ := SliceDoubling.defect (G := G) (n := m) YM.timeAxis β M with hδ
  have hε0 : 0 < ρ ^ W b k := pow_pos hρ0 _
  have hε1 : ρ ^ W b k < 1 := pow_lt_one₀ hρ0.le hρ hW.ne'
  have hδ0 : 0 ≤ δ := SliceDoubling.defect_nonneg YM.timeAxis β hβ hM0
  have hδε : δ ≤ ρ ^ W b k / 4 := by nlinarith
  -- `δ e^δ ≤ ρ^W / 2`
  have hexp : Real.exp δ ≤ 4 / 3 := by
    have h1 : Real.exp δ ≤ Real.exp (1 / 4) := Real.exp_le_exp.mpr (by linarith)
    have h2 : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4)) := by
      have := Real.add_one_le_exp (-(1 / 4 : ℝ))
      linarith
    have h3 : Real.exp (1 / 4) * Real.exp (-(1 / 4)) = 1 := by rw [← Real.exp_add]; simp
    have h4 : 0 < Real.exp (1 / 4) := Real.exp_pos _
    nlinarith
  have hδe : δ * Real.exp δ ≤ ρ ^ W b k / 2 := by
    have h1 : δ * Real.exp δ ≤ δ * (4 / 3) := mul_le_mul_of_nonneg_left hexp hδ0
    linarith
  have hr0 : (0 : ℝ) ≤ Real.exp (Real.log ρ / N₀) := (Real.exp_pos _).le
  have hmain := defect_le_of_ratio (G := G) (n := m) hβ hr0 hratio hM0 hMn
  rw [← hδ] at hmain
  -- the powers as exponentials
  have hN' : (N₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN₀.ne'
  have hpow : Real.exp (Real.log ρ / N₀) ^ ((m : ℕ) - M)
      = Real.exp ((((m : ℕ) : ℝ) - (M : ℝ)) * (Real.log ρ / N₀)) := by
    rw [← Real.exp_nat_mul, Nat.cast_sub hMn]
  have hρW : ρ ^ W b k = Real.exp ((M : ℝ) * (Real.log ρ / N₀)) := by
    have e : (M : ℝ) * (Real.log ρ / N₀) = ((W b k : ℕ) : ℝ) * Real.log ρ := by
      rw [hM]; push_cast; field_simp
    rw [e, Real.exp_nat_mul, Real.exp_log hρ0]
  have hsplit : Real.exp (((m : ℕ) : ℝ) * (Real.log ρ / N₀))
      = Real.exp ((((m : ℕ) : ℝ) - (M : ℝ)) * (Real.log ρ / N₀)) * Real.exp ((M : ℝ) * (Real.log ρ / N₀)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hsplit, ← hpow, ← hρW]
  have hpow0 : 0 ≤ Real.exp (Real.log ρ / N₀) ^ ((m : ℕ) - M) := pow_nonneg hr0 _
  calc SliceDoubling.defect (G := G) (n := m) YM.timeAxis β (m : ℕ)
      ≤ 2 * (Real.exp (Real.log ρ / N₀) ^ ((m : ℕ) - M) * (δ * Real.exp δ)) := hmain
    _ ≤ 2 * (Real.exp (Real.log ρ / N₀) ^ ((m : ℕ) - M) * (ρ ^ W b k / 2)) := by
        have := mul_le_mul_of_nonneg_left hδe hpow0
        linarith
    _ = Real.exp (Real.log ρ / N₀) ^ ((m : ℕ) - M) * ρ ^ W b k := by ring

end Wilson

end YangMills.BlockPeriod

namespace YangMills

open YM YM.Spec
open MeasureTheory Filter
open BlockRoute TimeDefectRoute BlockPeriod ChessRoute
open scoped Topology

/-- **The block start along the family (open).** `BlockRoute.FamilyBlockDefect` with the box no taller than wide:
at all large lattices `(N, p)` of the order, a box `(N₀, n₀)`, `N₀ ≤ n₀`, whose spatial side reaches the family's
side through factors `b 0, …, b (k − 1)` (each at least two; they may be the family's own blocks), whose time extent
`N₀ a_N` is at most `|log ρ| / Δ`, with the time defect small at it (b) and growing by at most `c j` at the step `j`
(a), at the family's coupling. -/
def FamilyBlockStart : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∀ C : YM.Family g.core, C.Makes →
    ∀ (o : YM.Extraction.Order) (S : YM.Table C.book), Final C o S → ∃ Δ : ℝ, 0 < Δ ∧
      ∀ᶠ x in o.fuse, ∃ (b : ℕ → ℕ) (c : ℕ → ℝ) (A ρ : ℝ) (N₀ n₀ k : ℕ),
        0 < N₀ ∧ 0 < n₀ ∧ N₀ ≤ n₀ ∧ 4 ≤ A ∧ 0 < ρ ∧ ρ < 1 ∧ Budget b c A ∧
        ((C.side x.1 x.2 : ℕ+) : ℕ) = W b k * n₀ ∧ Real.log ρ / N₀ ≤ -(Δ * C.S.a x.1) ∧
        BlockGrowth (OpeningTraceWilson.wilsonD (G := g.core) YM.timeAxis (C.beta x.1 x.2)) b c N₀ n₀ k ∧
        BlockDefectSmall (OpeningTraceWilson.wilsonD (G := g.core) YM.timeAxis (C.beta x.1 x.2)) A ρ N₀ n₀

/-- The block start is a case of the block inputs. -/
theorem familyBlockDefect_of_start (h : FamilyBlockStart) : FamilyBlockDefect := by
  intro g hg C hm o S F
  obtain ⟨Δ, hΔ, hev⟩ := h g hg C hm o S F
  refine ⟨Δ, hΔ, hev.mono fun x hx => ?_⟩
  obtain ⟨b, c, A, ρ, N₀, n₀, k, hN₀, hn₀, -, hA, hρ0, hρ, hB, hn, hrate, hgr, hsm⟩ := hx
  exact ⟨b, c, A, ρ, N₀, n₀, k, hN₀, hn₀, hA, hρ0, hρ, hB, hn, hrate, hgr, hsm⟩

/-- The periods of an order grow: at all large lattices the period is at least `P`. -/
lemma eventually_period_ge {G : YM.Gauge} (C : YM.Family G) (o : YM.Extraction.Order) (P : ℕ) :
    ∀ᶠ x in o.fuse, P ≤ ((C.S.period x.2 : ℕ+) : ℕ) := by
  rw [YM.Extraction.Order.fused, YM.Extraction.Order.late]
  filter_upwards [o.per.cofinal.eventually (eventually_ge_atTop P)] with k hk
  exact Eventually.of_forall fun j => hk.trans (C.S.period_strict.id_le (o.per k))

/-- **Under the block start the time defect at the torus's own period decays with the physical period**: at all
large lattices, `periodDefect ≤ e^{−Δ · period}`. -/
theorem periodDefect_le_exp (h : FamilyBlockStart) (g : GaugeGroup) (hg : g.IsSimple) (C : YM.Family g.core)
    (hm : C.Makes) (o : YM.Extraction.Order) (S : YM.Table C.book) (F : Final C o S) :
    ∃ Δ : ℝ, 0 < Δ ∧ ∀ᶠ x in o.fuse,
      periodDefect C x ≤ Real.exp (-(Δ * ((C.S.period x.2 : ℕ+) : ℕ))) := by
  obtain ⟨Δ, hΔ, hev⟩ := h g hg C hm o S F
  refine ⟨Δ, hΔ, hev.mono fun x hx => ?_⟩
  obtain ⟨b, c, A, ρ, N₀, n₀, k, hN₀, hn₀, hle, hA, hρ0, hρ, hB, hn, hrate, hgr, hsm⟩ := hx
  have h1 := periodDefect_le_of_block (G := g.core) (beta_nonneg hm x.1 x.2) hA hρ0 hρ hB hN₀ hn₀ hle hn hgr hsm
  have hper : C.S.a x.1 * (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ) = (((C.S.period x.2 : ℕ+) : ℕ) : ℝ) :=
    C.S.span_side x.1 x.2
  have hn0 : (0 : ℝ) ≤ (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ) := Nat.cast_nonneg _
  unfold periodDefect
  refine h1.trans (Real.exp_le_exp.mpr ?_)
  have h2 := mul_le_mul_of_nonneg_left hrate hn0
  have e : (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ) * -(Δ * C.S.a x.1)
      = -(Δ * (((C.S.period x.2 : ℕ+) : ℕ) : ℝ)) := by
    rw [← hper]; ring
  rw [e] at h2
  exact h2

/-- **The time defect at the torus's own period tends to zero along the family, from the block start.** -/
theorem familyPeriodDefect_of_blockStart (h : FamilyBlockStart) : FamilyPeriodDefect := by
  intro g hg C hm o S F ε hε
  obtain ⟨Δ, hΔ, hev⟩ := periodDefect_le_exp h g hg C hm o S F
  obtain ⟨P₀, hP₀⟩ := exists_nat_gt (-Real.log ε / Δ)
  have hsmall : Real.exp (-(Δ * (P₀ : ℝ))) < ε := by
    have h1 : -Real.log ε < Δ * (P₀ : ℝ) := by
      rw [div_lt_iff₀ hΔ] at hP₀
      linarith
    have h2 : -(Δ * (P₀ : ℝ)) < Real.log ε := by linarith
    calc Real.exp (-(Δ * (P₀ : ℝ))) < Real.exp (Real.log ε) := Real.exp_lt_exp.mpr h2
      _ = ε := Real.exp_log hε
  filter_upwards [hev, eventually_period_ge C o P₀] with x hx hP
  refine lt_of_le_of_lt hx (lt_of_le_of_lt (Real.exp_le_exp.mpr ?_) hsmall)
  have hPR : (P₀ : ℝ) ≤ (((C.S.period x.2 : ℕ+) : ℕ) : ℝ) := by exact_mod_cast hP
  nlinarith

/-- **Their exact renormalisation on the family's own tori.** For a family carrying their history: the Wilson
partition function at the torus's own time period, the first term of `periodDefect`, is the integral of their
level-`m` effective density over the level-`m` torus, for every level `m ≤ N` (their `History.partition_eq`). At
`m = 0` that torus has one site per unit of length. The second term of the defect, the partition function at twice
the time period, is not a lattice of the family, and their renormalisation says nothing about it. -/
theorem periodZ_own_eq_level {G : YM.Gauge} (C : YM.Family G) (H : C.Makes) (N p m : ℕ) (hm : m ≤ N) :
    SliceGaussLaw.periodZ (G := G) (n := C.side N p) YM.timeAxis (C.beta N p) (C.side N p).val
      = ((∫ U, (C.path.rep N p m).eval U ∂YM.Wilson.prior G (C.side m p) : ℝ) : ℂ) := by
  rw [SliceGaussLaw.periodZ_side, C.path.partition_eq H.wilson N p m hm]

/-- **The bridge T7 from the block start and the chessboard bound.** -/
theorem sliceTransferBridge_of_blockStart_chessBound (hA : FamilyBlockStart) (hB : FamilyChessBound) :
    SliceTransferBridge :=
  sliceTransferBridge_of_chessDefect (familyChessDefect_of_bound hB (familyPeriodDefect_of_blockStart hA))

/-- **The terminal from the block start along the family and a bounded chessboard expectation.** The block start
gives the gap of the spectra and the time defect at the torus's own period; with the chessboard bound that gives
the excited-state part; the transfer form of the pairs is a theorem. -/
theorem jointExistenceWithGap_of_blockStart_chessBound (hA : FamilyBlockStart) (hB : FamilyChessBound) :
    JointExistenceWithGap :=
  jointExistenceWithGap_of_blockDefect (familyBlockDefect_of_start hA)
    (sliceTransferBridge_of_blockStart_chessBound hA hB)

end YangMills
