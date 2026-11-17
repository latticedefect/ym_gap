import YMGap.TimeDefectRoute

/-!
# The time-defect route along the submission's own blocks (2026-11-17)

Tom, on `KerrOrbits` (the doubling and the tripling of the trace): "can you use it in the proof and wire".

## Where this comes from

The route of `OpeningTrace` / `TimeDefectRoute` multiplies the box by two at each step: `FamilyTimeDefect` asks that
the side of the family's lattice be `2ᵏ n₀`. The submission's lattices are not built by doublings. In
`YM/Lattice/Scale.lean` (`Schedule`): `side m p = period p · denominator m`, `denominator m` the product of the
blocks `block 0 … block (m − 1)`, with `block_odd`, `block_large` (every block is odd and at least 3) and
`period_four` (`4 ∣ period p`); the lattice spacing is `a m = 1 / denominator m`. So the power of two in the side
is fixed by the physical period and does not grow with the cutoff: a route by doublings can move along the period
only, and the removal of the cutoff multiplies the side by odd numbers at least 3. The step that fits a block is the
winding of the trace by the block's size, `Z(bN)` against `Z(N)^b`; for `b = 3` it is the tripling of
`YMGap/KerrOrbits.lean`.

## What is here

**1. A spectrum.** `sum_pow_le_pow_sum`; `s_mul_le`: the excited trace satisfies `s(bN) ≤ s(N)^b`;
`p_le_two_s`: `p ≤ 2s`; **`p_mul_le`**: the doubling defect after a winding by `b ≥ 1`,
`p(bN) ≤ 2 (p(N) e^{p(N)})^b`. One measure of smallness (the doubling defect) serves every block size; by
`KerrOrbits.defect_between` the tripling defect is within `3/2` of it.

**2. The recursion with any factors.** `W b k = b 0 ⋯ b (k − 1)`. `BlockConcentrates D`: `D ≥ 0` and the winding
bound. `BlockGrowth D b c N₀ n₀ K` (input (a) for blocks): at the step `k < K`, multiplying the spatial side by
`b k` multiplies the time defect by at most `c k`. `BlockDefectSmall D A ρ N₀ n₀` (input (b)): `A · D N₀ n₀ ≤ ρ`.
`Budget b c A`: `2 ≤ b k`, `0 ≤ c k`, `2 c_k e^{b_k} ≤ A^{b_k − 1}`. **`block_iterate`**: then
`A · D (W_k N₀) (W_k n₀) ≤ ρ^{W_k}` for `k ≤ K`.

**3. On their kernel.** **`defect_wind_le`**: the time defect of the Wilson partition functions satisfies the
winding bound at every `β ≥ 0`, every side and every `b ≥ 1` (the limit of `p_mul_le` along the quadrature spectra);
**`blockConcentrates`**. **`sliceRatio_of_block`**: inputs (a), (b) at a box whose side reaches `n` through the
factors give `TimeDefectRoute.SliceRatio G β n (exp(log ρ / N₀))`.

**4. Their schedule.** `steps_eq_prod`, **`side_eq_blocks`**: the side at the level `m + q` is the side at the
level `m` times `block m ⋯ block (m + q − 1)`; `block_two_le`. So the factors may be the family's own blocks.

**5. To the terminal.** `FamilyBlockDefect`: `TimeDefectRoute.FamilyTimeDefect` with the factors free.
**`familySliceGapInput_of_blockDefect`**; **`jointExistenceWithGap_of_blockDefect`** (with T7,
`SliceTransferBridge`), `jointExistenceWithGap_of_blockDefect_thermal` (with T7c),
`jointExistenceWithGap_of_blockDefect_byDefect`.

## What is open

The two inputs, in `FamilyBlockDefect`: (a) `BlockGrowth` along the factors and (b) `BlockDefectSmall` at a box
whose time extent is at most `|log ρ| / Δ` in physical units, at the family's coupling at every large lattice; and
T7c. No `sorry`: they are hypotheses of the doors.

## What this is not

Not a proof of either input. The diagonal of boxes is taken at one coupling (the coupling of the lattice it ends
at), so the smaller boxes on it are lattices of the family's shape at the fine coupling, not the family's coarser
levels: nothing here uses `YM.RG.History.partition_eq`, and the step from one level's coupling to the next is not
in this file. With every factor equal to two the constant is worse than `OpeningTrace`'s (`2e²c` against `4c`), so
`FamilyTimeDefect` is not a special case and its door is kept.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills

open YM YM.Spec YM.OPE YM.OPE.Orbits YM.Boundary
open MeasureTheory Filter
open YM.Slice YM.TimeKernel
open YangMills.SliceGaussLaw YangMills.TraceConcentration YangMills.OpeningTrace YangMills.OpeningTraceWilson
open scoped Topology NNReal

namespace BlockRoute

/-! ### 1. A spectrum: the doubling defect after a winding -/

section Spectrum

/-- For nonnegative numbers and `b ≥ 1`, `Σ xᵇ ≤ (Σ x)ᵇ`. -/
lemma sum_pow_le_pow_sum {α : Type*} (s : Finset α) (f : α → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) (b : ℕ) (hb : 1 ≤ b) :
    ∑ i ∈ s, f i ^ b ≤ (∑ i ∈ s, f i) ^ b := by
  induction b, hb using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    have hsum : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg hf
    calc ∑ i ∈ s, f i ^ (b + 1) = ∑ i ∈ s, f i ^ b * f i :=
          Finset.sum_congr rfl fun i _ => pow_succ _ _
      _ ≤ ∑ i ∈ s, f i ^ b * ∑ j ∈ s, f j := Finset.sum_le_sum fun i hi =>
          mul_le_mul_of_nonneg_left (Finset.single_le_sum hf hi) (pow_nonneg (hf i hi) b)
      _ = (∑ i ∈ s, f i ^ b) * ∑ j ∈ s, f j := by rw [Finset.sum_mul]
      _ ≤ (∑ i ∈ s, f i) ^ b * ∑ j ∈ s, f j := mul_le_mul_of_nonneg_right ih hsum
      _ = (∑ i ∈ s, f i) ^ (b + 1) := by rw [pow_succ]

variable {ι : Type*} [Fintype ι] (S : Spectrum ι)

/-- **The excited trace after a winding**: `s(bN) ≤ s(N)^b`. -/
lemma s_mul_le (b N : ℕ) (hb : 1 ≤ b) : S.s (b * N) ≤ S.s N ^ b := by
  classical
  rw [← TimeDefectRoute.sum_erase_mu_pow S (b * N), ← TimeDefectRoute.sum_erase_mu_pow S N]
  have h := sum_pow_le_pow_sum (Finset.univ.erase S.top) (fun m => TimeDefectRoute.mu S m ^ N)
    (fun m _ => pow_nonneg (TimeDefectRoute.mu_nonneg S m) N) b hb
  refine le_trans (le_of_eq ?_) h
  exact Finset.sum_congr rfl fun m _ => by rw [← pow_mul, mul_comm]

/-- The doubling defect is at most twice the excited trace. -/
lemma p_le_two_s (N : ℕ) : S.p N ≤ 2 * S.s N := by
  have hs := S.s_nonneg N
  have ha := pow_pos S.top_pos N
  have h1 : Real.log (S.Z N) = Real.log (S.lam S.top ^ N) + Real.log (1 + S.s N) := by
    rw [S.Z_eq N, Real.log_mul ha.ne' (by linarith)]
  have h2 : Real.log (S.lam S.top ^ (2 * N)) ≤ Real.log (S.Z (2 * N)) :=
    Real.log_le_log (pow_pos S.top_pos _) (S.top_pow_le_Z (2 * N))
  have h3 : Real.log (S.lam S.top ^ (2 * N)) = 2 * Real.log (S.lam S.top ^ N) := by
    rw [mul_comm 2 N, pow_mul, Real.log_pow]; norm_num
  have h4 : Real.log (1 + S.s N) ≤ S.s N := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + S.s N by linarith)
    linarith
  unfold Spectrum.p
  linarith

/-- **The doubling defect after a winding by `b`**: `p(bN) ≤ 2 (p(N) e^{p(N)})^b`. -/
theorem p_mul_le (b N : ℕ) (hb : 1 ≤ b) : S.p (b * N) ≤ 2 * (S.p N * Real.exp (S.p N)) ^ b := by
  have h1 := p_le_two_s S (b * N)
  have h2 := s_mul_le S b N hb
  have h4 : S.s N ^ b ≤ (S.p N * Real.exp (S.p N)) ^ b := pow_le_pow_left₀ (S.s_nonneg N) (S.s_le N) b
  linarith

end Spectrum

/-! ### 2. The recursion with any factors -/

section Abstract

/-- The product of the first `k` factors. -/
def W (b : ℕ → ℕ) (k : ℕ) : ℕ := ∏ j ∈ Finset.range k, b j

@[simp] lemma W_zero (b : ℕ → ℕ) : W b 0 = 1 := by simp [W]

lemma W_succ (b : ℕ → ℕ) (k : ℕ) : W b (k + 1) = W b k * b k := Finset.prod_range_succ _ _

lemma W_pos {b : ℕ → ℕ} (hb : ∀ j, 2 ≤ b j) (k : ℕ) : 0 < W b k :=
  Finset.prod_pos fun j _ => by have := hb j; omega

variable (D : ℕ → ℕ → ℝ)

/-- **Concentration under a winding.** The time defect is nonnegative, and after the time period is multiplied by
`b ≥ 1` it is at most `2 (D e^D)^b`. -/
structure BlockConcentrates : Prop where
  nonneg : ∀ N n, 0 < N → 0 ≤ D N n
  wind : ∀ b N n, 1 ≤ b → 0 < N → D (b * N) n ≤ 2 * (D N n * Real.exp (D N n)) ^ b

/-- **Open input (a) for blocks.** At the step `k < K`, at the time period already multiplied by `b k`, multiplying
the spatial side by `b k` multiplies the time defect by at most `c k`. -/
def BlockGrowth (b : ℕ → ℕ) (c : ℕ → ℝ) (N₀ n₀ K : ℕ) : Prop :=
  ∀ k < K, D (b k * (W b k * N₀)) (b k * (W b k * n₀)) ≤ c k * D (b k * (W b k * N₀)) (W b k * n₀)

/-- **Open input (b).** `A · D N₀ n₀ ≤ ρ`. -/
def BlockDefectSmall (A ρ : ℝ) (N₀ n₀ : ℕ) : Prop := A * D N₀ n₀ ≤ ρ

/-- The constants fit: every factor is at least two, every growth constant is nonnegative, and
`2 c_k e^{b_k} ≤ A^{b_k − 1}`. -/
def Budget (b : ℕ → ℕ) (c : ℕ → ℝ) (A : ℝ) : Prop :=
  ∀ j, 2 ≤ b j ∧ 0 ≤ c j ∧ 2 * c j * Real.exp 1 ^ b j ≤ A ^ (b j - 1)

variable {D}

/-- **The recursion along the factors.** `A · D (W_k N₀) (W_k n₀) ≤ ρ^{W_k}` for `k ≤ K`.

Step: `x = D M n` with `A x ≤ ρ^{W_k} ≤ 1`, so `x ≤ 1` and `x e^x ≤ e x`. The winding gives
`D (bM) n ≤ 2 (e x)^b`, the growth `D (bM) (bn) ≤ 2c eᵇ xᵇ`, and the budget `A · 2c eᵇ xᵇ ≤ (A x)^b`. -/
theorem block_iterate (h : BlockConcentrates D) {b : ℕ → ℕ} {c : ℕ → ℝ} {A ρ : ℝ} (hA : 1 ≤ A) (hρ0 : 0 ≤ ρ)
    (hρ : ρ < 1) (hB : Budget b c A) {N₀ n₀ K : ℕ} (hN₀ : 0 < N₀) (hg : BlockGrowth D b c N₀ n₀ K)
    (hs : BlockDefectSmall D A ρ N₀ n₀) :
    ∀ k ≤ K, A * D (W b k * N₀) (W b k * n₀) ≤ ρ ^ W b k := by
  intro k
  induction k with
  | zero =>
    intro _
    simpa [BlockDefectSmall] using hs
  | succ k ih =>
    intro hk
    have ih' := ih (by omega)
    obtain ⟨hb2, hc0, hbud⟩ := hB k
    have hW : 0 < W b k := W_pos (fun j => (hB j).1) k
    have hg' := hg k (by omega)
    have e1 : W b (k + 1) * N₀ = b k * (W b k * N₀) := by rw [W_succ]; ring
    have e2 : W b (k + 1) * n₀ = b k * (W b k * n₀) := by rw [W_succ]; ring
    rw [e1, e2, W_succ, pow_mul]
    have hM0 : 0 < W b k * N₀ := Nat.mul_pos hW hN₀
    generalize W b k * N₀ = M at ih' hg' hM0 ⊢
    generalize W b k * n₀ = n at ih' hg' ⊢
    have hx0 : 0 ≤ D M n := h.nonneg M n hM0
    have hA0 : 0 ≤ A := by linarith
    have hlt : ρ ^ W b k ≤ 1 := pow_le_one₀ hρ0 hρ.le
    have hx1 : D M n ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hA) hx0]
    have hw := h.wind (b k) M n (by omega) hM0
    have hexp : D M n * Real.exp (D M n) ≤ Real.exp 1 * D M n := by
      have : Real.exp (D M n) ≤ Real.exp 1 := Real.exp_le_exp.mpr hx1
      nlinarith
    have hpw : (D M n * Real.exp (D M n)) ^ b k ≤ (Real.exp 1 * D M n) ^ b k :=
      pow_le_pow_left₀ (mul_nonneg hx0 (Real.exp_pos _).le) hexp _
    have hw' : D (b k * M) n ≤ 2 * (Real.exp 1 * D M n) ^ b k := by linarith
    have h1 : D (b k * M) (b k * n) ≤ c k * (2 * (Real.exp 1 * D M n) ^ b k) :=
      hg'.trans (mul_le_mul_of_nonneg_left hw' hc0)
    have hpow : (A * D M n) ^ b k ≤ (ρ ^ W b k) ^ b k := pow_le_pow_left₀ (mul_nonneg hA0 hx0) ih' _
    have hAp : A ^ b k = A ^ (b k - 1) * A := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    have key : A * (c k * (2 * (Real.exp 1 * D M n) ^ b k)) ≤ (A * D M n) ^ b k := by
      have hxb : 0 ≤ D M n ^ b k := pow_nonneg hx0 _
      calc A * (c k * (2 * (Real.exp 1 * D M n) ^ b k))
          = (2 * c k * Real.exp 1 ^ b k) * (A * D M n ^ b k) := by rw [mul_pow]; ring
        _ ≤ A ^ (b k - 1) * (A * D M n ^ b k) := mul_le_mul_of_nonneg_right hbud (mul_nonneg hA0 hxb)
        _ = (A * D M n) ^ b k := by rw [mul_pow, hAp]; ring
    have h2 : A * D (b k * M) (b k * n) ≤ A * (c k * (2 * (Real.exp 1 * D M n) ^ b k)) :=
      mul_le_mul_of_nonneg_left h1 hA0
    linarith

end Abstract

/-! ### 3. On their kernel -/

section Wilson

variable {G : YM.Gauge} (a : YM.Axis)

/-- **The time defect of the Wilson partition functions after a winding by `b`**, at every `β ≥ 0`: the limit of
`p_mul_le` along the quadrature spectra. -/
theorem defect_wind_le {n : YM.Lattice.Side} (β : ℝ) (hβ : 0 ≤ β) {N : ℕ} (hN : 0 < N) (b : ℕ) (hb : 1 ≤ b) :
    SliceDoubling.defect (G := G) (n := n) a β (b * N) ≤
      2 * (SliceDoubling.defect (G := G) (n := n) a β N *
        Real.exp (SliceDoubling.defect (G := G) (n := n) a β N)) ^ b := by
  obtain ⟨d, S, hS⟩ := slice_spectrum (G := G) (n := n) a β hβ
  have hp : ∀ M, 0 < M → Tendsto (fun j => (S j).p M) atTop
      (𝓝 (SliceDoubling.defect (G := G) (n := n) a β M)) := by
    intro M hM
    have hl1 := (hS M hM).log (SliceDoubling.periodZ_pos (G := G) (n := n) a β hβ hM).ne'
    have hl2 := (hS (2 * M) (by omega)).log
      (SliceDoubling.periodZ_pos (G := G) (n := n) a β hβ (show 0 < 2 * M by omega)).ne'
    have := (hl1.const_mul 2).sub hl2
    simpa [Spectrum.p, SliceDoubling.defect] using this
  have hL := hp (b * N) (Nat.mul_pos (by omega) hN)
  have hR := ((((hp N hN).mul (hp N hN).rexp).pow b).const_mul 2)
  exact le_of_tendsto_of_tendsto' hL hR fun j => p_mul_le (S j) b N hb

/-- **Their time defect concentrates under every winding**, at every `β ≥ 0` and every spatial side. -/
theorem blockConcentrates (β : ℝ) (hβ : 0 ≤ β) : BlockConcentrates (wilsonD (G := G) a β) where
  nonneg N n hN := (timeConcentrates (G := G) a β hβ).nonneg N n hN
  wind b N n hb hN := by
    unfold wilsonD
    split_ifs with h
    · exact defect_wind_le a β hβ hN b hb
    · positivity

/-- **The ratio at one lattice from the block inputs, for every family of spectra.** Inputs (a) and (b) at a box
whose spatial side reaches `n` through the factors `b 0, …, b (k − 1)` give the ratio `exp(log ρ / N₀)` at the side
`n`. -/
theorem sliceRatio_of_block {β : ℝ} (hβ : 0 ≤ β) {b : ℕ → ℕ} {c : ℕ → ℝ} {A ρ : ℝ} (hA : 4 ≤ A) (hρ0 : 0 < ρ)
    (hρ : ρ < 1) (hB : Budget b c A) {N₀ n₀ k : ℕ} (hN₀ : 0 < N₀) (hn₀ : 0 < n₀) {n : YM.Lattice.Side}
    (hn : (n : ℕ) = W b k * n₀)
    (hg : BlockGrowth (wilsonD (G := G) YM.timeAxis β) b c N₀ n₀ k)
    (hs : BlockDefectSmall (wilsonD (G := G) YM.timeAxis β) A ρ N₀ n₀) :
    TimeDefectRoute.SliceRatio G β n (Real.exp (Real.log ρ / N₀)) := by
  classical
  have hW : 0 < W b k := W_pos (fun j => (hB j).1) k
  have hside : 0 < W b k * n₀ := Nat.mul_pos hW hn₀
  have he : n = ⟨W b k * n₀, hside⟩ := PNat.eq hn
  subst he
  intro d S hS
  set m : YM.Lattice.Side := ⟨W b k * n₀, hside⟩ with hm
  set M := W b k * N₀ with hM
  have hM0 : 0 < M := Nat.mul_pos hW hN₀
  have hit := block_iterate (blockConcentrates (G := G) YM.timeAxis β hβ) (by linarith) hρ0.le hρ hB hN₀ hg hs
    k le_rfl
  unfold wilsonD at hit
  rw [dif_pos hside] at hit
  rw [← hm, ← hM] at hit
  set δ := SliceDoubling.defect (G := G) (n := m) YM.timeAxis β M with hδ
  set ε := ρ ^ W b k with hε
  have hε0 : 0 < ε := pow_pos hρ0 _
  have hε1 : ε < 1 := pow_lt_one₀ hρ0.le hρ hW.ne'
  have hδ0 : 0 ≤ δ := SliceDoubling.defect_nonneg YM.timeAxis β hβ hM0
  have hδε : δ ≤ ε / 4 := by nlinarith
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
    have e : (M : ℝ) * (Real.log ρ / N₀) = ((W b k : ℕ) : ℝ) * Real.log ρ := by
      rw [hM]; push_cast; field_simp
    rw [e, Real.exp_nat_mul, Real.exp_log hρ0]
  rw [← hexp] at h1
  exact (pow_le_pow_iff_left₀ hx0 (Real.exp_pos _).le hM0.ne').mp h1

end Wilson

/-! ### 4. Their schedule: the side is the side of a coarser level times their blocks -/

section Schedule

/-- Every block of their schedule is at least two (it is odd and at least three). -/
lemma block_two_le (S : YM.Schedule) (m : ℕ) : 2 ≤ ((S.block m : ℕ+) : ℕ) := by
  have := S.block_large m
  omega

/-- The steps from the level `m` are the product of the blocks. -/
lemma steps_eq_prod (S : YM.Schedule) (m q : ℕ) :
    ((S.steps m q : ℕ+) : ℕ) = W (fun j => ((S.block (m + j) : ℕ+) : ℕ)) q := by
  induction q with
  | zero => simp [YM.Schedule.steps]
  | succ q ih => rw [YM.Schedule.steps, PNat.mul_coe, ih, W_succ]

/-- **The side at the level `m + q` is the side at the level `m` times their blocks `block m ⋯ block (m+q−1)`.** -/
theorem side_eq_blocks (S : YM.Schedule) (m q p : ℕ) :
    ((S.side (m + q) p : ℕ+) : ℕ) =
      W (fun j => ((S.block (m + j) : ℕ+) : ℕ)) q * ((S.side m p : ℕ+) : ℕ) := by
  rw [← steps_eq_prod]
  unfold YM.Schedule.side
  rw [S.den_add m q]
  simp only [PNat.mul_coe]
  ring

end Schedule

/-! ### 5. Along the family, to the terminal -/

/-- **The block inputs along the family (open).** `TimeDefectRoute.FamilyTimeDefect` with the factors free: at all
large lattices `(N, p)` of the order, a box `(N₀, n₀)` whose spatial side reaches the family's side through factors
`b 0, …, b (k − 1)` (each at least two; by `side_eq_blocks` they may be the family's own blocks), whose time extent
`N₀ a_N` is at most `|log ρ| / Δ`, with the time defect small at it (b) and growing by at most `c j` at the step `j`
(a), at the family's coupling. -/
def FamilyBlockDefect : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∀ C : YM.Family g.core, C.Makes →
    ∀ (o : Extraction.Order) (S : Table C.book), Final C o S → ∃ Δ : ℝ, 0 < Δ ∧
      ∀ᶠ x in o.fuse, ∃ (b : ℕ → ℕ) (c : ℕ → ℝ) (A ρ : ℝ) (N₀ n₀ k : ℕ),
        0 < N₀ ∧ 0 < n₀ ∧ 4 ≤ A ∧ 0 < ρ ∧ ρ < 1 ∧ Budget b c A ∧
        ((C.side x.1 x.2 : ℕ+) : ℕ) = W b k * n₀ ∧ Real.log ρ / N₀ ≤ -(Δ * C.S.a x.1) ∧
        BlockGrowth (wilsonD (G := g.core) YM.timeAxis (C.beta x.1 x.2)) b c N₀ n₀ k ∧
        BlockDefectSmall (wilsonD (G := g.core) YM.timeAxis (C.beta x.1 x.2)) A ρ N₀ n₀

/-- **The block inputs along the family give the gap of the spectra along the family.** -/
theorem familySliceGapInput_of_blockDefect (h : FamilyBlockDefect) : TimeDefectRoute.FamilySliceGapInput := by
  intro g hg C hm o S F
  obtain ⟨Δ, hΔ, hev⟩ := h g hg C hm o S F
  refine ⟨Δ, hΔ, hev.mono fun x hx => ?_⟩
  obtain ⟨b, c, A, ρ, N₀, n₀, k, hN₀, hn₀, hA, hρ0, hρ, hB, hn, hrate, hgr, hsm⟩ := hx
  exact TimeDefectRoute.sliceRatio_mono
    (sliceRatio_of_block (TimeDefectRoute.beta_nonneg hm x.1 x.2) hA hρ0 hρ hB hN₀ hn₀ hn hgr hsm)
    (Real.exp_le_exp.mpr hrate)

end BlockRoute

open BlockRoute TimeDefectRoute

/-- **The terminal from the block inputs along the family and T7.** -/
theorem jointExistenceWithGap_of_blockDefect (hA : FamilyBlockDefect) (hB : SliceTransferBridge) :
    JointExistenceWithGap :=
  jointExistenceWithGap_of_sliceGap (familySliceGapInput_of_blockDefect hA) hB

/-- **The terminal from the block inputs along the family and T7c.** -/
theorem jointExistenceWithGap_of_blockDefect_thermal (hA : FamilyBlockDefect) (hC : ThermalVanishes) :
    JointExistenceWithGap :=
  jointExistenceWithGap_of_blockDefect hA (sliceTransferBridge_of_thermalVanishes hC)

/-- **The terminal from the block inputs and the defect at the remaining period.** -/
theorem jointExistenceWithGap_of_blockDefect_byDefect (hA : FamilyBlockDefect) (hC : ThermalByDefect) :
    JointExistenceWithGap :=
  jointExistenceWithGap_of_blockDefect_thermal hA (thermalVanishes_of_byDefect hC)

end YangMills

#print axioms YangMills.BlockRoute.p_mul_le
#print axioms YangMills.BlockRoute.block_iterate
#print axioms YangMills.BlockRoute.defect_wind_le
#print axioms YangMills.BlockRoute.blockConcentrates
#print axioms YangMills.BlockRoute.sliceRatio_of_block
#print axioms YangMills.BlockRoute.side_eq_blocks
#print axioms YangMills.BlockRoute.familySliceGapInput_of_blockDefect
#print axioms YangMills.jointExistenceWithGap_of_blockDefect
#print axioms YangMills.jointExistenceWithGap_of_blockDefect_thermal
#print axioms YangMills.jointExistenceWithGap_of_blockDefect_byDefect
