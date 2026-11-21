import YMGap.CubeA1gFull

/-!
# The A₁g time defect and its tick (2026-11-20)

## Where this comes from

The open step S6 of `CubeSkeleton` is `CubeSkeleton.a1gRung_connected : A1gRungAt C o` (`CubeA1g`): a rate `n > 0`
such that at all large lattices, at one time period `N > 0`, `(ZA(N)² − ZA(2N)) ZA(N)² < 2 ρᴺ ZA(2N)²`,
`ρ = rungFactor (n a) = φ^{−n a}`, `ZA` the cube-averaged partition functions of `CubeTwistTrace`. This file writes
that inequality with the A₁g time defect, as `SliceDoubling.defect` is written for their `periodZ`, and carries the
doubling recursion of `TraceConcentration.Spectrum.p_double_le` to the cube-fixed block.

## What is here

* `DA β N = 2 log ZA(N) − log ZA(2N)` (real parts), **`DA_nonneg`**, `exp_DA`: `e^{DA} = ZA(N)²/ZA(2N)`.
* **`rung_iff_DA`** (one lattice, one period): the inequality of `A1gRungAt` holds iff `(e^{DA} − 1) e^{DA} < 2ρᴺ`.
  **`a1gRungAt_iff_DA`**: `A1gRungAt C o` is the same statement with `DA` (an `iff`; `A1gRungAt` unchanged).
* `blockSpectrum`: at each quadrature level of `heatQuad` the cube-fixed block is a `TraceConcentration.Spectrum` (its
  top is the vacuum, `CubeVacuum.vacuum_fixed`), and its power sums tend to `re ZA(M)` for every `M > 0`.
* `p_double_le_third`: `Spectrum.p_double_le` with the threshold `1/3` in place of `1/4` (`e^{2/3} ≤ 2`), so that a
  limit at most `1/4` is strictly below the threshold at all late levels.
* **`DA_double_le`** (the tick on the A₁g block): `DA(N) ≤ 1/4 → DA(2N) ≤ 4 DA(N)²`.
* **`DA_pow_two_le`**: `DA(N) ≤ 1/4 → DA(2ᵏN) ≤ (4 DA(N))^{2ᵏ} / 4` for every `k`; **`DA_pow_two_le_exp`**: for
  `0 < DA(N) ≤ 1/4`, `DA(2ᵏN) ≤ e^{−(2ᵏN)·r}/4` with `r = log(1/(4 DA(N)))/N`.
* **`exp_DA_le`**: `e^{DA(N)} ≤ e^{2D} − e^{D} + 1`, `D = SliceDoubling.defect timeAxis β N` (the full time defect),
  from `ZA_facts`; **`DA_le_two_mul`**: `D ≤ 1/8 → DA(N) ≤ 2D`, so the tick threshold `DA(N) ≤ 1/4` holds wherever
  `D(N) ≤ 1/8`.

## What the tick gives and what it does not

From one period `N` with `q = 4·DA(N) < 1`, the A₁g defect at the periods `2ᵏN` is at most `q^{2ᵏ}/4 =
e^{−(2ᵏN)·r}/4`, `r = log(1/(4 DA(N)))/N`: a rate `r` per time step, measured from that one period, along the doubled
periods. It is a rate per lattice step at one lattice, fixed by the value of `DA` at one period of that lattice; it is
not a uniform physical rate. In physical units the rate is `r/a`, and nothing here bounds `r/a` below along a family:
that is the open content of `A1gRungAt`.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.CubeSkeleton

open Filter Matrix YangMills.CubeTransfer YangMills.TraceConcentration
open YM YM.Lattice YM.Slice YM.TimeKernel YangMills.SliceGaussLaw
open scoped Topology

section defect

variable {G : YM.Gauge} {n : YM.Lattice.Side}

/-- **The A₁g time defect**: `DA β N = 2 log ZA(N) − log ZA(2N)` (real parts). -/
def DA (β : ℝ) (N : ℕ) : ℝ :=
  2 * Real.log (ZA (G := G) (n := n) β N).re - Real.log (ZA (G := G) (n := n) β (2 * N)).re

lemma ZA_re_pos (β : ℝ) (hβ : 0 ≤ β) {N : ℕ} (hN : 0 < N) : 0 < (ZA (G := G) (n := n) β N).re :=
  (ZA_facts (G := G) (n := n) β hβ hN).2.2.2.2

lemma ZA_re_double_le (β : ℝ) (hβ : 0 ≤ β) {N : ℕ} (hN : 0 < N) :
    (ZA (G := G) (n := n) β (2 * N)).re ≤ (ZA (G := G) (n := n) β N).re ^ 2 :=
  (ZA_facts (G := G) (n := n) β hβ hN).2.2.1

/-- `e^{DA} = ZA(N)² / ZA(2N)`. -/
lemma exp_DA (β : ℝ) (hβ : 0 ≤ β) {N : ℕ} (hN : 0 < N) :
    Real.exp (DA (G := G) (n := n) β N)
      = (ZA (G := G) (n := n) β N).re ^ 2 / (ZA (G := G) (n := n) β (2 * N)).re := by
  have h1 := ZA_re_pos (G := G) (n := n) β hβ hN
  have h2 := ZA_re_pos (G := G) (n := n) β hβ (show 0 < 2 * N by omega)
  unfold DA
  rw [Real.exp_sub, two_mul, Real.exp_add, Real.exp_log h1, Real.exp_log h2, sq]

/-- **The A₁g defect is nonnegative.** -/
theorem DA_nonneg (β : ℝ) (hβ : 0 ≤ β) {N : ℕ} (hN : 0 < N) : 0 ≤ DA (G := G) (n := n) β N := by
  have h := Real.log_le_log (ZA_re_pos (G := G) (n := n) β hβ (show 0 < 2 * N by omega))
    (ZA_re_double_le (G := G) (n := n) β hβ hN)
  rw [Real.log_pow, Nat.cast_ofNat] at h
  unfold DA
  linarith

/-- **The rung in defect form, at one lattice and one period**: the inequality of `A1gRungAt` holds iff
`(e^{DA} − 1) e^{DA} < 2ρᴺ`. -/
theorem rung_iff_DA (β : ℝ) (hβ : 0 ≤ β) {N : ℕ} (hN : 0 < N) (ρ : ℝ) :
    ((ZA (G := G) (n := n) β N).re ^ 2 - (ZA (G := G) (n := n) β (2 * N)).re) * (ZA (G := G) (n := n) β N).re ^ 2
        < 2 * ρ ^ N * (ZA (G := G) (n := n) β (2 * N)).re ^ 2 ↔
      (Real.exp (DA (G := G) (n := n) β N) - 1) * Real.exp (DA (G := G) (n := n) β N) < 2 * ρ ^ N := by
  rw [exp_DA β hβ hN]
  set A1 := (ZA (G := G) (n := n) β N).re
  set A2 := (ZA (G := G) (n := n) β (2 * N)).re
  have h2 : 0 < A2 := ZA_re_pos (G := G) (n := n) β hβ (show 0 < 2 * N by omega)
  have e : (A1 ^ 2 / A2 - 1) * (A1 ^ 2 / A2) = (A1 ^ 2 - A2) * A1 ^ 2 / A2 ^ 2 := by
    field_simp
  rw [e, div_lt_iff₀ (by positivity)]

open YangMills.GoldenCubeGap YangMills.H4Fold YangMills.TimeDefectRoute

/-- **`A1gRungAt` in defect form** (an equivalence; the definition of `A1gRungAt` is unchanged). -/
theorem a1gRungAt_iff_DA {g : GaugeGroup} (C : YM.Family g.core) (hm : C.Makes) (o : YM.Extraction.Order) :
    A1gRungAt C o ↔ ∃ n : ℝ, 0 < n ∧ ∀ᶠ x in o.fuse, ∃ N : ℕ, 0 < N ∧
      (Real.exp (DA (G := g.core) (n := C.side x.1 x.2) (C.beta x.1 x.2) N) - 1)
        * Real.exp (DA (G := g.core) (n := C.side x.1 x.2) (C.beta x.1 x.2) N)
        < 2 * rungFactor (n * C.S.a x.1) ^ N := by
  unfold A1gRungAt
  constructor
  · rintro ⟨k, hk, h⟩
    refine ⟨k, hk, ?_⟩
    filter_upwards [h] with x hx
    obtain ⟨N, hN, hx⟩ := hx
    exact ⟨N, hN, (rung_iff_DA _ (beta_nonneg hm x.1 x.2) hN _).mp hx⟩
  · rintro ⟨k, hk, h⟩
    refine ⟨k, hk, ?_⟩
    filter_upwards [h] with x hx
    obtain ⟨N, hN, hx⟩ := hx
    exact ⟨N, hN, (rung_iff_DA _ (beta_nonneg hm x.1 x.2) hN _).mpr hx⟩

/-! ## The cube-fixed block as a finite spectrum, level by level -/

/-- **The cube-fixed block of `heatQuad`, level by level, as finite spectra** whose power sums tend to `re ZA(M)`. -/
theorem blockSpectrum (β : ℝ) (hβ : 0 ≤ β) :
    ∃ (d : ℕ → ℕ) (S : ∀ j, Spectrum (Fin (d j))),
      ∀ M, 0 < M → Tendsto (fun j => (S j).Z M) atTop (𝓝 (ZA (G := G) (n := n) β M).re) := by
  obtain ⟨Q, hfix, hlim⟩ := heatQuad (G := G) (n := n) β hβ
  have htop : ∀ j, (Q.topB j).1 = true := by
    intro j
    obtain ⟨act, hP, hH, hpos⟩ := hfix j
    exact Q.top_true j (vacuum_fixed Q j CubeG (act := act) hP hH hpos)
  have hT : ∀ j, Q.topB j = (true, (Q.topB j).2) := fun j => by
    have ht := htop j
    rcases h : Q.topB j with ⟨b, c⟩
    rw [h] at ht; simp only at ht; subst ht; rfl
  refine ⟨Q.d, fun j =>
    { lam := fun a => Q.lamB j (true, a)
      nonneg := fun a => Q.lamB_nonneg j _
      top := (Q.topB j).2
      top_pos := by rw [← hT j]; exact Q.topB_pos j
      le_top := fun a => by rw [← hT j]; exact Q.le_topB j _ }, fun M hM => ?_⟩
  exact (hlim M hM).congr fun j => (blockTrace_eq Q j hM).symm

end defect

/-! ## The tick -/

lemma exp_two_thirds_le_two : Real.exp (2 / 3) ≤ 2 := by
  have h1 := Real.exp_one_lt_d9
  have h3 : Real.exp (2 / 3) ^ 3 = Real.exp 1 ^ 2 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
  have hp := Real.exp_pos (2 / 3)
  have he := Real.exp_pos 1
  by_contra h
  have h2 : 2 < Real.exp (2 / 3) := not_le.mp h
  have h8 : 8 < Real.exp (2 / 3) ^ 3 := by
    have := pow_lt_pow_left₀ h2 (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (3 : ℕ) ≠ 0)
    norm_num at this
    linarith
  have h7 : Real.exp 1 ^ 2 < 8 := by nlinarith
  linarith

namespace Spectrum'

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Spectrum ι)

/-- `Spectrum.p_double_le` with the threshold `1/3`. -/
theorem p_double_le_third (n : ℕ) (hp : S.p n ≤ 1 / 3) : S.p (2 * n) ≤ 4 * S.p n ^ 2 := by
  have hp0 := S.p_nonneg n
  have hs0 := S.s_nonneg (2 * n)
  have h1 : Real.exp (S.p (2 * n)) ≤ (1 + S.s (2 * n)) ^ 2 := by
    rw [S.exp_p, S.Z_eq (2 * n), div_le_iff₀ (S.Z_pos _)]
    have htop := S.top_pow_le_Z (2 * (2 * n))
    have e : S.lam S.top ^ (2 * (2 * n)) = (S.lam S.top ^ (2 * n)) ^ 2 := by rw [← pow_mul, mul_comm]
    rw [e] at htop
    have hnn : 0 ≤ (1 + S.s (2 * n)) ^ 2 := sq_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left htop hnn]
  have h2 : S.p (2 * n) ≤ 2 * S.s (2 * n) := by
    have hlog := Real.log_le_log (Real.exp_pos _) h1
    rw [Real.log_exp, Real.log_pow] at hlog
    have hl := Real.log_le_sub_one_of_pos (show 0 < 1 + S.s (2 * n) by linarith)
    push_cast at hlog
    linarith
  have h3 := S.s_two_mul_le n
  have h4 := S.s_le n
  have h5 := S.s_nonneg n
  have hE : Real.exp (S.p n) ^ 2 ≤ 2 := by
    rw [sq, ← Real.exp_add]
    calc Real.exp (S.p n + S.p n) ≤ Real.exp (2 / 3) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ 2 := exp_two_thirds_le_two
  have h6 : S.s n ^ 2 ≤ (S.p n * Real.exp (S.p n)) ^ 2 := pow_le_pow_left₀ h5 h4 2
  have h7 : (S.p n * Real.exp (S.p n)) ^ 2 ≤ 2 * S.p n ^ 2 := by
    rw [mul_pow]
    nlinarith [sq_nonneg (S.p n)]
  linarith

end Spectrum'

section tick

variable {G : YM.Gauge} {n : YM.Lattice.Side}

/-- **The tick on the A₁g block**: `DA(N) ≤ 1/4 → DA(2N) ≤ 4 DA(N)²`. -/
theorem DA_double_le (β : ℝ) (hβ : 0 ≤ β) {N : ℕ} (hN : 0 < N) (h : DA (G := G) (n := n) β N ≤ 1 / 4) :
    DA (G := G) (n := n) β (2 * N) ≤ 4 * DA (G := G) (n := n) β N ^ 2 := by
  obtain ⟨d, S, hS⟩ := blockSpectrum (G := G) (n := n) β hβ
  have hl : ∀ M, 0 < M → Tendsto (fun j => Real.log ((S j).Z M)) atTop
      (𝓝 (Real.log (ZA (G := G) (n := n) β M).re)) :=
    fun M hM => (hS M hM).log (ZA_re_pos (G := G) (n := n) β hβ hM).ne'
  have hpN : Tendsto (fun j => (S j).p N) atTop (𝓝 (DA (G := G) (n := n) β N)) :=
    ((hl N hN).const_mul 2).sub (hl (2 * N) (by omega))
  have hp2N : Tendsto (fun j => (S j).p (2 * N)) atTop (𝓝 (DA (G := G) (n := n) β (2 * N))) :=
    ((hl (2 * N) (by omega)).const_mul 2).sub (hl (2 * (2 * N)) (by omega))
  have hev := hpN.eventually (gt_mem_nhds (show DA (G := G) (n := n) β N < 1 / 3 by linarith))
  refine le_of_tendsto_of_tendsto hp2N ((hpN.pow 2).const_mul 4) ?_
  filter_upwards [hev] with j hj
  exact Spectrum'.p_double_le_third (S j) N hj.le

/-- **The A₁g defect at the doubled periods is doubly exponentially small**:
`DA(N) ≤ 1/4 → DA(2ᵏN) ≤ (4 DA(N))^{2ᵏ}/4`. -/
theorem DA_pow_two_le (β : ℝ) (hβ : 0 ≤ β) {N : ℕ} (hN : 0 < N) (h : DA (G := G) (n := n) β N ≤ 1 / 4)
    (k : ℕ) : DA (G := G) (n := n) β (2 ^ k * N) ≤ (4 * DA (G := G) (n := n) β N) ^ (2 ^ k) / 4 := by
  have h0 := DA_nonneg (G := G) (n := n) β hβ hN
  induction k with
  | zero => simp only [pow_zero, one_mul, pow_one]; linarith
  | succ k ih =>
    have hk : 0 < 2 ^ k * N := by positivity
    have hq : (4 * DA (G := G) (n := n) β N) ^ (2 ^ k) ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
    have hsmall : DA (G := G) (n := n) β (2 ^ k * N) ≤ 1 / 4 := by linarith
    have hd := DA_double_le (G := G) (n := n) β hβ hk hsmall
    have h0k := DA_nonneg (G := G) (n := n) β hβ hk
    have hsq := pow_le_pow_left₀ h0k ih 2
    rw [show 2 ^ (k + 1) * N = 2 * (2 ^ k * N) by ring, pow_succ, pow_mul]
    calc DA (G := G) (n := n) β (2 * (2 ^ k * N)) ≤ 4 * DA (G := G) (n := n) β (2 ^ k * N) ^ 2 := hd
      _ ≤ 4 * ((4 * DA (G := G) (n := n) β N) ^ (2 ^ k) / 4) ^ 2 := by linarith
      _ = ((4 * DA (G := G) (n := n) β N) ^ (2 ^ k)) ^ 2 / 4 := by ring

/-- **The rate per time step from one period**: for `0 < DA(N) ≤ 1/4`, `DA(2ᵏN) ≤ e^{−(2ᵏN)·r}/4` with
`r = log(1/(4 DA(N)))/N`. A rate per lattice step at one lattice, measured from the one period `N`. -/
theorem DA_pow_two_le_exp (β : ℝ) (hβ : 0 ≤ β) {N : ℕ} (hN : 0 < N) (hpos : 0 < DA (G := G) (n := n) β N)
    (h : DA (G := G) (n := n) β N ≤ 1 / 4) (k : ℕ) :
    DA (G := G) (n := n) β (2 ^ k * N)
      ≤ Real.exp (-(((2 ^ k * N : ℕ) : ℝ) * (Real.log (1 / (4 * DA (G := G) (n := n) β N)) / N))) / 4 := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have e : -(((2 ^ k * N : ℕ) : ℝ) * (Real.log (1 / (4 * DA (G := G) (n := n) β N)) / N))
      = ((2 ^ k : ℕ) : ℝ) * Real.log (4 * DA (G := G) (n := n) β N) := by
    rw [one_div, Real.log_inv]
    push_cast
    field_simp
  rw [e, Real.exp_nat_mul, Real.exp_log (by positivity)]
  exact DA_pow_two_le (G := G) (n := n) β hβ hN h k

/-! ## Against the full defect -/

/-- **The A₁g defect against the full time defect**: `e^{DA(N)} ≤ e^{2D} − e^{D} + 1`,
`D = SliceDoubling.defect timeAxis β N`. -/
theorem exp_DA_le (β : ℝ) (hβ : 0 ≤ β) {N : ℕ} (hN : 0 < N) :
    Real.exp (DA (G := G) (n := n) β N)
      ≤ Real.exp (2 * SliceDoubling.defect (G := G) (n := n) timeAxis β N)
        - Real.exp (SliceDoubling.defect (G := G) (n := n) timeAxis β N) + 1 := by
  obtain ⟨h1, -, -, h4, -⟩ := ZA_facts (G := G) (n := n) β hβ hN
  rw [exp_DA β hβ hN]
  set A1 := (ZA (G := G) (n := n) β N).re
  set A2 := (ZA (G := G) (n := n) β (2 * N)).re
  set Z1 := (periodZ (G := G) (n := n) timeAxis β N).re
  set Z2 := (periodZ (G := G) (n := n) timeAxis β (2 * N)).re
  have hA2 : 0 < A2 := ZA_re_pos (G := G) (n := n) β hβ (show 0 < 2 * N by omega)
  have hZ1 : 0 < Z1 := SliceDoubling.periodZ_pos (G := G) (n := n) YM.timeAxis β hβ hN
  have hZ2 : 0 < Z2 := SliceDoubling.periodZ_pos (G := G) (n := n) YM.timeAxis β hβ (show 0 < 2 * N by omega)
  have he : Real.exp (SliceDoubling.defect (G := G) (n := n) timeAxis β N) = Z1 ^ 2 / Z2 := by
    unfold SliceDoubling.defect
    rw [Real.exp_sub, ← Real.log_rpow hZ1, Real.exp_log (by positivity), Real.exp_log hZ2]
    norm_num
  have he2 : Real.exp (2 * SliceDoubling.defect (G := G) (n := n) timeAxis β N) = (Z1 ^ 2 / Z2) ^ 2 := by
    rw [show 2 * SliceDoubling.defect (G := G) (n := n) timeAxis β N
      = ((2 : ℕ) : ℝ) * SliceDoubling.defect (G := G) (n := n) timeAxis β N by norm_num, Real.exp_nat_mul, he]
  rw [he, he2]
  have hA0 : 0 ≤ A1 ^ 2 - A2 := by
    have := ZA_re_double_le (G := G) (n := n) β hβ hN; linarith
  have hd0 : 0 ≤ Z1 ^ 2 - Z2 := hA0.trans h1
  have hlow : Z2 ^ 2 / Z1 ^ 2 ≤ A2 := by
    have hq : (Z2 ^ 2 / Z1 ^ 2) ^ 2 ≤ A2 ^ 2 := by
      rw [div_pow, div_le_iff₀ (by positivity)]
      calc (Z2 ^ 2) ^ 2 = Z2 ^ 4 := by ring
        _ ≤ A2 ^ 2 * Z1 ^ 4 := h4
        _ = A2 ^ 2 * (Z1 ^ 2) ^ 2 := by ring
    exact (pow_le_pow_iff_left₀ (by positivity) hA2.le two_ne_zero).mp hq
  have key : (A1 ^ 2 - A2) / A2 ≤ (Z1 ^ 2 / Z2) ^ 2 - Z1 ^ 2 / Z2 := by
    calc (A1 ^ 2 - A2) / A2 ≤ (Z1 ^ 2 - Z2) / A2 := div_le_div_of_nonneg_right h1 hA2.le
      _ ≤ (Z1 ^ 2 - Z2) / (Z2 ^ 2 / Z1 ^ 2) := div_le_div_of_nonneg_left hd0 (by positivity) hlow
      _ = (Z1 ^ 2 / Z2) ^ 2 - Z1 ^ 2 / Z2 := by field_simp
  have e : A1 ^ 2 / A2 = (A1 ^ 2 - A2) / A2 + 1 := by field_simp; ring
  rw [e]
  linarith

/-- **The tick threshold for `DA` is met wherever the full defect is at most `1/8`**: `D(N) ≤ 1/8 → DA(N) ≤ 2 D(N)`. -/
theorem DA_le_two_mul (β : ℝ) (hβ : 0 ≤ β) {N : ℕ} (hN : 0 < N)
    (h : SliceDoubling.defect (G := G) (n := n) timeAxis β N ≤ 1 / 8) :
    DA (G := G) (n := n) β N ≤ 2 * SliceDoubling.defect (G := G) (n := n) timeAxis β N := by
  set D := SliceDoubling.defect (G := G) (n := n) timeAxis β N
  have hD0 : 0 ≤ D := SliceDoubling.defect_nonneg YM.timeAxis β hβ hN
  have hle := exp_DA_le (G := G) (n := n) β hβ hN
  have h2 : Real.exp (2 * D) = Real.exp D * Real.exp D := by rw [← Real.exp_add]; ring_nf
  have hsub := TraceConcentration.exp_sub_one_le D
  have hE : Real.exp (2 * D) ≤ 2 :=
    (Real.exp_le_exp.mpr (show 2 * D ≤ 1 / 2 by linarith)).trans TraceConcentration.exp_half_le_two
  have hpos := Real.exp_pos D
  have hmain : Real.exp (2 * D) - Real.exp D + 1 ≤ 1 + 2 * D := by
    have : (Real.exp D - 1) * Real.exp D ≤ D * Real.exp D * Real.exp D :=
      mul_le_mul_of_nonneg_right hsub hpos.le
    nlinarith
  have h3 : 1 + 2 * D ≤ Real.exp (2 * D) := by linarith [Real.add_one_le_exp (2 * D)]
  exact Real.exp_le_exp.mp (hle.trans (hmain.trans h3))

end tick

end YangMills.CubeSkeleton
