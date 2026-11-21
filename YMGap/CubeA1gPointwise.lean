import YMGap.CubeA1gFull
import YMGap.OpeningSize

/-!
# The A₁g rung at every lattice, with no hypothesis (2026-11-20)

## Where this comes from

`CubeA1gFull.rung_of_defect`: at one lattice, `(e^D − 1) e^{3D} < 2ρᴺ` for the full time defect
`D = SliceDoubling.defect timeAxis β N` gives the inequality of `A1gRungAt` at the period `N`. `OpeningSize` proves,
with no hypothesis beyond `β ≥ 0`, the Doeblin ratio on every quadrature matrix of `heat` (`sample_eigenvalue_le`)
and, passing to the limit, `defect_le_explicit`: `D(N) ≤ 2 e^{2βE} r^{N−1}`, `r = ratioR = 1 − e^{−2β·#links}`,
`E = SliceGap.stepEnergy`. This file puts the two together.

## What is here

* **`rung_pointwise`**: for every `β ≥ 0`, every slice (gauge `G`, side `n`) and every `ρ` with
  `ratioR timeAxis β < ρ < 1`, there is `N₀` such that the inequality of `A1gRungAt` holds at every period `N ≥ N₀`
  (`N > 0`): `(ZA(N)² − ZA(2N)) ZA(N)² < 2ρᴺ ZA(2N)²`.
* **`rung_pointwise_rate`**: for every lattice spacing `A > 0` there are `n > 0` and `N > 0` with the inequality at
  `ρ = rungFactor (n A) = φ^{−nA}`; `n` can be taken to be any number with `n A log φ < −log ratioR`.
* **`rung_at_each_lattice`**: along any family, at every lattice `x` there are `n > 0` and `N > 0` with the inequality
  of `A1gRungAt` at `ρ = φ^{−n a(x)}`.

## What it is

The per-lattice rate is at least `−log ratioR = −log(1 − e^{−2β·#links})` per time step (any `ρ > ratioR` works at
all large periods). So `A1gRungAt C o` asks exactly one thing beyond this file: that a rate `n` can be chosen
**uniformly** along the family, i.e. that the rate in physical units, `n log φ`, stays away from zero. The rate
supplied here does not: `ratioR → 1` as the number of links grows (and as `β` grows), so `−log ratioR / a → 0` along
every family that the construction makes. That is why the family statement is open.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.CubeSkeleton

open Filter YangMills.OpeningSize YangMills.GoldenCubeGap YangMills.BraidTime YangMills.H4Fold
open YM YM.Lattice YM.Slice YangMills.SliceGaussLaw
open scoped Topology goldenRatio

section pointwise

variable {G : YM.Gauge} {n : YM.Lattice.Side}

/-- **The A₁g rung at every lattice, at every large period, for every `ρ` above the Doeblin ratio.** -/
theorem rung_pointwise (β : ℝ) (hβ : 0 ≤ β) {ρ : ℝ} (hρr : ratioR (n := n) timeAxis β < ρ) (hρ1 : ρ < 1) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 0 < N ∧
      ((ZA (G := G) (n := n) β N).re ^ 2 - (ZA (G := G) (n := n) β (2 * N)).re) * (ZA (G := G) (n := n) β N).re ^ 2
        < 2 * ρ ^ N * (ZA (G := G) (n := n) β (2 * N)).re ^ 2 := by
  set r := ratioR (n := n) timeAxis β
  have hr0 : 0 ≤ r := ratioR_nonneg (n := n) timeAxis hβ
  have hρ0 : 0 < ρ := lt_of_le_of_lt hr0 hρr
  set K := 2 * Real.exp (2 * β * SliceGap.stepEnergy timeAxis n)
  have hK : 0 < K := by positivity
  set q := r / ρ
  have hq0 : 0 ≤ q := div_nonneg hr0 hρ0.le
  have hq1 : q < 1 := (div_lt_one hρ0).mpr hρr
  have hlim : Tendsto (fun M : ℕ => K * q ^ M) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul K
  have hev := hlim.eventually (gt_mem_nhds (show (0 : ℝ) < min ρ (1 / 8) by positivity))
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp hev
  refine ⟨M₀ + 1, fun N hN => ⟨by omega, ?_⟩⟩
  have hNpos : 0 < N := by omega
  have hKq : K * q ^ (N - 1) < min ρ (1 / 8) := hM₀ (N - 1) (by omega)
  have hKq1 : K * q ^ (N - 1) < ρ := hKq.trans_le (min_le_left _ _)
  have hKq2 : K * q ^ (N - 1) < 1 / 8 := hKq.trans_le (min_le_right _ _)
  set D := SliceDoubling.defect (G := G) (n := n) timeAxis β N
  have hD := defect_le_explicit (G := G) (n := n) timeAxis β hβ hNpos
  have hD0 : 0 ≤ D := SliceDoubling.defect_nonneg YM.timeAxis β hβ hNpos
  have hrq : r ^ (N - 1) = q ^ (N - 1) * ρ ^ (N - 1) := by
    rw [← mul_pow]; congr 1; simp only [q]; field_simp
  have hρN1 : ρ ^ (N - 1) ≤ 1 := pow_le_one₀ hρ0.le hρ1.le
  have hρpos : 0 < ρ ^ (N - 1) := pow_pos hρ0 _
  have hqN : 0 ≤ q ^ (N - 1) := pow_nonneg hq0 _
  -- `D ≤ K q^{N−1} ρ^{N−1}`
  have hDle : D ≤ K * q ^ (N - 1) * ρ ^ (N - 1) := by
    have : D ≤ K * r ^ (N - 1) := hD
    rw [hrq] at this; linarith
  have hDsmall : D ≤ 1 / 8 := by
    have : K * q ^ (N - 1) * ρ ^ (N - 1) ≤ K * q ^ (N - 1) :=
      mul_le_of_le_one_right (by positivity) hρN1
    linarith
  -- `(e^D − 1) e^{3D} ≤ 2D`
  have hsub := TraceConcentration.exp_sub_one_le D
  have h4 : Real.exp (3 * D) * Real.exp D ≤ 2 := by
    rw [← Real.exp_add]
    exact (Real.exp_le_exp.mpr (by linarith)).trans TraceConcentration.exp_half_le_two
  have hlhs : (Real.exp D - 1) * Real.exp (3 * D) ≤ 2 * D := by
    have h0 : 0 ≤ Real.exp (3 * D) := (Real.exp_pos _).le
    calc (Real.exp D - 1) * Real.exp (3 * D) ≤ D * Real.exp D * Real.exp (3 * D) :=
          mul_le_mul_of_nonneg_right hsub h0
      _ = D * (Real.exp (3 * D) * Real.exp D) := by ring
      _ ≤ D * 2 := mul_le_mul_of_nonneg_left h4 hD0
      _ = 2 * D := by ring
  -- `2D < 2ρᴺ`
  have hfin : 2 * D < 2 * ρ ^ N := by
    have e : ρ ^ N = ρ * ρ ^ (N - 1) := by
      rw [← pow_succ']; congr 1; omega
    have : K * q ^ (N - 1) * ρ ^ (N - 1) < ρ * ρ ^ (N - 1) := mul_lt_mul_of_pos_right hKq1 hρpos
    rw [e]; linarith
  exact rung_of_defect β hβ hNpos hρ0.le (lt_of_le_of_lt hlhs hfin)

/-- **At every lattice spacing the rung holds at some rate**: for `A > 0` there are `n > 0` and `N > 0` with the
inequality of `A1gRungAt` at `ρ = rungFactor (n A)`. -/
theorem rung_pointwise_rate (β : ℝ) (hβ : 0 ≤ β) {A : ℝ} (hA : 0 < A) :
    ∃ k : ℝ, 0 < k ∧ ∃ N : ℕ, 0 < N ∧
      ((ZA (G := G) (n := n) β N).re ^ 2 - (ZA (G := G) (n := n) β (2 * N)).re) * (ZA (G := G) (n := n) β N).re ^ 2
        < 2 * rungFactor (k * A) ^ N * (ZA (G := G) (n := n) β (2 * N)).re ^ 2 := by
  set r := ratioR (n := n) timeAxis β
  have hr0 : 0 ≤ r := ratioR_nonneg (n := n) timeAxis hβ
  have hr1 : r < 1 := ratioR_lt_one (n := n) timeAxis β
  set ρ := (1 + r) / 2
  have hρr : r < ρ := by simp only [ρ]; linarith
  have hρ1 : ρ < 1 := by simp only [ρ]; linarith
  have hρ0 : 0 < ρ := by simp only [ρ]; linarith
  have hL := log_φ_pos
  have hlog : Real.log ρ < 0 := Real.log_neg hρ0 hρ1
  refine ⟨-Real.log ρ / (A * Real.log φ), div_pos (by linarith) (by positivity), ?_⟩
  have hfac : rungFactor (-Real.log ρ / (A * Real.log φ) * A) = ρ := by
    unfold rungFactor
    rw [show -(-Real.log ρ / (A * Real.log φ) * A * Real.log φ) = Real.log ρ by field_simp, Real.exp_log hρ0]
  rw [hfac]
  obtain ⟨N₀, h⟩ := rung_pointwise (G := G) (n := n) β hβ hρr hρ1
  exact ⟨N₀ + 1, (h (N₀ + 1) (by omega)).1, (h (N₀ + 1) (by omega)).2⟩

end pointwise

open YangMills.TimeDefectRoute in
/-- **Along any family, the A₁g rung holds at every lattice with a rate of that lattice**: what `A1gRungAt C o` adds
is that one rate `n` serves all large lattices. -/
theorem rung_at_each_lattice {g : GaugeGroup} (C : YM.Family g.core) (hm : C.Makes) (x : ℕ × ℕ) :
    ∃ k : ℝ, 0 < k ∧ ∃ N : ℕ, 0 < N ∧
      ((ZA (G := g.core) (n := C.side x.1 x.2) (C.beta x.1 x.2) N).re ^ 2
          - (ZA (G := g.core) (n := C.side x.1 x.2) (C.beta x.1 x.2) (2 * N)).re)
        * (ZA (G := g.core) (n := C.side x.1 x.2) (C.beta x.1 x.2) N).re ^ 2
        < 2 * rungFactor (k * C.S.a x.1) ^ N
          * (ZA (G := g.core) (n := C.side x.1 x.2) (C.beta x.1 x.2) (2 * N)).re ^ 2 :=
  rung_pointwise_rate _ (beta_nonneg hm x.1 x.2) (C.S.a_pos x.1)

end YangMills.CubeSkeleton
