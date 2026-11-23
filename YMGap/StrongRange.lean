import YMGap.StrongThermal

/-!
# The strong end, widened: the defects decay up to `β = log(64/63)/4 ≈ 3.9·10⁻³` (2026-11-22)

Tom, 2026-11-22: "continue the proof tell me what you need", then "Widen the strong end".

## Where it stands

`StrongDefect.abs_doublingDefect_le` bounds the doubling defect `D(n) = log Z(n) − log Z(2n)/16` on every torus of
side `n ≥ 2`, every gauge group, every `β ≥ 0`, by `48 (22/21)^{384} β n⁴ λ^{⌊(n−2)/2⌋ − 1}` with
`λ = 63 (e^{4β} − 1)`. Its corollary `doublingDefect_le_exp` and everything built on it (`StrongThermal`: the time
defect, the purity of the thermal state, the spin, the vortex deficit; `StrongDefect.stiffDecorrelationAt_of_above`:
P3 open only above the range) asks `λ ≤ e^{−4}` (`SmallCoupling`), only so that the rate is exactly `e^{−n}`. That
range is `β ≤ e^{−4}/252 ≈ 7.3·10⁻⁵` (`smallCoupling_le`). The bound itself decays as soon as `λ < 1`.

## What is here

* `RangeAt s β`: `λ ≤ e^{−2s}`; `SmallCoupling` is `RangeAt 2` (`smallCoupling_iff`).
* **`doublingDefect_le_rate`**: on `RangeAt s β`, `s > 0`, `|D(n)| ≤ K(s) e^{−s n/2}` for every `n ≥ 2`, with
  `K(s) = 18432 (22/21)^{384} e^{5s}/s⁴` (`rateConst`).
* `lt_edge_iff`: `λ < 1 ↔ β < log(64/63)/4`; `rangeAt_of_lt`: below the edge some `s > 0` has `RangeAt s β`.
* **`doublingDefect_decays`**: for `0 ≤ β < log(64/63)/4`, `|D(n)| ≤ K e^{−r n}` with `r > 0`, every gauge group,
  every `n ≥ 2`. `le_edge_of_le`: the edge is above `1/256 ≈ 3.9·10⁻³`; **`fifty_times_wider`**: more than fifty times
  the old range.
* **`timeDefect_le_rate`**, **`timeDefect_decays`**: the time defect at the torus's own period,
  `P(n) = 2 log Z(n) − log Z(n; 2n)`, the Rényi-2 entropy of the thermal state, decays at the same rate on the same
  range (`P ≤ 2 D`, `StrongThermal.timeDefect_le_two_doublingDefect`).
* `vortexDeficit_le_rate`: the mean vortex deficit, likewise.
* **`stiffDecorrelationAt_of_aboveRange`**: P3 (`StiffDecorrelationAt`) follows from the decay at the couplings outside
  `RangeAt s`, for any `s > 0` and `Y ≥ max 1 (1/s)`: P3 is open only above `RangeAt s`, whose edge tends to
  `log(64/63)/4` as `s → 0`.

## What it does not do

It does not change the method: the cluster induction of `ClusterBound` with `κ = 21` plaquettes meeting a plaquette.
Its best constant is `21 (22/21)^{21} ≈ 55.8` in place of `63`, which would move the edge by twelve percent, to
`≈ 4.4·10⁻³`; past that, a different expansion. The crossover of SU(2) at time extent 4 is at `β ≈ 2.3`
(`scratch_crossover/RESULTS.md`) and their family's couplings are above `6.5·10⁵`: the gap between the proved strong
end and the crossover is still nearly three orders of magnitude.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.StrongRange

open MeasureTheory
open YM YM.Lattice YM.Wilson YM.Slice YangMills.SliceGaussLaw
open YangMills.StrongDefect YangMills.StiffnessDoor YangMills.StrongThermal

variable {g : GaugeGroup}

/-! ## The range at a rate -/

/-- **The strong range at the rate parameter `s`**: `63 (e^{4β} − 1) ≤ e^{−2s}`. -/
def RangeAt (s β : ℝ) : Prop := 63 * (Real.exp (4 * β) - 1) ≤ Real.exp (-(2 * s))

/-- The range of `StrongDefect` is the one at `s = 2`. -/
theorem smallCoupling_iff (β : ℝ) : SmallCoupling β ↔ RangeAt 2 β := by
  unfold SmallCoupling RangeAt
  norm_num

/-- The old range: `β ≤ e^{−4}/252 ≈ 7.3·10⁻⁵`. -/
theorem smallCoupling_le {β : ℝ} (h : SmallCoupling β) : β ≤ Real.exp (-4) / 252 := by
  unfold SmallCoupling at h
  have := Real.add_one_le_exp (4 * β)
  linarith

/-- The constant of the rate `s`. -/
def rateConst (s : ℝ) : ℝ := 18432 * (1 + 1 / 21 : ℝ) ^ 384 * Real.exp (5 * s) / s ^ 4

lemma rateConst_pos {s : ℝ} (hs : 0 < s) : 0 < rateConst s := by
  unfold rateConst
  positivity

/-- `x⁴ ≤ 384 s⁻⁴ e^{s x/2}`. -/
lemma pow_four_le {s : ℝ} (hs : 0 < s) {x : ℝ} (hx : 0 ≤ x) :
    x ^ 4 ≤ 384 / s ^ 4 * Real.exp (s * x / 2) := by
  have h := Real.pow_div_factorial_le_exp (s * x / 2) (by positivity) 4
  have h24 : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [h24] at h
  have hs4 : 0 < s ^ 4 := by positivity
  have key : s ^ 4 * x ^ 4 ≤ 384 * Real.exp (s * x / 2) := by
    have e1 : (s * x / 2) ^ 4 = s ^ 4 * x ^ 4 / 16 := by ring
    rw [e1, div_div, div_le_iff₀ (by norm_num)] at h
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hs4]
  linarith

/-- **The doubling defect at the rate `s`**: on `RangeAt s β`, `|D(n)| ≤ K(s) e^{−s n/2}` for every `n ≥ 2`. -/
theorem doublingDefect_le_rate (n : ℕ+) (hn : 2 ≤ n.val) {β s : ℝ} (hβ : 0 ≤ β) (hs : 0 < s)
    (hr : RangeAt s β) :
    |doublingDefect g n β| ≤ rateConst s * Real.exp (-(s * n.val / 2)) := by
  set k := (n.val - 2) / 2 - 1 with hk
  have hl0 : 0 ≤ 63 * (Real.exp (4 * β) - 1) := by
    have := Real.one_le_exp (by positivity : (0 : ℝ) ≤ 4 * β)
    linarith
  have hβ1 : β ≤ 1 := by
    have h1 := Real.add_one_le_exp (4 * β)
    have h2 : Real.exp (-(2 * s)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    unfold RangeAt at hr
    linarith
  have hkn : (n.val : ℝ) - 5 ≤ 2 * k := by
    have h1 : n.val ≤ 2 * k + 5 := by omega
    have h2 : (n.val : ℝ) ≤ 2 * k + 5 := by exact_mod_cast h1
    linarith
  have hpowk : (63 * (Real.exp (4 * β) - 1)) ^ k ≤ Real.exp (-(s * ((n.val : ℝ) - 5))) := by
    refine (pow_le_pow_left₀ hl0 hr k).trans ?_
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hkn hs.le])
  have hn4 := pow_four_le hs (Nat.cast_nonneg (n.val) : (0 : ℝ) ≤ n.val)
  have hE : Real.exp (s * n.val / 2) * Real.exp (-(s * ((n.val : ℝ) - 5)))
      = Real.exp (5 * s) * Real.exp (-(s * n.val / 2)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hA : 48 * (1 + 1 / 21 : ℝ) ^ 384 * β ≤ 48 * (1 + 1 / 21 : ℝ) ^ 384 * 1 :=
    mul_le_mul_of_nonneg_left hβ1 (by positivity)
  have hB : 48 * (1 + 1 / 21 : ℝ) ^ 384 * β * (n.val : ℝ) ^ 4
      ≤ 48 * (1 + 1 / 21 : ℝ) ^ 384 * 1 * (384 / s ^ 4 * Real.exp (s * n.val / 2)) :=
    mul_le_mul hA hn4 (by positivity) (by positivity)
  calc |doublingDefect g n β|
      ≤ 48 * (1 + 1 / 21 : ℝ) ^ 384 * β * (n.val : ℝ) ^ 4 * (63 * (Real.exp (4 * β) - 1)) ^ k :=
        abs_doublingDefect_le n hn hβ
    _ ≤ 48 * (1 + 1 / 21 : ℝ) ^ 384 * 1 * (384 / s ^ 4 * Real.exp (s * n.val / 2))
          * Real.exp (-(s * ((n.val : ℝ) - 5))) :=
        mul_le_mul hB hpowk (pow_nonneg hl0 k) (by positivity)
    _ = 48 * (1 + 1 / 21 : ℝ) ^ 384 * (384 / s ^ 4)
          * (Real.exp (s * n.val / 2) * Real.exp (-(s * ((n.val : ℝ) - 5)))) := by ring
    _ = rateConst s * Real.exp (-(s * n.val / 2)) := by
        rw [hE]
        unfold rateConst
        ring

/-! ## The edge -/

/-- **The edge**: `63 (e^{4β} − 1) < 1` exactly when `β < log(64/63)/4`. -/
theorem lt_edge_iff (β : ℝ) : 63 * (Real.exp (4 * β) - 1) < 1 ↔ β < Real.log (64 / 63) / 4 := by
  rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 4), mul_comm β 4, Real.lt_log_iff_exp_lt (by norm_num)]
  constructor <;> intro h <;> linarith

/-- The edge is above `1/256`. -/
theorem le_edge_of_le {β : ℝ} (h : β ≤ 1 / 256) : 63 * (Real.exp (4 * β) - 1) < 1 := by
  have h1 : Real.exp (4 * β) ≤ Real.exp (1 / 64) := Real.exp_le_exp.mpr (by linarith)
  have h2 : Real.exp (1 / 64) < 64 / 63 := by
    have h3 := Real.add_one_lt_exp (by norm_num : (-(1 / 64 : ℝ)) ≠ 0)
    have h4 : Real.exp (1 / 64) * Real.exp (-(1 / 64)) = 1 := by
      rw [← Real.exp_add]
      norm_num
    nlinarith [Real.exp_pos (1 / 64 : ℝ), Real.exp_pos (-(1 / 64 : ℝ))]
  linarith

/-- **Below the edge every coupling has a rate.** -/
theorem rangeAt_of_lt {β : ℝ} (hβ : 0 ≤ β) (h : 63 * (Real.exp (4 * β) - 1) < 1) :
    ∃ s : ℝ, 0 < s ∧ RangeAt s β := by
  have hl0 : 0 ≤ 63 * (Real.exp (4 * β) - 1) := by
    have := Real.one_le_exp (by positivity : (0 : ℝ) ≤ 4 * β)
    linarith
  refine ⟨Real.log (2 / (1 + 63 * (Real.exp (4 * β) - 1))) / 2, ?_, ?_⟩
  · refine div_pos (Real.log_pos ?_) two_pos
    rw [lt_div_iff₀ (by linarith)]
    linarith
  · unfold RangeAt
    have e : -(2 * (Real.log (2 / (1 + 63 * (Real.exp (4 * β) - 1))) / 2))
        = Real.log ((1 + 63 * (Real.exp (4 * β) - 1)) / 2) := by
      rw [show 2 * (Real.log (2 / (1 + 63 * (Real.exp (4 * β) - 1))) / 2)
          = Real.log (2 / (1 + 63 * (Real.exp (4 * β) - 1))) by ring, ← Real.log_inv, inv_div]
    rw [e, Real.exp_log (by linarith)]
    linarith

/-- **The doubling defect decays below the edge**: for `0 ≤ β < log(64/63)/4 ≈ 3.9·10⁻³`, every gauge group,
`|D(n)| ≤ K e^{−r n}` with `r > 0` on every torus of side `n ≥ 2`. -/
theorem doublingDefect_decays {β : ℝ} (hβ : 0 ≤ β) (h : β < Real.log (64 / 63) / 4) :
    ∃ K r : ℝ, 0 < K ∧ 0 < r ∧
      ∀ n : ℕ+, 2 ≤ n.val → |doublingDefect g n β| ≤ K * Real.exp (-(r * n.val)) := by
  obtain ⟨s, hs, hr⟩ := rangeAt_of_lt hβ ((lt_edge_iff β).mpr h)
  refine ⟨rateConst s, s / 2, rateConst_pos hs, by positivity, fun n hn => ?_⟩
  have e : -(s / 2 * n.val) = -(s * n.val / 2) := by ring
  rw [e]
  exact doublingDefect_le_rate n hn hβ hs hr

/-- **More than fifty times the old range**: `50 · e^{−4}/252 < 1/256`. -/
theorem fifty_times_wider : 50 * (Real.exp (-4) / 252) < 1 / 256 := by
  have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have h4 : Real.exp 4 = Real.exp 1 ^ 4 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hpow : (2.7182818283 : ℝ) ^ 4 < Real.exp 1 ^ 4 := by gcongr
  have h54 : (54 : ℝ) < Real.exp 4 := by
    rw [h4]
    have : (54 : ℝ) < (2.7182818283 : ℝ) ^ 4 := by norm_num
    linarith
  have hinv : (Real.exp 4)⁻¹ < 1 / 54 := by
    rw [inv_lt_comm₀ (Real.exp_pos 4) (by norm_num)]
    norm_num
    linarith
  rw [Real.exp_neg]
  linarith

/-! ## The thermal defect and the vortex deficit -/

/-- **The time defect at the rate `s`**: on `RangeAt s β`, `P(n) ≤ 2 K(s) e^{−s n/2}`. -/
theorem timeDefect_le_rate (n : Side) (hn : 2 ≤ n.val) {β s : ℝ} (hβ : 0 ≤ β) (hs : 0 < s)
    (hr : RangeAt s β) :
    SliceDoubling.defect (G := g.core) (n := n) YM.timeAxis β (n : ℕ)
      ≤ 2 * rateConst s * Real.exp (-(s * n.val / 2)) := by
  have h1 := timeDefect_le_two_doublingDefect (g := g) n hβ
  have h2 := doublingDefect_le_rate (g := g) n hn hβ hs hr
  have h3 := (le_abs_self _).trans h2
  linarith

/-- **The time defect decays below the edge**: for `0 ≤ β < log(64/63)/4`, every gauge group, the thermal state at
the torus's own period is pure up to `K e^{−r n}`. -/
theorem timeDefect_decays {β : ℝ} (hβ : 0 ≤ β) (h : β < Real.log (64 / 63) / 4) :
    ∃ K r : ℝ, 0 < K ∧ 0 < r ∧ ∀ n : Side, 2 ≤ n.val →
      SliceDoubling.defect (G := g.core) (n := n) YM.timeAxis β (n : ℕ) ≤ K * Real.exp (-(r * n.val)) := by
  obtain ⟨s, hs, hr⟩ := rangeAt_of_lt hβ ((lt_edge_iff β).mpr h)
  refine ⟨2 * rateConst s, s / 2, by have := rateConst_pos hs; positivity, by positivity, fun n hn => ?_⟩
  have e : -(s / 2 * n.val) = -(s * n.val / 2) := by ring
  rw [e]
  exact timeDefect_le_rate n hn hβ hs hr

/-- **The vortex deficit at the rate `s`**: every centre twist through every sheet, `Φ(n) ≤ 2 K(s) e^{−s n/2}`. -/
theorem vortexDeficit_le_rate {q : ℕ} [NeZero q] (n : Side) (hn : 2 ≤ n.val) {β s : ℝ} (hβ : 0 ≤ β)
    (hs : 0 < s) (hr : RangeAt s β) {z : g.core.El} (hz : ∀ h, z * h = h * z) (hzq : z ^ q = 1)
    (i : Flat YM.timeAxis) (sh : Per n) :
    TomboulisYaffe.vortexDeficit (q := q) (G := g.core) (n := n) YM.timeAxis β z i sh
      ≤ 2 * rateConst s * Real.exp (-(s * n.val / 2)) := by
  have h1 := FluxCost.vortexDeficit_le (q := q) g n hβ hz hzq i sh
  have h2 := doublingDefect_le_rate (g := g) n hn hβ hs hr
  have h3 := (le_abs_self _).trans h2
  linarith

/-! ## P3 -/

/-- **P3 is open only above `RangeAt s`.** For `s > 0` and `Y ≥ max 1 (1/s)`: if cells of side `m` with stiffness `θ`
give the decay of the doubling defect at every coupling outside `RangeAt s`, then `StiffDecorrelationAt` holds at
every coupling, with the constant `max K (rateConst s)`. As `s → 0` the edge of `RangeAt s` tends to `log(64/63)/4`. -/
theorem stiffDecorrelationAt_of_aboveRange {θ Y K s : ℝ} (hs : 0 < s) (hY : 1 ≤ Y) (hYs : 1 / s ≤ Y)
    (h : ∀ β : ℝ, 0 ≤ β → ¬ RangeAt s β → ∀ m : ℕ, 2 ≤ m → StiffnessIteration.StiffAt g β m θ →
      ∀ n : YM.Lattice.Side, Y * m ≤ ((n : ℕ) : ℝ) →
        doublingDefect g n β ≤ K * Real.exp (-(((n : ℕ) : ℝ) / (Y * m)))) :
    StiffnessIteration.StiffDecorrelationAt g (fun _ => θ) (fun _ => Y) (max K (rateConst s)) := by
  intro β hβ m hm hst n hn
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ Y * m := by nlinarith
  have hYm : 0 < Y * m := by linarith
  have hE0 : 0 ≤ Real.exp (-(((n : ℕ) : ℝ) / (Y * m))) := (Real.exp_pos _).le
  by_cases hr : RangeAt s β
  · have hn2 : 2 ≤ (n : ℕ) := by
      have : (2 : ℝ) ≤ ((n : ℕ) : ℝ) := by nlinarith
      exact_mod_cast this
    have hD := doublingDefect_le_rate (g := g) n hn2 hβ hs hr
    have hsY : 1 ≤ s * Y := by
      rw [div_le_iff₀ hs] at hYs
      linarith
    have hfac : 1 ≤ s * Y * m / 2 := by
      have : 2 ≤ s * Y * m := by nlinarith
      linarith
    have hexp : Real.exp (-(s * ((n : ℕ) : ℝ) / 2)) ≤ Real.exp (-(((n : ℕ) : ℝ) / (Y * m))) := by
      refine Real.exp_le_exp.mpr (neg_le_neg ?_)
      rw [div_le_iff₀ hYm]
      have hn0 : (0 : ℝ) ≤ ((n : ℕ) : ℝ) := Nat.cast_nonneg _
      calc ((n : ℕ) : ℝ) = ((n : ℕ) : ℝ) * 1 := (mul_one _).symm
        _ ≤ ((n : ℕ) : ℝ) * (s * Y * m / 2) := mul_le_mul_of_nonneg_left hfac hn0
        _ = s * ((n : ℕ) : ℝ) / 2 * (Y * m) := by ring
    calc doublingDefect g n β ≤ |doublingDefect g n β| := le_abs_self _
      _ ≤ rateConst s * Real.exp (-(s * ((n : ℕ) : ℝ) / 2)) := hD
      _ ≤ rateConst s * Real.exp (-(((n : ℕ) : ℝ) / (Y * m))) :=
          mul_le_mul_of_nonneg_left hexp (rateConst_pos hs).le
      _ ≤ max K (rateConst s) * Real.exp (-(((n : ℕ) : ℝ) / (Y * m))) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hE0
  · exact (h β hβ hr m hm hst n hn).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hE0)

end YangMills.StrongRange
