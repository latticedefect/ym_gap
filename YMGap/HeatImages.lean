import YMGap.HeatJacobi

/-!
# The images are positive: `ImagePos 1` (2026-11-24)

Tom, 2026-11-23: "please in order". The first open item of the `SO(3) × ℤ/2` line, step two: the positivity half of
`HeatJacobi.ImagePos`, which gives `HeatSlope.HeatMeasureFacts.pos` (`HeatJacobi.heat_pos_of_image`).

## The statement

`H_ε(θ) = Σ_{k∈ℤ} (θ + 2πk) e^{−4πk(θ+πk)/ε}` is positive on `(0, π)` for `ε ∈ (0, 1]` (**`imgSum_pos`**). So
`ImagePos 1` holds (**`imagePos_one`**), and the SU(2) heat kernel is positive on `(0, π)` at every `c ∈ (0, 1]`, at `c`
and `c/4` (**`heat_pos`**). **`jointExistenceWithGapAt₂_of_imageSlope`**: for `c_s ≤ 1` the terminal at `SO(3) × ℤ/2`
needs `ImageSlope`, not `ImagePos`. Standard axioms (checked 2026-11-24).

## The proof, two regimes

* The terms are `e^{θ²/ε} F(θ + 2πk)` with `F(x) = x e^{−x²/ε}` (`imgTerm_eq`). `F` falls past `√(ε/2)`
  (`gF_lt`: `y/x < 1 + (y² − x²)/ε ≤ e^{(y² − x²)/ε}` when `2x² ≥ ε`). The terms are summable: below
  `(π + 2πk) r^k` and `2π(m + 1) r^m`, `r = e^{−4π²/ε}` (`summable_pos`, `summable_neg`).
* **Far from `0`, `2θ² ≥ ε`** (`imgSum_pos_far`): pair the image `k ≥ 0` with `−k − 1`, its mirror about `π`. Each pair
  is `e^{θ²/ε}(F(θ + 2πk) − F(2π(k+1) − θ))`, positive since `F` falls (`pair_pos`).
* **Near `0`, `θ ≤ π/2`** (`imgSum_pos_near`): pair `k` with `−k`. With `A = e^{−4π²k²/ε}`, `v = 4πkθ/ε`, the pair is
  `A(θ(e^{−v} + e^{v}) − 2πk(e^{v} − e^{−v})) ≥ −(16π²k²θ/ε) e^{−4π²k²/ε + v} ≥ −16 θ s^k`, `s = e^{−π²/ε}`
  (`pair_ge`). So `H_ε(θ) ≥ θ(1 − 16s/(1 − s))`, and `s ≤ e^{−9} < 1/17` for `ε ≤ 1`.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.HeatImages

open Real Set YangMills.HeatJacobi

/-- The image `k`: `(θ + 2πk) e^{−4πk(θ+πk)/ε}`. -/
def imgTerm (ε θ : ℝ) (k : ℤ) : ℝ := (θ + 2 * π * k) * Real.exp (-(4 * π * k * (θ + π * k) / ε))

lemma imgSum_eq_tsum (ε θ : ℝ) : imgSum ε θ = ∑' k : ℤ, imgTerm ε θ k := rfl

/-- `F_ε(x) = x e^{−x²/ε}`. -/
def gF (ε x : ℝ) : ℝ := x * Real.exp (-(x ^ 2 / ε))

lemma gF_neg (ε x : ℝ) : gF ε (-x) = -gF ε x := by
  unfold gF
  rw [neg_sq]
  ring

lemma imgTerm_eq {ε : ℝ} (hε : ε ≠ 0) (θ : ℝ) (k : ℤ) :
    imgTerm ε θ k = Real.exp (θ ^ 2 / ε) * gF ε (θ + 2 * π * k) := by
  unfold imgTerm gF
  have e : -(4 * π * k * (θ + π * k) / ε) = θ ^ 2 / ε + -((θ + 2 * π * k) ^ 2 / ε) := by
    field_simp
    ring
  rw [e, Real.exp_add]
  ring

/-- **`F` falls past `√(ε/2)`.** -/
lemma gF_lt {ε x y : ℝ} (hε : 0 < ε) (hx0 : 0 < x) (hx : ε ≤ 2 * x ^ 2) (hxy : x < y) : gF ε y < gF ε x := by
  unfold gF
  have hkey : ε < x * (y + x) := by nlinarith
  have h2 : y - x < (y ^ 2 - x ^ 2) / ε * x := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ hε]
    nlinarith
  have h1 : y < x * Real.exp ((y ^ 2 - x ^ 2) / ε) := by
    have := Real.add_one_le_exp ((y ^ 2 - x ^ 2) / ε)
    nlinarith
  have e : Real.exp (-(x ^ 2 / ε)) = Real.exp ((y ^ 2 - x ^ 2) / ε) * Real.exp (-(y ^ 2 / ε)) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  rw [e]
  have hE := Real.exp_pos (-(y ^ 2 / ε))
  nlinarith [mul_lt_mul_of_pos_right h1 hE]

/-! ## Summability -/

lemma nat_sq_ge (n : ℕ) : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
  have : n ≤ n * n := Nat.le_mul_self n
  have h : ((n : ℕ) : ℝ) ≤ ((n * n : ℕ) : ℝ) := by exact_mod_cast this
  rw [Nat.cast_mul] at h
  nlinarith

lemma r_pow {ε : ℝ} (n : ℕ) : Real.exp (-(4 * π ^ 2 / ε)) ^ n = Real.exp (-(4 * π ^ 2 * n / ε)) := by
  rw [← Real.exp_nat_mul]
  congr 1
  ring

lemma term_nat_bound {ε θ : ℝ} (hε : 0 < ε) (hθ0 : 0 ≤ θ) (hθ : θ ≤ π) (n : ℕ) :
    0 ≤ imgTerm ε θ n ∧ imgTerm ε θ n ≤ (π + 2 * π * n) * Real.exp (-(4 * π ^ 2 / ε)) ^ n := by
  unfold imgTerm
  push_cast
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hπ := Real.pi_pos
  refine ⟨mul_nonneg (by positivity) (Real.exp_pos _).le, ?_⟩
  rw [r_pow]
  apply mul_le_mul (by linarith) _ (Real.exp_pos _).le (by positivity)
  apply Real.exp_le_exp.mpr
  rw [neg_le_neg_iff, div_le_div_iff_of_pos_right hε]
  have hsq := nat_sq_ge n
  have h1 : 0 ≤ 4 * π * n * θ := by positivity
  have h2 : 4 * π ^ 2 * n ≤ 4 * π ^ 2 * n ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
  have e : 4 * π * n * (θ + π * n) = 4 * π * n * θ + 4 * π ^ 2 * n ^ 2 := by ring
  rw [e]
  linarith

lemma term_neg_bound {ε θ : ℝ} (hε : 0 < ε) (hθ0 : 0 ≤ θ) (hθ : θ ≤ π) (m : ℕ) :
    ‖imgTerm ε θ (-((m : ℤ) + 1))‖ ≤ 2 * π * ((m : ℝ) + 1) * Real.exp (-(4 * π ^ 2 / ε)) ^ m := by
  unfold imgTerm
  push_cast
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hπ := Real.pi_pos
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), r_pow]
  have habs : |θ + 2 * π * -((m : ℝ) + 1)| ≤ 2 * π * ((m : ℝ) + 1) := by
    rw [abs_le]
    constructor <;> nlinarith
  apply mul_le_mul habs _ (Real.exp_pos _).le (by positivity)
  apply Real.exp_le_exp.mpr
  rw [neg_le_neg_iff]
  have hA : π * m ≤ π * ((m : ℝ) + 1) - θ := by linarith
  have hB : 4 * π * ((m : ℝ) + 1) * (π * m) ≤ 4 * π * ((m : ℝ) + 1) * (π * ((m : ℝ) + 1) - θ) :=
    mul_le_mul_of_nonneg_left hA (by positivity)
  have hC : 4 * π * ((m : ℝ) + 1) * (π * m) = 4 * π ^ 2 * m + 4 * π ^ 2 * m ^ 2 := by ring
  have hD : 0 ≤ 4 * π ^ 2 * (m : ℝ) ^ 2 := by positivity
  have key : 4 * π ^ 2 * m ≤ 4 * π * -((m : ℝ) + 1) * (θ + π * -((m : ℝ) + 1)) := by
    have e : 4 * π * -((m : ℝ) + 1) * (θ + π * -((m : ℝ) + 1))
        = 4 * π * ((m : ℝ) + 1) * (π * ((m : ℝ) + 1) - θ) := by ring
    rw [e]
    linarith
  exact div_le_div_of_nonneg_right key hε.le

lemma r_lt_one {ε : ℝ} (hε : 0 < ε) : Real.exp (-(4 * π ^ 2 / ε)) < 1 := by
  rw [← Real.exp_zero]
  have := Real.pi_pos
  have : 0 < 4 * π ^ 2 / ε := by positivity
  exact Real.exp_lt_exp.mpr (by linarith)

lemma summable_bound_nat {ε : ℝ} (hε : 0 < ε) :
    Summable fun n : ℕ => (π + 2 * π * n) * Real.exp (-(4 * π ^ 2 / ε)) ^ n := by
  set r := Real.exp (-(4 * π ^ 2 / ε))
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := r_lt_one hε
  have g := summable_geometric_of_lt_one hr0 hr1
  have p : Summable fun n : ℕ => (n : ℝ) ^ 1 * r ^ n :=
    summable_pow_mul_geometric_of_norm_lt_one 1 (by rw [Real.norm_eq_abs, abs_of_nonneg hr0]; exact hr1)
  have h := (g.mul_left π).add (p.mul_left (2 * π))
  refine h.congr fun n => ?_
  simp only [pow_one]
  ring

lemma summable_bound_neg {ε : ℝ} (hε : 0 < ε) :
    Summable fun m : ℕ => 2 * π * ((m : ℝ) + 1) * Real.exp (-(4 * π ^ 2 / ε)) ^ m := by
  set r := Real.exp (-(4 * π ^ 2 / ε))
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := r_lt_one hε
  have g := summable_geometric_of_lt_one hr0 hr1
  have p : Summable fun n : ℕ => (n : ℝ) ^ 1 * r ^ n :=
    summable_pow_mul_geometric_of_norm_lt_one 1 (by rw [Real.norm_eq_abs, abs_of_nonneg hr0]; exact hr1)
  have h := (p.mul_left (2 * π)).add (g.mul_left (2 * π))
  refine h.congr fun n => ?_
  simp only [pow_one]
  ring

lemma summable_pos {ε θ : ℝ} (hε : 0 < ε) (hθ0 : 0 ≤ θ) (hθ : θ ≤ π) :
    Summable fun n : ℕ => imgTerm ε θ n :=
  Summable.of_nonneg_of_le (fun n => (term_nat_bound hε hθ0 hθ n).1) (fun n => (term_nat_bound hε hθ0 hθ n).2)
    (summable_bound_nat hε)

lemma summable_neg {ε θ : ℝ} (hε : 0 < ε) (hθ0 : 0 ≤ θ) (hθ : θ ≤ π) :
    Summable fun m : ℕ => imgTerm ε θ (-((m : ℤ) + 1)) :=
  Summable.of_norm_bounded (summable_bound_neg hε) (fun m => term_neg_bound hε hθ0 hθ m)

/-! ## Far from `0`: the mirror pairs about `π` -/

lemma pair_pos {ε θ : ℝ} (hε : 0 < ε) (hθ : θ ∈ Ioo 0 π) (hθε : ε ≤ 2 * θ ^ 2) (n : ℕ) :
    0 < imgTerm ε θ n + imgTerm ε θ (-((n : ℤ) + 1)) := by
  rw [imgTerm_eq hε.ne', imgTerm_eq hε.ne']
  push_cast
  have e : θ + 2 * π * -((n : ℝ) + 1) = -(2 * π * ((n : ℝ) + 1) - θ) := by ring
  rw [e, gF_neg]
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hπ := Real.pi_pos
  have hx0 : 0 < θ + 2 * π * n := by nlinarith [hθ.1]
  have h2πn : 0 ≤ 2 * π * n := by positivity
  have hsq : θ ^ 2 ≤ (θ + 2 * π * n) ^ 2 := pow_le_pow_left₀ hθ.1.le (by linarith) 2
  have hx : ε ≤ 2 * (θ + 2 * π * n) ^ 2 := by linarith
  have hxy : θ + 2 * π * n < 2 * π * ((n : ℝ) + 1) - θ := by nlinarith [hθ.2]
  have := gF_lt hε hx0 hx hxy
  have hE := Real.exp_pos (θ ^ 2 / ε)
  nlinarith

/-- **Far from `0` the images are positive**: `2θ² ≥ ε`. -/
theorem imgSum_pos_far {ε θ : ℝ} (hε : 0 < ε) (hθ : θ ∈ Ioo 0 π) (hθε : ε ≤ 2 * θ ^ 2) : 0 < imgSum ε θ := by
  have hs1 := summable_pos hε hθ.1.le hθ.2.le
  have hs2 := summable_neg (θ := θ) hε hθ.1.le hθ.2.le
  rw [imgSum_eq_tsum, tsum_of_nat_of_neg_add_one hs1 hs2, ← hs1.tsum_add hs2]
  exact (hs1.add hs2).tsum_pos (fun n => (pair_pos hε hθ hθε n).le) 0 (pair_pos hε hθ hθε 0)

/-! ## Near `0`: the pairs `k, −k` -/

/-- `s = e^{−π²/ε}`. -/
def sNear (ε : ℝ) : ℝ := Real.exp (-(π ^ 2 / ε))

lemma pair_ge {ε θ : ℝ} (hε : 0 < ε) (hθ0 : 0 < θ) (hθ : θ ≤ π / 2) (m : ℕ) :
    -(16 * θ * sNear ε ^ (m + 1)) ≤ imgTerm ε θ ((m : ℤ) + 1) + imgTerm ε θ (-((m : ℤ) + 1)) := by
  unfold imgTerm sNear
  push_cast
  set K : ℝ := (m : ℝ) + 1 with hK
  have hK1 : 1 ≤ K := by rw [hK]; have := Nat.cast_nonneg (α := ℝ) m; linarith
  have hπ := Real.pi_pos
  set v := 4 * π * K * θ / ε with hv
  have hv0 : 0 ≤ v := by rw [hv]; positivity
  set A := Real.exp (-(4 * π ^ 2 * K ^ 2 / ε)) with hA
  have hA0 : 0 < A := Real.exp_pos _
  have e1 : Real.exp (-(4 * π * K * (θ + π * K) / ε)) = A * Real.exp (-v) := by
    rw [hA, hv, ← Real.exp_add]; congr 1; field_simp; ring
  have e2 : Real.exp (-(4 * π * -K * (θ + π * -K) / ε)) = A * Real.exp v := by
    rw [hA, hv, ← Real.exp_add]; congr 1; field_simp; ring
  rw [e1, e2]
  -- the pair is at least `−2πK A (e^v − e^{−v})`, and `e^v − e^{−v} ≤ 2v e^v`
  have hev := Real.exp_pos v
  have hemv := Real.exp_pos (-v)
  have hsinh : Real.exp v - Real.exp (-v) ≤ 2 * v * Real.exp v := by
    have h := Real.add_one_le_exp (-2 * v)
    have e : Real.exp (-2 * v) * Real.exp v = Real.exp (-v) := by rw [← Real.exp_add]; ring_nf
    nlinarith
  have hpair : -(2 * π * K * A * (2 * v * Real.exp v))
      ≤ (θ + 2 * π * K) * (A * Real.exp (-v)) + (θ + 2 * π * -K) * (A * Real.exp v) := by
    have eq : (θ + 2 * π * K) * (A * Real.exp (-v)) + (θ + 2 * π * -K) * (A * Real.exp v)
        = θ * A * (Real.exp (-v) + Real.exp v) - 2 * π * K * A * (Real.exp v - Real.exp (-v)) := by ring
    rw [eq]
    have h1 : 0 ≤ θ * A * (Real.exp (-v) + Real.exp v) := by positivity
    have h2 : 0 ≤ 2 * π * K * A := by positivity
    have h3 := mul_le_mul_of_nonneg_left hsinh h2
    linarith
  -- `A e^v ≤ e^{−2π²K²/ε}` for `θ ≤ π/2`
  have hAv : A * Real.exp v ≤ Real.exp (-(2 * π ^ 2 * K ^ 2 / ε)) := by
    rw [hA, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    rw [hv]
    have h1 : 4 * π * K * θ ≤ 4 * π * K * (π / 2) := mul_le_mul_of_nonneg_left hθ (by positivity)
    have hKK : K ≤ K ^ 2 := by nlinarith
    have h2 : 2 * π ^ 2 * K ≤ 2 * π ^ 2 * K ^ 2 := mul_le_mul_of_nonneg_left hKK (by positivity)
    have e3 : 4 * π * K * (π / 2) = 2 * π ^ 2 * K := by ring
    have : 4 * π * K * θ ≤ 2 * π ^ 2 * K ^ 2 := by linarith
    have e : -(4 * π ^ 2 * K ^ 2 / ε) + 4 * π * K * θ / ε = (4 * π * K * θ - 4 * π ^ 2 * K ^ 2) / ε := by ring
    rw [e, neg_div' ]
    exact div_le_div_of_nonneg_right (by linarith) hε.le
  -- `(16π²K²/ε) e^{−2π²K²/ε} ≤ 16 e^{−π²K²/ε}`
  set t := π ^ 2 * K ^ 2 / ε with ht
  have ht0 : 0 ≤ t := by rw [ht]; positivity
  have hte : t * Real.exp (-t) ≤ 1 := by
    have h := Real.add_one_le_exp t
    have e : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (-t)]
  have h16 : 16 * π ^ 2 * K ^ 2 / ε * Real.exp (-(2 * π ^ 2 * K ^ 2 / ε)) ≤ 16 * Real.exp (-t) := by
    have e : Real.exp (-(2 * π ^ 2 * K ^ 2 / ε)) = Real.exp (-t) * Real.exp (-t) := by
      rw [← Real.exp_add, ht]; congr 1; ring
    have e2 : 16 * π ^ 2 * K ^ 2 / ε = 16 * t := by rw [ht]; ring
    rw [e, e2]
    nlinarith [Real.exp_pos (-t)]
  -- `e^{−π²K²/ε} ≤ s^{m+1}`
  have hspow : Real.exp (-t) ≤ Real.exp (-(π ^ 2 / ε)) ^ (m + 1) := by
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    push_cast
    rw [← hK, ht]
    have : K ≤ K ^ 2 := by nlinarith
    have e : K * -(π ^ 2 / ε) = -(π ^ 2 * K / ε) := by ring
    rw [e, neg_le_neg_iff]
    exact div_le_div_of_nonneg_right (by nlinarith) hε.le
  -- assemble
  have hvA : 2 * π * K * A * (2 * v * Real.exp v) = θ * (16 * π ^ 2 * K ^ 2 / ε) * (A * Real.exp v) := by
    rw [hv]; ring
  have hfin : 2 * π * K * A * (2 * v * Real.exp v) ≤ 16 * θ * Real.exp (-(π ^ 2 / ε)) ^ (m + 1) := by
    rw [hvA]
    have h0 : 0 ≤ θ * (16 * π ^ 2 * K ^ 2 / ε) := by positivity
    calc θ * (16 * π ^ 2 * K ^ 2 / ε) * (A * Real.exp v)
        ≤ θ * (16 * π ^ 2 * K ^ 2 / ε) * Real.exp (-(2 * π ^ 2 * K ^ 2 / ε)) :=
          mul_le_mul_of_nonneg_left hAv h0
      _ = θ * (16 * π ^ 2 * K ^ 2 / ε * Real.exp (-(2 * π ^ 2 * K ^ 2 / ε))) := by ring
      _ ≤ θ * (16 * Real.exp (-t)) := mul_le_mul_of_nonneg_left h16 hθ0.le
      _ ≤ 16 * θ * Real.exp (-(π ^ 2 / ε)) ^ (m + 1) := by
          nlinarith [mul_le_mul_of_nonneg_left hspow hθ0.le]
  linarith

lemma sNear_lt {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) : sNear ε < 1 / 17 := by
  unfold sNear
  have hπ : 3 < π := Real.pi_gt_three
  have h9 : 9 ≤ π ^ 2 / ε := by
    rw [le_div_iff₀ hε]
    nlinarith
  have hexp : (17 : ℝ) < Real.exp 9 := by
    have := Real.pow_div_factorial_le_exp 9 (by norm_num) 2
    norm_num [Nat.factorial] at this
    linarith
  have h1 : Real.exp (-(π ^ 2 / ε)) ≤ Real.exp (-9) := Real.exp_le_exp.mpr (by linarith)
  have h2 : Real.exp (-9) = 1 / Real.exp 9 := by rw [Real.exp_neg, one_div]
  rw [h2] at h1
  have : 1 / Real.exp 9 < 1 / 17 := by
    rw [div_lt_div_iff₀ (Real.exp_pos 9) (by norm_num)]
    linarith
  linarith

/-- **Near `0` the images are positive**: `θ ≤ π/2`, `ε ≤ 1`. -/
theorem imgSum_pos_near {ε θ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hθ0 : 0 < θ) (hθ : θ ≤ π / 2) :
    0 < imgSum ε θ := by
  have hπ := Real.pi_pos
  have hθπ : θ ≤ π := by linarith
  have hs1 := summable_pos hε hθ0.le hθπ
  have hs2 := summable_neg (θ := θ) hε hθ0.le hθπ
  have hs1' : Summable fun m : ℕ => imgTerm ε θ ((m : ℤ) + 1) := by
    have := (summable_nat_add_iff 1).mpr hs1
    refine this.congr fun m => ?_
    push_cast
    ring_nf
  have hsP := hs1'.add hs2
  set s := sNear ε with hsdef
  have hs0 : 0 ≤ s := (Real.exp_pos _).le
  have hslt := sNear_lt hε hε1
  have hs1lt : s < 1 := by linarith
  have hgeo : Summable fun m : ℕ => 16 * θ * s ^ (m + 1) :=
    ((summable_geometric_of_lt_one hs0 hs1lt).mul_left (16 * θ * s)).congr fun m => by ring
  have hlow : ∑' m : ℕ, -(16 * θ * s ^ (m + 1))
      ≤ ∑' m : ℕ, (imgTerm ε θ ((m : ℤ) + 1) + imgTerm ε θ (-((m : ℤ) + 1))) :=
    hgeo.neg.tsum_le_tsum (fun m => pair_ge hε hθ0 hθ m) hsP
  have hgsum : ∑' m : ℕ, 16 * θ * s ^ (m + 1) = 16 * θ * s / (1 - s) := by
    have e : (fun m : ℕ => 16 * θ * s ^ (m + 1)) = fun m => 16 * θ * s * s ^ m := by funext m; ring
    rw [e, tsum_mul_left, tsum_geometric_of_lt_one hs0 hs1lt]
    ring
  rw [tsum_neg, hgsum] at hlow
  have h0 : imgTerm ε θ 0 = θ := by unfold imgTerm; simp
  have hsplit : imgSum ε θ
      = θ + ∑' m : ℕ, (imgTerm ε θ ((m : ℤ) + 1) + imgTerm ε θ (-((m : ℤ) + 1))) := by
    rw [imgSum_eq_tsum, tsum_of_nat_of_neg_add_one hs1 hs2, hs1.tsum_eq_zero_add, hs1'.tsum_add hs2]
    push_cast
    rw [h0]
    ring_nf
  rw [hsplit]
  have hfrac : 16 * θ * s / (1 - s) < θ := by
    rw [div_lt_iff₀ (by linarith)]
    nlinarith
  linarith

/-! ## The statement -/

/-- **The images are positive on `(0, π)` for `ε ∈ (0, 1]`.** -/
theorem imgSum_pos {ε θ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hθ : θ ∈ Ioo 0 π) : 0 < imgSum ε θ := by
  rcases le_or_gt θ (π / 2) with h | h
  · exact imgSum_pos_near hε hε1 hθ.1 h
  · apply imgSum_pos_far hε hθ
    have hπ : 3 < π := Real.pi_gt_three
    nlinarith

/-- **`ImagePos 1`.** -/
theorem imagePos_one : ImagePos 1 := fun c hc hc1 θ hθ =>
  ⟨imgSum_pos hc hc1 hθ, imgSum_pos (by positivity) (by linarith) hθ⟩

/-- **The SU(2) heat kernel is positive on `(0, π)`**, at `c` and `c/4`, for `c ∈ (0, 1]`. -/
theorem heat_pos : ∀ c, 0 < c → c ≤ 1 → ∀ θ ∈ Ioo 0 π,
    0 < YangMills.HeatSlope.heatClass c θ ∧ 0 < YangMills.HeatSlope.heatClass (c / 4) θ :=
  heat_pos_of_image imagePos_one

lemma imagePos_of_le {cs : ℝ} (hcs : cs ≤ 1) : ImagePos cs := fun c hc hc' θ hθ =>
  imagePos_one c hc (hc'.trans hcs) θ hθ

open YangMills.HeatSlope in
/-- **The terminal at `SO(3) × ℤ/2` from the slope in image form**, for `c_s ≤ 1`: positivity is proved here, so
`HeatJacobi.jointExistenceWithGapAt₂_of_images` loses `ImagePos`. -/
theorem jointExistenceWithGapAt₂_of_imageSlope {cs lam : ℝ} (hcs1 : cs ≤ 1)
    (hF : ∀ c, 0 < c → c ≤ cs → HeatMeasureFacts c) (hS : ImageSlope cs lam) (hlam : 0 < lam) (hcs : 0 < cs)
    {c d C₁ : ℝ} {w : ℝ → YangMills.TorusTwoD.Weights}
    (hw : ∀ β, 0 ≤ β → 0 < YangMills.HeatDescent.cOf (w β) ∧ YangMills.HeatDescent.HeatShaped (w β))
    (hcd : ∀ β, 0 ≤ β → (1 + kappa cs lam * cs) / (kappa cs lam * YangMills.HeatDescent.cOf (w β)) ≤ c * β + d)
    (hC₁ : 0 ≤ C₁)
    (hB : YangMills.HierarchicalDoor.ModelBound
      (YangMills.HeatDescent.heatFlow (Rcap (ofHeat hF (tiltLogSlope_of_image (imagePos_of_le hcs1) hS)))) w c d C₁)
    (hL : YangMills.MixingExponent.MixingLengthAt YangMills.TwoComponent.gauge₂
      (YangMills.HierarchicalDoor.mixScale c d (Real.exp (-(cs / 4 * 3))))) :
    YangMills.ConnectedStart.JointExistenceWithGapAt YangMills.TwoComponent.gauge₂ :=
  jointExistenceWithGapAt₂_of_images hF (imagePos_of_le hcs1) hS hlam hcs hw hcd hC₁ hB hL

end YangMills.HeatImages
