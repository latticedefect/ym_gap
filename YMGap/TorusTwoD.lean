import Mathlib

/-!
# The two-dimensional torus: the gap is the curvature of the three-sphere (2026-11-22)

Tom, 2026-11-22: "the 3 sphere is the plaquetet in e8"; "same thing"; "sure". In two dimensions it is a theorem
that the gap of an `SU(2)` gauge theory is the curvature gap of `S³ = SU(2)`: on a spatial circle the one
gauge-invariant variable is the holonomy, a point of `S³`, and the Hamiltonian is a multiple of the Laplacian of
`S³` on class functions. This file proves, on that model, everything the open statement of `PeriodRateConnected`
asks of the four-dimensional torus: the time defect at the torus's own period small with a rate, the vacuum term
zero, compression squaring the defect. It is a proof of concept for the mechanism, not their four-dimensional
lattice.

**The model** (`Weights`). The torus with `A` plaquettes has `Z(A) = Σ_j a_j^A`, with `a_0 = 1` (the trivial
representation), `0 ≤ a_j ≤ q < 1` for `j ≥ 1`, and `Σ a_j` finite. This is the classical character expansion of
two-dimensional lattice gauge theory on a torus (Migdal 1975): `a_j` is the coefficient of the `j`-th character of
the plaquette weight, divided by its dimension and by the trivial one; the Euler characteristic of the torus is `0`,
so no dimension factors survive. The expansion is cited, not proved here. With the heat-kernel action
(`heat`) the weights are `a_n = exp(−(c/4) n(n+2))`, `n(n+2)` the eigenvalues of the Laplacian of the unit
three-sphere, and `q = exp(−3c/4)`: the first eigenvalue `3` is the gap.

**What is proved.**
* `Z_eq`: `Z(A) = 1 + s(A)`, `s` the excited weight; `s_le`: `s(A) ≤ q^{A−1} s(1)`.
* `swap`: the `L × T` torus is the `T × L` torus (space and time exchange exactly).
* **`s_two_mul_le`**: `s(2A) ≤ s(A)²`: doubling either side squares the excited weight, with no vacuum term.
* `chess`: `Z(2A) ≤ Z(A)²`, the chessboard.
* **`vacuum_top`**, **`vac_nonneg`, `vac_le`, `vac_tendsto`**: the vacuum of every circle has transfer eigenvalue
  `a_0^L = 1`, so its energy is exactly zero, and the vacuum term `2 log Z(L × M) − log Z(2L × M)` is at most
  `2 q^{LM−1} s(1)` and tends to `0` along long periods.
* **`P_nonneg`, `P_le`, `P_rate`**: the time defect at the torus's own period,
  `P(L) = 2 log Z(L × L) − log Z(L × 2L)`, is at most `2 q^{L²−1} s(1)`, so `P(L) ≤ C e^{−Δ L²}` with `Δ > 0`:
  confined at the temperature of its own size, with a rate in the area.
* `heat`, **`heat_P_rate`**: the heat-kernel weights are `Weights`, and their rate is `3c/4`, the first eigenvalue of
  the Laplacian of `S³` times `c/4`.
* **Compression, exactly** (2026-11-23, Tom: "aren't we compressing blackhole"; "Yes, try it"). `compress` glues
  four plaquettes into one, `a_j ↦ a_j⁴`.
  * **`P_compress`**: the compressed torus of side `L` has the time defect of the torus of side `2L`.
  * **`P_compressN`**: the time defect at side `2ᵏ L` is that of the `k` times compressed weights at side `L`.
  * **`q_compressN`**: those weights are below `q^{4ᵏ}`, falling to Haar.

  This is the compression door (`CompressionDoor`) in two dimensions, with equality.

**Why four dimensions differ** (a reading, not proved). On the three-torus a flat connection is three commuting
holonomies; commuting elements of `SU(2)` lie on one great circle of `S³`, which is flat, so the zero modes see no
curvature and small tori deconfine (`scratch_crossover/RESULTS.md`). A 't Hooft twist in all three planes makes the
holonomies anticommute (`iσ₁, iσ₂, iσ₃`), so they cannot share a circle and the curvature comes back; that is a
small-volume statement, and their family's tori are untwisted.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.TorusTwoD

open Filter Topology

/-- **The character weights of a two-dimensional torus**: `a 0 = 1`, `0 ≤ a j ≤ q < 1` for `j ≥ 1`, summable. -/
structure Weights where
  a : ℕ → ℝ
  a_zero : a 0 = 1
  nonneg : ∀ j, 0 ≤ a j
  q : ℝ
  q_lt_one : q < 1
  le_q : ∀ j, a (j + 1) ≤ q
  summable : Summable a

namespace Weights

variable (W : Weights)

lemma q_nonneg : 0 ≤ W.q := (W.nonneg 1).trans (W.le_q 0)

lemma a_le_one (j : ℕ) : W.a j ≤ 1 := by
  cases j with
  | zero => rw [W.a_zero]
  | succ j => exact (W.le_q j).trans W.q_lt_one.le

lemma summable_pow {A : ℕ} (hA : 1 ≤ A) : Summable fun j => W.a j ^ A :=
  Summable.of_nonneg_of_le (fun j => pow_nonneg (W.nonneg j) A)
    (fun j => pow_le_of_le_one (W.nonneg j) (W.a_le_one j) (by omega)) W.summable

lemma summable_succ_pow {A : ℕ} (hA : 1 ≤ A) : Summable fun j => W.a (j + 1) ^ A :=
  (summable_nat_add_iff 1).mpr (W.summable_pow hA)

/-- The partition function of the torus with `A` plaquettes, divided by the vacuum's. -/
def Z (A : ℕ) : ℝ := ∑' j, W.a j ^ A

/-- The excited weight of the torus with `A` plaquettes. -/
def s (A : ℕ) : ℝ := ∑' j, W.a (j + 1) ^ A

lemma s_nonneg (A : ℕ) : 0 ≤ W.s A := tsum_nonneg fun _ => pow_nonneg (W.nonneg _) A

theorem Z_eq {A : ℕ} (hA : 1 ≤ A) : W.Z A = 1 + W.s A := by
  unfold Z s
  rw [(W.summable_pow hA).tsum_eq_zero_add, W.a_zero, one_pow]

lemma one_le_Z {A : ℕ} (hA : 1 ≤ A) : 1 ≤ W.Z A := by
  rw [W.Z_eq hA]; linarith [W.s_nonneg A]

lemma Z_pos {A : ℕ} (hA : 1 ≤ A) : 0 < W.Z A := lt_of_lt_of_le one_pos (W.one_le_Z hA)

/-- The excited weight falls geometrically in the area. -/
theorem s_le {A : ℕ} (hA : 1 ≤ A) : W.s A ≤ W.q ^ (A - 1) * W.s 1 := by
  unfold s
  rw [← tsum_mul_left]
  refine (W.summable_succ_pow hA).tsum_le_tsum (fun j => ?_) ((W.summable_succ_pow le_rfl).mul_left _)
  have e : W.a (j + 1) ^ A = W.a (j + 1) ^ (A - 1) * W.a (j + 1) ^ 1 := by
    rw [← pow_add]; congr 1; omega
  rw [e, pow_one]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (W.nonneg _) (W.le_q j) _) (W.nonneg _)

/-- **Doubling either side squares the excited weight**, with no vacuum term. -/
theorem s_two_mul_le {A : ℕ} (hA : 1 ≤ A) : W.s (2 * A) ≤ W.s A ^ 2 := by
  have hs := W.summable_succ_pow hA
  unfold s
  have e : ∀ j, W.a (j + 1) ^ (2 * A) = W.a (j + 1) ^ A * W.a (j + 1) ^ A := fun j => by
    rw [← pow_add]; congr 1; omega
  have hprod : Summable fun j => W.a (j + 1) ^ A * W.a (j + 1) ^ A := by
    simpa only [e] using W.summable_succ_pow (A := 2 * A) (by omega)
  simp_rw [e]
  rw [sq, ← tsum_mul_right]
  refine hprod.tsum_le_tsum (fun j => ?_) (hs.mul_right _)
  exact mul_le_mul_of_nonneg_left (hs.le_tsum j fun k _ => pow_nonneg (W.nonneg _) _)
    (pow_nonneg (W.nonneg _) _)

/-- **The chessboard**: `Z(2A) ≤ Z(A)²`. -/
theorem chess {A : ℕ} (hA : 1 ≤ A) : W.Z (2 * A) ≤ W.Z A ^ 2 := by
  rw [W.Z_eq (by omega), W.Z_eq hA]
  nlinarith [W.s_two_mul_le hA, W.s_nonneg A]

/-! ## The torus with sides `L × T` -/

/-- The partition function of the torus with sides `L` and `T`. -/
def Zt (L T : ℕ) : ℝ := W.Z (L * T)

/-- **Space and time exchange exactly.** -/
theorem swap (L T : ℕ) : W.Zt L T = W.Zt T L := by unfold Zt; rw [mul_comm]

/-- **The vacuum of every circle has transfer eigenvalue one**: its energy is exactly zero. -/
theorem vacuum_top (L : ℕ) : W.a 0 ^ L = 1 := by rw [W.a_zero, one_pow]

/-- The vacuum term: the spatial doubling defect at period `M`. -/
def vac (L M : ℕ) : ℝ := 2 * Real.log (W.Zt L M) - Real.log (W.Zt (2 * L) M)

/-- The time defect at the torus's own period. -/
def P (L : ℕ) : ℝ := 2 * Real.log (W.Zt L L) - Real.log (W.Zt L (2 * L))

lemma log_Z_nonneg {A : ℕ} (hA : 1 ≤ A) : 0 ≤ Real.log (W.Z A) := Real.log_nonneg (W.one_le_Z hA)

lemma log_Z_le {A : ℕ} (hA : 1 ≤ A) : Real.log (W.Z A) ≤ W.s A := by
  have h := Real.log_le_sub_one_of_pos (W.Z_pos hA)
  rw [W.Z_eq hA] at h ⊢
  linarith

lemma two_log_sub {A : ℕ} (hA : 1 ≤ A) :
    0 ≤ 2 * Real.log (W.Z A) - Real.log (W.Z (2 * A)) ∧
      2 * Real.log (W.Z A) - Real.log (W.Z (2 * A)) ≤ 2 * (W.q ^ (A - 1) * W.s 1) := by
  have hZ := W.Z_pos hA
  have hc := W.chess hA
  constructor
  · have := Real.log_le_log (W.Z_pos (by omega)) hc
    rw [Real.log_pow] at this
    push_cast at this
    linarith
  · have h1 := W.log_Z_le hA
    have h2 := W.log_Z_nonneg (show 1 ≤ 2 * A by omega)
    have h3 := W.s_le hA
    linarith

theorem vac_nonneg {L M : ℕ} (hL : 1 ≤ L) (hM : 1 ≤ M) : 0 ≤ W.vac L M := by
  have h := (W.two_log_sub (A := L * M) (Nat.one_le_iff_ne_zero.mpr (by positivity))).1
  unfold vac Zt
  rwa [show 2 * L * M = 2 * (L * M) by ring]

theorem vac_le {L M : ℕ} (hL : 1 ≤ L) (hM : 1 ≤ M) : W.vac L M ≤ 2 * (W.q ^ (L * M - 1) * W.s 1) := by
  have h := (W.two_log_sub (A := L * M) (Nat.one_le_iff_ne_zero.mpr (by positivity))).2
  unfold vac Zt
  rwa [show 2 * L * M = 2 * (L * M) by ring]

/-- **The vacuum term vanishes along long periods.** -/
theorem vac_tendsto {L : ℕ} (hL : 1 ≤ L) : Tendsto (fun M => W.vac L M) atTop (𝓝 0) := by
  have hq : Tendsto (fun n : ℕ => W.q ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one W.q_nonneg W.q_lt_one
  have hidx : Tendsto (fun M : ℕ => L * M - 1) atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun b => ⟨b + 1, fun M hM => ?_⟩
    have : M ≤ L * M := Nat.le_mul_of_pos_left M (by omega)
    omega
  have hup : Tendsto (fun M : ℕ => 2 * (W.q ^ (L * M - 1) * W.s 1)) atTop (𝓝 0) := by
    have := ((hq.comp hidx).mul_const (W.s 1)).const_mul 2
    simpa using this
  refine squeeze_zero' (eventually_atTop.mpr ⟨1, fun M hM => W.vac_nonneg hL hM⟩)
    (eventually_atTop.mpr ⟨1, fun M hM => W.vac_le hL hM⟩) hup

theorem P_nonneg {L : ℕ} (hL : 1 ≤ L) : 0 ≤ W.P L := by
  have h := (W.two_log_sub (A := L * L) (Nat.one_le_iff_ne_zero.mpr (by positivity))).1
  unfold P Zt
  rwa [show L * (2 * L) = 2 * (L * L) by ring]

/-- **The time defect at the torus's own period falls geometrically in the area.** -/
theorem P_le {L : ℕ} (hL : 1 ≤ L) : W.P L ≤ 2 * (W.q ^ (L * L - 1) * W.s 1) := by
  have h := (W.two_log_sub (A := L * L) (Nat.one_le_iff_ne_zero.mpr (by positivity))).2
  unfold P Zt
  rwa [show L * (2 * L) = 2 * (L * L) by ring]

/-- **Confined at the temperature of its own size, with a rate**: `P(L) ≤ C e^{−Δ L²}` with `Δ > 0`. -/
theorem P_rate : ∃ Δ : ℝ, 0 < Δ ∧ ∃ C : ℝ, ∀ L : ℕ, 1 ≤ L → W.P L ≤ C * Real.exp (-(Δ * (L * L : ℕ))) := by
  set r := max W.q (1 / 2) with hr
  have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hr1 : r < 1 := max_lt W.q_lt_one (by norm_num)
  refine ⟨-Real.log r, neg_pos.mpr (Real.log_neg hr0 hr1), 2 * W.s 1 / r, fun L hL => ?_⟩
  have hLL : 1 ≤ L * L := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hpow : W.q ^ (L * L - 1) ≤ r ^ (L * L - 1) :=
    pow_le_pow_left₀ W.q_nonneg (le_max_left _ _) _
  have hexp : Real.exp (-(-Real.log r * (L * L : ℕ))) = r ^ (L * L) := by
    rw [neg_mul, neg_neg, mul_comm, Real.exp_nat_mul, Real.exp_log hr0]
  rw [hexp]
  have hsplit : r ^ (L * L) = r ^ (L * L - 1) * r := by
    rw [← pow_succ]; congr 1; omega
  have hs := W.s_nonneg 1
  calc W.P L ≤ 2 * (W.q ^ (L * L - 1) * W.s 1) := W.P_le hL
    _ ≤ 2 * (r ^ (L * L - 1) * W.s 1) := by gcongr
    _ = 2 * W.s 1 / r * r ^ (L * L) := by rw [hsplit]; field_simp
/-! ## Compression: four plaquettes glued into one -/

/-- **The weights after one compression**: the torus halved in both directions, four plaquettes glued into one,
`a_j ↦ a_j⁴`. -/
def compress : Weights where
  a j := W.a j ^ 4
  a_zero := by rw [W.a_zero, one_pow]
  nonneg j := pow_nonneg (W.nonneg j) 4
  q := W.q ^ 4
  q_lt_one := pow_lt_one₀ W.q_nonneg W.q_lt_one (by norm_num)
  le_q j := pow_le_pow_left₀ (W.nonneg _) (W.le_q j) 4
  summable := Summable.of_nonneg_of_le (fun j => pow_nonneg (W.nonneg j) 4)
    (fun j => pow_le_of_le_one (W.nonneg j) (W.a_le_one j) (by norm_num)) W.summable

lemma Z_compress (A : ℕ) : W.compress.Z A = W.Z (4 * A) := by
  show (∑' j, (W.a j ^ 4) ^ A) = ∑' j, W.a j ^ (4 * A)
  simp_rw [← pow_mul]

/-- **Compression is exact for the time defect**: the compressed torus of side `L` has the time defect of the torus of
side `2L`. -/
theorem P_compress (L : ℕ) : W.compress.P L = W.P (2 * L) := by
  unfold P Zt
  rw [Z_compress, Z_compress, show 4 * (L * L) = 2 * L * (2 * L) by ring,
    show 4 * (L * (2 * L)) = 2 * L * (2 * (2 * L)) by ring]

/-- `k` compressions. -/
def compressN : ℕ → Weights
  | 0 => W
  | k + 1 => (compressN k).compress

/-- **The time defect at side `2ᵏ L` is that of the `k` times compressed weights at side `L`.** -/
theorem P_compressN (k L : ℕ) : (W.compressN k).P L = W.P (2 ^ k * L) := by
  induction k generalizing L with
  | zero => simp [compressN]
  | succ k ih =>
    show (W.compressN k).compress.P L = _
    rw [P_compress, ih, show 2 ^ k * (2 * L) = 2 ^ (k + 1) * L by ring]

/-- **The descent to Haar**: after `k` compressions the excited weights are below `q^{4ᵏ}`. -/
lemma q_compressN (k : ℕ) : (W.compressN k).q = W.q ^ (4 ^ k) := by
  induction k with
  | zero => simp [compressN]
  | succ k ih =>
    show (W.compressN k).compress.q = _
    show (W.compressN k).q ^ 4 = _
    rw [ih, ← pow_mul, ← pow_succ]

end Weights

/-! ## The heat kernel on the three-sphere -/

/-- **The heat-kernel weights**: `a_n = exp(−(c/4) n(n+2))`, `n(n+2)` the eigenvalues of the Laplacian of the unit
three-sphere (`n` is twice the spin), and `q = exp(−3c/4)`, from the first eigenvalue `3`. -/
def heat (c : ℝ) (hc : 0 < c) : Weights where
  a n := Real.exp (-(c / 4 * (n * (n + 2))))
  a_zero := by simp
  nonneg n := (Real.exp_pos _).le
  q := Real.exp (-(c / 4 * 3))
  q_lt_one := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
  le_q n := by
    apply Real.exp_le_exp.mpr
    have h : (3 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 2) := by
      push_cast; nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hc4 : 0 ≤ c / 4 := by positivity
    nlinarith
  summable := by
    refine Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) (fun n => ?_)
      (summable_geometric_of_lt_one (Real.exp_pos (-(c / 4))).le
        (by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)))
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hc4 : 0 ≤ c / 4 := by positivity
    nlinarith [mul_nonneg hc4 (mul_nonneg hn (by linarith : (0 : ℝ) ≤ n + 1))]

/-- **On the three-sphere's heat kernel the time defect falls with the first eigenvalue of its Laplacian**:
`P(L) ≤ 2 e^{−(3c/4)(L² − 1)} s(1)`. -/
theorem heat_P_le (c : ℝ) (hc : 0 < c) {L : ℕ} (hL : 1 ≤ L) :
    (heat c hc).P L ≤ 2 * (Real.exp (-(c / 4 * 3)) ^ (L * L - 1) * (heat c hc).s 1) :=
  (heat c hc).P_le hL

end YangMills.TorusTwoD
