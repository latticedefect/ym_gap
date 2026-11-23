import YMGap.TorusExtension

/-!
# Compression squares the thermal defect, on their partition functions (2026-11-22)

Tom, 2026-11-22: "wire this stuff up". `ThermalContraction` proved the one-doubling law on abstract time-transfer
spectra, with the vacuum term `8 log λ_L − log λ_{2L}`. Their lattice gives no spectrum here (plan steps T5, T6 for an
operator), but it gives what the law really uses: `TorusExtension` (the plan's T6 for the partition functions) has
the torus with four periods, `torusL G β x`, agreeing with their `periodZ` on the boxes with a cubic cross-section
(`torus_agrees`) and positive in every direction (`torus_positivity`: the doubling defect of each direction is
nonnegative and squares from `1/4` down). This file runs the law on those partition functions, trace by trace, with
no spectrum and no limit.

**The law** (abstract, for any `L` with `TraceDoublingFour.Positivity`). With `F(m, N) = L(box N m)` (spatial side
`m`, time period `N`) and the time defect `P(m, N) = 2 F(m, N) − F(m, 2N)`:
* **`chess`**: `F(2m, N) ≤ 8 F(m, N)` at every period: positivity in the three spatial directions.
* **`telescope`**: `F(m, N) − F(m, 2^k N)/2^k = Σ_{j<k} P(m, 2^j N)/2^{j+1}`.
* **`P_le_of_small`**: once `P(m, N) ≤ 1/16`, every later doubling has `P(m, 2^{j+1} N) ≤ 4 P(m, N)²`.
* **`one_doubling`**: for every `k ≥ 1`, with `M = 2^k · 2N`,
  `P(2m, 2N) ≤ 64 P(m, N)² + 2 (8 F(m, M) − F(2m, M))/2^k`. The last term is `≥ 0` by `chess`: the spatial doubling
  defect of the free energy at the long period `M`, per `2^k`. It is the vacuum term of `ThermalContraction` at a
  finite period; as `M → ∞` it becomes `4N (8 log λ_m − log λ_{2m})`.
* **`stays_small`**: along the ladder of sides `2^j m₀`, at the torus's own period, a seed `P ≤ ε ≤ 1/128` stays
  below `ε` while every vacuum term stays below `ε/2`.

**On their lattice** (`wilson_chess`, **`wilson_one_doubling`**): for every gauge group, `β ≥ 0`, spatial side `m`,
period `N ≥ 1` and `k ≥ 1`, if the time defect `D_m(N) = 2 log Z_m(N) − log Z_m(2N)` is at most `1/16`, then

  `D_{2m}(2N) ≤ 64 D_m(N)² + 2 (8 log Z_m(M) − log Z_{2m}(M))/2^k`,   `M = 2^k · 2N`,

with `Z_m(M) = Re periodZ` at spatial side `m` and period `M`. At the torus's own period (`N = m`) it is one doubling
of the whole torus: **compression squares the thermal defect, up to the vacuum's finite-size term**, on their
partition functions, every coupling, no hypothesis. **`wilson_stays_small`** is the ladder at one coupling: a seed
`D_{m₀}(m₀) ≤ ε ≤ 1/128` and vacuum terms at most `ε/2` keep `D_n(n) ≤ ε` at every side `n = 2^j m₀`.

**The vacuum term is thermal** (Tom, the same day: "Yes, prove it"). `vac_split`: doubling the spatial sides one at
a time, `8 F(m, M) − F(2m, M) = 4 D₁ + 2 D₂ + D₃`. On their lattice (`D_torus`, `wilsonVac_split`) each `D_i` is
`axisDefect`: the time defect at period `m` along the spatial axis of the direction `i` (`torusL_line`), of the torus
that is long (`M`) in their time direction, cross-sections `(M, m, m)`, `(M, 2m, m)`, `(M, 2m, 2m)`. So
**`wilson_one_doubling_axes`**: `D_{2m}(2N) ≤ 64 D_m(N)² + 2 (4 d₁ + 2 d₂ + d₃)/2^k`, every term a time defect. The
change of the vacuum energy under compression is the thermal defect turned by 90°.

**What it leaves** (a reading, not proved). Two things, both open. The vacuum term is not smaller than the seed: in a
confined theory with lightest mass `μ` both are one excitation at scale `m`, of order `e^{−μm}` times the volume, so at
the torus's own period the vacuum term is a multiple of the seed, not of its square. The squaring does not carry the
recursion: the law carries confinement from temperature `1/m` (on tori with sides at least `m`, per unit length of the
long side) to temperature `1/(2m)`, at the rate of the vacuum term, about half the mass. The open input is that one
quantity on tori of every shape. This corrects the reading in `ThermalContraction` ("exponentially small, and the
recursion runs"): it runs, but it does not collapse. And the family: the ladder runs at one coupling, while the
family's tori change coupling with the lattice, so the seed has to be found at each coupling at a side that is
physically fixed (a torus larger than `1/T_c`), and the rate `e^{−Δ·period}` asked by `PeriodRateConnected` needs the
vacuum terms to fall exponentially in the physical size, not only to stay small.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.ThermalWiring

open Finset
open YangMills.TraceDoublingFour

variable {L : (Fin 4 → ℕ) → ℝ}

/-! ## 1. The law, for any positive four-period extension -/

/-- The logarithm of the partition function at spatial side `m` and time period `N`. -/
def F (L : (Fin 4 → ℕ) → ℝ) (m N : ℕ) : ℝ := L (CubicRoute.box N m)

/-- The time defect at spatial side `m` and period `N`. -/
def P (L : (Fin 4 → ℕ) → ℝ) (m N : ℕ) : ℝ := 2 * F L m N - F L m (2 * N)

lemma update_box (m N M : ℕ) : Function.update (CubicRoute.box N m) 0 M = CubicRoute.box M m := by
  unfold CubicRoute.box
  exact Function.update_idem _ _ _

lemma box_zero (m N : ℕ) : CubicRoute.box N m 0 = N := by
  unfold CubicRoute.box
  exact Function.update_self _ _ _

lemma P_eq_D (m N : ℕ) : P L m N = D L 0 (CubicRoute.box N m) := by
  unfold P F D
  rw [box_zero, update_box]

lemma P_nonneg (hP : Positivity L) (m N : ℕ) : 0 ≤ P L m N := by
  rw [P_eq_D]; exact hP.nonneg 0 _

lemma P_sq (hP : Positivity L) {m N : ℕ} (h : P L m N ≤ 1 / 4) : P L m (2 * N) ≤ 4 * P L m N ^ 2 := by
  have := hP.sq 0 (CubicRoute.box N m) (by rwa [P_eq_D] at h)
  rw [box_zero, update_box] at this
  rw [P_eq_D, P_eq_D]
  exact this

/-- **The chessboard in space**: `F(2m, N) ≤ 8 F(m, N)`. -/
theorem chess (hP : Positivity L) (m N : ℕ) : F L (2 * m) N ≤ 8 * F L m N := by
  set x₀ := CubicRoute.box N m with hx₀
  set x₁ := Function.update x₀ 1 (2 * x₀ 1) with hx₁
  set x₂ := Function.update x₁ 2 (2 * x₁ 2) with hx₂
  set x₃ := Function.update x₂ 3 (2 * x₂ 3) with hx₃
  have h1 := hP.nonneg 1 x₀
  have h2 := hP.nonneg 2 x₁
  have h3 := hP.nonneg 3 x₂
  unfold D at h1 h2 h3
  rw [← hx₁] at h1
  rw [← hx₂] at h2
  rw [← hx₃] at h3
  have hx : x₃ = CubicRoute.box N (2 * m) := by
    funext j
    fin_cases j <;> simp [hx₃, hx₂, hx₁, hx₀, CubicRoute.box]
  unfold F
  rw [← hx]
  linarith

/-- **Telescoping along doubled periods.** -/
theorem telescope (m N : ℕ) (k : ℕ) :
    F L m N - F L m (2 ^ k * N) / 2 ^ k = ∑ j ∈ range k, P L m (2 ^ j * N) / 2 ^ (j + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ← ih]
    unfold P
    rw [show 2 * (2 ^ k * N) = 2 ^ (k + 1) * N by ring]
    have h2 : (2 : ℝ) ^ (k + 1) = 2 * 2 ^ k := by ring
    field_simp
    ring

/-- **Once small, the time defect stays at most `4 P²` along the doublings.** -/
theorem P_le_of_small (hP : Positivity L) {m N : ℕ} (hp : P L m N ≤ 1 / 16) :
    ∀ j, P L m (2 ^ (j + 1) * N) ≤ 4 * P L m N ^ 2 := by
  have hp0 := P_nonneg hP m N
  intro j
  induction j with
  | zero =>
    rw [show 2 ^ (0 + 1) * N = 2 * N by ring]
    exact P_sq hP (by linarith)
  | succ j ih =>
    have hq0 := P_nonneg hP m (2 ^ (j + 1) * N)
    have hq : P L m (2 ^ (j + 1) * N) ≤ 1 / 4 := by nlinarith
    have h := P_sq hP hq
    rw [show 2 * (2 ^ (j + 1) * N) = 2 ^ (j + 1 + 1) * N by ring] at h
    have h16 : 16 * P L m N ^ 2 ≤ 1 := by nlinarith
    calc P L m (2 ^ (j + 1 + 1) * N) ≤ 4 * P L m (2 ^ (j + 1) * N) ^ 2 := h
      _ ≤ 4 * (4 * P L m N ^ 2) ^ 2 := by gcongr
      _ = 4 * P L m N ^ 2 * (16 * P L m N ^ 2) := by ring
      _ ≤ 4 * P L m N ^ 2 * 1 := by gcongr
      _ = 4 * P L m N ^ 2 := by ring

lemma geom_le (k : ℕ) (c : ℝ) (hc : 0 ≤ c) : ∑ j ∈ range k, c / 2 ^ (j + 1) ≤ c := by
  have h : ∑ j ∈ range k, c / 2 ^ (j + 1) = c * (1 - 1 / 2 ^ k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, ih, pow_succ]
      field_simp
      ring
  rw [h]
  have : 0 ≤ 1 / (2 : ℝ) ^ k := by positivity
  nlinarith

/-- **One doubling, trace by trace.** For every `k ≥ 1`, with `M = 2^k · 2N`:
`P(2m, 2N) ≤ 64 P(m, N)² + 2 (8 F(m, M) − F(2m, M))/2^k` once `P(m, N) ≤ 1/16`. -/
theorem one_doubling (hP : Positivity L) {m N : ℕ} (hp : P L m N ≤ 1 / 16) {k : ℕ} (hk : 1 ≤ k) :
    P L (2 * m) (2 * N)
      ≤ 64 * P L m N ^ 2 + 2 * (8 * F L m (2 ^ k * (2 * N)) - F L (2 * m) (2 ^ k * (2 * N))) / 2 ^ k := by
  have hp0 := P_nonneg hP m N
  -- the doubled torus: the first term of its telescope
  have hT2 := telescope (L := L) (2 * m) (2 * N) k
  have hlow : P L (2 * m) (2 * N) / 2 ≤ F L (2 * m) (2 * N) - F L (2 * m) (2 ^ k * (2 * N)) / 2 ^ k := by
    rw [hT2]
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [sum_range_succ']
    simp only [pow_zero, one_mul, zero_add, pow_one]
    have : 0 ≤ ∑ j ∈ range k', P L (2 * m) (2 ^ (j + 1) * (2 * N)) / 2 ^ (j + 1 + 1) :=
      sum_nonneg fun j _ => div_nonneg (P_nonneg hP _ _) (by positivity)
    linarith
  -- the small torus: its telescope is at most 4 P²
  have hT1 := telescope (L := L) m (2 * N) k
  have hup : F L m (2 * N) - F L m (2 ^ k * (2 * N)) / 2 ^ k ≤ 4 * P L m N ^ 2 := by
    rw [hT1]
    have hterm : ∀ j ∈ range k, P L m (2 ^ j * (2 * N)) / 2 ^ (j + 1) ≤ 4 * P L m N ^ 2 / 2 ^ (j + 1) := by
      intro j _
      have := P_le_of_small hP hp j
      rw [show 2 ^ (j + 1) * N = 2 ^ j * (2 * N) by ring] at this
      exact div_le_div_of_nonneg_right this (by positivity)
    exact (sum_le_sum hterm).trans (geom_le k _ (by positivity))
  have hch := chess hP m (2 * N)
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  have hsplit : 2 * F L (2 * m) (2 * N) - 2 * (F L (2 * m) (2 ^ k * (2 * N)) / 2 ^ k)
      ≤ 16 * (F L m (2 * N) - F L m (2 ^ k * (2 * N)) / 2 ^ k)
        + 2 * (8 * F L m (2 ^ k * (2 * N)) - F L (2 * m) (2 ^ k * (2 * N))) / 2 ^ k := by
    have e : 16 * (F L m (2 * N) - F L m (2 ^ k * (2 * N)) / 2 ^ k)
        + 2 * (8 * F L m (2 ^ k * (2 * N)) - F L (2 * m) (2 ^ k * (2 * N))) / 2 ^ k
        = 16 * F L m (2 * N) - 2 * (F L (2 * m) (2 ^ k * (2 * N)) / 2 ^ k) := by
      field_simp
      ring
    rw [e]
    linarith
  linarith

/-- The vacuum term is nonnegative: `8 F(m, M) − F(2m, M) ≥ 0`. -/
theorem vacTerm_nonneg (hP : Positivity L) (m M : ℕ) : 0 ≤ 8 * F L m M - F L (2 * m) M := by
  have := chess hP m M
  linarith

/-- The vacuum term of one doubling at side `m`, period `N`, depth `k`. -/
def V (L : (Fin 4 → ℕ) → ℝ) (m N k : ℕ) : ℝ :=
  2 * (8 * F L m (2 ^ k * (2 * N)) - F L (2 * m) (2 ^ k * (2 * N))) / 2 ^ k

/-- **Along the ladder of sides, at the torus's own period, a small seed stays small** while the vacuum terms stay
below half of it: `P(m₀, m₀) ≤ ε ≤ 1/128` and `V(2^j m₀, 2^j m₀, k_j) ≤ ε/2` give `P(2^j m₀, 2^j m₀) ≤ ε`. -/
theorem stays_small (hP : Positivity L) {m₀ : ℕ} {ε : ℝ} (hε : ε ≤ 1 / 128) {k : ℕ → ℕ} (hk : ∀ j, 1 ≤ k j)
    (h0 : P L m₀ m₀ ≤ ε) (hV : ∀ j, V L (2 ^ j * m₀) (2 ^ j * m₀) (k j) ≤ ε / 2) :
    ∀ j, P L (2 ^ j * m₀) (2 ^ j * m₀) ≤ ε := by
  intro j
  induction j with
  | zero => simpa using h0
  | succ j ih =>
    have ha0 := P_nonneg hP (2 ^ j * m₀) (2 ^ j * m₀)
    have hε0 : 0 ≤ ε := ha0.trans ih
    have h := one_doubling hP (ih.trans (by linarith)) (hk j)
    have hV' := hV j
    unfold V at hV'
    rw [show 2 * (2 ^ j * m₀) = 2 ^ (j + 1) * m₀ by ring] at h hV'
    nlinarith [mul_le_mul ih ih ha0 hε0, mul_nonneg hε0 (sub_nonneg.mpr hε)]

/-! ## 2. The vacuum term, direction by direction -/

/-- The box between `box M m` and `box M (2m)` with the first spatial side doubled. -/
def b₁ (M m : ℕ) : Fin 4 → ℕ := Function.update (CubicRoute.box M m) 1 (2 * m)

/-- The box with the first two spatial sides doubled. -/
def b₂ (M m : ℕ) : Fin 4 → ℕ := Function.update (b₁ M m) 2 (2 * m)

/-- **The vacuum term is three spatial doubling defects at the long period**, the spatial sides doubled one at a
time: `8 F(m, M) − F(2m, M) = 4 D₁(box M m) + 2 D₂(b₁) + D₃(b₂)`. -/
theorem vac_split (m M : ℕ) :
    8 * F L m M - F L (2 * m) M
      = 4 * D L 1 (CubicRoute.box M m) + 2 * D L 2 (b₁ M m) + D L 3 (b₂ M m) := by
  have e1 : Function.update (CubicRoute.box M m) 1 (2 * CubicRoute.box M m 1) = b₁ M m := by
    have : CubicRoute.box M m 1 = m := by simp [CubicRoute.box]
    rw [this]; rfl
  have e2 : Function.update (b₁ M m) 2 (2 * b₁ M m 2) = b₂ M m := by
    have : b₁ M m 2 = m := by simp [b₁, CubicRoute.box]
    rw [this]; rfl
  have e3 : Function.update (b₂ M m) 3 (2 * b₂ M m 3) = CubicRoute.box M (2 * m) := by
    funext j
    fin_cases j <;> simp [b₂, b₁, CubicRoute.box]
  unfold D F
  rw [e1, e2, e3]
  ring

theorem V_split (m N k : ℕ) :
    V L m N k = 2 * (4 * D L 1 (CubicRoute.box (2 ^ k * (2 * N)) m) + 2 * D L 2 (b₁ (2 ^ k * (2 * N)) m)
      + D L 3 (b₂ (2 ^ k * (2 * N)) m)) / 2 ^ k := by
  unfold V
  rw [vac_split]

/-! ## 3. On their partition functions -/

section Wilson

open YM YM.Lattice YM.Wilson YM.Slice YangMills.SliceGaussLaw YangMills.TorusExtension
open YangMills.TorusLeaf YangMills.TorusLattice

variable (G : Gauge) {β : ℝ}

lemma F_torus (m : Side) {N : ℕ} (hN : 0 < N) :
    F (torusL G β) (m : ℕ) N = Real.log (periodZ (G := G) (n := m) YM.timeAxis β N).re :=
  torus_agrees G β m N hN

lemma P_torus (m : Side) {N : ℕ} (hN : 0 < N) :
    P (torusL G β) (m : ℕ) N = SliceDoubling.defect (G := G) (n := m) YM.timeAxis β N := by
  unfold P SliceDoubling.defect
  rw [F_torus G m hN, F_torus G m (by omega : 0 < 2 * N)]

lemma coe_two_mul (m : Side) : ((2 * m : Side) : ℕ) = 2 * (m : ℕ) := PNat.mul_coe 2 m

/-- **The chessboard in space on their tori**: `log Z_{2m}(M) ≤ 8 log Z_m(M)`. -/
theorem wilson_chess (hβ : 0 ≤ β) (m : Side) {M : ℕ} (hM : 0 < M) :
    Real.log (periodZ (G := G) (n := 2 * m) YM.timeAxis β M).re
      ≤ 8 * Real.log (periodZ (G := G) (n := m) YM.timeAxis β M).re := by
  have h := chess (torus_positivity G β hβ) (m : ℕ) M
  rw [← coe_two_mul, F_torus G (2 * m) hM, F_torus G m hM] at h
  exact h

/-- **Compression squares the thermal defect, up to the vacuum's finite-size term, on their partition functions.**
For every gauge group, `β ≥ 0`, spatial side `m`, period `N ≥ 1` and `k ≥ 1`, with `M = 2^k · 2N`: if the time
defect `D_m(N) = 2 log Z_m(N) − log Z_m(2N)` is at most `1/16`, then
`D_{2m}(2N) ≤ 64 D_m(N)² + 2 (8 log Z_m(M) − log Z_{2m}(M))/2^k`. -/
theorem wilson_one_doubling (hβ : 0 ≤ β) (m : Side) {N : ℕ} (hN : 0 < N) {k : ℕ} (hk : 1 ≤ k)
    (hp : SliceDoubling.defect (G := G) (n := m) YM.timeAxis β N ≤ 1 / 16) :
    SliceDoubling.defect (G := G) (n := 2 * m) YM.timeAxis β (2 * N)
      ≤ 64 * SliceDoubling.defect (G := G) (n := m) YM.timeAxis β N ^ 2
        + 2 * (8 * Real.log (periodZ (G := G) (n := m) YM.timeAxis β (2 ^ k * (2 * N))).re
          - Real.log (periodZ (G := G) (n := 2 * m) YM.timeAxis β (2 ^ k * (2 * N))).re) / 2 ^ k := by
  have hP := torus_positivity G β hβ
  have hM : 0 < 2 ^ k * (2 * N) := by positivity
  rw [← P_torus G m hN] at hp ⊢
  have h := one_doubling hP hp hk
  rw [← coe_two_mul, P_torus G (2 * m) (by omega : 0 < 2 * N), F_torus G m hM, F_torus G (2 * m) hM] at h
  exact h

/-- The vacuum term on their tori: `2 (8 log Z_m(M) − log Z_{2m}(M))/2^k`, `M = 2^k · 2N`. -/
def wilsonVac (β : ℝ) (m : Side) (N k : ℕ) : ℝ :=
  2 * (8 * Real.log (periodZ (G := G) (n := m) YM.timeAxis β (2 ^ k * (2 * N))).re
    - Real.log (periodZ (G := G) (n := 2 * m) YM.timeAxis β (2 ^ k * (2 * N))).re) / 2 ^ k

lemma V_torus (m : Side) {N : ℕ} (hN : 0 < N) (k : ℕ) :
    V (torusL G β) (m : ℕ) N k = wilsonVac G β m N k := by
  have hM : 0 < 2 ^ k * (2 * N) := by positivity
  unfold V wilsonVac
  rw [← coe_two_mul, F_torus G m hM, F_torus G (2 * m) hM]

/-- **On their tori, along the ladder of sides at one coupling**: if the time defect at the torus's own period is at
most `ε ≤ 1/128` at side `m₀`, and the vacuum term at each side `2^j m₀` is at most `ε/2`, then the time defect at
the torus's own period is at most `ε` at every side `2^j m₀`. -/
theorem wilson_stays_small (hβ : 0 ≤ β) (m₀ : Side) {ε : ℝ} (hε : ε ≤ 1 / 128) {k : ℕ → ℕ} (hk : ∀ j, 1 ≤ k j)
    (h0 : SliceDoubling.defect (G := G) (n := m₀) YM.timeAxis β m₀ ≤ ε)
    (hV : ∀ j, wilsonVac G β (2 ^ j * m₀) (2 ^ j * m₀) (k j) ≤ ε / 2) (j : ℕ) :
    SliceDoubling.defect (G := G) (n := 2 ^ j * m₀) YM.timeAxis β ((2 ^ j * m₀ : Side) : ℕ) ≤ ε := by
  have hP := torus_positivity G β hβ
  have hc : ∀ j, ((2 ^ j * m₀ : Side) : ℕ) = 2 ^ j * (m₀ : ℕ) := fun j => by simp
  have h0' : P (torusL G β) m₀ m₀ ≤ ε := by rw [P_torus G m₀ m₀.pos]; exact h0
  have hV' : ∀ j, V (torusL G β) (2 ^ j * m₀) (2 ^ j * m₀) (k j) ≤ ε / 2 := by
    intro j
    have := hV j
    rw [← V_torus G (2 ^ j * m₀) (by positivity) (k j), hc] at this
    exact this
  have h := stays_small hP hε hk h0' hV' j
  rw [← hc j, P_torus G _ (2 ^ j * m₀ : Side).pos] at h
  exact h

/-- **The time defect along the axis that carries the direction `i`** of the four-period torus `x`: the transfer
along that axis over its own cross-section (`TorusLeaf.gL`), `2 gL(x_i) − gL(2 x_i)`; zero if a period is zero. For
`i ≠ 0` the axis is spatial and the torus is read with it as time: a thermal defect at period `x_i`. -/
def axisDefect (β : ℝ) (i : Fin 4) (x : Fin 4 → ℕ) : ℝ :=
  if h : ∀ j, 0 < x j then
    2 * gL G (axisOf i) (rest (axisOf i) (periodsOf x h)) β (x i)
      - gL G (axisOf i) (rest (axisOf i) (periodsOf x h)) β (2 * x i)
  else 0

/-- Every doubling defect of the extension is the time defect along its own axis. -/
lemma D_torus (x : Fin 4 → ℕ) (i : Fin 4) : D (torusL G β) i x = axisDefect G β i x := by
  by_cases hx : ∀ j, 0 < x j
  · have h1 := torusL_line G β hx i (axisOf i) rfl (x i)
    rw [Function.update_eq_self] at h1
    unfold D axisDefect
    rw [dif_pos hx, h1, torusL_line G β hx i (axisOf i) rfl (2 * x i)]
  · unfold D axisDefect
    rw [dif_neg hx, torusL_of_not_pos G β hx, torusL_of_not_pos G β (not_pos_update hx i)]
    norm_num

lemma axisDefect_nonneg (hβ : 0 ≤ β) (i : Fin 4) (x : Fin 4 → ℕ) : 0 ≤ axisDefect G β i x := by
  rw [← D_torus]
  exact (torus_positivity G β hβ).nonneg i x

/-- **The vacuum term on their tori is thermal**: with `M = 2^k · 2N`, it is `2 (4 d₁ + 2 d₂ + d₃)/2^k`, where `d_i`
is the time defect at period `m` along the spatial axis of the direction `i`, of the torus that is long (`M`) in
their time direction: cross-sections `(M, m, m)`, `(M, 2m, m)`, `(M, 2m, 2m)`. -/
theorem wilsonVac_split (m : Side) {N : ℕ} (hN : 0 < N) (k : ℕ) :
    wilsonVac G β m N k
      = 2 * (4 * axisDefect G β 1 (CubicRoute.box (2 ^ k * (2 * N)) m)
          + 2 * axisDefect G β 2 (b₁ (2 ^ k * (2 * N)) m) + axisDefect G β 3 (b₂ (2 ^ k * (2 * N)) m)) / 2 ^ k := by
  rw [← V_torus G m hN k, V_split, D_torus, D_torus, D_torus]

/-- **One doubling with the vacuum term read as thermal defects**: on their tori, if `D_m(N) ≤ 1/16`, then for every
`k ≥ 1`, `D_{2m}(2N) ≤ 64 D_m(N)² + 2 (4 d₁ + 2 d₂ + d₃)/2^k`, the `d_i` the time defects at period `m` along the
three spatial axes of the tori long in their time direction (`wilsonVac_split`). -/
theorem wilson_one_doubling_axes (hβ : 0 ≤ β) (m : Side) {N : ℕ} (hN : 0 < N) {k : ℕ} (hk : 1 ≤ k)
    (hp : SliceDoubling.defect (G := G) (n := m) YM.timeAxis β N ≤ 1 / 16) :
    SliceDoubling.defect (G := G) (n := 2 * m) YM.timeAxis β (2 * N)
      ≤ 64 * SliceDoubling.defect (G := G) (n := m) YM.timeAxis β N ^ 2
        + 2 * (4 * axisDefect G β 1 (CubicRoute.box (2 ^ k * (2 * N)) m)
          + 2 * axisDefect G β 2 (b₁ (2 ^ k * (2 * N)) m) + axisDefect G β 3 (b₂ (2 ^ k * (2 * N)) m)) / 2 ^ k := by
  rw [← wilsonVac_split G m hN k]
  exact wilson_one_doubling G hβ m hN hk hp

end Wilson

end YangMills.ThermalWiring
