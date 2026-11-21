import YMGap.CubeA1gFull

/-!
# The cube-twisted ratios cannot give the A₁g rung (2026-11-20)

## Where this comes from

Candidate (b) for the open step S6 of `CubeSkeleton` (`A1gRungAt`, `CubeA1g`): a hypothesis on the twisted-to-untwisted
ratios `twistZ g N / twistZ 1 N` alone, in the manner of the `O(n)` proof of openai-math (one twisted ratio at one
scale, then doubling) and of the centre-twist modules here (`SectorRatio`, `SectorBridge`). The expectation was that
the ratios measure the weight of the sectors that are not cube-fixed, and so say nothing of the excited states inside
A₁g. This file proves both halves.

## What is here

* **`ZA_re_eq`**, **`ZA_re_eq_mul_ratio`**: on their kernel, `re ZA(N) = re Z(N) · R(N)` with
  `R(N) = |Γ|⁻¹ Σ_g re(twistZ g N / twistZ 1 N)` and `Z` their periodic partition function (`twistZ_one`; `Z` real,
  `SliceGaussLaw.periodZ_im`). So the ratios at period `N` are exactly the A₁g fraction `ZA(N)/Z(N)` of the trace,
  and with the full `Z` they determine `ZA`.
* **The blindness, at the matrix level.** For any finite index type, any family of index maps `σ g` and any real
  matrix `H`, `twTr σ H g N = tr(Hᴺ M_g)` and `fixTr σ H N = |Γ|⁻¹ Σ_g twTr σ H g N`. Tensoring with
  `K_t = diag(1, t)` on a second index acted on trivially (`dbl σ`): **`twTr_dbl`**, `twTr (dbl σ) (H ⊗ K_t) g N =
  (1 + tᴺ) twTr σ H g N`, so every ratio is unchanged (**`ratio_dbl`**), the invariance and the nonnegativity of the
  entries are kept (`dbl_invariant`, `kron_nonneg`), and **`rung_fails_dbl`**: if `0 ≤ fixTr(2N) ≤ fixTr(N)²` (true of
  every positive semidefinite cube-invariant `H`, and of their `ZA`), the tensored data fail the rung inequality at
  period `N` for every `0 ≤ ρ ≤ t ≤ 1`. At `t = 1` the top of the fixed block is doubled; at `t < 1` it stays simple
  and the block acquires the eigenvalue `t·λ₀`.
* **`no_ratio_criterion`**: so no condition on the ratio function `(g, N) ↦ twTr g N / twTr 1 N` can imply the rung
  inequality at a period `N` with `ρ < 1` on all such data: any condition that did holds of the ratios of no such
  data.
* **On their numbers** (`rung_fails_scaled_ZA`): the functions `(1 + tᴺ) twistZ g N` have the ratios of `twistZ` at
  every `g` and `N`, and their cube average `(1 + tᴺ) ZA(N)` fails the rung inequality at every `N` and every
  `0 ≤ ρ ≤ t ≤ 1` (from `ZA_facts`).

## What it means

The ratios fix the A₁g share of each trace and nothing inside the block: the rung needs the A₁g block's own spectrum,
which tensoring with a factor on which the cube acts trivially changes at will while leaving every ratio as it is.
A hypothesis of type (b) must therefore be joined to a statement on the full partition functions (with which it
determines `ZA` exactly, `ZA_re_eq_mul_ratio`), that is, to line A's thermal data. The tensored data are not shown
to be Wilson data: the statement is that the ratios as functions cannot decide the rung, not that a Wilson theory with
these ratios fails it.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.CubeSkeleton

open Matrix Filter YangMills.CubeTransfer YangMills.SliceGaussLaw
open YM YM.Lattice YM.Slice YM.TimeKernel
open scoped Kronecker

/-! ## On their kernel: the ratios are the A₁g fraction -/

section kernel

variable {G : YM.Gauge} {n : YM.Lattice.Side}

/-- `re ZA(N) = |Γ|⁻¹ Σ_g re twistZ g N`. -/
lemma ZA_re_eq (β : ℝ) (N : ℕ) :
    (ZA (G := G) (n := n) β N).re
      = ((Fintype.card CubeG : ℝ))⁻¹ * ∑ g : CubeG, (twistZ (G := G) (n := n) β g N).re := by
  unfold ZA
  have e : ((Fintype.card CubeG : ℂ))⁻¹ = (((Fintype.card CubeG : ℝ))⁻¹ : ℝ) := by push_cast; rfl
  rw [e, Complex.re_ofReal_mul, Complex.re_sum]

/-- **The ratios at period `N` are the A₁g fraction of the trace**: `re ZA(N) = re Z(N) · R(N)`,
`R(N) = |Γ|⁻¹ Σ_g re(twistZ g N / twistZ 1 N)`. -/
theorem ZA_re_eq_mul_ratio (β : ℝ) (hβ : 0 ≤ β) {N : ℕ} (hN : 0 < N) :
    (ZA (G := G) (n := n) β N).re
      = (periodZ (G := G) (n := n) timeAxis β N).re
        * (((Fintype.card CubeG : ℝ))⁻¹
          * ∑ g : CubeG, (twistZ (G := G) (n := n) β g N / twistZ (G := G) (n := n) β 1 N).re) := by
  have h1 : twistZ (G := G) (n := n) β 1 N = ((periodZ (G := G) (n := n) timeAxis β N).re : ℂ) := by
    rw [twistZ_one β hN]
    apply Complex.ext
    · simp [periodZ]
    · simpa [periodZ] using periodZ_im (G := G) (n := n) timeAxis β hβ hN
  have hZ := SliceDoubling.periodZ_pos (G := G) (n := n) timeAxis β hβ hN
  rw [ZA_re_eq, h1]
  simp_rw [Complex.div_ofReal_re]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  field_simp

end kernel

/-! ## The blindness at the matrix level -/

section matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Γ : Type*} [Fintype Γ]

/-- The matrix of an index map: `(M_g)_{z j} = 1` iff `σ g j = z`. -/
def permM (σ : Γ → ι → ι) (g : Γ) : Matrix ι ι ℝ := Matrix.of fun z j => if σ g j = z then 1 else 0

/-- The twisted trace `tr(Hᴺ M_g)`. -/
def twTr (σ : Γ → ι → ι) (H : Matrix ι ι ℝ) (g : Γ) (N : ℕ) : ℝ := (H ^ N * permM σ g).trace

/-- The trace on the fixed states: `|Γ|⁻¹ Σ_g tr(Hᴺ M_g)`. -/
def fixTr (σ : Γ → ι → ι) (H : Matrix ι ι ℝ) (N : ℕ) : ℝ :=
  ((Fintype.card Γ : ℝ))⁻¹ * ∑ g, twTr σ H g N

/-- The ratio function `(g, N) ↦ tr(Hᴺ M_g) / tr(Hᴺ M_1)`. -/
def ratioFn [One Γ] (σ : Γ → ι → ι) (H : Matrix ι ι ℝ) : Γ → ℕ → ℝ :=
  fun g N => twTr σ H g N / twTr σ H 1 N

/-- The index maps on `ι × Fin 2`, acting on the first factor only. -/
def dbl (σ : Γ → ι → ι) : Γ → ι × Fin 2 → ι × Fin 2 := fun g x => (σ g x.1, x.2)

/-- `diag(1, t)`. -/
def kT (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, t]

lemma permM_dbl (σ : Γ → ι → ι) (g : Γ) : permM (dbl σ) g = permM σ g ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext ⟨z, a⟩ ⟨j, b⟩
  simp only [permM, dbl, Matrix.of_apply, Matrix.kronecker_apply, Matrix.one_apply, Prod.mk.injEq]
  rcases eq_or_ne a b with rfl | h2
  · by_cases h1 : σ g j = z <;> simp [h1]
  · by_cases h1 : σ g j = z <;> simp [h1, h2, h2.symm]

lemma pow_kron {κ : Type*} [Fintype κ] [DecidableEq κ] (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ) (N : ℕ) :
    (A ⊗ₖ B) ^ N = (A ^ N) ⊗ₖ (B ^ N) := by
  induction N with
  | zero => simp
  | succ N ih => rw [pow_succ, ih, ← Matrix.mul_kronecker_mul, pow_succ, pow_succ]

lemma trace_kT_pow (t : ℝ) (N : ℕ) : (kT t ^ N).trace = 1 + t ^ N := by
  unfold kT
  rw [Matrix.diagonal_pow, Matrix.trace_diagonal, Fin.sum_univ_two]
  simp

/-- **Tensoring with `diag(1, t)` multiplies every twisted trace by `1 + tᴺ`.** -/
theorem twTr_dbl (σ : Γ → ι → ι) (H : Matrix ι ι ℝ) (t : ℝ) (g : Γ) (N : ℕ) :
    twTr (dbl σ) (H ⊗ₖ kT t) g N = (1 + t ^ N) * twTr σ H g N := by
  unfold twTr
  rw [pow_kron, permM_dbl, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.trace_kronecker, trace_kT_pow]
  ring

theorem fixTr_dbl (σ : Γ → ι → ι) (H : Matrix ι ι ℝ) (t : ℝ) (N : ℕ) :
    fixTr (dbl σ) (H ⊗ₖ kT t) N = (1 + t ^ N) * fixTr σ H N := by
  unfold fixTr
  simp_rw [twTr_dbl]
  rw [← Finset.mul_sum]
  ring

/-- **Every ratio is unchanged** (`0 ≤ t`). -/
theorem ratio_dbl [One Γ] (σ : Γ → ι → ι) (H : Matrix ι ι ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ratioFn (dbl σ) (H ⊗ₖ kT t) = ratioFn σ H := by
  funext g N
  unfold ratioFn
  rw [twTr_dbl, twTr_dbl]
  have : (1 + t ^ N) ≠ 0 := by positivity
  rw [mul_div_mul_left _ _ this]

/-- The invariance of `H` under the index maps is kept. -/
theorem dbl_invariant (σ : Γ → ι → ι) (H : Matrix ι ι ℝ) (hH : ∀ g i i', H (σ g i) (σ g i') = H i i') (t : ℝ)
    (g : Γ) (x y : ι × Fin 2) : (H ⊗ₖ kT t) (dbl σ g x) (dbl σ g y) = (H ⊗ₖ kT t) x y := by
  simp only [dbl, Matrix.kroneckerMap_apply, hH]

/-- Nonnegative entries are kept (`0 ≤ t`). -/
theorem kron_nonneg (H : Matrix ι ι ℝ) (hH : ∀ i i', 0 ≤ H i i') {t : ℝ} (ht : 0 ≤ t) (x y : ι × Fin 2) :
    0 ≤ (H ⊗ₖ kT t) x y := by
  rw [Matrix.kronecker_apply]
  refine mul_nonneg (hH _ _) ?_
  unfold kT
  rw [Matrix.diagonal_apply]
  split_ifs with h
  · have hv : ∀ a : Fin 2, 0 ≤ (![1, t] : Fin 2 → ℝ) a := by intro a; fin_cases a <;> simp [ht]
    exact hv _
  · exact le_refl _

/-- **The numbers fail the rung after the factor.** With `0 ≤ s₂ ≤ s²` and `0 ≤ ρ ≤ t ≤ 1`, the numbers
`s' = (1 + tᴺ) s`, `s₂' = (1 + t²ᴺ) s₂` fail `(s'² − s₂') s'² < 2 ρᴺ s₂'²`. -/
theorem rung_fails_scaled {s s₂ ρ t : ℝ} (N : ℕ) (h0 : 0 ≤ s₂) (h1 : s₂ ≤ s ^ 2) (hρ : 0 ≤ ρ) (hρt : ρ ≤ t)
    (ht1 : t ≤ 1) :
    ¬ ((((1 + t ^ N) * s) ^ 2 - (1 + t ^ (2 * N)) * s₂) * ((1 + t ^ N) * s) ^ 2
        < 2 * ρ ^ N * ((1 + t ^ (2 * N)) * s₂) ^ 2) := by
  set u := t ^ N with hu
  have ht0 : 0 ≤ t := hρ.trans hρt
  have hu0 : 0 ≤ u := pow_nonneg ht0 N
  have hu1 : u ≤ 1 := pow_le_one₀ ht0 ht1
  have hρu : ρ ^ N ≤ u := pow_le_pow_left₀ hρ hρt N
  have hρ0 : 0 ≤ ρ ^ N := pow_nonneg hρ N
  have h2N : t ^ (2 * N) = u ^ 2 := by rw [hu, ← pow_mul, mul_comm]
  rw [h2N]
  intro hlt
  -- `(s'² − s₂') ≥ 2u s₂` and `s'² ≥ (1 + u)² s₂`
  have hs2 : 0 ≤ s ^ 2 := sq_nonneg s
  have hA : 2 * u * s₂ ≤ ((1 + u) * s) ^ 2 - (1 + u ^ 2) * s₂ := by nlinarith
  have hB : (1 + u) ^ 2 * s₂ ≤ ((1 + u) * s) ^ 2 := by nlinarith
  have hA0 : 0 ≤ 2 * u * s₂ := by positivity
  have hC : 2 * u * s₂ * ((1 + u) ^ 2 * s₂) ≤ (((1 + u) * s) ^ 2 - (1 + u ^ 2) * s₂) * ((1 + u) * s) ^ 2 :=
    mul_le_mul hA hB (by positivity) (hA0.trans hA)
  -- `(1 + u²)² ≤ (1 + u)²` on `[0, 1]`
  have hu2 : u ^ 2 ≤ u := by nlinarith
  have hu4 : u ^ 4 ≤ u ^ 2 := by nlinarith [sq_nonneg u]
  have hD : (1 + u ^ 2) ^ 2 ≤ (1 + u) ^ 2 := by nlinarith
  have hE : 2 * ρ ^ N * ((1 + u ^ 2) * s₂) ^ 2 ≤ 2 * u * s₂ * ((1 + u) ^ 2 * s₂) := by
    have : ((1 + u ^ 2) * s₂) ^ 2 = (1 + u ^ 2) ^ 2 * s₂ ^ 2 := by ring
    rw [this]
    have hs : 0 ≤ s₂ ^ 2 := sq_nonneg _
    have := mul_le_mul hρu hD (by positivity) hu0
    nlinarith
  linarith

/-- **The tensored data fail the rung**, whenever `0 ≤ fixTr(2N) ≤ fixTr(N)²` and `0 ≤ ρ ≤ t ≤ 1`. -/
theorem rung_fails_dbl (σ : Γ → ι → ι) (H : Matrix ι ι ℝ) (N : ℕ) (h0 : 0 ≤ fixTr σ H (2 * N))
    (h1 : fixTr σ H (2 * N) ≤ fixTr σ H N ^ 2) {ρ t : ℝ} (hρ : 0 ≤ ρ) (hρt : ρ ≤ t) (ht1 : t ≤ 1) :
    ¬ ((fixTr (dbl σ) (H ⊗ₖ kT t) N ^ 2 - fixTr (dbl σ) (H ⊗ₖ kT t) (2 * N)) * fixTr (dbl σ) (H ⊗ₖ kT t) N ^ 2
        < 2 * ρ ^ N * fixTr (dbl σ) (H ⊗ₖ kT t) (2 * N) ^ 2) := by
  rw [fixTr_dbl, fixTr_dbl]
  exact rung_fails_scaled N h0 h1 hρ hρt ht1

/-- The admissible data at a period `N`: the two inequalities every positive semidefinite invariant matrix has. -/
def Admissible (σ : Γ → ι → ι) (H : Matrix ι ι ℝ) (N : ℕ) : Prop :=
  0 ≤ fixTr σ H (2 * N) ∧ fixTr σ H (2 * N) ≤ fixTr σ H N ^ 2

theorem admissible_dbl (σ : Γ → ι → ι) (H : Matrix ι ι ℝ) (N : ℕ) (h : Admissible σ H N) {t : ℝ} (ht : 0 ≤ t)
    (ht1 : t ≤ 1) : Admissible (dbl σ) (H ⊗ₖ kT t) N := by
  obtain ⟨h0, h1⟩ := h
  have hu0 : 0 ≤ t ^ N := pow_nonneg ht N
  have hu1 : t ^ N ≤ 1 := pow_le_one₀ ht ht1
  have h2N : t ^ (2 * N) = (t ^ N) ^ 2 := by rw [← pow_mul, mul_comm]
  refine ⟨?_, ?_⟩
  · rw [fixTr_dbl]; positivity
  · rw [fixTr_dbl, fixTr_dbl, h2N]
    have : (1 + (t ^ N) ^ 2) ≤ (1 + t ^ N) ^ 2 := by nlinarith
    calc (1 + (t ^ N) ^ 2) * fixTr σ H (2 * N) ≤ (1 + t ^ N) ^ 2 * fixTr σ H (2 * N) :=
          mul_le_mul_of_nonneg_right this h0
      _ ≤ (1 + t ^ N) ^ 2 * fixTr σ H N ^ 2 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ((1 + t ^ N) * fixTr σ H N) ^ 2 := by ring

end matrix

/-- **No condition on the ratios alone gives the rung.** Fix a period `N` and `0 ≤ ρ < 1`. If a condition `P` on ratio
functions implied the rung inequality at `N` for every admissible finite data (any finite index type in `Type`, any
index maps, any real matrix), then `P` would hold of the ratios of no admissible data. -/
theorem no_ratio_criterion {Γ : Type} [Fintype Γ] [One Γ] (N : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (P : (Γ → ℕ → ℝ) → Prop)
    (hP : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (σ : Γ → ι → ι) (H : Matrix ι ι ℝ), Admissible σ H N →
      P (ratioFn σ H) →
        (fixTr σ H N ^ 2 - fixTr σ H (2 * N)) * fixTr σ H N ^ 2 < 2 * ρ ^ N * fixTr σ H (2 * N) ^ 2)
    (ι : Type) [Fintype ι] [DecidableEq ι] (σ : Γ → ι → ι) (H : Matrix ι ι ℝ) (hA : Admissible σ H N) :
    ¬ P (ratioFn σ H) := by
  intro hPH
  have h := hP (ι × Fin 2) (dbl σ) (H ⊗ₖ kT ρ) (admissible_dbl σ H N hA hρ hρ1)
    (by rw [ratio_dbl σ H hρ]; exact hPH)
  exact rung_fails_dbl σ H N hA.1 hA.2 hρ le_rfl hρ1 h

/-! ## On their numbers -/

section numbers

variable {G : YM.Gauge} {n : YM.Lattice.Side}

/-- **On their numbers**: the functions `(1 + tᴺ) twistZ g N` have the ratios of `twistZ` at every `g` and `N`, and
their cube average fails the rung inequality at every `N > 0` and every `0 ≤ ρ ≤ t ≤ 1`. -/
theorem rung_fails_scaled_ZA (β : ℝ) (hβ : 0 ≤ β) {N : ℕ} (hN : 0 < N) {ρ t : ℝ} (hρ : 0 ≤ ρ) (hρt : ρ ≤ t)
    (ht1 : t ≤ 1) :
    (∀ (g : CubeG) (M : ℕ),
      ((1 + t ^ M : ℝ) : ℂ) * twistZ (G := G) (n := n) β g M / (((1 + t ^ M : ℝ) : ℂ) * twistZ (G := G) (n := n) β 1 M)
        = twistZ (G := G) (n := n) β g M / twistZ (G := G) (n := n) β 1 M) ∧
    ¬ ((((1 + t ^ N) * (ZA (G := G) (n := n) β N).re) ^ 2
          - (1 + t ^ (2 * N)) * (ZA (G := G) (n := n) β (2 * N)).re)
        * ((1 + t ^ N) * (ZA (G := G) (n := n) β N).re) ^ 2
      < 2 * ρ ^ N * ((1 + t ^ (2 * N)) * (ZA (G := G) (n := n) β (2 * N)).re) ^ 2) := by
  have ht0 : 0 ≤ t := hρ.trans hρt
  refine ⟨fun g M => ?_, ?_⟩
  · have : ((1 + t ^ M : ℝ) : ℂ) ≠ 0 := by
      have : (0 : ℝ) < 1 + t ^ M := by positivity
      exact_mod_cast this.ne'
    rw [mul_div_mul_left _ _ this]
  · obtain ⟨-, -, h3, -, -⟩ := ZA_facts (G := G) (n := n) β hβ hN
    have h0 := (ZA_facts (G := G) (n := n) β hβ (show 0 < 2 * N by omega)).2.2.2.2
    exact rung_fails_scaled N h0.le h3 hρ hρt ht1

end numbers

end YangMills.CubeSkeleton
