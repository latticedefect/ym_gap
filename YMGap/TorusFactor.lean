import YMGap.TorusWinding
import YMGap.FactorChange

/-!
# The change of factor on their lattice, and the recursion along changing blocks (2026-11-18)

Tom, 2026-11-18: "Yes, work on it" (the change of factor between blocks). `FactorChange.lean` proves the change of
factor from two properties of a trace (`L ≤ 0`, subadditive in each period) and a bound below. This module proves
those for the extension `torusL` of their partition functions, and runs the box recursion along blocks that change.

## What is here

**1. A trace is submultiplicative.** For a spectrum `Z(N + M) ≤ Z(N) Z(M)` (`Z_add_le`); for any transfer kernel
(`Zc_add_le`); for the line of a cross-section, `gL (N + M) ≤ gL N + gL M` and `gL ≤ 0` (`gL_add_le`,
`gL_nonpos`).

**2. The extension.** **`torus_subadd`**: `torusL G β` is nonpositive and subadditive in each period.
**`torus_lower`**: `torusL G β x ≥ −12 β · vol x` (every plaquette costs at most `2`; six planes at each site).
**`torus_change_of_factor`**: for `β ≥ 0`, `b ≥ 2`, `c ≥ 1` and a positive box `y` whose box defect per copy is
below the threshold of `b`: `nd c y ≤ 2 nd b y`.

**3. The recursion along changing blocks** (abstract, in any number of directions). The threshold is
`BoxWinding.theta d b = 1/(64 · 36^{d−1} · b^{2(d−1)})`, for the box defect per copy `nd`. `Budget d b`: each block
is at least two and `4 κ(b_{j+1}) ≤ K_d^{b_j − 1}`: the next block is at most exponential in the present one (in
four directions `432 b_{j+1}⁶ ≤ 27648^{b_j − 1}`; a constant block keeps it, `budget_const`).
`ReserveBudget d b τ`: the budget with a reserve `τ_j ≥ 0` out of which a large block is paid,
`4 κ(b_{j+1}) ≤ K_d^{b_j − 1} exp(W_{j+1}(τ_j − τ_{j+1}))`, `W_{j+1} = b₀ ⋯ b_j`; `Budget` is the case `τ = 0`
(`reserve_of_budget`).
**`block_chain`**: from `nd_{b₀} x₀ ≤ θ(b₀) ρ e^{−τ₀}` with `0 ≤ ρ ≤ 1`, at the box `x_k = (b₀ ⋯ b_{k−1}) x₀`:
`nd_{b_k} x_k ≤ θ(b_k) ρ^{W_k} e^{−W_k τ_k}`. Each step is one winding by the present block
(`BoxWinding.nd_wind_sharp`) and one change of factor to the next (`FactorChange.nd_change_of_factor`). The rate
`ρ` is kept; the reserve is paid once, as the factor `e^{−τ₀}` in the start.
**`reserveBudget_of_log_le`**: if every block is at most a constant times the product of the earlier ones,
`log b_{j+1} ≤ log(b₀ ⋯ b_j) + B₀`, the blocks keep the budget with the reserve
`τ_k = (A + e (B₀ + 2 + log W_k))/W_k` (`reserve`, `reserve_step`), `A = log(16 · 3^{d−1})`, `e = 2(d − 1)`,
whose start is `τ₀ = A + e (B₀ + 2)`. Their calendar gives that bound (`BoxDoor.log_block_le`, from
`Schedule.Gentle`).

**4. On their lattice.** **`torus_block_defect`**: the same from the box defect per copy of the start cube, with
a reserve. **`wilson_block_defect`**, **`wilson_block_ratio`**: if
`log Z(n₀) − log Z(b₀ n₀)/b₀⁴ ≤ θ(b₀) ρ` for their partition functions at one coupling, `θ(b₀) = 1/(2985984 b₀⁶)`,
and the blocks keep the budget, then at the side `n = n₀ b₀ ⋯ b_{k−1}` the time defect at the torus's own period is
at most `ρ^{b₀ ⋯ b_{k−1}}/16` and the time transfer spectrum over the cube of side `n` has ratio `ρ^{1/n₀}`.

## What it does not give

The start inequality at a coupling of their family. The door along the family is the next module.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.TorusFactor

open Function Set Filter MeasureTheory Finset
open YM YM.Lattice YM.Wilson YM.Slice YM.TimeKernel YM.Analysis
open YangMills.SliceGaussLaw YangMills.TraceConcentration YangMills.SpaceTick
open YangMills.TorusLeaf YangMills.TorusLattice YangMills.TorusExtension YangMills.TorusWinding
open YangMills.BoxWinding YangMills.FactorChange YangMills.CubicRoute YangMills.TimeDefectRoute
open scoped Topology

/-! ### A trace is submultiplicative -/

section Spectrum

variable {κ : Type*} [Fintype κ] (S : Spectrum κ)

lemma Z_add_le (N M : ℕ) : S.Z (N + M) ≤ S.Z N * S.Z M := by
  unfold Spectrum.Z
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [pow_add]
  exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := fun j => S.lam j ^ M) (fun j _ => pow_nonneg (S.nonneg j) M) (mem_univ i))
    (pow_nonneg (S.nonneg i) N)

end Spectrum

section Kernel

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  [MetricSpace X] [BorelSpace X] [CompactSpace X] [SecondCountableTopology X]

theorem Zc_add_le (T : K X) (h : NNKernel T) (hT : Continuous (uncurry T))
    (hpos : ∀ M, 0 < M → 0 < Zc μ T M) {N M : ℕ} (hN : 0 < N) (hM : 0 < M) :
    Zc μ T (N + M) ≤ Zc μ T N * Zc μ T M := by
  have hne : closed μ (List.replicate N T) ≠ 0 := fun h0 => by
    have := hpos N hN
    unfold Zc at this
    rw [h0] at this
    simp at this
  have hS := eventually_spectrum μ T h hT hN hne
  refine le_of_tendsto_of_tendsto (quadZ_tendsto μ T h hT (by omega : 0 < N + M))
    ((quadZ_tendsto μ T h hT hN).mul (quadZ_tendsto μ T h hT hM)) ?_
  filter_upwards [hS] with k hSk
  obtain ⟨S, hZ⟩ := hSk
  have := Z_add_le S N M
  simp only [hZ] at this
  exact this

/-- The line of a kernel is subadditive in the period. -/
theorem lineL_add_le (T : K X) (h : NNKernel T) (hT : Continuous (uncurry T))
    (hpos : ∀ M, 0 < M → 0 < Zc μ T M) (N M : ℕ) :
    lineL μ T (N + M) ≤ lineL μ T N + lineL μ T M := by
  rcases Nat.eq_zero_or_pos N with h0 | hN
  · subst h0
    simp [lineL]
  rcases Nat.eq_zero_or_pos M with h0 | hM
  · subst h0
    simp [lineL]
  have hNM : N + M ≠ 0 := by omega
  unfold lineL
  rw [if_neg hNM, if_neg hN.ne', if_neg hM.ne']
  have hle := Zc_add_le T h hT hpos hN hM
  have h1 := Real.log_le_log (hpos (N + M) (by omega)) hle
  rw [Real.log_mul (hpos N hN).ne' (hpos M hM).ne'] at h1
  exact h1

end Kernel

/-! ### The line of a cross-section -/

variable (G : Gauge) (β : ℝ)

open scoped Matrix.Norms.Frobenius in
theorem gL_add_le (a : Axis) (y : Flat a → Side) (hβ : 0 ≤ β) (N M : ℕ) :
    gL G a y β (N + M) ≤ gL G a y β N + gL G a y β M := by
  letI : @BorelSpace (GLeaf G a y) (MetricSpace.toPseudoMetricSpace (α := GLeaf G a y)).toUniformSpace.toTopologicalSpace (inferInstance : MeasurableSpace _) := borelGLeaf _
  letI : @SecondCountableTopology (GLeaf G a y) (MetricSpace.toPseudoMetricSpace (α := GLeaf G a y)).toUniformSpace.toTopologicalSpace := secondGLeaf _
  letI : @CompactSpace (GLeaf G a y) (MetricSpace.toPseudoMetricSpace (α := GLeaf G a y)).toUniformSpace.toTopologicalSpace := (inferInstance : CompactSpace (GLeaf G a y))
  exact lineL_add_le (μ := gtrans G a y) _ (gstep_positive a hβ) (gheat_possible a β)
    (fun M hM => gZ_pos a β hβ hM) N M

theorem gL_nonpos (a : Axis) (y : Flat a → Side) (hβ : 0 ≤ β) (N : ℕ) : gL G a y β N ≤ 0 := by
  unfold gL
  split_ifs with h0
  · exact le_rfl
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
    have hb := gZ_bounds (G := G) (y := y) a β hβ m
    have hpos := gZ_pos (G := G) (y := y) a β hβ (Nat.succ_pos m)
    exact Real.log_nonpos hpos.le hb.2

/-! ### The extension -/

lemma torusL_line_of_others {x : Fin 4 → ℕ} (i : Fin 4) (hx : ∀ j, j ≠ i → 0 < x j) :
    ∃ hx' : ∀ j, 0 < Function.update x i 1 j,
      ∀ M, torusL G β (Function.update x i M)
        = gL G (axisOf i) (rest (axisOf i) (periodsOf (Function.update x i 1) hx')) β M := by
  have hx' : ∀ j, 0 < Function.update x i 1 j := by
    intro j
    by_cases hj : j = i
    · subst hj; simp
    · rw [Function.update_of_ne hj]; exact hx j hj
  refine ⟨hx', fun M => ?_⟩
  have := torusL_line G β hx' i (axisOf i) rfl M
  rwa [Function.update_idem] at this

/-- **The extension has the two properties of a trace**, for `β ≥ 0`: it is nonpositive and subadditive in the
period of each direction. -/
theorem torus_subadd (hβ : 0 ≤ β) : Subadd (torusL G β) where
  nonpos x := by
    by_cases hx : ∀ j, 0 < x j
    · have h1 := torusL_line G β hx 0 (axisOf 0) rfl (x 0)
      rw [Function.update_eq_self] at h1
      rw [h1]
      exact gL_nonpos G β _ _ hβ _
    · rw [torusL_of_not_pos G β hx]
  sub i x N M := by
    by_cases hx : ∀ j, j ≠ i → 0 < x j
    · obtain ⟨hx', hline⟩ := torusL_line_of_others G β i hx
      rw [hline, hline, hline]
      exact gL_add_le G β _ _ hβ N M
    · rw [not_forall] at hx
      obtain ⟨j, hj⟩ := hx
      rw [Classical.not_imp] at hj
      obtain ⟨hji, hj0⟩ := hj
      have hnot : ∀ v : ℕ, ¬ ∀ l, 0 < Function.update x i v l := by
        intro v hall
        have := hall j
        rw [Function.update_of_ne hji] at this
        exact hj0 this
      rw [torusL_of_not_pos G β (hnot _), torusL_of_not_pos G β (hnot _), torusL_of_not_pos G β (hnot _)]
      norm_num

/-- The Wilson weight is continuous. -/
lemma xbare_cont {x : Axis → Side} : Continuous (xbare (G := G) (x := x) β) := by
  unfold xbare xenergy xface
  fun_prop

/-- The partition function of the torus is at least `exp(−12 β vol)`. -/
lemma boxZ_ge {x : Axis → Side} (hβ : 0 ≤ β) :
    Real.exp (-β * (2 * Fintype.card (XSite x × AxPair))) ≤ boxZ G x β := by
  have hpt : ∀ U : XConfig G x,
      Real.exp (-β * (2 * Fintype.card (XSite x × AxPair))) ≤ xbare β U := by
    intro U
    unfold xbare
    rw [Real.exp_le_exp]
    have hE : xenergy U ≤ 2 * Fintype.card (XSite x × AxPair) := by
      unfold xenergy
      calc ∑ f : XSite x × AxPair, G.price (xface U f) ≤ ∑ _f : XSite x × AxPair, (2 : ℝ) :=
            Finset.sum_le_sum fun f _ => (G.price_range _).2
        _ = 2 * Fintype.card (XSite x × AxPair) := by simp [mul_comm]
    nlinarith
  have hint : Integrable (xbare (G := G) (x := x) β) (xprior G x) :=
    (xbare_cont G β).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h := integral_mono (integrable_const (Real.exp (-β * (2 * Fintype.card (XSite x × AxPair))))) hint hpt
  unfold boxZ
  simpa using h

lemma card_axPair : Fintype.card AxPair = 6 := by decide

lemma card_xsite (x : Axis → Side) : Fintype.card (XSite x) = ∏ j, ((x j : ℕ+) : ℕ) := by
  rw [Fintype.card_pi]
  exact Finset.prod_congr rfl fun j _ => ZMod.card _

/-- **The bound below**: `torusL G β x ≥ −12 β · vol x`. -/
theorem torus_lower (hβ : 0 ≤ β) (x : Fin 4 → ℕ) : -(12 * β) * FactorChange.vol x ≤ torusL G β x := by
  by_cases hx : ∀ j, 0 < x j
  · unfold torusL
    rw [dif_pos hx]
    have hge := boxZ_ge G β (x := periodsOf x hx) hβ
    have hlog := Real.log_le_log (Real.exp_pos _) hge
    rw [Real.log_exp] at hlog
    have hcard : (Fintype.card (XSite (periodsOf x hx) × AxPair) : ℝ) = FactorChange.vol x * 6 := by
      rw [Fintype.card_prod, card_axPair, card_xsite]
      push_cast
      congr 1
      unfold FactorChange.vol
      have e : ∀ j : Axis, (((periodsOf x hx j : ℕ+) : ℕ) : ℝ) = (x (axisOf.symm j) : ℝ) := fun j => rfl
      rw [Finset.prod_congr rfl fun j _ => e j]
      exact Equiv.prod_comp axisOf.symm fun i => (x i : ℝ)
    rw [hcard] at hlog
    linarith
  · rw [torusL_of_not_pos G β hx]
    rw [not_forall] at hx
    obtain ⟨j, hj⟩ := hx
    have hv : FactorChange.vol x = 0 := by
      unfold FactorChange.vol
      refine Finset.prod_eq_zero (mem_univ j) ?_
      have : x j = 0 := by omega
      simp [this]
    rw [hv]
    simp

/-- **The change of factor on their lattice.** For `β ≥ 0`, `b ≥ 2`, `c ≥ 1` and a positive box `y` whose box
defect per copy is below the threshold of `b`: `nd c y ≤ 2 nd b y`. -/
theorem torus_change_of_factor (hβ : 0 ≤ β) {b : ℕ} (hb : 2 ≤ b) {c : ℕ} (hc : 1 ≤ c) {y : Fin 4 → ℕ}
    (hy : FactorChange.Pos y) (hΔ : nd b (torusL G β) y ≤ theta (Fintype.card (Fin 4)) b) :
    nd c (torusL G β) y ≤ 2 * nd b (torusL G β) y :=
  nd_change_of_factor (torus_subadd G β hβ) (by positivity : (0 : ℝ) ≤ 12 * β) (torus_lower G β hβ) hb
    (torus_windPositivity G β hβ hb) hc hy hΔ

/-! ### The recursion along changing blocks -/

section Chain

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- **The budget of a sequence of blocks**: each is at least two, and the next is at most exponential in the
present one: `4 κ(b_{j+1}) ≤ K_d^{b_j − 1}`, with `κ(b) = 4 · 3^{d−1} b^{2(d−1)}` and `K_d = 16 · 12^{d−1}`
(`BoxWinding.kap`, `Kd`). In four directions: `432 b_{j+1}⁶ ≤ 27648^{b_j − 1}`. -/
def Budget (d : ℕ) (b : ℕ → ℕ) : Prop :=
  ∀ j, 2 ≤ b j ∧ 4 * kap (b (j + 1)) d ≤ Kd d ^ (b j - 1)

/-- **A constant block keeps the budget.** -/
theorem budget_const (d : ℕ) {b : ℕ} (hb : 2 ≤ b) : Budget d (fun _ => b) :=
  fun _ => ⟨hb, four_kap_le d hb⟩

/-- **The budget with a reserve.** A sequence `τ_j ≥ 0` out of which a large block is paid:
`4 κ(b_{j+1}) ≤ K_d^{b_j − 1} · exp(W_{j+1} (τ_j − τ_{j+1}))`, `W_{j+1} = b₀ ⋯ b_j`. The reserve is spent in
proportion to the size the chain has reached, so one start of size `τ₀` pays for all the blocks. `Budget` is the
case `τ = 0`. -/
def ReserveBudget (d : ℕ) (b : ℕ → ℕ) (τ : ℕ → ℝ) : Prop :=
  ∀ j, 2 ≤ b j ∧ 0 ≤ τ j ∧
    4 * kap (b (j + 1)) d
      ≤ Kd d ^ (b j - 1) * Real.exp (((BlockRoute.W b (j + 1) : ℕ) : ℝ) * (τ j - τ (j + 1)))

lemma reserve_of_budget {d : ℕ} {b : ℕ → ℕ} (h : Budget d b) : ReserveBudget d b (fun _ => 0) :=
  fun j => ⟨(h j).1, le_rfl, by simpa using (h j).2⟩

/-- The reserve `τ_k = (A + e (B₀ + 2 + log W_k)) / W_k`, `W_k = b₀ ⋯ b_{k−1}`. -/
def reserve (A e B₀ : ℝ) (b : ℕ → ℕ) (k : ℕ) : ℝ :=
  (A + e * (B₀ + 2 + Real.log ((BlockRoute.W b k : ℕ) : ℝ))) / ((BlockRoute.W b k : ℕ) : ℝ)

lemma reserve_zero (A e B₀ : ℝ) (b : ℕ → ℕ) : reserve A e B₀ b 0 = A + e * (B₀ + 2) := by
  simp [reserve]

lemma reserve_nonneg {A e B₀ : ℝ} (hA : 0 ≤ A) (he : 0 ≤ e) (hB₀ : 0 ≤ B₀) {b : ℕ → ℕ} (hb : ∀ j, 2 ≤ b j)
    (k : ℕ) : 0 ≤ reserve A e B₀ b k := by
  have hwR : (1 : ℝ) ≤ ((BlockRoute.W b k : ℕ) : ℝ) := by exact_mod_cast BlockRoute.W_pos hb k
  have hs0 : 0 ≤ Real.log ((BlockRoute.W b k : ℕ) : ℝ) := Real.log_nonneg hwR
  unfold reserve
  exact div_nonneg (add_nonneg hA (mul_nonneg he (by linarith))) (by linarith)

/-- One step of the reserve: it releases `A + e (log W_{j+1} + B₀)` at the box `W_{j+1}`. -/
lemma reserve_step {A e B₀ : ℝ} (hA : 0 ≤ A) (he : 0 ≤ e) (hB₀ : 0 ≤ B₀) {b : ℕ → ℕ} (hb : ∀ j, 2 ≤ b j)
    (j : ℕ) :
    A + e * (Real.log ((BlockRoute.W b (j + 1) : ℕ) : ℝ) + B₀)
      ≤ ((BlockRoute.W b (j + 1) : ℕ) : ℝ) * (reserve A e B₀ b j - reserve A e B₀ b (j + 1)) := by
  have hbR : (2 : ℝ) ≤ (b j : ℝ) := by exact_mod_cast hb j
  have hwR : (1 : ℝ) ≤ ((BlockRoute.W b j : ℕ) : ℝ) := by exact_mod_cast BlockRoute.W_pos hb j
  have hwne : ((BlockRoute.W b j : ℕ) : ℝ) ≠ 0 := by linarith
  have hbne : (b j : ℝ) ≠ 0 := by linarith
  have hs0 : 0 ≤ Real.log ((BlockRoute.W b j : ℕ) : ℝ) := Real.log_nonneg hwR
  have hW1 : ((BlockRoute.W b (j + 1) : ℕ) : ℝ) = ((BlockRoute.W b j : ℕ) : ℝ) * (b j : ℝ) := by
    rw [BlockRoute.W_succ]; push_cast; ring
  have hlogW1 : Real.log ((BlockRoute.W b (j + 1) : ℕ) : ℝ)
      = Real.log ((BlockRoute.W b j : ℕ) : ℝ) + Real.log (b j : ℝ) := by
    rw [hW1, Real.log_mul hwne hbne]
  have hdiff : ((BlockRoute.W b (j + 1) : ℕ) : ℝ) * (reserve A e B₀ b j - reserve A e B₀ b (j + 1))
      = ((b j : ℝ) - 1) * (A + e * (B₀ + 2 + Real.log ((BlockRoute.W b j : ℕ) : ℝ)))
        - e * Real.log (b j : ℝ) := by
    unfold reserve
    rw [hlogW1, hW1]
    field_simp
    ring
  rw [hdiff, hlogW1]
  have hlogb : Real.log (b j : ℝ) ≤ (b j : ℝ) - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have h1 : (0 : ℝ) ≤ (b j : ℝ) - 2 := by linarith
  have h2 : 0 ≤ A + e * B₀ + e * Real.log ((BlockRoute.W b j : ℕ) : ℝ) :=
    add_nonneg (add_nonneg hA (mul_nonneg he hB₀)) (mul_nonneg he hs0)
  have h3 : 0 ≤ (b j : ℝ) - 1 - Real.log (b j : ℝ) := by linarith
  nlinarith [mul_nonneg h1 h2, mul_nonneg he h3]

/-- **A reserve exists when every block is at most a constant times the product of the earlier ones.** If
`log b_{j+1} ≤ log(b₀ ⋯ b_j) + B₀` for every `j`, the blocks keep the budget with the reserve
`τ_k = (A + e (B₀ + 2 + log W_k)) / W_k`, `A = log(16 · 3^{d−1})`, `e = 2(d − 1)`. Its start is
`τ₀ = A + e (B₀ + 2)`. -/
theorem reserveBudget_of_log_le (d : ℕ) {b : ℕ → ℕ} (hb : ∀ j, 2 ≤ b j) {B₀ : ℝ} (hB₀ : 0 ≤ B₀)
    (hlog : ∀ j, Real.log (b (j + 1) : ℝ) ≤ Real.log ((BlockRoute.W b (j + 1) : ℕ) : ℝ) + B₀) :
    ReserveBudget d b (reserve (Real.log (16 * 3 ^ (d - 1))) (((2 * (d - 1) : ℕ)) : ℝ) B₀ b) := by
  have hA : (0 : ℝ) ≤ Real.log (16 * 3 ^ (d - 1)) := by
    apply Real.log_nonneg
    have : (1 : ℝ) ≤ 3 ^ (d - 1) := one_le_pow₀ (by norm_num)
    linarith
  have he : (0 : ℝ) ≤ (((2 * (d - 1) : ℕ)) : ℝ) := Nat.cast_nonneg _
  intro j
  refine ⟨hb j, reserve_nonneg hA he hB₀ hb j, ?_⟩
  have hstep := reserve_step hA he hB₀ hb j
  have hbR : (2 : ℝ) ≤ (b (j + 1) : ℝ) := by exact_mod_cast hb (j + 1)
  have hkap : Real.log (4 * kap (b (j + 1)) d)
      = Real.log (16 * 3 ^ (d - 1)) + (((2 * (d - 1) : ℕ)) : ℝ) * Real.log (b (j + 1) : ℝ) := by
    unfold kap
    have e1 : 4 * (4 * 3 ^ (d - 1) * (b (j + 1) : ℝ) ^ (2 * (d - 1)))
        = (16 * 3 ^ (d - 1)) * (b (j + 1) : ℝ) ^ (2 * (d - 1)) := by ring
    rw [e1, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have hle : Real.log (4 * kap (b (j + 1)) d)
      ≤ ((BlockRoute.W b (j + 1) : ℕ) : ℝ)
        * (reserve (Real.log (16 * 3 ^ (d - 1))) (((2 * (d - 1) : ℕ)) : ℝ) B₀ b j
          - reserve (Real.log (16 * 3 ^ (d - 1))) (((2 * (d - 1) : ℕ)) : ℝ) B₀ b (j + 1)) := by
    rw [hkap]
    have := mul_le_mul_of_nonneg_left (hlog j) he
    linarith
  have hkpos : 0 < 4 * kap (b (j + 1)) d := by
    have := kap_pos (by have := hb (j + 1); omega : 0 < b (j + 1)) d
    linarith
  have h1 : 4 * kap (b (j + 1)) d
      ≤ Real.exp (((BlockRoute.W b (j + 1) : ℕ) : ℝ)
        * (reserve (Real.log (16 * 3 ^ (d - 1))) (((2 * (d - 1) : ℕ)) : ℝ) B₀ b j
          - reserve (Real.log (16 * 3 ^ (d - 1))) (((2 * (d - 1) : ℕ)) : ℝ) B₀ b (j + 1))) := by
    calc 4 * kap (b (j + 1)) d = Real.exp (Real.log (4 * kap (b (j + 1)) d)) := (Real.exp_log hkpos).symm
      _ ≤ _ := Real.exp_le_exp.mpr hle
  have hK1 : (1 : ℝ) ≤ Kd d ^ (b j - 1) := one_le_pow₀ (by have := Kd_ge d; linarith)
  have hexp0 := Real.exp_pos (((BlockRoute.W b (j + 1) : ℕ) : ℝ)
        * (reserve (Real.log (16 * 3 ^ (d - 1))) (((2 * (d - 1) : ℕ)) : ℝ) B₀ b j
          - reserve (Real.log (16 * 3 ^ (d - 1))) (((2 * (d - 1) : ℕ)) : ℝ) B₀ b (j + 1)))
  nlinarith

variable {L : (ι → ℕ) → ℝ}

/-- **The recursion along changing blocks.** With the two properties of a trace, a bound below, the positivity for
every factor and the budget with a reserve `τ`: from `nd_{b₀} x₀ ≤ θ(b₀) ρ e^{−τ₀}`, `0 ≤ ρ ≤ 1`, at the box
`x_k = (b₀ ⋯ b_{k−1}) x₀`: `nd_{b_k} x_k ≤ θ(b_k) ρ^{W_k} e^{−W_k τ_k}`, `W_k = b₀ ⋯ b_{k−1}`. Each step is one
winding by the present block (`BoxWinding.nd_wind_sharp`) and one change of factor to the next
(`FactorChange.nd_change_of_factor`); the rate `ρ` is kept, and the reserve is paid once, in the start. -/
theorem block_chain [Nonempty ι] (h : Subadd L) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hlow : ∀ x, -c₀ * vol x ≤ L x)
    (hW : ∀ b, 2 ≤ b → WindPositivity b L) {b : ℕ → ℕ} {τ : ℕ → ℝ}
    (hB : ReserveBudget (Fintype.card ι) b τ)
    {x₀ : ι → ℕ} (hx₀ : Pos x₀) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (h0 : nd (b 0) L x₀ ≤ theta (Fintype.card ι) (b 0) * (ρ * Real.exp (-τ 0))) (k : ℕ) :
    nd (b k) L (scal (BlockRoute.W b k) x₀)
      ≤ theta (Fintype.card ι) (b k)
        * (ρ ^ (BlockRoute.W b k) * Real.exp (-(((BlockRoute.W b k : ℕ) : ℝ) * τ k))) := by
  induction k with
  | zero =>
    have e : BlockRoute.W b 0 = 1 := by simp [BlockRoute.W]
    rw [e, scal_one]
    simpa using h0
  | succ k ih =>
    set d := Fintype.card ι with hd
    set w := BlockRoute.W b k with hw
    have hwpos : 0 < w := BlockRoute.W_pos (fun j => (hB j).1) k
    have hbk := (hB k).1
    have hbk1 := (hB (k + 1)).1
    have hτk := (hB k).2.1
    set y := scal w x₀ with hy
    have hyPos : Pos y := pos_scal hwpos hx₀
    have hθ0 := theta_pos d hbk
    have hρw0 : 0 ≤ ρ ^ w := pow_nonneg hρ0 w
    have hρw1 : ρ ^ w ≤ 1 := pow_le_one₀ hρ0 hρ1
    have hwτ : 0 ≤ (w : ℝ) * τ k := mul_nonneg (Nat.cast_nonneg w) hτk
    have hEw0 : 0 < Real.exp (-((w : ℝ) * τ k)) := Real.exp_pos _
    have hEw1 : Real.exp (-((w : ℝ) * τ k)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hr0 : 0 ≤ ρ ^ w * Real.exp (-((w : ℝ) * τ k)) := mul_nonneg hρw0 hEw0.le
    have hr1 : ρ ^ w * Real.exp (-((w : ℝ) * τ k)) ≤ 1 := by nlinarith
    have haθ : nd (b k) L y ≤ theta d (b k) := by nlinarith
    -- one winding by the present block
    have hsharp : nd (b k) L (scal (b k) y)
        ≤ 2 * (ρ ^ w * Real.exp (-((w : ℝ) * τ k)) / Kd d) ^ (b k) :=
      nd_wind_sharp hbk (hW _ hbk) y hr1 ih
    have hstill : nd (b k) L (scal (b k) y) ≤ theta d (b k) := (nd_wind_mono hbk (hW _ hbk) y haθ).2
    -- the next box
    have ebox : scal (b k) y = scal (BlockRoute.W b (k + 1)) x₀ := by
      rw [hy, scal_scal, BlockRoute.W_succ, ← hw, mul_comm]
    have hy'Pos : Pos (scal (b k) y) := pos_scal (by omega) hyPos
    -- the change of factor
    have hcf := nd_change_of_factor h hc₀ hlow hbk (hW _ hbk) (c := b (k + 1)) (by omega) hy'Pos hstill
    -- the budget
    have hK := Kd_ge d
    have hK0 : 0 < Kd d := by linarith
    have hkap := kap_pos (by omega : 0 < b (k + 1)) d
    have hbudget := (hB k).2.2
    have hb1 : b k = (b k - 1) + 1 := by omega
    have hKb : Kd d ^ (b k) = Kd d ^ (b k - 1) * Kd d := by
      nth_rw 1 [hb1]; rw [pow_succ]
    have hKp : 0 < Kd d ^ (b k - 1) := pow_pos hK0 _
    have hW1 : ((BlockRoute.W b (k + 1) : ℕ) : ℝ) = (w : ℝ) * (b k : ℝ) := by
      rw [BlockRoute.W_succ, ← hw]; push_cast; ring
    have hρb : 0 ≤ ρ ^ (w * b k) := pow_nonneg hρ0 _
    -- the power of the present bound
    have hpow : (ρ ^ w * Real.exp (-((w : ℝ) * τ k))) ^ (b k)
        = ρ ^ (w * b k) * Real.exp (-(((BlockRoute.W b (k + 1) : ℕ) : ℝ) * τ k)) := by
      rw [mul_pow, ← pow_mul, ← Real.exp_nat_mul, hW1]
      congr 2
      ring
    have hE1 : 0 < Real.exp (-(((BlockRoute.W b (k + 1) : ℕ) : ℝ) * τ k)) := Real.exp_pos _
    have hEE : Real.exp (((BlockRoute.W b (k + 1) : ℕ) : ℝ) * (τ k - τ (k + 1)))
          * Real.exp (-(((BlockRoute.W b (k + 1) : ℕ) : ℝ) * τ k))
        = Real.exp (-(((BlockRoute.W b (k + 1) : ℕ) : ℝ) * τ (k + 1))) := by
      rw [← Real.exp_add]; congr 1; ring
    have hmain : 4 * kap (b (k + 1)) d * Real.exp (-(((BlockRoute.W b (k + 1) : ℕ) : ℝ) * τ k))
        ≤ Kd d ^ (b k - 1) * Real.exp (-(((BlockRoute.W b (k + 1) : ℕ) : ℝ) * τ (k + 1))) := by
      have h7 := mul_le_mul_of_nonneg_right hbudget hE1.le
      have h8 : Kd d ^ (b k - 1) * Real.exp (((BlockRoute.W b (k + 1) : ℕ) : ℝ) * (τ k - τ (k + 1)))
            * Real.exp (-(((BlockRoute.W b (k + 1) : ℕ) : ℝ) * τ k))
          = Kd d ^ (b k - 1) * Real.exp (-(((BlockRoute.W b (k + 1) : ℕ) : ℝ) * τ (k + 1))) := by
        rw [mul_assoc, hEE]
      rw [h8] at h7
      exact h7
    have h5 : nd (b (k + 1)) L (scal (b k) y)
        ≤ ρ ^ (w * b k) * (4 * Real.exp (-(((BlockRoute.W b (k + 1) : ℕ) : ℝ) * τ k))
          / (Kd d ^ (b k - 1) * Kd d)) := by
      have e1 : 2 * (2 * (ρ ^ w * Real.exp (-((w : ℝ) * τ k)) / Kd d) ^ (b k))
          = ρ ^ (w * b k) * (4 * Real.exp (-(((BlockRoute.W b (k + 1) : ℕ) : ℝ) * τ k))
            / (Kd d ^ (b k - 1) * Kd d)) := by
        rw [div_pow, hKb, hpow]; ring
      linarith
    have h6 : 4 * Real.exp (-(((BlockRoute.W b (k + 1) : ℕ) : ℝ) * τ k)) / (Kd d ^ (b k - 1) * Kd d)
        ≤ Real.exp (-(((BlockRoute.W b (k + 1) : ℕ) : ℝ) * τ (k + 1))) / (Kd d * kap (b (k + 1)) d) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hmain hK0.le]
    have e2 : theta d (b (k + 1))
          * (ρ ^ (BlockRoute.W b (k + 1)) * Real.exp (-(((BlockRoute.W b (k + 1) : ℕ) : ℝ) * τ (k + 1))))
        = ρ ^ (w * b k)
          * (Real.exp (-(((BlockRoute.W b (k + 1) : ℕ) : ℝ) * τ (k + 1))) / (Kd d * kap (b (k + 1)) d)) := by
      rw [BlockRoute.W_succ, ← hw]
      unfold theta
      ring
    rw [← ebox, e2]
    exact h5.trans (mul_le_mul_of_nonneg_left h6 hρb)

end Chain

/-! ### On their lattice -/

/-- On a cube, the defect of doubling the direction `0` of the extension is the time defect of their partition
functions at the torus's own period. -/
lemma W_two_cube (n : Side) :
    W 2 (torusL G β) 0 (fun _ => (n : ℕ))
      = SliceDoubling.defect (G := G) (n := n) YM.timeAxis β (n : ℕ) := by
  have hbn : 0 < 2 * (n : ℕ) := Nat.mul_pos (by norm_num) n.pos
  unfold W SliceDoubling.defect
  have e1 := torus_agrees G β n (n : ℕ) n.pos
  rw [box_self] at e1
  have e2 := torus_agrees G β n (2 * (n : ℕ)) hbn
  unfold CubicRoute.box at e2
  rw [e1, e2]
  norm_num

/-- **The time defect along changing blocks, on their lattice, from the box defect of the start cube.** If the
blocks keep the budget with a reserve `τ`, and the box defect per copy of the cube of side `n₀` for the factor `b₀`
is at most `θ(b₀) ρ e^{−τ₀}` with `0 ≤ ρ ≤ 1`, then at the side `n = n₀ b₀ ⋯ b_{k−1}` the time defect at the torus's
own period is at most `ρ^{b₀ ⋯ b_{k−1}} / 16`. -/
theorem torus_block_defect (hβ : 0 ≤ β) {b : ℕ → ℕ} {τ : ℕ → ℝ} (hB : ReserveBudget 4 b τ) {n₀ : Side}
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (h0 : nd (b 0) (torusL G β) (fun _ => (n₀ : ℕ)) ≤ theta 4 (b 0) * (ρ * Real.exp (-τ 0)))
    (k : ℕ) {n : Side} (hn : (n : ℕ) = BlockRoute.W b k * n₀) :
    SliceDoubling.defect (G := G) (n := n) YM.timeAxis β (n : ℕ) ≤ ρ ^ (BlockRoute.W b k) / 16 := by
  have hcard : Fintype.card (Fin 4) = 4 := Fintype.card_fin 4
  have hS := torus_subadd G β hβ
  have hlow := torus_lower G β hβ
  have hW : ∀ c, 2 ≤ c → WindPositivity c (torusL G β) := fun c hc => torus_windPositivity G β hβ hc
  have hB' : ReserveBudget (Fintype.card (Fin 4)) b τ := by rw [hcard]; exact hB
  have hstart : nd (b 0) (torusL G β) (fun _ => (n₀ : ℕ))
      ≤ theta (Fintype.card (Fin 4)) (b 0) * (ρ * Real.exp (-τ 0)) := by rw [hcard]; exact h0
  have hx₀ : FactorChange.Pos (fun _ : Fin 4 => (n₀ : ℕ)) := fun _ => n₀.pos
  have hchain := block_chain hS (by positivity : (0 : ℝ) ≤ 12 * β) hlow hW hB' hx₀ hρ0 hρ1 hstart k
  have ebox : scal (BlockRoute.W b k) (fun _ : Fin 4 => (n₀ : ℕ)) = fun _ => (n : ℕ) := by
    funext j; unfold scal; rw [hn]
  rw [ebox, hcard] at hchain
  set w := BlockRoute.W b k with hw
  have hbk := (hB k).1
  have hτk := (hB k).2.1
  have hθ0 := theta_pos 4 hbk
  have hθ64 := theta_le 4 hbk
  have hpw0 : (0 : ℝ) ≤ ρ ^ w := pow_nonneg hρ0 w
  have hpw1 : ρ ^ w ≤ 1 := pow_le_one₀ hρ0 hρ1
  have hE0 : 0 < Real.exp (-((w : ℝ) * τ k)) := Real.exp_pos _
  have hE1 : Real.exp (-((w : ℝ) * τ k)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by have := mul_nonneg (Nat.cast_nonneg w) hτk; linarith)
  -- the reserve left over is dropped
  have hchain' : nd (b k) (torusL G β) (fun _ => (n : ℕ)) ≤ theta 4 (b k) * ρ ^ w := by
    have h1 : ρ ^ w * Real.exp (-((w : ℝ) * τ k)) ≤ ρ ^ w := by nlinarith
    exact hchain.trans (mul_le_mul_of_nonneg_left h1 hθ0.le)
  -- the change of factor to doubling
  have hy : FactorChange.Pos (fun _ : Fin 4 => (n : ℕ)) := fun _ => n.pos
  have hthr : nd (b k) (torusL G β) (fun _ => (n : ℕ)) ≤ theta (Fintype.card (Fin 4)) (b k) := by
    rw [hcard]
    have : theta 4 (b k) * ρ ^ w ≤ theta 4 (b k) := by nlinarith
    exact hchain'.trans this
  have hcf := torus_change_of_factor G β hβ hbk (c := 2) (by norm_num) hy hthr
  -- the time defect: `defect = W₂ = 2 u₂ ≤ 2 nd₂ ≤ 4 nd_{b_k}`
  have hu := u_le_nd (by norm_num : 0 < 2) (hW 2 le_rfl) (0 : Fin 4) (fun _ => (n : ℕ))
  have hWu : W 2 (torusL G β) 0 (fun _ => (n : ℕ)) = 2 * u 2 (torusL G β) 0 (fun _ => (n : ℕ)) := by
    unfold u
    push_cast
    ring
  rw [← W_two_cube, hWu]
  have hfin : theta 4 (b k) * ρ ^ w ≤ 1 / 64 * ρ ^ w := mul_le_mul_of_nonneg_right hθ64 hpw0
  linarith

/-- **The time defect along changing blocks, on their lattice.** If the box defect per copy of the start cube,
`log Z(n₀) − log Z(b₀ n₀)/b₀⁴`, is at most `θ(b₀) ρ` for their partition functions at the coupling `β ≥ 0`, with
`0 ≤ ρ ≤ 1`, and the blocks keep the budget, then at the side `n = n₀ b₀ ⋯ b_{k−1}` the time defect at the torus's
own period is at most `ρ^{b₀ ⋯ b_{k−1}} / 16`. -/
theorem wilson_block_defect (hβ : 0 ≤ β) {b : ℕ → ℕ} (hB : Budget 4 b) {n₀ n₁ : Side}
    (h1 : (n₁ : ℕ) = b 0 * n₀) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (h0 : Real.log (YM.Wilson.partition G n₀ β) - Real.log (YM.Wilson.partition G n₁ β) / (b 0 : ℝ) ^ 4
      ≤ theta 4 (b 0) * ρ)
    (k : ℕ) {n : Side} (hn : (n : ℕ) = BlockRoute.W b k * n₀) :
    SliceDoubling.defect (G := G) (n := n) YM.timeAxis β (n : ℕ) ≤ ρ ^ (BlockRoute.W b k) / 16 := by
  have hb00 : 0 < b 0 := by have := (hB 0).1; omega
  refine torus_block_defect G β hβ (reserve_of_budget hB) hρ0 hρ1 ?_ k hn
  rw [nd_cube G β hb00 h1]
  simpa using h0

/-- **The gap along changing blocks, on their lattice.** Under the same start with `0 < ρ < 1` and the budget, every
eigenvalue of the time transfer spectrum over the cube of side `n = n₀ b₀ ⋯ b_{k−1}`, other than the top one, is at
most `exp(log ρ / n₀) = ρ^{1/n₀}` times it: the rate of the start cube, per site. -/
theorem wilson_block_ratio (hβ : 0 ≤ β) {b : ℕ → ℕ} (hB : Budget 4 b) {n₀ n₁ : Side}
    (h1 : (n₁ : ℕ) = b 0 * n₀) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (h0 : Real.log (YM.Wilson.partition G n₀ β) - Real.log (YM.Wilson.partition G n₁ β) / (b 0 : ℝ) ^ 4
      ≤ theta 4 (b 0) * ρ)
    (k : ℕ) {n : Side} (hn : (n : ℕ) = BlockRoute.W b k * n₀) :
    SliceRatio G β n (Real.exp (Real.log ρ / (n₀ : ℕ))) := by
  have hd := wilson_block_defect G β hβ hB h1 hρ0.le hρ1.le h0 k hn
  set w := BlockRoute.W b k with hw
  have hwpos : 0 < w := BlockRoute.W_pos (fun j => (hB j).1) k
  set ε : ℝ := ρ ^ w with hε
  have hε0 : 0 < ε := pow_pos hρ0 w
  have hε1 : ε < 1 := pow_lt_one₀ hρ0.le hρ1 hwpos.ne'
  have h4 : 4 * SliceDoubling.defect (G := G) (n := n) YM.timeAxis β (n : ℕ) ≤ ε := by linarith
  have hr := sliceRatio_of_defect hβ n.pos hε0 hε1 h4
  have hn₀' : ((n₀ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n₀.pos.ne'
  have hw' : (w : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hwpos.ne'
  have e : Real.log ε / ((n : ℕ) : ℝ) = Real.log ρ / (n₀ : ℕ) := by
    rw [hε, hn, Real.log_pow]
    push_cast
    field_simp
  rwa [e] at hr

end YangMills.TorusFactor
