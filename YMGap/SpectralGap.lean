import YMGap.SlabClustering
import YMGap.ChannelGap

/-!
# The spectral gap at strong coupling, in the infinite-volume limit (2026-11-14)

Reflection positivity makes the even correlators `sₙ = C(2n) = ⟨Tⁿ G, Tⁿ G⟩` of an observable log-convex:
`sₙ₊₁² ≤ sₙ sₙ₊₂`. So the ratios `sₙ₊₁ / sₙ` do not decrease, and `(s₁ / s₀)ᴺ ≤ s_N / s₀`. Clustering bounds `s_N`
by `K λ^{2N}` for a mean-zero local observable, with `K` independent of the lattice. Together, on a lattice large
enough to hold the window,

  `C(2)ᴺ ≤ K · λ^{2N − a} · C(0)^{N−1}`,

which is the finite-volume form of `⟨T G, T G⟩ ≤ λ² ⟨G, G⟩`. It holds for every `N` once the lattice is large, with
constants independent of the lattice; in any infinite-volume limit the `N`-th root can be taken and gives

  `lim C(2) ≤ λ² · lim C(0)`.

In operator language: on vectors orthogonal to the vacuum the transfer operator of the limit satisfies
`‖T u‖ ≤ λ ‖u‖`. With `λ = 63 (e^{4|β|} − 1)` this is a mass gap of at least `−log λ` per lattice step.

## What is here

* `logConvex_ratio`, `logConvex_pow`: for a nonnegative log-convex sequence, `a₁ᵏ⁺¹ ≤ a_{k+1} · a₀ᵏ`.
* `le_mul_of_pow_bound`: if `c₂ᴺ ≤ K μ^{N − s} c₀^{N − 1}` for all large `N`, then `c₂ ≤ μ c₀`.
* `timeCorrelator_pow_le`: the finite-volume inequality above.
* `gap_in_limit`: **the gap in the infinite-volume limit**, for any sequence of lattices whose sides tend to infinity
  and any family of mean-zero observables on them that is uniformly bounded and uniformly local in a time slab,
  along which the two correlators converge.

## What is not here

The limit itself is not constructed: the theorem is about any sequence along which the correlators converge. The
Hilbert space of the limit and the operator `T` are not built; the statement is the inequality between correlators
that `‖T u‖ ≤ λ ‖u‖` amounts to. Strong coupling only.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills

open MeasureTheory Filter
open scoped BigOperators ComplexConjugate Topology

/-! ## Log-convex sequences -/

/-- For a nonnegative log-convex sequence the ratios do not decrease: `aₙ a₁ ≤ aₙ₊₁ a₀`. -/
lemma logConvex_ratio {a : ℕ → ℝ} {N : ℕ} (h0 : ∀ n ≤ N, 0 ≤ a n)
    (hc : ∀ n, n + 2 ≤ N → a (n + 1) ^ 2 ≤ a n * a (n + 2)) :
    ∀ n, n + 1 ≤ N → a n * a 1 ≤ a (n + 1) * a 0 := by
  intro n
  induction n with
  | zero =>
    intro _
    exact le_of_eq (mul_comm _ _)
  | succ n ih =>
    intro hn
    show a (n + 1) * a 1 ≤ a (n + 2) * a 0
    have ih' := ih (by omega)
    have hcn := hc n (by omega)
    have hn0 := h0 n (by omega)
    have hn1 := h0 (n + 1) (by omega)
    have hn2 := h0 (n + 2) (by omega)
    have h00 := h0 0 (by omega)
    have h01 := h0 1 (by omega)
    rcases eq_or_lt_of_le hn1 with h | h
    · rw [← h, zero_mul]
      exact mul_nonneg hn2 h00
    · have hnpos : 0 < a n := by
        rcases eq_or_lt_of_le hn0 with h' | h'
        · rw [← h', zero_mul] at hcn
          exact absurd hcn (not_le.mpr (pow_pos h 2))
        · exact h'
      have hmul : a (n + 1) ^ 2 * (a n * a 1) ≤ a n * a (n + 2) * (a (n + 1) * a 0) :=
        mul_le_mul hcn ih' (mul_nonneg hn0 h01) (mul_nonneg hn0 hn2)
      have hpos : 0 < a n * a (n + 1) := mul_pos hnpos h
      have hfin : a n * a (n + 1) * (a (n + 1) * a 1) ≤ a n * a (n + 1) * (a (n + 2) * a 0) := by
        calc a n * a (n + 1) * (a (n + 1) * a 1) = a (n + 1) ^ 2 * (a n * a 1) := by ring
          _ ≤ a n * a (n + 2) * (a (n + 1) * a 0) := hmul
          _ = a n * a (n + 1) * (a (n + 2) * a 0) := by ring
      exact le_of_mul_le_mul_left hfin hpos

/-- For a nonnegative log-convex sequence, `a₁ᵏ⁺¹ ≤ a_{k+1} · a₀ᵏ`. -/
lemma logConvex_pow {a : ℕ → ℝ} {N : ℕ} (h0 : ∀ n ≤ N, 0 ≤ a n)
    (hc : ∀ n, n + 2 ≤ N → a (n + 1) ^ 2 ≤ a n * a (n + 2)) :
    ∀ k, k + 1 ≤ N → a 1 ^ (k + 1) ≤ a (k + 1) * a 0 ^ k := by
  intro k
  induction k with
  | zero =>
    intro _
    simp
  | succ k ih =>
    intro hk
    have ih' := ih (by omega)
    have hr := logConvex_ratio h0 hc (k + 1) hk
    have h00 := h0 0 (by omega)
    have h01 := h0 1 (by omega)
    calc a 1 ^ (k + 1 + 1) = a 1 ^ (k + 1) * a 1 := pow_succ _ _
      _ ≤ a (k + 1) * a 0 ^ k * a 1 := mul_le_mul_of_nonneg_right ih' h01
      _ = a (k + 1) * a 1 * a 0 ^ k := by ring
      _ ≤ a (k + 1 + 1) * a 0 * a 0 ^ k := mul_le_mul_of_nonneg_right hr (pow_nonneg h00 k)
      _ = a (k + 1 + 1) * a 0 ^ (k + 1) := by ring

/-- If `c₂ᴺ ≤ K · μ^{N − s} · c₀^{N − 1}` for all large `N`, then `c₂ ≤ μ · c₀`. -/
lemma le_mul_of_pow_bound {c₀ c₂ K μ : ℝ} {s N₀ : ℕ} (h0 : 0 ≤ c₀) (hμ : 0 ≤ μ)
    (h : ∀ N, N₀ ≤ N → c₂ ^ N ≤ K * μ ^ (N - s) * c₀ ^ (N - 1)) : c₂ ≤ μ * c₀ := by
  by_contra hcon
  push Not at hcon
  have hc2pos : 0 < c₂ := lt_of_le_of_lt (mul_nonneg hμ h0) hcon
  rcases eq_or_lt_of_le h0 with hc0 | hc0
  · have hN := h (N₀ + 2) (by omega)
    have e : N₀ + 2 - 1 = N₀ + 1 := by omega
    rw [← hc0, e, zero_pow (by omega), mul_zero] at hN
    exact absurd hN (not_le.mpr (pow_pos hc2pos _))
  rcases eq_or_lt_of_le hμ with hμ0 | hμ0
  · have hN := h (N₀ + s + 1) (by omega)
    have e : N₀ + s + 1 - s = N₀ + 1 := by omega
    rw [← hμ0, e, zero_pow (by omega), mul_zero, zero_mul] at hN
    exact absurd hN (not_le.mpr (pow_pos hc2pos _))
  · have hμc : 0 < μ * c₀ := mul_pos hμ0 hc0
    have hρ1 : 1 < c₂ / (μ * c₀) := (one_lt_div hμc).mpr hcon
    generalize hρ : c₂ / (μ * c₀) = ρ at hρ1
    have hc2 : c₂ = ρ * (μ * c₀) := by
      rw [← hρ, div_mul_cancel₀ _ hμc.ne']
    have hB : 0 < μ ^ s * c₀ := mul_pos (pow_pos hμ0 s) hc0
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (K / (μ ^ s * c₀)) hρ1
    have hN := h (n + N₀ + 1 + s) (by omega)
    have e1 : n + N₀ + 1 + s - s = n + N₀ + 1 := by omega
    have e2 : n + N₀ + 1 + s - 1 = n + N₀ + s := by omega
    have e3 : n + N₀ + 1 + s = n + N₀ + s + 1 := by omega
    rw [e1, e2] at hN
    have hpos : 0 < μ ^ (n + N₀ + 1) * c₀ ^ (n + N₀ + s) := mul_pos (pow_pos hμ0 _) (pow_pos hc0 _)
    have hc0pow : c₀ ^ (n + N₀ + 1 + s) = c₀ ^ (n + N₀ + s) * c₀ := by rw [e3, pow_succ]
    have hkey : ρ ^ (n + N₀ + 1 + s) * (μ ^ s * c₀) * (μ ^ (n + N₀ + 1) * c₀ ^ (n + N₀ + s))
        ≤ K * (μ ^ (n + N₀ + 1) * c₀ ^ (n + N₀ + s)) := by
      calc ρ ^ (n + N₀ + 1 + s) * (μ ^ s * c₀) * (μ ^ (n + N₀ + 1) * c₀ ^ (n + N₀ + s))
          = c₂ ^ (n + N₀ + 1 + s) := by
            rw [hc2, mul_pow, mul_pow, hc0pow, pow_add μ (n + N₀ + 1) s]
            ring
        _ ≤ K * μ ^ (n + N₀ + 1) * c₀ ^ (n + N₀ + s) := hN
        _ = K * (μ ^ (n + N₀ + 1) * c₀ ^ (n + N₀ + s)) := by ring
    have hle : ρ ^ (n + N₀ + 1 + s) * (μ ^ s * c₀) ≤ K := le_of_mul_le_mul_right hkey hpos
    have hlt : K / (μ ^ s * c₀) < ρ ^ (n + N₀ + 1 + s) :=
      lt_of_lt_of_le hn (pow_le_pow_right₀ hρ1.le (by omega))
    rw [div_lt_iff₀ hB] at hlt
    exact absurd hle (not_le.mpr hlt)

/-! ## The finite-volume inequality -/

section FiniteVolume

variable {g : GaugeGroup} {l : ℕ+} {L : ℕ}

/-- **The finite-volume form of the gap.** Let `G` have mean zero and read only a finite set `X₀` of links of the
slab `[0, a]`, on a lattice of side `2 L`. For a window `k + 1` that fits,

  `C(2)^{k+1} ≤ 2 c² · λ^{min(2(k+1), l − a − 2(k+1)) − a} · (1 + 1/21)^{6 |X₀|} · C(0)ᵏ`,

with `λ = 63 (e^{4|β|} − 1)`. The constants do not depend on the lattice. -/
theorem timeCorrelator_pow_le (hL : l.val = 2 * L) (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsInvInvariant] (β : ℝ) (a : ℕ) (X₀ : Finset (Site l × Axis)) (hX₀ : ∀ e ∈ X₀, InSlab a e)
    (G : Configuration g l → ℂ) (hG : Measurable G) (c : ℝ) (hc : ∀ U, ‖G U‖ ≤ c)
    (hdep : ∀ U V : Configuration g l, (∀ e ∈ X₀, U e = V e) → G U = G V)
    (hmean : ∫ U : Configuration g l, G U ∂wilsonLaw g l β haar = 0)
    (k : ℕ) (hk : a + (k + 1) ≤ L) (hk' : 2 * (k + 1) + a < l.val) :
    (timeCorrelator β haar G 2).re ^ (k + 1)
      ≤ 2 * c * c
          * (63 * (Real.exp (4 * |β|) - 1)) ^ (min (2 * (k + 1)) (l.val - a - 2 * (k + 1)) - a)
          * (1 + 1 / 21 : ℝ) ^ (6 * X₀.card) * (timeCorrelator β haar G 0).re ^ k := by
  have hslab : DependsOnSlab a G := fun U V h => hdep U V fun e he => h e (hX₀ e he)
  have h0 : ∀ n ≤ k + 1, 0 ≤ (timeCorrelator β haar G (n + n)).re := fun n hn => by
    obtain ⟨r, hr, e⟩ := timeCorrelator_even_nonneg hL haar β G hG c hc a hslab n (by omega)
    rw [e, Complex.ofReal_re]
    exact hr
  have hcv : ∀ n, n + 2 ≤ k + 1 → (timeCorrelator β haar G (n + 1 + (n + 1))).re ^ 2
      ≤ (timeCorrelator β haar G (n + n)).re * (timeCorrelator β haar G (n + 2 + (n + 2))).re :=
    fun n hn => by
      have h := timeCorrelator_sq_le hL haar β G hG c hc a hslab n (n + 2) (by omega) (by omega)
      have e : n + (n + 2) = n + 1 + (n + 1) := by omega
      rw [e] at h
      exact h
  have hpow := logConvex_pow (a := fun n => (timeCorrelator β haar G (n + n)).re) h0 hcv k (le_refl _)
  have hb := timeCorrelator_meanZero_bound haar β a X₀ hX₀ G hG c hc hdep hmean (k + 1 + (k + 1))
    (by omega)
  have e : min (k + 1 + (k + 1)) (l.val - a - (k + 1 + (k + 1))) - a
      = min (2 * (k + 1)) (l.val - a - 2 * (k + 1)) - a := by omega
  rw [e] at hb
  have hsk := (Complex.re_le_norm (timeCorrelator β haar G (k + 1 + (k + 1)))).trans hb
  have hs0 : 0 ≤ (timeCorrelator β haar G 0).re := h0 0 (by omega)
  calc (timeCorrelator β haar G 2).re ^ (k + 1)
      ≤ (timeCorrelator β haar G (k + 1 + (k + 1))).re * (timeCorrelator β haar G 0).re ^ k := hpow
    _ ≤ 2 * c * c
          * (63 * (Real.exp (4 * |β|) - 1)) ^ (min (2 * (k + 1)) (l.val - a - 2 * (k + 1)) - a)
          * (1 + 1 / 21 : ℝ) ^ (6 * X₀.card) * (timeCorrelator β haar G 0).re ^ k :=
        mul_le_mul_of_nonneg_right hsk (pow_nonneg hs0 k)

end FiniteVolume

/-! ## The infinite-volume limit -/

/-- **The gap in the infinite-volume limit, at strong coupling.** Take lattices of even sides `l k = 2 L k` with
`L k → ∞`, a probability `haar` invariant under inversion, and `β` with `λ = 63 (e^{4|β|} − 1) ≤ 1`. On each lattice
take an observable `G k` of mean zero, bounded by `c`, reading at most `M` links, all in the time slab `[0, a]`. If
along the sequence `C(0) → c₀` and `C(2) → c₂`, then

  `c₂ ≤ λ² · c₀`.

`C(0) = ⟨G, G⟩` and `C(2) = ⟨T G, T G⟩` in the reflection inner product, so this is `‖T G‖ ≤ λ ‖G‖` in the limit, for
every local vector orthogonal to the vacuum. -/
theorem gap_in_limit {g : GaugeGroup} (l : ℕ → ℕ+) (L : ℕ → ℕ) (hl : ∀ k, (l k).val = 2 * L k)
    (hL : Tendsto L atTop atTop)
    (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsInvInvariant] (β : ℝ)
    (hβ : 63 * (Real.exp (4 * |β|) - 1) ≤ 1)
    (a M : ℕ) (c : ℝ)
    (X : (k : ℕ) → Finset (Site (l k) × Axis)) (hXcard : ∀ k, (X k).card ≤ M)
    (hXslab : ∀ k, ∀ e ∈ X k, InSlab a e)
    (G : (k : ℕ) → Configuration g (l k) → ℂ) (hG : ∀ k, Measurable (G k))
    (hc : ∀ k U, ‖G k U‖ ≤ c)
    (hdep : ∀ k, ∀ U V : Configuration g (l k), (∀ e ∈ X k, U e = V e) → G k U = G k V)
    (hmean : ∀ k, ∫ U : Configuration g (l k), G k U ∂wilsonLaw g (l k) β haar = 0)
    (c₀ c₂ : ℝ)
    (h₀ : Tendsto (fun k => (timeCorrelator β haar (G k) 0).re) atTop (𝓝 c₀))
    (h₂ : Tendsto (fun k => (timeCorrelator β haar (G k) 2).re) atTop (𝓝 c₂)) :
    c₂ ≤ (63 * (Real.exp (4 * |β|) - 1)) ^ 2 * c₀ := by
  have hδ : 0 ≤ Real.exp (4 * |β|) - 1 := sub_nonneg.mpr (Real.one_le_exp (by positivity))
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = 63 * (Real.exp (4 * |β|) - 1) := ⟨_, rfl⟩
  have hlam0 : 0 ≤ lam := by rw [hlam]; positivity
  rw [← hlam] at hβ ⊢
  have hθ : (1 : ℝ) ≤ 1 + 1 / 21 := by norm_num
  have hc0 : 0 ≤ c := (norm_nonneg _).trans (hc 0 fun _ => 1)
  have hslab : ∀ k, DependsOnSlab a (G k) := fun k U V h =>
    hdep k U V fun e he => h e (hXslab k e he)
  have hC0 : ∀ k, a ≤ L k → 0 ≤ (timeCorrelator β haar (G k) 0).re := fun k hk => by
    obtain ⟨r, hr, e⟩ := timeCorrelator_even_nonneg (hl k) haar β (G k) (hG k) c (hc k) a (hslab k) 0
      (by omega)
    have e' : timeCorrelator β haar (G k) 0 = (r : ℂ) := e
    rw [e', Complex.ofReal_re]
    exact hr
  have hc₀ : 0 ≤ c₀ := by
    refine ge_of_tendsto h₀ ?_
    filter_upwards [hL.eventually_ge_atTop a] with k hk
    exact hC0 k hk
  refine le_mul_of_pow_bound (K := 2 * c * c * (1 + 1 / 21 : ℝ) ^ (6 * M)) (s := a) (N₀ := 1) hc₀
    (sq_nonneg lam) ?_
  intro N hN
  obtain ⟨j, rfl⟩ : ∃ j, N = j + 1 := ⟨N - 1, by omega⟩
  have hlim_l : Tendsto (fun k => (timeCorrelator β haar (G k) 2).re ^ (j + 1)) atTop
      (𝓝 (c₂ ^ (j + 1))) := h₂.pow _
  have hlim_r : Tendsto (fun k => 2 * c * c * (1 + 1 / 21 : ℝ) ^ (6 * M) * (lam ^ 2) ^ (j + 1 - a)
      * (timeCorrelator β haar (G k) 0).re ^ (j + 1 - 1)) atTop
      (𝓝 (2 * c * c * (1 + 1 / 21 : ℝ) ^ (6 * M) * (lam ^ 2) ^ (j + 1 - a) * c₀ ^ (j + 1 - 1))) :=
    (h₀.pow _).const_mul _
  refine le_of_tendsto_of_tendsto hlim_l hlim_r ?_
  filter_upwards [hL.eventually_ge_atTop (2 * (j + 1) + a + 1)] with k hk
  have hlk := hl k
  have hfin := timeCorrelator_pow_le (hl k) haar β a (X k) (hXslab k) (G k) (hG k) c (hc k) (hdep k)
    (hmean k) j (by omega) (by omega)
  rw [← hlam] at hfin
  have hs0 : 0 ≤ (timeCorrelator β haar (G k) 0).re := hC0 k (by omega)
  have hexp : lam ^ (min (2 * (j + 1)) ((l k).val - a - 2 * (j + 1)) - a) ≤ (lam ^ 2) ^ (j + 1 - a) := by
    rw [← pow_mul]
    exact pow_le_pow_of_le_one hlam0 hβ (by omega)
  have hθpow : (1 + 1 / 21 : ℝ) ^ (6 * (X k).card) ≤ (1 + 1 / 21 : ℝ) ^ (6 * M) :=
    pow_le_pow_right₀ hθ (Nat.mul_le_mul_left 6 (hXcard k))
  have hmid : 2 * c * c * lam ^ (min (2 * (j + 1)) ((l k).val - a - 2 * (j + 1)) - a)
        * (1 + 1 / 21 : ℝ) ^ (6 * (X k).card)
      ≤ 2 * c * c * (lam ^ 2) ^ (j + 1 - a) * (1 + 1 / 21 : ℝ) ^ (6 * M) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hexp (by positivity)) hθpow (by positivity) (by positivity)
  calc (timeCorrelator β haar (G k) 2).re ^ (j + 1)
      ≤ 2 * c * c * lam ^ (min (2 * (j + 1)) ((l k).val - a - 2 * (j + 1)) - a)
          * (1 + 1 / 21 : ℝ) ^ (6 * (X k).card) * (timeCorrelator β haar (G k) 0).re ^ j := hfin
    _ ≤ 2 * c * c * (lam ^ 2) ^ (j + 1 - a) * (1 + 1 / 21 : ℝ) ^ (6 * M)
          * (timeCorrelator β haar (G k) 0).re ^ j :=
        mul_le_mul_of_nonneg_right hmid (pow_nonneg hs0 j)
    _ = 2 * c * c * (1 + 1 / 21 : ℝ) ^ (6 * M) * (lam ^ 2) ^ (j + 1 - a)
          * (timeCorrelator β haar (G k) 0).re ^ (j + 1 - 1) := by
        rw [Nat.add_sub_cancel]
        ring

end YangMills
