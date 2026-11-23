import Mathlib

/-!
# Ported: the log-convex converter of `ym-2026-11` (2026-11-23)

Tom, 2026-11-23: "Port it". From the joint project `ym-2026-11` (Tom Blackburn and Seth Schultz), frozen snapshot
`snapshot-20261123T145742Z` (Git HEAD `a406b8a42c452a181af6ce5203ee5e0166b57166`, Lean 4.33.1, Mathlib `0df444a`):
`lean/src/YMCentre/LogConvexGap.lean` (SHA-256 `0701f0325704f3695d389fff8bb6eb2ef620ecd15a372d3fbb82f350dbed9a1c`)
followed by `lean/src/YMCentre/LogConvexSemigroup.lean` (SHA-256
`e96f31e7a0ad79b25a57146f54753c2d6504b426af375b908eab0bce4055d781`), both matching the snapshot's `SHA256SUMS`. The
two files are concatenated, the second one's `import YMCentre.LogConvexGap` removed; nothing else changed. They
compile at this repository's pin (Lean 4.32.0, Mathlib `81a5d25`) as they are. The changes are in
`LogConvexGap.pin.diff`. Their namespace `YMCentre.LogConvexGap` is kept. The door onto the submission's semigroup is
`YMGap/WindowGap.lean`.
-/

/-!
# Log-convexity converter (`YMCentre/LogConvexGap.lean`)

PATH_PLAN (`coordination/notes/PATH_PLAN.md`) task T2, Lemmas C1/C2 of §1.4: the YM analog of
Landau's lemma. A one-sided Gram bound along arbitrarily large times on a set whose closure
contains the vacuum complement forces the contraction bound everywhere on that complement.

* `seq_ratio_le`: a nonnegative log-convex sequence bounded by `K c^{2s}` along arbitrarily
  large `s` has first ratio at most `c`.
* `norm_le_of_gram_windows` (C1): `‖S ψ‖ ≤ e^{-m} ‖ψ‖` for a symmetric bounded `S`.
* `discrete_gap_of_windows`: the discrete-time (transfer-matrix) form on the vacuum complement.
  It needs the window bound for EVERY element of `D` and `Ω^⊥ ⊆ closure D`; it does not pass
  from generators to their span. The continuous-time C2, which does (generator-only
  hypotheses), is `semigroup_gap_of_windows` in `YMCentre/LogConvexSemigroup.lean`.

Mathlib only; real inner-product spaces (the OS reconstruction uses `InnerProductSpace ℝ`);
no spectral theorem, no completeness, no positivity of `T`. Nothing here is about Yang–Mills.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace YMCentre.LogConvexGap

/-- Real-sequence core of the converter. If `n ≥ 0`, `n (k+1)^2 ≤ n k * n (k+2)` (log-convexity)
and `n s ^ 2 ≤ K (c^2)^s` for arbitrarily large `s`, then `n 1 ≤ c * n 0`. -/
theorem seq_ratio_le {n : ℕ → ℝ} (hn : ∀ k, 0 ≤ n k)
    (hlc : ∀ k, n (k + 1) ^ 2 ≤ n k * n (k + 2)) {c K : ℝ} (hc : 0 < c)
    (hwin : ∀ s₀ : ℕ, ∃ s ≥ s₀, n s ^ 2 ≤ K * (c ^ 2) ^ s) :
    n 1 ≤ c * n 0 := by
  by_contra hcon
  have hcon : c * n 0 < n 1 := not_le.mp hcon
  have h0 : 0 < n 0 := by
    rcases (hn 0).lt_or_eq with h | h
    · exact h
    · exfalso
      have h1 : n 1 ^ 2 ≤ 0 := by simpa [← h] using hlc 0
      have h1' : n 1 = 0 := by nlinarith [hn 1, sq_nonneg (n 1)]
      rw [← h, h1', mul_zero] at hcon
      exact lt_irrefl 0 hcon
  set r := n 1 / n 0 with hr
  have hcr : c < r := by rw [hr, lt_div_iff₀ h0]; exact hcon
  have hr0 : 0 < r := hc.trans hcr
  have key : ∀ k, 0 < n k ∧ r * n k ≤ n (k + 1) := by
    intro k
    induction k with
    | zero => exact ⟨h0, by rw [hr, div_mul_cancel₀ _ h0.ne']⟩
    | succ k ih =>
      obtain ⟨hk, hk1⟩ := ih
      have hpos : 0 < n (k + 1) := lt_of_lt_of_le (mul_pos hr0 hk) hk1
      refine ⟨hpos, ?_⟩
      have h2 : r * n (k + 1) * n k ≤ n (k + 1 + 1) * n k := by
        calc r * n (k + 1) * n k = (r * n k) * n (k + 1) := by ring
          _ ≤ n (k + 1) * n (k + 1) := mul_le_mul_of_nonneg_right hk1 hpos.le
          _ = n (k + 1) ^ 2 := by ring
          _ ≤ n k * n (k + 2) := hlc k
          _ = n (k + 1 + 1) * n k := by ring
      exact le_of_mul_le_mul_right h2 hk
  have geom : ∀ k, r ^ k * n 0 ≤ n k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc r ^ (k + 1) * n 0 = r * (r ^ k * n 0) := by ring
        _ ≤ r * n k := mul_le_mul_of_nonneg_left ih hr0.le
        _ ≤ n (k + 1) := (key k).2
  set q := (r / c) ^ 2 with hq
  have hq1 : 1 < q := by
    have h1 : 1 < r / c := (one_lt_div hc).mpr hcr
    rw [hq]; nlinarith
  obtain ⟨s₁, hs₁⟩ := pow_unbounded_of_one_lt (K / n 0 ^ 2) hq1
  obtain ⟨s, hs, hbound⟩ := hwin s₁
  have hqs : K / n 0 ^ 2 < q ^ s := lt_of_lt_of_le hs₁ (pow_le_pow_right₀ hq1.le hs)
  have hlow : (r ^ s * n 0) ^ 2 ≤ n s ^ 2 :=
    pow_le_pow_left₀ (by positivity) (geom s) 2
  have hrc : (r / c) ^ 2 * c ^ 2 = r ^ 2 := by
    rw [div_pow, div_mul_cancel₀ _ (by positivity)]
  have heq : (r ^ s * n 0) ^ 2 = (q ^ s * n 0 ^ 2) * (c ^ 2) ^ s := by
    rw [hq, mul_comm (((r / c) ^ 2) ^ s) _, mul_assoc, ← mul_pow, hrc]
    ring
  have hc2 : 0 < (c ^ 2) ^ s := by positivity
  have hfin : q ^ s * n 0 ^ 2 ≤ K := by
    have h := hlow.trans hbound
    rw [heq] at h
    exact le_of_mul_le_mul_right h hc2
  rw [div_lt_iff₀ (by positivity)] at hqs
  linarith

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Log-convexity of `k ↦ ‖S^[k] ψ‖` for a symmetric `S`: Cauchy–Schwarz on
`‖S^{k+1}ψ‖² = ⟨S^k ψ, S^{k+2} ψ⟩`. -/
theorem norm_iterate_sq_le {S : H →L[ℝ] H}
    (hS : ∀ x y : H, inner ℝ (S x) y = inner ℝ x (S y)) (ψ : H) (k : ℕ) :
    ‖S^[k + 1] ψ‖ ^ 2 ≤ ‖S^[k] ψ‖ * ‖S^[k + 2] ψ‖ := by
  have e1 : S^[k + 1] ψ = S (S^[k] ψ) := Function.iterate_succ_apply' _ _ _
  have e2 : S^[k + 2] ψ = S (S^[k + 1] ψ) := Function.iterate_succ_apply' _ _ _
  rw [← real_inner_self_eq_norm_sq]
  calc inner ℝ (S^[k + 1] ψ) (S^[k + 1] ψ)
      = inner ℝ (S (S^[k] ψ)) (S^[k + 1] ψ) := by rw [← e1]
    _ = inner ℝ (S^[k] ψ) (S (S^[k + 1] ψ)) := hS _ _
    _ = inner ℝ (S^[k] ψ) (S^[k + 2] ψ) := by rw [← e2]
    _ ≤ ‖S^[k] ψ‖ * ‖S^[k + 2] ψ‖ := real_inner_le_norm _ _

/-- **Lemma C1 (discrete converter).** A symmetric bounded `S` with
`‖S^s ψ‖² ≤ K e^{-2ms}` for arbitrarily large `s` satisfies `‖S ψ‖ ≤ e^{-m} ‖ψ‖`. -/
theorem norm_le_of_gram_windows {S : H →L[ℝ] H}
    (hS : ∀ x y : H, inner ℝ (S x) y = inner ℝ x (S y)) (ψ : H) {m K : ℝ}
    (hwin : ∀ s₀ : ℕ, ∃ s ≥ s₀, ‖S^[s] ψ‖ ^ 2 ≤ K * Real.exp (-(2 * m * s))) :
    ‖S ψ‖ ≤ Real.exp (-m) * ‖ψ‖ := by
  have hexp : ∀ s : ℕ, Real.exp (-(2 * m * s)) = (Real.exp (-m) ^ 2) ^ s := by
    intro s
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have h := seq_ratio_le (n := fun k => ‖S^[k] ψ‖) (fun k => norm_nonneg _)
    (fun k => norm_iterate_sq_le hS ψ k) (c := Real.exp (-m)) (K := K) (Real.exp_pos _)
    (fun s₀ => by
      obtain ⟨s, hs, hb⟩ := hwin s₀
      exact ⟨s, hs, by rw [← hexp]; exact hb⟩)
  simpa using h

/-- **Discrete-time converter on the vacuum complement** (lattice transfer-matrix form). If `S` is
symmetric, fixes `Ω`, and every `ψ` in a set `D` whose closure contains `Ω^⊥` has
`‖S^s ψ‖² ≤ K_ψ e^{-2ms}` for arbitrarily large `s`, then `‖S^n φ‖ ≤ e^{-mn} ‖φ‖` on `Ω^⊥`. -/
theorem discrete_gap_of_windows (Ω : H) {S : H →L[ℝ] H}
    (hS : ∀ x y : H, inner ℝ (S x) y = inner ℝ x (S y)) (hSΩ : S Ω = Ω)
    (D : Set H) (hDdense : ∀ φ, inner ℝ Ω φ = 0 → φ ∈ closure D) {m : ℝ}
    (hwin : ∀ ψ ∈ D, ∃ K : ℝ, ∀ s₀ : ℕ, ∃ s ≥ s₀,
      ‖S^[s] ψ‖ ^ 2 ≤ K * Real.exp (-(2 * m * s))) :
    ∀ (n : ℕ) (φ : H), inner ℝ Ω φ = 0 → ‖S^[n] φ‖ ≤ Real.exp (-m * n) * ‖φ‖ := by
  have hclosed : IsClosed {φ : H | ‖S φ‖ ≤ Real.exp (-m) * ‖φ‖} :=
    isClosed_le (continuous_norm.comp S.continuous) (continuous_const.mul continuous_norm)
  have hD : D ⊆ {φ : H | ‖S φ‖ ≤ Real.exp (-m) * ‖φ‖} := by
    intro ψ hψ
    obtain ⟨K, hK⟩ := hwin ψ hψ
    exact norm_le_of_gram_windows hS ψ hK
  have hstep : ∀ φ : H, inner ℝ Ω φ = 0 → ‖S φ‖ ≤ Real.exp (-m) * ‖φ‖ :=
    fun φ hφ => closure_minimal hD hclosed (hDdense φ hφ)
  have hperp : ∀ φ : H, inner ℝ Ω φ = 0 → inner ℝ Ω (S φ) = 0 := by
    intro φ hφ
    rw [← hS, hSΩ, hφ]
  intro n
  induction n with
  | zero => intro φ _; simp
  | succ n ih =>
    intro φ hφ
    have hperpn : ∀ j : ℕ, inner ℝ Ω (S^[j] φ) = 0 := by
      intro j
      induction j with
      | zero => simpa using hφ
      | succ j ihj => rw [Function.iterate_succ_apply']; exact hperp _ ihj
    rw [Function.iterate_succ_apply']
    calc ‖S (S^[n] φ)‖ ≤ Real.exp (-m) * ‖S^[n] φ‖ := hstep _ (hperpn n)
      _ ≤ Real.exp (-m) * (Real.exp (-m * n) * ‖φ‖) :=
          mul_le_mul_of_nonneg_left (ih φ hφ) (Real.exp_pos _).le
      _ = Real.exp (-m * ↑(n + 1)) * ‖φ‖ := by
          rw [← mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring

end YMCentre.LogConvexGap


/-!
# Continuous-time converter (`YMCentre/LogConvexSemigroup.lean`), PATH_PLAN T2 Lemma C2

For a self-adjoint semigroup `T(t)`, `t ≥ 0`, on a real inner-product space:
* `semigroup_single_of_windows`: ONE vector `w` with `⟨w, T(t) w⟩ ≤ K_δ e^{-(Δ-δ)t}` on windows
  `[T₁, 2T₁]` of arbitrarily large `T₁` (every `δ > 0`) has `‖T(t) w‖ ≤ e^{-Δt} ‖w‖` for ALL
  `t ≥ 0`. Windows contain `2sτ` for every `τ > 0`, so no continuity in `t` is used.
* `semigroup_single_of_growth`: `‖T(t) w‖ ≤ C e^{-Δt}` for all `t ≥ 0` gives the same with `C = ‖w‖`.
* `gapSubmodule`: hence `{w | ∀ t ≥ 0, ‖T(t) w‖ ≤ e^{-Δt} ‖w‖}` is a submodule.
* `semigroup_gap_of_windows` (C2): window bounds on a generating set `S` (each vector with its own
  `K` and windows; AG T1 catch: windows of different vectors may be disjoint) and
  `Ω^⊥ ⊆ closure (span S)` give the shape of `OSSpectralGapTransferLeaf.semigroup_mass_gap`
  (`YMSpec/OSSpectralBridge.lean:142`).

Used: `T 0 = id`, `T_add`, `T_self`. Not used: `T t Ω = Ω`, contraction, completeness,
continuity in `t`, `S ⊆ Ω^⊥`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace YMCentre.LogConvexGap

open Filter Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (T : ℝ → H →L[ℝ] H) (T_zero : T 0 = ContinuousLinearMap.id ℝ H)
  (T_add : ∀ s t, 0 ≤ s → 0 ≤ t → T (s + t) = (T s).comp (T t))
  (T_self : ∀ t x y, 0 ≤ t → inner ℝ (T t x) y = inner ℝ x (T t y))

include T_zero T_add in
/-- Semigroup powers: `(T τ)^[s] ψ = T (s τ) ψ`. -/
theorem semigroup_iterate {τ : ℝ} (hτ : 0 ≤ τ) (ψ : H) (s : ℕ) :
    (T τ)^[s] ψ = T (s * τ) ψ := by
  induction s with
  | zero => simp [T_zero]
  | succ s ih =>
    rw [Function.iterate_succ_apply', ih, ← ContinuousLinearMap.comp_apply,
      ← T_add τ _ hτ (by positivity),
      show τ + (s : ℝ) * τ = ((s + 1 : ℕ) : ℝ) * τ by push_cast; ring]

include T_add T_self in
/-- `‖T(u) ψ‖² = ⟨ψ, T(2u) ψ⟩` for `u ≥ 0`. -/
theorem semigroup_norm_sq {u : ℝ} (hu : 0 ≤ u) (ψ : H) :
    ‖T u ψ‖ ^ 2 = inner ℝ ψ (T (2 * u) ψ) := by
  rw [← real_inner_self_eq_norm_sq, T_self u ψ (T u ψ) hu, two_mul, T_add u u hu hu,
    ContinuousLinearMap.comp_apply]

include T_zero T_add T_self in
/-- **Single-vector C2.** Window bounds for one vector give the sharp bound at every `t ≥ 0`. -/
theorem semigroup_single_of_windows {Δ : ℝ} (w : H)
    (hwin : ∀ δ > 0, ∃ K : ℝ, ∀ T₀ : ℝ, ∃ T₁ ≥ T₀, ∀ t ∈ Set.Icc T₁ (2 * T₁),
      inner ℝ w (T t w) ≤ K * Real.exp (-((Δ - δ) * t))) :
    ∀ t, 0 ≤ t → ‖T t w‖ ≤ Real.exp (-Δ * t) * ‖w‖ := by
  intro τ hτ
  rcases hτ.lt_or_eq with hτ' | hτ'
  swap
  · subst hτ'; simp [T_zero]
  have h2τ : 0 < 2 * τ := by positivity
  -- Step 1: for each `δ > 0`, apply C1 to `S = T τ` at the times `2sτ ∈ [T₁, 2T₁]`.
  have hδ : ∀ δ > 0, ‖T τ w‖ ≤ Real.exp (-((Δ - δ) * τ)) * ‖w‖ := by
    intro δ hδ
    obtain ⟨K, hK⟩ := hwin δ hδ
    have hgood : ∀ s₀ : ℕ, ∃ s ≥ s₀,
        ‖(T τ)^[s] w‖ ^ 2 ≤ K * Real.exp (-(2 * ((Δ - δ) * τ) * s)) := by
      intro s₀
      obtain ⟨T₁, hT₁, hwinT⟩ := hK (2 * τ * ((s₀ : ℝ) + 1))
      have hs0 : 0 ≤ 2 * τ * (s₀ : ℝ) := by positivity
      have hT₁pos : 2 * τ ≤ T₁ := by nlinarith
      have hle : T₁ / (2 * τ) ≤ (⌈T₁ / (2 * τ)⌉₊ : ℝ) := Nat.le_ceil _
      have hlt : (⌈T₁ / (2 * τ)⌉₊ : ℝ) < T₁ / (2 * τ) + 1 :=
        Nat.ceil_lt_add_one (div_nonneg (by linarith) h2τ.le)
      have hs₀ : (s₀ : ℝ) + 1 ≤ T₁ / (2 * τ) := by
        rw [le_div_iff₀ h2τ]; linarith
      set s := ⌈T₁ / (2 * τ)⌉₊ with hs
      have hlo : T₁ ≤ 2 * ((s : ℝ) * τ) := by
        have h := mul_le_mul_of_nonneg_left hle h2τ.le
        rw [mul_div_cancel₀ _ h2τ.ne'] at h
        linarith
      have hup : 2 * ((s : ℝ) * τ) ≤ 2 * T₁ := by
        have h := mul_lt_mul_of_pos_left hlt h2τ
        rw [mul_add, mul_div_cancel₀ _ h2τ.ne', mul_one] at h
        linarith
      refine ⟨s, by exact_mod_cast (show (s₀ : ℝ) ≤ s by linarith), ?_⟩
      calc ‖(T τ)^[s] w‖ ^ 2 = inner ℝ w (T (2 * ((s : ℝ) * τ)) w) := by
            rw [semigroup_iterate T T_zero T_add hτ, semigroup_norm_sq T T_add T_self
              (by positivity)]
        _ ≤ K * Real.exp (-((Δ - δ) * (2 * ((s : ℝ) * τ)))) := hwinT _ ⟨hlo, hup⟩
        _ = K * Real.exp (-(2 * ((Δ - δ) * τ) * s)) := by congr 2; ring
    exact norm_le_of_gram_windows (S := T τ) (fun x y => T_self τ x y hτ) w hgood
  -- Step 2: let `δ → 0⁺`.
  have hc : Continuous (fun δ : ℝ => Real.exp (-((Δ - δ) * τ)) * ‖w‖) := by fun_prop
  have hlim : Tendsto (fun δ : ℝ => Real.exp (-((Δ - δ) * τ)) * ‖w‖) (𝓝[>] 0)
      (𝓝 (Real.exp (-Δ * τ) * ‖w‖)) := by
    have h := hc.tendsto 0
    simp only [sub_zero] at h
    rw [neg_mul]
    exact h.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun δ hδ' => hδ δ hδ')

include T_zero T_add T_self in
/-- **Growth form.** `‖T(t) w‖ ≤ C e^{-Δt}` for all `t ≥ 0` collapses the prefactor to `‖w‖`. -/
theorem semigroup_single_of_growth {Δ C : ℝ} (w : H)
    (hC : ∀ t, 0 ≤ t → ‖T t w‖ ≤ C * Real.exp (-Δ * t)) :
    ∀ t, 0 ≤ t → ‖T t w‖ ≤ Real.exp (-Δ * t) * ‖w‖ := by
  intro τ hτ
  have hgood : ∀ s₀ : ℕ, ∃ s ≥ s₀,
      ‖(T τ)^[s] w‖ ^ 2 ≤ C ^ 2 * Real.exp (-(2 * (Δ * τ) * s)) := by
    intro s₀
    refine ⟨s₀, le_rfl, ?_⟩
    rw [semigroup_iterate T T_zero T_add hτ]
    calc ‖T (s₀ * τ) w‖ ^ 2 ≤ (C * Real.exp (-Δ * (s₀ * τ))) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hC _ (by positivity)) 2
      _ = C ^ 2 * Real.exp (-(2 * (Δ * τ) * s₀)) := by
          rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
  have h := norm_le_of_gram_windows (S := T τ) (fun x y => T_self τ x y hτ) w hgood
  rwa [← neg_mul] at h

include T_zero T_add T_self in
/-- The vectors with the sharp bound at every time. It is a submodule (`add_mem'` is the converter
applied to `u + v` with `C = ‖u‖ + ‖v‖`). -/
def gapSubmodule (Δ : ℝ) : Submodule ℝ H where
  carrier := {w | ∀ t, 0 ≤ t → ‖T t w‖ ≤ Real.exp (-Δ * t) * ‖w‖}
  zero_mem' := by intro t _; simp
  add_mem' := by
    intro u v hu hv
    refine semigroup_single_of_growth T T_zero T_add T_self (C := ‖u‖ + ‖v‖) (u + v)
      (fun t ht => ?_)
    calc ‖T t (u + v)‖ = ‖T t u + T t v‖ := by rw [map_add]
      _ ≤ ‖T t u‖ + ‖T t v‖ := norm_add_le _ _
      _ ≤ Real.exp (-Δ * t) * ‖u‖ + Real.exp (-Δ * t) * ‖v‖ := add_le_add (hu t ht) (hv t ht)
      _ = (‖u‖ + ‖v‖) * Real.exp (-Δ * t) := by ring
  smul_mem' := by
    intro c u hu t ht
    rw [map_smul, norm_smul, norm_smul]
    calc ‖c‖ * ‖T t u‖ ≤ ‖c‖ * (Real.exp (-Δ * t) * ‖u‖) :=
          mul_le_mul_of_nonneg_left (hu t ht) (norm_nonneg _)
      _ = Real.exp (-Δ * t) * (‖c‖ * ‖u‖) := by ring

include T_zero T_add T_self in
/-- **Lemma C2 (continuous-time converter, generator form).** -/
theorem semigroup_gap_of_windows (Ω : H) (S : Set H)
    (hdense : ∀ φ, inner ℝ Ω φ = 0 → φ ∈ closure (Submodule.span ℝ S : Set H)) {Δ : ℝ}
    (hwin : ∀ ψ ∈ S, ∀ δ > 0, ∃ K : ℝ, ∀ T₀ : ℝ, ∃ T₁ ≥ T₀, ∀ t ∈ Set.Icc T₁ (2 * T₁),
      inner ℝ ψ (T t ψ) ≤ K * Real.exp (-((Δ - δ) * t))) :
    ∀ (t : ℝ) (ψ : H), 0 ≤ t → inner ℝ Ω ψ = 0 → ‖T t ψ‖ ≤ Real.exp (-Δ * t) * ‖ψ‖ := by
  intro t ψ ht hψ
  have hspan : Submodule.span ℝ S ≤ gapSubmodule T T_zero T_add T_self Δ :=
    Submodule.span_le.mpr fun g hg =>
      semigroup_single_of_windows T T_zero T_add T_self g (hwin g hg)
  have hsub : (Submodule.span ℝ S : Set H) ⊆ {w | ‖T t w‖ ≤ Real.exp (-Δ * t) * ‖w‖} :=
    fun w hw => hspan hw t ht
  have hVt : IsClosed {w : H | ‖T t w‖ ≤ Real.exp (-Δ * t) * ‖w‖} :=
    isClosed_le (continuous_norm.comp (T t).continuous) (continuous_const.mul continuous_norm)
  exact closure_minimal hsub hVt (hdense ψ hψ)

end YMCentre.LogConvexGap
