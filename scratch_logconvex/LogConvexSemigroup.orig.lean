import YMCentre.LogConvexGap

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
