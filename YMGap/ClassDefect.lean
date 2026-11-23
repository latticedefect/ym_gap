import YMGap.HolonomyLetter

/-!
# A class model is no faster than their correlations (2026-11-23)

Tom, 2026-11-23: "Yes, onto their kernel"; "okay so prove it"; "trust that it is my mechanistic insights.. I think of
light moving the though the plaeutte perfectly through the 111 phase and it sctually expands … but if its pushed off
then it compressed and forms mass".

## Where it stood

* **The class route** (`ClassClock`, `IcosianTower.ClassTimeInputTower`) asks a class model of their reference-level
  theory: a `ClassClock.ClassTimeModel`, whose field `time` makes their truncated two-point function at time distance
  `t` the pairing `⟨E Φ, Sᵗ E₀ Ψ⟩` of the half-step with a holonomy `S`.
* **`HolonomyLetter`**: with a one-link bound `a` at the model's coupling, `S` contracts by `max(κ, a²)` per step
  (`sqNorm_iterate_le_of_letter`). Up the tower `κ → 0`.
* **`scratch_classdefect`** (numerical, SU(2)): at their reference coupling the free letter is faster than their
  glueball by `e^{1.75·10⁶}` in rate.

## What is here

* **`rate_ge_of_slow`** (real numbers): if `c² (ρ²)ᵗ ≤ K rᵗ` at arbitrarily late `t`, with `c, ρ > 0` and `r ≥ 0`,
  then `ρ² ≤ r`.
* **`rateL_ge_of_slow`**: if their truncated correlation of `Φ` against observables `Ψ_t`, local on sets of at most
  `k` sites and `t` apart, is at least `c ρᵗ` at arbitrarily late `t`, then every class model with a one-link bound
  `a` has `ρ² ≤ max(κ, a²)`. The model is no faster than their correlations.
* **`letter_ge_of_slow`**: so once `κ < ρ²`, `ρ² ≤ a²`: the within-class step is at least as slow as their
  correlations.
* **`no_model_of_fast`**: under Peter–Weyl (`HolonomyLetter.PeterWeylBound`, a named classical input), if every
  nontrivial letter of the model's coupling is below `ρ` and `κ < ρ²`, there is no class model. The free letter at a
  coupling whose letters are faster than their glueball is excluded.
* `light_rate_one`: on correlations that do not decay (`ρ = 1`) the model's rate is one. In Tom's reading, the light
  passing the plaquette perfectly on the [111] phase leaves no gap; mass is the compression, `ρ < 1`.

## What it settles and what it does not

Settled: the class route cannot be faster than the theory it models. With the measured `a·m` (`scratch_classdefect`),
their glueball decays at `ρ = e^{−a m}` per lattice step, so the within-class step must be at least that slow. That is
the defect, as a theorem from a lower bound on their correlations.

Not settled. The lower bound on their correlations is the existence of the glueball: physics, not Lean, at their
coupling. The upper bound, the gap, is the open problem. That the letters increase with the coupling (so that
"faster" picks out the small couplings) is classical and not proved here.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.ClassDefect

open MeasureTheory YM YM.RG YM.RG.History YM.Wilson YM.Lattice Finset
open YangMills.ClassHolonomy YangMills.LatticeLetter YangMills.ClassClock YangMills.HolonomyLetter

/-! ## 1. Real numbers -/

/-- **A slower lower bound beats a faster upper bound**: `c² (ρ²)ᵗ ≤ K rᵗ` at arbitrarily late `t` forces `ρ² ≤ r`. -/
theorem rate_ge_of_slow {r ρ c K : ℝ} (hc : 0 < c) (hρ : 0 < ρ) (hr : 0 ≤ r)
    (h : ∀ T : ℕ, ∃ t ≥ T, c ^ 2 * (ρ ^ 2) ^ t ≤ K * r ^ t) : ρ ^ 2 ≤ r := by
  by_contra hlt
  rw [not_le] at hlt
  have hρ2 : 0 < ρ ^ 2 := by positivity
  rcases eq_or_lt_of_le hr with h0 | hrpos
  · obtain ⟨t, ht, hle⟩ := h 1
    rw [← h0, zero_pow (by omega), mul_zero] at hle
    have : 0 < c ^ 2 * (ρ ^ 2) ^ t := by positivity
    linarith
  · have hq : 1 < ρ ^ 2 / r := by rw [one_lt_div hrpos]; exact hlt
    obtain ⟨T, hT⟩ := pow_unbounded_of_one_lt (K / c ^ 2) hq
    obtain ⟨t, ht, hle⟩ := h T
    have hc2 : 0 < c ^ 2 := by positivity
    have h1 : (ρ ^ 2 / r) ^ T ≤ (ρ ^ 2 / r) ^ t := pow_le_pow_right₀ hq.le ht
    have h2 : (ρ ^ 2 / r) ^ t ≤ K / c ^ 2 := by
      rw [div_pow, div_le_div_iff₀ (pow_pos hrpos t) hc2]
      nlinarith
    linarith

/-! ## 2. A class model is no faster than their correlations -/

section model

variable {G : YM.Gauge} {A : History G} {ι : Type} [Fintype ι] {F : HalfStepFamily ι}

/-- **Every class model is at least as slow as their correlations.** If their truncated correlation of `Φ`
against observables local on at most `k` sites, `t` apart, is at least `c ρᵗ` at arbitrarily late `t`, then
`ρ² ≤ max(κ, a²)` for every one-link bound `a` at the model's coupling. -/
theorem rateL_ge_of_slow (M : ClassTimeModel A F) (hR : F.Ramanujan) {a : ℝ} (hL : LetterBound G M.β a)
    {N p : ℕ} {X : Finset (Site (A.S.side 0 p))} {Φ : Config G (A.S.side 0 p) → ℝ}
    (hΦm : Measurable Φ) (hΦb : ∀ V, |Φ V| ≤ 1) (hΦl : LocalOn (X : Set (Site (A.S.side 0 p))) Φ)
    {k : ℕ} {c ρ : ℝ} (hc : 0 < c) (hρ : 0 < ρ)
    (hslow : ∀ T : ℕ, ∃ t ≥ T, ∃ (Y : Finset (Site (A.S.side 0 p))) (Ψ : Config G (A.S.side 0 p) → ℝ),
      Measurable Ψ ∧ (∀ V, |Ψ V| ≤ 1) ∧ LocalOn (Y : Set (Site (A.S.side 0 p))) Ψ ∧ Y.card ≤ k ∧
      TimeApart X Y t ∧
      c * ρ ^ t ≤ |∫ V, Φ V * Ψ V ∂A.levelLaw N p 0 - (∫ V, Φ V ∂A.levelLaw N p 0) * ∫ V, Ψ V ∂A.levelLaw N p 0|) :
    ρ ^ 2 ≤ rateL F a := by
  set θ₁ := max M.θ 1
  have hθ₁ : 1 ≤ θ₁ := le_max_right _ _
  set K := (M.θ ^ X.card) ^ 2 * (θ₁ ^ k) ^ 2
  refine rate_ge_of_slow hc hρ (rateL_nonneg F a) (K := K) fun T => ?_
  obtain ⟨t, ht, Y, Ψ, hΨm, hΨb, hΨl, hYk, hap, hlow⟩ := hslow T
  refine ⟨t, ht, ?_⟩
  rw [M.time N p X Y t Φ Ψ hΦm hΨm hΦb hΨb hΦl hΨl hap] at hlow
  have hpair := (pair_sq_le G F (M.enc_cont N p Φ) (continuous_iterate G F M.β (M.cen_cont N p Ψ) t)).trans
    (mul_le_mul_of_nonneg_left
      (sqNorm_iterate_le_of_letter G F M.hβ hL hR (M.cen_cont N p Ψ) (M.cen_mean N p Ψ) t)
      (sqNorm_nonneg G F _))
  have hE := M.enc_size N p X Φ hΦm hΦb hΦl
  have hC := M.cen_size N p Y Ψ hΨm hΨb hΨl
  have hθY : (M.θ ^ Y.card) ^ 2 ≤ (θ₁ ^ k) ^ 2 := by
    have h1 : M.θ ^ Y.card ≤ θ₁ ^ Y.card := pow_le_pow_left₀ M.hθ (le_max_left _ _) _
    have h2 : θ₁ ^ Y.card ≤ θ₁ ^ k := pow_le_pow_right₀ hθ₁ hYk
    exact pow_le_pow_left₀ (pow_nonneg M.hθ _) (h1.trans h2) 2
  have hr0 := pow_nonneg (rateL_nonneg F a) t
  have hup : pair G F (M.enc N p Φ) ((holonomyStep G F M.β)^[t] (M.cen N p Ψ)) ^ 2 ≤ K * rateL F a ^ t := by
    calc _ ≤ sqNorm G F (M.enc N p Φ) * (rateL F a ^ t * sqNorm G F (M.cen N p Ψ)) := hpair
      _ ≤ (M.θ ^ X.card) ^ 2 * (rateL F a ^ t * (θ₁ ^ k) ^ 2) := by
          apply mul_le_mul hE (mul_le_mul_of_nonneg_left (hC.trans hθY) hr0)
            (mul_nonneg hr0 (sqNorm_nonneg G F _)) (sq_nonneg _)
      _ = K * rateL F a ^ t := by ring
  have hlow2 : (c * ρ ^ t) ^ 2 ≤ pair G F (M.enc N p Φ) ((holonomyStep G F M.β)^[t] (M.cen N p Ψ)) ^ 2 := by
    rw [← sq_abs (pair G F _ _)]
    exact pow_le_pow_left₀ (by positivity) hlow 2
  have e : (c * ρ ^ t) ^ 2 = c ^ 2 * (ρ ^ 2) ^ t := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm t 2]
  rw [e] at hlow2
  exact hlow2.trans hup

/-- **The within-class step is at least as slow as their correlations**, once the classes are faster: `κ < ρ²`
gives `ρ² ≤ a²`. -/
theorem letter_ge_of_slow (M : ClassTimeModel A F) (hR : F.Ramanujan) {a : ℝ} (hL : LetterBound G M.β a)
    {N p : ℕ} {X : Finset (Site (A.S.side 0 p))} {Φ : Config G (A.S.side 0 p) → ℝ}
    (hΦm : Measurable Φ) (hΦb : ∀ V, |Φ V| ≤ 1) (hΦl : LocalOn (X : Set (Site (A.S.side 0 p))) Φ)
    {k : ℕ} {c ρ : ℝ} (hc : 0 < c) (hρ : 0 < ρ)
    (hslow : ∀ T : ℕ, ∃ t ≥ T, ∃ (Y : Finset (Site (A.S.side 0 p))) (Ψ : Config G (A.S.side 0 p) → ℝ),
      Measurable Ψ ∧ (∀ V, |Ψ V| ≤ 1) ∧ LocalOn (Y : Set (Site (A.S.side 0 p))) Ψ ∧ Y.card ≤ k ∧
      TimeApart X Y t ∧
      c * ρ ^ t ≤ |∫ V, Φ V * Ψ V ∂A.levelLaw N p 0 - (∫ V, Φ V ∂A.levelLaw N p 0) * ∫ V, Ψ V ∂A.levelLaw N p 0|)
    (hκ : F.kappa < ρ ^ 2) : ρ ^ 2 ≤ a ^ 2 := by
  have h := rateL_ge_of_slow M hR hL hΦm hΦb hΦl hc hρ hslow
  unfold rateL at h
  rcases le_max_iff.mp h with h1 | h1
  · linarith
  · exact h1

/-- **No class model at a coupling whose letters are faster than their correlations** (under Peter–Weyl): if some
`a ≥ 0` is above every nontrivial letter of the coupling `M.β`, `a² < ρ²` and `κ < ρ²`, the model cannot exist. -/
theorem no_model_of_fast (hPW : PeterWeylBound G) (M : ClassTimeModel A F) (hR : F.Ramanujan) {a : ℝ}
    (ha : 0 ≤ a) (hsup : LetterSup G M.β a)
    {N p : ℕ} {X : Finset (Site (A.S.side 0 p))} {Φ : Config G (A.S.side 0 p) → ℝ}
    (hΦm : Measurable Φ) (hΦb : ∀ V, |Φ V| ≤ 1) (hΦl : LocalOn (X : Set (Site (A.S.side 0 p))) Φ)
    {k : ℕ} {c ρ : ℝ} (hc : 0 < c) (hρ : 0 < ρ)
    (hslow : ∀ T : ℕ, ∃ t ≥ T, ∃ (Y : Finset (Site (A.S.side 0 p))) (Ψ : Config G (A.S.side 0 p) → ℝ),
      Measurable Ψ ∧ (∀ V, |Ψ V| ≤ 1) ∧ LocalOn (Y : Set (Site (A.S.side 0 p))) Ψ ∧ Y.card ≤ k ∧
      TimeApart X Y t ∧
      c * ρ ^ t ≤ |∫ V, Φ V * Ψ V ∂A.levelLaw N p 0 - (∫ V, Φ V ∂A.levelLaw N p 0) * ∫ V, Ψ V ∂A.levelLaw N p 0|)
    (hκ : F.kappa < ρ ^ 2) (hfast : a ^ 2 < ρ ^ 2) : False := by
  have hL : LetterBound G M.β a := (letterBound_iff G hPW M.hβ ha).mpr hsup
  have := letter_ge_of_slow M hR hL hΦm hΦb hΦl hc hρ hslow hκ
  linarith

/-- **On correlations that do not decay the model's rate is one**: no gap. (Tom's light on the [111] phase.) -/
theorem light_rate_one (M : ClassTimeModel A F) (hR : F.Ramanujan) {a : ℝ} (hL : LetterBound G M.β a)
    (ha : a ^ 2 ≤ 1) (hκ1 : F.kappa ≤ 1)
    {N p : ℕ} {X : Finset (Site (A.S.side 0 p))} {Φ : Config G (A.S.side 0 p) → ℝ}
    (hΦm : Measurable Φ) (hΦb : ∀ V, |Φ V| ≤ 1) (hΦl : LocalOn (X : Set (Site (A.S.side 0 p))) Φ)
    {k : ℕ} {c : ℝ} (hc : 0 < c)
    (hslow : ∀ T : ℕ, ∃ t ≥ T, ∃ (Y : Finset (Site (A.S.side 0 p))) (Ψ : Config G (A.S.side 0 p) → ℝ),
      Measurable Ψ ∧ (∀ V, |Ψ V| ≤ 1) ∧ LocalOn (Y : Set (Site (A.S.side 0 p))) Ψ ∧ Y.card ≤ k ∧
      TimeApart X Y t ∧
      c * (1 : ℝ) ^ t ≤ |∫ V, Φ V * Ψ V ∂A.levelLaw N p 0 - (∫ V, Φ V ∂A.levelLaw N p 0) * ∫ V, Ψ V ∂A.levelLaw N p 0|) :
    rateL F a = 1 := by
  have h := rateL_ge_of_slow M hR hL hΦm hΦb hΦl hc one_pos hslow
  have hle : rateL F a ≤ 1 := max_le hκ1 ha
  rw [one_pow] at h
  linarith

end model

end YangMills.ClassDefect
