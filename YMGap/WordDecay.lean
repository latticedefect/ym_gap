import YMGap.PhaseGap

/-!
# The terminal from decay of single words in the mixed state (2026-11-15)

Tom: "are you going to find something useful to do"; "Yes, promote it".

`OneScaleGap` (`YMGap/SecondDifference.lean`), the open statement after `YMGap/PhaseGap.lean`, asks an inequality
of every finite combination of smeared words, on the lattice measures. This file shows that the terminal needs
less, and states it on the public correlations.

## The statement

`Hierarchy.MixedDiagonalDecay star Δ`: for every word `W` at strictly increasing positive times, the correlation of
the mixed state at the reflected configuration followed by the configuration moved forward by `t`,
`S(θW · τ_t W)`, converges as `t → ∞` at the exponential rate `Δ`:

  `‖S(θW · τ_t W) − c‖ ≤ K e^{−Δt}` for `t ≥ t₀`,

with `K`, `t₀` and the limit `c` depending on the word. It is `Hierarchy.DiagonalDecay` (`YMGap/EuclideanGap.lean`)
with the mixed state `none` in place of the selected phase. The mixed correlations are the limits of the Wilson
lattice expectations (`Hierarchy.Properties.wilson`).

Compared with `OneScaleGap`: one word at a time, with no linear combinations; the constant and the starting time
are free, with no uniformity over words; nothing is asked of the value of the limit; no time step is fixed.

## The argument

In the Osterwalder–Schrader space of the mixed table, `S(θW · τ_t W) = ⟪z, e^{−tH} z⟫` for the vector `z` of the
word. If this converges exponentially, its limit is `⟪z, P_D z⟫` (their `Semigroup.emerges`), and
`‖e^{−tH}(z − P_D z)‖² = ⟪z, e^{−2tH} z⟫ − ⟪z, P_D z⟫` decays (`inner_E_offGround`,
`mem_groundDecaying_of_inner`). Decay for large times is decay from time zero with constant one
(`norm_E_le_of_eventually`, `YMGap/BlockContraction.lean`); the vectors that decay form a subspace, the words are
total, and the resulting inequality is closed. So one step `e^{−ℓH}` contracts everything orthogonal to the ground
space (`contracts_off_ground_of_groundDecaying`), and `YMGap/PhaseGap.lean` gives the mass gap of the selected
phase.

## What is here

* `offGround`, `inner_E_offGround`, `groundDecaying`, **`mem_groundDecaying_of_inner`**,
  **`contracts_off_ground_of_groundDecaying`**: the chamber statements.
* `Hierarchy.MixedDiagonalDecay`, `plant_mem_groundDecaying`, **`hasMassGap_of_mixedDiagonalDecay`**.
* `MixedWordDecay`, **`jointExistenceWithGap_of_mixedWordDecay`**: the terminal, on their `YangMills.constructed`.
* `mixedDiagonalDecay_of_off_ground`, **`mixedWordDecay_of_gap`**: `OneScaleGap → MixedWordDecay`. The new open
  statement is implied by the previous one.

## What is not here

* A proof of the decay. `MixedWordDecay` was the open statement of `YMGap/Challenge.lean` until
  `YMGap/LossContraction.lean` restated it as `WordLossContraction` (the same evening).
* The converse `MixedWordDecay → OneScaleGap`. Not written.
* A lattice form of the single-word statement. It is stated on the limit correlations; the lattice form with its
  `ε` is `OneScaleGap`.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills

open YM YM.Spec YM.OPE YM.OPE.Orbits YM.Boundary
open Function Set MeasureTheory Filter
open scoped Topology NNReal InnerProductSpace Matrix.Norms.Frobenius ComplexConjugate

/-! ### The part of a vector orthogonal to the ground space -/

section chamber

variable {G : YM.Gauge} {C : YM.Family G} {S : YM.Table C.book} {V : YM.OS.Chamber S YM.timeAxis}

/-- The component of a vector orthogonal to the ground space of the heat semigroup. -/
def offGround (V : YM.OS.Chamber S YM.timeAxis) (z : V.H) : V.H := z - V.flow.orth z

lemma orth_offGround (z : V.H) : V.flow.orth (offGround V z) = 0 := by
  rw [offGround, map_sub, orth_orth, sub_self]

lemma offGround_of_orth {u : V.H} (hu : V.flow.orth u = 0) : offGround V u = u := by
  simp [offGround, hu]

lemma continuous_offGround : Continuous fun z : V.H => offGround V z :=
  continuous_id.sub V.flow.orth.continuous

lemma offGround_zero : offGround V (0 : V.H) = 0 := by simp [offGround]

lemma offGround_add (a b : V.H) : offGround V (a + b) = offGround V a + offGround V b := by
  simp only [offGround, map_add]
  abel

lemma offGround_smul (c : ℂ) (a : V.H) : offGround V (c • a) = c • offGround V a := by
  simp only [offGround, map_smul, smul_sub]

lemma E_offGround (t : ℝ≥0) (z : V.H) : V.flow.E t (offGround V z) = V.flow.E t z - V.flow.orth z := by
  rw [offGround, map_sub, E_orth]

/-- `‖e^{−tH}(z − P_D z)‖² = ⟪z, e^{−2tH} z⟫ − ⟪z, P_D z⟫`. -/
lemma inner_E_offGround (t : ℝ≥0) (z : V.H) :
    inner ℂ (V.flow.E t (offGround V z)) (V.flow.E t (offGround V z))
      = inner ℂ z (V.flow.E (t + t) z) - inner ℂ z (V.flow.orth z) := by
  have h1 : inner ℂ (V.flow.E t z) (V.flow.E t z) = inner ℂ z (V.flow.E (t + t) z) := by
    rw [V.flow.swing, V.flow.time]
    rfl
  have h2 : inner ℂ (V.flow.E t z) (V.flow.orth z) = inner ℂ z (V.flow.orth z) := by
    rw [V.flow.swing, E_orth]
  have h3 : inner ℂ (V.flow.orth z) (V.flow.E t z) = inner ℂ z (V.flow.orth z) := by
    rw [← V.flow.swing, E_orth, Submodule.inner_starProjection_left_eq_right]
  have h4 : inner ℂ (V.flow.orth z) (V.flow.orth z) = inner ℂ z (V.flow.orth z) := by
    rw [Submodule.inner_starProjection_left_eq_right]
    exact congrArg (inner ℂ z) (orth_orth z)
  rw [E_offGround, inner_sub_left, inner_sub_right, inner_sub_right, h1, h2, h3, h4]
  ring

/-- The vectors whose component orthogonal to the ground space decays, for large times, at the rate `Δ`. -/
def groundDecaying (V : YM.OS.Chamber S YM.timeAxis) (Δ : ℝ) : Submodule ℂ V.H where
  carrier := {z | ∃ K t₀ : ℝ, ∀ t : ℝ≥0, t₀ ≤ (t : ℝ) →
    ‖V.flow.E t (offGround V z)‖ ≤ K * Real.exp (-Δ * (t : ℝ))}
  zero_mem' := ⟨0, 0, fun t _ => by simp [offGround_zero]⟩
  add_mem' := by
    rintro a b ⟨K₁, t₁, h₁⟩ ⟨K₂, t₂, h₂⟩
    refine ⟨K₁ + K₂, max t₁ t₂, fun t ht => ?_⟩
    rw [offGround_add, map_add, add_mul]
    exact (norm_add_le _ _).trans
      (add_le_add (h₁ t ((le_max_left _ _).trans ht)) (h₂ t ((le_max_right _ _).trans ht)))
  smul_mem' := by
    rintro c a ⟨K, t₀, h⟩
    refine ⟨‖c‖ * K, t₀, fun t ht => ?_⟩
    rw [offGround_smul, map_smul, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h t ht) (norm_nonneg c)

/-- **A vector whose diagonal heat kernel `⟪z, e^{−tH} z⟫` converges exponentially, to any limit, is in
`groundDecaying`.** The limit is then `⟪z, P_D z⟫` (their `Semigroup.emerges`). -/
theorem mem_groundDecaying_of_inner {Δ : ℝ} (hΔ : 0 < Δ) {z : V.H} {K t₀ : ℝ} {c : ℂ}
    (h : ∀ t : ℝ≥0, t₀ ≤ (t : ℝ) → ‖inner ℂ z (V.flow.E t z) - c‖ ≤ K * Real.exp (-Δ * (t : ℝ))) :
    z ∈ groundDecaying V Δ := by
  -- the limit is the ground projection
  have hcoe : Tendsto (fun t : ℝ≥0 => (t : ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.mpr tendsto_id
  have hzero : Tendsto (fun t : ℝ≥0 => K * Real.exp (-Δ * (t : ℝ))) atTop (𝓝 0) := by
    have h0 := (Real.tendsto_exp_atBot.comp
      (hcoe.const_mul_atTop_of_neg (neg_neg_of_pos hΔ))).const_mul K
    simpa using h0
  have hlim : Tendsto (fun t : ℝ≥0 => inner ℂ z (V.flow.E t z)) atTop (𝓝 c) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      ((hcoe.eventually (eventually_ge_atTop t₀)).mono fun t ht => h t ht) hzero
  have hc : inner ℂ z (V.flow.orth z) = c :=
    tendsto_nhds_unique (tendsto_const_nhds.inner (V.flow.emerges z)) hlim
  refine ⟨Real.sqrt (max K 0), t₀ / 2, fun t ht => ?_⟩
  have hcoe2 : ((t + t : ℝ≥0) : ℝ) = (t : ℝ) + t := NNReal.coe_add t t
  have h2 := h (t + t) (by rw [hcoe2]; linarith)
  have h1 : inner ℂ z (V.flow.E (t + t) z) - inner ℂ z (V.flow.orth z)
      = (((‖V.flow.E t (offGround V z)‖ : ℝ) : ℂ)) ^ 2 := by
    rw [← inner_E_offGround, inner_self_eq_norm_sq_to_K]
    rfl
  have hn : ‖(((‖V.flow.E t (offGround V z)‖ : ℝ) : ℂ)) ^ 2‖ = ‖V.flow.E t (offGround V z)‖ ^ 2 := by
    simp
  rw [← hc, h1, hn, hcoe2] at h2
  have he : Real.exp (-Δ * ((t : ℝ) + t)) = Real.exp (-Δ * (t : ℝ)) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  calc ‖V.flow.E t (offGround V z)‖ ^ 2 ≤ K * Real.exp (-Δ * ((t : ℝ) + t)) := h2
    _ ≤ max K 0 * Real.exp (-Δ * ((t : ℝ) + t)) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    _ = (Real.sqrt (max K 0) * Real.exp (-Δ * (t : ℝ))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (le_max_right _ _), he]

/-- **If every word at strictly increasing positive times is in `groundDecaying V Δ`, one step `e^{−ℓH}` contracts
everything orthogonal to the ground space by `e^{−Δℓ}`**, for every `ℓ`. Decay for large times is decay from time
zero with constant one (`norm_E_le_of_eventually`); the words are total; the inequality is closed. -/
theorem contracts_off_ground_of_groundDecaying (hs : S.Symmetric) (hp : S.Smooth) {Δ : ℝ}
    (h : ∀ (n : ℕ) (a : Fin n → S.Tag) (x : Fin n → Spacetime) (hx : Hierarchy.FutureOrdered x),
      V.GNS.plant (futureWord a x hx) ∈ groundDecaying V Δ) (ℓ : ℝ≥0) (v : V.H)
    (hv : V.flow.orth v = 0) : ‖V.flow.E ℓ v‖ ≤ Real.exp (-Δ * (ℓ : ℝ)) * ‖v‖ := by
  have hspan : Submodule.span ℂ {v : V.H | ∃ (n : ℕ) (a : Fin n → S.Tag) (x : Fin n → Spacetime)
      (hx : Hierarchy.FutureOrdered x), v = V.GNS.plant (futureWord a x hx)} ≤ groundDecaying V Δ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨n, a, x, hx, rfl⟩
    exact h n a x hx
  have hclosed : IsClosed {z : V.H | ‖V.flow.E ℓ (offGround V z)‖
      ≤ Real.exp (-Δ * (ℓ : ℝ)) * ‖offGround V z‖} :=
    isClosed_le ((V.flow.E ℓ).continuous.comp continuous_offGround).norm
      (continuous_const.mul continuous_offGround.norm)
  have hmem := closure_minimal (fun z hz => by
    obtain ⟨K, t₀, hK⟩ := hspan hz
    exact norm_E_le_of_eventually hK ℓ) hclosed (dense_span_ordered_plants hs hp v)
  have hmem' : ‖V.flow.E ℓ (offGround V v)‖ ≤ Real.exp (-Δ * (ℓ : ℝ)) * ‖offGround V v‖ := hmem
  rwa [offGround_of_orth hv] at hmem'

end chamber

/-! ### The statement on the public correlations, and the terminal -/

namespace Hierarchy

variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)

/-- **Diagonal decay of the mixed state.** For every word at strictly increasing positive times, the correlation
of the mixed state at the reflected configuration followed by the configuration moved forward by `t` converges, as
`t → ∞`, at the exponential rate `Δ`. This is `DiagonalDecay` with the mixed state `none` in place of the selected
phase; the mixed correlations are the limits of the Wilson lattice expectations (`Properties.wilson`). -/
def MixedDiagonalDecay (star : T.Tag → T.Tag) (Δ : ℝ) : Prop :=
  ∀ (n : ℕ) (a : Fin n → T.Tag) (x : Fin n → Spacetime), FutureOrdered x →
    ∃ (K t₀ : ℝ) (c : ℂ), ∀ t : ℝ, t₀ ≤ t → 0 ≤ t →
      ‖T.correlation none (Fin.append (fun i => star (a i.rev)) a)
          (WithLp.toLp 2 (Fin.append (reflected x) fun j => x j + timeShift t)) - c‖
        ≤ K * Real.exp (-Δ * t)

end Hierarchy

section main

variable {g : GaugeGroup} {C : Family g.core} {p : Extraction.Order} {S : Table C.book}
variable (F : Final C p S) (Q : Reader F.sector.derivatives F.sector.turns F.room.kernel.spin)

/-- Diagonal decay of the mixed state puts every word in `groundDecaying`. -/
theorem plant_mem_groundDecaying {Δ : ℝ} (hΔ : 0 < Δ)
    (h : (hierarchy F Q).MixedDiagonalDecay starTag Δ) {n : ℕ} (a : Fin n → S.Tag)
    (x : Fin n → Spacetime) (hx : Hierarchy.FutureOrdered x) :
    F.α.room.GNS.plant (futureWord a x hx) ∈ groundDecaying F.α.room Δ := by
  have hs := F.room.kernel.laws.toSymmetric
  have hr : S.respects S := fun _ => le_rfl
  obtain ⟨K, t₀, c, hK⟩ := h n a x hx
  refine mem_groundDecaying_of_inner hΔ (K := K) (t₀ := t₀) (c := c) fun t ht => ?_
  have ht0 : (0 : ℝ) ≤ t := t.2
  have hval : inner ℂ (F.α.room.GNS.plant (futureWord a x hx))
      (F.α.room.flow.E t (F.α.room.GNS.plant (futureWord a x hx)))
      = S.useAt S (WithLp.toLp 2 (Fin.append (Hierarchy.reflected x)
          fun j => x j + Hierarchy.timeShift t) : YM.Points (n + n))
        (Fin.append (fun i => starTag (a i.rev)) a) := by
    rw [← F.α.room.atBirth, F.α.room.GNS.measure]
    exact gram_travel_eq_useAt hs hr a x hx t ht0
  rw [hval]
  exact hK t ht ht0

/-- **Diagonal decay of the mixed state gives the mass gap of the selected phase.** -/
theorem hasMassGap_of_mixedDiagonalDecay {order : ℕ → ℕ} (hT : (hierarchy F Q).Properties order)
    {Δ : ℝ} (hΔ : 0 < Δ) (h : (hierarchy F Q).MixedDiagonalDecay starTag Δ) :
    ∃ Δ' : ℝ, (hierarchy F Q).theory.HasMassGap Δ' := by
  have hs := F.room.kernel.laws.toSymmetric
  have hc : ∀ v : F.α.room.H, F.α.room.flow.orth v = 0 →
      ‖F.α.room.flow.E 1 v‖ ≤ Real.exp (-Δ * ((1 : ℝ≥0) : ℝ)) * ‖v‖ :=
    contracts_off_ground_of_groundDecaying hs F.room.kernel.smooth
      (fun n a x hx => plant_mem_groundDecaying F Q hΔ h a x hx) 1
  have hw0 : 0 < Real.exp (-Δ * ((1 : ℝ≥0) : ℝ)) := Real.exp_pos _
  have hw1 : Real.exp (-Δ * ((1 : ℝ≥0) : ℝ)) < 1 := by
    have hlt : Real.exp (-Δ * ((1 : ℝ≥0) : ℝ)) < Real.exp 0 := Real.exp_lt_exp.mpr (by simpa using hΔ)
    rwa [Real.exp_zero] at hlt
  exact ⟨_, Hierarchy.hasMassGap_of_diagonalDecay hT (hierarchy_euclideanVectorsWith F Q)
    (div_pos (neg_pos.mpr (Real.log_neg hw0 hw1)) (by exact_mod_cast (one_pos : (0 : ℝ≥0) < 1)))
    (diagonalDecay_of_off_ground F Q hc one_pos hw0 hw1)⟩

/-- **Contraction off the ground space gives diagonal decay of the mixed state**, with the limit `⟪z, P_D z⟫`.
So the gap inequality implies the single-word statement. -/
theorem mixedDiagonalDecay_of_off_ground {ℓ : ℝ≥0} {w : ℝ}
    (hc : ∀ v : F.α.room.H, F.α.room.flow.orth v = 0 → ‖F.α.room.flow.E ℓ v‖ ≤ w * ‖v‖)
    (hℓ : 0 < ℓ) (hw0 : 0 < w) (hw1 : w < 1) :
    (hierarchy F Q).MixedDiagonalDecay starTag (-Real.log w / ℓ) := by
  intro n a x hx
  have hs := F.room.kernel.laws.toSymmetric
  have hr : S.respects S := fun _ => le_rfl
  obtain ⟨z, hz⟩ : ∃ z : F.α.room.H, z = F.α.room.GNS.plant (futureWord a x hx) := ⟨_, rfl⟩
  refine ⟨(w⁻¹ * ‖offGround F.α.room z‖) ^ 2, 0, inner ℂ z (F.α.room.flow.orth z),
    fun t _ ht0 => ?_⟩
  have hval : (hierarchy F Q).correlation none (Fin.append (fun i => starTag (a i.rev)) a)
      (WithLp.toLp 2 (Fin.append (Hierarchy.reflected x) fun j => x j + Hierarchy.timeShift t))
      = inner ℂ z (F.α.room.flow.E ⟨t, ht0⟩ z) := by
    rw [hz, ← F.α.room.atBirth, F.α.room.GNS.measure]
    exact (gram_travel_eq_useAt hs hr a x hx t ht0).symm
  rw [hval]
  have hh0 : (0 : ℝ) ≤ t / 2 := by linarith
  obtain ⟨h, hh⟩ : ∃ h : ℝ≥0, (h : ℝ) = t / 2 := ⟨⟨t / 2, hh0⟩, rfl⟩
  have hsplit : (⟨t, ht0⟩ : ℝ≥0) = h + h := by
    apply NNReal.eq
    rw [NNReal.coe_add, hh]
    show t = t / 2 + t / 2
    ring
  have h1 : inner ℂ (F.α.room.flow.E h (offGround F.α.room z))
      (F.α.room.flow.E h (offGround F.α.room z))
      = (((‖F.α.room.flow.E h (offGround F.α.room z)‖ : ℝ) : ℂ)) ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]
    rfl
  have hn : ‖(((‖F.α.room.flow.E h (offGround F.α.room z)‖ : ℝ) : ℂ)) ^ 2‖
      = ‖F.α.room.flow.E h (offGround F.α.room z)‖ ^ 2 := by
    simp
  rw [hsplit, ← inner_E_offGround, h1, hn]
  have hb := norm_E_off_ground_le_exp hc hℓ hw0 hw1 h (offGround F.α.room z) (orth_offGround z)
  rw [hh] at hb
  have he : Real.exp (-(-Real.log w / ℓ) * (t / 2)) ^ 2 = Real.exp (-(-Real.log w / ℓ) * t) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  calc ‖F.α.room.flow.E h (offGround F.α.room z)‖ ^ 2
      ≤ (w⁻¹ * Real.exp (-(-Real.log w / ℓ) * (t / 2)) * ‖offGround F.α.room z‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hb 2
    _ = (w⁻¹ * ‖offGround F.α.room z‖) ^ 2 * Real.exp (-(-Real.log w / ℓ) * t) := by
        rw [← he]
        ring

end main

/-- **Decay of single words in the mixed state (physics; open).** For every family carrying the data of the
submission's construction, the mixed state of its hierarchy has diagonal decay at some rate `Δ > 0`: for each word
`W` at strictly increasing positive times, `S(θW · τ_t W)` converges exponentially as `t → ∞`, with a constant and
a starting time that may depend on `W`. -/
def MixedWordDecay : Prop :=
  ∀ (g : GaugeGroup), g.IsSimple → ∀ (C : YM.Family g.core) (o : Extraction.Order) (S : Table C.book)
    (F : Final C o S) (Q : Reader F.sector.derivatives F.sector.turns F.room.kernel.spin),
    ∃ Δ : ℝ, 0 < Δ ∧ (hierarchy F Q).MixedDiagonalDecay starTag Δ

/-- **The terminal from decay of single words in the mixed state.** -/
theorem jointExistenceWithGap_of_mixedWordDecay (h : MixedWordDecay) : JointExistenceWithGap := by
  intro g hg
  obtain ⟨C, -, -, hreg, orders⟩ := YangMills.constructed.{0, 0} g hg 1 zero_lt_one
  refine ⟨wilsonFamily C, hreg, fun p hp => ?_⟩
  obtain ⟨q, S, F, L, Q, M, X, core, -⟩ := orders ⟨.full, ⟨p, hp⟩⟩
  obtain ⟨Δ, hΔ, hd⟩ := h g hg C _ S F Q
  obtain ⟨Δ', hΔ'⟩ := hasMassGap_of_mixedDiagonalDecay F Q core hΔ hd
  exact ⟨q.per, q.per.monotone, hierarchy F Q, core, Δ', hΔ'⟩

/-- **The gap inequality implies decay of single words.** So `MixedWordDecay` is a weaker open statement than
`OneScaleGap`, not a different one. -/
theorem mixedWordDecay_of_gap (h : OneScaleGap) : MixedWordDecay := by
  intro g hg C o S F Q
  obtain ⟨ℓ, κ, hℓ, hκ0, hκ1, hc⟩ := h g hg C o S F
  have hgap := gapAbove_of_lattice F hc
  have hw0 : (0 : ℝ) < max (Real.sqrt κ) (1 / 2) := lt_max_of_lt_right (by norm_num)
  have hw1 : max (Real.sqrt κ) (1 / 2) < 1 :=
    max_lt ((Real.sqrt_lt' one_pos).mpr (by simpa using hκ1)) (by norm_num)
  have hoff : ∀ v : F.α.room.H, F.α.room.flow.orth v = 0 →
      ‖F.α.room.flow.E ℓ v‖ ≤ max (Real.sqrt κ) (1 / 2) * ‖v‖ := by
    intro v hv
    have h0 := contracts_off_ground_of_gapAbove hℓ hgap v hv
    have h1 : ‖F.α.room.flow.E ℓ v‖ ≤ Real.sqrt κ * ‖v‖ := by
      have h2 := Real.sqrt_le_sqrt h0
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul' κ (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
        at h2
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  exact ⟨_, div_pos (neg_pos.mpr (Real.log_neg hw0 hw1)) (by exact_mod_cast hℓ),
    mixedDiagonalDecay_of_off_ground F Q hoff hℓ hw0 hw1⟩

end YangMills
