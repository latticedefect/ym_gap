import YMGap.WordDecay

/-!
# The open statement as a contraction of the loss (2026-11-15)

Tom: "now perfect squares, ward, phi krien should make more sense"; "and the proof should reduce now"; "and just
tweak the born rule"; "Yes, promote it".

`MixedWordDecay` (`YMGap/WordDecay.lean`) asks, for each word `W`, three constants (`K`, `t₀` and the limit `c`)
with `‖S(θW · τ_t W) − c‖ ≤ K e^{−Δt}`. This file removes all three, in both directions.

## The statement

Write `C(t) = S(θW · τ_t W)` for the correlation of the mixed state at the reflected word followed by the word
moved forward by `t`, and, for a time step `s`, the loss of step `k`

  `D_k = Re C(ks) − Re C((k+1)s)`.

`Hierarchy.MixedLossContraction star s κ`: for every word at strictly increasing positive times,
`D_{m+1} ≤ κ D_m` for arbitrarily large `m`. Three values of one correlation at equally spaced times.

## Where the four words enter

In the Osterwalder–Schrader space of the mixed table, with `z` the vector of the word and `h = s/2`:

* **The Born rule, at two times.** `C(2t) = ‖e^{−tH}z‖²` is a square. At two different times,
  `⟪e^{−pH}z, e^{−qH}z⟫ = ‖e^{−rH}z‖²` whenever `p + q = 2r` (`inner_E_E`): the pairing depends on the sum only.
* **Perfect squares.** `y ↦ ‖y‖² − ‖e^{−hH}y‖²` is a nonnegative form, and its Cauchy–Schwarz inequality with the
  Born rule at two times is `D_{k+1}² ≤ D_k D_{k+2}` (`loss_sq_le`): the ratio `D_{k+1}/D_k` never decreases. A
  contraction at a late step is therefore a contraction at every earlier step (`contract_of_later`).
* **Ward.** The ground space is fixed exactly by the semigroup, so the loss does not see it (`loss_offGround`):
  no limit is subtracted.
* **Krein, φ⁴.** `D_{m+1} ≤ κ D_m` is the gap form `κ‖u‖² − (1+κ)‖e^{−hH}u‖² + ‖e^{−2hH}u‖² ≥ 0` of
  `YMGap/SecondDifference.lean` at the one vector `u = e^{−mhH}z` (`loss_contract_of_form`).

Then the losses are bounded by a geometric series, the square norm off the ground space is their sum
(`norm_E_nsmul_offGround_sq_le`), and the word is in `groundDecaying` (`mem_groundDecaying_of_loss`).

## The entropy form

Tom: "yeah but wordloss is compresion the AI is thinking entropy with words".

One step `e^{−sH}` compresses the word. `Hierarchy.wordCompression`, `log D_k − log D_{k+1}`, is minus the logarithm
of the fraction of the loss that survives step `k`: the compression of that step, in nats.

* The compression never increases from one step to the next (`wordCompression_succ_le`): `loss_sq_le` read in
  nats. The loss itself never increases either (`loss_succ_le`, the square `‖(1 − e^{−2hH})e^{−khH}z‖² ≥ 0`).
* `Hierarchy.MixedCompressionRate star s Δ`: at arbitrarily late steps, every word's loss has vanished or is
  compressed by at least `Δs` nats. It is `MixedLossContraction` with `κ = e^{−Δs}` (`mixedCompressionRate_iff`),
  and the rate of compression is the rate of decay (`mixedDiagonalDecay_of_compressionRate`).
* `WordCompressionRate`, **`wordCompressionRate_iff_lossContraction`**, `wordCompressionRate_iff_mixedWordDecay`,
  `jointExistenceWithGap_of_compressionRate`.

## What is here

* `contract_of_later`, `contract_of_frequently`, `le_pow_mul_of_contract`, `sq_re_inner_sub_le`: real sequences and
  the Cauchy–Schwarz inequality of the form.
* `inner_E_E`, `loss`, `loss_nonneg`, `loss_sq_le`, `loss_offGround`, `loss_contract_of_form`,
  `gapForm_off_ground`, **`mem_groundDecaying_of_loss`**: the chamber statements.
* `Hierarchy.wordPair`, `Hierarchy.wordLoss`, `Hierarchy.MixedLossContraction`, `wordLoss_eq_loss`,
  `mixedDiagonalDecay_of_plants`, **`mixedDiagonalDecay_of_lossContraction`**,
  `mixedLossContraction_of_off_ground`.
* `WordLossContraction`, **`mixedWordDecay_of_lossContraction`**, **`jointExistenceWithGap_of_lossContraction`**,
  `wordLossContraction_of_mixedWordDecay`, **`wordLossContraction_iff_mixedWordDecay`**,
  `wordLossContraction_of_gap`.

## What is not here

* A proof of the contraction. `WordLossContraction` is the open statement (`YMGap/Challenge.lean`). It is
  equivalent to `MixedWordDecay`, with fewer constants; it is not a weaker statement.
* A finite time at which the inequality can be checked. The ratio `D_{k+1}/D_k` increases with `k`, so the late
  steps are the hard ones.
* A lattice form. It is stated on the limit correlations.
* The entropy of a measure. With `C(t) = ∫ e^{−tE} dμ_W(E)` the correlation is a partition function at inverse
  temperature `t`, `d²/dt² log C` is the variance of the energy, and the relative entropy of the cooled word
  against the original is `−log(C(t)/C(0)) − t⟨E⟩_t`. None of that is formalised: the chamber of the mixed table
  has no spectral measure in this project. What is formalised is the logarithm of the loss ratio.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills

open YM YM.Spec YM.OPE YM.OPE.Orbits YM.Boundary
open Function Set MeasureTheory Filter
open scoped Topology NNReal InnerProductSpace Matrix.Norms.Frobenius ComplexConjugate

/-! ### Real sequences: with perfect squares, a late contraction is an early one -/

/-- For a nonnegative sequence with `D_{k+1}² ≤ D_k D_{k+2}`, a contraction `D_{k+d+1} ≤ κ D_{k+d}` at a later
index gives the contraction at `k`. -/
lemma contract_of_later {D : ℕ → ℝ} (h0 : ∀ k, 0 ≤ D k) (hsq : ∀ k, D (k + 1) ^ 2 ≤ D k * D (k + 2))
    {κ : ℝ} (hκ : 0 ≤ κ) :
    ∀ (d k : ℕ), D (k + d + 1) ≤ κ * D (k + d) → D (k + 1) ≤ κ * D k := by
  intro d
  induction d with
  | zero => intro k h; simpa using h
  | succ d ih =>
    intro k h
    have h1 : D (k + 2) ≤ κ * D (k + 1) := by
      apply ih (k + 1)
      have e : k + 1 + d = k + (d + 1) := by omega
      rw [e]
      exact h
    rcases eq_or_lt_of_le (h0 (k + 1)) with hz | hpos
    · rw [← hz]
      exact mul_nonneg hκ (h0 k)
    · have h2 : D (k + 1) * D (k + 1) ≤ (κ * D k) * D (k + 1) := by
        calc D (k + 1) * D (k + 1) = D (k + 1) ^ 2 := (sq _).symm
          _ ≤ D k * D (k + 2) := hsq k
          _ ≤ D k * (κ * D (k + 1)) := mul_le_mul_of_nonneg_left h1 (h0 k)
          _ = (κ * D k) * D (k + 1) := by ring
      exact le_of_mul_le_mul_right h2 hpos

/-- If the contraction holds at arbitrarily large indices, it holds at every index. -/
lemma contract_of_frequently {D : ℕ → ℝ} (h0 : ∀ k, 0 ≤ D k)
    (hsq : ∀ k, D (k + 1) ^ 2 ≤ D k * D (k + 2)) {κ : ℝ} (hκ : 0 ≤ κ)
    (hf : ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ D (m + 1) ≤ κ * D m) (k : ℕ) : D (k + 1) ≤ κ * D k := by
  obtain ⟨m, hm, h⟩ := hf k
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  exact contract_of_later h0 hsq hκ d k h

lemma le_pow_mul_of_contract {D : ℕ → ℝ} {κ : ℝ} (hκ : 0 ≤ κ) (h : ∀ k, D (k + 1) ≤ κ * D k)
    (k : ℕ) : D k ≤ κ ^ k * D 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc D (k + 1) ≤ κ * D k := h k
      _ ≤ κ * (κ ^ k * D 0) := mul_le_mul_of_nonneg_left ih hκ
      _ = κ ^ (k + 1) * D 0 := by ring

/-- **A perfect square.** For a linear map `A` that does not increase norms, `y ↦ ‖y‖² − ‖Ay‖²` is a nonnegative
form; this is its Cauchy–Schwarz inequality. -/
lemma sq_re_inner_sub_le {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] (A : X →L[ℂ] X)
    (hA : ∀ y, ‖A y‖ ≤ ‖y‖) (a b : X) :
    ((inner ℂ a b).re - (inner ℂ (A a) (A b)).re) ^ 2
      ≤ (‖a‖ ^ 2 - ‖A a‖ ^ 2) * (‖b‖ ^ 2 - ‖A b‖ ^ 2) := by
  have hexp : ∀ (u v : X) (x : ℝ),
      ‖u + (x : ℂ) • v‖ ^ 2 = ‖u‖ ^ 2 + 2 * x * (inner ℂ u v).re + x ^ 2 * ‖v‖ ^ 2 := by
    intro u v x
    have h1 := norm_add_sq (𝕜 := ℂ) u ((x : ℂ) • v)
    have h2 : RCLike.re (inner ℂ u ((x : ℂ) • v)) = x * (inner ℂ u v).re := by
      rw [inner_smul_right]
      simp
    have h3 : ‖(x : ℂ) • v‖ ^ 2 = x ^ 2 * ‖v‖ ^ 2 := by
      rw [norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [h1, h2, h3]
    ring
  have hq : ∀ x : ℝ, 0 ≤ (‖b‖ ^ 2 - ‖A b‖ ^ 2) * (x * x)
      + (2 * ((inner ℂ a b).re - (inner ℂ (A a) (A b)).re)) * x + (‖a‖ ^ 2 - ‖A a‖ ^ 2) := by
    intro x
    have h4 : ‖A (a + (x : ℂ) • b)‖ ^ 2 ≤ ‖a + (x : ℂ) • b‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hA _) 2
    rw [map_add, map_smul, hexp, hexp] at h4
    nlinarith [h4]
  have hd := discrim_le_zero hq
  rw [discrim] at hd
  nlinarith [hd]

/-! ### The chamber: the loss of the square norm, step by step -/

section chamber

variable {G : YM.Gauge} {C : YM.Family G} {S : YM.Table C.book} {V : YM.OS.Chamber S YM.timeAxis}

lemma norm_flow_le (t : ℝ≥0) (y : V.H) : ‖V.flow.E t y‖ ≤ ‖y‖ :=
  ((V.flow.E t).le_opNorm y).trans (mul_le_of_le_one_left (norm_nonneg _) (V.flow.shrinks t))

lemma E_succ_nsmul (h : ℝ≥0) (k : ℕ) (z : V.H) :
    V.flow.E ((k + 1) • h) z = V.flow.E h (V.flow.E (k • h) z) := by
  rw [succ_nsmul', V.flow.time, ContinuousLinearMap.comp_apply]

lemma re_inner_self (x : V.H) : (inner ℂ x x).re = ‖x‖ ^ 2 := by
  have h : inner ℂ x x = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [h, Complex.ofReal_re]

/-- **The Born rule at two times.** The pairing of the vector at the times `p` and `q` is the square of its norm
at the mean time: `⟪e^{−pH}z, e^{−qH}z⟫ = ‖e^{−rH}z‖²` when `p + q = 2r`. -/
lemma inner_E_E {p q r : ℝ≥0} (hpq : p + q = r + r) (z : V.H) :
    inner ℂ (V.flow.E p z) (V.flow.E q z) = ((‖V.flow.E r z‖ ^ 2 : ℝ) : ℂ) := by
  rw [V.flow.swing, ← ContinuousLinearMap.comp_apply, ← V.flow.time, hpq, inner_E_add_self]

/-- The loss of the square norm of `z` in step `k` of size `h`: `‖e^{−khH}z‖² − ‖e^{−(k+1)hH}z‖²`. -/
def loss (V : YM.OS.Chamber S YM.timeAxis) (h : ℝ≥0) (z : V.H) (k : ℕ) : ℝ :=
  ‖V.flow.E (k • h) z‖ ^ 2 - ‖V.flow.E ((k + 1) • h) z‖ ^ 2

lemma loss_nonneg (h : ℝ≥0) (z : V.H) (k : ℕ) : 0 ≤ loss V h z k := by
  rw [loss, E_succ_nsmul, sub_nonneg]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_flow_le h _) 2

/-- **Perfect squares: the loss is logarithmically convex in the step.** -/
lemma loss_sq_le (h : ℝ≥0) (z : V.H) (k : ℕ) :
    loss V h z (k + 1) ^ 2 ≤ loss V h z k * loss V h z (k + 2) := by
  have key := sq_re_inner_sub_le (V.flow.E h) (norm_flow_le h) (V.flow.E (k • h) z)
    (V.flow.E ((k + 2) • h) z)
  have e1 : k • h + (k + 2) • h = (k + 1) • h + (k + 1) • h := by
    rw [← add_nsmul, ← add_nsmul]
    congr 1
    omega
  have e2 : (k + 1) • h + (k + 2 + 1) • h = (k + 2) • h + (k + 2) • h := by
    rw [← add_nsmul, ← add_nsmul]
    congr 1
    omega
  rw [← E_succ_nsmul, ← E_succ_nsmul, inner_E_E e1, inner_E_E e2, Complex.ofReal_re,
    Complex.ofReal_re] at key
  unfold loss
  exact key

/-- `‖e^{−tH}(z − P_D z)‖² = ‖e^{−tH}z‖² − ‖P_D z‖²`. -/
lemma norm_E_offGround_sq (t : ℝ≥0) (z : V.H) :
    ‖V.flow.E t (offGround V z)‖ ^ 2 = ‖V.flow.E t z‖ ^ 2 - ‖V.flow.orth z‖ ^ 2 := by
  have h4 : inner ℂ (V.flow.orth z) (V.flow.orth z) = inner ℂ z (V.flow.orth z) := by
    rw [Submodule.inner_starProjection_left_eq_right]
    exact congrArg (inner ℂ z) (orth_orth z)
  have h := congrArg Complex.re (inner_E_offGround t z)
  rw [Complex.sub_re, ← h4, re_inner_self, re_inner_self, inner_E_add_self, Complex.ofReal_re] at h
  exact h

/-- **Ward: the loss does not see the ground space.** -/
lemma loss_offGround (h : ℝ≥0) (z : V.H) (k : ℕ) : loss V h (offGround V z) k = loss V h z k := by
  rw [loss, loss, norm_E_offGround_sq, norm_E_offGround_sq]
  ring

/-- **Krein: the contraction of the loss at step `m` is the gap form at the vector `e^{−mℓH}u`.** -/
lemma loss_contract_of_form {ℓ : ℝ≥0} {κ : ℝ} (u : V.H) (m : ℕ)
    (h : 0 ≤ κ * ‖V.flow.E (m • ℓ) u‖ ^ 2 - (1 + κ) * ‖V.flow.E ℓ (V.flow.E (m • ℓ) u)‖ ^ 2
      + ‖V.flow.E (ℓ + ℓ) (V.flow.E (m • ℓ) u)‖ ^ 2) :
    loss V ℓ u (m + 1) ≤ κ * loss V ℓ u m := by
  have e1 : V.flow.E ℓ (V.flow.E (m • ℓ) u) = V.flow.E ((m + 1) • ℓ) u := (E_succ_nsmul ℓ m u).symm
  have e2 : V.flow.E (ℓ + ℓ) (V.flow.E (m • ℓ) u) = V.flow.E ((m + 1 + 1) • ℓ) u := by
    rw [E_succ_nsmul, E_succ_nsmul, V.flow.time, ContinuousLinearMap.comp_apply]
  rw [e1, e2] at h
  unfold loss
  linarith

lemma loss_contract_of_gapAbove {ℓ : ℝ≥0} {κ : ℝ} (hg : GapAbove V ℓ κ) (z : V.H) (m : ℕ) :
    loss V ℓ z (m + 1) ≤ κ * loss V ℓ z m :=
  loss_contract_of_form z m (hg _)

/-- Contraction off the ground space gives the gap form at every vector off the ground space. -/
lemma gapForm_off_ground {ℓ : ℝ≥0} {w : ℝ} (hw1 : w ≤ 1)
    (hc : ∀ v : V.H, V.flow.orth v = 0 → ‖V.flow.E ℓ v‖ ≤ w * ‖v‖) (v : V.H)
    (hv : V.flow.orth v = 0) :
    0 ≤ w ^ 2 * ‖v‖ ^ 2 - (1 + w ^ 2) * ‖V.flow.E ℓ v‖ ^ 2 + ‖V.flow.E (ℓ + ℓ) v‖ ^ 2 := by
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = ‖v‖ := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = ‖V.flow.E ℓ v‖ := ⟨_, rfl⟩
  obtain ⟨c, hc'⟩ : ∃ c : ℝ, c = ‖V.flow.E (ℓ + ℓ) v‖ := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by rw [ha]; exact norm_nonneg _
  have hb0 : 0 ≤ b := by rw [hb]; exact norm_nonneg _
  have hc0 : 0 ≤ c := by rw [hc']; exact norm_nonneg _
  have hba : b ≤ w * a := by rw [ha, hb]; exact hc v hv
  have hac : b ^ 2 ≤ a * c := by rw [ha, hb, hc']; exact norm_E_sq_le ℓ v
  rw [← ha, ← hb, ← hc']
  rcases eq_or_lt_of_le ha0 with ha' | hapos
  · have hb' : b = 0 := le_antisymm (by rw [← ha'] at hba; simpa using hba) hb0
    rw [← ha', hb']
    have : 0 ≤ c ^ 2 := sq_nonneg c
    simpa using this
  · have hwa : w * a ≤ a := mul_le_of_le_one_left ha0 hw1
    have h1 : b ^ 4 ≤ a ^ 2 * c ^ 2 := by
      calc b ^ 4 = (b ^ 2) ^ 2 := by ring
        _ ≤ (a * c) ^ 2 := pow_le_pow_left₀ (sq_nonneg b) hac 2
        _ = a ^ 2 * c ^ 2 := by ring
    have h2 : 0 ≤ (w ^ 2 * a ^ 2 - b ^ 2) * (a ^ 2 - b ^ 2) := by
      refine mul_nonneg ?_ ?_
      · have := pow_le_pow_left₀ hb0 hba 2
        nlinarith [this]
      · have := pow_le_pow_left₀ hb0 (hba.trans hwa) 2
        linarith
    have h3 : 0 ≤ a ^ 2 * (w ^ 2 * a ^ 2 - (1 + w ^ 2) * b ^ 2 + c ^ 2) := by
      have e : a ^ 2 * (w ^ 2 * a ^ 2 - (1 + w ^ 2) * b ^ 2 + c ^ 2)
          = (w ^ 2 * a ^ 2 - b ^ 2) * (a ^ 2 - b ^ 2) + (a ^ 2 * c ^ 2 - b ^ 4) := by ring
      rw [e]
      linarith
    exact (mul_nonneg_iff_of_pos_left (pow_pos hapos 2)).mp h3

/-- The square norm off the ground space, along the multiples of the step, is bounded by the geometric series of
the losses. -/
lemma norm_E_nsmul_offGround_sq_le {h : ℝ≥0} (hh : 0 < h) {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ < 1)
    {z : V.H} (hc : ∀ k, loss V h z (k + 1) ≤ κ * loss V h z k) (k : ℕ) :
    ‖V.flow.E (k • h) (offGround V z)‖ ^ 2 ≤ loss V h z 0 / (1 - κ) * κ ^ k := by
  have h1κ : 0 < 1 - κ := by linarith
  have hgeo : ∀ j, loss V h z j ≤ κ ^ j * loss V h z 0 := le_pow_mul_of_contract hκ0 hc
  have hstep : ∀ j, ‖V.flow.E (j • h) (offGround V z)‖ ^ 2
      = ‖V.flow.E ((j + 1) • h) (offGround V z)‖ ^ 2 + loss V h z j := by
    intro j
    rw [← loss_offGround, loss]
    ring
  have hsum : ∀ n : ℕ, ‖V.flow.E (k • h) (offGround V z)‖ ^ 2
      ≤ ‖V.flow.E ((k + n) • h) (offGround V z)‖ ^ 2
        + loss V h z 0 / (1 - κ) * κ ^ k * (1 - κ ^ n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show k + (n + 1) = k + n + 1 from rfl]
      have h2 := hstep (k + n)
      have h3 := hgeo (k + n)
      have h4 : loss V h z 0 / (1 - κ) * κ ^ k * (1 - κ ^ n) + κ ^ (k + n) * loss V h z 0
          = loss V h z 0 / (1 - κ) * κ ^ k * (1 - κ ^ (n + 1)) := by
        field_simp
        ring
      linarith
  have hT : Tendsto (fun n : ℕ => (k + n) • h) atTop atTop := by
    rw [← NNReal.tendsto_coe_atTop]
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) * (h : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const (by exact_mod_cast hh)
    refine tendsto_atTop_mono (fun n => ?_) h1
    have hcoe : (((k + n) • h : ℝ≥0) : ℝ) = ((k : ℝ) + n) * h := by simp [nsmul_eq_mul]
    rw [hcoe]
    exact mul_le_mul_of_nonneg_right (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) h.2
  have he : Tendsto (fun n : ℕ => ‖V.flow.E ((k + n) • h) (offGround V z)‖ ^ 2) atTop (𝓝 0) := by
    have h1 := (V.flow.emerges (offGround V z)).comp hT
    rw [orth_offGround] at h1
    have h2 := (h1.norm).pow 2
    simpa using h2
  have hB : 0 ≤ loss V h z 0 / (1 - κ) * κ ^ k :=
    mul_nonneg (div_nonneg (loss_nonneg h z 0) h1κ.le) (pow_nonneg hκ0 k)
  have hlim := he.add_const (loss V h z 0 / (1 - κ) * κ ^ k)
  rw [zero_add] at hlim
  refine ge_of_tendsto' hlim fun n => ?_
  have h5 := hsum n
  have h6 : loss V h z 0 / (1 - κ) * κ ^ k * (1 - κ ^ n) ≤ loss V h z 0 / (1 - κ) * κ ^ k :=
    mul_le_of_le_one_right hB (by linarith [pow_nonneg hκ0 n])
  linarith

/-- **If the loss of `z` contracts by `κ < 1` at arbitrarily late steps of size `h`, then `z` is in
`groundDecaying`**, at the rate `−log κ/(2h)`. No limit and no constant enter the hypothesis. -/
theorem mem_groundDecaying_of_loss {h : ℝ≥0} (hh : 0 < h) {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1)
    {z : V.H} (hf : ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ loss V h z (m + 1) ≤ κ * loss V h z m) :
    z ∈ groundDecaying V (-Real.log κ / (2 * (h : ℝ))) := by
  have hc : ∀ k, loss V h z (k + 1) ≤ κ * loss V h z k :=
    contract_of_frequently (loss_nonneg h z) (loss_sq_le h z) hκ0.le hf
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have hne : (h : ℝ) ≠ 0 := hh'.ne'
  have h1κ : 0 < 1 - κ := by linarith
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = loss V h z 0 / (1 - κ) := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hB]; exact div_nonneg (loss_nonneg h z 0) h1κ.le
  refine ⟨Real.sqrt (B * κ⁻¹), 0, fun t _ => ?_⟩
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = ⌊(t : ℝ) / (h : ℝ)⌋₊ := ⟨_, rfl⟩
  have hkle : (k : ℝ) ≤ (t : ℝ) / h := by rw [hk]; exact Nat.floor_le (by positivity)
  have hklt : (t : ℝ) / h < k + 1 := by rw [hk]; exact Nat.lt_floor_add_one _
  have hcoe : ((k • h : ℝ≥0) : ℝ) = k * h := by simp [nsmul_eq_mul]
  have hkt : k • h ≤ t := by
    rw [← NNReal.coe_le_coe, hcoe]
    calc (k : ℝ) * h ≤ ((t : ℝ) / h) * h := mul_le_mul_of_nonneg_right hkle hh'.le
      _ = t := by field_simp
  have h1 : ‖V.flow.E t (offGround V z)‖ ≤ ‖V.flow.E (k • h) (offGround V z)‖ := by
    have hsplit : V.flow.E t (offGround V z)
        = V.flow.E (t - k • h) (V.flow.E (k • h) (offGround V z)) := by
      rw [← ContinuousLinearMap.comp_apply, ← V.flow.time, tsub_add_cancel_of_le hkt]
    rw [hsplit]
    exact norm_flow_le _ _
  have h2 := norm_E_nsmul_offGround_sq_le hh hκ0.le hκ1 hc k
  rw [← hB] at h2
  have hlog : Real.log κ < 0 := Real.log_neg hκ0 hκ1
  have h3 : κ ^ k ≤ κ⁻¹ * Real.exp (-(-Real.log κ / (2 * (h : ℝ))) * (t : ℝ)) ^ 2 := by
    have e1 : κ ^ k = Real.exp (k * Real.log κ) := by rw [Real.exp_nat_mul, Real.exp_log hκ0]
    have e2 : κ⁻¹ * Real.exp (-(-Real.log κ / (2 * (h : ℝ))) * (t : ℝ)) ^ 2
        = Real.exp (((t : ℝ) / h - 1) * Real.log κ) := by
      rw [← Real.exp_nat_mul, ← Real.exp_log (inv_pos.mpr hκ0), Real.log_inv, ← Real.exp_add]
      congr 1
      push_cast
      field_simp
      ring
    rw [e1, e2, Real.exp_le_exp]
    exact mul_le_mul_of_nonpos_right (by linarith) hlog.le
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  calc ‖V.flow.E t (offGround V z)‖ ^ 2 ≤ ‖V.flow.E (k • h) (offGround V z)‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ B * κ ^ k := h2
    _ ≤ B * (κ⁻¹ * Real.exp (-(-Real.log κ / (2 * (h : ℝ))) * (t : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_left h3 hB0
    _ = (Real.sqrt (B * κ⁻¹) * Real.exp (-(-Real.log κ / (2 * (h : ℝ))) * (t : ℝ))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (mul_nonneg hB0 (inv_pos.mpr hκ0).le)]
        ring

end chamber

/-! ### The statement on the public correlations -/

namespace Hierarchy

variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)

/-- The correlation of the mixed state at the reflected word followed by the word moved forward by `t`:
`C(t) = S(θW · τ_t W)`. -/
def wordPair (star : T.Tag → T.Tag) {n : ℕ} (a : Fin n → T.Tag) (x : Fin n → Spacetime) (t : ℝ) : ℂ :=
  T.correlation none (Fin.append (fun i => star (a i.rev)) a)
    (WithLp.toLp 2 (Fin.append (reflected x) fun j => x j + timeShift t))

/-- The loss of step `k` of size `s`: `Re C(ks) − Re C((k+1)s)`. -/
def wordLoss (star : T.Tag → T.Tag) (s : ℝ) {n : ℕ} (a : Fin n → T.Tag) (x : Fin n → Spacetime)
    (k : ℕ) : ℝ :=
  (T.wordPair star a x (k * s)).re - (T.wordPair star a x ((k + 1) * s)).re

/-- **Contraction of the loss, in the mixed state.** For every word at strictly increasing positive times, the
loss of one step contracts by `κ` in the next, at arbitrarily late steps. Three values of one correlation at
equally spaced times; no constant, no limit, no starting time. -/
def MixedLossContraction (star : T.Tag → T.Tag) (s κ : ℝ) : Prop :=
  ∀ (n : ℕ) (a : Fin n → T.Tag) (x : Fin n → Spacetime), FutureOrdered x →
    ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ T.wordLoss star s a x (m + 1) ≤ κ * T.wordLoss star s a x m

end Hierarchy

section main

variable {g : GaugeGroup} {C : Family g.core} {p : Extraction.Order} {S : Table C.book}
variable (F : Final C p S) (Q : Reader F.sector.derivatives F.sector.turns F.room.kernel.spin)

/-- The pair of a word is the diagonal heat kernel of its vector. -/
lemma wordPair_eq_inner {n : ℕ} (a : Fin n → S.Tag) (x : Fin n → Spacetime)
    (hx : Hierarchy.FutureOrdered x) (t : ℝ≥0) :
    (hierarchy F Q).wordPair starTag a x (t : ℝ)
      = inner ℂ (F.α.room.GNS.plant (futureWord a x hx))
          (F.α.room.flow.E t (F.α.room.GNS.plant (futureWord a x hx))) := by
  have hs := F.room.kernel.laws.toSymmetric
  have hr : S.respects S := fun _ => le_rfl
  unfold Hierarchy.wordPair
  rw [← F.α.room.atBirth, F.α.room.GNS.measure]
  exact (gram_travel_eq_useAt hs hr a x hx t t.2).symm

/-- The loss of a word on the correlations, at the step `2h`, is the loss of its vector at the step `h`. -/
lemma wordLoss_eq_loss (hh : ℝ≥0) {n : ℕ} (a : Fin n → S.Tag) (x : Fin n → Spacetime)
    (hx : Hierarchy.FutureOrdered x) (k : ℕ) :
    (hierarchy F Q).wordLoss starTag (2 * (hh : ℝ)) a x k
      = loss F.α.room hh (F.α.room.GNS.plant (futureWord a x hx)) k := by
  have hpair : ∀ j : ℕ, ((hierarchy F Q).wordPair starTag a x ((j : ℝ) * (2 * (hh : ℝ)))).re
      = ‖F.α.room.flow.E (j • hh) (F.α.room.GNS.plant (futureWord a x hx))‖ ^ 2 := by
    intro j
    have e : (j : ℝ) * (2 * (hh : ℝ)) = ((j • hh + j • hh : ℝ≥0) : ℝ) := by
      rw [NNReal.coe_add]
      simp only [nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast]
      ring
    rw [e, wordPair_eq_inner F Q a x hx, inner_E_add_self, Complex.ofReal_re]
  have h1 := hpair k
  have h2 := hpair (k + 1)
  rw [Nat.cast_add, Nat.cast_one] at h2
  unfold Hierarchy.wordLoss loss
  rw [h1, h2]

/-- Contraction of the loss puts every word in `groundDecaying`. -/
theorem plant_mem_groundDecaying_of_loss {s κ : ℝ} (hs0 : 0 < s) (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (h : (hierarchy F Q).MixedLossContraction starTag s κ) {n : ℕ} (a : Fin n → S.Tag)
    (x : Fin n → Spacetime) (hx : Hierarchy.FutureOrdered x) :
    F.α.room.GNS.plant (futureWord a x hx) ∈ groundDecaying F.α.room (-Real.log κ / s) := by
  obtain ⟨hh, hhval⟩ : ∃ hh : ℝ≥0, (hh : ℝ) = s / 2 := ⟨⟨s / 2, by linarith⟩, rfl⟩
  have hhpos : 0 < hh := by
    rw [← NNReal.coe_pos, hhval]
    linarith
  have hs2 : s = 2 * (hh : ℝ) := by rw [hhval]; ring
  subst hs2
  exact mem_groundDecaying_of_loss hhpos hκ0 hκ1 fun N => by
    obtain ⟨m, hm, hc⟩ := h n a x hx N
    refine ⟨m, hm, ?_⟩
    rw [wordLoss_eq_loss F Q hh a x hx, wordLoss_eq_loss F Q hh a x hx] at hc
    exact hc

/-- Words in `groundDecaying` give diagonal decay of the mixed state, with the limit `⟪z, P_D z⟫`. The converse of
`plant_mem_groundDecaying`. -/
theorem mixedDiagonalDecay_of_plants {Δ : ℝ}
    (h : ∀ (n : ℕ) (a : Fin n → S.Tag) (x : Fin n → Spacetime) (hx : Hierarchy.FutureOrdered x),
      F.α.room.GNS.plant (futureWord a x hx) ∈ groundDecaying F.α.room Δ) :
    (hierarchy F Q).MixedDiagonalDecay starTag Δ := by
  intro n a x hx
  obtain ⟨K, t₀, hK⟩ := h n a x hx
  obtain ⟨z, hz⟩ : ∃ z : F.α.room.H, z = F.α.room.GNS.plant (futureWord a x hx) := ⟨_, rfl⟩
  rw [← hz] at hK
  refine ⟨K ^ 2, 2 * t₀, inner ℂ z (F.α.room.flow.orth z), fun t ht ht0 => ?_⟩
  have hh0 : (0 : ℝ) ≤ t / 2 := by linarith
  obtain ⟨h', hh⟩ : ∃ h' : ℝ≥0, (h' : ℝ) = t / 2 := ⟨⟨t / 2, hh0⟩, rfl⟩
  have hval : (hierarchy F Q).correlation none (Fin.append (fun i => starTag (a i.rev)) a)
      (WithLp.toLp 2 (Fin.append (Hierarchy.reflected x) fun j => x j + Hierarchy.timeShift t))
      = inner ℂ z (F.α.room.flow.E (h' + h') z) := by
    have e : t = ((h' + h' : ℝ≥0) : ℝ) := by
      rw [NNReal.coe_add, hh]
      ring
    rw [hz, e]
    exact wordPair_eq_inner F Q a x hx (h' + h')
  rw [hval, ← inner_E_offGround]
  have h1 : inner ℂ (F.α.room.flow.E h' (offGround F.α.room z))
      (F.α.room.flow.E h' (offGround F.α.room z))
      = (((‖F.α.room.flow.E h' (offGround F.α.room z)‖ : ℝ) : ℂ)) ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]
    rfl
  have hn : ‖(((‖F.α.room.flow.E h' (offGround F.α.room z)‖ : ℝ) : ℂ)) ^ 2‖
      = ‖F.α.room.flow.E h' (offGround F.α.room z)‖ ^ 2 := by
    simp
  rw [h1, hn]
  have hb := hK h' (by rw [hh]; linarith)
  rw [hh] at hb
  have he : Real.exp (-Δ * (t / 2)) ^ 2 = Real.exp (-Δ * t) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  calc ‖F.α.room.flow.E h' (offGround F.α.room z)‖ ^ 2
      ≤ (K * Real.exp (-Δ * (t / 2))) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
    _ = K ^ 2 * Real.exp (-Δ * t) := by rw [mul_pow, he]

/-- **Contraction of the loss gives diagonal decay of the mixed state**, at the rate `−log κ / s`. -/
theorem mixedDiagonalDecay_of_lossContraction {s κ : ℝ} (hs0 : 0 < s) (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (h : (hierarchy F Q).MixedLossContraction starTag s κ) :
    (hierarchy F Q).MixedDiagonalDecay starTag (-Real.log κ / s) :=
  mixedDiagonalDecay_of_plants F Q fun _ a x hx =>
    plant_mem_groundDecaying_of_loss F Q hs0 hκ0 hκ1 h a x hx

/-- Contraction off the ground space gives the contraction of the loss of every word, at every step. -/
theorem mixedLossContraction_of_off_ground {ℓ : ℝ≥0} {w : ℝ} (hw1 : w ≤ 1)
    (hc : ∀ v : F.α.room.H, F.α.room.flow.orth v = 0 → ‖F.α.room.flow.E ℓ v‖ ≤ w * ‖v‖) :
    (hierarchy F Q).MixedLossContraction starTag (2 * (ℓ : ℝ)) (w ^ 2) := by
  intro n a x hx N
  refine ⟨N, le_rfl, ?_⟩
  rw [wordLoss_eq_loss F Q ℓ a x hx, wordLoss_eq_loss F Q ℓ a x hx, ← loss_offGround,
    ← loss_offGround ℓ _ N]
  exact loss_contract_of_form _ N (gapForm_off_ground hw1 hc _ (by
    rw [orth_E]
    exact orth_offGround _))

end main

/-- **Contraction of the loss of single words in the mixed state (physics; open).** For every family carrying the
data of the submission's construction there are a time step `s > 0` and `κ < 1` such that, for each word `W` at
strictly increasing positive times, with `C(t) = S(θW · τ_t W)` and `D_k = Re C(ks) − Re C((k+1)s)`,
`D_{m+1} ≤ κ D_m` for arbitrarily large `m`. -/
def WordLossContraction : Prop :=
  ∀ (g : GaugeGroup), g.IsSimple → ∀ (C : YM.Family g.core) (o : Extraction.Order) (S : Table C.book)
    (F : Final C o S) (Q : Reader F.sector.derivatives F.sector.turns F.room.kernel.spin),
    ∃ s κ : ℝ, 0 < s ∧ 0 < κ ∧ κ < 1 ∧ (hierarchy F Q).MixedLossContraction starTag s κ

/-- **Contraction of the loss gives decay of single words.** -/
theorem mixedWordDecay_of_lossContraction (h : WordLossContraction) : MixedWordDecay := by
  intro g hg C o S F Q
  obtain ⟨s, κ, hs, hκ0, hκ1, hc⟩ := h g hg C o S F Q
  exact ⟨-Real.log κ / s, div_pos (neg_pos.mpr (Real.log_neg hκ0 hκ1)) hs,
    mixedDiagonalDecay_of_lossContraction F Q hs hκ0 hκ1 hc⟩

/-- **The terminal from the contraction of the loss of single words.** -/
theorem jointExistenceWithGap_of_lossContraction (h : WordLossContraction) : JointExistenceWithGap :=
  jointExistenceWithGap_of_mixedWordDecay (mixedWordDecay_of_lossContraction h)

/-- **Decay of single words gives the contraction of the loss**, at every step. -/
theorem wordLossContraction_of_mixedWordDecay (h : MixedWordDecay) : WordLossContraction := by
  intro g hg C o S F Q
  obtain ⟨Δ, hΔ, hd⟩ := h g hg C o S F Q
  have hs := F.room.kernel.laws.toSymmetric
  have hc : ∀ v : F.α.room.H, F.α.room.flow.orth v = 0 →
      ‖F.α.room.flow.E 1 v‖ ≤ Real.exp (-Δ * ((1 : ℝ≥0) : ℝ)) * ‖v‖ :=
    contracts_off_ground_of_groundDecaying hs F.room.kernel.smooth
      (fun n a x hx => plant_mem_groundDecaying F Q hΔ hd a x hx) 1
  have hw0 : 0 < Real.exp (-Δ * ((1 : ℝ≥0) : ℝ)) := Real.exp_pos _
  have hw1 : Real.exp (-Δ * ((1 : ℝ≥0) : ℝ)) < 1 := by
    have hlt : Real.exp (-Δ * ((1 : ℝ≥0) : ℝ)) < Real.exp 0 := Real.exp_lt_exp.mpr (by simpa using hΔ)
    rwa [Real.exp_zero] at hlt
  exact ⟨2 * ((1 : ℝ≥0) : ℝ), Real.exp (-Δ * ((1 : ℝ≥0) : ℝ)) ^ 2, by simp, pow_pos hw0 2,
    pow_lt_one₀ hw0.le hw1 two_ne_zero, mixedLossContraction_of_off_ground F Q hw1.le hc⟩

/-- **The two single-word statements are the same statement.** -/
theorem wordLossContraction_iff_mixedWordDecay : WordLossContraction ↔ MixedWordDecay :=
  ⟨mixedWordDecay_of_lossContraction, wordLossContraction_of_mixedWordDecay⟩

/-- The gap inequality implies the contraction of the loss. -/
theorem wordLossContraction_of_gap (h : OneScaleGap) : WordLossContraction :=
  wordLossContraction_of_mixedWordDecay (mixedWordDecay_of_gap h)

/-! ### The entropy form: the compression of a word's loss, in nats -/

/-- For a positive sequence with `D_{k+1}² ≤ D_k D_{k+2}`, the logarithmic drop per step does not increase. -/
lemma log_sub_log_le {D : ℕ → ℝ} (hsq : ∀ k, D (k + 1) ^ 2 ≤ D k * D (k + 2)) (k : ℕ)
    (h0 : 0 < D k) (h1 : 0 < D (k + 1)) (h2 : 0 < D (k + 2)) :
    Real.log (D (k + 1)) - Real.log (D (k + 2)) ≤ Real.log (D k) - Real.log (D (k + 1)) := by
  have h := Real.log_le_log (pow_pos h1 2) (hsq k)
  rw [Real.log_pow, Real.log_mul h0.ne' h2.ne'] at h
  push_cast at h
  linarith

/-- A contraction `B ≤ e^{−c} A` is a logarithmic drop of at least `c`, or nothing left to lose. -/
lemma contract_iff_log {A B c : ℝ} (hB : 0 ≤ B) (hBA : B ≤ A) :
    B ≤ Real.exp (-c) * A ↔ (B = 0 ∨ c ≤ Real.log A - Real.log B) := by
  have hA : 0 ≤ A := hB.trans hBA
  constructor
  · intro h
    rcases eq_or_lt_of_le hB with hB0 | hBpos
    · exact Or.inl hB0.symm
    · right
      have hApos : 0 < A := hBpos.trans_le hBA
      have h1 := Real.log_le_log hBpos h
      rw [Real.log_mul (Real.exp_pos _).ne' hApos.ne', Real.log_exp] at h1
      linarith
  · rintro (hB0 | h)
    · rw [hB0]
      exact mul_nonneg (Real.exp_pos _).le hA
    · rcases eq_or_lt_of_le hB with hB0 | hBpos
      · rw [← hB0]
        exact mul_nonneg (Real.exp_pos _).le hA
      · have hApos : 0 < A := hBpos.trans_le hBA
        have h1 : Real.log B ≤ -c + Real.log A := by linarith
        have h2 := Real.exp_le_exp.mpr h1
        rwa [Real.exp_log hBpos, Real.exp_add, Real.exp_log hApos] at h2

section chamber

variable {G : YM.Gauge} {C : YM.Family G} {S : YM.Table C.book} {V : YM.OS.Chamber S YM.timeAxis}

/-- **A perfect square: the loss does not increase from one step to the next.** It is
`‖(1 − e^{−2hH}) e^{−khH}z‖² ≥ 0`. -/
lemma loss_succ_le (h : ℝ≥0) (z : V.H) (k : ℕ) : loss V h z (k + 1) ≤ loss V h z k := by
  have h0 : 0 ≤ ‖V.flow.E (k • h) z - V.flow.E (h + h) (V.flow.E (k • h) z)‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq (𝕜 := ℂ), inner_E_add_self] at h0
  simp only [RCLike.re_to_complex, Complex.ofReal_re] at h0
  have h1 := loss_contract_of_form (ℓ := h) (κ := 1) z k (by linarith)
  linarith

end chamber

namespace Hierarchy

variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)

/-- **The compression of step `k` of a word's loss, in nats**: minus the logarithm of the fraction of the loss
that survives the step, `log D_k − log D_{k+1}`. -/
def wordCompression (star : T.Tag → T.Tag) (s : ℝ) {n : ℕ} (a : Fin n → T.Tag)
    (x : Fin n → Spacetime) (k : ℕ) : ℝ :=
  Real.log (T.wordLoss star s a x k) - Real.log (T.wordLoss star s a x (k + 1))

/-- **A rate of compression, in the mixed state.** For every word at strictly increasing positive times, at
arbitrarily late steps of size `s`, either nothing is left to lose or the loss is compressed by at least `Δ s`
nats: at least `Δ` nats per unit time. -/
def MixedCompressionRate (star : T.Tag → T.Tag) (s Δ : ℝ) : Prop :=
  ∀ (n : ℕ) (a : Fin n → T.Tag) (x : Fin n → Spacetime), FutureOrdered x →
    ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧
      (T.wordLoss star s a x (m + 1) = 0 ∨ Δ * s ≤ T.wordCompression star s a x m)

end Hierarchy

section main

variable {g : GaugeGroup} {C : Family g.core} {p : Extraction.Order} {S : Table C.book}
variable (F : Final C p S) (Q : Reader F.sector.derivatives F.sector.turns F.room.kernel.spin)

lemma exists_half {s : ℝ} (hs : 0 ≤ s) : ∃ hh : ℝ≥0, s = 2 * (hh : ℝ) :=
  ⟨⟨s / 2, by linarith⟩, by
    show s = 2 * (s / 2)
    ring⟩

lemma wordLoss_nonneg {s : ℝ} (hs : 0 ≤ s) {n : ℕ} (a : Fin n → S.Tag) (x : Fin n → Spacetime)
    (hx : Hierarchy.FutureOrdered x) (k : ℕ) : 0 ≤ (hierarchy F Q).wordLoss starTag s a x k := by
  obtain ⟨hh, rfl⟩ := exists_half hs
  rw [wordLoss_eq_loss F Q hh a x hx]
  exact loss_nonneg _ _ _

lemma wordLoss_succ_le {s : ℝ} (hs : 0 ≤ s) {n : ℕ} (a : Fin n → S.Tag) (x : Fin n → Spacetime)
    (hx : Hierarchy.FutureOrdered x) (k : ℕ) :
    (hierarchy F Q).wordLoss starTag s a x (k + 1) ≤ (hierarchy F Q).wordLoss starTag s a x k := by
  obtain ⟨hh, rfl⟩ := exists_half hs
  rw [wordLoss_eq_loss F Q hh a x hx, wordLoss_eq_loss F Q hh a x hx]
  exact loss_succ_le _ _ _

lemma wordLoss_sq_le {s : ℝ} (hs : 0 ≤ s) {n : ℕ} (a : Fin n → S.Tag) (x : Fin n → Spacetime)
    (hx : Hierarchy.FutureOrdered x) (k : ℕ) :
    (hierarchy F Q).wordLoss starTag s a x (k + 1) ^ 2
      ≤ (hierarchy F Q).wordLoss starTag s a x k * (hierarchy F Q).wordLoss starTag s a x (k + 2) := by
  obtain ⟨hh, rfl⟩ := exists_half hs
  rw [wordLoss_eq_loss F Q hh a x hx, wordLoss_eq_loss F Q hh a x hx, wordLoss_eq_loss F Q hh a x hx]
  exact loss_sq_le _ _ _

/-- **The compression of a word's loss never increases from one step to the next**, as long as there is
something left to lose. This is the perfect square `loss_sq_le`, read in nats. -/
theorem wordCompression_succ_le {s : ℝ} (hs : 0 ≤ s) {n : ℕ} (a : Fin n → S.Tag)
    (x : Fin n → Spacetime) (hx : Hierarchy.FutureOrdered x) (k : ℕ)
    (hpos : 0 < (hierarchy F Q).wordLoss starTag s a x (k + 2)) :
    (hierarchy F Q).wordCompression starTag s a x (k + 1)
      ≤ (hierarchy F Q).wordCompression starTag s a x k := by
  have h1 : 0 < (hierarchy F Q).wordLoss starTag s a x (k + 1) :=
    hpos.trans_le (wordLoss_succ_le F Q hs a x hx (k + 1))
  have h0 : 0 < (hierarchy F Q).wordLoss starTag s a x k :=
    h1.trans_le (wordLoss_succ_le F Q hs a x hx k)
  unfold Hierarchy.wordCompression
  exact log_sub_log_le (D := fun j => (hierarchy F Q).wordLoss starTag s a x j)
    (wordLoss_sq_le F Q hs a x hx) k h0 h1 hpos

/-- **A rate of compression `Δ` is the contraction of the loss by `e^{−Δs}` per step.** -/
theorem mixedCompressionRate_iff {s Δ : ℝ} (hs : 0 ≤ s) :
    (hierarchy F Q).MixedCompressionRate starTag s Δ
      ↔ (hierarchy F Q).MixedLossContraction starTag s (Real.exp (-(Δ * s))) := by
  constructor
  · intro h n a x hx N
    obtain ⟨m, hm, hc⟩ := h n a x hx N
    exact ⟨m, hm, (contract_iff_log (wordLoss_nonneg F Q hs a x hx (m + 1))
      (wordLoss_succ_le F Q hs a x hx m)).mpr hc⟩
  · intro h n a x hx N
    obtain ⟨m, hm, hc⟩ := h n a x hx N
    exact ⟨m, hm, (contract_iff_log (wordLoss_nonneg F Q hs a x hx (m + 1))
      (wordLoss_succ_le F Q hs a x hx m)).mp hc⟩

/-- **The rate of compression is the rate of decay.** If every word's loss is compressed by at least `Δ` nats per
unit time at arbitrarily late steps, the mixed state has diagonal decay at the rate `Δ`. -/
theorem mixedDiagonalDecay_of_compressionRate {s Δ : ℝ} (hs : 0 < s) (hΔ : 0 < Δ)
    (h : (hierarchy F Q).MixedCompressionRate starTag s Δ) :
    (hierarchy F Q).MixedDiagonalDecay starTag Δ := by
  have h1 := (mixedCompressionRate_iff F Q hs.le).mp h
  have hlt : Real.exp (-(Δ * s)) < 1 := by
    have h0 := Real.exp_lt_exp.mpr (neg_neg_of_pos (mul_pos hΔ hs))
    rwa [Real.exp_zero] at h0
  have h2 := mixedDiagonalDecay_of_lossContraction F Q hs (Real.exp_pos _) hlt h1
  have e : -Real.log (Real.exp (-(Δ * s))) / s = Δ := by
    rw [Real.log_exp, neg_neg, mul_div_cancel_right₀ _ hs.ne']
  rwa [e] at h2

end main

/-- **A rate of compression of the loss of single words in the mixed state.** For every family carrying the data
of the submission's construction there are a time step `s > 0` and a rate `Δ > 0` such that, for each word at
strictly increasing positive times, at arbitrarily late steps either its loss has vanished or it is compressed by
at least `Δ s` nats in the step. `WordLossContraction` with `κ = e^{−Δs}`. -/
def WordCompressionRate : Prop :=
  ∀ (g : GaugeGroup), g.IsSimple → ∀ (C : YM.Family g.core) (o : Extraction.Order) (S : Table C.book)
    (F : Final C o S) (Q : Reader F.sector.derivatives F.sector.turns F.room.kernel.spin),
    ∃ s Δ : ℝ, 0 < s ∧ 0 < Δ ∧ (hierarchy F Q).MixedCompressionRate starTag s Δ

/-- **The entropy form is the contraction of the loss.** -/
theorem wordCompressionRate_iff_lossContraction : WordCompressionRate ↔ WordLossContraction := by
  constructor
  · intro h g hg C o S F Q
    obtain ⟨s, Δ, hs, hΔ, hc⟩ := h g hg C o S F Q
    refine ⟨s, Real.exp (-(Δ * s)), hs, Real.exp_pos _, ?_, (mixedCompressionRate_iff F Q hs.le).mp hc⟩
    have h0 := Real.exp_lt_exp.mpr (neg_neg_of_pos (mul_pos hΔ hs))
    rwa [Real.exp_zero] at h0
  · intro h g hg C o S F Q
    obtain ⟨s, κ, hs, hκ0, hκ1, hc⟩ := h g hg C o S F Q
    refine ⟨s, -Real.log κ / s, hs, div_pos (neg_pos.mpr (Real.log_neg hκ0 hκ1)) hs, ?_⟩
    have e : Real.exp (-(-Real.log κ / s * s)) = κ := by
      rw [div_mul_cancel₀ _ hs.ne', neg_neg, Real.exp_log hκ0]
    rw [mixedCompressionRate_iff F Q hs.le, e]
    exact hc

/-- The entropy form is decay of single words. -/
theorem wordCompressionRate_iff_mixedWordDecay : WordCompressionRate ↔ MixedWordDecay :=
  wordCompressionRate_iff_lossContraction.trans wordLossContraction_iff_mixedWordDecay

/-- **The terminal from a rate of compression of the loss of single words.** -/
theorem jointExistenceWithGap_of_compressionRate (h : WordCompressionRate) : JointExistenceWithGap :=
  jointExistenceWithGap_of_lossContraction (wordCompressionRate_iff_lossContraction.mp h)

end YangMills
