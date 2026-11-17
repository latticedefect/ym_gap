import YMGap.LossContraction

/-!
# The open statement read off a dyadic drop of one word (2026-11-17)

## Where this comes from

`WordLossContraction` (`YMGap/LossContraction.lean`, the one `sorry`, `YMGap/Challenge.lean`) asks, for every word
`W` and with `C(t) = S(θW · τ_t W)` and `D_k = Re C(ks) − Re C((k+1)s)`, the step-by-step inequality
`D_{m+1} ≤ κ D_m` at arbitrarily late `m`. That is a statement about a *ratio of two consecutive losses*: a local
effective mass, which is the quantity a lattice fit measures worst (the late ratios are the noisy ones, and by
`contract_of_later` the late ones are the hard ones).

The brief's hints 1 and 2: how little needs to be assumed of one word, at how few times? Log-convexity of the loss
(`loss_sq_le`, the perfect square) answers it. A nonnegative, nonincreasing, log-convex sequence whose ratio
exceeds `q` once grows at a ratio above `q` forever after (`lower_of_not_contract`). So an upper bound `K q^m` with
*any* constant, at *arbitrarily sparse* steps, already forces the ratio below `q` at every step
(`contract_of_frequently_le_pow`).

## What is here

* Real sequences. `lower_of_not_contract` (the dichotomy: one failure of the contraction at ratio `q` gives a
  geometric lower bound at some ratio `r > q` from that step on), **`contract_of_frequently_le_pow`**,
  `sub_le_geom_of_contract` (the converse bound on a drop over a window).
* `Hierarchy.MixedLossRate star s q`: for each word there is a constant `K` with `D_m ≤ K q^m` for arbitrarily
  large `m`. The constant depends on the word; only `q` is uniform. `mixedLossContraction_of_lossRate`,
  `WordLossRate`, **`wordLossRate_iff_lossContraction`**.
* `Hierarchy.MixedDyadicDrop star t₀ Δ`: for each word there is a constant `K` with
  `Re C(2^k t₀) − Re C(2^{k+1} t₀) ≤ K e^{−Δ 2^k t₀}` for arbitrarily large `k`. Two values of one correlation, at
  times `t` and `2t`, along a sparse sequence of times `t = 2^k t₀`; no step ratio, no limit subtracted, no
  constant shared between words, any finite or infinite set of the dyadic times may be skipped.
  `mixedLossRate_of_dyadicDrop`, `mixedDyadicDrop_of_lossContraction`, `WordDyadicDrop`,
  **`wordLossContraction_of_dyadicDrop`**, **`wordDyadicDrop_iff_lossContraction`**,
  **`jointExistenceWithGap_of_dyadicDrop`** (a door).

## What is open

`WordDyadicDrop` itself. It is **equivalent** to `WordLossContraction` (both directions are proved here), so the
`sorry` of `YMGap/Challenge.lean` is not reduced in strength. What changes is the form: a single-word, two-time,
arbitrary-amplitude asymptotic bound, the form in which a correlator fit `C(t) − C(2t) ≲ A e^{−m t}` reports a
mass, against the uniform step-ratio form. A polynomial prefactor `K (1+t)^p e^{−Δ t}` is covered by taking a
smaller `Δ`. The uniformity in the word of the rate `Δ` is kept and cannot be dropped: per-word rates do not give a
gap (spectral supports of single vectors can reach down to zero along a sequence of words).

## What this is not

* Not weaker in truth value than `WordLossContraction`: equivalent. It is weaker in form (fewer, sparser,
  coarser data per word).
* Not a finite certificate. No condition on finitely many words at finitely many times implies the gap; every
  statement here quantifies over all words and over arbitrarily late times.
* Not a lattice statement: it is on the limit correlations of the mixed state, like `WordLossContraction`.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills

open YM YM.Spec YM.OPE YM.OPE.Orbits YM.Boundary
open Function Set MeasureTheory Filter
open scoped Topology NNReal InnerProductSpace

/-! ### Real sequences: one failure of the contraction is a failure forever -/

/-- **The dichotomy.** For a nonnegative, nonincreasing, logarithmically convex sequence, if the contraction at
ratio `q ≥ 0` fails at step `j`, then `D j > 0` and there is a ratio `r > q` with `r^n D_j ≤ D_{j+n}` for every
`n`. -/
lemma lower_of_not_contract {D : ℕ → ℝ} (h0 : ∀ k, 0 ≤ D k) (hmono : ∀ k, D (k + 1) ≤ D k)
    (hsq : ∀ k, D (k + 1) ^ 2 ≤ D k * D (k + 2)) {q : ℝ} (hq : 0 ≤ q) {j : ℕ}
    (hlt : q * D j < D (j + 1)) :
    0 < D j ∧ ∃ r : ℝ, q < r ∧ ∀ n : ℕ, r ^ n * D j ≤ D (j + n) := by
  have hDj : 0 < D j := by
    rcases (h0 j).eq_or_lt with h | h
    · exfalso
      have h1 := hmono j
      rw [← h] at h1 hlt
      linarith
    · exact h
  refine ⟨hDj, ?_⟩
  have hr : q < D (j + 1) / D j := by rw [lt_div_iff₀ hDj]; exact hlt
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = (q + D (j + 1) / D j) / 2 := ⟨_, rfl⟩
  have hqκ : q < κ := by rw [hκ]; linarith
  have hκr : κ < D (j + 1) / D j := by rw [hκ]; linarith
  have hκD : κ * D j < D (j + 1) := (lt_div_iff₀ hDj).mp hκr
  have hκ0 : 0 ≤ κ := hq.trans hqκ.le
  have hgrow : ∀ n : ℕ, κ * D (j + n) ≤ D (j + n + 1) := by
    intro n
    by_contra hc
    push Not at hc
    have := contract_of_later h0 hsq hκ0 n j hc.le
    linarith
  refine ⟨κ, hqκ, fun n => ?_⟩
  induction n with
  | zero => simp
  | succ n ih =>
    calc κ ^ (n + 1) * D j = κ * (κ ^ n * D j) := by ring
      _ ≤ κ * D (j + n) := mul_le_mul_of_nonneg_left ih hκ0
      _ ≤ D (j + n + 1) := hgrow n
      _ = D (j + (n + 1)) := rfl

/-- **An upper bound `K q^m` at arbitrarily sparse steps, with any constant, is the contraction at every step.**
For a nonnegative, nonincreasing, logarithmically convex sequence. -/
lemma contract_of_frequently_le_pow {D : ℕ → ℝ} (h0 : ∀ k, 0 ≤ D k) (hmono : ∀ k, D (k + 1) ≤ D k)
    (hsq : ∀ k, D (k + 1) ^ 2 ≤ D k * D (k + 2)) {q K : ℝ} (hq : 0 < q)
    (hf : ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ D m ≤ K * q ^ m) (j : ℕ) : D (j + 1) ≤ q * D j := by
  by_contra hc
  push Not at hc
  obtain ⟨hDj, r, hqr, hlow⟩ := lower_of_not_contract h0 hmono hsq hq.le hc
  have hρ : 1 < r / q := (one_lt_div hq).mpr hqr
  have hT := tendsto_pow_atTop_atTop_of_one_lt hρ
  obtain ⟨N', hN'⟩ := eventually_atTop.mp (hT.eventually_gt_atTop (K * q ^ j / D j))
  obtain ⟨m, hm, hle⟩ := hf (j + N')
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (le_trans (Nat.le_add_right j N') hm)
  have hn : N' ≤ n := by omega
  have hbig := hN' n hn
  rw [div_lt_iff₀ hDj] at hbig
  have hqn : 0 < q ^ n := pow_pos hq n
  have h1 : K * q ^ j * q ^ n < (r / q) ^ n * D j * q ^ n := mul_lt_mul_of_pos_right hbig hqn
  have e : (r / q) ^ n * D j * q ^ n = r ^ n * D j := by
    rw [div_pow]
    field_simp
  have e2 : q ^ (j + n) = q ^ j * q ^ n := pow_add q j n
  have h2 := hlow n
  rw [e2] at hle
  linarith

/-- A drop over a window, under the contraction at every step: `f m − f (m + L) ≤ D_0/(1 − κ) · κ^m`, where
`D_j = f j − f (j+1)`. -/
lemma sub_le_geom_of_contract {f : ℕ → ℝ} {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ < 1)
    (h0 : ∀ j, 0 ≤ f j - f (j + 1))
    (hc : ∀ j, f (j + 1) - f (j + 2) ≤ κ * (f j - f (j + 1))) (m L : ℕ) :
    f m - f (m + L) ≤ (f 0 - f 1) / (1 - κ) * κ ^ m := by
  have h1κ : 0 < 1 - κ := by linarith
  have hgeo : ∀ j, f j - f (j + 1) ≤ κ ^ j * (f 0 - f 1) :=
    le_pow_mul_of_contract (D := fun j => f j - f (j + 1)) hκ0 hc
  have hsum : ∀ L : ℕ, f m - f (m + L) ≤ (f 0 - f 1) / (1 - κ) * κ ^ m * (1 - κ ^ L) := by
    intro L
    induction L with
    | zero => simp
    | succ L ih =>
      have h3 := hgeo (m + L)
      have h4 : (f 0 - f 1) / (1 - κ) * κ ^ m * (1 - κ ^ L) + κ ^ (m + L) * (f 0 - f 1)
          = (f 0 - f 1) / (1 - κ) * κ ^ m * (1 - κ ^ (L + 1)) := by
        field_simp
        ring
      have e : m + (L + 1) = m + L + 1 := rfl
      rw [e]
      linarith
  have hB : 0 ≤ (f 0 - f 1) / (1 - κ) * κ ^ m :=
    mul_nonneg (div_nonneg (h0 0) h1κ.le) (pow_nonneg hκ0 m)
  calc f m - f (m + L) ≤ (f 0 - f 1) / (1 - κ) * κ ^ m * (1 - κ ^ L) := hsum L
    _ ≤ (f 0 - f 1) / (1 - κ) * κ ^ m :=
      mul_le_of_le_one_right hB (by linarith [pow_nonneg hκ0 L])

/-! ### The statements on the public correlations -/

namespace Hierarchy

variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)

/-- **A rate for the loss of each word, with a constant of its own.** For every word at strictly increasing
positive times there is `K` with `D_m ≤ K q^m` for arbitrarily large `m`. -/
def MixedLossRate (star : T.Tag → T.Tag) (s q : ℝ) : Prop :=
  ∀ (n : ℕ) (a : Fin n → T.Tag) (x : Fin n → Spacetime), FutureOrdered x →
    ∃ K : ℝ, ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ T.wordLoss star s a x m ≤ K * q ^ m

/-- **A dyadic drop of each word.** For every word at strictly increasing positive times there is `K` with
`Re C(2^k t₀) − Re C(2^{k+1} t₀) ≤ K e^{−Δ 2^k t₀}` for arbitrarily large `k`, where `C(t) = S(θW · τ_t W)`. -/
def MixedDyadicDrop (star : T.Tag → T.Tag) (t₀ Δ : ℝ) : Prop :=
  ∀ (n : ℕ) (a : Fin n → T.Tag) (x : Fin n → Spacetime), FutureOrdered x →
    ∃ K : ℝ, ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧
      (T.wordPair star a x (2 ^ k * t₀)).re - (T.wordPair star a x (2 ^ (k + 1) * t₀)).re
        ≤ K * Real.exp (-Δ * (2 ^ k * t₀))

end Hierarchy

section main

variable {g : GaugeGroup} {C : Family g.core} {p : Extraction.Order} {S : Table C.book}
variable (F : Final C p S) (Q : Reader F.sector.derivatives F.sector.turns F.room.kernel.spin)

/-- The real part of the pair of a word on the multiples of the step. -/
def pairRe {n : ℕ} (s : ℝ) (a : Fin n → S.Tag) (x : Fin n → Spacetime) (j : ℕ) : ℝ :=
  ((hierarchy F Q).wordPair starTag a x ((j : ℝ) * s)).re

lemma wordLoss_eq_pairRe {n : ℕ} (s : ℝ) (a : Fin n → S.Tag) (x : Fin n → Spacetime) (j : ℕ) :
    (hierarchy F Q).wordLoss starTag s a x j = pairRe F Q s a x j - pairRe F Q s a x (j + 1) := by
  unfold Hierarchy.wordLoss pairRe
  push_cast
  rfl

lemma pairRe_antitone {s : ℝ} (hs : 0 ≤ s) {n : ℕ} (a : Fin n → S.Tag) (x : Fin n → Spacetime)
    (hx : Hierarchy.FutureOrdered x) : Antitone (pairRe F Q s a x) := by
  refine antitone_nat_of_succ_le fun j => ?_
  have h := wordLoss_nonneg F Q hs a x hx j
  rw [wordLoss_eq_pairRe] at h
  linarith

/-- **A rate with a word-dependent constant is the contraction of the loss.** -/
theorem mixedLossContraction_of_lossRate {s q : ℝ} (hs : 0 ≤ s) (hq : 0 < q)
    (h : (hierarchy F Q).MixedLossRate starTag s q) :
    (hierarchy F Q).MixedLossContraction starTag s q := by
  intro n a x hx N
  obtain ⟨K, hK⟩ := h n a x hx
  exact ⟨N, le_rfl, contract_of_frequently_le_pow (wordLoss_nonneg F Q hs a x hx)
    (wordLoss_succ_le F Q hs a x hx) (wordLoss_sq_le F Q hs a x hx) hq hK N⟩

/-- The contraction of the loss gives the rate, with `K = D_0`. -/
theorem mixedLossRate_of_lossContraction {s q : ℝ} (hs : 0 ≤ s) (hq : 0 ≤ q)
    (h : (hierarchy F Q).MixedLossContraction starTag s q) :
    (hierarchy F Q).MixedLossRate starTag s q := by
  intro n a x hx
  have hc := contract_of_frequently (wordLoss_nonneg F Q hs a x hx) (wordLoss_sq_le F Q hs a x hx) hq
    (h n a x hx)
  refine ⟨(hierarchy F Q).wordLoss starTag s a x 0, fun N => ⟨N, le_rfl, ?_⟩⟩
  rw [mul_comm]
  exact le_pow_mul_of_contract hq hc N

lemma exp_dyadic (Δ t₀ : ℝ) (k : ℕ) :
    Real.exp (-Δ * (2 ^ k * t₀)) = Real.exp (-Δ * t₀) ^ (2 ^ k) := by
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- **A dyadic drop gives the rate**: the loss at step `2^k` is at most the drop from `2^k t₀` to `2^{k+1} t₀`. -/
theorem mixedLossRate_of_dyadicDrop {t₀ Δ : ℝ} (ht₀ : 0 ≤ t₀)
    (h : (hierarchy F Q).MixedDyadicDrop starTag t₀ Δ) :
    (hierarchy F Q).MixedLossRate starTag t₀ (Real.exp (-Δ * t₀)) := by
  intro n a x hx
  obtain ⟨K, hK⟩ := h n a x hx
  refine ⟨K, fun N => ?_⟩
  obtain ⟨k, hk, hdrop⟩ := hK N
  refine ⟨2 ^ k, hk.trans (Nat.lt_two_pow_self).le, ?_⟩
  have hanti := pairRe_antitone F Q ht₀ a x hx
  have hle : pairRe F Q t₀ a x (2 ^ (k + 1)) ≤ pairRe F Q t₀ a x (2 ^ k + 1) :=
    hanti (by rw [pow_succ]; have := Nat.one_le_two_pow (n := k); omega)
  have e1 : pairRe F Q t₀ a x (2 ^ k) = ((hierarchy F Q).wordPair starTag a x (2 ^ k * t₀)).re := by
    unfold pairRe
    push_cast
    rfl
  have e2 : pairRe F Q t₀ a x (2 ^ (k + 1))
      = ((hierarchy F Q).wordPair starTag a x (2 ^ (k + 1) * t₀)).re := by
    unfold pairRe
    push_cast
    rfl
  rw [wordLoss_eq_pairRe, ← exp_dyadic]
  linarith

/-- The contraction of the loss gives a dyadic drop, at the rate `−log κ / s`. -/
theorem mixedDyadicDrop_of_lossContraction {s κ : ℝ} (hs : 0 < s) (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (h : (hierarchy F Q).MixedLossContraction starTag s κ) :
    (hierarchy F Q).MixedDyadicDrop starTag s (-Real.log κ / s) := by
  intro n a x hx
  have hc := contract_of_frequently (wordLoss_nonneg F Q hs.le a x hx) (wordLoss_sq_le F Q hs.le a x hx)
    hκ0.le (h n a x hx)
  have h0 : ∀ j, 0 ≤ pairRe F Q s a x j - pairRe F Q s a x (j + 1) := fun j => by
    rw [← wordLoss_eq_pairRe]; exact wordLoss_nonneg F Q hs.le a x hx j
  have hc' : ∀ j, pairRe F Q s a x (j + 1) - pairRe F Q s a x (j + 2)
      ≤ κ * (pairRe F Q s a x j - pairRe F Q s a x (j + 1)) := fun j => by
    rw [← wordLoss_eq_pairRe, ← wordLoss_eq_pairRe]; exact hc j
  refine ⟨(pairRe F Q s a x 0 - pairRe F Q s a x 1) / (1 - κ), fun N => ⟨N, le_rfl, ?_⟩⟩
  have hb := sub_le_geom_of_contract hκ0.le hκ1 h0 hc' (2 ^ N) (2 ^ N)
  have e1 : pairRe F Q s a x (2 ^ N) = ((hierarchy F Q).wordPair starTag a x (2 ^ N * s)).re := by
    unfold pairRe
    push_cast
    rfl
  have e2 : pairRe F Q s a x (2 ^ N + 2 ^ N)
      = ((hierarchy F Q).wordPair starTag a x (2 ^ (N + 1) * s)).re := by
    unfold pairRe
    push_cast
    ring_nf
  have e3 : Real.exp (-(-Real.log κ / s) * (2 ^ N * s)) = κ ^ (2 ^ N) := by
    rw [exp_dyadic]
    have e4 : -(-Real.log κ / s) * s = Real.log κ := by field_simp
    rw [e4, Real.exp_log hκ0]
  rw [e3, ← e1, ← e2]
  exact hb

end main

/-- **A rate for the loss of single words, with word-dependent constants.** -/
def WordLossRate : Prop :=
  ∀ (g : GaugeGroup), g.IsSimple → ∀ (C : YM.Family g.core) (o : Extraction.Order) (S : Table C.book)
    (F : Final C o S) (Q : Reader F.sector.derivatives F.sector.turns F.room.kernel.spin),
    ∃ s q : ℝ, 0 < s ∧ 0 < q ∧ q < 1 ∧ (hierarchy F Q).MixedLossRate starTag s q

theorem wordLossRate_iff_lossContraction : WordLossRate ↔ WordLossContraction := by
  constructor
  · intro h g hg C o S F Q
    obtain ⟨s, q, hs, hq0, hq1, hr⟩ := h g hg C o S F Q
    exact ⟨s, q, hs, hq0, hq1, mixedLossContraction_of_lossRate F Q hs.le hq0 hr⟩
  · intro h g hg C o S F Q
    obtain ⟨s, κ, hs, hκ0, hκ1, hc⟩ := h g hg C o S F Q
    exact ⟨s, κ, hs, hκ0, hκ1, mixedLossRate_of_lossContraction F Q hs.le hκ0.le hc⟩

/-- **The dyadic drop of single words (an equivalent form of the open statement).** For every family carrying the
data of the submission's construction there are `t₀ > 0` and `Δ > 0` such that, for each word `W` at strictly
increasing positive times, with `C(t) = S(θW · τ_t W)`, there is `K` (depending on `W`) with
`Re C(2^k t₀) − Re C(2^{k+1} t₀) ≤ K e^{−Δ 2^k t₀}` for arbitrarily large `k`. -/
def WordDyadicDrop : Prop :=
  ∀ (g : GaugeGroup), g.IsSimple → ∀ (C : YM.Family g.core) (o : Extraction.Order) (S : Table C.book)
    (F : Final C o S) (Q : Reader F.sector.derivatives F.sector.turns F.room.kernel.spin),
    ∃ t₀ Δ : ℝ, 0 < t₀ ∧ 0 < Δ ∧ (hierarchy F Q).MixedDyadicDrop starTag t₀ Δ

/-- **The dyadic drop gives the contraction of the loss**, at the step `t₀` and the ratio `e^{−Δ t₀}`. -/
theorem wordLossContraction_of_dyadicDrop (h : WordDyadicDrop) : WordLossContraction := by
  intro g hg C o S F Q
  obtain ⟨t₀, Δ, ht₀, hΔ, hd⟩ := h g hg C o S F Q
  have hq1 : Real.exp (-Δ * t₀) < 1 := by
    have h0 := Real.exp_lt_exp.mpr (show -Δ * t₀ < 0 by nlinarith)
    rwa [Real.exp_zero] at h0
  exact ⟨t₀, Real.exp (-Δ * t₀), ht₀, Real.exp_pos _, hq1,
    mixedLossContraction_of_lossRate F Q ht₀.le (Real.exp_pos _) (mixedLossRate_of_dyadicDrop F Q ht₀.le hd)⟩

theorem wordDyadicDrop_of_lossContraction (h : WordLossContraction) : WordDyadicDrop := by
  intro g hg C o S F Q
  obtain ⟨s, κ, hs, hκ0, hκ1, hc⟩ := h g hg C o S F Q
  exact ⟨s, -Real.log κ / s, hs, div_pos (neg_pos.mpr (Real.log_neg hκ0 hκ1)) hs,
    mixedDyadicDrop_of_lossContraction F Q hs hκ0 hκ1 hc⟩

/-- **The two forms are the same statement.** -/
theorem wordDyadicDrop_iff_lossContraction : WordDyadicDrop ↔ WordLossContraction :=
  ⟨wordLossContraction_of_dyadicDrop, wordDyadicDrop_of_lossContraction⟩

/-- **The terminal from the dyadic drop of single words.** -/
theorem jointExistenceWithGap_of_dyadicDrop (h : WordDyadicDrop) : JointExistenceWithGap :=
  jointExistenceWithGap_of_lossContraction (wordLossContraction_of_dyadicDrop h)

end YangMills

#print axioms YangMills.contract_of_frequently_le_pow
#print axioms YangMills.wordLossRate_iff_lossContraction
#print axioms YangMills.wordDyadicDrop_iff_lossContraction
#print axioms YangMills.jointExistenceWithGap_of_dyadicDrop
