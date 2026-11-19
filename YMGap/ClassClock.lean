import YMGap.ClassHolonomy
import YMGap.ReferenceCoupling

/-!
# The half-step on two clocks: time and blocking (2026-11-17)

Tom: "Yes, draft it"; "try both"; and, on whether the half-step is a time step or a blocking step, "blocking is on
the way to the proof are they the same thing consider complex time".

## Where this comes from

The classes cluster proves a contraction of the half-step with a holonomy (`ClassHolonomy.holonomyStep_contracts`):
every continuous mean-zero observable of the class and its holonomy has its square norm multiplied by at most
`ρ = max (4q/(q+1)²) (1 − e^{−2β}/linkZ β)²`. The record reads the half-step two ways: as a blocking step (plan
Γ11, "the prime is a blocking scale") and as a time step (`ClassHolonomy`, time step `E_s = M²`). In complex time
the two are one object. A half-step `α` of norm `q` is a scaling by `√q` and a rotation; `log α = log √q + (angle)`
is a step of complex time whose real part is the logarithm of the scale and whose imaginary part turns a phase
(the Ramanujan bound is that the eigenvalues of the half-step are `√q` times a phase pair). `ComplexTime.lean` has
the same shape for the mass gap: the bound does not depend on `Im τ`; the real part contracts. The difference is
the clock the real part is measured on: Euclidean time `t`, or the logarithm of the scale.

## What is here

* **The core (proved).** `rate`, `continuous_iterate`, `wmean_iterate`, **`sqNorm_iterate_le`** (`t` half-steps
  contract a mean-zero observable by `ρᵗ`), **`pair_iterate_sq_le`** (`⟨f, Sᵗ h⟩² ≤ ‖f‖² · ρᵗ ‖h‖²` for `h` of
  mean zero; `abs_pair_iterate_le` is its form as a decay), `decay_of_clock` (the same with a clock `J` that grows
  linearly in the distance), and
  **`power_of_log_clock`**: on a logarithmic clock, `J(r) ≥ log r / log b − 1`, the contraction is only a power
  of the distance, `exp(−Δ J) ≤ e^{Δ} r^{−Δ/log b}`: a scaling dimension, not a mass gap.
* **Reading A, the half-step is the time step.** `ClassTimeModel A F`, for a half-step family `F`: a coupling `β`
  and an encoding of the bounded local observables of the level-`0` field such that the truncated two-point
  function of the reference-level law at time distance `t` is `⟨E Φ, Sᵗ E₀ Ψ⟩` (`E₀ Ψ` of mean zero), with sizes
  `θ^{2|X|}`. **`referenceClusters_of_classTime`**: with the bound for `F` and `κ < 1` it gives `ReferenceClusters`
  at `Δ = −½ log max(ρ, ½)`. `ClassTimeInput` (for every family with `Makes` and reference coupling above
  `6.5·10⁵`, some half-step family with the bound and `κ < 1`, and a model on it), **
  `referenceGapAbove_of_classTime`**, door **`jointExistenceWithGap_of_classTime`** (with `ProjectedInputRef` and
  `ConditionalInput`).
* **Reading B, the half-step is the blocking step.** `ClassBlockModel C F`: a clock `J` with `J(r) ≥ c r − c₀`,
  such that the projected and the conditional terms of the descent of two groups of insertions at distance `r` are
  at most `K |⟨f, S^{J(r)} h⟩|` for observables of bounded size. **`projectedDecay_of_classBlock`**,
  **`conditionalDecay_of_classBlock`**, `ClassBlockInput`, door **`jointExistenceWithGap_of_classBlock`** (no other
  input: the descent gives uniform clustering, `clustersUniformly_of_descent`).
* The family is a parameter of both models, so a door can fix it: `Level23.lean` fixes it at level 23, where the
  bound is proved and the classes are the supersingular curves mod 23.

## How the two readings compare

They are the same contraction. A takes one half-step per unit of Euclidean time; B takes `J(r)` half-steps between
insertions at distance `r`. With a linear clock B is A. A blocking step changes the scale by a fixed factor, so the
natural clock of blocking is logarithmic, and on it the contraction gives `r^{−Δ/log b}` (`power_of_log_clock`),
which is not `ProjectedDecay`. So B reaches the terminal only if the number of half-steps between two insertions
grows linearly with their distance: if blocking acts as a step of Euclidean time, which is the identification in
complex time asked about.

## What is open, and why each model may be empty

* **One class.** Their level-`0` lattice is a `ℤ⁴` torus, which has one class, and on one class the bound is empty
  (`oneClass_ramanujan`). On their construction a model of either reading needs a map of their theory
  onto a family of several classes (the three at level 23, `Level23.lean`, or the fifteen at level 167); nothing in
  the construction gives one.
* **No spatial coupling.** The proved contraction is for the kinetic step alone (`ClassHolonomy`: "There is no
  plaquette"). The field `time` of A, or `proj`/`cond` of B, with their action is the whole difficulty.
* **The rate within a class** is the Doeblin floor `1 − e^{−2β}/linkZ β`: at `β > 6.5·10⁵` positive but about
  `1 − 10^{−564000}`. The letter, `1 − O(1/β)`, is the sharp one (`RepLetter.lean`).
* **The clock** (B): linear in the distance, as above.
No `sorry` in this file: the models are hypotheses of the doors, named here.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.ClassClock

open MeasureTheory Filter
open YangMills.ClassHolonomy YangMills.LatticeLetter

/-! ### The core: iterated half-steps -/

section core

variable (G : YM.Gauge) {ι : Type*} [Fintype ι] (F : HalfStepFamily ι)

/-- The rate of the half-step with a holonomy: `max (4q/(q+1)²) (1 − e^{−2β}/linkZ β)²`. -/
def rate (β : ℝ) : ℝ := max F.kappa ((1 - Real.exp (-(2 * β)) / linkZ G β) ^ 2)

lemma continuous_iterate (β : ℝ) {f : ι → G.El → ℝ} (hf : ∀ j, Continuous (f j)) (t : ℕ) :
    ∀ j, Continuous ((holonomyStep G F β)^[t] f j) := by
  induction t with
  | zero => exact hf
  | succ t ih =>
    intro i
    rw [Function.iterate_succ_apply']
    exact continuous_holonomyStep G F β ih i

lemma wmean_iterate {β : ℝ} (hβ : 0 ≤ β) {f : ι → G.El → ℝ} (hf : ∀ j, Continuous (f j)) (t : ℕ) :
    wmean G F ((holonomyStep G F β)^[t] f) = wmean G F f := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', wmean_holonomyStep G F hβ (continuous_iterate G F β hf t), ih]

/-- **`t` half-steps contract a mean-zero observable by `ρᵗ`.** -/
theorem sqNorm_iterate_le {β : ℝ} (hβ : 0 ≤ β) (hR : F.Ramanujan) {f : ι → G.El → ℝ}
    (hf : ∀ j, Continuous (f j)) (h0 : wmean G F f = 0) (t : ℕ) :
    sqNorm G F ((holonomyStep G F β)^[t] f) ≤ rate G F β ^ t * sqNorm G F f := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    have hc := continuous_iterate G F β hf t
    have hm : ∑ j, F.mass j * classMean G ((holonomyStep G F β)^[t] f) j = 0 := by
      have := wmean_iterate G F hβ hf t
      unfold wmean at this
      rw [this]
      exact h0
    have hstep := holonomyStep_contracts G F hβ hR hc hm
    have hr0 : 0 ≤ rate G F β := le_trans (by unfold HalfStepFamily.kappa; positivity) (le_max_left _ _)
    calc sqNorm G F (holonomyStep G F β ((holonomyStep G F β)^[t] f))
        ≤ rate G F β * sqNorm G F ((holonomyStep G F β)^[t] f) := hstep
      _ ≤ rate G F β * (rate G F β ^ t * sqNorm G F f) := mul_le_mul_of_nonneg_left ih hr0
      _ = rate G F β ^ (t + 1) * sqNorm G F f := by ring

/-- **The covariance after `t` half-steps**: `⟨f, Sᵗ h⟩² ≤ ‖f‖² · ρᵗ ‖h‖²` for `h` of mean zero. -/
theorem pair_iterate_sq_le {β : ℝ} (hβ : 0 ≤ β) (hR : F.Ramanujan) {f h : ι → G.El → ℝ}
    (hf : ∀ j, Continuous (f j)) (hh : ∀ j, Continuous (h j)) (h0 : wmean G F h = 0) (t : ℕ) :
    pair G F f ((holonomyStep G F β)^[t] h) ^ 2 ≤ sqNorm G F f * (rate G F β ^ t * sqNorm G F h) :=
  (pair_sq_le G F hf (continuous_iterate G F β hh t)).trans
    (mul_le_mul_of_nonneg_left (sqNorm_iterate_le G F hβ hR hh h0 t) (sqNorm_nonneg G F f))

/-- The rate is below one when the family's `κ` is. -/
lemma rate_lt_one' {β : ℝ} (hβ : 0 ≤ β) (hκ : F.kappa < 1) : rate G F β < 1 :=
  rate_lt_one G hβ hκ

/-- The decay constant `Δ₀ = −½ log max(ρ, ½)`, positive when `ρ < 1`. -/
def decayRate (β : ℝ) : ℝ := -Real.log (max (rate G F β) (1 / 2)) / 2

lemma decayRate_pos {β : ℝ} (hβ : 0 ≤ β) (hκ : F.kappa < 1) : 0 < decayRate G F β := by
  have h1 : max (rate G F β) (1 / 2) < 1 := max_lt (rate_lt_one' G F hβ hκ) (by norm_num)
  have h0 : 0 < max (rate G F β) (1 / 2) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have := Real.log_neg h0 h1
  unfold decayRate
  linarith

/-- `ρᵗ ≤ exp(−2 Δ₀ t)`. -/
lemma rate_pow_le_exp {β : ℝ} (t : ℕ) :
    rate G F β ^ t ≤ Real.exp (-decayRate G F β * t) ^ 2 := by
  have h0 : 0 < max (rate G F β) (1 / 2) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hr0 : 0 ≤ rate G F β := le_trans (by unfold HalfStepFamily.kappa; positivity) (le_max_left _ _)
  have e : Real.exp (-decayRate G F β * t) ^ 2 = max (rate G F β) (1 / 2) ^ t := by
    rw [← Real.exp_nat_mul, ← Real.exp_log h0, ← Real.exp_nat_mul]
    congr 1
    unfold decayRate
    ring
  rw [e]
  exact pow_le_pow_left₀ hr0 (le_max_left _ _) t

/-- **The covariance after `t` half-steps, as a decay**: `|⟨f, Sᵗ h⟩| ≤ a b exp(−Δ₀ t)` when `‖f‖² ≤ a²`,
`‖h‖² ≤ b²`. -/
theorem abs_pair_iterate_le {β : ℝ} (hβ : 0 ≤ β) (hR : F.Ramanujan) {f h : ι → G.El → ℝ}
    (hf : ∀ j, Continuous (f j)) (hh : ∀ j, Continuous (h j)) (h0 : wmean G F h = 0) (t : ℕ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hfa : sqNorm G F f ≤ a ^ 2) (hhb : sqNorm G F h ≤ b ^ 2) :
    |pair G F f ((holonomyStep G F β)^[t] h)| ≤ a * b * Real.exp (-decayRate G F β * t) := by
  have hsq := pair_iterate_sq_le G F hβ hR hf hh h0 t
  have hr0 : 0 ≤ rate G F β := le_trans (by unfold HalfStepFamily.kappa; positivity) (le_max_left _ _)
  have hB : 0 ≤ a * b * Real.exp (-decayRate G F β * t) :=
    mul_nonneg (mul_nonneg ha hb) (Real.exp_pos _).le
  have hc0 : 0 ≤ rate G F β ^ t * sqNorm G F h := mul_nonneg (pow_nonneg hr0 t) (sqNorm_nonneg G F h)
  have key : pair G F f ((holonomyStep G F β)^[t] h) ^ 2 ≤ (a * b * Real.exp (-decayRate G F β * t)) ^ 2 := by
    calc pair G F f ((holonomyStep G F β)^[t] h) ^ 2
        ≤ sqNorm G F f * (rate G F β ^ t * sqNorm G F h) := hsq
      _ ≤ a ^ 2 * (rate G F β ^ t * sqNorm G F h) := mul_le_mul_of_nonneg_right hfa hc0
      _ ≤ a ^ 2 * (Real.exp (-decayRate G F β * t) ^ 2 * b ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (rate_pow_le_exp G F t) hhb (sqNorm_nonneg G F h)
            (sq_nonneg _)) (sq_nonneg a)
      _ = (a * b * Real.exp (-decayRate G F β * t)) ^ 2 := by ring
  have hk2 : |pair G F f ((holonomyStep G F β)^[t] h)| ^ 2 ≤ (a * b * Real.exp (-decayRate G F β * t)) ^ 2 := by
    rw [sq_abs]; exact key
  exact (sq_le_sq₀ (abs_nonneg _) hB).mp hk2

end core

/-! ### The clocks -/

/-- **A linear clock gives exponential decay in the distance**: `J ≥ c r − c₀` gives
`exp(−Δ₀ J) ≤ e^{Δ₀ c₀} exp(−Δ₀ c r)`. -/
lemma decay_of_clock {Δ₀ c c₀ r : ℝ} (hΔ : 0 ≤ Δ₀) {J : ℕ} (hJ : c * r - c₀ ≤ J) :
    Real.exp (-Δ₀ * J) ≤ Real.exp (Δ₀ * c₀) * Real.exp (-(Δ₀ * c) * r) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_left hJ hΔ]

/-- **A logarithmic clock gives only a power of the distance.** If `J ≥ log r / log b − 1` (one half-step per factor
`b` of scale), then `exp(−Δ₀ J) ≤ e^{Δ₀} r^{−Δ₀/log b}`: a scaling dimension `Δ₀/log b`, not a mass gap. This is the
blocking clock, the real part of complex time measured as the logarithm of the scale. -/
lemma power_of_log_clock {Δ₀ b r : ℝ} (hΔ : 0 ≤ Δ₀) (hb : 1 < b) (hr : 0 < r) {J : ℕ}
    (hJ : Real.log r / Real.log b - 1 ≤ J) :
    Real.exp (-Δ₀ * J) ≤ Real.exp Δ₀ * r ^ (-(Δ₀ / Real.log b)) := by
  have hlb : 0 < Real.log b := Real.log_pos hb
  rw [Real.rpow_def_of_pos hr, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h1 : Real.log r * -(Δ₀ / Real.log b) = -Δ₀ * (Real.log r / Real.log b) := by
    field_simp
  rw [h1]
  nlinarith [mul_le_mul_of_nonneg_left hJ hΔ]

/-! ### Reading A: the half-step is the time step -/

section readingA

open YM.RG YM.RG.History YM.Wilson YM.Lattice

/-- **A class model of the reference-level theory on the half-step family `F`, the half-step read as the time step
(open).** A coupling `β ≥ 0`, and two encodings of the bounded local observables of the level-`0` field into
observables of the class and its holonomy (`E₀` of mean zero), of size `θ^{2|X|}` for an observable local on `X`,
such that the truncated two-point function of the reference-level law at time distance `t` is `⟨E Φ, Sᵗ E₀ Ψ⟩`,
`S` the half-step with a holonomy at `β`. -/
structure ClassTimeModel {G : YM.Gauge} (A : History G) {ι : Type} [Fintype ι] (F : HalfStepFamily ι) where
  β : ℝ
  hβ : 0 ≤ β
  θ : ℝ
  hθ : 0 ≤ θ
  enc : ∀ (_N p : ℕ), (Config G (A.S.side 0 p) → ℝ) → ι → G.El → ℝ
  cen : ∀ (_N p : ℕ), (Config G (A.S.side 0 p) → ℝ) → ι → G.El → ℝ
  enc_cont : ∀ N p Φ j, Continuous (enc N p Φ j)
  cen_cont : ∀ N p Φ j, Continuous (cen N p Φ j)
  cen_mean : ∀ N p Φ, wmean G F (cen N p Φ) = 0
  enc_size : ∀ (N p : ℕ) (X : Finset (Site (A.S.side 0 p))) (Φ : Config G (A.S.side 0 p) → ℝ),
    Measurable Φ → (∀ V, |Φ V| ≤ 1) → LocalOn (X : Set (Site (A.S.side 0 p))) Φ →
      sqNorm G F (enc N p Φ) ≤ (θ ^ X.card) ^ 2
  cen_size : ∀ (N p : ℕ) (X : Finset (Site (A.S.side 0 p))) (Φ : Config G (A.S.side 0 p) → ℝ),
    Measurable Φ → (∀ V, |Φ V| ≤ 1) → LocalOn (X : Set (Site (A.S.side 0 p))) Φ →
      sqNorm G F (cen N p Φ) ≤ (θ ^ X.card) ^ 2
  time : ∀ (N p : ℕ) (X Y : Finset (Site (A.S.side 0 p))) (t : ℕ) (Φ Ψ : Config G (A.S.side 0 p) → ℝ),
    Measurable Φ → Measurable Ψ → (∀ V, |Φ V| ≤ 1) → (∀ V, |Ψ V| ≤ 1) →
    LocalOn (X : Set (Site (A.S.side 0 p))) Φ → LocalOn (Y : Set (Site (A.S.side 0 p))) Ψ →
    TimeApart X Y t →
    ∫ V, Φ V * Ψ V ∂A.levelLaw N p 0 - (∫ V, Φ V ∂A.levelLaw N p 0) * ∫ V, Ψ V ∂A.levelLaw N p 0
      = pair G F (enc N p Φ) ((holonomyStep G F β)^[t] (cen N p Ψ))

/-- **Reading A gives clustering of the reference-level theory**, at `Δ₀ = −½ log max(ρ, ½)`, with `K = 1`, for a
family with the bound and `κ < 1`. -/
theorem referenceClusters_of_classTime {G : YM.Gauge} {A : History G} {ι : Type} [Fintype ι]
    {F : HalfStepFamily ι} (M : ClassTimeModel A F) (hR : F.Ramanujan) (hκ : F.kappa < 1) :
    ∃ Δ : ℝ, 0 < Δ ∧ A.ReferenceClusters Δ := by
  refine ⟨decayRate G F M.β, decayRate_pos G F M.hβ hκ, 1, M.θ, ?_⟩
  intro N p X Y t Φ Ψ h1 h2 h3 h4 h5 h6 h7
  rw [M.time N p X Y t Φ Ψ h1 h2 h3 h4 h5 h6 h7]
  have key := abs_pair_iterate_le G F M.hβ hR (M.enc_cont N p Φ) (M.cen_cont N p Ψ) (M.cen_mean N p Ψ) t
    (pow_nonneg M.hθ _) (pow_nonneg M.hθ _) (M.enc_size N p X Φ h1 h3 h5) (M.cen_size N p Y Ψ h2 h4 h6)
  calc |pair G F (M.enc N p Φ) ((holonomyStep G F M.β)^[t] (M.cen N p Ψ))|
      ≤ M.θ ^ X.card * M.θ ^ Y.card * Real.exp (-decayRate G F M.β * t) := key
    _ = 1 * M.θ ^ (X.card + Y.card) * Real.exp (-decayRate G F M.β * t) := by rw [pow_add]; ring

end readingA

end YangMills.ClassClock

namespace YangMills

open ClassClock

/-- **Reading A for the construction (open).** Every family with their history and reference coupling above
`6.5·10⁵` has, on some half-step family with the bound and `κ < 1`, a class model of its reference-level theory with
the half-step as the time step. -/
def ClassTimeInput : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∀ C : YM.Family g.core, C.Makes →
    (650000 : ℝ) < C.path.levels.clock.bar →
      ∃ (ι : Type) (_ : Fintype ι) (F : HalfStepFamily ι), F.Ramanujan ∧ F.kappa < 1 ∧
        Nonempty (ClassTimeModel C.path F)

/-- **Reading A gives the reference-level gap above `6.5·10⁵`.** -/
theorem referenceGapAbove_of_classTime (h : ClassTimeInput) : ReferenceGapAbove := by
  intro g hg C hm hbar
  obtain ⟨ι, _, F, hR, hκ, ⟨M⟩⟩ := h g hg C hm hbar
  exact referenceClusters_of_classTime M hR hκ

/-- **The terminal from reading A and the two decay statements of the descent.** -/
theorem jointExistenceWithGap_of_classTime (hA : ClassTimeInput) (h1 : ProjectedInputRef)
    (h2 : ConditionalInput) : JointExistenceWithGap :=
  jointExistenceWithGap_of_descentAbove (referenceGapAbove_of_classTime hA) h1 h2

end YangMills

namespace YangMills.ClassClock

open MeasureTheory Filter
open YangMills.ClassHolonomy YangMills.LatticeLetter

/-! ### Reading B: the half-step is the blocking step -/

variable {g : GaugeGroup}

/-- **A class model of the descent on the half-step family `F`, the half-step read as the blocking step (open).** A
coupling `β ≥ 0`, a size `B`, and a clock `J` with `J(r) ≥ c r − c₀`, such that for two groups of insertions at
distance `r` the projected and the conditional terms of the descent are at most `K |⟨f, S^{J(r)} h⟩|` for
observables `f`, `h` (mean zero) of square norm at most `B²`. With the clock linear this is reading A in the
distance; on a logarithmic clock the same contraction gives only a power (`power_of_log_clock`). -/
structure ClassBlockModel (C : YM.Family g.core) {ι : Type} [Fintype ι] (F : HalfStepFamily ι) where
  β : ℝ
  hβ : 0 ≤ β
  B : ℝ
  hB : 0 ≤ B
  J : ℝ → ℕ
  c : ℝ
  c₀ : ℝ
  hc : 0 < c
  clock : ∀ r, c * r - c₀ ≤ J r
  proj : ∀ (n m : ℕ), 0 < n → 0 < m → ∀ (v : Fin n → C.book.Token) (w : Fin m → C.book.Token) (M η : ℝ),
    0 ≤ M → 0 < η →
    ∃ (j : ℕ) (K : ℝ), 0 ≤ K ∧ ∀ᶠ p : ℕ in atTop, ∀ᶠ k : ℕ in atTop,
      ∀ (x : Fin n → YM.Lattice.Site ((wilsonFamily C).period p * (wilsonFamily C).denominator (j + k)))
        (y : Fin m → YM.Lattice.Site ((wilsonFamily C).period p * (wilsonFamily C).denominator (j + k)))
        (o : YM.Lattice.Site ((wilsonFamily C).period p * (wilsonFamily C).denominator (j + k))),
        (wilsonFamily C).Shaped (j + k) p M η 0 x → (wilsonFamily C).Shaped (j + k) p M η o y →
        2 * M + η ≤ ‖(wilsonFamily C).place (j + k) p o‖ →
        ∃ f h : ι → g.core.El → ℝ, (∀ i, Continuous (f i)) ∧ (∀ i, Continuous (h i)) ∧ wmean g.core F h = 0 ∧
          sqNorm g.core F f ≤ B ^ 2 ∧ sqNorm g.core F h ≤ B ^ 2 ∧
          ‖C.path.projectedTerm (j + k) p j k (groupObs C (j + k) p v x) (groupObs C (j + k) p w y)‖
            ≤ K * |pair g.core F f ((holonomyStep g.core F β)^[J ‖(wilsonFamily C).place (j + k) p o‖] h)|
  cond : ∀ (n m : ℕ), 0 < n → 0 < m → ∀ (v : Fin n → C.book.Token) (w : Fin m → C.book.Token) (M η : ℝ),
    0 ≤ M → 0 < η → ∀ j : ℕ,
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ p : ℕ in atTop, ∀ᶠ k : ℕ in atTop,
      ∀ (x : Fin n → YM.Lattice.Site ((wilsonFamily C).period p * (wilsonFamily C).denominator (j + k)))
        (y : Fin m → YM.Lattice.Site ((wilsonFamily C).period p * (wilsonFamily C).denominator (j + k)))
        (o : YM.Lattice.Site ((wilsonFamily C).period p * (wilsonFamily C).denominator (j + k))),
        (wilsonFamily C).Shaped (j + k) p M η 0 x → (wilsonFamily C).Shaped (j + k) p M η o y →
        2 * M + η ≤ ‖(wilsonFamily C).place (j + k) p o‖ →
        ∃ f h : ι → g.core.El → ℝ, (∀ i, Continuous (f i)) ∧ (∀ i, Continuous (h i)) ∧ wmean g.core F h = 0 ∧
          sqNorm g.core F f ≤ B ^ 2 ∧ sqNorm g.core F h ≤ B ^ 2 ∧
          ‖C.path.conditionalTerm (j + k) p j k (groupObs C (j + k) p v x) (groupObs C (j + k) p w y)‖
            ≤ K * |pair g.core F f ((holonomyStep g.core F β)^[J ‖(wilsonFamily C).place (j + k) p o‖] h)|

/-- The bound of one term of the descent from the model. -/
lemma ClassBlockModel.term_le {C : YM.Family g.core} {ι : Type} [Fintype ι] {F : HalfStepFamily ι}
    (M : ClassBlockModel C F) (hR : F.Ramanujan) (hκ : F.kappa < 1) {K r T : ℝ} (hK : 0 ≤ K)
    {f h : ι → g.core.El → ℝ} (hf : ∀ i, Continuous (f i)) (hh : ∀ i, Continuous (h i))
    (h0 : wmean g.core F h = 0) (hfB : sqNorm g.core F f ≤ M.B ^ 2) (hhB : sqNorm g.core F h ≤ M.B ^ 2)
    (hT : T ≤ K * |pair g.core F f ((holonomyStep g.core F M.β)^[M.J r] h)|) :
    T ≤ K * M.B * M.B * Real.exp (decayRate g.core F M.β * M.c₀)
      * Real.exp (-(decayRate g.core F M.β * M.c) * r) := by
  have hΔ := (decayRate_pos g.core F M.hβ hκ).le
  have h1 := abs_pair_iterate_le g.core F M.hβ hR hf hh h0 (M.J r) M.hB M.hB hfB hhB
  have h2 := decay_of_clock (J := M.J r) hΔ (M.clock r)
  calc T ≤ K * |pair g.core F f ((holonomyStep g.core F M.β)^[M.J r] h)| := hT
    _ ≤ K * (M.B * M.B * Real.exp (-decayRate g.core F M.β * (M.J r))) := mul_le_mul_of_nonneg_left h1 hK
    _ ≤ K * (M.B * M.B * (Real.exp (decayRate g.core F M.β * M.c₀)
          * Real.exp (-(decayRate g.core F M.β * M.c) * r))) := by
        apply mul_le_mul_of_nonneg_left _ hK
        exact mul_le_mul_of_nonneg_left h2 (mul_nonneg M.hB M.hB)
    _ = _ := by ring

/-- **Reading B gives the projected decay** at the rate `Δ₀ c`. -/
theorem projectedDecay_of_classBlock {C : YM.Family g.core} {ι : Type} [Fintype ι] {F : HalfStepFamily ι}
    (M : ClassBlockModel C F) (hR : F.Ramanujan) (hκ : F.kappa < 1) :
    ProjectedDecay C (decayRate g.core F M.β * M.c) := by
  intro n m hn hm v w Mr η hM hη
  obtain ⟨j, K, hK, hev⟩ := M.proj n m hn hm v w Mr η hM hη
  refine ⟨j, K * M.B * M.B * Real.exp (decayRate g.core F M.β * M.c₀), hev.mono fun p hp => hp.mono
    fun k hk x y o hx hy hsep => ?_⟩
  obtain ⟨f, h, hf, hh, h0, hfB, hhB, hT⟩ := hk x y o hx hy hsep
  exact M.term_le hR hκ hK hf hh h0 hfB hhB hT

/-- **Reading B gives the conditional decay** at the rate `Δ₀ c`. -/
theorem conditionalDecay_of_classBlock {C : YM.Family g.core} {ι : Type} [Fintype ι] {F : HalfStepFamily ι}
    (M : ClassBlockModel C F) (hR : F.Ramanujan) (hκ : F.kappa < 1) :
    ConditionalDecay C (decayRate g.core F M.β * M.c) := by
  intro n m hn hm v w Mr η hM hη j
  obtain ⟨K, hK, hev⟩ := M.cond n m hn hm v w Mr η hM hη j
  refine ⟨K * M.B * M.B * Real.exp (decayRate g.core F M.β * M.c₀), hev.mono fun p hp => hp.mono
    fun k hk x y o hx hy hsep => ?_⟩
  obtain ⟨f, h, hf, hh, h0, hfB, hhB, hT⟩ := hk x y o hx hy hsep
  exact M.term_le hR hκ hK hf hh h0 hfB hhB hT

end YangMills.ClassClock

namespace YangMills

open ClassClock

/-- **Reading B for the construction (open).** Every family with their history has, on some half-step family with
the bound and `κ < 1`, a class model of its descent with the half-step as the blocking step and a linear clock. -/
def ClassBlockInput : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∀ C : YM.Family g.core, C.Makes →
    ∃ (ι : Type) (_ : Fintype ι) (F : HalfStepFamily ι), F.Ramanujan ∧ F.kappa < 1 ∧
      Nonempty (ClassBlockModel C F)

/-- **Reading B gives uniform clustering for the construction**, by the descent (`clustersUniformly_of_descent`). -/
theorem constructedUniformClustering_of_classBlock (h : ClassBlockInput) : ConstructedUniformClustering := by
  intro g hg
  obtain ⟨C, -, hmakes, hreg, orders⟩ := YangMills.constructed.{0, 0} g hg 1 zero_lt_one
  obtain ⟨ι, _, F, hR, hκ, ⟨M⟩⟩ := h g hg C hmakes
  have hΔ : 0 < decayRate g.core F M.β * M.c := mul_pos (decayRate_pos g.core F M.hβ hκ) M.hc
  refine ⟨C, hreg, _, lt_min hΔ hΔ,
    clustersUniformly_of_descent hmakes (projectedDecay_of_classBlock M hR hκ)
      (conditionalDecay_of_classBlock M hR hκ),
    fun p hp => ?_⟩
  obtain ⟨q, S, F, L, Q, M', X, core, -⟩ := orders ⟨.full, ⟨p, hp⟩⟩
  exact ⟨q.per, q.per.monotone, _, S, F, Q, core⟩

/-- **The terminal from reading B alone.** -/
theorem jointExistenceWithGap_of_classBlock (h : ClassBlockInput) : JointExistenceWithGap :=
  jointExistenceWithGap_of_uniformClustering (constructedUniformClustering_of_classBlock h)

end YangMills
