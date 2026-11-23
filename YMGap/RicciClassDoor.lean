import YMGap.RicciClip

/-!
# The class route with the Ricci flow as the time step: at every level and every layer (2026-11-23)

Tom, 2026-11-23: "if we apply ricci flow we clip off the photon and the the ghost"; "it should be for all lelves and
the isowash now"; on `RicciClip`, proved and on no route, "Build the doors".

Reading A of the class route (`ClassClock.ClassTimeModel`) takes the half-step with a holonomy `S` as the time step.
Here the time step is the Ricci flow of that walk, `L f = (1 − s) f + s S f` (`ricciHolonomy`), `0 < s ≤ 1`: the
flow `u − dt((q + 1) − B)u` of `RicciClip` at `s = dt (q + 1)`, carrying the holonomy within each class.

* **The class means follow `RicciClip`'s flow** (`classMean_ricci`): the means over the holonomy of `L f` are
  `RicciClip.lazy` of the means of `f`, so on the class sector the flow is the clip of `RicciClip`
  (`classMean_iterate_ricci`); `wmean_ricci` (the photon part is kept) is `RicciClip.wsum_lazy` on the means.
* **`sqNorm_ricci_le`**: off the photon the flow contracts the square norm by `(1 − s(1 − √ρ))²`, `ρ` the rate of
  the half-step with a holonomy (`ClassClock.rate`, `max (4q/(q + 1)², (1 − e^{−2β}/Z)²)`), by `RicciClip.lazy_bound`
  with `holonomyStep_contracts` and the Cauchy–Schwarz inequality. **`abs_pair_iterate_ricci`**: the covariance after
  `t` steps is at most `a b e^{−Δ t}`, `Δ = −log max(1 − s(1 − √ρ), ½) > 0` for `κ < 1`.
* **`ClassRicciModel`** (open): `ClassTimeModel` with `L` in place of `S`, the truncated two-point function of the
  reference-level law at time distance `t` equal to `⟨E Φ, Lᵗ E₀ Ψ⟩`. **`referenceClusters_of_classRicci`**:
  clustering of the reference-level theory.
* Doors: **`jointExistenceWithGap_of_classRicci`** (`ClassRicciInput`, with the descent's two decay statements, as
  for reading A); **`jointExistenceWithGap_of_classRicci_everyLevel`** (a model on some odd prime level, with
  `WeilEveryLevel`); **`jointExistenceWithGap_of_classRicciTower`** (a model on a family at the norm `ℓ^f` of a prime
  of a layer of the icosian Iwasawa tower).

What it asks. `ClassRicciModel` is as open as `ClassTimeModel`, and like it asks the identity at every `t` up to the
time distance of the two sets (`TimeApart`). What is proved is everything after it.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.RicciClassDoor

open MeasureTheory Filter
open YangMills.ClassHolonomy YangMills.LatticeLetter

/-! ## 1. The Ricci flow of the half-step with a holonomy -/

section Flow

variable (G : YM.Gauge) {ι : Type*} [Fintype ι] (F : HalfStepFamily ι)

/-- **The Ricci flow with the holonomy**: `(1 − s) f + s S f`, `S` the half-step with a holonomy at `β`. -/
def ricciHolonomy (β s : ℝ) (f : ι → G.El → ℝ) : ι → G.El → ℝ :=
  fun i y => (1 - s) * f i y + s * holonomyStep G F β f i y

lemma continuous_ricci (β s : ℝ) {f : ι → G.El → ℝ} (hf : ∀ j, Continuous (f j)) :
    ∀ j, Continuous (ricciHolonomy G F β s f j) := fun j => by
  show Continuous (fun y => (1 - s) * f j y + s * holonomyStep G F β f j y)
  exact (continuous_const.mul (hf j)).add (continuous_const.mul (continuous_holonomyStep G F β hf j))

lemma continuous_iterate_ricci (β s : ℝ) {f : ι → G.El → ℝ} (hf : ∀ j, Continuous (f j)) (t : ℕ) :
    ∀ j, Continuous ((ricciHolonomy G F β s)^[t] f j) := by
  induction t with
  | zero => exact hf
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact continuous_ricci G F β s ih

/-- **The class means follow the Ricci flow of `RicciClip`.** -/
theorem classMean_ricci {β : ℝ} (hβ : 0 ≤ β) (s : ℝ) {f : ι → G.El → ℝ} (hf : ∀ j, Continuous (f j)) :
    classMean G (ricciHolonomy G F β s f) = RicciClip.lazy F.walk s (classMean G f) := by
  funext j
  have i1 := (integrable_of_continuous G (hf j)).const_mul (1 - s)
  have i2 := (integrable_of_continuous G (continuous_holonomyStep G F β hf j)).const_mul s
  show ∫ y, ((1 - s) * f j y + s * holonomyStep G F β f j y) ∂G.probHaar
    = (1 - s) * classMean G f j + s * F.walk.step (classMean G f) j
  rw [integral_add i1 i2, integral_const_mul, integral_const_mul, ← classMean_holonomyStep G F hβ hf j]
  rfl

/-- On the class sector, `t` steps of the flow are `t` steps of `RicciClip`'s flow. -/
theorem classMean_iterate_ricci {β : ℝ} (hβ : 0 ≤ β) (s : ℝ) {f : ι → G.El → ℝ} (hf : ∀ j, Continuous (f j))
    (t : ℕ) : classMean G ((ricciHolonomy G F β s)^[t] f) = (RicciClip.lazy F.walk s)^[t] (classMean G f) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      classMean_ricci G F hβ s (continuous_iterate_ricci G F β s hf t), ih]

lemma wmean_eq_wsum (f : ι → G.El → ℝ) : wmean G F f = F.walk.wsum (classMean G f) := rfl

/-- **The flow keeps the photon part**: `RicciClip.wsum_lazy` on the class means. -/
theorem wmean_ricci {β : ℝ} (hβ : 0 ≤ β) (s : ℝ) {f : ι → G.El → ℝ} (hf : ∀ j, Continuous (f j)) :
    wmean G F (ricciHolonomy G F β s f) = wmean G F f := by
  rw [wmean_eq_wsum, wmean_eq_wsum, classMean_ricci G F hβ s hf, RicciClip.wsum_lazy]

lemma wmean_iterate_ricci {β : ℝ} (hβ : 0 ≤ β) (s : ℝ) {f : ι → G.El → ℝ} (hf : ∀ j, Continuous (f j)) (t : ℕ) :
    wmean G F ((ricciHolonomy G F β s)^[t] f) = wmean G F f := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', wmean_ricci G F hβ s (continuous_iterate_ricci G F β s hf t), ih]

lemma sqNorm_ricci (β s : ℝ) {f : ι → G.El → ℝ} (hf : ∀ j, Continuous (f j)) :
    sqNorm G F (ricciHolonomy G F β s f)
      = (1 - s) ^ 2 * sqNorm G F f + 2 * (1 - s) * s * pair G F f (holonomyStep G F β f)
        + s ^ 2 * sqNorm G F (holonomyStep G F β f) := by
  have hS := continuous_holonomyStep G F β hf
  have h := sqNorm_add_mul G F (f := fun j y => (1 - s) * f j y) (fun j => continuous_const.mul (hf j)) hS s
  have e1 : sqNorm G F (fun j y => (1 - s) * f j y) = (1 - s) ^ 2 * sqNorm G F f := by
    unfold sqNorm
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : ∫ g, ((1 - s) * f j g) ^ 2 ∂G.probHaar = (1 - s) ^ 2 * ∫ g, f j g ^ 2 ∂G.probHaar := by
      rw [← integral_const_mul]
      congr 1
      funext g
      ring
    show F.mass j * ∫ g, ((1 - s) * f j g) ^ 2 ∂G.probHaar = _
    rw [this]
    ring
  have e2 : pair G F (fun j y => (1 - s) * f j y) (holonomyStep G F β f)
      = (1 - s) * pair G F f (holonomyStep G F β f) := by
    unfold pair
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : ∫ g, (1 - s) * f j g * holonomyStep G F β f j g ∂G.probHaar
        = (1 - s) * ∫ g, f j g * holonomyStep G F β f j g ∂G.probHaar := by
      rw [← integral_const_mul]
      congr 1
      funext g
      ring
    show F.mass j * ∫ g, (1 - s) * f j g * holonomyStep G F β f j g ∂G.probHaar = _
    rw [this]
    ring
  show sqNorm G F (fun j y => (1 - s) * f j y + s * holonomyStep G F β f j y) = _
  rw [h, e1, e2]
  ring

lemma rate_nonneg (β : ℝ) : 0 ≤ ClassClock.rate G F β :=
  le_trans (by unfold HalfStepFamily.kappa; positivity) (le_max_left _ _)

/-- **The flow contracts off the photon**: by `(1 − s(1 − √ρ))²`, `ρ` the rate of the half-step with a holonomy. -/
theorem sqNorm_ricci_le {β s : ℝ} (hβ : 0 ≤ β) (hR : F.Ramanujan) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    {f : ι → G.El → ℝ} (hf : ∀ j, Continuous (f j)) (h0 : wmean G F f = 0) :
    sqNorm G F (ricciHolonomy G F β s f)
      ≤ (1 - s * (1 - Real.sqrt (ClassClock.rate G F β))) ^ 2 * sqNorm G F f := by
  have hρ0 := rate_nonneg G F β
  have hZ : sqNorm G F (holonomyStep G F β f) ≤ ClassClock.rate G F β * sqNorm G F f :=
    holonomyStep_contracts G F hβ hR hf h0
  have hcs := pair_sq_le G F hf (continuous_holonomyStep G F β hf)
  set r := Real.sqrt (ClassClock.rate G F β) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hrr : r ^ 2 = ClassClock.rate G F β := Real.sq_sqrt hρ0
  have hY : pair G F f (holonomyStep G F β f) ≤ r * sqNorm G F f := by
    have hsq : pair G F f (holonomyStep G F β f) ^ 2 ≤ (r * sqNorm G F f) ^ 2 := by
      calc pair G F f (holonomyStep G F β f) ^ 2
          ≤ sqNorm G F f * sqNorm G F (holonomyStep G F β f) := hcs
        _ ≤ sqNorm G F f * (ClassClock.rate G F β * sqNorm G F f) :=
            mul_le_mul_of_nonneg_left hZ (sqNorm_nonneg G F f)
        _ = (r * sqNorm G F f) ^ 2 := by rw [← hrr]; ring
    exact (le_abs_self _).trans (abs_le_of_sq_le_sq hsq (mul_nonneg hr0 (sqNorm_nonneg G F f)))
  rw [sqNorm_ricci G F β s hf]
  exact RicciClip.lazy_bound hY (by rw [hrr]; exact hZ) hs0 hs1

theorem sqNorm_iterate_ricci {β s : ℝ} (hβ : 0 ≤ β) (hR : F.Ramanujan) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    {f : ι → G.El → ℝ} (hf : ∀ j, Continuous (f j)) (h0 : wmean G F f = 0) (t : ℕ) :
    sqNorm G F ((ricciHolonomy G F β s)^[t] f)
      ≤ ((1 - s * (1 - Real.sqrt (ClassClock.rate G F β))) ^ 2) ^ t * sqNorm G F f := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', pow_succ]
    have hc := continuous_iterate_ricci G F β s hf t
    have hm : wmean G F ((ricciHolonomy G F β s)^[t] f) = 0 := by rw [wmean_iterate_ricci G F hβ s hf t, h0]
    calc sqNorm G F (ricciHolonomy G F β s ((ricciHolonomy G F β s)^[t] f))
        ≤ (1 - s * (1 - Real.sqrt (ClassClock.rate G F β))) ^ 2
            * sqNorm G F ((ricciHolonomy G F β s)^[t] f) := sqNorm_ricci_le G F hβ hR hs0 hs1 hc hm
      _ ≤ (1 - s * (1 - Real.sqrt (ClassClock.rate G F β))) ^ 2
            * (((1 - s * (1 - Real.sqrt (ClassClock.rate G F β))) ^ 2) ^ t * sqNorm G F f) :=
          mul_le_mul_of_nonneg_left ih (sq_nonneg _)
      _ = ((1 - s * (1 - Real.sqrt (ClassClock.rate G F β))) ^ 2) ^ t
            * (1 - s * (1 - Real.sqrt (ClassClock.rate G F β))) ^ 2 * sqNorm G F f := by ring

/-- The rate of the flow, `1 − s(1 − √ρ)`. -/
def ricciRate (β s : ℝ) : ℝ := 1 - s * (1 - Real.sqrt (ClassClock.rate G F β))

/-- Its decay constant, `−log max(1 − s(1 − √ρ), ½)`. -/
def ricciDecay (β s : ℝ) : ℝ := -Real.log (max (ricciRate G F β s) (1 / 2))

lemma ricciRate_nonneg {β s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : 0 ≤ ricciRate G F β s := by
  unfold ricciRate
  have := Real.sqrt_nonneg (ClassClock.rate G F β)
  nlinarith

lemma ricciRate_lt_one {β s : ℝ} (hβ : 0 ≤ β) (hκ : F.kappa < 1) (hs0 : 0 < s) : ricciRate G F β s < 1 := by
  unfold ricciRate
  have h1 := ClassClock.rate_lt_one' G F hβ hκ
  have h2 : Real.sqrt (ClassClock.rate G F β) < 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (rate_nonneg G F β) h1
  nlinarith

lemma ricciDecay_pos {β s : ℝ} (hβ : 0 ≤ β) (hκ : F.kappa < 1) (hs0 : 0 < s) : 0 < ricciDecay G F β s := by
  have h1 : max (ricciRate G F β s) (1 / 2) < 1 := max_lt (ricciRate_lt_one G F hβ hκ hs0) (by norm_num)
  have h0 : 0 < max (ricciRate G F β s) (1 / 2) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have := Real.log_neg h0 h1
  unfold ricciDecay
  linarith

lemma ricciRate_pow_le {β s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (t : ℕ) :
    ricciRate G F β s ^ t ≤ Real.exp (-ricciDecay G F β s * t) := by
  have h0 : 0 < max (ricciRate G F β s) (1 / 2) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have e : Real.exp (-ricciDecay G F β s * t) = max (ricciRate G F β s) (1 / 2) ^ t := by
    rw [show -ricciDecay G F β s * t = (t : ℝ) * Real.log (max (ricciRate G F β s) (1 / 2)) by
      unfold ricciDecay; ring, Real.exp_nat_mul, Real.exp_log h0]
  rw [e]
  exact pow_le_pow_left₀ (ricciRate_nonneg G F hs0 hs1) (le_max_left _ _) t

/-- **The covariance after `t` steps of the flow, as a decay**: `|⟨f, Lᵗ h⟩| ≤ a b e^{−Δ t}`. -/
theorem abs_pair_iterate_ricci {β s : ℝ} (hβ : 0 ≤ β) (hR : F.Ramanujan) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    {f h : ι → G.El → ℝ} (hf : ∀ j, Continuous (f j)) (hh : ∀ j, Continuous (h j)) (h0 : wmean G F h = 0)
    (t : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hfa : sqNorm G F f ≤ a ^ 2) (hhb : sqNorm G F h ≤ b ^ 2) :
    |pair G F f ((ricciHolonomy G F β s)^[t] h)| ≤ a * b * Real.exp (-ricciDecay G F β s * t) := by
  have hsq := pair_sq_le G F hf (continuous_iterate_ricci G F β s hh t)
  have hit := sqNorm_iterate_ricci G F hβ hR hs0 hs1 hh h0 t
  have hρ0 := ricciRate_nonneg G F (β := β) hs0 hs1
  have hpow := ricciRate_pow_le G F (β := β) hs0 hs1 t
  have hE : 0 ≤ Real.exp (-ricciDecay G F β s * t) := (Real.exp_pos _).le
  have hB : 0 ≤ a * b * Real.exp (-ricciDecay G F β s * t) := mul_nonneg (mul_nonneg ha hb) hE
  have hp2 : (ricciRate G F β s ^ t) ^ 2 ≤ Real.exp (-ricciDecay G F β s * t) ^ 2 :=
    pow_le_pow_left₀ (pow_nonneg hρ0 t) hpow 2
  have e : ((1 - s * (1 - Real.sqrt (ClassClock.rate G F β))) ^ 2) ^ t = (ricciRate G F β s ^ t) ^ 2 := by
    unfold ricciRate
    exact pow_right_comm _ 2 t
  rw [e] at hit
  have key : pair G F f ((ricciHolonomy G F β s)^[t] h) ^ 2 ≤ (a * b * Real.exp (-ricciDecay G F β s * t)) ^ 2 := by
    calc pair G F f ((ricciHolonomy G F β s)^[t] h) ^ 2
        ≤ sqNorm G F f * sqNorm G F ((ricciHolonomy G F β s)^[t] h) := hsq
      _ ≤ a ^ 2 * ((ricciRate G F β s ^ t) ^ 2 * b ^ 2) := by
          apply mul_le_mul hfa _ (sqNorm_nonneg G F _) (sq_nonneg a)
          exact hit.trans (mul_le_mul_of_nonneg_left hhb (sq_nonneg _))
      _ ≤ a ^ 2 * (Real.exp (-ricciDecay G F β s * t) ^ 2 * b ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp2 (sq_nonneg b)) (sq_nonneg a)
      _ = (a * b * Real.exp (-ricciDecay G F β s * t)) ^ 2 := by ring
  exact abs_le_of_sq_le_sq key hB

end Flow

/-! ## 2. The class model with the Ricci flow as the time step -/

section Model

open YM.RG YM.RG.History YM.Wilson YM.Lattice

/-- **A class model of the reference-level theory with the Ricci flow as the time step (open).** As
`ClassClock.ClassTimeModel`, with the flow `L = (1 − s) + s S`, `0 < s ≤ 1`, in place of the half-step `S`. -/
structure ClassRicciModel {G : YM.Gauge} (A : History G) {ι : Type} [Fintype ι] (F : HalfStepFamily ι) where
  β : ℝ
  hβ : 0 ≤ β
  s : ℝ
  hs0 : 0 < s
  hs1 : s ≤ 1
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
      = pair G F (enc N p Φ) ((ricciHolonomy G F β s)^[t] (cen N p Ψ))

/-- **The Ricci reading gives clustering of the reference-level theory**, at the rate of the flow. -/
theorem referenceClusters_of_classRicci {G : YM.Gauge} {A : History G} {ι : Type} [Fintype ι]
    {F : HalfStepFamily ι} (M : ClassRicciModel A F) (hR : F.Ramanujan) (hκ : F.kappa < 1) :
    ∃ Δ : ℝ, 0 < Δ ∧ A.ReferenceClusters Δ := by
  refine ⟨ricciDecay G F M.β M.s, ricciDecay_pos G F M.hβ hκ M.hs0, 1, M.θ, ?_⟩
  intro N p X Y t Φ Ψ h1 h2 h3 h4 h5 h6 h7
  rw [M.time N p X Y t Φ Ψ h1 h2 h3 h4 h5 h6 h7]
  have key := abs_pair_iterate_ricci G F M.hβ hR M.hs0.le M.hs1 (M.enc_cont N p Φ) (M.cen_cont N p Ψ)
    (M.cen_mean N p Ψ) t (pow_nonneg M.hθ _) (pow_nonneg M.hθ _) (M.enc_size N p X Φ h1 h3 h5)
    (M.cen_size N p Y Ψ h2 h4 h6)
  calc |pair G F (M.enc N p Φ) ((ricciHolonomy G F M.β M.s)^[t] (M.cen N p Ψ))|
      ≤ M.θ ^ X.card * M.θ ^ Y.card * Real.exp (-ricciDecay G F M.β M.s * t) := key
    _ = 1 * M.θ ^ (X.card + Y.card) * Real.exp (-ricciDecay G F M.β M.s * t) := by rw [pow_add]; ring

end Model

end YangMills.RicciClassDoor

/-! ## 3. The doors: any family, every level, every layer -/

namespace YangMills

open RicciClassDoor

/-- **The Ricci reading for the construction (open).** Every family with their history and reference coupling above
`6.5·10⁵` has, on some half-step family with the bound and `κ < 1`, a class model of its reference-level theory with
the Ricci flow as the time step. -/
def ClassRicciInput : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∀ C : YM.Family g.core, C.Makes →
    (650000 : ℝ) < C.path.levels.clock.bar →
      ∃ (ι : Type) (_ : Fintype ι) (F : HalfStepFamily ι), F.Ramanujan ∧ F.kappa < 1 ∧
        Nonempty (ClassRicciModel C.path F)

theorem referenceGapAbove_of_classRicci (h : ClassRicciInput) : ReferenceGapAbove := by
  intro g hg C hm hbar
  obtain ⟨ι, _, F, hR, hκ, ⟨M⟩⟩ := h g hg C hm hbar
  exact referenceClusters_of_classRicci M hR hκ

/-- **The terminal from the Ricci reading** and the two decay statements of the descent. -/
theorem jointExistenceWithGap_of_classRicci (h : ClassRicciInput) (h1 : ProjectedInputRef)
    (h2 : ConditionalInput) : JointExistenceWithGap :=
  jointExistenceWithGap_of_descentAbove (referenceGapAbove_of_classRicci h) h1 h2

/-- **The Ricci reading on some odd prime level (open).** -/
def ClassRicciInputEveryLevel : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∀ C : YM.Family g.core, C.Makes →
    (650000 : ℝ) < C.path.levels.clock.bar →
      ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ ∃ (K : Type) (_ : Field K) (_ : CharP K p) (ι : Type) (_ : Fintype ι)
        (L : IcosianBaseChange.TwoIsogenyLevel p K ι), Nonempty (ClassRicciModel C.path L.F)

/-- **With the Weil bound at every level, a Ricci model on any prime level is the Ricci reading.** -/
theorem classRicciInput_of_everyLevel (hW : IcosianBaseChange.WeilEveryLevel) (h : ClassRicciInputEveryLevel) :
    ClassRicciInput := by
  intro g hg C hm hbar
  obtain ⟨p, hp, hp2, K, _, _, ι, _, L, hM⟩ := h g hg C hm hbar
  exact ⟨ι, inferInstance, L.F, hW p hp hp2 K ι L, kappa_level L, hM⟩

/-- **The terminal from a Ricci model on any prime level**, the Weil bound at every level, and the descent. -/
theorem jointExistenceWithGap_of_classRicci_everyLevel (hW : IcosianBaseChange.WeilEveryLevel)
    (h : ClassRicciInputEveryLevel) (h1 : ProjectedInputRef) (h2 : ConditionalInput) : JointExistenceWithGap :=
  jointExistenceWithGap_of_classRicci (classRicciInput_of_everyLevel hW h) h1 h2

/-- **The Ricci reading on a layer of the icosian Iwasawa tower (open):** a model on a family with the bound at the
norm `ℓ^f` of a prime of some layer. -/
def ClassRicciInputTower : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∀ C : YM.Family g.core, C.Makes →
    (650000 : ℝ) < C.path.levels.clock.bar →
      ∃ (n ℓ : ℕ) (hℓ : ℓ.Coprime 5), 2 ≤ ℓ ∧ ∃ (ι : Type) (_ : Fintype ι) (F : HalfStepFamily ι),
        F.q = ℓ ^ IcosianTower.resDeg ℓ hℓ n ∧ F.Ramanujan ∧ Nonempty (ClassRicciModel C.path F)

/-- **A Ricci model on any layer is the Ricci reading.** -/
theorem classRicciInput_of_tower (h : ClassRicciInputTower) : ClassRicciInput := by
  intro g hg C hm hbar
  obtain ⟨n, ℓ, hℓ, h2, ι, _, F, hq, hR, hM⟩ := h g hg C hm hbar
  refine ⟨ι, inferInstance, F, hR, IcosianTower.kappa_lt_one_of_two_le F ?_, hM⟩
  rw [hq]
  calc 2 ≤ ℓ := h2
    _ = ℓ ^ 1 := (pow_one ℓ).symm
    _ ≤ ℓ ^ IcosianTower.resDeg ℓ hℓ n := Nat.pow_le_pow_right (by omega) (IcosianTower.resDeg_pos ℓ hℓ n)

/-- **The terminal from a Ricci model on a layer of the tower** and the descent. -/
theorem jointExistenceWithGap_of_classRicciTower (h : ClassRicciInputTower) (h1 : ProjectedInputRef)
    (h2 : ConditionalInput) : JointExistenceWithGap :=
  jointExistenceWithGap_of_classRicci (classRicciInput_of_tower h) h1 h2

end YangMills
