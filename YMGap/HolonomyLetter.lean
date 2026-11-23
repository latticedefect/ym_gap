import YMGap.IcosianTower

/-!
# The holonomy within a class at the rate of its letters, not of the Doeblin floor (2026-11-23)

Tom, 2026-11-23: "Yes, the holonomy"; "Yes, prove it" (the letter rate for the tower door).

## Where it stood

The half-step with a holonomy (`ClassHolonomy.holonomyStep`) contracts the part within a class by the Doeblin floor
of the link weight, `ℓ² = (1 − e^{−2β}/linkZ β)²` (`holonomyStep_sq_le`, through the one-link bound
`linkStep_normalised_sq_le`). The class route's rate is `max κ ℓ²` (`ClassClock.rate`), and up the icosian Iwasawa
tower the class part drops out, so the rate is the floor (`IcosianTower.rate_eq_floor`,
`exists_layer_rate_eq_floor`).

The floor is built from the denominator alone (`RepLetter`, `abs_num_le_doeblin`). The kinetic step acts on the
entries of an irreducible representation `R` by its letter `num R β / linkZ β` exactly
(`RepLetter.kinetic_rep_entry`). For SU(2) at spin `j` the letter is `I_{2j+1}(β)/I_1(β)`.
`scratch_holonomy/rates.out` has the three rates:

| `β` | `1 − ℓ` (floor) | `1 − letter` at spin ½ |
|---|---|---|
| 2.3 | `10^{−1.26}` | 0.52 |
| 10⁴ | `10^{−8680}` | `1.5·10⁻⁴` |
| 6.5·10⁵ (their `bar`) | `10^{−564574}` | `2.31·10⁻⁶ = 1.5/β` |

## What is here

* **`LetterBound G β a`**: the normalised one-link step keeps the mean and contracts the deviation from it by `a`
  in `L²`, for every continuous function. **`letterBound_floor`**: the floor is one such `a`
  (`linkStep_normalised_sq_le`). `letterBound_mono`.
* **`letter_sq_le`**: no `a` can do better than a letter. If `LetterBound G β a`, then for every nontrivial
  irreducible representation `(num R β / linkZ β)² ≤ a²`. The test function is the character, which the step
  multiplies by the numerator (`ClassHolonomy.linkStep_character`); its mean is zero
  (`RepLetter.numC_zero_of_nontrivial`); its square has positive mean. **`letter_defining_sq_le`**: for the
  defining representation the letter is `LatticeLetter.letter` (`RepLetter.numC_defining`).
* **The chain at any valid `a`.** **`holonomyStep_sq_le_of_letter`** (the part between the classes by `κ`, the part
  within by `a²`); **`holonomyStep_contracts_of_letter`** (every mean-zero observable by `max κ a²`); `rateL`,
  **`rateL_le_rate`** (no worse than the floor's rate when `a ≤ ℓ`). **`exists_layer_rateL_eq`**: up the icosian
  tower, beyond some layer every family at the inert prime above 2 (norm `2^{2·5ⁿ}`) has rate `a²`.
* **Wired into the class door.**
  * `sqNorm_iterate_le_of_letter`: the iterates contract by `(max κ a²)ᵗ`.
  * `decayRateL`, `abs_pair_iterate_le_of_letter`: the covariance decays at `Δ = −½ log max(max κ a², ½)`.
  * **`referenceClusters_of_classTime_letter`**: reading A of `ClassClock` clusters at that `Δ`.
  * **`decayRate_le_decayRateL`**: it is never below the floor's `Δ`.
* **Tested** (`scratch_holonomy/step_spectrum.py`, `.out`). The one-link step on SU(2) class functions is discretised
  from its exact kernel and diagonalised, with no Peter–Weyl used. Its eigenvalues are the letters `I₂/I₁`, `I₃/I₁`
  and `I₄/I₁` to eight digits at `β` from 1 to 100. The second one (0.240 at `β = 1`, 0.985 at `β = 100`) is the best
  rate within a class; the floor there is 0.674 and `1 − 1.7·10⁻⁸⁴`.
* **`PeterWeylBound G`** (a named classical input, not in Mathlib): an `a ≥ 0` above every nontrivial letter is a
  `LetterBound`. This is the completeness of the matrix entries of the irreducible representations in `L²` (Peter–Weyl),
  with the eigenvalues of `RepLetter`. **`letterBound_iff`**: under it, `LetterBound G β a ↔ LetterSup G β a` for
  `a ≥ 0`. So the best rate within a class is exactly the top nontrivial letter: for SU(2), `I₂(β)/I₁(β)`, the spin
  ½ letter, if the letters decrease in the spin (they do in `rates.out`; not proved here).

## What it does and does not change

Quantitatively, the class route's rate within a class at their reference coupling drops from `1 − 10^{−564574}` to
`1 − 4.6·10⁻⁶` per half-step (`a²` with `a` the spin ½ letter, under `PeterWeylBound`). This is the free letter, of
the theory with no spatial plaquette (`ClassHolonomy`: "There is no plaquette").

The doors are unchanged: `ClassClock`'s door already holds with any rate below one. Their open input
(`ClassTimeInputTower`, a class model on a layer) is untouched. With the spatial plaquettes on, the rate within a
class is set by tunnelling between the centre sectors, not by the letter. The half-turn lab shows the holonomy
leaving Haar at weak coupling on tori of fixed time extent (`scratch_halfturn`; `scratch_onmodel/NOTES.md`).
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.HolonomyLetter

open MeasureTheory YM Finset
open YangMills.ClassHolonomy YangMills.LatticeLetter YangMills.KineticDoeblin
open scoped BigOperators

variable (G : Gauge)

/-! ## The one-link bound at a rate `a` -/

/-- **The one-link bound at the rate `a`**: the normalised kinetic step keeps the mean of every continuous function
and contracts its deviation from the mean by `a` in `L²`. -/
def LetterBound (β a : ℝ) : Prop :=
  ∀ φ : G.El → ℝ, Continuous φ →
    ∫ x, (linkStep G β φ x / linkZ G β) ^ 2 ∂G.probHaar
      ≤ (∫ y, φ y ∂G.probHaar) ^ 2 + a ^ 2 * ∫ y, (φ y - ∫ z, φ z ∂G.probHaar) ^ 2 ∂G.probHaar

/-- **The Doeblin floor is a rate.** -/
theorem letterBound_floor {β : ℝ} (hβ : 0 ≤ β) :
    LetterBound G β (1 - Real.exp (-(2 * β)) / linkZ G β) :=
  fun _ hφ => linkStep_normalised_sq_le G hβ hφ

/-- A larger rate is a rate. -/
theorem letterBound_mono {β a b : ℝ} (h : LetterBound G β a) (hab : a ^ 2 ≤ b ^ 2) : LetterBound G β b := by
  intro φ hφ
  have hv : 0 ≤ ∫ y, (φ y - ∫ z, φ z ∂G.probHaar) ^ 2 ∂G.probHaar := integral_nonneg fun _ => sq_nonneg _
  exact (h φ hφ).trans (by nlinarith)

/-! ## No rate is below a letter -/

section letters

variable {G} {d : ℕ} (R : RepLetter.Rep G d)

lemma continuous_char : Continuous fun g : G.El => (R.mat g).trace.re := by
  have e : (fun g : G.El => (R.mat g).trace.re) = fun g => ∑ i, (R.mat g i i).re := by
    funext g
    simp [Matrix.trace]
  rw [e]
  exact continuous_finsetSum _ fun i _ => Complex.continuous_re.comp (R.continuous_entry i i)

/-- **The character of a nontrivial irreducible representation has mean zero.** -/
lemma integral_char_eq_zero (hd : d ≠ 0) (hirr : RepLetter.Irreducible R) {h₀ : G.El} (hne : R.mat h₀ ≠ 1) :
    ∫ g, (R.mat g).trace.re ∂G.probHaar = 0 := by
  have hM := RepLetter.repMatrix_eq R hd hirr 0
  rw [RepLetter.numC_zero_of_nontrivial R hd hirr hne, zero_smul] at hM
  have hentry : ∀ i, ∫ g, R.mat g i i ∂G.probHaar = 0 := by
    intro i
    have h := congrFun (congrFun hM i) i
    simp only [RepLetter.repMatrix, Matrix.of_apply, linkWeight_zero, Complex.ofReal_one, one_mul,
      Matrix.zero_apply] at h
    exact h
  have e : (fun g : G.El => (R.mat g).trace.re) = fun g => ∑ i, (R.mat g i i).re := by
    funext g
    simp [Matrix.trace]
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin d)), Integrable (fun g => (R.mat g i i).re) G.probHaar :=
    fun i _ => integrable_of_continuous G (Complex.continuous_re.comp (R.continuous_entry i i))
  rw [e, integral_finsetSum _ hint]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hi : Integrable (fun g => R.mat g i i) G.probHaar :=
    (R.continuous_entry i i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [show (fun g : G.El => (R.mat g i i).re) = fun g => RCLike.re (R.mat g i i) from rfl,
    integral_re hi, hentry i]
  simp

/-- **The square of a character has positive mean**: it is `d²` at the identity. -/
lemma integral_char_sq_pos (hd : d ≠ 0) : 0 < ∫ g, (R.mat g).trace.re ^ 2 ∂G.probHaar := by
  have hc : Continuous fun g : G.El => (R.mat g).trace.re ^ 2 := (continuous_char R).pow 2
  have h1 : (R.mat 1).trace.re ^ 2 ≠ 0 := by
    rw [R.map_one, Matrix.trace_one]
    simp [hd]
  exact hc.integral_pos_of_hasCompactSupport_nonneg_nonzero (HasCompactSupport.of_compactSpace _)
    (fun _ => sq_nonneg _) h1

/-- **No rate is below a letter.** If the one-link step contracts every deviation by `a`, then `a²` is at least the
square of the letter of every nontrivial irreducible representation. -/
theorem letter_sq_le {β a : ℝ} (hβ : 0 ≤ β) (h : LetterBound G β a) (hd : d ≠ 0) (hirr : RepLetter.Irreducible R)
    {h₀ : G.El} (hne : R.mat h₀ ≠ 1) :
    (RepLetter.num R β / linkZ G β) ^ 2 ≤ a ^ 2 := by
  set φ : G.El → ℝ := fun g => (R.mat g).trace.re with hφdef
  have hφ : Continuous φ := continuous_char R
  have hmean : ∫ y, φ y ∂G.probHaar = 0 := integral_char_eq_zero R hd hirr hne
  have hpos : 0 < ∫ y, φ y ^ 2 ∂G.probHaar := integral_char_sq_pos R hd
  have hb := h φ hφ
  have hstep : ∀ x, linkStep G β φ x = RepLetter.num R β * φ x := fun x =>
    linkStep_character G R hd hirr β x
  have hZ := linkZ_pos G hβ
  have lhs : ∫ x, (linkStep G β φ x / linkZ G β) ^ 2 ∂G.probHaar
      = (RepLetter.num R β / linkZ G β) ^ 2 * ∫ y, φ y ^ 2 ∂G.probHaar := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    show (linkStep G β φ x / linkZ G β) ^ 2 = (RepLetter.num R β / linkZ G β) ^ 2 * φ x ^ 2
    rw [hstep x]
    ring
  have rhs : (∫ y, φ y ∂G.probHaar) ^ 2 + a ^ 2 * ∫ y, (φ y - ∫ z, φ z ∂G.probHaar) ^ 2 ∂G.probHaar
      = a ^ 2 * ∫ y, φ y ^ 2 ∂G.probHaar := by
    rw [hmean]
    simp
  rw [lhs, rhs] at hb
  exact le_of_mul_le_mul_right hb hpos

/-- **For the defining representation the bound is the letter of `LatticeLetter`**: `letter² ≤ a²`. -/
theorem letter_defining_sq_le {β a : ℝ} (hβ : 0 ≤ β) (h : LetterBound G β a)
    (hirr : RepLetter.Irreducible (RepLetter.defining (G := G))) {h₀ : G.El}
    (hne : (RepLetter.defining (G := G)).mat h₀ ≠ 1) :
    letter G β ^ 2 ≤ a ^ 2 := by
  have hb := letter_sq_le (RepLetter.defining (G := G)) hβ h G.dimPos.ne' hirr hne
  have hnum : RepLetter.num (RepLetter.defining (G := G)) β = linkZ G β * letter G β := by
    unfold RepLetter.num
    rw [RepLetter.numC_defining hβ]
    simp
  rw [hnum, mul_div_cancel_left₀ _ (linkZ_pos G hβ).ne'] at hb
  exact hb

end letters

/-! ## The half-step with a holonomy at a rate `a` -/

section chain

variable {ι : Type*} [Fintype ι] (F : HalfStepFamily ι)

/-- **The half-step with a holonomy at a rate `a` within the classes.** With the bound of Ramanujan and Deligne
and a one-link rate `a`, for a continuous observable of mean zero: the part between the classes contracts by
`4q/(q+1)²` and the part within by `a²`. -/
theorem holonomyStep_sq_le_of_letter {β a : ℝ} (hL : LetterBound G β a) (hR : F.Ramanujan)
    {f : ι → G.El → ℝ} (hf : ∀ j, Continuous (f j))
    (h0 : ∑ j, F.mass j * classMean G f j = 0) :
    sqNorm G F (holonomyStep G F β f) ≤ F.kappa * between G F f + a ^ 2 * within G F f := by
  have hrc : ∀ j, Continuous fun y => f j y - classMean G f j := fun j => (hf j).sub continuous_const
  have hcls : ∀ i, ∫ g, holonomyStep G F β f i g ^ 2 ∂G.probHaar
      ≤ F.walk.step (classMean G f) i ^ 2
        + a ^ 2 * ∫ y, F.walk.step (fun j => f j y - classMean G f j) i ^ 2 ∂G.probHaar := by
    intro i
    have h := hL _ (continuous_stepAt G F hf i)
    have e1 := integral_stepAt G F hf i
    have e2 : ∫ y, (F.walk.step (fun j => f j y) i
          - ∫ z, F.walk.step (fun j => f j z) i ∂G.probHaar) ^ 2 ∂G.probHaar
        = ∫ y, F.walk.step (fun j => f j y - classMean G f j) i ^ 2 ∂G.probHaar := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      show (F.walk.step (fun j => f j y) i - ∫ z, F.walk.step (fun j => f j z) i ∂G.probHaar) ^ 2 = _
      rw [e1, stepAt_sub G F f i y]
    rw [e2, e1] at h
    exact h
  have hsum : sqNorm G F (holonomyStep G F β f)
      ≤ ∑ i, F.mass i * F.walk.step (classMean G f) i ^ 2
        + a ^ 2 * ∑ i, F.mass i * ∫ y, F.walk.step (fun j => f j y - classMean G f j) i ^ 2 ∂G.probHaar := by
    unfold sqNorm
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    refine (mul_le_mul_of_nonneg_left (hcls i) (F.mass_pos i).le).trans (le_of_eq ?_)
    ring
  have hbet : ∑ i, F.mass i * F.walk.step (classMean G f) i ^ 2 ≤ F.kappa * between G F f := by
    have hc := F.contracts hR (classMean G f) h0
    have a1 : F.walk.ip (F.walk.step (classMean G f)) (F.walk.step (classMean G f))
        = ∑ i, F.mass i * F.walk.step (classMean G f) i ^ 2 :=
      Finset.sum_congr rfl fun i _ => by rw [sq]; rfl
    have a2 : F.walk.ip (classMean G f) (classMean G f) = between G F f :=
      Finset.sum_congr rfl fun i _ => by rw [sq]; rfl
    rw [a1, a2] at hc
    exact hc
  have hwit : ∑ i, F.mass i * ∫ y, F.walk.step (fun j => f j y - classMean G f j) i ^ 2 ∂G.probHaar
      ≤ within G F f := by
    have hsc : ∀ i, Continuous fun y => F.walk.step (fun j => f j y - classMean G f j) i ^ 2 :=
      fun i => (continuous_stepAt G F hrc i).pow 2
    have e1 : ∑ i, F.mass i * ∫ y, F.walk.step (fun j => f j y - classMean G f j) i ^ 2 ∂G.probHaar
        = ∫ y, ∑ i, F.mass i * F.walk.step (fun j => f j y - classMean G f j) i ^ 2 ∂G.probHaar := by
      rw [integral_finsetSum _ fun i _ => (integrable_of_continuous G (hsc i)).const_mul _]
      exact Finset.sum_congr rfl fun i _ => (integral_const_mul _ _).symm
    have e2 : within G F f = ∫ y, ∑ j, F.mass j * (f j y - classMean G f j) ^ 2 ∂G.probHaar := by
      unfold within
      have hi : ∀ j ∈ (Finset.univ : Finset ι),
          Integrable (fun y => F.mass j * (f j y - classMean G f j) ^ 2) G.probHaar :=
        fun j _ => (integrable_of_continuous G ((hrc j).pow 2)).const_mul _
      rw [integral_finsetSum _ hi]
      exact Finset.sum_congr rfl fun j _ => (integral_const_mul _ _).symm
    rw [e1, e2]
    refine integral_mono
      (integrable_of_continuous G (continuous_finsetSum _ fun i _ => continuous_const.mul (hsc i)))
      (integrable_of_continuous G
        (continuous_finsetSum _ fun j _ => continuous_const.mul ((hrc j).pow 2))) fun y => ?_
    have h := walk_ip_step_le F.walk (fun j => f j y - classMean G f j)
    have a1 : F.walk.ip (F.walk.step fun j => f j y - classMean G f j)
          (F.walk.step fun j => f j y - classMean G f j)
        = ∑ i, F.mass i * F.walk.step (fun j => f j y - classMean G f j) i ^ 2 :=
      Finset.sum_congr rfl fun i _ => by rw [sq]; rfl
    have a2 : F.walk.ip (fun j => f j y - classMean G f j) (fun j => f j y - classMean G f j)
        = ∑ j, F.mass j * (f j y - classMean G f j) ^ 2 :=
      Finset.sum_congr rfl fun j _ => by rw [sq]; rfl
    rw [a1, a2] at h
    exact h
  exact hsum.trans (add_le_add hbet (mul_le_mul_of_nonneg_left hwit (sq_nonneg _)))

/-- **One rate for every observable, at the one-link rate `a`**: `max (4q/(q+1)²) a²`. -/
theorem holonomyStep_contracts_of_letter {β a : ℝ} (hL : LetterBound G β a) (hR : F.Ramanujan)
    {f : ι → G.El → ℝ} (hf : ∀ j, Continuous (f j))
    (h0 : ∑ j, F.mass j * classMean G f j = 0) :
    sqNorm G F (holonomyStep G F β f) ≤ max F.kappa (a ^ 2) * sqNorm G F f := by
  have h := holonomyStep_sq_le_of_letter G F hL hR hf h0
  rw [sqNorm_eq G F hf, mul_add]
  exact h.trans (add_le_add
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (between_nonneg G F f))
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (within_nonneg G F f)))

/-- The class route's rate at the one-link rate `a`. -/
def rateL (a : ℝ) : ℝ := max F.kappa (a ^ 2)

/-- **No worse than the floor**: for `a² ≤ ℓ²` the rate is at most `ClassClock.rate`. -/
theorem rateL_le_rate {β a : ℝ} (ha : a ^ 2 ≤ (1 - Real.exp (-(2 * β)) / linkZ G β) ^ 2) :
    rateL F a ≤ ClassClock.rate G F β :=
  max_le_max le_rfl ha

/-- **Up the icosian tower the rate is `a²`**: for every `a` with `a² > 0` there is a layer beyond which every
half-step family at the inert prime above 2 (norm `2^{2·5ⁿ}`) has rate `a²`. -/
theorem exists_layer_rateL_eq {a : ℝ} (ha : 0 < a ^ 2) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (ι : Type) [Fintype ι] (F : HalfStepFamily ι), F.q = 2 ^ (2 * 5 ^ n) →
      rateL F a = a ^ 2 := by
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (4 / a ^ 2) (by norm_num : (1 : ℝ) < 2)
  refine ⟨N, fun n hn ι _ F hq => max_eq_right ?_⟩
  have hq0 : 0 < F.q := by rw [hq]; positivity
  refine (IcosianTower.kappa_le_four_div F hq0).trans ?_
  have h1 : (2 : ℝ) ^ N ≤ (2 : ℝ) ^ (2 * 5 ^ n) := by
    apply pow_le_pow_right₀ (by norm_num)
    have : n < 5 ^ n := Nat.lt_pow_self (by norm_num)
    omega
  rw [hq]
  push_cast
  rw [div_le_iff₀ (by positivity)]
  have := (div_lt_iff₀ ha).1 hN
  nlinarith

end chain

/-! ## Wired into the class door: iterates, decay, and reading A at the letter rate -/

section door

open YangMills.ClassClock

variable {ι : Type*} [Fintype ι] (F : HalfStepFamily ι)

lemma kappa_nonneg : 0 ≤ F.kappa := by unfold HalfStepFamily.kappa; positivity

lemma rateL_nonneg (a : ℝ) : 0 ≤ rateL F a := le_trans (kappa_nonneg F) (le_max_left _ _)

/-- **`t` half-steps contract a mean-zero observable by `(max κ a²)ᵗ`.** -/
theorem sqNorm_iterate_le_of_letter {β a : ℝ} (hβ : 0 ≤ β) (hL : LetterBound G β a) (hR : F.Ramanujan)
    {f : ι → G.El → ℝ} (hf : ∀ j, Continuous (f j)) (h0 : wmean G F f = 0) (t : ℕ) :
    sqNorm G F ((holonomyStep G F β)^[t] f) ≤ rateL F a ^ t * sqNorm G F f := by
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
    have hstep := holonomyStep_contracts_of_letter G F hL hR hc hm
    calc sqNorm G F (holonomyStep G F β ((holonomyStep G F β)^[t] f))
        ≤ rateL F a * sqNorm G F ((holonomyStep G F β)^[t] f) := hstep
      _ ≤ rateL F a * (rateL F a ^ t * sqNorm G F f) := mul_le_mul_of_nonneg_left ih (rateL_nonneg F a)
      _ = rateL F a ^ (t + 1) * sqNorm G F f := by ring

/-- The rate is below one when `κ` and `a²` are. -/
lemma rateL_lt_one {a : ℝ} (hκ : F.kappa < 1) (ha : a ^ 2 < 1) : rateL F a < 1 := max_lt hκ ha

/-- The decay constant at the letter rate, `Δ = −½ log max(max κ a², ½)`. -/
def decayRateL (a : ℝ) : ℝ := -Real.log (max (rateL F a) (1 / 2)) / 2

lemma decayRateL_pos {a : ℝ} (hκ : F.kappa < 1) (ha : a ^ 2 < 1) : 0 < decayRateL F a := by
  have h1 : max (rateL F a) (1 / 2) < 1 := max_lt (rateL_lt_one F hκ ha) (by norm_num)
  have h0 : 0 < max (rateL F a) (1 / 2) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have := Real.log_neg h0 h1
  unfold decayRateL
  linarith

/-- **The letter's decay constant is at least the floor's**: for `a² ≤ ℓ²`, `decayRate ≤ decayRateL`. -/
theorem decayRate_le_decayRateL {β a : ℝ} (ha : a ^ 2 ≤ (1 - Real.exp (-(2 * β)) / linkZ G β) ^ 2) :
    decayRate G F β ≤ decayRateL F a := by
  have h0 : 0 < max (rateL F a) (1 / 2) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hle : max (rateL F a) (1 / 2) ≤ max (rate G F β) (1 / 2) :=
    max_le_max (rateL_le_rate G F ha) le_rfl
  have := Real.log_le_log h0 hle
  unfold decayRate decayRateL
  linarith

lemma rateL_pow_le_exp (a : ℝ) (t : ℕ) : rateL F a ^ t ≤ Real.exp (-decayRateL F a * t) ^ 2 := by
  have h0 : 0 < max (rateL F a) (1 / 2) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have e : Real.exp (-decayRateL F a * t) ^ 2 = max (rateL F a) (1 / 2) ^ t := by
    rw [← Real.exp_nat_mul, ← Real.exp_log h0, ← Real.exp_nat_mul]
    congr 1
    unfold decayRateL
    ring
  rw [e]
  exact pow_le_pow_left₀ (rateL_nonneg F a) (le_max_left _ _) t

/-- **The covariance after `t` half-steps decays at the letter rate**: `|⟨f, Sᵗ h⟩| ≤ c d exp(−Δ t)`. -/
theorem abs_pair_iterate_le_of_letter {β a : ℝ} (hβ : 0 ≤ β) (hL : LetterBound G β a) (hR : F.Ramanujan)
    {f h : ι → G.El → ℝ} (hf : ∀ j, Continuous (f j)) (hh : ∀ j, Continuous (h j)) (h0 : wmean G F h = 0)
    (t : ℕ) {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (hfc : sqNorm G F f ≤ c ^ 2) (hhd : sqNorm G F h ≤ d ^ 2) :
    |pair G F f ((holonomyStep G F β)^[t] h)| ≤ c * d * Real.exp (-decayRateL F a * t) := by
  have hsq : pair G F f ((holonomyStep G F β)^[t] h) ^ 2
      ≤ sqNorm G F f * (rateL F a ^ t * sqNorm G F h) :=
    (pair_sq_le G F hf (continuous_iterate G F β hh t)).trans
      (mul_le_mul_of_nonneg_left (sqNorm_iterate_le_of_letter G F hβ hL hR hh h0 t) (sqNorm_nonneg G F f))
  have hB : 0 ≤ c * d * Real.exp (-decayRateL F a * t) := mul_nonneg (mul_nonneg hc hd) (Real.exp_pos _).le
  have hc0 : 0 ≤ rateL F a ^ t * sqNorm G F h :=
    mul_nonneg (pow_nonneg (rateL_nonneg F a) t) (sqNorm_nonneg G F h)
  have key : pair G F f ((holonomyStep G F β)^[t] h) ^ 2 ≤ (c * d * Real.exp (-decayRateL F a * t)) ^ 2 := by
    calc pair G F f ((holonomyStep G F β)^[t] h) ^ 2
        ≤ sqNorm G F f * (rateL F a ^ t * sqNorm G F h) := hsq
      _ ≤ c ^ 2 * (rateL F a ^ t * sqNorm G F h) := mul_le_mul_of_nonneg_right hfc hc0
      _ ≤ c ^ 2 * (Real.exp (-decayRateL F a * t) ^ 2 * d ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (rateL_pow_le_exp F a t) hhd (sqNorm_nonneg G F h)
            (sq_nonneg _)) (sq_nonneg c)
      _ = (c * d * Real.exp (-decayRateL F a * t)) ^ 2 := by ring
  have hk2 : |pair G F f ((holonomyStep G F β)^[t] h)| ^ 2 ≤ (c * d * Real.exp (-decayRateL F a * t)) ^ 2 := by
    rw [sq_abs]; exact key
  exact (sq_le_sq₀ (abs_nonneg _) hB).mp hk2

open YM.RG YM.RG.History in
/-- **Reading A at the letter rate**: a class model on a Ramanujan family with `κ < 1` and a one-link rate `a² < 1`
at its coupling gives clustering of the reference-level theory at `Δ = −½ log max(max κ a², ½)`, never below the
floor's (`decayRate_le_decayRateL`). -/
theorem referenceClusters_of_classTime_letter {G : YM.Gauge} {A : History G} {ι : Type} [Fintype ι]
    {F : HalfStepFamily ι} (M : ClassTimeModel A F) (hR : F.Ramanujan) (hκ : F.kappa < 1) {a : ℝ}
    (hL : LetterBound G M.β a) (ha : a ^ 2 < 1) :
    0 < decayRateL F a ∧ A.ReferenceClusters (decayRateL F a) := by
  refine ⟨decayRateL_pos F hκ ha, 1, M.θ, ?_⟩
  intro N p X Y t Φ Ψ h1 h2 h3 h4 h5 h6 h7
  rw [M.time N p X Y t Φ Ψ h1 h2 h3 h4 h5 h6 h7]
  have key := abs_pair_iterate_le_of_letter G F M.hβ hL hR (M.enc_cont N p Φ) (M.cen_cont N p Ψ)
    (M.cen_mean N p Ψ) t (pow_nonneg M.hθ _) (pow_nonneg M.hθ _) (M.enc_size N p X Φ h1 h3 h5)
    (M.cen_size N p Y Ψ h2 h4 h6)
  calc |pair G F (M.enc N p Φ) ((holonomyStep G F M.β)^[t] (M.cen N p Ψ))|
      ≤ M.θ ^ X.card * M.θ ^ Y.card * Real.exp (-decayRateL F a * t) := key
    _ = 1 * M.θ ^ (X.card + Y.card) * Real.exp (-decayRateL F a * t) := by rw [pow_add]; ring

end door

/-! ## The best rate within a class is the top letter, given Peter–Weyl -/

/-- **`a` is above every nontrivial letter.** -/
def LetterSup (β a : ℝ) : Prop :=
  ∀ (d : ℕ) (R : RepLetter.Rep G d), d ≠ 0 → RepLetter.Irreducible R → (∃ h₀ : G.El, R.mat h₀ ≠ 1) →
    (RepLetter.num R β / linkZ G β) ^ 2 ≤ a ^ 2

/-- **Peter–Weyl for the kinetic step** (a named classical input, not in Mathlib): an `a ≥ 0` above every nontrivial
letter is a one-link rate. The matrix entries of the irreducible representations are complete in `L²`, and on each
the step is its numerator (`RepLetter.kinetic_rep_entry`). -/
def PeterWeylBound : Prop := ∀ β a : ℝ, 0 ≤ β → 0 ≤ a → LetterSup G β a → LetterBound G β a

/-- Every one-link rate is above every nontrivial letter (`letter_sq_le`). -/
theorem letterSup_of_letterBound {β a : ℝ} (hβ : 0 ≤ β) (h : LetterBound G β a) : LetterSup G β a :=
  fun _ R hd hirr ⟨_, hne⟩ => letter_sq_le R hβ h hd hirr hne

/-- **Under Peter–Weyl, the one-link rates are exactly the bounds of the letters**: the best rate within a class is
the top nontrivial letter. -/
theorem letterBound_iff (hPW : PeterWeylBound G) {β a : ℝ} (hβ : 0 ≤ β) (ha : 0 ≤ a) :
    LetterBound G β a ↔ LetterSup G β a :=
  ⟨letterSup_of_letterBound G hβ, hPW β a hβ ha⟩

end YangMills.HolonomyLetter
