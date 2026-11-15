import YMGap.HankelLattice
import YMGap.HankelGap

/-!
# The gap of a channel as a Hankel condition on the lattice correlator (2026-11-14)

`HankelLattice.lean` proves that the time correlator `C(n) = ⟨Tⁿ F, F⟩` of the submission's lattice law is a positive
kernel: `Σ xᵢ conj xⱼ C(nᵢ + nⱼ) ≥ 0`. In operator language that is `⟨u, u⟩ ≥ 0` for `u = Σ xᵢ T^{nᵢ} F`.

A gap in the channel of `F`, at rate `r` per lattice step, is the stronger positivity `⟨u, (1 − r² T²) u⟩ ≥ 0`:
no state that `F` reaches is transferred with a factor above `1/r`. Written with the correlator alone it is

  `Σᵢ Σⱼ xᵢ conj xⱼ (C(nᵢ + nⱼ) − r² C(nᵢ + nⱼ + 2)) ≥ 0`.

Two steps appear because the reflection used here is through a site hyperplane, which makes `T²` positive, not `T`.
This file states that condition for the lattice law (`HankelGapCondition`) and proves what follows from it there.
The thesis's Hankel criterion (`BrandtBridge.HankelGap.gap_iff_hankel`, copied unchanged as `YMGap/HankelGap.lean`)
is the statement that, for a transfer matrix, this test on every window is equivalent to the spectral gap.

## What is here

* `timeCorrelator_im_eq_zero`: the correlator is real on the half lattice.
* `timeCorrelator_sq_le`: Cauchy–Schwarz, `C(i + j)² ≤ C(2i) · C(2j)`.
* `HankelGapCondition β haar F a L r`: the gap condition at rate `r`, on the shifts that fit in the half lattice.
* `hankelGapCondition_zero`: it holds at `r = 0` (that is reflection positivity).
* `HankelGapCondition.mono`: a gap at rate `r` is a gap at every smaller rate.
* `HankelGapCondition.step`, `.even_decay`: `r² C(2k + 2) ≤ C(2k)`, hence `r^{2k} C(2k) ≤ C(0)`.
* `HankelGapCondition.decay`: **`|r|ⁿ |C(n)| ≤ C(0)`** for every `n = i + j` that fits: exponential decay of the
  correlator at the rate of the gap.
* `HankelGapCondition.thesis_form`: the condition implies that the thesis's shifted Hankel form, for the sequence
  `m ↦ C(2m)` with parameter `r²`, is nonnegative on every window that fits.
* `gap_iff_hankel_sq`: the thesis's criterion for the two-step transfer matrix `T²`, in exactly that form.

* `HankelGapCondition.correlator_zero_of_one_lt`: **on the torus the condition fails for `r² > 1`**. Time is
  periodic, so `C(2L) = C(0)`, and for an observable of the time-zero hyperplane the condition forces `C(0) = 0`.

## What is not here

The condition is a hypothesis, and on the submission's torus it is not satisfiable for `r² > 1` by a nonzero
observable of the time-zero hyperplane (the last item above): the correlator of a periodic lattice turns back up past
the midpoint. The condition is the right statement on a lattice with an open time direction, where the thesis's
criterion makes it equivalent to a spectral gap. On the torus the statement that holds is exponential clustering with
the torus distance; that is `YMGap/Clustering.lean` and `YMGap/TimeClustering.lean`.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills

open MeasureTheory
open scoped BigOperators ComplexConjugate

variable {g : GaugeGroup} {l : ℕ+} {L : ℕ}

/-! ## Two algebraic lemmas -/

/-- If `p + conj z · c + z · c + z · conj z · q` is a nonnegative real for every complex `z`, then `c` is real and
`c² ≤ p q`. -/
lemma im_eq_zero_and_sq_le (p q : ℝ) (c : ℂ)
    (h : ∀ z : ℂ, ∃ r : ℝ, 0 ≤ r ∧ (p : ℂ) + conj z * c + z * c + z * conj z * (q : ℂ) = (r : ℂ)) :
    c.im = 0 ∧ c.re ^ 2 ≤ p * q := by
  have him : c.im = 0 := by
    obtain ⟨r, -, hr⟩ := h 1
    have := congrArg Complex.im hr
    simp at this
    linarith
  refine ⟨him, ?_⟩
  have hquad : ∀ t : ℝ, 0 ≤ q * (t * t) + 2 * c.re * t + p := by
    intro t
    obtain ⟨r, hr0, hr⟩ := h (t : ℂ)
    have := congrArg Complex.re hr
    simp at this
    nlinarith
  have hd := discrim_le_zero hquad
  unfold discrim at hd
  nlinarith

lemma re_sub_sq_mul (r : ℝ) (z w : ℂ) : (z - (r : ℂ) ^ 2 * w).re = z.re - r ^ 2 * w.re := by
  rw [Complex.sub_re, ← Complex.ofReal_pow, Complex.re_ofReal_mul]

/-! ## Reality and Cauchy–Schwarz -/

section Positive

variable (hL : l.val = 2 * L) (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsInvInvariant]
  (β : ℝ) (F : Configuration g l → ℂ) (hF : Measurable F) (C : ℝ) (hC : ∀ U, ‖F U‖ ≤ C)
  (a : ℕ) (hdep : DependsOnSlab a F)

include hL hF hC hdep

/-- The positive form on two shifts `i`, `j` with coefficients `1`, `z`. -/
lemma timeCorrelator_two_point (i j : ℕ) (hi : a + i ≤ L) (hj : a + j ≤ L) (z : ℂ) :
    ∃ r : ℝ, 0 ≤ r ∧
      timeCorrelator β haar F (i + i) + conj z * timeCorrelator β haar F (i + j)
        + z * timeCorrelator β haar F (i + j) + z * conj z * timeCorrelator β haar F (j + j) = (r : ℂ) := by
  obtain ⟨r, hr0, hr⟩ := timeCorrelator_psd hL haar β F hF C hC a hdep
    (fun b : Bool => if b then j else i) (fun b => by cases b <;> simpa)
    (fun b : Bool => if b then z else 1)
  refine ⟨r, hr0, ?_⟩
  rw [← hr]
  simp [add_comm j i]
  ring

lemma timeCorrelator_im_and_sq (i j : ℕ) (hi : a + i ≤ L) (hj : a + j ≤ L) :
    (timeCorrelator β haar F (i + j)).im = 0 ∧
      (timeCorrelator β haar F (i + j)).re ^ 2
        ≤ (timeCorrelator β haar F (i + i)).re * (timeCorrelator β haar F (j + j)).re := by
  obtain ⟨p, -, hp⟩ := timeCorrelator_even_nonneg hL haar β F hF C hC a hdep i hi
  obtain ⟨q, -, hq⟩ := timeCorrelator_even_nonneg hL haar β F hF C hC a hdep j hj
  have key := im_eq_zero_and_sq_le p q (timeCorrelator β haar F (i + j)) fun z => by
    obtain ⟨r, hr0, hr⟩ := timeCorrelator_two_point hL haar β F hF C hC a hdep i j hi hj z
    exact ⟨r, hr0, by rw [← hr, hp, hq]⟩
  rw [hp, hq, Complex.ofReal_re, Complex.ofReal_re]
  exact key

/-- **The correlator is real** at every `n = i + j` with `a + i ≤ L` and `a + j ≤ L`. -/
theorem timeCorrelator_im_eq_zero (i j : ℕ) (hi : a + i ≤ L) (hj : a + j ≤ L) :
    (timeCorrelator β haar F (i + j)).im = 0 :=
  (timeCorrelator_im_and_sq hL haar β F hF C hC a hdep i j hi hj).1

/-- **Cauchy–Schwarz for the correlator**: `C(i + j)² ≤ C(2i) · C(2j)`. -/
theorem timeCorrelator_sq_le (i j : ℕ) (hi : a + i ≤ L) (hj : a + j ≤ L) :
    (timeCorrelator β haar F (i + j)).re ^ 2
      ≤ (timeCorrelator β haar F (i + i)).re * (timeCorrelator β haar F (j + j)).re :=
  (timeCorrelator_im_and_sq hL haar β F hF C hC a hdep i j hi hj).2

end Positive

/-! ## The gap condition -/

/-- **The Hankel gap condition** for the channel of `F` at rate `r` per lattice step: for every finite family of
time shifts `n` that fits in the half lattice (`a + nᵢ + 1 ≤ L`) and every complex `x`,

  `Σᵢ Σⱼ xᵢ conj xⱼ (C(nᵢ + nⱼ) − r² C(nᵢ + nⱼ + 2))`

is a nonnegative real number. In operator language: `⟨u, (1 − r² T²) u⟩ ≥ 0` for `u = Σ xᵢ T^{nᵢ} F`. With
`r = e^{aΔ}` it says that every state `F` reaches has energy at least `Δ`. -/
def HankelGapCondition (β : ℝ) (haar : Measure g.image) (F : Configuration g l → ℂ) (a L : ℕ) (r : ℝ) :
    Prop :=
  ∀ (m : ℕ) (n : Fin m → ℕ), (∀ i, a + n i + 1 ≤ L) → ∀ x : Fin m → ℂ,
    ∃ ρ : ℝ, 0 ≤ ρ ∧
      ∑ i : Fin m, ∑ j : Fin m, x i * conj (x j) *
        (timeCorrelator β haar F (n i + n j)
          - (r : ℂ) ^ 2 * timeCorrelator β haar F (n i + n j + 2)) = (ρ : ℂ)

section Condition

variable (hL : l.val = 2 * L) (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsInvInvariant]
  (β : ℝ) (F : Configuration g l → ℂ) (hF : Measurable F) (C : ℝ) (hC : ∀ U, ‖F U‖ ≤ C)
  (a : ℕ) (hdep : DependsOnSlab a F)

include hL hF hC hdep in
/-- **At `r = 0` the condition is reflection positivity**, and holds. -/
theorem hankelGapCondition_zero : HankelGapCondition β haar F a L 0 := by
  intro m n hn x
  obtain ⟨ρ, hρ, h⟩ := timeCorrelator_psd hL haar β F hF C hC a hdep n
    (fun i => by have := hn i; omega) x
  refine ⟨ρ, hρ, ?_⟩
  rw [← h]
  simp

include hL hF hC hdep in
/-- **A gap at rate `r` is a gap at every smaller rate.** -/
theorem HankelGapCondition.mono {r s : ℝ} (h : HankelGapCondition β haar F a L r) (hs : s ^ 2 ≤ r ^ 2) :
    HankelGapCondition β haar F a L s := by
  intro m n hn x
  obtain ⟨ρ₁, h₁, e₁⟩ := timeCorrelator_psd hL haar β F hF C hC a hdep n
    (fun i => by have := hn i; omega) x
  obtain ⟨ρ₂, h₂, e₂⟩ := h m n hn x
  by_cases hr : r ^ 2 = 0
  · have hs0 : s ^ 2 = 0 := le_antisymm (hr ▸ hs) (sq_nonneg s)
    refine ⟨ρ₁, h₁, ?_⟩
    rw [← e₁]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← Complex.ofReal_pow, hs0]
    simp
  · set t : ℝ := s ^ 2 / r ^ 2 with ht
    have hrpos : 0 < r ^ 2 := lt_of_le_of_ne (sq_nonneg r) (Ne.symm hr)
    have ht0 : 0 ≤ t := div_nonneg (sq_nonneg s) (sq_nonneg r)
    have ht1 : t ≤ 1 := (div_le_one hrpos).mpr hs
    have hrc : (r : ℂ) ^ 2 ≠ 0 := by
      rw [← Complex.ofReal_pow]
      exact Complex.ofReal_ne_zero.mpr hr
    have hts : (s : ℂ) ^ 2 = (t : ℂ) * (r : ℂ) ^ 2 := by
      rw [ht, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_pow, div_mul_cancel₀ _ hrc]
    refine ⟨(1 - t) * ρ₁ + t * ρ₂,
      add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) h₁) (mul_nonneg ht0 h₂), ?_⟩
    rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul, ← e₁, ← e₂, Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hts]
    push_cast
    ring

end Condition

section Consequences

variable {haar : Measure g.image} {β : ℝ} {F : Configuration g l → ℂ} {a : ℕ}

/-- One step of decay: `r² C(2k + 2) ≤ C(2k)`. -/
theorem HankelGapCondition.step {r : ℝ} (h : HankelGapCondition β haar F a L r) (k : ℕ)
    (hk : a + k + 1 ≤ L) :
    r ^ 2 * (timeCorrelator β haar F (k + k + 2)).re ≤ (timeCorrelator β haar F (k + k)).re := by
  obtain ⟨ρ, hρ, hsum⟩ := h 1 (fun _ => k) (fun _ => hk) (fun _ => 1)
  simp only [Fin.sum_univ_one, map_one, one_mul] at hsum
  have hre := congrArg Complex.re hsum
  rw [re_sub_sq_mul, Complex.ofReal_re] at hre
  linarith

/-- **Decay of the even correlators**: `r^{2k} C(2k) ≤ C(0)`. -/
theorem HankelGapCondition.even_decay {r : ℝ} (h : HankelGapCondition β haar F a L r) (k : ℕ)
    (hk : a + k ≤ L) :
    (r ^ 2) ^ k * (timeCorrelator β haar F (k + k)).re ≤ (timeCorrelator β haar F 0).re := by
  induction k with
  | zero => simp
  | succ k ih =>
      have h1 := h.step k (by omega)
      have h2 := ih (by omega)
      have h3 : (0 : ℝ) ≤ (r ^ 2) ^ k := pow_nonneg (sq_nonneg r) k
      have e : k + 1 + (k + 1) = k + k + 2 := by ring
      rw [e, pow_succ]
      calc (r ^ 2) ^ k * r ^ 2 * (timeCorrelator β haar F (k + k + 2)).re
          = (r ^ 2) ^ k * (r ^ 2 * (timeCorrelator β haar F (k + k + 2)).re) := by ring
        _ ≤ (r ^ 2) ^ k * (timeCorrelator β haar F (k + k)).re := mul_le_mul_of_nonneg_left h1 h3
        _ ≤ _ := h2

/-- **Exponential decay of the correlator at the rate of the gap**: `|r|ⁿ · |C(n)| ≤ C(0)` for `n = i + j` with
`a + i ≤ L` and `a + j ≤ L`. -/
theorem HankelGapCondition.decay [IsProbabilityMeasure haar] [haar.IsInvInvariant] {r : ℝ}
    (h : HankelGapCondition β haar F a L r) (hL : l.val = 2 * L) (hF : Measurable F) (C : ℝ)
    (hC : ∀ U, ‖F U‖ ≤ C) (hdep : DependsOnSlab a F) (i j : ℕ) (hi : a + i ≤ L) (hj : a + j ≤ L) :
    |r| ^ (i + j) * |(timeCorrelator β haar F (i + j)).re| ≤ (timeCorrelator β haar F 0).re := by
  have hcs := timeCorrelator_sq_le hL haar β F hF C hC a hdep i j hi hj
  obtain ⟨p, hp0, hp⟩ := timeCorrelator_even_nonneg hL haar β F hF C hC a hdep i hi
  obtain ⟨q, hq0, hq⟩ := timeCorrelator_even_nonneg hL haar β F hF C hC a hdep j hj
  have hi' := h.even_decay i hi
  have hj' := h.even_decay j hj
  rw [hp, hq, Complex.ofReal_re, Complex.ofReal_re] at hcs
  rw [hp, Complex.ofReal_re] at hi'
  rw [hq, Complex.ofReal_re] at hj'
  have hri : (0 : ℝ) ≤ (r ^ 2) ^ i := pow_nonneg (sq_nonneg r) i
  have hrj : (0 : ℝ) ≤ (r ^ 2) ^ j := pow_nonneg (sq_nonneg r) j
  have hB : 0 ≤ (r ^ 2) ^ j * q := mul_nonneg hrj hq0
  have hc0 : 0 ≤ (timeCorrelator β haar F 0).re := (mul_nonneg hri hp0).trans hi'
  have hsq : (|r| ^ (i + j) * |(timeCorrelator β haar F (i + j)).re|) ^ 2
      ≤ (timeCorrelator β haar F 0).re ^ 2 := by
    have e1 : |r| ^ (i + j) * |(timeCorrelator β haar F (i + j)).re|
        = |r ^ (i + j) * (timeCorrelator β haar F (i + j)).re| := by
      rw [abs_mul, abs_pow]
    rw [e1, sq_abs]
    calc (r ^ (i + j) * (timeCorrelator β haar F (i + j)).re) ^ 2
        = (r ^ 2) ^ i * (r ^ 2) ^ j * (timeCorrelator β haar F (i + j)).re ^ 2 := by ring
      _ ≤ (r ^ 2) ^ i * (r ^ 2) ^ j * (p * q) :=
          mul_le_mul_of_nonneg_left hcs (mul_nonneg hri hrj)
      _ = (r ^ 2) ^ i * p * ((r ^ 2) ^ j * q) := by ring
      _ ≤ (timeCorrelator β haar F 0).re * (timeCorrelator β haar F 0).re :=
          mul_le_mul hi' hj' hB hc0
      _ = (timeCorrelator β haar F 0).re ^ 2 := by ring
  exact (abs_le_of_sq_le_sq' hsq hc0).2

/-- **The condition gives the thesis's Hankel form.** For the sequence `m ↦ C(2m)` and the parameter `r²`, the
shifted Hankel form of `BrandtBridge.HankelGap.gap_iff_hankel` is nonnegative on every window that fits in the half
lattice. -/
theorem HankelGapCondition.thesis_form {r : ℝ} (h : HankelGapCondition β haar F a L r) (N : ℕ)
    (hN : a + 2 * N ≤ L + 1) (y : Fin N → ℝ) :
    0 ≤ ∑ i : Fin N, ∑ j : Fin N, y i * y j *
      ((r ^ 2) ^ ((i : ℕ) + j) * (timeCorrelator β haar F (2 * ((i : ℕ) + j))).re
        - (r ^ 2) ^ ((i : ℕ) + j + 1) * (timeCorrelator β haar F (2 * ((i : ℕ) + j + 1))).re) := by
  obtain ⟨ρ, hρ, hsum⟩ := h N (fun i => 2 * i.val) (fun i => by have := i.2; omega)
    (fun i => ((y i * r ^ (2 * i.val) : ℝ) : ℂ))
  have hre := congrArg Complex.re hsum
  rw [Complex.ofReal_re] at hre
  have key : ∑ i : Fin N, ∑ j : Fin N, y i * y j *
      ((r ^ 2) ^ ((i : ℕ) + j) * (timeCorrelator β haar F (2 * ((i : ℕ) + j))).re
        - (r ^ 2) ^ ((i : ℕ) + j + 1) * (timeCorrelator β haar F (2 * ((i : ℕ) + j + 1))).re) = ρ := by
    rw [← hre, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e1 : 2 * i.val + 2 * j.val = 2 * (i.val + j.val) := by ring
    have e2 : 2 * i.val + 2 * j.val + 2 = 2 * (i.val + j.val + 1) := by ring
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.re_ofReal_mul, re_sub_sq_mul, e2, e1]
    ring
  rw [key]
  exact hρ

/-! ## The condition on a torus -/

lemma nsmul_card_timeStep : l.val • timeStep l = 0 := by
  funext k
  by_cases hk : k = timeAxis
  · subst hk
    simp [timeStep]
  · simp [timeStep, Pi.single_eq_of_ne hk]

lemma shiftTime_card (U : Configuration g l) : shiftTime l.val U = U := by
  unfold shiftTime
  rw [nsmul_card_timeStep, shiftConfig_zero]

lemma shiftTime_zero (U : Configuration g l) : shiftTime 0 U = U := by
  unfold shiftTime
  rw [zero_nsmul, shiftConfig_zero]

/-- **On the torus the condition cannot hold with `r² > 1`.** Time is periodic, so `C(2L) = C(0)`. For an observable
of the time-zero hyperplane the window reaches `2L`, the decay gives `r^{2L} C(2L) ≤ C(0)`, and that forces
`C(0) = 0`. The condition belongs to a lattice with an open time direction; on the torus the correlator turns back up
past the midpoint. -/
theorem HankelGapCondition.correlator_zero_of_one_lt [IsProbabilityMeasure haar] [haar.IsInvInvariant]
    {r : ℝ} (h : HankelGapCondition β haar F 0 L r) (hr : 1 < r ^ 2) (hL : l.val = 2 * L)
    (hF : Measurable F) (C : ℝ) (hC : ∀ U, ‖F U‖ ≤ C) (hdep : DependsOnSlab 0 F) :
    timeCorrelator β haar F 0 = 0 := by
  obtain ⟨p, hp0, hp⟩ := timeCorrelator_even_nonneg hL haar β F hF C hC 0 hdep 0 (by omega)
  have hp' : timeCorrelator β haar F 0 = (p : ℂ) := hp
  have hd := h.even_decay L (by omega)
  have hper : timeCorrelator β haar F (L + L) = timeCorrelator β haar F 0 := by
    have e : L + L = l.val := by omega
    unfold timeCorrelator
    simp only [e, shiftTime_card, shiftTime_zero]
  have hLpos : L ≠ 0 := by
    have := l.pos
    omega
  have hpow : 1 < (r ^ 2) ^ L := one_lt_pow₀ hr hLpos
  rw [hper, hp', Complex.ofReal_re] at hd
  have hle : p ≤ 0 := by
    by_contra hpos
    push Not at hpos
    nlinarith [mul_pos (sub_pos.mpr hpow) hpos]
  rw [hp', le_antisymm hle hp0, Complex.ofReal_zero]

end Consequences

/-! ## The thesis's criterion, for the two-step transfer matrix -/

section Operator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

open scoped InnerProductSpace

omit [FiniteDimensional ℝ E] in
lemma isSymmetric_sq {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric) : (T ^ 2).IsSymmetric := by
  intro x y
  rw [pow_two, Module.End.mul_apply, Module.End.mul_apply, hT (T x) y, hT x (T y)]

/-- **The thesis's Hankel criterion for `T²`.** For a symmetric `T` on a finite-dimensional real inner product space
and any `v`: every eigenvalue of `T²` whose eigenvector `v` meets is at most `1/r²`, iff the shifted Hankel form of
`m ↦ ⟪v, T^{2m} v⟫` with parameter `r²` is nonnegative on every window. The form is the one in
`HankelGapCondition.thesis_form`, with `⟪v, T^{2m} v⟫` in place of the lattice correlator `C(2m)`. -/
theorem gap_iff_hankel_sq {n : ℕ} (hn : Module.finrank ℝ E = n) {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric)
    (v : E) (r : ℝ) :
    (∀ k, ⟪(isSymmetric_sq hT).eigenvectorBasis hn k, v⟫_ℝ ≠ 0 →
        (isSymmetric_sq hT).eigenvalues hn k * r ^ 2 ≤ 1) ↔
    ∀ (N : ℕ) (x : Fin N → ℝ), 0 ≤ ∑ i : Fin N, ∑ j : Fin N, x i * x j *
      ((r ^ 2) ^ ((i : ℕ) + j) * ⟪v, (T ^ (2 * ((i : ℕ) + j))) v⟫_ℝ
        - (r ^ 2) ^ ((i : ℕ) + j + 1) * ⟪v, (T ^ (2 * ((i : ℕ) + j + 1))) v⟫_ℝ) := by
  have h := BrandtBridge.HankelGap.gap_iff_hankel hn (isSymmetric_sq hT) v (r ^ 2)
  simp only [← pow_mul] at h ⊢
  exact h

end Operator

end YangMills
