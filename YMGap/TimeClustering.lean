import YMGap.Clustering
import YMGap.PlaquetteCount
import YMGap.HankelLattice

/-!
# Exponential clustering in the time direction, at strong coupling, uniformly in the volume (2026-11-14)

The clustering theorem of `Clustering.lean`, with the time distance on the torus as potential and explicit
constants. Write `δ = e^{4|β|} − 1`. Then for every lattice size `l` and every probability `haar`:

* `time_clustering`: if `A` reads a finite set `X` of links at time distance at least `m` from the hyperplane
  `t = 0`, and `B` reads links based at time zero, then
  `‖⟨A B⟩ − ⟨A⟩⟨B⟩‖ ≤ 2 ‖A‖ ‖B‖ (63 δ)ᵐ (1 + 1/21)^{6 |X|}`.
* `timeCorrelator_connected_bound`: for an observable `F` of finitely many spatial links at time zero, the connected
  time correlator satisfies `‖C(n) − ⟨F⟩ conj⟨F⟩‖ ≤ 2 ‖F‖² (63 δ)^{min(n, l − n)} (1 + 1/21)^{6 |X₀|}`.

The bounds decay when `63 δ < 1`, that is `|β| < log(1 + 1/63) / 4 ≈ 3.9 · 10⁻³`. The exponent `min(n, l − n)` is
the distance on the torus: the correlator of a periodic lattice decays from both sides.

This is the finite-volume content of a mass gap at strong coupling: exponential decay of connected correlations at a
rate and with constants that do not depend on the lattice size. The plaquette counts 6 and 21 are the true ones in
four dimensions (`PlaquetteCount.lean`); the factor 3 in `63 = 3 · 21` and the one-plaquette-at-a-time recursion still
leave the admissible range below the true radius of the strong-coupling expansion.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills

open MeasureTheory
open scoped BigOperators ComplexConjugate

variable {g : GaugeGroup} {l : ℕ+}

/-! ## The time distance on the torus -/

/-- The distance in time, on the torus, of a site from the hyperplane `t = 0`. -/
def siteDist (x : Site l) : ℕ := min (timeVal x) (l.val - timeVal x)

/-- The time distance of a link: that of its base site. -/
def timeDist (e : Site l × Axis) : ℕ := siteDist e.1

/-- A unit step changes the time coordinate by zero, by one, or wraps it from `l − 1` to `0`. -/
lemma timeVal_add_single (x : Site l) (k : Axis) :
    timeVal (x + Pi.single k 1) = timeVal x ∨ timeVal (x + Pi.single k 1) = timeVal x + 1 ∨
      (timeVal x + 1 = l.val ∧ timeVal (x + Pi.single k 1) = 0) := by
  by_cases hk : k = timeAxis
  · subst hk
    by_cases h : timeVal x + 1 < l.val
    · right
      left
      exact timeVal_add_timeStep x h
    · right
      right
      have hlt := timeVal_lt x
      have h' : timeVal x + 1 = l.val := by omega
      refine ⟨h', ?_⟩
      unfold timeVal at h' ⊢
      have hcoord : (x + (Pi.single timeAxis 1 : Site l)) timeAxis = x timeAxis + 1 := by simp
      rw [hcoord, ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod, h', Nat.mod_self]
  · left
    exact timeVal_add_single_of_ne x hk

lemma siteDist_step (x : Site l) (k : Axis) :
    siteDist (x + Pi.single k 1) ≤ siteDist x + 1 ∧ siteDist x ≤ siteDist (x + Pi.single k 1) + 1 := by
  unfold siteDist
  have hlt := timeVal_lt x
  have hlt' := timeVal_lt (x + Pi.single k 1)
  rcases timeVal_add_single x k with h | h | ⟨h1, h2⟩
  · rw [h]
    omega
  · rw [h] at hlt' ⊢
    omega
  · rw [h2]
    omega

/-- **The time distance changes by at most one across a plaquette.** -/
lemma timeDist_plaq (p : Site l × Directions) :
    ∀ e ∈ plaqLinks p, ∀ e' ∈ plaqLinks p, timeDist e ≤ timeDist e' + 1 := by
  have hi : p.2.val.1 ≠ timeAxis := Directions.fst_ne_time p.2
  have h1 : siteDist (p.1 + Pi.single p.2.val.1 1) = siteDist p.1 := by
    unfold siteDist
    rw [timeVal_add_single_of_ne p.1 hi]
  have h2 := siteDist_step p.1 p.2.val.2
  intro e he e' he'
  simp only [plaqLinks, Finset.mem_insert, Finset.mem_singleton] at he he'
  rcases he with rfl | rfl | rfl | rfl <;> rcases he' with rfl | rfl | rfl | rfl <;>
    simp only [timeDist, h1] <;> omega

lemma timeDist_eq_zero {e : Site l × Axis} (h : timeVal e.1 = 0) : timeDist e = 0 := by
  unfold timeDist siteDist
  rw [h]
  simp

/-! ## Explicit constants -/

lemma one_add_pow_le_three : (1 + 1 / 21 : ℝ) ^ 21 ≤ 3 := by
  have h1 : (1 + 1 / 21 : ℝ) ≤ Real.exp (1 / 21) := by
    have := Real.add_one_le_exp (1 / 21 : ℝ)
    linarith
  have h2 : (1 + 1 / 21 : ℝ) ^ 21 ≤ Real.exp (1 / 21) ^ 21 :=
    pow_le_pow_left₀ (by norm_num) h1 21
  have h3 : Real.exp (1 / 21) ^ 21 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]
    norm_num
  exact h2.trans (by rw [h3]; exact Real.exp_one_lt_three.le)

lemma rec_arith (δ P : ℝ) (hδ : 0 ≤ δ) (hP : P ≤ 3) :
    63 * δ + δ * P ≤ 63 * δ * (1 + 1 / 21) := by
  nlinarith [mul_le_mul_of_nonneg_left hP hδ]

/-! ## Clustering in time -/

section

variable (haar : Measure g.image) [IsProbabilityMeasure haar] (β : ℝ)

/-- **Exponential clustering in the time direction at strong coupling, uniformly in the volume.** If `A` reads only
a finite set `X` of links at time distance at least `m` from the hyperplane `t = 0`, and `B` reads only links based
at time zero, then under `wilsonLaw g l β haar`

  `‖⟨A B⟩ − ⟨A⟩⟨B⟩‖ ≤ 2 · cA · cB · (63 (e^{4|β|} − 1))ᵐ · (1 + 1/21)^{6 |X|}`. -/
theorem time_clustering (X : Finset (Site l × Axis)) (m : ℕ) (hX : ∀ e ∈ X, m ≤ timeDist e)
    (A B : Configuration g l → ℂ) (hA : Measurable A) (hB : Measurable B) (cA cB : ℝ)
    (hAb : ∀ U, ‖A U‖ ≤ cA) (hBb : ∀ U, ‖B U‖ ≤ cB)
    (hAdep : ∀ U V : Configuration g l, (∀ e ∈ X, U e = V e) → A U = A V)
    (hBdep : ∀ U V : Configuration g l, (∀ e : Site l × Axis, timeVal e.1 = 0 → U e = V e) → B U = B V) :
    ‖∫ U : Configuration g l, A U * B U ∂wilsonLaw g l β haar
        - (∫ U : Configuration g l, A U ∂wilsonLaw g l β haar)
          * ∫ U : Configuration g l, B U ∂wilsonLaw g l β haar‖
      ≤ 2 * cA * cB * (63 * (Real.exp (4 * |β|) - 1)) ^ m * (1 + 1 / 21 : ℝ) ^ (6 * X.card) := by
  have hδ : 0 ≤ Real.exp (4 * |β|) - 1 := sub_nonneg.mpr (Real.one_le_exp (by positivity))
  have hθ : (1 : ℝ) ≤ 1 + 1 / 21 := by norm_num
  have hcA : 0 ≤ cA := (norm_nonneg _).trans (hAb fun _ => 1)
  have hcB : 0 ≤ cB := (norm_nonneg _).trans (hBb fun _ => 1)
  have h := covariance_bound haar β timeDist timeDist_plaq 21 card_meeting_le (1 + 1 / 21)
    (63 * (Real.exp (4 * |β|) - 1)) hθ (by positivity)
    (rec_arith _ _ hδ one_add_pow_le_three) X m hX A B hA hB cA cB hAb hBb hAdep
    (fun U V hUV => hBdep U V fun e he => hUV e (timeDist_eq_zero he))
  refine h.trans ?_
  have hpow : (1 + 1 / 21 : ℝ) ^ (touch Finset.univ X).card ≤ (1 + 1 / 21 : ℝ) ^ (6 * X.card) :=
    pow_le_pow_right₀ hθ (card_touch_univ_le X)
  exact mul_le_mul_of_nonneg_left hpow (by positivity)

/-! ## The connected time correlator -/

lemma reflectSite_of_timeVal_eq_zero {x : Site l} (h : timeVal x = 0) : reflectSite x = x := by
  have h0 : x timeAxis = 0 := (ZMod.val_eq_zero _).mp h
  unfold reflectSite
  rw [h0, neg_zero, ← h0, Function.update_eq_self]

/-- **The connected time correlator decays exponentially in the torus distance, uniformly in the volume.** Let `F`
read only a finite set `X₀` of spatial links at time zero. Then for `n < l`

  `‖C(n) − ⟨F⟩ · conj ⟨F⟩‖ ≤ 2 · C² · (63 (e^{4|β|} − 1))^{min(n, l − n)} · (1 + 1/21)^{6 |X₀|}`. -/
theorem timeCorrelator_connected_bound (X₀ : Finset (Site l × Axis))
    (hX₀ : ∀ e ∈ X₀, timeVal e.1 = 0 ∧ e.2 ≠ timeAxis)
    (F : Configuration g l → ℂ) (hF : Measurable F) (C : ℝ) (hC : ∀ U, ‖F U‖ ≤ C)
    (hdep : ∀ U V : Configuration g l, (∀ e ∈ X₀, U e = V e) → F U = F V)
    (n : ℕ) (hn : n < l.val) :
    ‖timeCorrelator β haar F n
        - (∫ U : Configuration g l, F U ∂wilsonLaw g l β haar)
          * conj (∫ U : Configuration g l, F U ∂wilsonLaw g l β haar)‖
      ≤ 2 * C * C * (63 * (Real.exp (4 * |β|) - 1)) ^ (min n (l.val - n))
        * (1 + 1 / 21 : ℝ) ^ (6 * X₀.card) := by
  have hδ : 0 ≤ Real.exp (4 * |β|) - 1 := sub_nonneg.mpr (Real.one_le_exp (by positivity))
  have hθ : (1 : ℝ) ≤ 1 + 1 / 21 := by norm_num
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC fun _ => 1)
  -- the translated support
  set X : Finset (Site l × Axis) := X₀.image fun e => (e.1 + n • timeStep l, e.2) with hXdef
  have hX : ∀ e ∈ X, min n (l.val - n) ≤ timeDist e := by
    intro e he
    obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp he
    have h0 := (hX₀ e₀ he₀).1
    have hval : timeVal (e₀.1 + n • timeStep l) = n := by
      rw [timeVal_add_nsmul e₀.1 n (by omega), h0, zero_add]
    show min n (l.val - n) ≤ siteDist (e₀.1 + n • timeStep l)
    unfold siteDist
    rw [hval]
  have hbound := time_clustering haar β X (min n (l.val - n)) hX (fun U => F (shiftTime n U))
    (fun U => conj (F U)) (hF.comp (measurable_shiftTime n))
    (Complex.continuous_conj.measurable.comp hF) C C (fun U => hC _)
    (fun U => by rw [RCLike.norm_conj]; exact hC U)
    (fun U V hUV => hdep _ _ fun e he =>
      hUV (e.1 + n • timeStep l, e.2) (Finset.mem_image.mpr ⟨e, he, rfl⟩))
    (fun U V hUV => by
      show conj (F U) = conj (F V)
      rw [hdep U V fun e he => hUV e (hX₀ e he).1])
  -- identify the three integrals
  have hrefl : ∀ U : Configuration g l, F (reflectConfig U) = F U := fun U =>
    hdep _ _ fun e he => by
      obtain ⟨x, i⟩ := e
      have h := hX₀ (x, i) he
      rw [reflectConfig_spatial U x h.2, reflectSite_of_timeVal_eq_zero h.1]
  have e1 : ∫ U : Configuration g l, F (shiftTime n U) * conj (F U) ∂wilsonLaw g l β haar
      = timeCorrelator β haar F n := by
    unfold timeCorrelator
    simp_rw [hrefl]
  have e2 : ∫ U : Configuration g l, F (shiftTime n U) ∂wilsonLaw g l β haar
      = ∫ U : Configuration g l, F U ∂wilsonLaw g l β haar :=
    integral_wilsonLaw_shiftConfig β haar (n • timeStep l) F hF
  have e3 : ∫ U : Configuration g l, conj (F U) ∂wilsonLaw g l β haar
      = conj (∫ U : Configuration g l, F U ∂wilsonLaw g l β haar) := integral_conj
  rw [e1, e2, e3] at hbound
  refine hbound.trans ?_
  have hcard : X.card ≤ X₀.card := Finset.card_image_le
  have hpow : (1 + 1 / 21 : ℝ) ^ (6 * X.card) ≤ (1 + 1 / 21 : ℝ) ^ (6 * X₀.card) :=
    pow_le_pow_right₀ hθ (Nat.mul_le_mul_left 6 hcard)
  exact mul_le_mul_of_nonneg_left hpow (by positivity)

end

end YangMills
