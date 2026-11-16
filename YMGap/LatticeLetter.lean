import Mathlib
import YM.Gauge.MatrixGroup

/-!
# The lattice letter: the weight of one unit of flux on one link (2026-11-16)

## Where this comes from

*The Hawking–Page transition at weak coupling* (hexagon:2611.00175v1, §2) counts open letters, each with a weight
`x^E`, and then imposes Gauss's law. `YMGap/HolonomyTrace.lean` turns the outcome (a trace `Dominated` by a
confined holonomy integral) into a gap equal to the lowest letter energy; `YMGap/SliceGaussLaw.lean` proves Gauss's
law for the submission's transfer kernel. What the lattice still lacked was the letter itself.

In the transfer kernel (`YM/Slice/Hamilton.lean`, `transition`) every spatial link of a slice contributes one
kinetic factor `exp(−β · price g)`, where `g` is the temporal plaquette through the link and
`price g = 1 − Re tr g / d` (`YM/Gauge/MatrixGroup.lean`). The submission has no character expansion, so the
letter is defined here from that one-link weight alone, for any gauge group:

  `linkZ β = ∫ exp(−β · price g) dg`       (the vacuum: no flux on the link),
  `letter β = ⟨Re tr g / d⟩_β = 1 − ⟨price⟩_β`  (the mean of the normalised trace in the one-link measure).

## What is here

* `linkWeight`, with `linkWeight_inv`, `linkWeight_conj` (it is a class function, invariant under inversion),
  `linkWeight_le_one`, `exp_le_linkWeight` (`e^{−2β} ≤ w ≤ 1` for `β ≥ 0`).
* `linkZ`, `linkZ_pos`, `linkZ_le_one`, `exp_le_linkZ`.
* `letter`, **`letter_mem`** (`−1 ≤ letter β ≤ 1`), `letter_zero` (at `β = 0` it is the Haar mean of the normalised
  trace), and **`abs_letter_sub_le`**: `|letter β − letter 0| ≤ 2 (e^{2β} − 1)` for `β ≥ 0`.
* `linkMatrix β = ∫ w_β(g) ρ(g) dg` (`ρ` the defining representation), **`linkMatrix_comm`** (it commutes with the
  representation) and **`trace_linkMatrix`**: its trace is `d · linkZ β · letter β`.
* `ScalarCommutant G`: only the scalars commute with the defining representation (Schur's lemma for an irreducible
  one; a hypothesis here, proved for a one-dimensional representation in `scalarCommutant_of_dim_one`).
  **`linkMatrix_eq`**: then `linkMatrix β = linkZ β · letter β · 1`.
* **`kinetic_one`**, **`kinetic_entry`**: for the one-link kinetic step `(K f)(h) = ∫ w_β(h g⁻¹) f(g) dg`,
  `K 1 = linkZ β` and, under `ScalarCommutant`, `K ρ_{ij} = linkZ β · letter β · ρ_{ij}`. Every matrix entry of a
  link is an eigenfunction, with eigenvalue `letter β` relative to the vacuum: one unit of fundamental flux on one
  link survives one time step with weight `letter β`.

## What is not here

* `HolonomyTrace.Dominated`. By Gauss's law flux must close into loops, so the smallest excitation of the full
  kernel is a plaquette of four links, of weight `letter⁴` per time step; the count of such loops over the spatial
  lattice (a polymer expansion) is not here.
* The sharp small-`β` constant (`β/(2N²)` for `SU(N)`): it needs `∫ |tr g|²`, which a general group does not give.
  The bound here is of order `β`.
* The identification of `letter` with a ratio of Bessel functions (`I₂/I₁` for `SU(2)`, `I₁/I₀` for `U(1)`;
  `YMGap/WilsonBessel.lean` has the series).
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.LatticeLetter

open MeasureTheory YM
open scoped BigOperators

variable (G : Gauge)

/-! ### The one-link weight -/

/-- The kinetic weight of one link: `exp(−β · price g)`. -/
def linkWeight (β : ℝ) (g : G.El) : ℝ := Real.exp (-β * G.price g)

lemma linkWeight_pos (β : ℝ) (g : G.El) : 0 < linkWeight G β g := Real.exp_pos _

lemma linkWeight_le_one {β : ℝ} (hβ : 0 ≤ β) (g : G.El) : linkWeight G β g ≤ 1 := by
  unfold linkWeight
  rw [Real.exp_le_one_iff]
  nlinarith [(G.price_range g).1]

lemma exp_le_linkWeight {β : ℝ} (hβ : 0 ≤ β) (g : G.El) : Real.exp (-(2 * β)) ≤ linkWeight G β g := by
  unfold linkWeight
  rw [Real.exp_le_exp]
  nlinarith [(G.price_range g).2]

@[simp] lemma linkWeight_inv (β : ℝ) (g : G.El) : linkWeight G β g⁻¹ = linkWeight G β g := by
  simp [linkWeight]

@[simp] lemma linkWeight_conj (β : ℝ) (u g : G.El) : linkWeight G β (u * g * u⁻¹) = linkWeight G β g := by
  simp [linkWeight]

lemma linkWeight_conj' (β : ℝ) (h g : G.El) : linkWeight G β (h⁻¹ * (g * h)) = linkWeight G β g := by
  have e := linkWeight_conj G β h⁻¹ g
  rwa [inv_inv, mul_assoc] at e

@[simp] lemma linkWeight_zero (g : G.El) : linkWeight G 0 g = 1 := by simp [linkWeight]

lemma continuous_linkWeight (β : ℝ) : Continuous (linkWeight G β) := by
  unfold linkWeight
  fun_prop

/-- A continuous real function on the gauge group is integrable. -/
lemma integrable_of_continuous {f : G.El → ℝ} (hf : Continuous f) : Integrable f G.probHaar := by
  apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
  exact hf

/-- A continuous complex function on the gauge group is integrable. -/
lemma integrable_of_continuousC {f : G.El → ℂ} (hf : Continuous f) : Integrable f G.probHaar := by
  apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
  exact hf

/-! ### The vacuum weight -/

/-- The vacuum weight of one link. -/
def linkZ (β : ℝ) : ℝ := ∫ g, linkWeight G β g ∂G.probHaar

lemma exp_le_linkZ {β : ℝ} (hβ : 0 ≤ β) : Real.exp (-(2 * β)) ≤ linkZ G β := by
  have h := integral_mono (integrable_const (Real.exp (-(2 * β))))
    (integrable_of_continuous G (continuous_linkWeight G β)) (fun g => exp_le_linkWeight G hβ g)
  simpa [linkZ] using h

lemma linkZ_le_one {β : ℝ} (hβ : 0 ≤ β) : linkZ G β ≤ 1 := by
  have h := integral_mono (integrable_of_continuous G (continuous_linkWeight G β))
    (integrable_const (1 : ℝ)) (fun g => linkWeight_le_one G hβ g)
  simpa [linkZ] using h

lemma linkZ_pos {β : ℝ} (hβ : 0 ≤ β) : 0 < linkZ G β := (Real.exp_pos _).trans_le (exp_le_linkZ G hβ)

@[simp] lemma linkZ_zero : linkZ G 0 = 1 := by simp [linkZ]

/-! ### The letter -/

/-- The normalised real trace `Re tr g / d = 1 − price g`. -/
def ret (g : G.El) : ℝ := 1 - G.price g

lemma ret_eq (g : G.El) : ret G g = (G.mat g).trace.re / G.repDim := by
  unfold ret Gauge.price
  ring

lemma ret_mem (g : G.El) : -1 ≤ ret G g ∧ ret G g ≤ 1 := by
  have h := G.price_range g
  unfold ret
  exact ⟨by linarith [h.2], by linarith [h.1]⟩

lemma continuous_ret : Continuous (ret G) := by
  unfold ret
  fun_prop

/-- **The lattice letter**: the mean of the normalised trace in the one-link measure, `1 − ⟨price⟩_β`. -/
def letter (β : ℝ) : ℝ := (∫ g, ret G g * linkWeight G β g ∂G.probHaar) / linkZ G β

lemma continuous_ret_mul (β : ℝ) : Continuous fun g => ret G g * linkWeight G β g :=
  (continuous_ret G).mul (continuous_linkWeight G β)

lemma letter_mul_linkZ {β : ℝ} (hβ : 0 ≤ β) :
    linkZ G β * letter G β = ∫ g, ret G g * linkWeight G β g ∂G.probHaar := by
  unfold letter
  rw [mul_div_cancel₀ _ (linkZ_pos G hβ).ne']

/-- **`−1 ≤ letter β ≤ 1`.** -/
theorem letter_mem {β : ℝ} (hβ : 0 ≤ β) : -1 ≤ letter G β ∧ letter G β ≤ 1 := by
  have hZ := linkZ_pos G hβ
  have hw := integrable_of_continuous G (continuous_linkWeight G β)
  have hr := integrable_of_continuous G (continuous_ret_mul G β)
  have hup : ∫ g, ret G g * linkWeight G β g ∂G.probHaar ≤ linkZ G β :=
    integral_mono hr hw fun g => by
      have := mul_le_mul_of_nonneg_right (ret_mem G g).2 (linkWeight_pos G β g).le
      simpa using this
  have hlo : -linkZ G β ≤ ∫ g, ret G g * linkWeight G β g ∂G.probHaar := by
    have h := integral_mono hw.neg hr fun g => by
      have := mul_le_mul_of_nonneg_right (ret_mem G g).1 (linkWeight_pos G β g).le
      simpa using this
    simpa [linkZ, integral_neg] using h
  unfold letter
  exact ⟨by rw [le_div_iff₀ hZ]; linarith, by rw [div_le_one hZ]; exact hup⟩

/-- At `β = 0` the letter is the Haar mean of the normalised trace. -/
lemma letter_zero : letter G 0 = ∫ g, ret G g ∂G.probHaar := by simp [letter]

/-- **The letter is within `2 (e^{2β} − 1)` of its value at `β = 0`.** -/
theorem abs_letter_sub_le {β : ℝ} (hβ : 0 ≤ β) :
    |letter G β - letter G 0| ≤ 2 * (Real.exp (2 * β) - 1) := by
  have hZ := linkZ_pos G hβ
  have hw := integrable_of_continuous G (continuous_linkWeight G β)
  have hr := integrable_of_continuous G (continuous_ret G)
  have hrw := integrable_of_continuous G (continuous_ret_mul G β)
  set m := ∫ g, ret G g ∂G.probHaar with hm
  have hm1 : |m| ≤ 1 := by
    rw [abs_le]
    have h1 := integral_mono (integrable_const (-1 : ℝ)) hr fun g => (ret_mem G g).1
    have h2 := integral_mono hr (integrable_const (1 : ℝ)) fun g => (ret_mem G g).2
    simp at h1 h2
    exact ⟨h1, h2⟩
  -- the difference of the numerators is an integral against `w − 1`
  have key : ∫ g, (ret G g - m) * (linkWeight G β g - 1) ∂G.probHaar =
      (∫ g, ret G g * linkWeight G β g ∂G.probHaar) - m * linkZ G β := by
    have e : ∀ g, (ret G g - m) * (linkWeight G β g - 1) =
        ret G g * linkWeight G β g - m * linkWeight G β g - (ret G g - m) := fun g => by ring
    have i1 : Integrable (fun g => ret G g * linkWeight G β g - m * linkWeight G β g) G.probHaar :=
      hrw.sub (hw.const_mul m)
    have i2 : Integrable (fun g => ret G g - m) G.probHaar := hr.sub (integrable_const m)
    simp_rw [e]
    rw [integral_sub i1 i2, integral_sub hrw (hw.const_mul m), integral_sub hr (integrable_const m),
      integral_const_mul, ← hm]
    simp [linkZ]
  have hbound : |∫ g, (ret G g - m) * (linkWeight G β g - 1) ∂G.probHaar| ≤
      2 * (1 - Real.exp (-(2 * β))) := by
    have h := norm_integral_le_of_norm_le_const (μ := G.probHaar)
      (f := fun g => (ret G g - m) * (linkWeight G β g - 1)) (C := 2 * (1 - Real.exp (-(2 * β))))
      (Filter.Eventually.of_forall fun g => by
        rw [Real.norm_eq_abs, abs_mul]
        have h1 : |ret G g - m| ≤ 2 := by
          rw [abs_le]
          have := ret_mem G g
          have := abs_le.mp hm1
          constructor <;> linarith
        have h2 : |linkWeight G β g - 1| ≤ 1 - Real.exp (-(2 * β)) := by
          rw [abs_le]
          have := linkWeight_le_one G hβ g
          have := exp_le_linkWeight G hβ g
          constructor <;> linarith
        exact mul_le_mul h1 h2 (abs_nonneg _) (by norm_num))
    simpa using h
  have hdiff : letter G β - letter G 0 =
      (∫ g, (ret G g - m) * (linkWeight G β g - 1) ∂G.probHaar) / linkZ G β := by
    rw [key, letter_zero, ← hm]
    unfold letter
    field_simp
  rw [hdiff, abs_div, abs_of_pos hZ, div_le_iff₀ hZ]
  have hexp : Real.exp (2 * β) * Real.exp (-(2 * β)) = 1 := by rw [← Real.exp_add]; simp
  have hZl := exp_le_linkZ G hβ
  have h1 : (1 : ℝ) ≤ Real.exp (2 * β) := Real.one_le_exp (by linarith)
  calc |∫ g, (ret G g - m) * (linkWeight G β g - 1) ∂G.probHaar|
      ≤ 2 * (1 - Real.exp (-(2 * β))) := hbound
    _ = 2 * (Real.exp (2 * β) - 1) * Real.exp (-(2 * β)) := by linear_combination (-2 : ℝ) * hexp
    _ ≤ 2 * (Real.exp (2 * β) - 1) * linkZ G β :=
        mul_le_mul_of_nonneg_left hZl (by linarith)

/-! ### The one-link matrix commutes with the representation -/

lemma continuous_entry (β : ℝ) (h : G.El) (i j : Fin G.repDim) :
    Continuous fun g => (linkWeight G β g : ℂ) * G.mat (g * h) i j :=
  (Complex.continuous_ofReal.comp (continuous_linkWeight G β)).mul
    ((G.continuous_mat.comp (continuous_mul_const h)).matrix_elem i j)

lemma continuous_entry_left (β : ℝ) (h : G.El) (i j : Fin G.repDim) :
    Continuous fun g => (linkWeight G β g : ℂ) * G.mat (h * g) i j :=
  (Complex.continuous_ofReal.comp (continuous_linkWeight G β)).mul
    ((G.continuous_mat.comp (continuous_const_mul h)).matrix_elem i j)

/-- The one-link matrix `∫ w_β(g) ρ(g) dg`, entry by entry. -/
def linkMatrix (β : ℝ) : G.Mat :=
  Matrix.of fun i j => ∫ g, (linkWeight G β g : ℂ) * G.mat g i j ∂G.probHaar

lemma integrable_entry (β : ℝ) (i j : Fin G.repDim) :
    Integrable (fun g => (linkWeight G β g : ℂ) * G.mat g i j) G.probHaar := by
  have h := continuous_entry G β 1 i j
  simp only [mul_one] at h
  exact integrable_of_continuousC G h

lemma mul_linkMatrix_apply (β : ℝ) (h : G.El) (i j : Fin G.repDim) :
    (G.mat h * linkMatrix G β) i j = ∫ g, (linkWeight G β g : ℂ) * G.mat (h * g) i j ∂G.probHaar := by
  calc (G.mat h * linkMatrix G β) i j
      = ∑ k, G.mat h i k * ∫ g, (linkWeight G β g : ℂ) * G.mat g k j ∂G.probHaar := by
        simp [Matrix.mul_apply, linkMatrix]
    _ = ∑ k, ∫ g, G.mat h i k * ((linkWeight G β g : ℂ) * G.mat g k j) ∂G.probHaar :=
        Finset.sum_congr rfl fun k _ => (integral_const_mul _ _).symm
    _ = ∫ g, ∑ k, G.mat h i k * ((linkWeight G β g : ℂ) * G.mat g k j) ∂G.probHaar :=
        (integral_finsetSum _ fun k _ => (integrable_entry G β k j).const_mul _).symm
    _ = ∫ g, (linkWeight G β g : ℂ) * G.mat (h * g) i j ∂G.probHaar := by
        congr 1
        funext g
        rw [Gauge.mat_mul, Matrix.mul_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring

lemma linkMatrix_mul_apply (β : ℝ) (h : G.El) (i j : Fin G.repDim) :
    (linkMatrix G β * G.mat h) i j = ∫ g, (linkWeight G β g : ℂ) * G.mat (g * h) i j ∂G.probHaar := by
  calc (linkMatrix G β * G.mat h) i j
      = ∑ k, (∫ g, (linkWeight G β g : ℂ) * G.mat g i k ∂G.probHaar) * G.mat h k j := by
        simp [Matrix.mul_apply, linkMatrix]
    _ = ∑ k, ∫ g, (linkWeight G β g : ℂ) * G.mat g i k * G.mat h k j ∂G.probHaar :=
        Finset.sum_congr rfl fun k _ => (integral_mul_const _ _).symm
    _ = ∫ g, ∑ k, (linkWeight G β g : ℂ) * G.mat g i k * G.mat h k j ∂G.probHaar :=
        (integral_finsetSum _ fun k _ => (integrable_entry G β i k).mul_const _).symm
    _ = ∫ g, (linkWeight G β g : ℂ) * G.mat (g * h) i j ∂G.probHaar := by
        congr 1
        funext g
        rw [Gauge.mat_mul, Matrix.mul_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring

/-- **The one-link matrix commutes with the defining representation.** -/
theorem linkMatrix_comm (β : ℝ) (h : G.El) : G.mat h * linkMatrix G β = linkMatrix G β * G.mat h := by
  ext i j
  rw [mul_linkMatrix_apply, linkMatrix_mul_apply,
    ← integral_mul_left_eq_self (μ := G.probHaar)
      (fun g => (linkWeight G β g : ℂ) * G.mat (h * g) i j) h⁻¹,
    ← integral_mul_right_eq_self (μ := G.probHaar)
      (fun g => (linkWeight G β (h⁻¹ * g) : ℂ) * G.mat (h * (h⁻¹ * g)) i j) h]
  apply integral_congr_ae
  filter_upwards with g
  rw [linkWeight_conj', mul_inv_cancel_left]

/-- The trace of the one-link matrix is `d · linkZ β · letter β`. -/
theorem trace_linkMatrix {β : ℝ} (hβ : 0 ≤ β) :
    (linkMatrix G β).trace = ((G.repDim * (linkZ G β * letter G β) : ℝ) : ℂ) := by
  have hc : Continuous fun g => (linkWeight G β g : ℂ) * (G.mat g).trace := by
    have h : Continuous fun g => ∑ i, (linkWeight G β g : ℂ) * G.mat g i i :=
      continuous_finsetSum _ fun i _ => by
        have := continuous_entry G β 1 i i
        simpa only [mul_one] using this
    refine h.congr fun g => ?_
    rw [Matrix.trace, Finset.mul_sum]
    rfl
  have hint := integrable_of_continuousC G hc
  have htr : (linkMatrix G β).trace = ∫ g, (linkWeight G β g : ℂ) * (G.mat g).trace ∂G.probHaar := by
    calc (linkMatrix G β).trace
        = ∑ i, ∫ g, (linkWeight G β g : ℂ) * G.mat g i i ∂G.probHaar := by
          simp [Matrix.trace, linkMatrix]
      _ = ∫ g, ∑ i, (linkWeight G β g : ℂ) * G.mat g i i ∂G.probHaar :=
          (integral_finsetSum _ fun i _ => integrable_entry G β i i).symm
      _ = _ := by
          congr 1
          funext g
          rw [Matrix.trace, Finset.mul_sum]
          rfl
  -- the imaginary part vanishes by inversion
  have him : ∫ g, linkWeight G β g * (G.mat g).trace.im ∂G.probHaar = 0 := by
    have h := integral_inv_eq_self (fun g => linkWeight G β g * (G.mat g).trace.im) G.probHaar
    have e : (fun g : G.El => linkWeight G β g⁻¹ * (G.mat g⁻¹).trace.im) =
        fun g => -(linkWeight G β g * (G.mat g).trace.im) := by
      funext g
      rw [linkWeight_inv, Gauge.mat_inv, Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose]
      simp
    rw [e, integral_neg] at h
    linarith
  have hre : ∫ g, linkWeight G β g * (G.mat g).trace.re ∂G.probHaar =
      G.repDim * (linkZ G β * letter G β) := by
    rw [letter_mul_linkZ G hβ, ← integral_const_mul]
    congr 1
    funext g
    rw [ret_eq]
    have hd : (G.repDim : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr G.dimPos.ne'
    field_simp
  rw [htr]
  apply Complex.ext
  · have h := Complex.reCLM.integral_comp_comm hint
    simp only [Complex.reCLM_apply] at h
    rw [← h, Complex.ofReal_re, ← hre]
    congr 1
    funext g
    simp
  · have h := Complex.imCLM.integral_comp_comm hint
    simp only [Complex.imCLM_apply] at h
    rw [← h, Complex.ofReal_im, ← him]
    congr 1
    funext g
    simp

/-! ### The matrix entries of a link are eigenfunctions of the kinetic step -/

/-- Only the scalars commute with the defining representation (Schur's lemma, for an irreducible one). -/
def ScalarCommutant : Prop :=
  ∀ A : G.Mat, (∀ h : G.El, G.mat h * A = A * G.mat h) → ∃ c : ℂ, A = c • (1 : G.Mat)

/-- The hypothesis holds when the defining representation is one-dimensional (`U(1)` and its subgroups). -/
theorem scalarCommutant_of_dim_one (h : G.n = 0) : ScalarCommutant G := by
  have hs : ∀ i j : Fin G.repDim, i = j := fun i j => Fin.ext (by
    have hd : G.repDim = 1 := by change G.n + 1 = 1; omega
    have hi := i.isLt
    have hj := j.isLt
    omega)
  refine fun A _ => ⟨A 0 0, ?_⟩
  ext i j
  rw [hs i 0, hs j 0]
  simp

/-- **For an irreducible defining representation the one-link matrix is `linkZ β · letter β` times the
identity.** -/
theorem linkMatrix_eq (hirr : ScalarCommutant G) {β : ℝ} (hβ : 0 ≤ β) :
    linkMatrix G β = ((linkZ G β * letter G β : ℝ) : ℂ) • (1 : G.Mat) := by
  obtain ⟨c, hc⟩ := hirr (linkMatrix G β) (linkMatrix_comm G β)
  have ht := trace_linkMatrix G hβ
  rw [hc, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul] at ht
  have hd : ((G.repDim : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr G.dimPos.ne'
  have hcval : c = ((linkZ G β * letter G β : ℝ) : ℂ) := by
    have h2 : c * (G.repDim : ℂ) = ((linkZ G β * letter G β : ℝ) : ℂ) * (G.repDim : ℂ) := by
      rw [ht]
      push_cast
      ring
    exact mul_right_cancel₀ hd h2
  rw [hc, hcval]

/-- **The kinetic step fixes the constants**, with eigenvalue `linkZ β`. -/
theorem kinetic_one (β : ℝ) (h : G.El) :
    ∫ g, linkWeight G β (h * g⁻¹) ∂G.probHaar = linkZ G β := by
  have s1 := integral_inv_eq_self (fun g => linkWeight G β (h * g)) G.probHaar
  have s2 := integral_mul_left_eq_self (μ := G.probHaar) (fun g => linkWeight G β g) h
  rw [s1, s2]
  rfl

/-- **Every matrix entry of a link is an eigenfunction of the kinetic step**, with eigenvalue
`linkZ β · letter β`: relative to the vacuum, one unit of fundamental flux on one link survives one time step with
weight `letter β`. -/
theorem kinetic_entry (hirr : ScalarCommutant G) {β : ℝ} (hβ : 0 ≤ β) (h : G.El) (i j : Fin G.repDim) :
    ∫ g, (linkWeight G β (h * g⁻¹) : ℂ) * G.mat g i j ∂G.probHaar =
      ((linkZ G β * letter G β : ℝ) : ℂ) * G.mat h i j := by
  have s1 := integral_inv_eq_self (fun g => (linkWeight G β (h * g⁻¹) : ℂ) * G.mat g i j) G.probHaar
  have s2 := integral_mul_left_eq_self (μ := G.probHaar)
    (fun g => (linkWeight G β (h * g) : ℂ) * G.mat g⁻¹ i j) h⁻¹
  have s3 := integral_inv_eq_self (fun g => (linkWeight G β g : ℂ) * G.mat (g * h) i j) G.probHaar
  simp only [inv_inv] at s1
  simp only [mul_inv_cancel_left, mul_inv_rev, inv_inv] at s2
  simp only [linkWeight_inv] at s3
  rw [← s1, ← s2, s3, ← linkMatrix_mul_apply, linkMatrix_eq G hirr hβ]
  simp

end YangMills.LatticeLetter
