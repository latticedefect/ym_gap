import Mathlib
import YMGap.EigenRatio
import YMGap.OpeningTraceWilson

/-!
# Input (b) of the time-defect route at a tall box, at every coupling (2026-11-17)

## Where this comes from

`YMGap/OpeningTrace.lean` and `YMGap/OpeningTraceWilson.lean` reduce a ratio of the time transfer spectra, uniform
along the spatial doublings `n₀ → 2ᵏn₀`, to two inputs on the time defect `D(N, n) = 2 log Z(N; n) − log Z(2N; n)`
of the submission's partition functions (`SliceGaussLaw.periodZ`): (a) `WilsonDiagonalGrowth a β c N₀ n₀` and
(b) `WilsonTimeDefectSmall a β c ρ N₀ n₀`, i.e. `4c · D(N₀, n₀) ≤ ρ`. Input (b) was proved only at the box
`(1, n₀)` and only for `8cβE ≤ ρ` (`timeDefectSmall_of_strong`, strong coupling of one box). This file proves (b)
at every `β ≥ 0`, at a box that is tall in the time direction.

The mechanism is the one of `EigenRatio` / `FiniteVolumeGap` (a Doeblin floor: the kernel lies between
`c · D⊗D` and `D⊗D`, `c = e^{−2β·#links}`, `D = e^{−βV/2}`), carried out **on each quadrature matrix** of `heat`
instead of on the operator. That is what lets it reach `periodZ`, which is known only as a limit of the power sums
of the quadrature spectra (`SliceGaussLaw.slice_spectrum`): the ratio bound holds for every quadrature matrix with
the same constant, so it passes to the limit.

## What is here (all proved; no `sorry`, no hypothesis beyond the statements)

Linear algebra (any Hermitian matrix, `EuclideanSpace`):
* `re_form_eq`, `re_form_le`: the form in the eigenbasis, and the Rayleigh bound `Re⟪x, Ax⟫ ≤ M‖x‖²`.
* **`eigenvalue_le_of_form`**: if the form is at most `R‖w‖²` on every `w ⟂ v`, every eigenvalue with an index
  other than that of a larger one is at most `R` (a nonzero `w ⟂ v` in the span of the two eigenvectors).
* **`form_le_of_floor`**, **`eigenvalue_le_of_floor`**: a matrix with real entries `c f_a f_b ≤ s_ab ≤ f_a f_b`
  (`0 ≤ c ≤ 1`) has every non-top eigenvalue at most `(1 − c)` times the top one.

Spectra (`TraceConcentration.Spectrum`):
* **`p_le_of_ratio`**: a finite spectrum whose non-top eigenvalues are at most `r` times the top one has
  `p N ≤ 2 e^{p 1} r^{N−1}` for `N ≥ 1`.

Their kernel:
* **`sample_eigenvalue_le`**: every quadrature matrix of `heat` has its non-top eigenvalues at most
  `ratioR = 1 − e^{−2β·#links}` times the top one, `β ≥ 0`.
* **`slice_spectrum_ratio`**: the quadrature spectra whose traces converge to `periodZ` have that ratio, at every
  quadrature (the constant of `FiniteVolumeGap.finite_volume_gap`, now on the spectra `wilson_gap` uses).
* **`defect_le_ratio_pow`**: `SliceDoubling.defect N ≤ 2 e^{defect 1} (1 − e^{−2β·#links})^{N−1}`;
  **`defect_le_explicit`**: `≤ 2 e^{2βE} (1 − e^{−2β·#links})^{N−1}` (`E = SliceGap.stepEnergy`).

Input (b):
* **`timeDefectSmall_of_tall`**: `8c e^{2βE} (1 − e^{−2β·#links})^{N₀−1} ≤ ρ` gives `WilsonTimeDefectSmall` at
  `(N₀, n₀)`, at every `β ≥ 0`.
* **`timeDefectSmall_of_period`**: the time period that suffices: `(N₀ − 1) e^{−2β·#links} ≥ 2βE + log(8c/ρ)`.
* **`exists_tall`**: for every `β ≥ 0`, `n₀ > 0`, `c ≥ 0`, `ρ > 0`, (b) holds at `(N₀, n₀)` for all large `N₀`.
* **`wilson_gap_tall`**: `wilson_gap` with (b) replaced by the tall-box condition; (a) is the only input left.

## What is open, and what moved where

Input (a), `WilsonDiagonalGrowth a β c N₀ n₀`, at the tall box and with the same `c`. Nothing here touches it, and
the tall box makes it harder, not easier. The two inputs are coupled through `c` and through `N₀`:
* (b) at a tall box is cheap because `D(N₀, n₀) ≈ (multiplicity) · e^{−N₀ g(n₀)}`, `g(n)` the finite-size gap of
  the time transfer spectrum at spatial side `n`. The first step of (a) asks
  `D(2N₀, 2n₀) ≤ c D(2N₀, n₀)`, i.e. roughly `g(2n₀) ≥ g(n₀) − (log c + log of the multiplicity ratio)/(2N₀)`,
  and step `k` the same at the sides `2ᵏn₀ → 2ᵏ⁺¹n₀` with `2N₀` replaced by `2ᵏ⁺¹N₀`. At a tall box (a) therefore says,
  up to `O(1/N₀)`, that **the finite-size gap does not decrease under spatial doubling** and the multiplicity of
  the low states grows by at most `c`. This is a reading, not a theorem. It is the statement `OpeningTrace`'s
  Ising remark already points at (at fixed side and large period `TransverseGrowth` fails when `g(2w) < g(w)`).
* The conclusion of `wilson_gap_tall` is a ratio `exp(log ρ / N₀)`; with `ρ` from `timeDefectSmall_of_tall` this is
  about `ratioR(n₀) = 1 − e^{−2β·#links(n₀)}` for large `N₀`. So the route carries the finite-volume Doeblin ratio
  of the smallest side `n₀` to every side `2ᵏn₀`, given (a); the constant is volume-uniform along the doublings but
  is the (exponentially small in `n₀³`) Doeblin gap of side `n₀`, not a physical mass.
* For `TimeDefectRoute.FamilyTimeDefect` (fixed physical size, `log ρ / N₀ ≤ −Δ a_N`) the tall box of this file
  costs `N₀ ~ e^{2β·#links(n₀)}`, so `N₀ a_N` is not bounded as `β` runs to infinity: this file does not supply
  `FamilyTimeDefect`, only (b) at fixed `β`.

## Numerical receipt (exact ℤ₂ tori, three dimensions; numerics, not proofs)

`scratch_opening_size/tall_box_2026_11_17.sage`, output `scratch_opening_size/_out/tall_box_z2.txt` (`.json`).
Slices 2×2, 3×3 (dense spectra), 4×4 (top 60 eigenvalues per flux sector, tail bounded); `c = 4` (extensive in three
directions), `ρ = 1/2`, so (b) is `p(N₀) ≤ 1/32`:

| β | smallest `N₀` for (b), side 2 / 3 / 4 | first step of (a) at side 2, `q = p(2N₀;4)/p(2N₀;2)` at that `N₀` | both at once, `N₀ ≤ 2000` |
|---|---|---|---|
| 0.10 | 2 / 1 / 1 | `5.7·10⁻⁸` | yes, from `N₀ = 2` |
| 0.25 | 2 / 2 / 2 | `6.2·10⁻⁵` | yes, from 2 |
| 0.50 | 5 / 4 / 3 | `1.8·10⁻⁶` | yes, from 5 |
| 0.76 | 19 / 30 / 41 | `222` | **none** |
| 1.00 | 59 / 243 / 1056 | `5.2·10³` | **none** |
| 1.50 | 482 / 6336 / 92714 | `5.7·10³` | **none** |

On the confined side the tall box is not needed (`N₀ ≤ 5`) and the first step of (a) holds with a huge margin
(`q` falls with `N₀`: the gap grows with the side, flux states cost a string tension times a length). At and above
the transition (`β ≈ 0.76`) the finite-size ratio rises with the side (`λ₂/λ₁` = 0.77, 0.85, 0.89 at β = 0.76;
0.92, 0.98, 0.995 at β = 1), (b) needs a tall box, and at every `N₀` where (b) holds the first step of (a) fails by
orders of magnitude; where (a)'s first step holds (`q ≤ 4` needs `N₀ ≲ 5` at β = 0.76, `≲ 16` at β = 1) the defect
is near `log 4`. So on these tori the two inputs cannot both hold at side 2 past the transition, at any `N₀ ≤ 2000`:
the tall box moves the difficulty into (a), it does not remove it. The proved period of `timeDefectSmall_of_period`,
evaluated with the ℤ₂ counts of the 2×2 slice (as an illustration; the ℤ₂ theory is not shown to be an instance of
their `Gauge`), is `46, 884, 8.4·10⁴, 7.8·10⁶, 4.6·10⁸, 2.0·10¹²` against the true `2, 2, 5, 19, 59, 482`.

## What this is not

Not a proof of (a), and not a new regime for the uniform gap: (b) at a tall box is a finite-volume fact (the
finite-volume gap, which was already known, `FiniteVolumeGap`), and its constant degrades exponentially with the
spatial volume of the starting box. It removes (b) as a separate input at fixed `β` and places the whole content of
the route in (a). The Doeblin constant is far from the true ratio (see the receipt below). Nothing here touches
`wordLossContraction`.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.OpeningSize

open Matrix
open scoped InnerProductSpace ComplexOrder

section Rayleigh

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ} (hA : A.IsHermitian)

lemma toEuclideanLin_basis (j : ι) :
    toEuclideanLin A (hA.eigenvectorBasis j) = (hA.eigenvalues j : ℂ) • hA.eigenvectorBasis j := by
  have h := hA.mulVec_eigenvectorBasis j
  ext i
  rw [ofLp_toEuclideanLin_apply, h]
  rfl

lemma inner_basis_apply (j : ι) (x : EuclideanSpace ℂ ι) :
    ⟪hA.eigenvectorBasis j, toEuclideanLin A x⟫_ℂ =
      (hA.eigenvalues j : ℂ) * ⟪hA.eigenvectorBasis j, x⟫_ℂ := by
  have hS := (isSymmetric_toEuclideanLin_iff.mpr hA)
  rw [← hS, toEuclideanLin_basis hA j, inner_smul_left]
  simp

/-- **The form in the eigenbasis**: `Re ⟪x, A x⟫ = Σ_j λ_j ‖⟪b_j, x⟫‖²`. -/
lemma re_form_eq (x : EuclideanSpace ℂ ι) :
    (⟪x, toEuclideanLin A x⟫_ℂ).re =
      ∑ j, hA.eigenvalues j * ‖⟪hA.eigenvectorBasis j, x⟫_ℂ‖ ^ 2 := by
  rw [← (hA.eigenvectorBasis).sum_inner_mul_inner x (toEuclideanLin A x), Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_basis_apply hA j x, ← inner_conj_symm x (hA.eigenvectorBasis j)]
  set z := ⟪hA.eigenvectorBasis j, x⟫_ℂ
  rw [mul_left_comm, Complex.re_ofReal_mul, Complex.conj_mul']
  norm_cast

/-- **Rayleigh upper bound**: `Re ⟪x, A x⟫ ≤ M ‖x‖²` when every eigenvalue is at most `M`. -/
lemma re_form_le {M : ℝ} (hM : ∀ j, hA.eigenvalues j ≤ M) (x : EuclideanSpace ℂ ι) :
    (⟪x, toEuclideanLin A x⟫_ℂ).re ≤ M * ‖x‖ ^ 2 := by
  rw [re_form_eq hA x, ← (hA.eigenvectorBasis).sum_sq_norm_inner_right x, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hM j) (by positivity)

lemma inner_basis_basis (i j : ι) :
    ⟪hA.eigenvectorBasis i, hA.eigenvectorBasis j⟫_ℂ = if i = j then 1 else 0 :=
  orthonormal_iff_ite.mp (hA.eigenvectorBasis).orthonormal i j

/-- **A second eigenvalue below a form bound off one vector.** If the form of `A` is at most `R ‖w‖²` on every
`w` orthogonal to a fixed `v`, then every eigenvalue `λ_j` with an index `j` other than an index `t` of a larger
eigenvalue is at most `R`. (In the span of the two eigenvectors there is a nonzero `w ⟂ v`, and on that span the
form is at least `λ_j ‖w‖²`.) -/
theorem eigenvalue_le_of_form (v : EuclideanSpace ℂ ι) {R : ℝ}
    (hR : ∀ w : EuclideanSpace ℂ ι, ⟪v, w⟫_ℂ = 0 → (⟪w, toEuclideanLin A w⟫_ℂ).re ≤ R * ‖w‖ ^ 2)
    {t j : ι} (hjt : j ≠ t) (hle : hA.eigenvalues j ≤ hA.eigenvalues t) : hA.eigenvalues j ≤ R := by
  set b := hA.eigenvectorBasis
  obtain ⟨w, hw0, hvw, hzero⟩ : ∃ w : EuclideanSpace ℂ ι, w ≠ 0 ∧ ⟪v, w⟫_ℂ = 0 ∧
      ∀ i, i ≠ t → i ≠ j → ⟪b i, w⟫_ℂ = 0 := by
    by_cases h : ⟪v, b j⟫_ℂ = 0
    · refine ⟨b j, fun h0 => ?_, h, fun i _ hij => ?_⟩
      · have := (b.orthonormal).1 j
        rw [h0, norm_zero] at this
        exact zero_ne_one this
      · rw [inner_basis_basis hA, if_neg hij]
    · refine ⟨⟪v, b j⟫_ℂ • b t - ⟪v, b t⟫_ℂ • b j, fun h0 => ?_, ?_, fun i hit hij => ?_⟩
      · have h1 := congrArg (fun z => ⟪b t, z⟫_ℂ) h0
        simp only [inner_sub_right, inner_smul_right, inner_zero_right] at h1
        rw [inner_basis_basis hA, inner_basis_basis hA, if_pos rfl, if_neg (Ne.symm hjt)] at h1
        simp at h1
        exact h h1
      · simp only [inner_sub_right, inner_smul_right]
        ring
      · simp only [inner_sub_right, inner_smul_right]
        rw [inner_basis_basis hA, inner_basis_basis hA, if_neg hit, if_neg hij]
        simp
  have hlow : hA.eigenvalues j * ‖w‖ ^ 2 ≤ (⟪w, toEuclideanLin A w⟫_ℂ).re := by
    rw [re_form_eq hA w, ← b.sum_sq_norm_inner_right w, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hij : i = j
    · rw [hij]
    · by_cases hit : i = t
      · rw [hit]
        exact mul_le_mul_of_nonneg_right hle (by positivity)
      · rw [hzero i hit hij]
        simp
  have hpos : 0 < ‖w‖ ^ 2 := by positivity
  have := hlow.trans (hR w hvw)
  exact le_of_mul_le_mul_right this hpos

/-- The form as a double sum of entries. -/
lemma form_expand (x : EuclideanSpace ℂ ι) :
    ⟪x, toEuclideanLin A x⟫_ℂ = ∑ a, ∑ b, A a b * x.ofLp b * star (x.ofLp a) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, ofLp_toEuclideanLin_apply]
  simp [dotProduct, mulVec, Finset.sum_mul]

/-- The vector of absolute values. -/
def absVec (x : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι := WithLp.toLp 2 fun a => ((‖x.ofLp a‖ : ℝ) : ℂ)

omit [DecidableEq ι] in
lemma norm_absVec (x : EuclideanSpace ℂ ι) : ‖absVec x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [absVec]

/-- **The form off a Doeblin floor.** Let `A` have real entries `s` with `c · f_a f_b ≤ s_ab ≤ f_a f_b`
(`0 ≤ c ≤ 1`), and every eigenvalue at most `M`. On every `w` orthogonal to `f`, `Re ⟪w, A w⟫ ≤ (1 − c) M ‖w‖²`. -/
theorem form_le_of_floor (s : ι → ι → ℝ) (f : ι → ℝ) (hAs : ∀ a b, A a b = (s a b : ℂ)) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hlo : ∀ a b, c * (f a * f b) ≤ s a b) (hhi : ∀ a b, s a b ≤ f a * f b)
    {M : ℝ} (hM : ∀ j, hA.eigenvalues j ≤ M) (w : EuclideanSpace ℂ ι)
    (hw : ⟪WithLp.toLp 2 (fun a => (f a : ℂ)), w⟫_ℂ = 0) :
    (⟪w, toEuclideanLin A w⟫_ℂ).re ≤ (1 - c) * M * ‖w‖ ^ 2 := by
  set X := w.ofLp
  have hfX : ∑ b, (f b : ℂ) * X b = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hw
    rw [← hw]
    simp [dotProduct, X, mul_comm]
  have hsplit : ∑ a, ∑ b, A a b * X b * star (X a) =
      ∑ a, ∑ b, ((s a b - c * (f a * f b) : ℝ) : ℂ) * X b * star (X a) +
        (c : ℂ) * ((∑ a, (f a : ℂ) * star (X a)) * ∑ b, (f b : ℂ) * X b) := by
    rw [Finset.sum_mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hAs]
    push_cast
    ring
  have hterm : ∀ a b, (((s a b - c * (f a * f b) : ℝ) : ℂ) * X b * star (X a)).re ≤
      (1 - c) * (s a b * ‖X b‖ * ‖X a‖) := by
    intro a b
    have h0 : 0 ≤ s a b - c * (f a * f b) := sub_nonneg.mpr (hlo a b)
    have h1 : s a b - c * (f a * f b) ≤ (1 - c) * s a b := by
      have := mul_le_mul_of_nonneg_left (hhi a b) hc0
      linarith
    calc (((s a b - c * (f a * f b) : ℝ) : ℂ) * X b * star (X a)).re
        ≤ ‖((s a b - c * (f a * f b) : ℝ) : ℂ) * X b * star (X a)‖ := Complex.re_le_norm _
      _ = (s a b - c * (f a * f b)) * ‖X b‖ * ‖X a‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg h0, norm_star]
      _ ≤ (1 - c) * s a b * ‖X b‖ * ‖X a‖ := by
          have := mul_nonneg (norm_nonneg (X b)) (norm_nonneg (X a))
          nlinarith
      _ = (1 - c) * (s a b * ‖X b‖ * ‖X a‖) := by ring
  have habs : (⟪absVec w, toEuclideanLin A (absVec w)⟫_ℂ).re = ∑ a, ∑ b, s a b * ‖X b‖ * ‖X a‖ := by
    rw [form_expand, Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [absVec, hAs, X]
    rw [show star ((‖w.ofLp a‖ : ℝ) : ℂ) = ((‖w.ofLp a‖ : ℝ) : ℂ) from Complex.conj_ofReal _]
    norm_cast
  have hle := re_form_le hA hM (absVec w)
  rw [norm_absVec] at hle
  rw [form_expand, hsplit, hfX, mul_zero, mul_zero, add_zero, Complex.re_sum]
  calc ∑ a, (∑ b, ((s a b - c * (f a * f b) : ℝ) : ℂ) * X b * star (X a)).re
      ≤ ∑ a, ∑ b, (1 - c) * (s a b * ‖X b‖ * ‖X a‖) := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [Complex.re_sum]
        exact Finset.sum_le_sum fun b _ => hterm a b
    _ = (1 - c) * (⟪absVec w, toEuclideanLin A (absVec w)⟫_ℂ).re := by
        rw [habs, Finset.mul_sum]
        simp_rw [Finset.mul_sum]
    _ ≤ (1 - c) * M * ‖w‖ ^ 2 := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hle (by linarith)

/-- **The second eigenvalue of a matrix with a Doeblin floor.** With real entries `c · f_a f_b ≤ s_ab ≤ f_a f_b`,
every eigenvalue with an index other than that of a largest one is at most `(1 − c)` times the largest. -/
theorem eigenvalue_le_of_floor (s : ι → ι → ℝ) (f : ι → ℝ) (hAs : ∀ a b, A a b = (s a b : ℂ)) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hlo : ∀ a b, c * (f a * f b) ≤ s a b) (hhi : ∀ a b, s a b ≤ f a * f b)
    {t : ι} (ht : ∀ j, hA.eigenvalues j ≤ hA.eigenvalues t) {j : ι} (hjt : j ≠ t) :
    hA.eigenvalues j ≤ (1 - c) * hA.eigenvalues t :=
  eigenvalue_le_of_form hA (WithLp.toLp 2 (fun a => (f a : ℂ)))
    (fun w hw => form_le_of_floor hA s f hAs hc0 hc1 hlo hhi ht w hw) hjt (ht j)

end Rayleigh


/-! ### A spectrum with a ratio bound: the defect decays geometrically in the period -/

section SpectrumDecay

open YangMills.TraceConcentration Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Spectrum ι)

/-- **The defect of a spectrum with ratio `r` decays like `r^{N−1}`**: if every non-top eigenvalue is at most
`r` times the top one (`0 ≤ r`), then `p N ≤ 2 e^{p 1} r^{N−1}` for every `N ≥ 1`. (`Z N − λᴺ ≤ (rλ)^{N−1}(Z 1)`,
`Z 1/λ ≤ Z 1²/Z 2 = e^{p 1}`, and `Z (2N) ≥ λ^{2N}`.) -/
theorem p_le_of_ratio {r : ℝ} (hr0 : 0 ≤ r) (hr : ∀ i, i ≠ S.top → S.lam i ≤ r * S.lam S.top)
    {N : ℕ} (hN : 0 < N) : S.p N ≤ 2 * Real.exp (S.p 1) * r ^ (N - 1) := by
  set l := S.lam S.top with hl
  have hl0 : 0 < l := S.top_pos
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  -- the excited part of `Z (m+1)`
  have hsplit : ∀ M, S.Z M = l ^ M + ∑ i ∈ univ.erase S.top, S.lam i ^ M := fun M => by
    unfold Spectrum.Z
    rw [← Finset.add_sum_erase _ _ (mem_univ S.top)]
  have hexc : ∑ i ∈ univ.erase S.top, S.lam i ^ (m + 1) ≤ (r * l) ^ m * S.Z 1 := by
    have h1 : ∑ i ∈ univ.erase S.top, S.lam i ^ (m + 1) ≤
        ∑ i ∈ univ.erase S.top, (r * l) ^ m * S.lam i := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' := hr i (Finset.ne_of_mem_erase hi)
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (S.nonneg i) hi' m) (S.nonneg i)
    have h2 : ∑ i ∈ univ.erase S.top, (r * l) ^ m * S.lam i ≤ (r * l) ^ m * S.Z 1 := by
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have := hsplit 1
      simp only [pow_one] at this
      have hl1 : 0 ≤ l := hl0.le
      have : ∑ i ∈ univ.erase S.top, S.lam i = S.Z 1 - l := by linarith
      rw [this]; linarith
    exact h1.trans h2
  -- `Z 1 / l ≤ e^{p 1}`
  have hZ1 := S.Z_pos 1
  have hZ2 := S.Z_pos 2
  have hep : Real.exp (S.p 1) = S.Z 1 ^ 2 / S.Z 2 := by simpa using S.exp_p 1
  have h21 : S.Z 2 ≤ l * S.Z 1 := by simpa using S.Z_two_mul_le_top 1
  have hratio : S.Z 1 / l ≤ Real.exp (S.p 1) := by
    rw [hep, div_le_div_iff₀ hl0 hZ2]
    nlinarith
  set u := r ^ m * Real.exp (S.p 1) with hu
  have hu0 : 0 ≤ u := by positivity
  have hZN : S.Z (m + 1) ≤ l ^ (m + 1) * (1 + u) := by
    rw [hsplit (m + 1)]
    have : (r * l) ^ m * S.Z 1 ≤ l ^ (m + 1) * u := by
      rw [hu, mul_pow, pow_succ]
      have hlm : 0 < l ^ m := pow_pos hl0 m
      have := mul_le_mul_of_nonneg_left hratio (mul_nonneg (pow_nonneg hr0 m) (mul_pos hlm hl0).le)
      rw [show r ^ m * (l ^ m * l) * (S.Z 1 / l) = r ^ m * l ^ m * S.Z 1 by field_simp] at this
      linarith
    linarith
  have hZ2N : l ^ (2 * (m + 1)) ≤ S.Z (2 * (m + 1)) := S.top_pow_le_Z _
  have hlog1 : Real.log (S.Z (m + 1)) ≤ (m + 1 : ℕ) * Real.log l + Real.log (1 + u) := by
    have := Real.log_le_log (S.Z_pos _) hZN
    rwa [Real.log_mul (pow_pos hl0 _).ne' (by linarith), Real.log_pow] at this
  have hlog2 : (2 * (m + 1) : ℕ) * Real.log l ≤ Real.log (S.Z (2 * (m + 1))) := by
    have := Real.log_le_log (pow_pos hl0 _) hZ2N
    rwa [Real.log_pow] at this
  have hlog3 : Real.log (1 + u) ≤ u := by
    have := Real.add_one_le_exp u
    have h := Real.log_le_log (by linarith) this
    rwa [Real.log_exp, add_comm] at h
  have hp : S.p (m + 1) ≤ 2 * u := by
    unfold Spectrum.p
    push_cast at hlog1 hlog2
    nlinarith
  calc S.p (m + 1) ≤ 2 * u := hp
    _ = 2 * Real.exp (S.p 1) * r ^ m := by rw [hu]; ring

end SpectrumDecay

/-! ### The quadrature spectra of their transfer kernel: ratio and defect at every coupling -/

section Wilson

open MeasureTheory Filter
open YM YM.Lattice YM.Wilson YM.Slice YM.Slice.Time YM.TimeKernel YM.Analysis
open YangMills.LetterFlip YangMills.SliceGaussLaw YangMills.EigenRatio YangMills.TraceConcentration
open scoped Topology

variable {G : Gauge} {n : Side} (a : Axis)

/-- The floor constant of the kernel: `e^{−2β·#links}` (`EigenRatio.remR_nonneg`, `heatR_le`). -/
def floorC (β : ℝ) : ℝ := Real.exp (-(2 * β * Fintype.card (Tile a n)))

/-- The ratio of the quadrature spectra: `1 − e^{−2β·#links}`. -/
def ratioR (β : ℝ) : ℝ := 1 - floorC (n := n) a β

lemma floorC_pos (β : ℝ) : 0 < floorC (n := n) a β := Real.exp_pos _

lemma floorC_le_one {β : ℝ} (hβ : 0 ≤ β) : floorC (n := n) a β ≤ 1 := by
  unfold floorC
  rw [Real.exp_le_one_iff]
  have : (0 : ℝ) ≤ Fintype.card (Tile a n) := Nat.cast_nonneg _
  nlinarith

lemma ratioR_nonneg {β : ℝ} (hβ : 0 ≤ β) : 0 ≤ ratioR (n := n) a β := by
  unfold ratioR; linarith [floorC_le_one (n := n) a hβ]

lemma ratioR_lt_one (β : ℝ) : ratioR (n := n) a β < 1 := by
  unfold ratioR; linarith [floorC_pos (n := n) a β]

/-- **Every quadrature matrix of their kernel has the Doeblin ratio.** For `β ≥ 0`, every quadrature matrix of
`heat` (against the measure of the slice) has every eigenvalue with an index other than that of a largest one at
most `1 − e^{−2β·#links}` times the largest. -/
theorem sample_eigenvalue_le (β : ℝ) (hβ : 0 ≤ β) (Q : Quad (Leaf G a n))
    (hA : (sample (trans n G a) Q (heat (G := G) (n := n) a β)).IsHermitian)
    {t : Fin Q.size} (ht : ∀ j, hA.eigenvalues j ≤ hA.eigenvalues t) {j : Fin Q.size} (hjt : j ≠ t) :
    hA.eigenvalues j ≤ ratioR (n := n) a β * hA.eigenvalues t := by
  set w := fun i : Fin Q.size => Real.sqrt (Q.mass (trans n G a) i)
  have hw0 : ∀ i, 0 ≤ w i := fun i => Real.sqrt_nonneg _
  refine eigenvalue_le_of_floor hA
    (fun i k => w i * heatR G a β (Q.tag i) (Q.tag k) * w k)
    (fun i => w i * evenPart a β (Q.tag i)) (fun i k => ?_) (floorC_pos (n := n) a β).le
    (floorC_le_one (n := n) a hβ) (fun i k => ?_) (fun i k => ?_) ht hjt
  · simp only [sample, piece, Matrix.of_apply, heat_eq_ofReal G a β, w]
    push_cast
    ring
  · have h := remR_nonneg G a hβ (Q.tag i) (Q.tag k)
    unfold remR at h
    have hm := mul_nonneg (hw0 i) (hw0 k)
    unfold floorC
    nlinarith [mul_le_mul_of_nonneg_left (sub_nonneg.mp h) hm]
  · have h := heatR_le G a hβ (Q.tag i) (Q.tag k)
    have hm := mul_nonneg (hw0 i) (hw0 k)
    nlinarith [mul_le_mul_of_nonneg_left h hm]

private lemma heat_possible' (β : ℝ) : Continuous (Function.uncurry (heat (G := G) (n := n) a β)) :=
  heat_cont a β

open scoped Matrix.Norms.Frobenius in
/-- **The time defect of their partition functions decays geometrically in the time period, at every coupling.**
For `β ≥ 0` and `N ≥ 1`, over the spatial torus of side `n`:
`defect N ≤ 2 · e^{defect 1} · (1 − e^{−2β·#links})^{N−1}`. -/
theorem defect_le_ratio_pow (β : ℝ) (hβ : 0 ≤ β) {N : ℕ} (hN : 0 < N) :
    SliceDoubling.defect (G := G) (n := n) a β N ≤
      2 * Real.exp (SliceDoubling.defect (G := G) (n := n) a β 1) * ratioR (n := n) a β ^ (N - 1) := by
  letI : @BorelSpace (Leaf G a n) (MetricSpace.toPseudoMetricSpace (α := Leaf G a n)).toUniformSpace.toTopologicalSpace (inferInstance : MeasurableSpace _) := instBorelSpaceLeaf _
  letI : @SecondCountableTopology (Leaf G a n) (MetricSpace.toPseudoMetricSpace (α := Leaf G a n)).toUniformSpace.toTopologicalSpace := instSecondCountableTopologyLeaf _
  letI : @CompactSpace (Leaf G a n) (MetricSpace.toPseudoMetricSpace (α := Leaf G a n)).toUniformSpace.toTopologicalSpace := (inferInstance : CompactSpace (Leaf G a n))
  have hpos := step_positive a (G := G) (n := n) hβ
  have hl : ∀ M, 0 < M → Tendsto (fun k => Real.log (quadZ (trans n G a) _ hpos k M)) atTop
      (𝓝 (Real.log (periodZ (G := G) (n := n) a β M).re)) := fun M hM =>
    (quadZ_tendsto (trans n G a) _ hpos (heat_possible' a β) hM).log
      (SliceDoubling.periodZ_pos (G := G) (n := n) a β hβ hM).ne'
  have hpN := ((hl N hN).const_mul 2).sub (hl (2 * N) (by omega))
  have hp1 := ((hl 1 one_pos).const_mul 2).sub (hl (2 * 1) (by omega))
  have hb := ((((Real.continuous_exp.tendsto _).comp hp1).const_mul 2).mul_const
    (ratioR (n := n) a β ^ (N - 1)))
  refine le_of_tendsto_of_tendsto hpN hb ?_
  have hZ : closed (trans n G a) (List.replicate n.val (heat (G := G) (n := n) a β)) ≠ 0 := by
    rw [partition_seen (a := a) β]
    exact_mod_cast (partition_pos (G := G) (n := n) β).ne'
  filter_upwards [(quad_trace_tendsto (trans n G a) _ (heat_possible' a β) n.pos).eventually_ne hZ] with k hk
  obtain ⟨S, hS, hSZ'⟩ := exists_spectrum (safe (trans n G a) (Quad.shrink (Leaf G a n) k) _ hpos) n.pos hk
  have hSZ : ∀ M, S.Z M = quadZ (trans n G a) _ hpos k M := fun M => by
    have h1 := hSZ' M
    rw [← quadZ_eq (trans n G a) _ hpos k M] at h1
    exact_mod_cast h1
  have hr : ∀ i, i ≠ S.top → S.lam i ≤ ratioR (n := n) a β * S.lam S.top := fun i hi => by
    have ht : ∀ j, (safe (trans n G a) (Quad.shrink (Leaf G a n) k) _ hpos).isHermitian.eigenvalues j ≤
        (safe (trans n G a) (Quad.shrink (Leaf G a n) k) _ hpos).isHermitian.eigenvalues S.top := by
      intro j; rw [← hS]; exact S.le_top j
    have := sample_eigenvalue_le (G := G) (n := n) a β hβ (Quad.shrink (Leaf G a n) k) _ ht hi
    rwa [← hS] at this
  have := p_le_of_ratio S (ratioR_nonneg (n := n) a hβ) hr hN
  unfold Spectrum.p at this
  simp only [hSZ] at this
  simpa [Function.comp, SliceDoubling.defect] using this

/-- `defect 1 ≤ 2βE` turns the bound into one in the box's data alone. -/
theorem defect_le_explicit (β : ℝ) (hβ : 0 ≤ β) {N : ℕ} (hN : 0 < N) :
    SliceDoubling.defect (G := G) (n := n) a β N ≤
      2 * Real.exp (2 * β * SliceGap.stepEnergy a n) * ratioR (n := n) a β ^ (N - 1) := by
  refine (defect_le_ratio_pow (G := G) (n := n) a β hβ hN).trans ?_
  have h1 := SliceDoubling.defect_one_le (G := G) (n := n) a β hβ
  have h0 : 0 ≤ ratioR (n := n) a β ^ (N - 1) := pow_nonneg (ratioR_nonneg (n := n) a hβ) _
  have := Real.exp_le_exp.mpr h1
  nlinarith

open scoped Matrix.Norms.Frobenius in
/-- **The finite-volume ratio on the quadrature spectra.** For `β ≥ 0` there are finite spectra (quadrature
spectra of `heat`) whose traces converge to the Wilson partition functions over the spatial torus of side `n` at
every time period, and whose every non-top eigenvalue is at most `1 − e^{−2β·#links}` times the top one. This is the
constant of `FiniteVolumeGap.finite_volume_gap`, now on the spectra that `OpeningTraceWilson.wilson_gap` uses. -/
theorem slice_spectrum_ratio (β : ℝ) (hβ : 0 ≤ β) :
    ∃ (d : ℕ → ℕ) (S : ∀ k, Spectrum (Fin (d k))),
      (∀ N, 0 < N → Tendsto (fun k => (S k).Z N) atTop (𝓝 (periodZ (G := G) (n := n) a β N).re)) ∧
      ∀ k (i : Fin (d k)), i ≠ (S k).top → (S k).lam i ≤ ratioR (n := n) a β * (S k).lam (S k).top := by
  letI : @BorelSpace (Leaf G a n) (MetricSpace.toPseudoMetricSpace (α := Leaf G a n)).toUniformSpace.toTopologicalSpace (inferInstance : MeasurableSpace _) := instBorelSpaceLeaf _
  letI : @SecondCountableTopology (Leaf G a n) (MetricSpace.toPseudoMetricSpace (α := Leaf G a n)).toUniformSpace.toTopologicalSpace := instSecondCountableTopologyLeaf _
  letI : @CompactSpace (Leaf G a n) (MetricSpace.toPseudoMetricSpace (α := Leaf G a n)).toUniformSpace.toTopologicalSpace := (inferInstance : CompactSpace (Leaf G a n))
  have hpos := step_positive a (G := G) (n := n) hβ
  have hZ : closed (trans n G a) (List.replicate n.val (heat (G := G) (n := n) a β)) ≠ 0 := by
    rw [partition_seen (a := a) β]
    exact_mod_cast (partition_pos (G := G) (n := n) β).ne'
  have hev : ∀ᶠ k in atTop, ∃ S : Spectrum (Fin (Quad.shrink (Leaf G a n) k).size),
      (∀ M, S.Z M = quadZ (trans n G a) _ hpos k M) ∧
      ∀ i, i ≠ S.top → S.lam i ≤ ratioR (n := n) a β * S.lam S.top := by
    filter_upwards [(quad_trace_tendsto (trans n G a) _ (heat_possible' a β) n.pos).eventually_ne hZ]
      with k hk
    obtain ⟨S, hS, hSZ'⟩ := exists_spectrum (safe (trans n G a) (Quad.shrink (Leaf G a n) k) _ hpos) n.pos hk
    refine ⟨S, fun M => ?_, fun i hi => ?_⟩
    · have h1 := hSZ' M
      rw [← quadZ_eq (trans n G a) _ hpos k M] at h1
      exact_mod_cast h1
    · have ht : ∀ j, (safe (trans n G a) (Quad.shrink (Leaf G a n) k) _ hpos).isHermitian.eigenvalues j ≤
          (safe (trans n G a) (Quad.shrink (Leaf G a n) k) _ hpos).isHermitian.eigenvalues S.top := by
        intro j; rw [← hS]; exact S.le_top j
      have := sample_eigenvalue_le (G := G) (n := n) a β hβ (Quad.shrink (Leaf G a n) k) _ ht hi
      rwa [← hS] at this
  obtain ⟨K₀, hK⟩ := eventually_atTop.mp hev
  choose S hS hr using fun k : ℕ => hK (k + K₀) (Nat.le_add_left _ _)
  refine ⟨_, S, fun N hN => ?_, fun k i hi => hr k i hi⟩
  simp_rw [hS]
  exact (tendsto_add_atTop_iff_nat K₀).mpr (quadZ_tendsto (trans n G a) _ hpos (heat_possible' a β) hN)

end Wilson

/-! ### Input (b) at a tall box, at every coupling -/

section Tall

open YM YM.Lattice YangMills.OpeningTrace YangMills.OpeningTraceWilson

variable {G : Gauge} (a : Axis)

/-- **Input (b) at a tall box, explicit.** At every `β ≥ 0` and every spatial side `n₀ > 0`, input (b) holds at
`(N₀, n₀)` as soon as `8c · e^{2βE} · (1 − e^{−2β·#links})^{N₀−1} ≤ ρ` (`E = SliceGap.stepEnergy`). -/
theorem timeDefectSmall_of_tall (β : ℝ) (hβ : 0 ≤ β) {c ρ : ℝ} (hc : 0 ≤ c) {N₀ n₀ : ℕ} (hN₀ : 0 < N₀)
    (hn₀ : 0 < n₀)
    (h : 8 * c * Real.exp (2 * β * SliceGap.stepEnergy a ⟨n₀, hn₀⟩) *
      ratioR (n := ⟨n₀, hn₀⟩) a β ^ (N₀ - 1) ≤ ρ) :
    WilsonTimeDefectSmall (G := G) a β c ρ N₀ n₀ := by
  unfold WilsonTimeDefectSmall TimeDefectSmall wilsonD
  rw [dif_pos hn₀]
  have := defect_le_explicit (G := G) (n := ⟨n₀, hn₀⟩) a β hβ hN₀
  have h4c : 0 ≤ 4 * c := by linarith
  have := mul_le_mul_of_nonneg_left this h4c
  linarith

/-- **The time period that suffices.** With `f = e^{−2β·#links}` (the floor), `c, ρ > 0`: if
`(N₀ − 1) · f ≥ 2βE + log (8c/ρ)`, input (b) holds at `(N₀, n₀)`. (`1 − f ≤ e^{−f}`.) So a time period of order
`e^{2β·#links} · (2βE + log (8c/ρ))` suffices; it grows exponentially with the spatial volume. -/
theorem timeDefectSmall_of_period (β : ℝ) (hβ : 0 ≤ β) {c ρ : ℝ} (hc : 0 < c) (hρ : 0 < ρ) {N₀ n₀ : ℕ}
    (hN₀ : 0 < N₀) (hn₀ : 0 < n₀)
    (h : 2 * β * SliceGap.stepEnergy a ⟨n₀, hn₀⟩ + Real.log (8 * c / ρ) ≤
      ((N₀ - 1 : ℕ) : ℝ) * floorC (n := ⟨n₀, hn₀⟩) a β) :
    WilsonTimeDefectSmall (G := G) a β c ρ N₀ n₀ := by
  refine timeDefectSmall_of_tall (G := G) a β hβ hc.le hN₀ hn₀ ?_
  set f := floorC (n := ⟨n₀, hn₀⟩) a β
  set E := SliceGap.stepEnergy a ⟨n₀, hn₀⟩
  set m := N₀ - 1
  have hr0 : 0 ≤ 1 - f := ratioR_nonneg (n := ⟨n₀, hn₀⟩) a hβ
  have hr : (1 - f) ^ m ≤ Real.exp (-(m * f)) := by
    have h1 : 1 - f ≤ Real.exp (-f) := by linarith [Real.add_one_le_exp (-f)]
    calc (1 - f) ^ m ≤ Real.exp (-f) ^ m := pow_le_pow_left₀ hr0 h1 m
      _ = Real.exp (-(m * f)) := by rw [← Real.exp_nat_mul]; ring_nf
  have h8 : 0 < 8 * c := by linarith
  have hlog : Real.log (8 * c / ρ) = Real.log (8 * c) - Real.log ρ := Real.log_div h8.ne' hρ.ne'
  have key : Real.exp (2 * β * E) * Real.exp (-(m * f)) * (8 * c) ≤ ρ := by
    rw [← Real.exp_add, ← Real.exp_log h8, ← Real.exp_add, ← Real.exp_log hρ, Real.exp_le_exp]
    linarith
  show 8 * c * Real.exp (2 * β * E) * ratioR (n := ⟨n₀, hn₀⟩) a β ^ m ≤ ρ
  unfold ratioR
  have he : 0 ≤ 8 * c * Real.exp (2 * β * E) := by positivity
  calc 8 * c * Real.exp (2 * β * E) * (1 - f) ^ m ≤ 8 * c * Real.exp (2 * β * E) * Real.exp (-(m * f)) :=
        mul_le_mul_of_nonneg_left hr he
    _ = Real.exp (2 * β * E) * Real.exp (-(m * f)) * (8 * c) := by ring
    _ ≤ ρ := key

/-- **Input (b) holds at every coupling, at a tall enough box.** For every `β ≥ 0`, spatial side `n₀ > 0`, `c ≥ 0`
and `ρ > 0`, there is `N₁` such that input (b) holds at `(N₀, n₀)` for every `N₀ ≥ N₁`. -/
theorem exists_tall (β : ℝ) (hβ : 0 ≤ β) {c ρ : ℝ} (hc : 0 ≤ c) (hρ : 0 < ρ) {n₀ : ℕ} (hn₀ : 0 < n₀) :
    ∃ N₁ : ℕ, ∀ N₀, N₁ ≤ N₀ → WilsonTimeDefectSmall (G := G) a β c ρ N₀ n₀ := by
  set K := 8 * c * Real.exp (2 * β * SliceGap.stepEnergy a ⟨n₀, hn₀⟩)
  have hK : 0 ≤ K := by positivity
  have ht : Filter.Tendsto (fun m : ℕ => K * ratioR (n := ⟨n₀, hn₀⟩) a β ^ m) Filter.atTop (nhds 0) := by
    have := tendsto_pow_atTop_nhds_zero_of_lt_one (ratioR_nonneg (n := ⟨n₀, hn₀⟩) a hβ)
      (ratioR_lt_one (n := ⟨n₀, hn₀⟩) a β)
    simpa using this.const_mul K
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (ht.eventually (ge_mem_nhds hρ))
  refine ⟨M + 1, fun N₀ hN₀ => timeDefectSmall_of_tall (G := G) a β hβ hc (by omega) hn₀ ?_⟩
  exact hM (N₀ - 1) (by omega)

/-- **`wilson_gap` at a tall box**: input (a) at `(N₀, n₀)` and the tall-box condition give, along the spatial
doublings, every non-top eigenvalue of the time transfer spectra eventually at most `exp(log ρ / N₀)` times the top
one. Input (b) is no longer a hypothesis; input (a), at that aspect ratio and with that `c`, is. -/
theorem wilson_gap_tall (β : ℝ) (hβ : 0 ≤ β) {c ρ : ℝ} (hc : 1 ≤ c) (hρ0 : 0 < ρ) (hρ : ρ < 1)
    {N₀ n₀ : ℕ} (hN₀ : 0 < N₀) (hn₀ : 0 < n₀)
    (htall : 8 * c * Real.exp (2 * β * SliceGap.stepEnergy a ⟨n₀, hn₀⟩) *
      ratioR (n := ⟨n₀, hn₀⟩) a β ^ (N₀ - 1) ≤ ρ)
    (hg : WilsonDiagonalGrowth (G := G) a β c N₀ n₀) (k : ℕ) :
    ∃ (d : ℕ → ℕ) (S : ∀ j, YangMills.TraceConcentration.Spectrum (Fin (d j))),
      (∀ N, 0 < N → Filter.Tendsto (fun j => (S j).Z N) Filter.atTop
        (nhds (YangMills.SliceGaussLaw.periodZ (G := G) (n := ⟨2 ^ k * n₀, side_pos k n₀ hn₀⟩) a β N).re)) ∧
      ∀ᶠ j in Filter.atTop, ∀ i : Fin (d j), i ≠ (S j).top →
        (S j).lam i / (S j).lam (S j).top ≤ Real.exp (Real.log ρ / N₀) :=
  wilson_gap (G := G) a β hβ hc hρ0 hρ hN₀ hn₀ hg
    (timeDefectSmall_of_tall (G := G) a β hβ (by linarith) hN₀ hn₀ htall) k

end Tall

end YangMills.OpeningSize

#print axioms YangMills.OpeningSize.eigenvalue_le_of_floor
#print axioms YangMills.OpeningSize.p_le_of_ratio
#print axioms YangMills.OpeningSize.sample_eigenvalue_le
#print axioms YangMills.OpeningSize.defect_le_ratio_pow
#print axioms YangMills.OpeningSize.defect_le_explicit
#print axioms YangMills.OpeningSize.slice_spectrum_ratio
#print axioms YangMills.OpeningSize.timeDefectSmall_of_tall
#print axioms YangMills.OpeningSize.timeDefectSmall_of_period
#print axioms YangMills.OpeningSize.exists_tall
#print axioms YangMills.OpeningSize.wilson_gap_tall
