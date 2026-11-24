import YMGap.SpecialUnitary
import YMGap.MixCount

/-!
# `SU(3)` as a simple gauge group, and the Migdal–Kadanoff exponent at `SU(3)`

The terminal `JointExistenceWithGap` quantifies over every `GaugeGroup` with `IsSimple` (`PublicTheory.lean`).
`SpecialUnitary.suGauge n` is `SU(n + 1)` in their library's `YM.Gauge` and proves Schur's lemma for it; its
docstring leaves `G.Simple` open. This file makes `SU(3)` a `GaugeGroup`, proves it simple, computes their slope
there, and redoes `MixCount`'s exponent check at `SU(3)`.

1. **`gauge₃`**: `SU(3)` as a `GaugeGroup`, with `(suGauge 2).lie` as its Lie algebra (the pattern of
   `Centreless.gauge` and `G2Group`). **`det_exp_skew`**: `det (exp X) = e^{tr X}` for a skew-Hermitian `X` (Mathlib
   has no `det_exp` at this pin; through the spectral theorem). **`mem_lie_iff`**: the Lie algebra is exactly the
   traceless skew-Hermitian matrices, `su(3)` (`exp_mem_unitary_of_mem_skewAdjoint` one way, the derivative of
   `t ↦ e^{t tr X} = 1` the other).
2. **Coordinates.** `sv c` is the traceless skew-Hermitian matrix with real coordinates `c : Fin 8 → ℝ`: Cartan
   `c₀ H₁ + c₁ H₂` (`H₁ = i diag(1, −1, 0)`, `H₂ = i diag(0, 1, −1)`) and the root planes `(A_jk, S_jk)`,
   `A_jk = E_jk − E_kj`, `S_jk = i(E_jk + E_kj)`, for `01`, `02`, `12`. `lie_eq`: every generator is `sv (co X)`.
   `br_sv`: the bracket is `sv (brk c d)`, `brk` the structure constants (computed by `sympy`, checked by `ring`).
3. **`isSimple₃`: `SU(3)` is simple.** An `ad`-invariant subspace of the coordinates is `0` or everything
   (`invariant_eq`): `ad_{H}⁴ + ad_{H}²` is `12` on one root plane and `0` elsewhere for `H = H₁`, `H₁ + H₂`, `H₂`
   (`P01`, `P02`, `P12`); a nonzero root-plane part gives `A_jk`; a nonzero Cartan element has a root `≠ 0` on it
   and gives `S_jk`; from `A₀₁` the brackets reach all eight.
4. **`casimir₃`: their Casimir at `SU(3)` is 18** (`2N²`), through their `trace_adjoint`: `tr(ad_{A₀₁}²) = −12`
   (`trace_adA`; the Killing form `6 tr(XY)`) and `‖A₀₁‖² = 2/3` in their metric `−(1/3) tr(XY)` (`inner_AA`).
   **`slope₃`**: `slopeConstant = 11 · 18/(24π²) = 33/(4π²) ≈ 0.836`.
5. **The exponent at `SU(3)`.** `MixCount.not_mixingLengthAt_mixScale` and `mixingLengthAt_mixScale` hold for every
   simple group; at `SU(3)` the threshold is `cStar₃ = 2π²/(33 log 2) ≈ 0.863` (`mixingLengthAt₃_of_lt`,
   `not_mixingLengthAt₃_of_gt`). **`not_mixingLengthAt_start`** (any simple group): a model whose count is
   `(1 + κc_s)/(κ c₀(b)) ≤ cb + d` with a start `c₀(b) ≤ (A + ε)/b` makes the pure exponential mixing input false
   when `Aκ < 2 log 2 · slope`. **`not_mixingLengthAt_matched₃`**: at `SU(3)`, with a gain `κ ≤ 3/16` and the
   matched start `A = 6`, the input is false: `c ≥ 8/9 > cStar₃`, the ratio `44 log 2/(3π²) = 1.030` again
   (`gap₃`: `9/8 < 33 log 2/(2π²)` is `mk_above`).

6. **On the routes.** `jointExistenceWithGapAt₃_of_terminal`: the terminal asks `JointExistenceWithGapAt gauge₃`.
   `mixingByGroup_at₃`: the door `MixingExponent.MixingByGroup` has a witness at `SU(3)`, and it is not the
   heat-kernel model's scale at the matched start.

## The two numbers of the model at `SU(3)` (laboratory, `scratch_su3mk`)

* **The matched start `A₃ = 6`.** Their price is `1 − Re tr u/3 ≈ |X|²/3` for `u = e^X`, `|X|² = −½ tr X²`; their
  weight `e^{−β · price}` against the heat kernel `e^{−|X|²/c}` (the convention of `HeatSlope`: `e^{(c/4)Δ}`,
  `w_c = Σ d_λ e^{−c C₂(λ)} χ_λ`, `C₂` the physicists' Casimir) gives `c₀ = 3/β = 6/b`, `b = 2β`. At `SU(N)`,
  `A_N = 2N`; at `SO(3) × ℤ/2` in `U(7)` it is `7/2` (`MixCount.MatchedStart`).
* **The gain `κ₃ = 3/16`.** The bond-moved weight `w_c⁴` is the heat measure at `c/4` tilted by `j³`,
  `j = Π_{α>0} (α/2)/sin(α/2)` (the Gaussians cancel, `HeatSlope.gaussian_cancels`), and `log j³ ≈ Σ_α α²/8 =
  N|X|²/4`. The bond-moved mean of `Re χ_F/N` drops by `Var(|X|²)/4 = (N² − 1)c²/128`, and the decimation
  `e^{−C_F R} = (mean)⁴`, `C_F = (N² − 1)/(2N)`, gives `R(c) = c + (N/16)c² + O(c³)`: `κ_N = N/16`, `1/8` at `SU(2)`
  (`MixCount.kappa_le`'s ceiling) and `3/16` at `SU(3)`. The laboratory computes `R(c)` at `SU(3)` from the image
  sum on the maximal torus and finds `(R(c) − c)/c² → 0.1875`.

So `A_N κ_N = N²/8` and `2 log 2 · slope_N = 11N² log 2/(6π²)`: the ratio `44 log 2/(3π²)` is the same at every
`SU(N)`. The heat-kernel Migdal–Kadanoff model runs `1.030` times too fast at `SU(3)` as at `SO(3) × ℤ/2`; the
hierarchical line's verdict of `MixCount` (its mixing input is false at the matched start) is not an accident of
`SO(3)`.

## What is not here

* No `SU(3)` heat-kernel Migdal–Kadanoff family in Lean (the analogue of `HeatFamily`): `κ ≤ 3/16` and the start are
  hypotheses of `not_mixingLengthAt_matched₃`; the laboratory gives their values.
* The door itself (`HierarchicalDoor.jointExistenceWithGapAt₂_of_model`) is built only at `SO(3) × ℤ/2`.

Standard axioms (checked 2026-11-24).
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.SU3Group

open Matrix NormedSpace Complex
open scoped Matrix.Norms.Frobenius
open YangMills.StiffnessDoor YangMills.MixingExponent YangMills.SpecialUnitary

/-- Complex `3 × 3` matrices, indexed as their `UnitaryRepresentation 2`. -/
abbrev M3 := Matrix (Fin (2 + 1)) (Fin (2 + 1)) ℂ

/-! ## 1. `SU(3)` as a `GaugeGroup` -/

/-- **`det (exp X) = e^{tr X}` for a skew-Hermitian `X`**, through the spectral theorem for `−iX`. -/
theorem det_exp_skew {X : M3} (hX : star X = -X) : (exp X).det = Complex.exp X.trace := by
  set H : M3 := (-Complex.I) • X with hH
  have hHerm : H.IsHermitian := by
    unfold Matrix.IsHermitian
    rw [hH, Matrix.conjTranspose_smul, ← Matrix.star_eq_conjTranspose, hX]
    simp [smul_neg]
  have hXH : X = Complex.I • H := by
    rw [hH, smul_smul]; simp
  have hs := hHerm.spectral_theorem
  set U := hHerm.eigenvectorUnitary
  set D : M3 := diagonal (RCLike.ofReal ∘ hHerm.eigenvalues)
  have hU : (U : M3) * star (U : M3) = 1 := Matrix.mem_unitaryGroup_iff.mp U.2
  have hU' : star (U : M3) * (U : M3) = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
  have hinv : (U : M3)⁻¹ = star (U : M3) := Matrix.inv_eq_right_inv hU
  have hHe : H = (U : M3) * D * (U : M3)⁻¹ := by
    rw [hinv]; exact hs
  have hunit : IsUnit (U : M3) := ⟨⟨(U : M3), star (U : M3), hU, hU'⟩, rfl⟩
  have hdu : IsUnit (U : M3).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hX2 : X = (U : M3) * (Complex.I • D) * (U : M3)⁻¹ := by
    rw [hXH, hHe]; simp
  rw [hX2, Matrix.exp_conj _ _ hunit, Matrix.det_mul, Matrix.det_mul]
  have hdet : (U : M3).det * ((U : M3)⁻¹).det = 1 := by
    rw [← Matrix.det_mul, Matrix.mul_nonsing_inv _ hdu, Matrix.det_one]
  have hD : Complex.I • D = diagonal (fun i => Complex.I * (hHerm.eigenvalues i : ℂ)) := by
    ext i j; by_cases h : i = j <;> simp [D, diagonal, h]
  rw [hD, Matrix.exp_diagonal, Matrix.det_diagonal]
  have htr : ((U : M3) * diagonal (fun i => Complex.I * (hHerm.eigenvalues i : ℂ)) * (U : M3)⁻¹).trace
      = ∑ i, Complex.I * (hHerm.eigenvalues i : ℂ) := by
    rw [Matrix.trace_mul_cycle, Matrix.nonsing_inv_mul _ hdu, one_mul, Matrix.trace_diagonal]
  rw [htr, Complex.exp_sum]
  have e : ∀ i, (exp (fun i => Complex.I * (hHerm.eigenvalues i : ℂ))) i
      = Complex.exp (Complex.I * (hHerm.eigenvalues i : ℂ)) := by
    intro i
    rw [Pi.exp_def, Complex.exp_eq_exp_ℂ]
  simp only [e]
  calc (U : M3).det * (∏ i, Complex.exp (Complex.I * (hHerm.eigenvalues i : ℂ))) * ((U : M3)⁻¹).det
      = ((U : M3).det * ((U : M3)⁻¹).det) * ∏ i, Complex.exp (Complex.I * (hHerm.eigenvalues i : ℂ)) := by ring
    _ = _ := by rw [hdet, one_mul]

/-- `SU(3)` in their library's gauge structure: `SpecialUnitary.suGauge 2`, written as the structure so that
`G₃.Mat` is `Matrix (Fin (2 + 1)) (Fin (2 + 1)) ℂ` by reducible unfolding. -/
abbrev G₃ : YM.Gauge := ⟨2, suSubgroup 2, isClosed_suSubgroup 2⟩

lemma G₃_eq : G₃ = suGauge 2 := rfl

/-- **`SU(3)` as a `GaugeGroup`**, with their `YM.Gauge.lie` as its Lie algebra. -/
def gauge₃ : GaugeGroup where
  n := 2
  image := suSubgroup 2
  imageClosed := isClosed_suSubgroup 2
  lieAlgebra := G₃.lie
  generates _ := Iff.rfl

lemma core₃ : gauge₃.core = G₃ := rfl

lemma star_smul_skew {X : M3} (hs : star X = -X) (t : ℝ) : star (t • X) = -(t • X) := by
  rw [star_smul, hs, star_trivial, smul_neg]

/-- A complex number `z` with `e^{tz} = 1` for every real `t` is `0`. -/
lemma eq_zero_of_exp {z : ℂ} (h : ∀ t : ℝ, Complex.exp (t * z) = 1) : z = 0 := by
  have d : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * z)) (Complex.exp ((0 : ℝ) * z) * z) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * z) z 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const z
    exact h1.cexp
  have hc : (fun t : ℝ => Complex.exp ((t : ℂ) * z)) = fun _ => 1 := funext h
  rw [hc] at d
  have := d.unique (hasDerivAt_const _ _)
  simpa using this

/-- **The Lie algebra of `SU(3)` is `su(3)`**: the traceless skew-Hermitian matrices. -/
theorem mem_lie_iff {X : M3} : X ∈ G₃.lie ↔ star X = -X ∧ X.trace = 0 := by
  constructor
  · intro h
    have hs : star X = -X := G₃.generates_skew h
    refine ⟨hs, eq_zero_of_exp fun t => ?_⟩
    obtain ⟨u, hu⟩ := (YM.Gauge.mem_lie G₃).mp h t
    have hdet : (G₃.mat u).det = 1 := (mem_suSubgroup 2 u.1).mp u.2
    rw [hu, det_exp_skew (star_smul_skew hs t), Matrix.trace_smul] at hdet
    simpa [Complex.real_smul] using hdet
  · rintro ⟨hs, htr⟩ t
    have hst := star_smul_skew hs t
    have hu : exp (t • X) ∈ Matrix.unitaryGroup (Fin (2 + 1)) ℂ :=
      exp_mem_unitary_of_mem_skewAdjoint (skewAdjoint.mem_iff.mpr hst)
    have hd : (exp (t • X)).det = 1 := by
      rw [det_exp_skew hst, Matrix.trace_smul, htr, smul_zero, Complex.exp_zero]
    exact ⟨⟨⟨exp (t • X), hu⟩, (mem_suSubgroup 2 _).mpr hd⟩, rfl⟩

/-! ## 2. Coordinates and the bracket table -/

/-- The traceless skew-Hermitian matrix with coordinates `c`: Cartan `c₀ H₁ + c₁ H₂`, root planes `(c₂, c₃)`,
`(c₄, c₅)`, `(c₆, c₇)` for `01`, `02`, `12` (`c_{2m} A_jk + c_{2m+1} S_jk`). -/
def sv (c : Fin 8 → ℝ) : M3 :=
  !![I * c 0, c 2 + I * c 3, c 4 + I * c 5;
     -(c 2 : ℂ) + I * c 3, I * (c 1 - c 0), c 6 + I * c 7;
     -(c 4 : ℂ) + I * c 5, -(c 6 : ℂ) + I * c 7, -(I * c 1)]

/-- The coordinates of a matrix. -/
def co (X : M3) : Fin 8 → ℝ :=
  ![(X 0 0).im, -(X 2 2).im, (X 0 1).re, (X 0 1).im, (X 0 2).re, (X 0 2).im, (X 1 2).re, (X 1 2).im]

/-- The structure constants: `[sv c, sv d] = sv (brk c d)`. -/
def brk (c d : Fin 8 → ℝ) : Fin 8 → ℝ :=
  ![2 * c 2 * d 3 - 2 * c 3 * d 2 + 2 * c 4 * d 5 - 2 * c 5 * d 4,
    2 * c 4 * d 5 - 2 * c 5 * d 4 + 2 * c 6 * d 7 - 2 * c 7 * d 6,
    -2 * c 0 * d 3 + c 1 * d 3 + 2 * c 3 * d 0 - c 3 * d 1 - c 4 * d 6 - c 5 * d 7 + c 6 * d 4 + c 7 * d 5,
    2 * c 0 * d 2 - c 1 * d 2 - 2 * c 2 * d 0 + c 2 * d 1 + c 4 * d 7 - c 5 * d 6 + c 6 * d 5 - c 7 * d 4,
    -c 0 * d 5 - c 1 * d 5 + c 2 * d 6 - c 3 * d 7 + c 5 * d 0 + c 5 * d 1 - c 6 * d 2 + c 7 * d 3,
    c 0 * d 4 + c 1 * d 4 + c 2 * d 7 + c 3 * d 6 - c 4 * d 0 - c 4 * d 1 - c 6 * d 3 - c 7 * d 2,
    c 0 * d 7 - 2 * c 1 * d 7 - c 2 * d 4 - c 3 * d 5 + c 4 * d 2 + c 5 * d 3 - c 7 * d 0 + 2 * c 7 * d 1,
    -c 0 * d 6 + 2 * c 1 * d 6 - c 2 * d 5 + c 3 * d 4 - c 4 * d 3 + c 5 * d 2 + c 6 * d 0 - 2 * c 6 * d 1]

theorem br_sv (c d : Fin 8 → ℝ) : sv c * sv d - sv d * sv c = sv (brk c d) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sv, brk, Complex.ext_iff] <;> constructor <;> ring

theorem sv_add (c d : Fin 8 → ℝ) : sv (c + d) = sv c + sv d := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sv] <;> ring

theorem sv_smul (r : ℝ) (c : Fin 8 → ℝ) : sv (r • c) = r • sv c := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sv, Complex.ext_iff]; ring_nf

theorem star_sv (c : Fin 8 → ℝ) : star (sv c) = -sv c := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sv, Matrix.star_apply, Complex.ext_iff]

theorem trace_sv (c : Fin 8 → ℝ) : (sv c).trace = 0 := by
  simp [sv, Matrix.trace, Fin.sum_univ_three]; ring

theorem co_sv (c : Fin 8 → ℝ) : co (sv c) = c := by
  funext k; fin_cases k <;> simp [sv, co]

/-- `sv` as a real-linear map. -/
def svL : (Fin 8 → ℝ) →ₗ[ℝ] M3 where
  toFun := sv
  map_add' := sv_add
  map_smul' r c := sv_smul r c

lemma sv_mem (c : Fin 8 → ℝ) : sv c ∈ G₃.lie := mem_lie_iff.mpr ⟨star_sv c, trace_sv c⟩

/-- A traceless skew-Hermitian matrix is `sv` of its coordinates. -/
theorem eq_sv {X : M3} (hs : star X = -X) (htr : X.trace = 0) : X = sv (co X) := by
  have hsk : ∀ i j, X j i = -star (X i j) := by
    intro i j
    have h1 := congrFun (congrFun hs i) j
    simp only [Matrix.star_apply, Matrix.neg_apply] at h1
    have h2 := congrArg star h1
    simpa using h2
  have hre : ∀ i j, (X j i).re = -(X i j).re := fun i j => by rw [hsk i j]; simp
  have him : ∀ i j, (X j i).im = (X i j).im := fun i j => by rw [hsk i j]; simp
  have hd : ∀ i, (X i i).re = 0 := fun i => by have := hre i i; linarith
  have ht : (X 0 0).im + (X 1 1).im + (X 2 2).im = 0 := by
    have := congrArg Complex.im htr
    simpa [Matrix.trace, Fin.sum_univ_three] using this
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [sv, co, hd] <;> linarith [hre 0 1, hre 0 2, hre 1 2, him 0 1, him 0 2, him 1 2]

/-- **Every generator of `SU(3)` is `sv` of its coordinates.** -/
theorem lie_eq {X : M3} (h : X ∈ G₃.lie) : X = sv (co X) :=
  eq_sv (mem_lie_iff.mp h).1 (mem_lie_iff.mp h).2

/-! ## 3. `SU(3)` is simple -/

/-- The coordinate vectors: `u 0 = H₁`, `u 1 = H₂`, `u 2 = A₀₁`, `u 3 = S₀₁`, `u 4 = A₀₂`, …, `u 7 = S₁₂`. -/
def u (k : Fin 8) : Fin 8 → ℝ := Pi.single k 1

lemma sum_u (c : Fin 8 → ℝ) : c = ∑ k, c k • u k := by
  funext i; fin_cases i <;> simp [u, Fin.sum_univ_eight]

lemma brk_u0 (d : Fin 8 → ℝ) : brk (u 0) d = ![0, 0, -2 * d 3, 2 * d 2, -d 5, d 4, d 7, -d 6] := by
  funext i; fin_cases i <;> simp [brk, u]
lemma brk_u1 (d : Fin 8 → ℝ) : brk (u 1) d = ![0, 0, d 3, -d 2, -d 5, d 4, -2 * d 7, 2 * d 6] := by
  funext i; fin_cases i <;> simp [brk, u]
lemma brk_u01 (d : Fin 8 → ℝ) :
    brk (u 0 + u 1) d = ![0, 0, -d 3, d 2, -2 * d 5, 2 * d 4, -d 7, d 6] := by
  funext i; fin_cases i <;> simp [brk, u] <;> ring
lemma brk_u2 (d : Fin 8 → ℝ) : brk (u 2) d = ![2 * d 3, 0, 0, d 1 - 2 * d 0, d 6, d 7, -d 4, -d 5] := by
  funext i; fin_cases i <;> simp [brk, u]; ring
lemma brk_u4 (d : Fin 8 → ℝ) : brk (u 4) d =
    ![2 * d 5, 2 * d 5, -d 6, d 7, 0, -(d 0 + d 1), d 2, -d 3] := by
  funext i; fin_cases i <;> simp [brk, u]; ring

/-- `ad_{H₁}⁴ + ad_{H₁}²` is `12` on the root plane `01` and `0` elsewhere. -/
lemma P01 (c : Fin 8 → ℝ) :
    (1 / 12 : ℝ) • (brk (u 0) (brk (u 0) (brk (u 0) (brk (u 0) c))) + brk (u 0) (brk (u 0) c)) =
      ![0, 0, c 2, c 3, 0, 0, 0, 0] := by
  simp only [brk_u0]
  funext i; fin_cases i <;> simp <;> ring

/-- `ad_{H₁+H₂}⁴ + ad_{H₁+H₂}²` is `12` on the root plane `02` and `0` elsewhere. -/
lemma P02 (c : Fin 8 → ℝ) :
    (1 / 12 : ℝ) • (brk (u 0 + u 1) (brk (u 0 + u 1) (brk (u 0 + u 1) (brk (u 0 + u 1) c))) +
      brk (u 0 + u 1) (brk (u 0 + u 1) c)) = ![0, 0, 0, 0, c 4, c 5, 0, 0] := by
  simp only [brk_u01]
  funext i; fin_cases i <;> simp <;> ring

/-- `ad_{H₂}⁴ + ad_{H₂}²` is `12` on the root plane `12` and `0` elsewhere. -/
lemma P12 (c : Fin 8 → ℝ) :
    (1 / 12 : ℝ) • (brk (u 1) (brk (u 1) (brk (u 1) (brk (u 1) c))) + brk (u 1) (brk (u 1) c)) =
      ![0, 0, 0, 0, 0, 0, c 6, c 7] := by
  simp only [brk_u1]
  funext i; fin_cases i <;> simp <;> ring

/-- The brackets of coordinate vectors that the simplicity proof walks along. -/
lemma pairs : brk (u 0) (u 2) = (2 : ℝ) • u 3 ∧ brk (u 2) (u 3) = (2 : ℝ) • u 0 ∧ brk (u 4) (u 2) = u 6 ∧
    brk (u 2) (u 6) = u 4 ∧ brk (u 0) (u 4) = u 5 ∧ brk (u 1) (u 6) = (2 : ℝ) • u 7 ∧
    brk (u 6) (u 7) = (2 : ℝ) • u 1 ∧ brk (u 2) (u 4) = -u 6 ∧ brk (u 4) (u 6) = -u 2 ∧
    brk (u 0) (u 3) = (-2 : ℝ) • u 2 ∧ brk (u 0) (u 5) = -u 4 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> funext i <;> fin_cases i <;> simp [brk, u]

lemma sq_add_sq_ne {a b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) : a ^ 2 + b ^ 2 ≠ 0 := by
  rcases h with h | h
  · have := pow_pos (abs_pos.mpr h) 2
    rw [sq_abs] at this
    positivity
  · have := pow_pos (abs_pos.mpr h) 2
    rw [sq_abs] at this
    positivity

/-- **An `ad`-invariant subspace of the coordinates is `0` or everything.** -/
theorem invariant_eq {J : Submodule ℝ (Fin 8 → ℝ)} (hJ : ∀ e c, c ∈ J → brk e c ∈ J) : J = ⊥ ∨ J = ⊤ := by
  by_cases hbot : J = ⊥
  · exact Or.inl hbot
  right
  obtain ⟨c, hc, hc0⟩ := (Submodule.ne_bot_iff J).mp hbot
  have unsmul : ∀ (r : ℝ) (v : Fin 8 → ℝ), r ≠ 0 → r • v ∈ J → v ∈ J := fun r v hr h => by
    have := J.smul_mem r⁻¹ h
    rwa [smul_smul, inv_mul_cancel₀ hr, one_smul] at this
  have step : ∀ e a v, a ∈ J → brk e a = v → v ∈ J := fun e a v ha h => h ▸ hJ e a ha
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11⟩ := pairs
  have all2 : u 2 ∈ J → ∀ k, u k ∈ J := by
    intro h2
    have h3 : u 3 ∈ J := unsmul 2 _ two_ne_zero (step _ _ _ h2 p1)
    have h0 : u 0 ∈ J := unsmul 2 _ two_ne_zero (step _ _ _ h3 p2)
    have h6 : u 6 ∈ J := step _ _ _ h2 p3
    have h4 : u 4 ∈ J := step _ _ _ h6 p4
    have h5 : u 5 ∈ J := step _ _ _ h4 p5
    have h7 : u 7 ∈ J := unsmul 2 _ two_ne_zero (step _ _ _ h6 p6)
    have h1 : u 1 ∈ J := unsmul 2 _ two_ne_zero (step _ _ _ h7 p7)
    intro k; fin_cases k <;> assumption
  have of6 : u 6 ∈ J → u 2 ∈ J := fun h6 => J.neg_mem_iff.mp (step _ _ _ h6 p9)
  have of4 : u 4 ∈ J → u 2 ∈ J := fun h4 => of6 (J.neg_mem_iff.mp (step _ _ _ h4 p8))
  have iter : ∀ e, (1 / 12 : ℝ) • (brk e (brk e (brk e (brk e c))) + brk e (brk e c)) ∈ J := fun e =>
    J.smul_mem _ (J.add_mem (hJ _ _ (hJ _ _ (hJ _ _ (hJ _ _ hc)))) (hJ _ _ (hJ _ _ hc)))
  have h2 : u 2 ∈ J := by
    by_cases h23 : c 2 ≠ 0 ∨ c 3 ≠ 0
    · have hp := iter (u 0)
      rw [P01] at hp
      have hq := hJ (u 0) _ hp
      have e : c 2 • (![0, 0, c 2, c 3, 0, 0, 0, 0] : Fin 8 → ℝ) - (c 3 / 2) • brk (u 0) ![0, 0, c 2, c 3, 0, 0, 0, 0]
          = (c 2 ^ 2 + c 3 ^ 2) • u 2 := by
        rw [brk_u0]; funext i; fin_cases i <;> simp [u] <;> ring
      exact unsmul _ _ (sq_add_sq_ne h23) (e ▸ J.sub_mem (J.smul_mem _ hp) (J.smul_mem _ hq))
    by_cases h45 : c 4 ≠ 0 ∨ c 5 ≠ 0
    · have hp := iter (u 0 + u 1)
      rw [P02] at hp
      have hq := hJ (u 0 + u 1) _ hp
      have e : c 4 • (![0, 0, 0, 0, c 4, c 5, 0, 0] : Fin 8 → ℝ) -
          (c 5 / 2) • brk (u 0 + u 1) ![0, 0, 0, 0, c 4, c 5, 0, 0] = (c 4 ^ 2 + c 5 ^ 2) • u 4 := by
        rw [brk_u01]; funext i; fin_cases i <;> simp [u] <;> ring
      exact of4 (unsmul _ _ (sq_add_sq_ne h45) (e ▸ J.sub_mem (J.smul_mem _ hp) (J.smul_mem _ hq)))
    by_cases h67 : c 6 ≠ 0 ∨ c 7 ≠ 0
    · have hp := iter (u 1)
      rw [P12] at hp
      have hq := hJ (u 1) _ hp
      have e : c 6 • (![0, 0, 0, 0, 0, 0, c 6, c 7] : Fin 8 → ℝ) - (c 7 / 2) • brk (u 1) ![0, 0, 0, 0, 0, 0, c 6, c 7]
          = (c 6 ^ 2 + c 7 ^ 2) • u 6 := by
        rw [brk_u1]; funext i; fin_cases i <;> simp [u] <;> ring
      exact of6 (unsmul _ _ (sq_add_sq_ne h67) (e ▸ J.sub_mem (J.smul_mem _ hp) (J.smul_mem _ hq)))
    simp only [not_or, not_not] at h23 h45 h67
    obtain ⟨e2, e3⟩ := h23
    obtain ⟨e4, e5⟩ := h45
    obtain ⟨e6, e7⟩ := h67
    have hA : brk (u 2) c = (c 1 - 2 * c 0) • u 3 := by
      rw [brk_u2]; funext i; fin_cases i <;> simp [u, e3, e4, e5, e6, e7]
    have hB : brk (u 4) c = (-(c 0 + c 1)) • u 5 := by
      rw [brk_u4]; funext i; fin_cases i <;> simp [u, e2, e3, e5, e6, e7]
    by_cases hα : c 1 - 2 * c 0 = 0
    · have hβ : -(c 0 + c 1) ≠ 0 := by
        intro h0
        apply hc0
        have h0' : c 0 = 0 := by linarith
        have h1' : c 1 = 0 := by linarith
        funext i; fin_cases i <;> simp [h0', h1', e2, e3, e4, e5, e6, e7]
      have h5 : u 5 ∈ J := unsmul _ _ hβ (hB ▸ hJ (u 4) c hc)
      exact of4 (J.neg_mem_iff.mp (step _ _ _ h5 p11))
    · have h3 : u 3 ∈ J := unsmul _ _ hα (hA ▸ hJ (u 2) c hc)
      exact unsmul (-2) _ (by norm_num) (step _ _ _ h3 p10)
  have hall := all2 h2
  rw [eq_top_iff]
  intro v _
  rw [sum_u v]
  exact J.sum_mem fun k _ => J.smul_mem _ (hall k)

/-- **`SU(3)` is simple**: its Lie algebra `su(3)` is nonabelian and has no ideal but `0` and itself. -/
theorem isSimple₃ : gauge₃.IsSimple := by
  unfold gauge₃ GaugeGroup.IsSimple
  refine ⟨⟨sv (u 0), sv_mem _, sv (u 2), sv_mem _, ?_⟩, ?_⟩
  · show sv (u 0) * sv (u 2) - sv (u 2) * sv (u 0) ≠ 0
    rw [br_sv, pairs.1]
    intro h
    have := congrFun (congrFun h 0) 1
    simp [sv, u] at this
  · intro I hI hbr
    let J : Submodule ℝ (Fin 8 → ℝ) := I.comap svL
    have hJ : ∀ e c, c ∈ J → brk e c ∈ J := fun e c hc => by
      show sv (brk e c) ∈ I
      rw [← br_sv]
      exact hbr _ (sv_mem e) _ hc
    have hco : ∀ Y ∈ I, co Y ∈ J := fun Y hY => by
      show sv (co Y) ∈ I
      rw [← lie_eq (hI hY)]
      exact hY
    rcases invariant_eq hJ with h | h
    · left
      rw [eq_bot_iff]
      intro Y hY
      have h0 : co Y = 0 := by
        have := hco Y hY
        rw [h] at this
        exact (Submodule.mem_bot ℝ).mp this
      rw [Submodule.mem_bot, lie_eq (hI hY), h0]
      ext i j; fin_cases i <;> fin_cases j <;> simp [sv]
    · right
      refine le_antisymm hI fun X hX => ?_
      have : co X ∈ J := h ▸ Submodule.mem_top
      rw [lie_eq hX]
      exact this

/-! ## 4. Their Casimir at `SU(3)` is 18 -/

local notation "pc" => YM.Gauge.projectColor G₃

lemma colorMat_pc {X : G₃.Mat} (h : X ∈ G₃.lie) : G₃.colorMat (pc X) = X := G₃.colorMat_project_self h

lemma ad_pc (e d : Fin 8 → ℝ) : G₃.ad (pc (sv e)) (pc (sv d)) = pc (sv (brk e d)) := by
  show pc (G₃.colorMat (pc (sv e)) * G₃.colorMat (pc (sv d)) -
    G₃.colorMat (pc (sv d)) * G₃.colorMat (pc (sv e))) = _
  rw [colorMat_pc (sv_mem e), colorMat_pc (sv_mem d), br_sv]

/-- The colours of the eight coordinate generators. -/
def v (k : Fin 8) : G₃.Color := pc (sv (u k))

lemma sv_sum (c : Fin 8 → ℝ) : sv c = ∑ k, c k • sv (u k) := by
  have h := map_sum svL (fun k => c k • u k) Finset.univ
  simp only [map_smul] at h
  rw [← sum_u] at h
  exact h

lemma pc_sv (c : Fin 8 → ℝ) : pc (sv c) = ∑ k, c k • v k := by
  rw [sv_sum, map_sum]
  simp only [map_smul, v]

lemma v_li : LinearIndependent ℝ v := by
  apply LinearIndependent.of_comp G₃.colorMat
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have e : ∑ k, g k • (G₃.colorMat ∘ v) k = sv g := by
    rw [sv_sum]
    exact Finset.sum_congr rfl fun k _ => by simp only [Function.comp, v, colorMat_pc (sv_mem _)]
  rw [e] at hg
  have := co_sv g
  rw [hg] at this
  intro k
  rw [← this]
  fin_cases k <;> simp [co]

lemma v_span : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
  intro c _
  rw [← G₃.project_colorMat c, lie_eq (G₃.colorMat_mem c), pc_sv]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

/-- **A basis of the colours of `SU(3)`**: the colours of `H₁, H₂, A₀₁, S₀₁, A₀₂, S₀₂, A₁₂, S₁₂`. -/
def bas : Module.Basis (Fin 8) ℝ G₃.Color := Module.Basis.mk v_li v_span

lemma bas_apply (k : Fin 8) : bas k = v k := Module.Basis.mk_apply _ _ _

lemma repr_pc (c : Fin 8 → ℝ) (k : Fin 8) : bas.repr (pc (sv c)) k = c k := by
  have h : pc (sv c) = ∑ i, c i • bas i := by
    rw [pc_sv]; simp only [bas_apply]
  rw [h, Module.Basis.repr_sum_self]

/-- **`tr(ad_{A₀₁}²) = −12`**: the Killing form of `su(3)` is `6 tr(XY)`. -/
theorem trace_adA : LinearMap.trace ℝ G₃.Color (G₃.ad (pc (sv (u 2))) * G₃.ad (pc (sv (u 2)))) = -12 := by
  rw [LinearMap.trace_eq_matrix_trace ℝ bas, Matrix.trace, Fin.sum_univ_eight]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, Module.End.mul_apply, bas_apply, v, ad_pc, repr_pc]
  simp only [brk_u2]
  simp [u]
  norm_num

lemma trace_AA : (sv (u 2) * sv (u 2)).trace = -2 := by
  simp [sv, u, Matrix.trace, Fin.sum_univ_three]
  norm_num

/-- **`‖A₀₁‖² = 2/3`** in their colour metric `−(1/3) tr(XY)`. -/
lemma inner_AA : inner ℝ (pc (sv (u 2))) (pc (sv (u 2))) = 2 / 3 := by
  have h := G₃.trace_color (pc (sv (u 2))) (pc (sv (u 2)))
  rw [colorMat_pc (sv_mem _), trace_AA] at h
  have hr : (G₃.repDim : ℝ) = 3 := by
    show ((2 + 1 : ℕ) : ℝ) = 3
    norm_num
  rw [hr] at h
  norm_num at h
  rw [real_inner_self_eq_norm_sq]
  linarith

lemma simple₃ : G₃.Simple := by
  rw [← core₃]
  exact GaugeGroup.coreSimple isSimple₃

/-- **The Casimir of `SU(3)` is 18** (their `casimir`, through their `trace_adjoint`): `2N²`. -/
theorem casimir₃ : G₃.casimir = 18 := by
  have h := YM.Gauge.trace_adjoint simple₃ (pc (sv (u 2))) (pc (sv (u 2)))
  rw [trace_adA, inner_AA] at h
  linarith

/-- **Their slope at `SU(3)`**: `11 · 18/(24π²) = 33/(4π²)`. -/
theorem slope₃ : gauge₃.core.slopeConstant = 33 / (4 * Real.pi ^ 2) := by
  show 11 * G₃.casimir / (24 * Real.pi ^ 2) = _
  rw [casimir₃]
  ring

lemma slope₃_pos : 0 < gauge₃.core.slopeConstant := by
  rw [slope₃]
  have := Real.pi_pos
  positivity

/-! ## 5. The Migdal–Kadanoff exponent at `SU(3)` -/

/-- **The threshold at `SU(3)`**: `c*₃ = 2π²/(33 log 2) ≈ 0.863`. -/
def cStar₃ : ℝ := 2 * Real.pi ^ 2 / (33 * Real.log 2)

theorem two_cStar₃ : 2 * (cStar₃ * Real.log 2) * gauge₃.core.slopeConstant = 1 := by
  rw [slope₃, cStar₃]
  have hl := Real.log_pos one_lt_two
  have hp := Real.pi_pos
  field_simp
  ring

/-- Below the threshold the pure exponential input is a theorem at `SU(3)`. -/
theorem mixingLengthAt₃_of_lt {c d qb : ℝ} (hq0 : 0 < qb) (hq1 : qb < 1) (hc0 : 0 ≤ c) (hc : c < cStar₃) :
    MixingLengthAt gauge₃ (HierarchicalDoor.mixScale c d qb) := by
  apply MixCount.mixingLengthAt_mixScale gauge₃ hq0 hq1 hc0
  have hl := Real.log_pos one_lt_two
  have := two_cStar₃
  have h1 : c * Real.log 2 < cStar₃ * Real.log 2 := mul_lt_mul_of_pos_right hc hl
  nlinarith [slope₃_pos]

/-- Above the threshold it is false at `SU(3)`. -/
theorem not_mixingLengthAt₃_of_gt {c d qb : ℝ} (hq0 : 0 < qb) (hq1 : qb < 1) (hc : cStar₃ < c) :
    ¬ MixingLengthAt gauge₃ (HierarchicalDoor.mixScale c d qb) := by
  apply MixCount.not_mixingLengthAt_mixScale gauge₃ isSimple₃ hq0 hq1
  have hl := Real.log_pos one_lt_two
  have := two_cStar₃
  have h1 : cStar₃ * Real.log 2 < c * Real.log 2 := mul_lt_mul_of_pos_right hc hl
  nlinarith [slope₃_pos]

/-- **A start below the exponent makes the input false** (any simple group): if `Aκ < 2 log 2 · slope`, a count
`(1 + κc_s)/(κ c₀(b)) ≤ cb + d` with a start `c₀(b) ≤ (A + ε)/b` for large `b` (every `ε > 0`) has
`2(c log 2) slope > 1`, so `MixingLengthAt g (mixScale c d q_b)` is false. -/
theorem not_mixingLengthAt_start (g : GaugeGroup) (hg : g.IsSimple) {A κ cs c d qb : ℝ} (hA : 0 < A)
    (hκ : 0 < κ) (hcs : 0 ≤ cs) (hgap : A * κ < 2 * Real.log 2 * g.core.slopeConstant) {c₀ : ℝ → ℝ}
    (hpos : ∀ b, 0 ≤ b → 0 < c₀ b) (hcd : ∀ b, 0 ≤ b → (1 + κ * cs) / (κ * c₀ b) ≤ c * b + d)
    (hM : ∀ ε : ℝ, 0 < ε → ∃ b₁ : ℝ, ∀ b, b₁ ≤ b → c₀ b ≤ (A + ε) / b) (hq0 : 0 < qb) (hq1 : qb < 1) :
    ¬ MixingLengthAt g (HierarchicalDoor.mixScale c d qb) := by
  set s := g.core.slopeConstant with hs
  have hs0 : 0 < s := YM.Gauge.slopeConstant_pos (GaugeGroup.coreSimple hg)
  have hl := Real.log_pos one_lt_two
  have hAlt : A < 2 * Real.log 2 * s / κ := by rw [lt_div_iff₀ hκ]; linarith
  set ε := (2 * Real.log 2 * s / κ - A) / 2 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  obtain ⟨b₁, hb₁⟩ := hM ε hε0
  have hA' : 0 < A + ε := by linarith
  have hAκ : (A + ε) * κ < 2 * Real.log 2 * s := by
    have : A + ε < 2 * Real.log 2 * s / κ := by rw [hε]; linarith
    rwa [lt_div_iff₀ hκ] at this
  set K := (1 + κ * cs) / κ with hKdef
  have hκcs : 0 ≤ κ * cs := mul_nonneg hκ.le hcs
  have hK : 1 / κ ≤ K := div_le_div_of_nonneg_right (by linarith) hκ.le
  have hK0 : 0 ≤ K := le_trans (by positivity) hK
  have hcd' : ∀ b, 0 ≤ b → K / c₀ b ≤ c * b + d := fun b hb => by
    have := hcd b hb
    rwa [← div_div] at this
  have hc := MixCount.slope_ge_of_count hK0 hA' hpos hcd' hb₁
  apply MixCount.not_mixingLengthAt_mixScale g hg hq0 hq1
  have h1 : 1 / (κ * (A + ε)) ≤ c := by
    calc 1 / (κ * (A + ε)) = (1 / κ) / (A + ε) := by rw [div_div]
      _ ≤ K / (A + ε) := div_le_div_of_nonneg_right hK hA'.le
      _ ≤ c := hc
  have h2 : 1 < 2 * (1 / (κ * (A + ε)) * Real.log 2) * s := by
    rw [show 2 * (1 / (κ * (A + ε)) * Real.log 2) * s = 2 * Real.log 2 * s / (κ * (A + ε)) by ring,
      lt_div_iff₀ (by positivity)]
    linarith
  have h3 : 2 * (1 / (κ * (A + ε)) * Real.log 2) * s ≤ 2 * (c * Real.log 2) * s := by gcongr
  linarith

/-- **`6 · 3/16 < 2 log 2 · slope₃`**, i.e. `9/8 < 33 log 2/(2π²)`: `MixCount.mk_above`, `3π² < 44 log 2`. -/
lemma gap₃ : 6 * (3 / 16) < 2 * Real.log 2 * gauge₃.core.slopeConstant := by
  rw [slope₃]
  have hp : 0 < Real.pi ^ 2 := by positivity
  rw [show 2 * Real.log 2 * (33 / (4 * Real.pi ^ 2)) = (66 * Real.log 2) / (4 * Real.pi ^ 2) by ring,
    lt_div_iff₀ (by positivity)]
  nlinarith [MixCount.mk_above]

/-- **At `SU(3)`'s matched start the pure exponential input is false for every count the gain allows.** With a gain
`κ ≤ 3/16` (`κ₃ = N/16`, the heat-kernel model's one-loop gain) and a start at most `(6 + ε)/b` (their weight's
`3/β`, `b = 2β`), every `(c, d)` with `(1 + κc_s)/(κ c₀(b)) ≤ cb + d` has `c ≥ 8/9 > cStar₃`. -/
theorem not_mixingLengthAt_matched₃ {κ cs c d qb : ℝ} (hκ : 0 < κ) (hκ3 : κ ≤ 3 / 16) (hcs : 0 ≤ cs)
    {c₀ : ℝ → ℝ} (hpos : ∀ b, 0 ≤ b → 0 < c₀ b)
    (hcd : ∀ b, 0 ≤ b → (1 + κ * cs) / (κ * c₀ b) ≤ c * b + d)
    (hM : ∀ ε : ℝ, 0 < ε → ∃ b₁ : ℝ, ∀ b, b₁ ≤ b → c₀ b ≤ (6 + ε) / b) (hq0 : 0 < qb) (hq1 : qb < 1) :
    ¬ MixingLengthAt gauge₃ (HierarchicalDoor.mixScale c d qb) := by
  refine not_mixingLengthAt_start gauge₃ isSimple₃ (by norm_num) hκ hcs ?_ hpos hcd hM hq0 hq1
  have := gap₃
  nlinarith

/-! ## 6. On the routes -/

/-- **The terminal at `SU(3)`**: `JointExistenceWithGap` asks `JointExistenceWithGapAt gauge₃`. -/
theorem jointExistenceWithGapAt₃_of_terminal (h : JointExistenceWithGap) :
    ConnectedStart.JointExistenceWithGapAt gauge₃ :=
  ConnectedStart.jointExistenceWithGap_iff.mp h gauge₃ isSimple₃

/-- **The door `MixingByGroup` at `SU(3)`**: its input there is a pair `(X, K)` with `MixingLengthAt gauge₃ X`, and
that `X` is never the heat-kernel model's scale `mixScale c d q_b` of a count at the matched start with a gain
`κ ≤ 3/16`. -/
theorem mixingByGroup_at₃ (h : MixingByGroup) :
    ∃ (X : ℝ → ℝ) (K : ℝ), PinnedMixingAt gauge₃ X K ∧ MixingLengthAt gauge₃ X ∧
      ∀ {κ cs c d qb : ℝ} {c₀ : ℝ → ℝ}, 0 < κ → κ ≤ 3 / 16 → 0 ≤ cs → (∀ b, 0 ≤ b → 0 < c₀ b) →
        (∀ b, 0 ≤ b → (1 + κ * cs) / (κ * c₀ b) ≤ c * b + d) →
        (∀ ε : ℝ, 0 < ε → ∃ b₁ : ℝ, ∀ b, b₁ ≤ b → c₀ b ≤ (6 + ε) / b) → 0 < qb → qb < 1 →
        X ≠ HierarchicalDoor.mixScale c d qb := by
  obtain ⟨X, K, hP, hL⟩ := h gauge₃ isSimple₃
  refine ⟨X, K, hP, hL, ?_⟩
  intro κ cs c d qb c₀ hκ hκ3 hcs hpos hcd hM hq0 hq1 hX
  exact not_mixingLengthAt_matched₃ hκ hκ3 hcs hpos hcd hM hq0 hq1 (hX ▸ hL)

end YangMills.SU3Group
