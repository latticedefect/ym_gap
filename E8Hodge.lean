import Mathlib

/-!
# The E8 Hodge model: `NS = U ⊕ E8(-1)`, Hodge index, and Shioda's Mordell–Weil lattice (2026-11-02)
Tom: "I think the e8 hodge to connect the two sides might be it".

The solved model case of "Weil form = Lorentzian (Hodge index) form with the photon as the ample class": the
Néron–Severi lattice of a rational elliptic surface is `U ⊕ E8(−1)` (hyperbolic plane plus negative E8), the ample-type
class is `H = e + f` (`B(H,H) = 2 > 0`), and Shioda's Mordell–Weil lattice is `E8` with height pairing
`−(intersection)` on the orthogonal complement of the trivial lattice `T = U`, positive definite because of the Hodge
index. Mathlib only (the Hodge API is copied from `intake/raw/plans_2026-11-01/hodge/Hodge.lean`; intake files are not
importable). Everything is over the pinned Mathlib; nothing admitted, no native evaluation (the root count uses
`decide +kernel`, kernel reduction only).

## What is proved (namespace `RH.Plans.E8Hodge`)

* §1 `CartanMatrix.E₈` (Mathlib), real cast `C8`:
  * `e8_form_sos` / `e8_form_pos`: `xᵀ C x` is an explicit sum of squares (rational `LDLᵀ`, pivots
    `2, 2, 3/2, 5/6, 4/5, 3/4, 2/3, 1/2`, product `1`), hence `> 0` for `x ≠ 0`;
  * `e8_posDef : C8.PosDef` (`Matrix.PosDef` over `ℝ`);
  * `e8_unimodular : E₈.det = 1 ∧ C8.det = 1`; `e8_even`: diagonal `= 2` and `vᵀ E₈ v` even for all `v ∈ ℤ⁸`.
* §2 the Hodge API, copied: `HodgeHyp`, `hodgeHyp_iff_not_exists`, `hodge_inequality`, `posDef_finrank_le_one`,
  `span_posDef`, `hodge_index_abstract`, `negForm`, `photonFree_iff_hodgeHyp`.
* §3 Shioda shape, abstract (any real vector space `V`, any bilinear form):
  * `null_orthogonal`: a negative-semidefinite symmetric form: a null vector of a subspace is orthogonal to it;
  * `hodge_perp_negSemidef`: `HodgeHyp B H` and `H ∈ T` give `B ≤ 0` on `T⊥` (`T⊥ = perp B T`);
  * `hodge_perp_negDef`: if moreover `B` is symmetric and nondegenerate on `T⊥`, then `−B` is positive definite on
    `T⊥` (the positivity of the Mordell–Weil height).
* §4 the rank-10 model on `Idx = Fin 2 ⊕ Fin 8` (`ℝ¹⁰`), `A0 = (−U) ⊕ E8` (the "Weil side" matrix, one negative
  direction), `latB = negForm A0 = U ⊕ E8(−1)`, `Hcls = e + f`:
  * `latB_H_H : B(H,H) = 2`; `lattice_hodgeHyp : HodgeHyp latB Hcls`;
    `lattice_negDef_on_H_perp`: strictly negative on `H⊥ \ 0`;
  * `lattice_hodge_index` (the full output of `hodge_index_abstract`), `lattice_signature_1_9`
    (signature `(1,9)`: `H⊥` is a negative-definite subspace of dimension 9, no positive-definite subspace of
    dimension `> 1`);
  * `lattice_photonFree`: with `c = A0 H`, `R = ⟨c, H⟩ = −2 < 0` and `⟨c,w⟩ = 0 ⟹ wᵀ A0 w ≥ 0`, which is exactly the
    shape of the Weil-side hypothesis `PFMat`/photon-free positivity (via `photonFree_iff_hodgeHyp`);
  * `shioda_e8`: with `T = U` (`Tu`): `T⊥` is the E8 summand, the height `−B(ι w, ι w)` is the Cartan form `wᵀ C w`,
    and it is positive definite, obtained from the abstract `hodge_perp_negDef` + `nondeg_perp_Tu` (nondegeneracy on
    `T⊥` is `det C = 1`); `height_int`: on integer points the height is the integer `vᵀ E₈ v`.
* §5 the root count: `e8_roots_card : {v : ℤ⁸ | vᵀ E₈ v = 2}` is finite with `ncard = 240` (pruned LDLᵀ search `rootList`,
  `rootList_length`, `rootList_nodup` by `decide +kernel`; bounds `|vᵢ| ≤ 12` and the level guards proved from the
  square certificate); `e8_height_two_card`: the same count as the number of height-2 classes in the model.

## What this does and does not bridge (straight)

* It is the **finite-rank model case** of the Hodge-index picture, fully formalized and kernel-checked: a rank-10
  lattice of signature `(1,9)`, the Hodge hypothesis for an ample-type class, negativity on `H⊥`, and the resulting
  positive-definite height on the orthogonal complement of the trivial lattice, with the E8 Cartan form as the
  Mordell–Weil lattice and its 240 minimal vectors.
* It matches our dictionary on the matrix side (`photonFree_iff_hodgeHyp`, `lattice_photonFree`): the model is an
  instance of "`A0` has one negative direction (the photon, `R < 0`) and is positive on photon-free vectors".
* **What it does not do.** (1) The Hodge hypothesis of the model was verified here from the explicit positive
  definiteness of E8, not derived from geometry; so `shioda_e8` is the abstract Hodge ⟹ positive-height implication
  instantiated, and its positivity clause is a consistency check on the model (Hodge-hyp from PD E8, then PD from
  Hodge-hyp + unimodularity), not an independent proof of E8's definiteness. (2) Nothing here is about `Spec ℤ`:
  the Weil form `W_x` on windows is infinite-dimensional, has no a-priori lattice, and `WeilHodgeIndex` (equivalent to
  RH by `RH.Paths.WeilHodge.rh_iff_weilHodgeIndex`) is exactly the statement that the analogue of `hodge_perp_negSemidef`
  holds there. The analogue of the geometric input that makes the surface case true (an effective-divisor/ample argument,
  Riemann–Roch plus the Seshadri facts in `Hodge.lean §3`) is the open core: no arithmetic analogue of `NS(S)`, of
  `B(H,H) > 0` with `H` ample, or of positive-square effectivity is available for the Weil form. This file does not
  construct one.
-/

namespace RH.Plans.E8Hodge

open Matrix CartanMatrix

/-- The E₈ Cartan matrix over `ℝ`. -/
noncomputable def C8 : Matrix (Fin 8) (Fin 8) ℝ := E₈.map (Int.cast : ℤ → ℝ)

/-- Entries of `C8` are the integer entries of `E₈`, cast. -/
lemma C8_apply (i j : Fin 8) : C8 i j = ((E₈ i j : ℤ) : ℝ) := rfl

/-- The E₈ quadratic form, expanded. -/
lemma e8_form_expand (x : Fin 8 → ℝ) :
    x ⬝ᵥ (C8 *ᵥ x) = 2 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2 + x 6 ^ 2 + x 7 ^ 2)
      - 2 * (x 0 * x 2 + x 1 * x 3 + x 2 * x 3 + x 3 * x 4 + x 4 * x 5 + x 5 * x 6 + x 6 * x 7) := by
  simp [dotProduct, mulVec, Fin.sum_univ_succ, C8, E₈]
  ring

/-- The rational `LDLᵀ` certificate for E₈: `xᵀ C x = Σ dₖ Lₖ(x)²` with pivots
`2, 2, 3/2, 5/6, 4/5, 3/4, 2/3, 1/2` (product `1 = det`). -/
lemma e8_form_sos (x : Fin 8 → ℝ) :
    x ⬝ᵥ (C8 *ᵥ x) = 2 * (x 0 - x 2 / 2) ^ 2 + 2 * (x 1 - x 3 / 2) ^ 2 + (3 / 2) * (x 2 - 2 / 3 * x 3) ^ 2
      + (5 / 6) * (x 3 - 6 / 5 * x 4) ^ 2 + (4 / 5) * (x 4 - 5 / 4 * x 5) ^ 2
      + (3 / 4) * (x 5 - 4 / 3 * x 6) ^ 2 + (2 / 3) * (x 6 - 3 / 2 * x 7) ^ 2 + (1 / 2) * x 7 ^ 2 := by
  rw [e8_form_expand]; ring

/-- **E₈ is positive definite** (over `ℝ`), by the explicit rational `LDLᵀ` certificate. -/
theorem e8_form_pos (x : Fin 8 → ℝ) (hx : x ≠ 0) : 0 < x ⬝ᵥ (C8 *ᵥ x) := by
  rw [e8_form_sos]
  by_contra hle
  push Not at hle
  have h0 : 0 ≤ 2 * (x 0 - x 2 / 2) ^ 2 := by positivity
  have h1 : 0 ≤ 2 * (x 1 - x 3 / 2) ^ 2 := by positivity
  have h2 : 0 ≤ (3 / 2) * (x 2 - 2 / 3 * x 3) ^ 2 := by positivity
  have h3 : 0 ≤ (5 / 6) * (x 3 - 6 / 5 * x 4) ^ 2 := by positivity
  have h4 : 0 ≤ (4 / 5) * (x 4 - 5 / 4 * x 5) ^ 2 := by positivity
  have h5 : 0 ≤ (3 / 4) * (x 5 - 4 / 3 * x 6) ^ 2 := by positivity
  have h6 : 0 ≤ (2 / 3) * (x 6 - 3 / 2 * x 7) ^ 2 := by positivity
  have h7 : 0 ≤ (1 / 2) * x 7 ^ 2 := by positivity
  have e7 : x 7 = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp (by linarith)
  have e6 : x 6 - 3 / 2 * x 7 = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp (by linarith)
  have e5 : x 5 - 4 / 3 * x 6 = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp (by linarith)
  have e4 : x 4 - 5 / 4 * x 5 = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp (by linarith)
  have e3 : x 3 - 6 / 5 * x 4 = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp (by linarith)
  have e2 : x 2 - 2 / 3 * x 3 = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp (by linarith)
  have e1 : x 1 - x 3 / 2 = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp (by linarith)
  have e0 : x 0 - x 2 / 2 = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp (by linarith)
  have f6 : x 6 = 0 := by linarith
  have f5 : x 5 = 0 := by linarith
  have f4 : x 4 = 0 := by linarith
  have f3 : x 3 = 0 := by linarith
  have f2 : x 2 = 0 := by linarith
  have f1 : x 1 = 0 := by linarith
  have f0 : x 0 = 0 := by linarith
  apply hx
  funext i
  fin_cases i
  · exact f0
  · exact f1
  · exact f2
  · exact f3
  · exact f4
  · exact f5
  · exact f6
  · exact e7

/-- `CartanMatrix.E₈` is a positive definite matrix over `ℝ` (`Matrix.PosDef`). -/
theorem e8_posDef : C8.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx => ?_⟩
  · ext i j
    simp only [conjTranspose_apply, C8_apply, star_trivial]
    rw [E₈_isSymm.apply j i]
  · simpa using e8_form_pos x hx

/-- ym_gap pin: the unitriangular factor of the `LDLᵀ` certificate `e8_form_sos`, over `ℚ` (this Mathlib has
`proof_wanted E₈_det`, no proof; the proof below is the sphere-packing project's `E8Matrix_unimodular` route,
a triangular determinant). -/
def U8 : Matrix (Fin 8) (Fin 8) ℚ := !![1, 0, -1/2, 0, 0, 0, 0, 0;
  0, 1, 0, -1/2, 0, 0, 0, 0;
  0, 0, 1, -2/3, 0, 0, 0, 0;
  0, 0, 0, 1, -6/5, 0, 0, 0;
  0, 0, 0, 0, 1, -5/4, 0, 0;
  0, 0, 0, 0, 0, 1, -4/3, 0;
  0, 0, 0, 0, 0, 0, 1, -3/2;
  0, 0, 0, 0, 0, 0, 0, 1]

/-- ym_gap pin: the pivots of `e8_form_sos`. -/
def D8 : Fin 8 → ℚ := ![2, 2, 3/2, 5/6, 4/5, 3/4, 2/3, 1/2]

/-- ym_gap pin: `E₈ = Uᵀ D U` over `ℚ`. -/
lemma e8_ldl : (Int.castRingHom ℚ).mapMatrix E₈ = U8ᵀ * Matrix.diagonal D8 * U8 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [U8, D8, E₈, Matrix.mul_apply, Fin.sum_univ_eight, Matrix.diagonal_apply, Matrix.transpose_apply] <;>
    norm_num

/-- ym_gap pin: `U8` is upper triangular. -/
lemma upperTriangular_U8 : U8.BlockTriangular id := by
  simp [Matrix.BlockTriangular, U8, Fin.forall_fin_succ]

/-- ym_gap pin: `det E₈ = 1` (in place of Mathlib's `E₈_det`, which this Mathlib does not have). -/
theorem E₈_det : E₈.det = 1 := by
  have h := RingHom.map_det (Int.castRingHom ℚ) E₈
  rw [e8_ldl, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    Matrix.det_of_upperTriangular upperTriangular_U8, Matrix.det_diagonal] at h
  simp [U8, D8, Fin.prod_univ_eight] at h
  norm_num at h
  exact_mod_cast h

/-- **E₈ is unimodular**: `det = 1` (over `ℤ`, Mathlib's `E₈_det`; and over `ℝ`). -/
theorem e8_unimodular : E₈.det = 1 ∧ C8.det = 1 := by
  refine ⟨E₈_det, ?_⟩
  have h := RingHom.map_det (Int.castRingHom ℝ) E₈
  rw [E₈_det] at h
  simpa [C8, RingHom.mapMatrix_apply] using h.symm

/-- **E₈ is even**: every diagonal entry is `2`, and `vᵀ C v` is even for every integer vector `v`
(it is `2 (Σ vᵢ² − Σ_{edges} vᵢ vⱼ)`). -/
theorem e8_even : (∀ i, E₈ i i = 2) ∧ ∀ v : Fin 8 → ℤ, Even (v ⬝ᵥ (E₈ *ᵥ v)) := by
  refine ⟨E₈_diag, fun v => ⟨v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 + v 4 ^ 2 + v 5 ^ 2 + v 6 ^ 2 + v 7 ^ 2
      - (v 0 * v 2 + v 1 * v 3 + v 2 * v 3 + v 3 * v 4 + v 4 * v 5 + v 5 * v 6 + v 6 * v 7), ?_⟩⟩
  simp [dotProduct, mulVec, Fin.sum_univ_succ, E₈]
  ring

/-! ## §2  The Hodge API (copied from `intake/raw/plans_2026-11-01/hodge/Hodge.lean`) -/

section HodgeAPI

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The Hodge hypothesis for `(B, H)`: no class orthogonal to `H` has positive square. -/
def HodgeHyp (B : LinearMap.BilinForm ℝ V) (H : V) : Prop :=
  ∀ D : V, B D H = 0 → B D D ≤ 0

/-- The Hodge hypothesis says there is no class orthogonal to `H` of positive square. -/
theorem hodgeHyp_iff_not_exists (B : LinearMap.BilinForm ℝ V) (H : V) :
    HodgeHyp B H ↔ ¬ ∃ D : V, B D H = 0 ∧ 0 < B D D := by
  constructor
  · rintro h ⟨D, h1, h2⟩
    exact absurd (h D h1) (not_le.mpr h2)
  · intro h D hD
    by_contra hc
    exact h ⟨D, hD, lt_of_not_ge hc⟩

/-- **One positive direction, subspace form.** Every subspace on which `B` is positive definite has dimension `≤ 1`. -/
theorem posDef_finrank_le_one [FiniteDimensional ℝ V] {B : LinearMap.BilinForm ℝ V} {H : V}
    (h : HodgeHyp B H) (W : Submodule ℝ V) (hW : ∀ w ∈ W, w ≠ 0 → 0 < B w w) :
    Module.finrank ℝ W ≤ 1 := by
  let f : W →ₗ[ℝ] ℝ := (B.flip H).comp W.subtype
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  have hr : Module.finrank ℝ (LinearMap.range f) ≤ 1 := by
    simpa using Submodule.finrank_le (LinearMap.range f)
  have hk : LinearMap.ker f = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    by_contra hne
    have hx0 : (x : V) ≠ 0 := fun h0 => hne (Subtype.ext h0)
    have hpos := hW x x.2 hx0
    have h0 : B x H = 0 := hx
    exact absurd (h x h0) (not_le.mpr hpos)
  rw [hk, finrank_bot] at hrn
  omega

/-- `span {H}` is a positive-definite line. -/
theorem span_posDef {B : LinearMap.BilinForm ℝ V} {H : V} (hH : 0 < B H H) :
    (∀ w ∈ Submodule.span ℝ {H}, w ≠ 0 → 0 < B w w) ∧ Module.finrank ℝ (Submodule.span ℝ {H}) = 1 := by
  have hH0 : H ≠ 0 := by rintro rfl; simp at hH
  refine ⟨fun w hw hne => ?_, finrank_span_singleton hH0⟩
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw
  have ha : a ≠ 0 := by rintro rfl; simp at hne
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  have : 0 < a * a := mul_self_pos.mpr ha
  have : 0 < a * a * B H H := mul_pos this hH
  linarith [show a * (a * B H H) = a * a * B H H by ring]

/-- **Hodge inequality.** Under the Hodge hypothesis, `B(D,D) B(H,H) ≤ B(D,H)²` for every `D`. -/
theorem hodge_inequality {B : LinearMap.BilinForm ℝ V} {H : V} (hsym : ∀ x y, B x y = B y x)
    (hH : 0 < B H H) (h : HodgeHyp B H) (D : V) : B D D * B H H ≤ B D H ^ 2 := by
  have h1 : B (B H H • D - B D H • H) H = 0 := by
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]; ring
  have h2 := h _ h1
  have hHD := hsym H D
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at h2
  rw [hHD] at h2
  have h3 : B H H * (B D D * B H H - B D H ^ 2) ≤ 0 := by linarith
  by_contra hc
  push Not at hc
  have : 0 < B H H * (B D D * B H H - B D H ^ 2) := mul_pos hH (by linarith)
  linarith

/-- **Abstract Hodge index theorem.** `B H H > 0` and no positive class in `H⊥` ⟹ `B` is negative semidefinite on
`H⊥`, the Hodge inequality holds, and the maximal dimension of a positive-definite subspace is exactly `1`. -/
theorem hodge_index_abstract [FiniteDimensional ℝ V] {B : LinearMap.BilinForm ℝ V} {H : V}
    (hsym : ∀ x y, B x y = B y x) (hH : 0 < B H H) (h : ¬ ∃ D : V, B D H = 0 ∧ 0 < B D D) :
    (∀ D, B D H = 0 → B D D ≤ 0) ∧ (∀ D, B D D * B H H ≤ B D H ^ 2) ∧
      (∀ W : Submodule ℝ V, (∀ w ∈ W, w ≠ 0 → 0 < B w w) → Module.finrank ℝ W ≤ 1) ∧
      (∃ W : Submodule ℝ V, (∀ w ∈ W, w ≠ 0 → 0 < B w w) ∧ Module.finrank ℝ W = 1) := by
  have hh := (hodgeHyp_iff_not_exists B H).mpr h
  exact ⟨hh, hodge_inequality hsym hH hh, fun W hW => posDef_finrank_le_one hh W hW,
    ⟨_, span_posDef hH⟩⟩

end HodgeAPI

section Dictionary

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The sign-flipped form `B(u, v) = −⟨u, A₀ v⟩`. -/
noncomputable def negForm (A₀ : Matrix n n ℝ) : LinearMap.BilinForm ℝ (n → ℝ) := -(Matrix.toBilin' A₀)

/-- Evaluation of the sign-flipped form. -/
theorem negForm_apply (A₀ : Matrix n n ℝ) (u v : n → ℝ) : negForm A₀ u v = -(u ⬝ᵥ (A₀ *ᵥ v)) := by
  simp [negForm, Matrix.toBilin'_apply']

/-- The sign-flipped form of a symmetric matrix is symmetric. -/
theorem negForm_symm (A₀ : Matrix n n ℝ) (hsym : A₀ᵀ = A₀) (u v : n → ℝ) :
    negForm A₀ u v = negForm A₀ v u := by
  rw [negForm_apply, negForm_apply, dotProduct_mulVec, ← mulVec_transpose, hsym, dotProduct_comm]

/-- The photon's square: `B(x₀, x₀) = −⟨c, x₀⟩`. -/
theorem negForm_photon (A₀ : Matrix n n ℝ) (c x₀ : n → ℝ) (hx : A₀ *ᵥ x₀ = c) :
    negForm A₀ x₀ x₀ = -(c ⬝ᵥ x₀) := by
  rw [negForm_apply, hx, dotProduct_comm]

/-- Photon-free positivity of `A₀` is the Hodge hypothesis for `(−A₀, x₀)`. (No symmetry needed.) -/
theorem photonFree_iff_hodgeHyp (A₀ : Matrix n n ℝ) (c x₀ : n → ℝ) (hx : A₀ *ᵥ x₀ = c) :
    (∀ w : n → ℝ, c ⬝ᵥ w = 0 → 0 ≤ w ⬝ᵥ (A₀ *ᵥ w)) ↔ HodgeHyp (negForm A₀) x₀ := by
  have key : ∀ w, negForm A₀ w x₀ = -(c ⬝ᵥ w) := fun w => by
    rw [negForm_apply, hx, dotProduct_comm]
  constructor
  · intro h D hD
    rw [key, neg_eq_zero] at hD
    rw [negForm_apply]
    linarith [h D hD]
  · intro h w hw
    have := h w (by rw [key, hw, neg_zero])
    rw [negForm_apply] at this
    linarith

end Dictionary

/-! ## §3  Shioda shape, abstract: Hodge index ⟹ `−B` is definite on `T⊥` (the Mordell–Weil height) -/

section Shioda

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The `B`-orthogonal complement `T⊥ = {D | B(D, t) = 0 for all t ∈ T}` of a subspace `T`
(the "orthogonal to the trivial lattice" classes; its image is `NS/T ⊗ ℝ`, the Mordell–Weil space). -/
def perp (B : LinearMap.BilinForm ℝ V) (T : Submodule ℝ V) : Submodule ℝ V where
  carrier := {D | ∀ t ∈ T, B D t = 0}
  zero_mem' := fun t _ => by simp
  add_mem' := fun {a b} ha hb t ht => by simp [ha t ht, hb t ht]
  smul_mem' := fun c {a} ha t ht => by simp [ha t ht]

/-- Membership in `T⊥`, unfolded. -/
theorem mem_perp {B : LinearMap.BilinForm ℝ V} {T : Submodule ℝ V} {D : V} :
    D ∈ perp B T ↔ ∀ t ∈ T, B D t = 0 := Iff.rfl

/-- In a symmetric form that is `≤ 0` on a subspace `W`, a vector of `W` of square `0` is `B`-orthogonal to all of `W`
(the Cauchy–Schwarz step). -/
theorem null_orthogonal {B : LinearMap.BilinForm ℝ V} (hsym : ∀ x y, B x y = B y x)
    (W : Submodule ℝ V) (hW : ∀ w ∈ W, B w w ≤ 0) {D : V} (hD : D ∈ W) (hD0 : B D D = 0) :
    ∀ E ∈ W, B D E = 0 := by
  intro E hE
  by_contra hne
  set b := B D E with hb
  set c := B E E with hc
  have hexp : ∀ s : ℝ, B (D + s • E) (D + s • E) = 2 * s * b + s ^ 2 * c := by
    intro s
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [hsym E D, hD0]; ring
  set ε : ℝ := 1 / (|c| + 1) with hε
  have hpos : 0 < |c| + 1 := by positivity
  have hε0 : 0 < ε := by positivity
  have hεc : ε * (|c| + 1) = 1 := by rw [hε]; field_simp
  have hεc' : -1 < ε * c := by
    have h1 : -|c| ≤ c := neg_abs_le c
    nlinarith [abs_nonneg c]
  have hb2 : 0 < b ^ 2 := by positivity
  have hle := hW (D + (ε * b) • E) (W.add_mem hD (W.smul_mem _ hE))
  rw [hexp] at hle
  have : 0 < b ^ 2 * ε * (2 + ε * c) := by
    have : 0 < 2 + ε * c := by linarith
    positivity
  nlinarith

/-- **Hodge index ⟹ `−B ≥ 0` on `T⊥`** for every subspace `T ∋ H` (no nondegeneracy needed). -/
theorem hodge_perp_negSemidef {B : LinearMap.BilinForm ℝ V} {H : V} (h : HodgeHyp B H)
    (T : Submodule ℝ V) (hHT : H ∈ T) : ∀ D ∈ perp B T, B D D ≤ 0 :=
  fun D hD => h D (hD H hHT)

/-- **Shioda shape, abstract.** Let `B` be symmetric with the Hodge hypothesis for `H`, let `T ∋ H` be a subspace
(the trivial lattice, with `H` the ample class), and suppose `B` is nondegenerate on `T⊥`. Then `−B` is
**positive definite** on `T⊥`: this is the positivity of the Mordell–Weil height pairing `⟨P, Q⟩ = −B(P', Q')`
(where `P'` is the component of the section class in `T⊥`). -/
theorem hodge_perp_negDef {B : LinearMap.BilinForm ℝ V} {H : V} (hsym : ∀ x y, B x y = B y x)
    (h : HodgeHyp B H) (T : Submodule ℝ V) (hHT : H ∈ T)
    (hnd : ∀ D ∈ perp B T, (∀ E ∈ perp B T, B D E = 0) → D = 0) :
    ∀ D ∈ perp B T, D ≠ 0 → 0 < -B D D := by
  intro D hD hne
  have hle := hodge_perp_negSemidef h T hHT
  by_contra hcon
  have h0 : B D D = 0 := le_antisymm (hle D hD) (by linarith [not_lt.mp hcon])
  exact hne (hnd D hD (null_orthogonal hsym (perp B T) hle hD h0))

end Shioda

/-! ## §4  The model: `U ⊕ E₈(−1)` of rank 10 -/

section Model

/-- Index set of the rank-10 lattice: `Fin 2 ⊕ Fin 8` (the hyperbolic plane `U` and the E₈ summand). -/
abbrev Idx := Fin 2 ⊕ Fin 8

/-- The hyperbolic plane `U = [[0,1],[1,0]]`. -/
def U2 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

/-- The "Weil-side" matrix `A₀ = (−U) ⊕ E₈` on `ℝ¹⁰`: one negative direction (the photon) and nine positive. -/
noncomputable def A0 : Matrix Idx Idx ℝ := Matrix.fromBlocks (-U2) 0 0 C8

/-- The Néron–Severi form `B = −A₀ = U ⊕ E₈(−1)` (signature `(1, 9)`), as a bilinear form on `ℝ¹⁰`. -/
noncomputable def latB : LinearMap.BilinForm ℝ (Idx → ℝ) := negForm A0

/-- The ample-type class `H = e + f` (fibre class plus zero section class `O`, or in `U`'s basis `e + f`). -/
def Hcls : Idx → ℝ := Sum.elim (fun _ => 1) (fun _ => 0)

/-- The embedding of the E₈ summand. -/
def ι8 (w : Fin 8 → ℝ) : Idx → ℝ := Sum.elim 0 w

/-- The explicit form: `B(u, v) = u₀ v₁ + u₁ v₀ − uᴱ ᵀ C vᴱ`. -/
theorem latB_apply (u v : Idx → ℝ) :
    latB u v = (u (Sum.inl 0) * v (Sum.inl 1) + u (Sum.inl 1) * v (Sum.inl 0))
      - (fun j => u (Sum.inr j)) ⬝ᵥ (C8 *ᵥ fun j => v (Sum.inr j)) := by
  rw [latB, negForm_apply]
  simp [A0, U2, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.mulVec]
  ring

/-- `C8` is symmetric. -/
theorem C8_transpose : C8ᵀ = C8 := by
  ext i j
  simp only [transpose_apply, C8_apply]
  rw [E₈_isSymm.apply j i]

/-- `A0 = (−U) ⊕ E₈` is symmetric. -/
theorem A0_transpose : A0ᵀ = A0 := by
  simp only [A0, Matrix.fromBlocks_transpose, Matrix.transpose_neg, C8_transpose, Matrix.transpose_zero]
  congr 2
  ext i j
  fin_cases i <;> fin_cases j <;> simp [U2]

/-- The form `B = U ⊕ E₈(−1)` is symmetric. -/
theorem latB_symm (u v : Idx → ℝ) : latB u v = latB v u :=
  negForm_symm A0 A0_transpose u v

/-- `B(D, H) = D₀ + D₁`. -/
theorem latB_H_right (D : Idx → ℝ) : latB D Hcls = D (Sum.inl 0) + D (Sum.inl 1) := by
  have h0 : ((fun j => Hcls (Sum.inr j)) : Fin 8 → ℝ) = 0 := rfl
  rw [latB_apply, h0]; simp [Hcls]

/-- `B(H, H) = 2 > 0`: the class `H = e + f` has positive square. -/
theorem latB_H_H : latB Hcls Hcls = 2 := by
  rw [latB_H_right]; simp [Hcls]; norm_num

/-- On the E₈ summand, `B(ι w, ι w) = −wᵀ C w`: the form is **minus** the E₈ Cartan form. -/
theorem latB_ι8 (w : Fin 8 → ℝ) : latB (ι8 w) (ι8 w) = -(w ⬝ᵥ (C8 *ᵥ w)) := by
  rw [latB_apply]; simp [ι8]

/-- For `D = (a, b, w)`: `B(D, D) = 2ab − wᵀ C w`. -/
theorem latB_self (D : Idx → ℝ) :
    latB D D = 2 * D (Sum.inl 0) * D (Sum.inl 1) - (fun j => D (Sum.inr j)) ⬝ᵥ (C8 *ᵥ fun j => D (Sum.inr j)) := by
  rw [latB_apply]; ring

/-- **The Hodge hypothesis for the rank-10 model.** `B = U ⊕ E₈(−1)` is negative semidefinite on `H⊥`,
`H = e + f`, `B(H,H) = 2`. -/
theorem lattice_hodgeHyp : HodgeHyp latB Hcls := by
  intro D hD
  rw [latB_H_right] at hD
  rw [latB_self]
  have hb : D (Sum.inl 1) = -D (Sum.inl 0) := by linarith
  have hq := (e8_posDef.posSemidef.dotProduct_mulVec_nonneg (x := fun j => D (Sum.inr j)))
  simp only [star_trivial] at hq
  rw [hb]
  nlinarith [sq_nonneg (D (Sum.inl 0))]

/-- On `H⊥` the form is **strictly** negative: `B(D, D) < 0` for `D ≠ 0`, `B(D, H) = 0`. -/
theorem lattice_negDef_on_H_perp (D : Idx → ℝ) (hD : latB D Hcls = 0) (hne : D ≠ 0) : latB D D < 0 := by
  rw [latB_H_right] at hD
  rw [latB_self]
  have hb : D (Sum.inl 1) = -D (Sum.inl 0) := by linarith
  rw [hb]
  by_cases hw : (fun j => D (Sum.inr j)) = 0
  · have ha : D (Sum.inl 0) ≠ 0 := by
      intro h0
      apply hne
      funext i
      rcases i with i | i
      · fin_cases i
        · exact h0
        · simpa [hb] using h0
      · exact congrFun hw i
    have : 0 < D (Sum.inl 0) ^ 2 := by positivity
    rw [hw]
    simp
    nlinarith
  · have := e8_form_pos _ hw
    nlinarith [sq_nonneg (D (Sum.inl 0))]

/-- **Hodge index theorem for the rank-10 model** (the full output of `hodge_index_abstract` for `(B, H)`):
`B` is negative semidefinite on `H⊥`, satisfies the Hodge inequality, and every positive-definite subspace has
dimension `≤ 1` while `span {H}` is one. -/
theorem lattice_hodge_index :
    (∀ D, latB D Hcls = 0 → latB D D ≤ 0) ∧ (∀ D, latB D D * latB Hcls Hcls ≤ latB D Hcls ^ 2) ∧
      (∀ W : Submodule ℝ (Idx → ℝ), (∀ w ∈ W, w ≠ 0 → 0 < latB w w) → Module.finrank ℝ W ≤ 1) ∧
      (∃ W : Submodule ℝ (Idx → ℝ), (∀ w ∈ W, w ≠ 0 → 0 < latB w w) ∧ Module.finrank ℝ W = 1) :=
  hodge_index_abstract latB_symm (by rw [latB_H_H]; norm_num)
    ((hodgeHyp_iff_not_exists _ _).mp lattice_hodgeHyp)

/-- **Signature `(1, 9)`.** `H⊥` is a negative-definite subspace of dimension `9 = 10 − 1`, and no positive-definite
subspace has dimension `> 1`. -/
theorem lattice_signature_1_9 :
    Module.finrank ℝ (Idx → ℝ) = 10 ∧
    (∃ W : Submodule ℝ (Idx → ℝ), Module.finrank ℝ W = 9 ∧ ∀ w ∈ W, w ≠ 0 → latB w w < 0) ∧
    (∀ W : Submodule ℝ (Idx → ℝ), (∀ w ∈ W, w ≠ 0 → 0 < latB w w) → Module.finrank ℝ W ≤ 1) ∧
    (∃ W : Submodule ℝ (Idx → ℝ), (∀ w ∈ W, w ≠ 0 → 0 < latB w w) ∧ Module.finrank ℝ W = 1) := by
  have hdim : Module.finrank ℝ (Idx → ℝ) = 10 := by
    simp [Module.finrank_fintype_fun_eq_card]
  refine ⟨hdim, ⟨LinearMap.ker (latB.flip Hcls), ?_, ?_⟩, lattice_hodge_index.2.2.1, lattice_hodge_index.2.2.2⟩
  · have hrn := LinearMap.finrank_range_add_finrank_ker (latB.flip Hcls)
    have hsurj : Function.Surjective (latB.flip Hcls) := by
      intro x
      refine ⟨Pi.single (Sum.inl 0) x, ?_⟩
      simp [latB_H_right]
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hdim] at hrn
    simp at hrn
    omega
  · intro w hw hne
    exact lattice_negDef_on_H_perp w hw hne

/-- **The dictionary with the Weil side.** The matrix `A₀ = (−U) ⊕ E₈` has `x₀ = H` with `c = A₀ x₀`, pole moment
`R = ⟨c, x₀⟩ = −2 < 0`, and it is **photon-free positive**: `⟨c, w⟩ = 0 ⟹ wᵀ A₀ w ≥ 0`. This is the exact shape of the
Weil-form hypothesis `PFMat` (positivity of the Gram matrix on pole-free classes), by `photonFree_iff_hodgeHyp`. -/
theorem lattice_photonFree :
    (A0 *ᵥ Hcls) ⬝ᵥ Hcls = -2 ∧
      ∀ w : Idx → ℝ, (A0 *ᵥ Hcls) ⬝ᵥ w = 0 → 0 ≤ w ⬝ᵥ (A0 *ᵥ w) := by
  refine ⟨?_, (photonFree_iff_hodgeHyp A0 _ Hcls rfl).mpr lattice_hodgeHyp⟩
  have := negForm_photon A0 (A0 *ᵥ Hcls) Hcls rfl
  change latB Hcls Hcls = _ at this
  rw [latB_H_H] at this
  linarith

/-! ### Shioda: the Mordell–Weil height on the E₈ summand -/

/-- The trivial lattice `T = U` (real span of `e, f`): the vectors with zero E₈ part. It contains `H`. -/
def Tu : Submodule ℝ (Idx → ℝ) where
  carrier := {x | ∀ j, x (Sum.inr j) = 0}
  zero_mem' := fun _ => rfl
  add_mem' := fun {a b} ha hb j => by simp [ha j, hb j]
  smul_mem' := fun c {a} ha j => by simp [ha j]

/-- The ample-type class `H = e + f` lies in the trivial lattice `T = U`. -/
theorem Hcls_mem_Tu : Hcls ∈ Tu := fun _ => rfl

/-- `B(u, v)` when `v` lies in `T = U` (zero E₈ part). -/
theorem latB_of_inr_zero {u v : Idx → ℝ} (hv : ∀ j, v (Sum.inr j) = 0) :
    latB u v = u (Sum.inl 0) * v (Sum.inl 1) + u (Sum.inl 1) * v (Sum.inl 0) := by
  have h0 : (fun j => v (Sum.inr j)) = 0 := funext hv
  rw [latB_apply, h0]; simp

/-- `B(u, v)` when `u` lies in the E₈ summand. -/
theorem latB_of_inl_zero {u v : Idx → ℝ} (hu : ∀ i, u (Sum.inl i) = 0) :
    latB u v = -((fun j => u (Sum.inr j)) ⬝ᵥ (C8 *ᵥ fun j => v (Sum.inr j))) := by
  rw [latB_apply, hu, hu]; simp

/-- `T⊥` is exactly the E₈ summand. -/
theorem mem_perp_Tu {D : Idx → ℝ} : D ∈ perp latB Tu ↔ ∀ i, D (Sum.inl i) = 0 := by
  constructor
  · intro h i
    have mem : ∀ (k : Fin 2), (Pi.single (Sum.inl k) (1 : ℝ) : Idx → ℝ) ∈ Tu := by
      intro k j; simp
    fin_cases i
    · have := h _ (mem 1)
      rw [latB_of_inr_zero (fun j => by simp)] at this
      simpa using this
    · have := h _ (mem 0)
      rw [latB_of_inr_zero (fun j => by simp)] at this
      simpa using this
  · intro h t ht
    rw [latB_of_inr_zero ht, h 0, h 1]; ring

/-- The E₈ summand lies in `T⊥`. -/
theorem ι8_mem_perp_Tu (w : Fin 8 → ℝ) : ι8 w ∈ perp latB Tu := mem_perp_Tu.mpr fun _ => rfl

/-- Every class of `T⊥` is `ι8 w` for the vector `w` of its E₈ coordinates. -/
theorem perp_Tu_eq (D : Idx → ℝ) (hD : D ∈ perp latB Tu) : D = ι8 (fun j => D (Sum.inr j)) := by
  have h := mem_perp_Tu.mp hD
  funext i
  rcases i with i | i
  · simp [ι8, h i]
  · rfl

/-- On the E₈ summand `B(ι w, ι e) = −wᵀ C e`. -/
theorem latB_ι8_ι8 (w e : Fin 8 → ℝ) : latB (ι8 w) (ι8 e) = -(w ⬝ᵥ (C8 *ᵥ e)) :=
  latB_of_inl_zero (fun _ => rfl)

/-- `B` is nondegenerate on `T⊥`: this is **unimodularity** of E₈ (`det C = 1 ≠ 0`). -/
theorem nondeg_perp_Tu :
    ∀ D ∈ perp latB Tu, (∀ E ∈ perp latB Tu, latB D E = 0) → D = 0 := by
  intro D hD hE
  obtain ⟨w, rfl⟩ : ∃ w, D = ι8 w := ⟨_, perp_Tu_eq D hD⟩
  have h1 : ∀ e, w ⬝ᵥ (C8 *ᵥ e) = 0 := fun e => by
    have := hE (ι8 e) (ι8_mem_perp_Tu e)
    rw [latB_ι8_ι8] at this
    linarith
  have h2 : C8 *ᵥ w = 0 := by
    have := h1 (C8 *ᵥ w)
    rw [dotProduct_mulVec, ← mulVec_transpose, C8_transpose] at this
    exact dotProduct_self_eq_zero.mp this
  have hdet : C8.det ≠ 0 := by rw [e8_unimodular.2]; exact one_ne_zero
  have h3 : w = 0 := Matrix.eq_zero_of_mulVec_eq_zero hdet h2
  subst h3
  funext i
  rcases i with i | i <;> rfl

/-- **Shioda for the rational elliptic surface, E₈ case.** In `NS = U ⊕ E₈(−1)` with trivial lattice `T = U ∋ H`:
(1) `T⊥` is the E₈ summand; (2) the height `−B(ι w, ι w)` on it **is** the E₈ Cartan form `wᵀ C w`;
(3) it is positive definite, obtained here from the *abstract* Hodge-index statement `hodge_perp_negDef`
(`HodgeHyp` for `(B, H)` plus nondegeneracy of `B` on `T⊥`, i.e. `det C = 1`). -/
theorem shioda_e8 :
    (∀ D ∈ perp latB Tu, ∃ w, D = ι8 w) ∧
    (∀ w : Fin 8 → ℝ, -latB (ι8 w) (ι8 w) = w ⬝ᵥ (C8 *ᵥ w)) ∧
    (∀ w : Fin 8 → ℝ, w ≠ 0 → 0 < -latB (ι8 w) (ι8 w)) := by
  refine ⟨fun D hD => ⟨_, perp_Tu_eq D hD⟩, fun w => by rw [latB_ι8]; ring, fun w hw => ?_⟩
  refine hodge_perp_negDef latB_symm lattice_hodgeHyp Tu Hcls_mem_Tu nondeg_perp_Tu (ι8 w)
    (ι8_mem_perp_Tu w) ?_
  intro h0
  apply hw
  funext i
  exact congrFun h0 (Sum.inr i)

/-- Integer points: the height of the class with E₈ coordinates `v ∈ ℤ⁸` is the integer `vᵀ E₈ v`. -/
theorem height_int (v : Fin 8 → ℤ) :
    -latB (ι8 fun i => (v i : ℝ)) (ι8 fun i => (v i : ℝ)) = ((v ⬝ᵥ (E₈ *ᵥ v) : ℤ) : ℝ) := by
  rw [latB_ι8, neg_neg]
  simp [dotProduct, mulVec, Fin.sum_univ_succ, C8, E₈]

end Model

/-! ## §5  The 240 roots of E₈ (a pruned finite search, certified by kernel `decide`)

`v ∈ ℤ⁸` with `vᵀ E₈ v = 2`.  With the rational `LDLᵀ` certificate of §1 scaled by `60`,
`60 · vᵀ E₈ v = T₀(v)` where `Tₖ` is the tail sum of the squares `k, …, 7` (each depends only on `vₖ, …, v₇`).
So `vᵀ E₈ v = 2` forces `Tₖ(vₖ, …, v₇) ≤ 120` for every `k`: the search over the tails is pruned at each level
(at most 241 survivors per level), and the coordinates are bounded by `|vᵢ| ≤ 12` (proved by back-substitution). -/

section Roots

/-- The coordinate range `[-12, 12]`. -/
def I : List ℤ := (List.range 25).map (fun i : ℕ => (i : ℤ) - 12)

/-- Membership in the coordinate range `[-12, 12]`. -/
theorem mem_I {a : ℤ} : a ∈ I ↔ -12 ≤ a ∧ a ≤ 12 := by
  simp only [I, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · intro h; exact ⟨(a + 12).toNat, by omega, by omega⟩

/-- Tail sum of the scaled squares `7, …, 7`. -/
def T7 (a7 : ℤ) : ℤ := 30 * a7 ^ 2

/-- Tail sum of the scaled squares `6, …, 7`. -/
def T6 (a6 a7 : ℤ) : ℤ := 10 * (2 * a6 - 3 * a7) ^ 2 + T7 a7

/-- Tail sum of the scaled squares `5, …, 7`. -/
def T5 (a5 a6 a7 : ℤ) : ℤ := 5 * (3 * a5 - 4 * a6) ^ 2 + T6 a6 a7

/-- Tail sum of the scaled squares `4, …, 7`. -/
def T4 (a4 a5 a6 a7 : ℤ) : ℤ := 3 * (4 * a4 - 5 * a5) ^ 2 + T5 a5 a6 a7

/-- Tail sum of the scaled squares `3, …, 7`. -/
def T3 (a3 a4 a5 a6 a7 : ℤ) : ℤ := 2 * (5 * a3 - 6 * a4) ^ 2 + T4 a4 a5 a6 a7

/-- Tail sum of the scaled squares `2, …, 7`. -/
def T2 (a2 a3 a4 a5 a6 a7 : ℤ) : ℤ := 10 * (3 * a2 - 2 * a3) ^ 2 + T3 a3 a4 a5 a6 a7

/-- Tail sum of the scaled squares `1, …, 7`. -/
def T1 (a1 a2 a3 a4 a5 a6 a7 : ℤ) : ℤ := 30 * (2 * a1 - a3) ^ 2 + T2 a2 a3 a4 a5 a6 a7

/-- Tail sum of the scaled squares `0, …, 7`. -/
def T0 (a0 a1 a2 a3 a4 a5 a6 a7 : ℤ) : ℤ := 30 * (2 * a0 - a2) ^ 2 + T1 a1 a2 a3 a4 a5 a6 a7

/-- The pruned search: all `(a₀, …, a₇) ∈ [-12,12]⁸` with `T₀ = 120`, guarding each level by `Tₖ ≤ 120`. -/
def rootList : List (Fin 8 → ℤ) :=
  I.flatMap fun a7 => if T7 a7 ≤ 120 then
    I.flatMap fun a6 => if T6 a6 a7 ≤ 120 then
      I.flatMap fun a5 => if T5 a5 a6 a7 ≤ 120 then
        I.flatMap fun a4 => if T4 a4 a5 a6 a7 ≤ 120 then
          I.flatMap fun a3 => if T3 a3 a4 a5 a6 a7 ≤ 120 then
            I.flatMap fun a2 => if T2 a2 a3 a4 a5 a6 a7 ≤ 120 then
              I.flatMap fun a1 => if T1 a1 a2 a3 a4 a5 a6 a7 ≤ 120 then
                I.flatMap fun a0 => if T0 a0 a1 a2 a3 a4 a5 a6 a7 = 120 then
                  [![a0, a1, a2, a3, a4, a5, a6, a7]]
                else []
              else []
            else []
          else []
        else []
      else []
    else []
  else []

/-- Both facts are checked by the kernel (`decide +kernel`: kernel reduction only, no extra axioms). -/
theorem rootList_length : rootList.length = 240 := by decide +kernel

/-- The search output has no repeats (kernel-checked). -/
theorem rootList_nodup : rootList.Nodup := by decide +kernel

/-- Membership in the search output: exactly the box, the level guards, and `T₀ = 120`. -/
theorem mem_rootList {v : Fin 8 → ℤ} : v ∈ rootList ↔
    (∀ i, -12 ≤ v i ∧ v i ≤ 12) ∧ T7 (v 7) ≤ 120 ∧ T6 (v 6) (v 7) ≤ 120 ∧
      T5 (v 5) (v 6) (v 7) ≤ 120 ∧ T4 (v 4) (v 5) (v 6) (v 7) ≤ 120 ∧
      T3 (v 3) (v 4) (v 5) (v 6) (v 7) ≤ 120 ∧ T2 (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) ≤ 120 ∧
      T1 (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) ≤ 120 ∧
      T0 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) = 120 := by
  simp only [rootList, List.mem_flatMap, mem_I, List.mem_ite_nil_right, List.mem_singleton]
  constructor
  · rintro ⟨a7, ⟨l7, u7⟩, g7, a6, ⟨l6, u6⟩, g6, a5, ⟨l5, u5⟩, g5, a4, ⟨l4, u4⟩, g4, a3, ⟨l3, u3⟩, g3,
      a2, ⟨l2, u2⟩, g2, a1, ⟨l1, u1⟩, g1, a0, ⟨l0, u0⟩, g0, rfl⟩
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i <;> simpa using ⟨by assumption, by assumption⟩
    · simpa using ⟨g7, g6, g5, g4, g3, g2, g1, g0⟩
  · rintro ⟨hb, g7, g6, g5, g4, g3, g2, g1, g0⟩
    refine ⟨v 7, hb 7, g7, v 6, hb 6, g6, v 5, hb 5, g5, v 4, hb 4, g4, v 3, hb 3, g3, v 2, hb 2, g2,
      v 1, hb 1, g1, v 0, hb 0, g0, ?_⟩
    funext i
    fin_cases i <;> rfl

/-- Integer square bound: `c u² ≤ N < c (r+1)²` forces `|u| ≤ r`. -/
theorem sqb {u c N r : ℤ} (hc : 0 < c) (hr : 0 ≤ r) (h : c * u ^ 2 ≤ N) (hN : N < c * (r + 1) ^ 2) :
    -r ≤ u ∧ u ≤ r := by
  by_contra hcon
  have h1 : (r + 1) ^ 2 ≤ u ^ 2 := by
    rcases not_and_or.mp hcon with h1 | h1
    · push Not at h1; nlinarith
    · push Not at h1; nlinarith
  nlinarith

/-- From `T₀ = 120` (i.e. `vᵀ E₈ v = 2`): every coordinate lies in `[-12, 12]` (back-substitution through the
`LDLᵀ` squares) and every tail sum is `≤ 120`. -/
theorem roots_conditions (a0 a1 a2 a3 a4 a5 a6 a7 : ℤ) (h : T0 a0 a1 a2 a3 a4 a5 a6 a7 = 120) :
    (-12 ≤ a0 ∧ a0 ≤ 12) ∧ (-12 ≤ a1 ∧ a1 ≤ 12) ∧ (-12 ≤ a2 ∧ a2 ≤ 12) ∧ (-12 ≤ a3 ∧ a3 ≤ 12) ∧
      (-12 ≤ a4 ∧ a4 ≤ 12) ∧ (-12 ≤ a5 ∧ a5 ≤ 12) ∧ (-12 ≤ a6 ∧ a6 ≤ 12) ∧ (-12 ≤ a7 ∧ a7 ≤ 12) ∧
      T7 a7 ≤ 120 ∧ T6 a6 a7 ≤ 120 ∧ T5 a5 a6 a7 ≤ 120 ∧ T4 a4 a5 a6 a7 ≤ 120 ∧
      T3 a3 a4 a5 a6 a7 ≤ 120 ∧ T2 a2 a3 a4 a5 a6 a7 ≤ 120 ∧ T1 a1 a2 a3 a4 a5 a6 a7 ≤ 120 := by
  simp only [T0, T1, T2, T3, T4, T5, T6, T7] at h ⊢
  have s0 := sq_nonneg (2 * a0 - a2)
  have s1 := sq_nonneg (2 * a1 - a3)
  have s2 := sq_nonneg (3 * a2 - 2 * a3)
  have s3 := sq_nonneg (5 * a3 - 6 * a4)
  have s4 := sq_nonneg (4 * a4 - 5 * a5)
  have s5 := sq_nonneg (3 * a5 - 4 * a6)
  have s6 := sq_nonneg (2 * a6 - 3 * a7)
  have s7 := sq_nonneg a7
  have b7 := sqb (u := a7) (c := 30) (N := 120) (r := 2) (by norm_num) (by norm_num) (by linarith) (by norm_num)
  have b6 := sqb (u := 2 * a6 - 3 * a7) (c := 10) (N := 120) (r := 3) (by norm_num) (by norm_num)
    (by linarith) (by norm_num)
  have b5 := sqb (u := 3 * a5 - 4 * a6) (c := 5) (N := 120) (r := 4) (by norm_num) (by norm_num)
    (by linarith) (by norm_num)
  have b4 := sqb (u := 4 * a4 - 5 * a5) (c := 3) (N := 120) (r := 6) (by norm_num) (by norm_num)
    (by linarith) (by norm_num)
  have b3 := sqb (u := 5 * a3 - 6 * a4) (c := 2) (N := 120) (r := 7) (by norm_num) (by norm_num)
    (by linarith) (by norm_num)
  have b2 := sqb (u := 3 * a2 - 2 * a3) (c := 10) (N := 120) (r := 3) (by norm_num) (by norm_num)
    (by linarith) (by norm_num)
  have b1 := sqb (u := 2 * a1 - a3) (c := 30) (N := 120) (r := 2) (by norm_num) (by norm_num)
    (by linarith) (by norm_num)
  have b0 := sqb (u := 2 * a0 - a2) (c := 30) (N := 120) (r := 2) (by norm_num) (by norm_num)
    (by linarith) (by norm_num)
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- The scaled tail sum is `60 · vᵀ E₈ v`. -/
theorem T0_eq (v : Fin 8 → ℤ) :
    T0 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) = 60 * (v ⬝ᵥ (E₈ *ᵥ v)) := by
  simp [T0, T1, T2, T3, T4, T5, T6, T7, dotProduct, mulVec, Fin.sum_univ_succ, E₈]
  ring

/-- The roots of E₈ are exactly the search output. -/
theorem roots_eq_rootList : {v : Fin 8 → ℤ | v ⬝ᵥ (E₈ *ᵥ v) = 2} = {v | v ∈ rootList} := by
  ext v
  simp only [Set.mem_setOf_eq, mem_rootList]
  have hT := T0_eq v
  constructor
  · intro hq
    have h0 : T0 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) = 120 := by rw [hT, hq]; norm_num
    obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, g7, g6, g5, g4, g3, g2, g1⟩ := roots_conditions _ _ _ _ _ _ _ _ h0
    refine ⟨fun i => ?_, g7, g6, g5, g4, g3, g2, g1, h0⟩
    fin_cases i <;> assumption
  · rintro ⟨-, -, -, -, -, -, -, -, h0⟩
    omega

/-- **The E₈ root count.** The number of `v ∈ ℤ⁸` with `vᵀ E₈ v = 2` (the minimal vectors of the E₈ lattice, in
Cartan-matrix coordinates; the 240 sections of minimal height of a rational elliptic surface with no reducible
fibres) is finite and equals `240`. Certified by a pruned search whose output is length-checked and `Nodup`-checked
by the kernel (`decide +kernel`). -/
theorem e8_roots_card :
    {v : Fin 8 → ℤ | v ⬝ᵥ (E₈ *ᵥ v) = 2}.Finite ∧ {v : Fin 8 → ℤ | v ⬝ᵥ (E₈ *ᵥ v) = 2}.ncard = 240 := by
  have h : {v : Fin 8 → ℤ | v ⬝ᵥ (E₈ *ᵥ v) = 2} = ↑rootList.toFinset := by
    rw [roots_eq_rootList]; ext v; simp
  rw [h]
  exact ⟨Finset.finite_toSet _, by rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup rootList_nodup,
    rootList_length]⟩

/-- **240 minimal sections.** In the Hodge model `U ⊕ E₈(−1)`, the integer classes of `T⊥ = E₈(−1)` with Shioda
height `−B(P, P) = 2` number exactly `240`. -/
theorem e8_height_two_card :
    {v : Fin 8 → ℤ | -latB (ι8 fun i => (v i : ℝ)) (ι8 fun i => (v i : ℝ)) = 2}.ncard = 240 := by
  have h : {v : Fin 8 → ℤ | -latB (ι8 fun i => (v i : ℝ)) (ι8 fun i => (v i : ℝ)) = 2} =
      {v : Fin 8 → ℤ | v ⬝ᵥ (E₈ *ᵥ v) = 2} := by
    ext v
    simp only [Set.mem_setOf_eq, height_int]
    exact_mod_cast Iff.rfl
  rw [h]
  exact e8_roots_card.2

end Roots


end RH.Plans.E8Hodge
