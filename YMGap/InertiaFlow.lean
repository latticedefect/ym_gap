import Mathlib

/-!
# The index of a form is conserved along a path without a resonance (2026-11-22)

Tom, 2026-11-22: "it is all about euler stuff", "vortex in the fucking ym", "the ym and the rh-lean are highly
linked"; to "Build the index-conservation lemma and the door from strong coupling?": "Yes, build it".

## Where it comes from

rh-lean `LIVE_PROOF.md` (the entry on the Pontryagin form of Weil's criterion): RH is that the pole-free Weil form
has exactly one negative square on every window span, `κ(Q_ζ | span) = 1`, and Tom's reading (hint H15) is that
`κ` is an integer, so it "can change only where the form on the span degenerates, a zero-energy resonance", and is
conserved "the way the vanishing vortex-stretching term conserves enstrophy in 2D Navier–Stokes". The open statement of
this project is the same index for the transfer step: `KreinPencil.contractsAt_iff_no_negPlane` (the one-scale
inequality holds exactly when the pencil `w²‖u‖² − ‖E_ℓ u‖²` has no negative-definite plane). In three dimensions the
stretching term does not vanish and the conserved quantity can be lost: that is the blow-up of Alpöge and Buckmaster
(`github.com/tristanbuckmaster/navier-stokes`, read in `scratch_ns_mine/`).

This file proves the conservation, for forms on a finite-dimensional space. Nothing in it is specific to Yang–Mills.

## What is here

* `form A u = re ⟪u, A u⟫`; `NegDefOn`, `PosDefOn`; **`HasNeg A k`**: a subspace of dimension at least `k` on which
  the form is negative definite (at least `k` negative squares); `HasPos A k`.
* **`not_hasNeg_and_hasPos`**: `k + 1` negative squares and `n − k` positive ones cannot coexist (`n = dim E`): two
  such subspaces meet.
* **`hasNeg_or_hasPos`**: for a self-adjoint `A` with no kernel, one of them holds (the eigenbasis).
* **`negDefOn_nhds`**: negative definiteness on a subspace survives a small perturbation (the unit sphere of the
  subspace is compact).
* **`hasNeg_iff_of_path`**, **`not_hasNeg_of_path`**: along a continuous path of self-adjoint operators with no
  kernel on `[a, b]`, having `k + 1` negative squares is the same at every point: **the index can change only at a
  zero-energy resonance** (Sylvester and connectedness).
* The pencil of a transfer step, `pencil T w = w² − T²`: `form_pencil` (`w²‖u‖² − ‖T u‖²` for `T` self-adjoint);
  **`pencil_index_of_path`**: if `T` moves continuously through self-adjoint operators on `[a, b]`, the threshold
  `w` continuously, and `w²` is never an eigenvalue of `T²` (no resonance), then "at most `k` independent directions
  with `‖T u‖ > w ‖u‖`" holds at `b` when it holds at `a`.
* **`not_hasNeg_pencil_of_rank_le`**: a step of rank at most `k` has at most `k` such directions: the start.
* **`contracts_of_index_one`**: with at most one such direction, every vector orthogonal to an eigenvector whose
  eigenvalue is above the threshold contracts by `w`: the gap.
* **`contracts_of_path`**: the three together. A step of rank one at `a` (at zero coupling their kernel is the
  constant one), a path with no resonance, and a top eigenvector at `b` give `‖T b u‖ ≤ w b ‖u‖` orthogonally to it.
* For matrices: `op A` (the operator on `ℓ²`), `op_eigen`, `continuous_op`, **`norm_op_eq`** (for a positive
  semidefinite matrix the operator norm is the largest eigenvalue), and **`eigenvalue_ratio_of_path`**: along a
  continuous path of positive semidefinite matrices from rank at most one, with `r' ‖M s‖` never a singular value, every
  non-top eigenvalue at the end is at most `r'` times the top one. `ResonanceDoor` applies it to the quadrature
  matrices of their slice kernel. From zero: **`norm_le_of_path_from_zero`**, **`eigenvalue_le_of_path_from_zero`**
  (a path from rank zero with no resonance stays below the threshold: `SectorResonance`, the excited flux sectors).

## What it does not do

It is finite-dimensional, and the resonance condition is a hypothesis: on the transfer step of the Wilson theory
it says that the threshold is never an eigenvalue along the path, which is the gap again unless it is proved by other
means. What the lemma changes is the form of the open statement: a nondegeneracy (an open condition, one
determinant) in place of a positivity.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills

namespace InertiaFlow

open Module RCLike Set Filter Topology
open scoped InnerProductSpace

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- The real quadratic form of an operator. -/
def form (A : E →L[𝕜] E) (u : E) : ℝ := re ⟪u, A u⟫_𝕜

/-- The form is negative on every nonzero vector of `V`. -/
def NegDefOn (A : E →L[𝕜] E) (V : Submodule 𝕜 E) : Prop := ∀ v ∈ V, v ≠ 0 → form A v < 0

/-- The form is positive on every nonzero vector of `V`. -/
def PosDefOn (A : E →L[𝕜] E) (V : Submodule 𝕜 E) : Prop := ∀ v ∈ V, v ≠ 0 → 0 < form A v

/-- **At least `k` negative squares**: a subspace of dimension at least `k` on which the form is negative. -/
def HasNeg (A : E →L[𝕜] E) (k : ℕ) : Prop := ∃ V : Submodule 𝕜 E, k ≤ finrank 𝕜 V ∧ NegDefOn A V

/-- At least `k` positive squares. -/
def HasPos (A : E →L[𝕜] E) (k : ℕ) : Prop := ∃ V : Submodule 𝕜 E, k ≤ finrank 𝕜 V ∧ PosDefOn A V

lemma form_add (A B : E →L[𝕜] E) (u : E) : form (A + B) u = form A u + form B u := by
  simp [form, inner_add_right]

lemma form_neg (A : E →L[𝕜] E) (u : E) : form (-A) u = -form A u := by
  simp [form, inner_neg_right]

lemma form_le_norm (A : E →L[𝕜] E) (u : E) : form A u ≤ ‖A‖ * ‖u‖ ^ 2 := by
  unfold form
  calc re ⟪u, A u⟫_𝕜 ≤ ‖u‖ * ‖A u‖ := re_inner_le_norm _ _
    _ ≤ ‖u‖ * (‖A‖ * ‖u‖) := mul_le_mul_of_nonneg_left (A.le_opNorm u) (norm_nonneg _)
    _ = ‖A‖ * ‖u‖ ^ 2 := by ring

lemma form_smul (A : E →L[𝕜] E) (r : ℝ) (u : E) : form A ((r : 𝕜) • u) = r ^ 2 * form A u := by
  unfold form
  rw [map_smul, inner_smul_left, inner_smul_right, conj_ofReal, ← mul_assoc, ← ofReal_mul, re_ofReal_mul]
  ring

lemma posDefOn_iff (A : E →L[𝕜] E) (V : Submodule 𝕜 E) : PosDefOn A V ↔ NegDefOn (-A) V := by
  simp only [PosDefOn, NegDefOn, form_neg, neg_lt_zero]

/-- **`k + 1` negative squares and `n − k` positive squares cannot coexist**: the two subspaces would meet. -/
theorem not_hasNeg_and_hasPos [FiniteDimensional 𝕜 E] (A : E →L[𝕜] E) (k : ℕ) :
    ¬ (HasNeg A (k + 1) ∧ HasPos A (finrank 𝕜 E - k)) := by
  rintro ⟨⟨V, hV, hVn⟩, ⟨W, hW, hWp⟩⟩
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq V W
  have hle := Submodule.finrank_le (V ⊔ W)
  have hVle := Submodule.finrank_le V
  have hpos : 0 < finrank 𝕜 ↥(V ⊓ W) := by omega
  have hne : V ⊓ W ≠ ⊥ := fun h => by
    rw [h, finrank_bot] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have h1 := hVn v (Submodule.mem_inf.mp hv).1 hv0
  have h2 := hWp v (Submodule.mem_inf.mp hv).2 hv0
  linarith

section Eigen

variable [FiniteDimensional 𝕜 E]

/-- In the eigenbasis of a symmetric operator the form is the sum of the eigenvalues weighted by the squared
coordinates. -/
lemma form_eq_sum {A : E →L[𝕜] E} (hA : (A : E →ₗ[𝕜] E).IsSymmetric) {n : ℕ} (hn : finrank 𝕜 E = n) (u : E) :
    form A u = ∑ i, hA.eigenvalues hn i * ‖(hA.eigenvectorBasis hn).repr u i‖ ^ 2 := by
  set b := hA.eigenvectorBasis hn
  unfold form
  have h1 : ⟪u, A u⟫_𝕜 = ⟪b.repr u, b.repr (A u)⟫_𝕜 := (b.repr.inner_map_map u (A u)).symm
  rw [h1, PiLp.inner_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 : b.repr (A u) i = (hA.eigenvalues hn i : 𝕜) * b.repr u i :=
    hA.eigenvectorBasis_apply_self_apply hn u i
  rw [h2, show ((hA.eigenvalues hn i : 𝕜) * b.repr u i) = (hA.eigenvalues hn i : 𝕜) • b.repr u i from rfl,
    inner_smul_right, inner_self_eq_norm_sq_to_K, ← ofReal_pow, ← ofReal_mul, ofReal_re]

/-- The span of the eigenvectors whose eigenvalue satisfies `p`, as the vectors whose other coordinates vanish. -/
def signSpace {A : E →L[𝕜] E} (hA : (A : E →ₗ[𝕜] E).IsSymmetric) {n : ℕ} (hn : finrank 𝕜 E = n)
    (p : ℝ → Prop) : Submodule 𝕜 E where
  carrier := {u | ∀ i, ¬ p (hA.eigenvalues hn i) → (hA.eigenvectorBasis hn).repr u i = 0}
  add_mem' := by
    intro x y hx hy i hi
    simp [hx i hi, hy i hi]
  zero_mem' := by
    intro i _
    simp
  smul_mem' := by
    intro c x hx i hi
    simp [hx i hi]

lemma eigen_mem_signSpace {A : E →L[𝕜] E} (hA : (A : E →ₗ[𝕜] E).IsSymmetric) {n : ℕ} (hn : finrank 𝕜 E = n)
    (p : ℝ → Prop) (i : Fin n) (hi : p (hA.eigenvalues hn i)) :
    hA.eigenvectorBasis hn i ∈ signSpace hA hn p := by
  intro j hj
  have hji : j ≠ i := fun h => hj (h ▸ hi)
  rw [OrthonormalBasis.repr_self, EuclideanSpace.single_apply, if_neg hji]

lemma card_le_finrank_signSpace {A : E →L[𝕜] E} (hA : (A : E →ₗ[𝕜] E).IsSymmetric) {n : ℕ}
    (hn : finrank 𝕜 E = n) (p : ℝ → Prop) [DecidablePred p] :
    (Finset.univ.filter fun i : Fin n => p (hA.eigenvalues hn i)).card ≤ finrank 𝕜 (signSpace hA hn p) := by
  set s := Finset.univ.filter fun i : Fin n => p (hA.eigenvalues hn i)
  let f : s → signSpace hA hn p := fun i =>
    ⟨hA.eigenvectorBasis hn i, eigen_mem_signSpace hA hn p i (Finset.mem_filter.mp i.2).2⟩
  have hli : LinearIndependent 𝕜 f := by
    apply LinearIndependent.of_comp (signSpace hA hn p).subtype
    exact (hA.eigenvectorBasis hn).orthonormal.linearIndependent.comp _ Subtype.val_injective
  have := hli.fintype_card_le_finrank
  rwa [Fintype.card_coe] at this

lemma repr_ne_zero {A : E →L[𝕜] E} (hA : (A : E →ₗ[𝕜] E).IsSymmetric) {n : ℕ} (hn : finrank 𝕜 E = n)
    {u : E} (hu0 : u ≠ 0) : ∃ i, (hA.eigenvectorBasis hn).repr u i ≠ 0 := by
  set b := hA.eigenvectorBasis hn
  have hr : b.repr u ≠ 0 := fun h => hu0 (b.repr.map_eq_zero_iff.mp h)
  by_contra h
  push Not at h
  exact hr (by ext j; simp [h j])

lemma form_signSpace {A : E →L[𝕜] E} (hA : (A : E →ₗ[𝕜] E).IsSymmetric) {n : ℕ} (hn : finrank 𝕜 E = n)
    {u : E} (hu : u ∈ signSpace hA hn (· < 0)) (hu0 : u ≠ 0) : form A u < 0 := by
  rw [form_eq_sum hA hn u]
  set b := hA.eigenvectorBasis hn
  obtain ⟨i, hi⟩ := repr_ne_zero hA hn hu0
  have hneg : hA.eigenvalues hn i < 0 := by
    by_contra h
    exact hi (hu i h)
  have hterm : ∀ j, hA.eigenvalues hn j * ‖b.repr u j‖ ^ 2 ≤ 0 := by
    intro j
    by_cases hj : hA.eigenvalues hn j < 0
    · exact mul_nonpos_of_nonpos_of_nonneg hj.le (sq_nonneg _)
    · have h0 : b.repr u j = 0 := hu j hj
      rw [h0]
      simp
  have hlt : hA.eigenvalues hn i * ‖b.repr u i‖ ^ 2 < 0 :=
    mul_neg_of_neg_of_pos hneg (by positivity)
  calc ∑ j, hA.eigenvalues hn j * ‖b.repr u j‖ ^ 2
      < ∑ _j : Fin n, (0 : ℝ) := Finset.sum_lt_sum (fun j _ => hterm j) ⟨i, Finset.mem_univ _, hlt⟩
    _ = 0 := by simp

lemma form_signSpace_pos {A : E →L[𝕜] E} (hA : (A : E →ₗ[𝕜] E).IsSymmetric) {n : ℕ} (hn : finrank 𝕜 E = n)
    {u : E} (hu : u ∈ signSpace hA hn (0 < ·)) (hu0 : u ≠ 0) : 0 < form A u := by
  rw [form_eq_sum hA hn u]
  set b := hA.eigenvectorBasis hn
  obtain ⟨i, hi⟩ := repr_ne_zero hA hn hu0
  have hpos : 0 < hA.eigenvalues hn i := by
    by_contra h
    exact hi (hu i h)
  have hterm : ∀ j, 0 ≤ hA.eigenvalues hn j * ‖b.repr u j‖ ^ 2 := by
    intro j
    by_cases hj : 0 < hA.eigenvalues hn j
    · exact mul_nonneg hj.le (sq_nonneg _)
    · have h0 : b.repr u j = 0 := hu j hj
      rw [h0]
      simp
  have hlt : 0 < hA.eigenvalues hn i * ‖b.repr u i‖ ^ 2 := mul_pos hpos (by positivity)
  calc (0 : ℝ) = ∑ _j : Fin n, (0 : ℝ) := by simp
    _ < ∑ j, hA.eigenvalues hn j * ‖b.repr u j‖ ^ 2 :=
      Finset.sum_lt_sum (fun j _ => hterm j) ⟨i, Finset.mem_univ _, hlt⟩

/-- **A symmetric operator with no kernel has either `k + 1` negative squares or `n − k` positive ones**
(the eigenbasis: no eigenvalue vanishes, so the negative and the positive ones number `n` together). -/
theorem hasNeg_or_hasPos {A : E →L[𝕜] E} (hS : (A : E →ₗ[𝕜] E).IsSymmetric) (hinj : ∀ v, A v = 0 → v = 0)
    (k : ℕ) : HasNeg A (k + 1) ∨ HasPos A (finrank 𝕜 E - k) := by
  have hn : finrank 𝕜 E = finrank 𝕜 E := rfl
  have hN := card_le_finrank_signSpace hS hn (· < 0)
  have hP := card_le_finrank_signSpace hS hn (0 < ·)
  have hne : ∀ i, hS.eigenvalues hn i ≠ 0 := by
    intro i hi
    have h := hS.apply_eigenvectorBasis hn i
    rw [hi] at h
    simp only [ofReal_zero, zero_smul] at h
    exact ((hS.eigenvectorBasis hn).orthonormal.ne_zero i) (hinj _ h)
  have hcard := Finset.filter_card_add_filter_neg_card_eq_card (s := (Finset.univ : Finset (Fin (finrank 𝕜 E))))
    (fun i => hS.eigenvalues hn i < 0)
  have he : (Finset.univ.filter fun i : Fin (finrank 𝕜 E) => ¬ hS.eigenvalues hn i < 0) =
      Finset.univ.filter fun i => 0 < hS.eigenvalues hn i := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    exact ⟨fun h => lt_of_le_of_ne h (hne i).symm, fun h => h.le⟩
  rw [he, Finset.card_univ, Fintype.card_fin] at hcard
  by_cases hk : k + 1 ≤ (Finset.univ.filter fun i : Fin (finrank 𝕜 E) => hS.eigenvalues hn i < 0).card
  · exact Or.inl ⟨_, hk.trans hN, fun v hv hv0 => form_signSpace hS hn hv hv0⟩
  · exact Or.inr ⟨_, by omega, fun v hv hv0 => form_signSpace_pos hS hn hv hv0⟩

end Eigen

/-- A nonzero vector of `V`, normalised, lies on the unit sphere of `V`. -/
lemma unit_mem_sphere {V : Submodule 𝕜 E} {v : E} (hv : v ∈ V) (hv0 : v ≠ 0) :
    (⟨((‖v‖⁻¹ : ℝ) : 𝕜) • v, V.smul_mem _ hv⟩ : V) ∈ Metric.sphere (0 : V) 1 := by
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  rw [mem_sphere_zero_iff_norm]
  show ‖((‖v‖⁻¹ : ℝ) : 𝕜) • v‖ = 1
  rw [norm_smul, RCLike.norm_ofReal, abs_inv, abs_norm, inv_mul_cancel₀ hn.ne']

/-- **Negative definiteness on a subspace survives a small perturbation** (finite dimension: the unit sphere of the
subspace is compact, so the form is at most `−c‖v‖²` there). -/
theorem negDefOn_nhds [FiniteDimensional 𝕜 E] {A₀ : E →L[𝕜] E} {V : Submodule 𝕜 E} (h : NegDefOn A₀ V) :
    ∃ δ > 0, ∀ A : E →L[𝕜] E, ‖A - A₀‖ < δ → NegDefOn A V := by
  by_cases hV : V = ⊥
  · refine ⟨1, one_pos, fun A _ v hv hv0 => ?_⟩
    rw [hV, Submodule.mem_bot] at hv
    exact absurd hv hv0
  haveI : ProperSpace V := FiniteDimensional.proper_rclike 𝕜 V
  set S : Set V := Metric.sphere 0 1
  have hSc : IsCompact S := isCompact_sphere 0 1
  obtain ⟨v₁, hv₁, hv₁0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV
  have hSne : S.Nonempty := ⟨_, unit_mem_sphere hv₁ hv₁0⟩
  have hg : Continuous fun v : V => form A₀ (v : E) := by
    unfold form
    fun_prop
  obtain ⟨v₀, hv₀, hmax⟩ := hSc.exists_isMaxOn hSne hg.continuousOn
  have hv₀1 : ‖(v₀ : E)‖ = 1 := by
    have : ‖v₀‖ = 1 := by simpa [S] using hv₀
    simpa using this
  have hv₀0 : (v₀ : E) ≠ 0 := fun h0 => by rw [h0, norm_zero] at hv₀1; exact zero_ne_one hv₀1
  set c := -form A₀ (v₀ : E) with hc
  have hcpos : 0 < c := by
    have := h v₀ v₀.2 hv₀0
    linarith
  -- the bound on the unit sphere, then by homogeneity everywhere on `V`
  have hbound : ∀ v ∈ V, form A₀ v ≤ -c * ‖v‖ ^ 2 := by
    intro v hv
    by_cases hv0 : v = 0
    · simp [hv0, form]
    have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    have hle : form A₀ (((‖v‖⁻¹ : ℝ) : 𝕜) • v) ≤ form A₀ (v₀ : E) := hmax (unit_mem_sphere hv hv0)
    rw [form_smul] at hle
    have h3 := mul_le_mul_of_nonneg_left hle (sq_nonneg ‖v‖)
    have h4 : ‖v‖ ^ 2 * ((‖v‖⁻¹) ^ 2 * form A₀ v) = form A₀ v := by
      field_simp
    rw [h4] at h3
    linarith
  refine ⟨c, hcpos, fun A hA v hv hv0 => ?_⟩
  have hsplit : form A v = form A₀ v + form (A - A₀) v := by
    rw [← form_add]; congr 1; abel
  have h1 := hbound v hv
  have h2 := form_le_norm (A - A₀) v
  have hn : 0 < ‖v‖ ^ 2 := by positivity
  nlinarith

/-- Positive definiteness survives a small perturbation as well. -/
theorem posDefOn_nhds [FiniteDimensional 𝕜 E] {A₀ : E →L[𝕜] E} {V : Submodule 𝕜 E} (h : PosDefOn A₀ V) :
    ∃ δ > 0, ∀ A : E →L[𝕜] E, ‖A - A₀‖ < δ → PosDefOn A V := by
  rw [posDefOn_iff] at h
  obtain ⟨δ, hδ, hA⟩ := negDefOn_nhds h
  refine ⟨δ, hδ, fun A hAd => (posDefOn_iff A V).mpr (hA (-A) ?_)⟩
  rw [show -A - -A₀ = -(A - A₀) by abel, norm_neg]
  exact hAd

/-- **Along a continuous path of symmetric operators with no kernel, the number of negative squares does not
change**: having `k + 1` of them holds at every point of `[a, b]` or at none. The index can change only at a
zero-energy resonance, where the form degenerates. -/
theorem hasNeg_iff_of_path [FiniteDimensional 𝕜 E] {A : ℝ → E →L[𝕜] E} {a b : ℝ}
    (hA : ContinuousOn A (Icc a b)) (hsa : ∀ s ∈ Icc a b, (A s : E →ₗ[𝕜] E).IsSymmetric)
    (hinj : ∀ s ∈ Icc a b, ∀ v, A s v = 0 → v = 0) (k : ℕ) {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    HasNeg (A s) (k + 1) ↔ HasNeg (A t) (k + 1) := by
  haveI : PreconnectedSpace (Icc a b) := Subtype.preconnectedSpace isPreconnected_Icc
  set f : Icc a b → E →L[𝕜] E := fun x => A x
  have hf : Continuous f := hA.restrict
  set U : Set (Icc a b) := {x | HasNeg (f x) (k + 1)}
  set W : Set (Icc a b) := {x | HasPos (f x) (finrank 𝕜 E - k)}
  have hopen : ∀ (P : (E →L[𝕜] E) → Prop),
      (∀ A₀, P A₀ → ∃ δ > 0, ∀ A', ‖A' - A₀‖ < δ → P A') → IsOpen {x : Icc a b | P (f x)} := by
    intro P hP
    rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨δ, hδ, hδP⟩ := hP (f x) hx
    have hmem : f ⁻¹' Metric.ball (f x) δ ∈ 𝓝 x := hf.continuousAt (Metric.ball_mem_nhds _ hδ)
    refine Filter.mem_of_superset hmem fun y hy => hδP _ ?_
    simpa [dist_eq_norm] using hy
  have hU : IsOpen U := hopen (fun A₀ => HasNeg A₀ (k + 1)) fun A₀ ⟨V, hV, hneg⟩ => by
    obtain ⟨δ, hδ, h⟩ := negDefOn_nhds hneg
    exact ⟨δ, hδ, fun A' hA' => ⟨V, hV, h A' hA'⟩⟩
  have hW : IsOpen W := hopen (fun A₀ => HasPos A₀ (finrank 𝕜 E - k)) fun A₀ ⟨V, hV, hpos⟩ => by
    obtain ⟨δ, hδ, h⟩ := posDefOn_nhds hpos
    exact ⟨δ, hδ, fun A' hA' => ⟨V, hV, h A' hA'⟩⟩
  have hcompl : Uᶜ = W := by
    ext x
    simp only [mem_compl_iff, U, W, mem_setOf_eq]
    constructor
    · intro hx
      exact (hasNeg_or_hasPos (hsa x x.2) (hinj x x.2) k).resolve_left hx
    · intro hx hx'
      exact not_hasNeg_and_hasPos (f x) k ⟨hx', hx⟩
  have hclopen : IsClopen U := ⟨by rw [← isOpen_compl_iff, hcompl]; exact hW, hU⟩
  rcases isClopen_iff.mp hclopen with h0 | h1
  · have hs' : (⟨s, hs⟩ : Icc a b) ∉ U := by rw [h0]; exact fun h => h
    have ht' : (⟨t, ht⟩ : Icc a b) ∉ U := by rw [h0]; exact fun h => h
    exact ⟨fun h => absurd h hs', fun h => absurd h ht'⟩
  · have hs' : (⟨s, hs⟩ : Icc a b) ∈ U := by rw [h1]; trivial
    have ht' : (⟨t, ht⟩ : Icc a b) ∈ U := by rw [h1]; trivial
    exact ⟨fun _ => ht', fun _ => hs'⟩

/-- **The index conserved**: at most `k` negative squares at `a` gives at most `k` at `b`. -/
theorem not_hasNeg_of_path [FiniteDimensional 𝕜 E] {A : ℝ → E →L[𝕜] E} {a b : ℝ} (hab : a ≤ b)
    (hA : ContinuousOn A (Icc a b)) (hsa : ∀ s ∈ Icc a b, (A s : E →ₗ[𝕜] E).IsSymmetric)
    (hinj : ∀ s ∈ Icc a b, ∀ v, A s v = 0 → v = 0) {k : ℕ} (ha : ¬ HasNeg (A a) (k + 1)) :
    ¬ HasNeg (A b) (k + 1) := fun hb =>
  ha ((hasNeg_iff_of_path hA hsa hinj k ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩).mpr hb)

/-! ### The pencil of a transfer step -/

/-- **The pencil of a step `T` at the threshold `w`**: `w² − T²`. For `T` symmetric its form is
`w²‖u‖² − ‖T u‖²`, the pencil of `KreinPencil`. -/
def pencil (T : E →L[𝕜] E) (w : ℝ) : E →L[𝕜] E := ((w ^ 2 : ℝ) : 𝕜) • (1 : E →L[𝕜] E) - T * T

lemma form_pencil {T : E →L[𝕜] E} (hT : (T : E →ₗ[𝕜] E).IsSymmetric) (w : ℝ) (u : E) :
    form (pencil T w) u = w ^ 2 * ‖u‖ ^ 2 - ‖T u‖ ^ 2 := by
  have hsym : ⟪u, T (T u)⟫_𝕜 = ⟪T u, T u⟫_𝕜 := (hT u (T u)).symm
  unfold form pencil
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply,
    ContinuousLinearMap.mul_apply, inner_sub_right, inner_smul_right, hsym, map_sub, re_ofReal_mul,
    inner_self_eq_norm_sq_to_K]
  rw [← ofReal_pow, ofReal_re, ← ofReal_pow, ofReal_re]

lemma pencil_isSymmetric {T : E →L[𝕜] E} (hT : (T : E →ₗ[𝕜] E).IsSymmetric) (w : ℝ) :
    (pencil T w : E →ₗ[𝕜] E).IsSymmetric := by
  intro u v
  have h1 : ⟪T (T u), v⟫_𝕜 = ⟪u, T (T v)⟫_𝕜 := by
    rw [show ⟪T (T u), v⟫_𝕜 = ⟪T u, T v⟫_𝕜 from hT (T u) v, show ⟪T u, T v⟫_𝕜 = ⟪u, T (T v)⟫_𝕜 from hT u (T v)]
  show ⟪pencil T w u, v⟫_𝕜 = ⟪u, pencil T w v⟫_𝕜
  simp only [pencil, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply,
    ContinuousLinearMap.mul_apply, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, conj_ofReal,
    h1]

/-- **`k` independent directions above the threshold**: a subspace of dimension at least `k` on which
`‖T v‖ > w ‖v‖`. -/
def Above (T : E →L[𝕜] E) (w : ℝ) (k : ℕ) : Prop :=
  ∃ V : Submodule 𝕜 E, k ≤ finrank 𝕜 V ∧ ∀ v ∈ V, v ≠ 0 → w ^ 2 * ‖v‖ ^ 2 < ‖T v‖ ^ 2

lemma hasNeg_pencil_iff {T : E →L[𝕜] E} (hT : (T : E →ₗ[𝕜] E).IsSymmetric) (w : ℝ) (k : ℕ) :
    HasNeg (pencil T w) k ↔ Above T w k := by
  unfold HasNeg Above NegDefOn
  simp only [form_pencil hT, sub_neg]

/-- **The index of the pencil is conserved along a path with no resonance**: if `T` moves continuously through
symmetric operators on `[a, b]`, the threshold `w` continuously, and `w²` is never an eigenvalue of `T²`, then at
most `k` independent directions above the threshold at `a` gives at most `k` at `b`. -/
theorem pencil_index_of_path [FiniteDimensional 𝕜 E] {T : ℝ → E →L[𝕜] E} {w : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hT : ContinuousOn T (Icc a b)) (hw : ContinuousOn w (Icc a b))
    (hsym : ∀ s ∈ Icc a b, (T s : E →ₗ[𝕜] E).IsSymmetric)
    (hres : ∀ s ∈ Icc a b, ∀ u, T s (T s u) = ((w s ^ 2 : ℝ) : 𝕜) • u → u = 0) {k : ℕ}
    (ha : ¬ Above (T a) (w a) (k + 1)) : ¬ Above (T b) (w b) (k + 1) := by
  rw [← hasNeg_pencil_iff (hsym b ⟨hab, le_rfl⟩)]
  rw [← hasNeg_pencil_iff (hsym a ⟨le_rfl, hab⟩)] at ha
  refine not_hasNeg_of_path (A := fun s => pencil (T s) (w s)) hab ?_
    (fun s hs => pencil_isSymmetric (hsym s hs) (w s)) (fun s hs v hv => hres s hs v ?_) ha
  · have hw2 : ContinuousOn (fun s => (((w s) ^ 2 : ℝ) : 𝕜)) (Icc a b) :=
      (continuous_ofReal.comp_continuousOn (hw.pow 2))
    exact (hw2.smul continuousOn_const).sub (hT.mul hT)
  · have h := hv
    simp only [pencil, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply, ContinuousLinearMap.mul_apply, sub_eq_zero] at h
    exact h.symm

/-- **The start: a step of rank at most `k` has at most `k` directions above any threshold** (a subspace of
dimension `k + 1` meets its kernel). -/
theorem not_above_of_rank_le [FiniteDimensional 𝕜 E] {T : E →L[𝕜] E} {k : ℕ}
    (hr : finrank 𝕜 (LinearMap.range (T : E →ₗ[𝕜] E)) ≤ k) (w : ℝ) : ¬ Above T w (k + 1) := by
  rintro ⟨V, hV, hVa⟩
  have hrk := LinearMap.finrank_range_add_finrank_ker (T : E →ₗ[𝕜] E)
  set K := LinearMap.ker (T : E →ₗ[𝕜] E)
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq V K
  have hle := Submodule.finrank_le (V ⊔ K)
  have hpos : 0 < finrank 𝕜 ↥(V ⊓ K) := by omega
  have hne : V ⊓ K ≠ ⊥ := fun h => by
    rw [h, finrank_bot] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hTv : T v = 0 := LinearMap.mem_ker.mp (Submodule.mem_inf.mp hv).2
  have := hVa v (Submodule.mem_inf.mp hv).1 hv0
  rw [hTv, norm_zero] at this
  nlinarith [sq_nonneg w, sq_nonneg ‖v‖]

lemma norm_sq_add_of_inner_eq_zero {x y : E} (h : ⟪x, y⟫_𝕜 = 0) : ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  have := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero x y h
  nlinarith [this]

/-- **At most one direction above the threshold is the gap**: every vector orthogonal to an eigenvector whose
eigenvalue is above the threshold has `‖T u‖² ≤ w² ‖u‖²`. -/
theorem contracts_of_index_one {T : E →L[𝕜] E} (hT : (T : E →ₗ[𝕜] E).IsSymmetric) {w : ℝ}
    (h1 : ¬ Above T w 2) {e : E} (he : e ≠ 0) {μ : ℝ} (heig : T e = (μ : 𝕜) • e) (hμ : w ^ 2 < μ ^ 2)
    (u : E) (hu : ⟪e, u⟫_𝕜 = 0) : ‖T u‖ ^ 2 ≤ w ^ 2 * ‖u‖ ^ 2 := by
  by_contra hc
  push Not at hc
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hc
  have hTu : ⟪e, T u⟫_𝕜 = 0 := by
    rw [show ⟪e, T u⟫_𝕜 = ⟪T e, u⟫_𝕜 from (hT e u).symm, heig, inner_smul_left, hu, mul_zero]
  have hli : LinearIndependent 𝕜 ![e, u] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have h0 : ⟪e, s • e + t • u⟫_𝕜 = 0 := by rw [hst, inner_zero_right]
    rw [inner_add_right, inner_smul_right, inner_smul_right, hu, mul_zero, add_zero] at h0
    have hee : ⟪e, e⟫_𝕜 ≠ 0 := inner_self_ne_zero.mpr he
    have hs : s = 0 := (mul_eq_zero.mp h0).resolve_right hee
    refine ⟨hs, ?_⟩
    rw [hs, zero_smul, zero_add] at hst
    exact (smul_eq_zero.mp hst).resolve_right hu0
  apply h1
  refine ⟨Submodule.span 𝕜 (Set.range ![e, u]), ?_, ?_⟩
  · rw [finrank_span_eq_card hli, Fintype.card_fin]
  intro v hv hv0
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun 𝕜).mp hv
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hv0 ⊢
  have hTv : T (c 0 • e + c 1 • u) = (c 0 * μ) • e + c 1 • T u := by
    rw [map_add, map_smul, map_smul, heig, smul_smul]
  have horth1 : ⟪c 0 • e, c 1 • u⟫_𝕜 = 0 := by
    rw [inner_smul_left, inner_smul_right, hu, mul_zero, mul_zero]
  have horth2 : ⟪(c 0 * μ) • e, c 1 • T u⟫_𝕜 = 0 := by
    rw [inner_smul_left, inner_smul_right, hTu, mul_zero, mul_zero]
  rw [hTv, norm_sq_add_of_inner_eq_zero horth2, norm_sq_add_of_inner_eq_zero horth1]
  simp only [norm_smul, norm_mul, RCLike.norm_ofReal, mul_pow, sq_abs]
  have he2 : 0 < ‖e‖ ^ 2 := by positivity
  by_cases hc0 : c 0 = 0
  · have hc1 : c 1 ≠ 0 := by
      rintro hc1
      apply hv0
      simp [hc0, hc1]
    simp only [hc0, norm_zero]
    have : 0 < ‖c 1‖ ^ 2 := by positivity
    nlinarith
  · have : 0 < ‖c 0‖ ^ 2 := by positivity
    have k1 := mul_lt_mul_of_pos_left hμ (mul_pos this he2)
    have k2 := mul_le_mul_of_nonneg_left hc.le (sq_nonneg ‖c 1‖)
    nlinarith [k1, k2]

/-- **The gap from a rank-one start along a path with no resonance.** If `T` moves continuously through symmetric
operators on `[a, b]` from a step of rank at most one, the threshold `w` moves continuously, and `w²` is never an
eigenvalue of `T²` along the way, then at `b` every vector orthogonal to an eigenvector whose eigenvalue is above
the threshold has `‖T b u‖² ≤ (w b)² ‖u‖²`. -/
theorem contracts_of_path [FiniteDimensional 𝕜 E] {T : ℝ → E →L[𝕜] E} {w : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hT : ContinuousOn T (Icc a b)) (hw : ContinuousOn w (Icc a b))
    (hsym : ∀ s ∈ Icc a b, (T s : E →ₗ[𝕜] E).IsSymmetric)
    (hres : ∀ s ∈ Icc a b, ∀ u, T s (T s u) = ((w s ^ 2 : ℝ) : 𝕜) • u → u = 0)
    (hstart : finrank 𝕜 (LinearMap.range (T a : E →ₗ[𝕜] E)) ≤ 1)
    {e : E} (he : e ≠ 0) {μ : ℝ} (heig : T b e = (μ : 𝕜) • e) (hμ : w b ^ 2 < μ ^ 2)
    (u : E) (hu : ⟪e, u⟫_𝕜 = 0) : ‖T b u‖ ^ 2 ≤ w b ^ 2 * ‖u‖ ^ 2 :=
  contracts_of_index_one (hsym b ⟨hab, le_rfl⟩)
    (pencil_index_of_path hab hT hw hsym hres (not_above_of_rank_le hstart (w a))) he heig hμ u hu

/-- **From zero, below the threshold**: if `T` starts at rank zero and no resonance is crossed, then at `b` no
direction is above the threshold: `‖T b u‖² ≤ (w b)² ‖u‖²` for every `u`. -/
theorem norm_le_of_path_from_zero [FiniteDimensional 𝕜 E] {T : ℝ → E →L[𝕜] E} {w : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hT : ContinuousOn T (Icc a b)) (hw : ContinuousOn w (Icc a b))
    (hsym : ∀ s ∈ Icc a b, (T s : E →ₗ[𝕜] E).IsSymmetric)
    (hres : ∀ s ∈ Icc a b, ∀ u, T s (T s u) = ((w s ^ 2 : ℝ) : 𝕜) • u → u = 0)
    (hstart : finrank 𝕜 (LinearMap.range (T a : E →ₗ[𝕜] E)) = 0) (u : E) :
    ‖T b u‖ ^ 2 ≤ w b ^ 2 * ‖u‖ ^ 2 := by
  have h := pencil_index_of_path (k := 0) hab hT hw hsym hres (not_above_of_rank_le (le_of_eq hstart) (w a))
  by_contra hc
  push Not at hc
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hc
  apply h
  refine ⟨Submodule.span 𝕜 {u}, by simp [finrank_span_singleton hu0], fun v hv hv0 => ?_⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hv0
  rw [map_smul, norm_smul, norm_smul, mul_pow, mul_pow]
  have : 0 < ‖c‖ ^ 2 := by positivity
  nlinarith

/-! ### Matrices: the eigenvalue ratio along a path -/

section Matrix

open Matrix
open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The operator of a matrix on `ℓ²(ι)`. -/
noncomputable abbrev op (A : Matrix ι ι ℂ) : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) A

lemma op_apply (A : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) : op A v = WithLp.toLp 2 (A *ᵥ v.ofLp) := by
  show (↑(Matrix.toEuclideanCLM (𝕜 := ℂ) A) : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι) v = _
  rw [coe_toEuclideanCLM_eq_toEuclideanLin, toEuclideanLin_apply]

lemma op_isSymmetric {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    ((op A : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) :
      EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι).IsSymmetric := by
  show (↑(Matrix.toEuclideanCLM (𝕜 := ℂ) A) : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι).IsSymmetric
  rw [coe_toEuclideanCLM_eq_toEuclideanLin]
  exact isHermitian_iff_isSymmetric.mp hA

lemma op_eigen {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (j : ι) :
    op A (hA.eigenvectorBasis j) = ((hA.eigenvalues j : ℝ) : ℂ) • hA.eigenvectorBasis j := by
  rw [op_apply, hA.mulVec_eigenvectorBasis j]
  ext i
  simp [Complex.real_smul]

lemma continuous_op : Continuous (fun A : Matrix ι ι ℂ => op A) :=
  ((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι)).toAlgEquiv.toLinearEquiv.toLinearMap).continuous_of_finiteDimensional

/-- For a positive semidefinite matrix, `‖A u‖² ≤ λ_top² ‖u‖²`. -/
lemma norm_op_sq_le {A : Matrix ι ι ℂ} (hA : A.PosSemidef) {t : ι}
    (ht : ∀ j, hA.isHermitian.eigenvalues j ≤ hA.isHermitian.eigenvalues t) (u : EuclideanSpace ℂ ι) :
    ‖op A u‖ ^ 2 ≤ hA.isHermitian.eigenvalues t ^ 2 * ‖u‖ ^ 2 := by
  have h := hA.isHermitian
  set b := h.eigenvectorBasis
  have hc : ∀ j, ⟪b j, op A u⟫_ℂ = (h.eigenvalues j : ℂ) * ⟪b j, u⟫_ℂ := by
    intro j
    rw [show ⟪b j, op A u⟫_ℂ = ⟪op A (b j), u⟫_ℂ from ((op_isSymmetric h) (b j) u).symm, op_eigen h j,
      inner_smul_left, Complex.conj_ofReal]
  rw [← b.sum_sq_norm_inner_right (op A u), ← b.sum_sq_norm_inner_right u, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [hc j, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
  have h0 := hA.eigenvalues_nonneg j
  have h1 := ht j
  have : h.eigenvalues j ^ 2 ≤ h.eigenvalues t ^ 2 := pow_le_pow_left₀ h0 h1 2
  exact mul_le_mul_of_nonneg_right this (sq_nonneg _)

/-- For a positive semidefinite matrix the operator norm is the largest eigenvalue. -/
lemma norm_op_eq {A : Matrix ι ι ℂ} (hA : A.PosSemidef) {t : ι}
    (ht : ∀ j, hA.isHermitian.eigenvalues j ≤ hA.isHermitian.eigenvalues t) :
    ‖op A‖ = hA.isHermitian.eigenvalues t := by
  have h0 := hA.eigenvalues_nonneg t
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ h0 fun u => ?_
    have h2 : ‖op A u‖ ^ 2 ≤ (hA.isHermitian.eigenvalues t * ‖u‖) ^ 2 := by
      rw [mul_pow]; exact norm_op_sq_le hA ht u
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg h0 (norm_nonneg _)) two_ne_zero).mp h2
  · have h1 := (op A).le_opNorm (hA.isHermitian.eigenvectorBasis t)
    rw [op_eigen hA.isHermitian t, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0,
      (hA.isHermitian.eigenvectorBasis).orthonormal.1 t, mul_one, mul_one] at h1
    exact h1

/-- **The eigenvalue ratio from a rank-one start along a path of matrices with no resonance.** Let `M` move
continuously through positive semidefinite matrices on `[a, b]`, from a matrix of rank at most one, and suppose that
along the way `r' ‖M s‖` (`r'` times the largest eigenvalue) is never a singular value of `M s`. Then at `b` every
eigenvalue other than a largest one is at most `r'` times the largest. -/
theorem eigenvalue_ratio_of_path {M : ℝ → Matrix ι ι ℂ} {a b r' : ℝ} (hab : a ≤ b)
    (hM : ContinuousOn M (Icc a b)) (hpsd : ∀ s ∈ Icc a b, (M s).PosSemidef)
    (hstart : finrank ℂ (LinearMap.range (op (M a) : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι)) ≤ 1)
    (hr'0 : 0 ≤ r') (hr'1 : r' < 1)
    (hres : ∀ s ∈ Icc a b, ∀ x : EuclideanSpace ℂ ι,
      op (M s) (op (M s) x) = (((r' * ‖op (M s)‖) ^ 2 : ℝ) : ℂ) • x → x = 0)
    (hb : (M b).PosSemidef) {t : ι}
    (ht : ∀ j, hb.isHermitian.eigenvalues j ≤ hb.isHermitian.eigenvalues t)
    (htpos : 0 < hb.isHermitian.eigenvalues t) {j : ι} (hjt : j ≠ t) :
    hb.isHermitian.eigenvalues j ≤ r' * hb.isHermitian.eigenvalues t := by
  have h := hb.isHermitian
  set e := h.eigenvectorBasis
  have hT : ContinuousOn (fun s => op (M s)) (Icc a b) := continuous_op.comp_continuousOn hM
  have hw : ContinuousOn (fun s => r' * ‖op (M s)‖) (Icc a b) :=
    continuousOn_const.mul (continuous_norm.comp_continuousOn hT)
  have hnorm := norm_op_eq hb ht
  have hμ : (r' * ‖op (M b)‖) ^ 2 < h.eigenvalues t ^ 2 := by
    rw [hnorm, mul_pow]
    have h1 : 0 < h.eigenvalues t ^ 2 := by positivity
    have h2 : r' ^ 2 < 1 := by nlinarith
    nlinarith
  have hc := contracts_of_path (T := fun s => op (M s)) (w := fun s => r' * ‖op (M s)‖) hab hT hw
    (fun s hs => op_isSymmetric (hpsd s hs).isHermitian) hres hstart
    (e.orthonormal.ne_zero t) (op_eigen h t) hμ (e j) (e.orthonormal.2 hjt.symm)
  have h0 := hb.eigenvalues_nonneg j
  have hn1 : ‖op (M b) (e j)‖ = h.eigenvalues j := by
    rw [op_eigen h j, norm_smul, Complex.norm_real, Real.norm_eq_abs, e.orthonormal.1 j, mul_one,
      abs_of_nonneg h0]
  have hej : ‖e j‖ = 1 := e.orthonormal.1 j
  rw [hn1, hej, hnorm, one_pow, mul_one, mul_pow] at hc
  have h0' : 0 ≤ r' * h.eigenvalues t := mul_nonneg hr'0 htpos.le
  exact (pow_le_pow_iff_left₀ h0 h0' two_ne_zero).mp (by rw [mul_pow]; exact hc)

/-- **The eigenvalues stay below the threshold along a path from zero.** Let `M` move continuously through Hermitian
matrices on `[a, b]` from `M a = 0`, and suppose that `w s ≥ 0` (continuous) is never a singular value of `M s`. Then
every eigenvalue of `M b` is at most `w b` in absolute value. -/
theorem eigenvalue_le_of_path_from_zero {M : ℝ → Matrix ι ι ℂ} {w : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hM : ContinuousOn M (Icc a b)) (hherm : ∀ s ∈ Icc a b, (M s).IsHermitian) (hw : ContinuousOn w (Icc a b))
    (hres : ∀ s ∈ Icc a b, ∀ x : EuclideanSpace ℂ ι, op (M s) (op (M s) x) = ((w s ^ 2 : ℝ) : ℂ) • x → x = 0)
    (hstart : M a = 0) (hb : (M b).IsHermitian) (hw0 : 0 ≤ w b) (j : ι) : |hb.eigenvalues j| ≤ w b := by
  have hT : ContinuousOn (fun s => op (M s)) (Icc a b) := continuous_op.comp_continuousOn hM
  have h0 : finrank ℂ (LinearMap.range (op (M a) : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι)) = 0 := by
    have hz : op (M a) = 0 := by rw [hstart]; exact map_zero _
    rw [hz, ContinuousLinearMap.coe_zero, LinearMap.range_zero, finrank_bot]
  have hc := norm_le_of_path_from_zero (T := fun s => op (M s)) hab hT hw
    (fun s hs => op_isSymmetric (hherm s hs)) hres h0 (hb.eigenvectorBasis j)
  have hn1 : ‖op (M b) (hb.eigenvectorBasis j)‖ = |hb.eigenvalues j| := by
    rw [op_eigen hb j, norm_smul, Complex.norm_real, Real.norm_eq_abs, hb.eigenvectorBasis.orthonormal.1 j,
      mul_one]
  rw [hn1, hb.eigenvectorBasis.orthonormal.1 j, one_pow, mul_one] at hc
  exact (pow_le_pow_iff_left₀ (abs_nonneg _) hw0 two_ne_zero).mp hc

end Matrix

end InertiaFlow

end YangMills
