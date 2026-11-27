import YMGap.OneLoopStiffness

/-!
# The one-loop term over shells: the current always softens, and the drops of the shells add (2026-11-26)

Tom, 2026-11-26: "Yes, the one-loop drop", "okay what else lets make some big moves", "Hold, keep going".

## Where this comes from

`OneLoopStiffness.oneLoopStiff_scaled`: at coupling `β` the Gaussian cell has stiffness
`β (κ − ⟪j, C₀ j⟫) + oneLoopTerm B Q C₀`, with `oneLoopTerm = trForm Q C₀ − wickVar B C₀` independent of `β`.
`ShellDrop.ShellDropAt` asks that one block lower the stiffness by a fixed `σ`. A block step integrates the modes of
one scale: in Bałaban's and in `4D_Wilson_Loop_RG`'s block-spin transformations the covariance is a sum of
covariances, one per scale (`GbsConvolution`). This file computes how the one-loop term behaves under such a sum.

## What is here

* **The trace forms.** `trForm_eq_trace`: `trForm Q C = tr(Q C)`. `wickVar_eq_trace`: `wickVar B C = 2 tr(C B C B)`
  (`wickCross B C C`, `wickCross B C₁ C₂ = tr(C₁ B C₂ B)`), for symmetric `B`, `C`.
* **The current softens the cell.** `wickCross_nonneg`: `tr(C₁ B C₂ B) ≥ 0` for covariances `C₁`, `C₂` (symmetric,
  positive semidefinite, `IsCov`) and symmetric `B`, by the spectral theorem for `C₁`. So **`wickVar_nonneg`** and
  **`oneLoopTerm_le_trForm`**: the quadratic part of the current can only lower the stiffness. **`wickVar_pos`**: if
  `C` is positive definite and `B ≠ 0`, strictly. **`oneLoopTerm_free`**: with `B = Q = 0` (a free field, an abelian
  twist) the one-loop term vanishes: a free field does not run.
* **The drops of the shells add.** `oneLoopTerm_add`: `oneLoopTerm B Q (C₁ + C₂) = oneLoopTerm B Q C₁ +
  oneLoopTerm B Q C₂ − 4 tr(C₁ B C₂ B)`. **`oneLoopTerm_add_le`**, **`oneLoopTerm_sum_le`**: the one-loop term of a
  sum of covariances is at most the sum of the terms; the interaction between scales only adds to the drop.
  **`shell_drops_add`**: if each shell has one-loop term `≤ −σ_k`, the sum has `≤ −Σ σ_k`.
  **`stiff_drops_add`**: at coupling `β`, with `C₀` the sum of the shells, the one-loop stiffness is at most
  `β (κ − ⟪j, C₀ j⟫) − Σ σ_k`.

## What it does not

* **The value of `B̃`, `Q̃` for the Wilson twist**, and so **the sign of the one-loop term** of a shell: the
  paramagnetic part `−wickVar` is always a drop (here); the contact part `trForm Q̃ C₀` can have either sign, and
  asymptotic freedom is the statement that the first wins. In the continuum the competition is the `4 − 1/3` of
  `11/3` (Nielsen–Hughes; *physics, not Lean*). Not computed here.
* **The expansion point** (see `OneLoopStiffness`, "What it does not"): `B̃`, `Q̃` are taken at the relaxed classical
  background of the twist, where the linear current vanishes.
* **The block step itself.** The shells here are covariances added at one background; a block step also changes the
  background (the effective action of the coarse field). The small-field link to `cellStiff` is not here either.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.OneLoopShells

open YangMills.OneLoopStiffness
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A covariance: symmetric and positive semidefinite. -/
def IsCov (C : E →ₗ[ℝ] E) : Prop := C.IsSymmetric ∧ ∀ x, 0 ≤ ⟪x, C x⟫

/-- `wickCross B C₁ C₂ = tr(C₁ B C₂ B)`. -/
def wickCross (B C₁ C₂ : E →ₗ[ℝ] E) : ℝ := LinearMap.trace ℝ E (C₁ ∘ₗ B ∘ₗ C₂ ∘ₗ B)

/-! ## 1. The trace forms -/

theorem trForm_eq_trace {Q : E →ₗ[ℝ] E} (hQ : Q.IsSymmetric) (C : E →ₗ[ℝ] E) :
    trForm Q C = LinearMap.trace ℝ E (Q ∘ₗ C) := by
  rw [LinearMap.trace_eq_sum_inner _ (e : OrthonormalBasis _ ℝ E)]
  unfold trForm
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.comp_apply, hQ]

omit [FiniteDimensional ℝ E] in
lemma pair_one {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) {B C : E →ₗ[ℝ] E} (hB : B.IsSymmetric)
    (hC : C.IsSymmetric) (u : E) :
    ∑ k, ⟪b k, C u⟫ * ⟪B (b k), C (B u)⟫ = ⟪u, (C ∘ₗ B ∘ₗ C ∘ₗ B) u⟫ := by
  calc ∑ k, ⟪b k, C u⟫ * ⟪B (b k), C (B u)⟫ = ∑ k, ⟪C u, b k⟫ * ⟪b k, B (C (B u))⟫ := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hB (b k) (C (B u)), real_inner_comm (C u) (b k)]
    _ = ⟪C u, B (C (B u))⟫ := b.sum_inner_mul_inner _ _
    _ = ⟪u, (C ∘ₗ B ∘ₗ C ∘ₗ B) u⟫ := by
        simp only [LinearMap.comp_apply]
        rw [hC u (B (C (B u)))]

omit [FiniteDimensional ℝ E] in
lemma pair_two {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) {B C : E →ₗ[ℝ] E} (hB : B.IsSymmetric)
    (hC : C.IsSymmetric) (u : E) :
    ∑ k, ⟪B (b k), C u⟫ * ⟪b k, C (B u)⟫ = ⟪u, (C ∘ₗ B ∘ₗ C ∘ₗ B) u⟫ := by
  calc ∑ k, ⟪B (b k), C u⟫ * ⟪b k, C (B u)⟫ = ∑ k, ⟪B (C u), b k⟫ * ⟪b k, C (B u)⟫ := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hB (b k) (C u), real_inner_comm (B (C u)) (b k)]
    _ = ⟪B (C u), C (B u)⟫ := b.sum_inner_mul_inner _ _
    _ = ⟪u, (C ∘ₗ B ∘ₗ C ∘ₗ B) u⟫ := by
        simp only [LinearMap.comp_apply]
        rw [hB (C u) (C (B u)), hC u (B (C (B u)))]

/-- **`wickVar B C = 2 tr(C B C B)`** for symmetric `B`, `C`. -/
theorem wickVar_eq_trace {B C : E →ₗ[ℝ] E} (hB : B.IsSymmetric) (hC : C.IsSymmetric) :
    wickVar B C = 2 * wickCross B C C := by
  unfold wickVar wickCross
  rw [LinearMap.trace_eq_sum_inner _ (e : OrthonormalBasis _ ℝ E), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_add_distrib, pair_one _ hB hC, pair_two _ hB hC]
  ring

/-- The cross term is symmetric in the two covariances (the trace is cyclic). -/
theorem wickCross_comm (B C₁ C₂ : E →ₗ[ℝ] E) : wickCross B C₁ C₂ = wickCross B C₂ C₁ := by
  unfold wickCross
  show LinearMap.trace ℝ E ((C₁ ∘ₗ B) ∘ₗ (C₂ ∘ₗ B)) = LinearMap.trace ℝ E ((C₂ ∘ₗ B) ∘ₗ (C₁ ∘ₗ B))
  exact LinearMap.trace_comp_comm' _ _

/-! ## 2. The current softens the cell -/

/-- **`tr(C₁ B C₂ B) ≥ 0`** for covariances `C₁`, `C₂` and symmetric `B`: in an eigenbasis of `C₁` it is
`Σᵢ λᵢ ⟪B fᵢ, C₂ B fᵢ⟫`. -/
theorem wickCross_nonneg {B C₁ C₂ : E →ₗ[ℝ] E} (hB : B.IsSymmetric) (h₁ : IsCov C₁) (h₂ : IsCov C₂) :
    0 ≤ wickCross B C₁ C₂ := by
  set f := h₁.1.eigenvectorBasis (rfl : Module.finrank ℝ E = Module.finrank ℝ E) with hf
  rw [wickCross, LinearMap.trace_eq_sum_inner _ f]
  refine Finset.sum_nonneg fun i _ => ?_
  have hev : C₁ (f i) = (h₁.1.eigenvalues rfl i : ℝ) • f i := by
    rw [hf, h₁.1.apply_eigenvectorBasis rfl i]
    simp
  have hlam : 0 ≤ h₁.1.eigenvalues rfl i := by
    have h0 := h₁.2 (f i)
    rw [hev, real_inner_smul_right, real_inner_self_eq_norm_sq, f.orthonormal.1 i] at h0
    simpa using h0
  simp only [LinearMap.comp_apply]
  rw [← h₁.1 (f i), hev, real_inner_smul_left, ← hB (f i)]
  exact mul_nonneg hlam (h₂.2 _)

/-- **The paramagnetic part is nonnegative**: `wickVar B C ≥ 0`. -/
theorem wickVar_nonneg {B C : E →ₗ[ℝ] E} (hB : B.IsSymmetric) (hC : IsCov C) : 0 ≤ wickVar B C := by
  rw [wickVar_eq_trace hB hC.1]
  exact mul_nonneg (by norm_num) (wickCross_nonneg hB hC hC)

/-- **The quadratic part of the current can only lower the stiffness**: `oneLoopTerm B Q C ≤ trForm Q C`. -/
theorem oneLoopTerm_le_trForm {B C : E →ₗ[ℝ] E} (hB : B.IsSymmetric) (hC : IsCov C) (Q : E →ₗ[ℝ] E) :
    oneLoopTerm B Q C ≤ trForm Q C := by
  unfold oneLoopTerm
  linarith [wickVar_nonneg hB hC]

/-- **A non-zero current softens the cell strictly**: if `C` is positive definite and `B ≠ 0`, `wickVar B C > 0`. -/
theorem wickVar_pos {B C : E →ₗ[ℝ] E} (hB : B.IsSymmetric) (hC : C.IsSymmetric)
    (hpos : ∀ x, x ≠ 0 → 0 < ⟪x, C x⟫) (hB0 : B ≠ 0) : 0 < wickVar B C := by
  rw [wickVar_eq_trace hB hC]
  refine mul_pos (by norm_num) ?_
  set f := hC.eigenvectorBasis (rfl : Module.finrank ℝ E = Module.finrank ℝ E) with hf
  rw [wickCross, LinearMap.trace_eq_sum_inner _ f]
  have hev : ∀ i, C (f i) = (hC.eigenvalues rfl i : ℝ) • f i := fun i => by
    rw [hf, hC.apply_eigenvectorBasis rfl i]
    simp
  have hlam : ∀ i, 0 < hC.eigenvalues rfl i := fun i => by
    have h0 := hpos (f i) (f.orthonormal.ne_zero i)
    rw [hev, real_inner_smul_right, real_inner_self_eq_norm_sq, f.orthonormal.1 i] at h0
    simpa using h0
  have hterm : ∀ i, ⟪f i, (C ∘ₗ B ∘ₗ C ∘ₗ B) (f i)⟫ = hC.eigenvalues rfl i * ⟪B (f i), C (B (f i))⟫ := fun i => by
    simp only [LinearMap.comp_apply]
    rw [← hC (f i), hev, real_inner_smul_left, ← hB (f i)]
  have hne : ∃ i, B (f i) ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    exact hB0 (f.toBasis.ext fun i => by simpa using hall i)
  obtain ⟨i₀, hi₀⟩ := hne
  refine Finset.sum_pos' (fun i _ => ?_) ⟨i₀, Finset.mem_univ _, ?_⟩
  · rw [hterm]
    exact mul_nonneg (hlam i).le (by
      by_cases h : B (f i) = 0
      · rw [h, map_zero, inner_zero_left]
      · exact (hpos _ h).le)
  · rw [hterm]
    exact mul_pos (hlam i₀) (hpos _ hi₀)

/-- **A free field does not run**: with `B = Q = 0` the one-loop term vanishes. -/
theorem oneLoopTerm_free (C : E →ₗ[ℝ] E) : oneLoopTerm (0 : E →ₗ[ℝ] E) 0 C = 0 := by
  simp [oneLoopTerm, trForm, wickVar]

/-! ## 3. The drops of the shells add -/

omit [FiniteDimensional ℝ E] in
lemma isCov_add {C₁ C₂ : E →ₗ[ℝ] E} (h₁ : IsCov C₁) (h₂ : IsCov C₂) : IsCov (C₁ + C₂) :=
  ⟨h₁.1.add h₂.1, fun x => by
    rw [LinearMap.add_apply, inner_add_right]
    exact add_nonneg (h₁.2 x) (h₂.2 x)⟩

omit [FiniteDimensional ℝ E] in
lemma isCov_sum {ι : Type*} (s : Finset ι) (C : ι → E →ₗ[ℝ] E) (hC : ∀ k ∈ s, IsCov (C k)) :
    IsCov (∑ k ∈ s, C k) := by
  refine ⟨fun x y => ?_, fun x => ?_⟩
  · simp only [LinearMap.sum_apply, sum_inner, inner_sum]
    exact Finset.sum_congr rfl fun k hk => (hC k hk).1 x y
  · simp only [LinearMap.sum_apply, inner_sum]
    exact Finset.sum_nonneg fun k hk => (hC k hk).2 x

lemma trForm_add (Q C₁ C₂ : E →ₗ[ℝ] E) : trForm Q (C₁ + C₂) = trForm Q C₁ + trForm Q C₂ := by
  simp only [trForm, LinearMap.add_apply, inner_add_right, Finset.sum_add_distrib]

omit [FiniteDimensional ℝ E] in
lemma wickCross_add_left (B C₁ C₂ D : E →ₗ[ℝ] E) :
    wickCross B (C₁ + C₂) D = wickCross B C₁ D + wickCross B C₂ D := by
  unfold wickCross
  rw [LinearMap.add_comp, map_add]

omit [FiniteDimensional ℝ E] in
lemma wickCross_add_right (B D C₁ C₂ : E →ₗ[ℝ] E) :
    wickCross B D (C₁ + C₂) = wickCross B D C₁ + wickCross B D C₂ := by
  unfold wickCross
  rw [LinearMap.add_comp, LinearMap.comp_add, LinearMap.comp_add, map_add]

/-- **The one-loop term of two shells**: the sum of the two, less four times their cross term. -/
theorem oneLoopTerm_add {B C₁ C₂ : E →ₗ[ℝ] E} (hB : B.IsSymmetric) (h₁ : C₁.IsSymmetric) (h₂ : C₂.IsSymmetric)
    (Q : E →ₗ[ℝ] E) :
    oneLoopTerm B Q (C₁ + C₂) = oneLoopTerm B Q C₁ + oneLoopTerm B Q C₂ - 4 * wickCross B C₁ C₂ := by
  unfold oneLoopTerm
  rw [trForm_add, wickVar_eq_trace hB (h₁.add h₂), wickVar_eq_trace hB h₁, wickVar_eq_trace hB h₂,
    wickCross_add_left, wickCross_add_right, wickCross_add_right, wickCross_comm B C₂ C₁]
  ring

/-- **The interaction between two shells only adds to the drop.** -/
theorem oneLoopTerm_add_le {B C₁ C₂ : E →ₗ[ℝ] E} (hB : B.IsSymmetric) (h₁ : IsCov C₁) (h₂ : IsCov C₂)
    (Q : E →ₗ[ℝ] E) : oneLoopTerm B Q (C₁ + C₂) ≤ oneLoopTerm B Q C₁ + oneLoopTerm B Q C₂ := by
  rw [oneLoopTerm_add hB h₁.1 h₂.1]
  linarith [wickCross_nonneg hB h₁ h₂]

lemma oneLoopTerm_zero (B Q : E →ₗ[ℝ] E) : oneLoopTerm B Q 0 = 0 := by
  simp [oneLoopTerm, trForm, wickVar]

/-- **The one-loop term of a sum of shells is at most the sum of their terms.** -/
theorem oneLoopTerm_sum_le {ι : Type*} (s : Finset ι) {B : E →ₗ[ℝ] E} (hB : B.IsSymmetric) (Q : E →ₗ[ℝ] E)
    (C : ι → E →ₗ[ℝ] E) (hC : ∀ k ∈ s, IsCov (C k)) :
    oneLoopTerm B Q (∑ k ∈ s, C k) ≤ ∑ k ∈ s, oneLoopTerm B Q (C k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [oneLoopTerm_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hCa := hC a (Finset.mem_insert_self a s)
    have hCs : ∀ k ∈ s, IsCov (C k) := fun k hk => hC k (Finset.mem_insert_of_mem hk)
    linarith [oneLoopTerm_add_le hB hCa (isCov_sum s C hCs) Q, ih hCs]

/-- **The drops of the shells add**: if each shell has one-loop term at most `−σ_k`, their sum has at most
`−Σ σ_k`. -/
theorem shell_drops_add {ι : Type*} (s : Finset ι) {B : E →ₗ[ℝ] E} (hB : B.IsSymmetric) (Q : E →ₗ[ℝ] E)
    (C : ι → E →ₗ[ℝ] E) (hC : ∀ k ∈ s, IsCov (C k)) (σ : ι → ℝ)
    (hσ : ∀ k ∈ s, oneLoopTerm B Q (C k) ≤ -σ k) :
    oneLoopTerm B Q (∑ k ∈ s, C k) ≤ -∑ k ∈ s, σ k := by
  refine (oneLoopTerm_sum_le s hB Q C hC).trans ?_
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_le_sum hσ

/-- **At coupling `β`**: with `C₀` the sum of the shells, the one-loop stiffness is at most the coupling times the
classical stiffness, less the sum of the shells' drops. -/
theorem stiff_drops_add [MeasurableSpace E] [BorelSpace E] {ι : Type*} (s : Finset ι) {T₀ : E →ₗ[ℝ] E}
    (C : ι → E →ₗ[ℝ] E) (hT : T₀.IsSymmetric) (hpos : ∀ x, x ≠ 0 → 0 < ⟪x, T₀ x⟫)
    (hTC : ∀ w, T₀ ((∑ k ∈ s, C k) w) = w) {B Q : E →ₗ[ℝ] E} (hB : B.IsSymmetric) (hQ : Q.IsSymmetric)
    (hC : ∀ k ∈ s, IsCov (C k)) (σ : ι → ℝ) (hσ : ∀ k ∈ s, oneLoopTerm B Q (C k) ≤ -σ k) {β : ℝ} (hβ : 0 < β)
    (κ : ℝ) (j : E) :
    oneLoopStiff β κ (β • T₀) j B Q ≤ β * (κ - ⟪j, (∑ k ∈ s, C k) j⟫) - ∑ k ∈ s, σ k := by
  rw [oneLoopStiff_scaled hT hpos hTC hB hQ hβ κ j]
  linarith [shell_drops_add s hB Q C hC σ hσ]

end YangMills.OneLoopShells
