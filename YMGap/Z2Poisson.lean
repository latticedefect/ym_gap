import Mathlib

/-!
# Poisson summation over `ℤ/2` (2026-11-19)

## Where this comes from

Tom, 2026-11-19: "Yes, prove it" — the two-component counterexample to line A's start. A `ℤ/2` gauge field on a
torus has degenerate vacua, and its doubling defect does not fall below a constant. The proof turns the `ℤ/2`
partition function into sums over closed surfaces and over boundaries (its dual). This file is the one piece of
Fourier analysis it needs, for any `ℤ/2`-linear map given by a matrix `M`.

## What is here

* `sgn`, the sign character of `ZMod 2`; `hat f η = ∑_w f(w) sgn(η·w)`.
* **`exists_sep`**: if `u` is not in the range of `M`, some `η` with `Mᵀη = 0` has `η·u = 1` (a dual functional,
  `Submodule.exists_dual_map_eq_bot_of_notMem`). No dimension count is used.
* **`char_sum`**: `∑_{η : Mᵀη = 0} sgn(η·u)` is the number of such `η` if `u` is in the range of `M`, else `0`.
* **`poisson`**: `|ker Mᵀ| ∑_v f(c + Mv) = |ker M| ∑_{η : Mᵀη = 0} hat f η · sgn(η·c)`.
* **`card_ker_mul`**: `|ker M| · 2^|κ| = |ker Mᵀ| · 2^|ι|` (rank of the transpose).
* **`hat_weight`**: for `f(w) = q^{|w|}`, `hat f η = (1 + q)^{|κ|} ((1 − q)/(1 + q))^{|η|}` when `q ≠ −1`.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.Z2Poisson

open Matrix Finset

/-- The sign character of `ZMod 2`. -/
def sgn (a : ZMod 2) : ℝ := if a = 0 then 1 else -1

@[simp] lemma sgn_zero : sgn 0 = 1 := by simp [sgn]

@[simp] lemma sgn_one : sgn 1 = -1 := by simp [sgn]

lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

lemma sgn_add (a b : ZMod 2) : sgn (a + b) = sgn a * sgn b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;> simp
  · show sgn (1 + 1) = 1
    rw [show (1 + 1 : ZMod 2) = 0 from rfl, sgn_zero]

lemma sgn_sum {α : Type*} (s : Finset α) (a : α → ZMod 2) : sgn (∑ i ∈ s, a i) = ∏ i ∈ s, sgn (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [sum_insert hi, prod_insert hi, sgn_add, ih]

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

lemma add_self' {α : Type*} (η : α → ZMod 2) : η + η = 0 :=
  funext fun k => CharTwo.add_self_eq_zero (η k)

/-- The Fourier transform on `κ → ZMod 2`. -/
def hat (f : (κ → ZMod 2) → ℝ) (η : κ → ZMod 2) : ℝ := ∑ w, f w * sgn (η ⬝ᵥ w)

/-- The vectors killed by `Mᵀ`. -/
def kerT (M : Matrix κ ι (ZMod 2)) : Finset (κ → ZMod 2) := univ.filter fun η => Mᵀ *ᵥ η = 0

/-- The vectors killed by `M`. -/
def kerM (M : Matrix κ ι (ZMod 2)) : Finset (ι → ZMod 2) := univ.filter fun v => M *ᵥ v = 0

/-- The range of `M`. -/
def rangeM (M : Matrix κ ι (ZMod 2)) : Finset (κ → ZMod 2) := univ.image fun v => M *ᵥ v

lemma dot_range_of_kerT (M : Matrix κ ι (ZMod 2)) {η : κ → ZMod 2} (hη : Mᵀ *ᵥ η = 0) (v : ι → ZMod 2) :
    η ⬝ᵥ (M *ᵥ v) = 0 := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hη, zero_dotProduct]

/-- **Separation**: a vector outside the range of `M` is detected by some `η` with `Mᵀη = 0`. -/
theorem exists_sep (M : Matrix κ ι (ZMod 2)) {u : κ → ZMod 2} (hu : u ∉ rangeM M) :
    ∃ η, Mᵀ *ᵥ η = 0 ∧ η ⬝ᵥ u = 1 := by
  have hu' : u ∉ LinearMap.range M.mulVecLin := by
    rintro ⟨v, rfl⟩
    exact hu (mem_image.mpr ⟨v, mem_univ _, rfl⟩)
  obtain ⟨f, hfu, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hu' inferInstance
  set η : κ → ZMod 2 := fun k => f (Pi.single k 1) with hηdef
  have hf : ∀ w, f w = η ⬝ᵥ w := by
    intro w
    rw [LinearMap.pi_apply_eq_sum_univ f w, dotProduct]
    refine sum_congr rfl fun k _ => ?_
    rw [smul_eq_mul, mul_comm]
    congr 2
    funext j
    simp [Pi.single_apply, eq_comm]
  refine ⟨η, ?_, ?_⟩
  · have h0 : ∀ v, η ⬝ᵥ (M *ᵥ v) = 0 := by
      intro v
      rw [← hf]
      have : f (M.mulVecLin v) ∈ (LinearMap.range M.mulVecLin).map f :=
        Submodule.mem_map_of_mem (LinearMap.mem_range_self _ v)
      rw [hmap, Submodule.mem_bot] at this
      simpa using this
    funext i
    have := h0 (Pi.single i 1)
    rw [dotProduct_mulVec, dotProduct_single, mul_one, ← mulVec_transpose] at this
    simpa using this
  · rw [← hf]
    rcases zmod2_cases (f u) with h | h
    · exact absurd h hfu
    · exact h

/-- **Characters of the kernel of `Mᵀ`.** -/
theorem char_sum (M : Matrix κ ι (ZMod 2)) (u : κ → ZMod 2) :
    ∑ η ∈ kerT M, sgn (η ⬝ᵥ u) = if u ∈ rangeM M then ((kerT M).card : ℝ) else 0 := by
  split_ifs with hu
  · obtain ⟨v, -, rfl⟩ := mem_image.mp hu
    rw [card_eq_sum_ones, Nat.cast_sum]
    refine sum_congr rfl fun η hη => ?_
    rw [dot_range_of_kerT M (mem_filter.mp hη).2 v, sgn_zero, Nat.cast_one]
  · obtain ⟨η₀, hη₀, h1⟩ := exists_sep M hu
    have hshift : ∑ η ∈ kerT M, sgn (η ⬝ᵥ u) = ∑ η ∈ kerT M, sgn ((η + η₀) ⬝ᵥ u) := by
      refine sum_nbij' (fun η => η + η₀) (fun η => η + η₀) ?_ ?_ ?_ ?_ ?_
      · intro η hη
        simp only [kerT, mem_filter, mem_univ, true_and] at hη ⊢
        rw [mulVec_add, hη, hη₀, add_zero]
      · intro η hη
        simp only [kerT, mem_filter, mem_univ, true_and] at hη ⊢
        rw [mulVec_add, hη, hη₀, add_zero]
      · intro η _
        rw [add_assoc, add_self', add_zero]
      · intro η _
        rw [add_assoc, add_self', add_zero]
      · intro η _
        rw [add_assoc, add_self', add_zero]
    have hneg : ∑ η ∈ kerT M, sgn ((η + η₀) ⬝ᵥ u) = -∑ η ∈ kerT M, sgn (η ⬝ᵥ u) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun η _ => ?_
      rw [add_dotProduct, sgn_add, h1, sgn_one]
      ring
    linarith

/-- The fibres of `v ↦ Mv` all have the size of the kernel. -/
lemma sum_comp_range (M : Matrix κ ι (ZMod 2)) (g : (κ → ZMod 2) → ℝ) :
    ∑ v, g (M *ᵥ v) = ((kerM M).card : ℝ) * ∑ u ∈ rangeM M, g u := by
  rw [sum_comp, mul_sum]
  refine sum_congr rfl fun u hu => ?_
  obtain ⟨v₀, -, rfl⟩ := mem_image.mp hu
  rw [nsmul_eq_mul]
  congr 1
  have : (univ.filter fun v => M *ᵥ v = M *ᵥ v₀).card = (kerM M).card := by
    refine card_nbij' (fun v => v + v₀) (fun v => v + v₀) ?_ ?_ ?_ ?_
    · intro v hv
      simp only [kerM, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hv ⊢
      rw [mulVec_add, hv, add_self']
    · intro v hv
      simp only [kerM, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hv ⊢
      rw [mulVec_add, hv, zero_add]
    · intro v _
      show v + v₀ + v₀ = v
      rw [add_assoc, add_self', add_zero]
    · intro v _
      show v + v₀ + v₀ = v
      rw [add_assoc, add_self', add_zero]
  exact_mod_cast this

/-- **Poisson summation over `ℤ/2`.** -/
theorem poisson (M : Matrix κ ι (ZMod 2)) (f : (κ → ZMod 2) → ℝ) (c : κ → ZMod 2) :
    ((kerT M).card : ℝ) * ∑ v, f (c + M *ᵥ v)
      = ((kerM M).card : ℝ) * ∑ η ∈ kerT M, hat f η * sgn (η ⬝ᵥ c) := by
  rw [sum_comp_range M (fun u => f (c + u))]
  have hR : ∑ η ∈ kerT M, hat f η * sgn (η ⬝ᵥ c)
      = ∑ w, f w * (if w + c ∈ rangeM M then ((kerT M).card : ℝ) else 0) := by
    simp only [hat, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun w _ => ?_
    rw [← char_sum M (w + c), mul_sum]
    refine sum_congr rfl fun η _ => ?_
    rw [dotProduct_add, sgn_add]
    ring
  rw [hR]
  have hS : ∑ w, f w * (if w + c ∈ rangeM M then ((kerT M).card : ℝ) else 0)
      = ((kerT M).card : ℝ) * ∑ u ∈ rangeM M, f (c + u) := by
    rw [mul_sum]
    simp only [mul_ite, mul_zero]
    rw [← sum_filter]
    refine sum_nbij' (fun w => w + c) (fun u => c + u) ?_ ?_ ?_ ?_ ?_
    · intro w hw
      exact (mem_filter.mp hw).2
    · intro u hu
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [add_comm c u, add_assoc, add_self', add_zero]
      exact hu
    · intro w _
      show c + (w + c) = w
      rw [add_comm, add_assoc, add_self', add_zero]
    · intro u _
      show c + u + c = u
      rw [add_comm c u, add_assoc, add_self', add_zero]
    · intro w _
      show f w * ((kerT M).card : ℝ) = ((kerT M).card : ℝ) * f (c + (w + c))
      rw [add_comm w c, ← add_assoc, add_self', zero_add, mul_comm]
  rw [hS]
  ring

lemma card_kerM_eq (M : Matrix κ ι (ZMod 2)) :
    (kerM M).card = 2 ^ Module.finrank (ZMod 2) (LinearMap.ker M.mulVecLin) := by
  classical
  have h := Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker M.mulVecLin)
  rw [ZMod.card] at h
  rw [← h]
  refine (Fintype.card_of_subtype (kerM M) fun v => ?_).symm
  simp [kerM]

lemma card_kerT_eq (M : Matrix κ ι (ZMod 2)) :
    (kerT M).card = 2 ^ Module.finrank (ZMod 2) (LinearMap.ker Mᵀ.mulVecLin) := by
  have := card_kerM_eq Mᵀ
  simpa [kerM, kerT] using this

/-- **The rank of the transpose**: `|ker M| · 2^|κ| = |ker Mᵀ| · 2^|ι|`. -/
theorem card_ker_mul (M : Matrix κ ι (ZMod 2)) :
    (kerM M).card * 2 ^ Fintype.card κ = (kerT M).card * 2 ^ Fintype.card ι := by
  rw [card_kerM_eq, card_kerT_eq, ← pow_add, ← pow_add]
  congr 1
  have h1 := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  have h2 := LinearMap.finrank_range_add_finrank_ker Mᵀ.mulVecLin
  have hr : Module.finrank (ZMod 2) (LinearMap.range M.mulVecLin)
      = Module.finrank (ZMod 2) (LinearMap.range Mᵀ.mulVecLin) := by
    have := Matrix.rank_transpose M
    simp only [Matrix.rank] at this
    exact this.symm
  rw [Module.finrank_fintype_fun_eq_card] at h1 h2
  omega

/-- The number of nonzero coordinates. -/
def wt (w : κ → ZMod 2) : ℕ := (univ.filter fun k => w k ≠ 0).card

lemma pow_wt (q : ℝ) (w : κ → ZMod 2) : q ^ wt w = ∏ k, (if w k = 0 then 1 else q) := by
  rw [wt, prod_ite, prod_const_one, one_mul, prod_const]

lemma sgn_dot (η w : κ → ZMod 2) : sgn (η ⬝ᵥ w) = ∏ k, sgn (η k * w k) := by
  rw [dotProduct, sgn_sum]

/-- **The transform of a product weight.** -/
theorem hat_prod (φ : ZMod 2 → ℝ) (η : κ → ZMod 2) :
    hat (fun w => ∏ k, φ (w k)) η = ∏ k, (φ 0 + sgn (η k) * φ 1) := by
  simp only [hat, sgn_dot, ← prod_mul_distrib]
  rw [show (univ : Finset (κ → ZMod 2)) = Fintype.piFinset fun _ => univ from (Fintype.piFinset_univ).symm,
    ← Finset.prod_univ_sum (t := fun _ => univ) (f := fun i a => φ a * sgn (η i * a))]
  refine prod_congr rfl fun k _ => ?_
  rw [show (univ : Finset (ZMod 2)) = {0, 1} from rfl, sum_pair (by decide)]
  simp [mul_comm]

/-- **The transform of `q^{|w|}`**: `(1 + q)^{|κ|} ((1 − q)/(1 + q))^{|η|}`. -/
theorem hat_weight (q : ℝ) (hq : 1 + q ≠ 0) (η : κ → ZMod 2) :
    hat (fun w => q ^ wt w) η = (1 + q) ^ Fintype.card κ * ((1 - q) / (1 + q)) ^ wt η := by
  have e : (fun w : κ → ZMod 2 => q ^ wt w) = fun w => ∏ k, (fun a : ZMod 2 => if a = 0 then 1 else q) (w k) := by
    funext w; rw [pow_wt]
  rw [e, hat_prod (fun a : ZMod 2 => if a = 0 then 1 else q)]
  simp only [one_ne_zero, if_true, if_false]
  rw [pow_wt, ← Finset.card_univ, ← prod_const, ← prod_mul_distrib]
  refine prod_congr rfl fun k _ => ?_
  rcases zmod2_cases (η k) with h | h <;> simp [h] <;> field_simp <;> ring

end YangMills.Z2Poisson
