import YMGap.MarkedLog

/-!
# The marked logarithm identity, `n` marks (2026-11-22)

Tom, 2026-11-22: "n marks" (after the one-mark identity of `MarkedLog`).

## What is here

* **The placements of `n` marks.** For positions `P`, base values `u` and mark weights `v k`, `embSum u v` is the sum over
  the injective placements `e : Fin n ↪ P` of the marks of `∏_{j unmarked} u j · ∏_k v k (e k)`. `embSum_zero`: with no
  marks it is `∏ u`. **`embSum_cons`**: placing one more mark is choosing a position not yet taken
  (`Equiv.embeddingFinSucc`).
* **`hasDerivAt_embSum`**: along `u + t w`, the derivative of `embSum u v` is `embSum (u + t w) (cons w v)`: one more mark.
* **`pow_mul_embSum_le`**: for `u, v ≥ 0`, `ηⁿ · embSum u v ≤ ∏_j (u j + η Σ_k v k j)` (the one-mark bound of
  `MarkedLog.eta_sum_erase_prod_le`, iterated).

* **`cTerm`**: the cluster term with `n` marks, `coefficient(z) · embSum (b ∘ z) (L ∘ z) / (m+1)!`, the marks placed on
  distinct polymers of the cluster; `cTerm_zero` (no marks: their `term`), **`hasDerivAt_cTerm`** (one more mark is one
  more derivative), **`norm_cTerm_le`** (`‖cTerm‖ ≤ η⁻ⁿ ‖term at ‖b‖ + η Σ_k ‖L k‖‖`).
* `kappa n L b`: the cumulant of the `n` marks, `log total` differentiated in the strength of each mark in turn at `0`.
* **`marked_log`** (the identity, by induction on the marks): under their `Ready` at `‖b‖ + (ε + η) Σ_k ‖L k‖`,
  `kappa n L b = Σ_z cTerm R b L z`. Each step is the step of `MarkedLog.marked_log_one` at a shifted base, with the
  bound `η⁻⁽ⁿ⁺¹⁾` uniform on `|t| < ε`.
* **`cTerm_eq_zero`**: a cluster that misses one of the marks contributes nothing; the cumulant is a sum over the
  clusters that touch every mark.
* **`markedN_tail`**: if a mark sits on polymers through a site `x`, the clusters of cover number at least `c` weigh at
  most `η⁻ⁿ γ (1 − q)⁻¹ e^{−a c}`.

## What it does not do

The readout of a group is the moment `part_t total / total`, not the cumulant: the two are joined by the
moment–cumulant formula (`part_t total / total = Σ_π ∏_{B ∈ π} kappa_B`, over the partitions `π` of the marks), which
is not written here, nor is the moment side (`part_t total` as the `n`-th derivative of `total`). The bridge to their
`gasPoly` at a fixed field, the large-field regions, `Ready` for their activities with insertions and the tail in
physical distance are as in `MarkedLog`. Nothing here is a step on `WordLossContraction` by itself.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.MarkedLog

open Finset

section Placements

variable {P : Type*} [Fintype P] [DecidableEq P]

/-- The positions taken by a placement. -/
def rg {n : ℕ} (e : Fin n ↪ P) : Finset P := univ.map e

omit [Fintype P] [DecidableEq P] in
lemma mem_rg {n : ℕ} (e : Fin n ↪ P) (j : P) : j ∈ rg e ↔ ∃ k, e k = j := by
  simp [rg]

/-- **The placements of `n` marks on the positions `P`**: `Σ_{e : Fin n ↪ P} ∏_{j ∉ range e} u j · ∏_k v k (e k)`. -/
def embSum {n : ℕ} (u : P → ℝ) (v : Fin n → P → ℝ) : ℝ :=
  ∑ e : Fin n ↪ P, (∏ j, if j ∈ rg e then 1 else u j) * ∏ k, v k (e k)

/-- With no marks, the placements give the product of the base values. -/
lemma embSum_zero (u : P → ℝ) (v : Fin 0 → P → ℝ) : embSum u v = ∏ j, u j := by
  unfold embSum
  rw [Fintype.sum_unique]
  simp [rg]

omit [Fintype P] [DecidableEq P] in
lemma mem_rg_succ {n : ℕ} (e : Fin (n + 1) ↪ P) (j : P) :
    j ∈ rg e ↔ j ∈ rg (Equiv.embeddingFinSucc n P e).1 ∨ j = (Equiv.embeddingFinSucc n P e).2 := by
  simp only [mem_rg, Equiv.embeddingFinSucc_fst, Equiv.embeddingFinSucc_snd, Function.comp_apply]
  constructor
  · rintro ⟨k, rfl⟩
    exact Fin.cases (Or.inr rfl) (fun k => Or.inl ⟨k, rfl⟩) k
  · rintro (⟨k, rfl⟩ | rfl)
    · exact ⟨k.succ, rfl⟩
    · exact ⟨0, rfl⟩

/-- **One more mark is a position not yet taken**:
`embSum u (cons w v) = Σ_e ∏_k v k (e k) · Σ_{j ∉ range e} w j · ∏_{j' ∉ range e, j' ≠ j} u j'`. -/
lemma embSum_cons {n : ℕ} (u w : P → ℝ) (v : Fin n → P → ℝ) :
    embSum u (Fin.cons w v) = ∑ e : Fin n ↪ P, (∏ k, v k (e k)) *
      ∑ j, if j ∈ rg e then 0 else w j * ∏ j', if j' ∈ rg e ∨ j' = j then 1 else u j' := by
  unfold embSum
  rw [Fintype.sum_equiv (Equiv.embeddingFinSucc n P) _
    (fun σ => (∏ j, if j ∈ rg σ.1 ∨ j = σ.2.1 then 1 else u j) * (w σ.2.1 * ∏ k, v k (σ.1 k))) (fun e => ?_)]
  · rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.mul_sum]
    rw [← Finset.sum_subtype (univ.filter fun j => j ∉ Set.range e) (fun j => by simp)
      (fun j => (∏ j', if j' ∈ rg e ∨ j' = j then 1 else u j') * (w j * ∏ k, v k (e k)))]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hiff : (j ∉ Set.range e) ↔ ¬ (j ∈ rg e) := by simp [mem_rg, Set.mem_range]
    by_cases hj : j ∈ rg e
    · have : ¬ (j ∉ Set.range e) := fun h => (hiff.mp h) hj
      simp only [this, if_false, hj, if_true, mul_zero]
    · have : j ∉ Set.range e := hiff.mpr hj
      simp only [this, hj, if_false, not_false_eq_true, if_true]
      ring
  · congr 1
    · refine Finset.prod_congr rfl fun j _ => ?_
      exact if_congr (mem_rg_succ e j) rfl rfl
    · rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, Equiv.embeddingFinSucc_fst, Equiv.embeddingFinSucc_snd,
        Function.comp_apply]

/-- The product over the untaken positions with `j` removed, as a product over all positions. -/
lemma prod_erase_rg {n : ℕ} (e : Fin n ↪ P) (f : P → ℝ) (j : P) :
    ∏ j' ∈ univ.erase j, (if j' ∈ rg e then 1 else f j') = ∏ j', if j' ∈ rg e ∨ j' = j then 1 else f j' := by
  rw [← Finset.mul_prod_erase univ (fun j' => if j' ∈ rg e ∨ j' = j then 1 else f j') (mem_univ j)]
  simp only [or_true, if_true, one_mul]
  refine Finset.prod_congr rfl fun j' hj' => ?_
  have : j' ≠ j := Finset.ne_of_mem_erase hj'
  simp [this]

/-- **Along `u + t w` the placements gain one mark**: the derivative of `t ↦ embSum (u + t w) v` is
`embSum (u + t w) (cons w v)`. -/
theorem hasDerivAt_embSum {n : ℕ} (u w : P → ℝ) (v : Fin n → P → ℝ) (t : ℝ) :
    HasDerivAt (fun t => embSum (fun j => u j + t * w j) v) (embSum (fun j => u j + t * w j) (Fin.cons w v)) t := by
  rw [embSum_cons]
  unfold embSum
  refine HasDerivAt.fun_sum fun e _ => ?_
  rw [mul_comm (∏ k, v k (e k))]
  refine HasDerivAt.mul_const ?_ _
  have hf : ∀ j ∈ (univ : Finset P), HasDerivAt (fun t => if j ∈ rg e then 1 else u j + t * w j)
      (if j ∈ rg e then 0 else w j) t := by
    intro j _
    split_ifs
    · exact hasDerivAt_const _ _
    · simpa using ((hasDerivAt_id t).mul_const (w j)).const_add (u j)
  have hp := HasDerivAt.fun_finsetProd hf
  convert hp using 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_eq_mul, prod_erase_rg]
  split_ifs with hj
  · simp
  · ring

/-- The product over all positions of `if taken ∨ = j then 1 else u` is the product over the untaken positions other
than `j`. -/
lemma prod_ite_rg_eq {n : ℕ} (e : Fin n ↪ P) (u : P → ℝ) (j : P) :
    (∏ j', if j' ∈ rg e ∨ j' = j then 1 else u j')
      = ∏ j' ∈ (univ.filter fun i => i ∉ rg e).erase j, u j' := by
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul]
  refine Finset.prod_congr ?_ fun _ _ => rfl
  ext j'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, not_or]
  tauto

/-- **The bound on the placements**: for `u, v ≥ 0` and `η ≥ 0`, `ηⁿ · embSum u v ≤ ∏_j (u j + η Σ_k v k j)`. -/
theorem pow_mul_embSum_le : ∀ (n : ℕ) (u : P → ℝ) (v : Fin n → P → ℝ), (∀ j, 0 ≤ u j) → (∀ k j, 0 ≤ v k j) →
    ∀ {η : ℝ}, 0 ≤ η → η ^ n * embSum u v ≤ ∏ j, (u j + η * ∑ k, v k j)
  | 0, u, v, _, _, η, _ => by
    rw [embSum_zero]; simp
  | n + 1, u, v, hu, hv, η, hη => by
    have hcons : v = Fin.cons (v 0) (Fin.tail v) := (Fin.cons_self_tail v).symm
    rw [hcons, embSum_cons]
    set w := v 0
    set v' := Fin.tail v
    have hw : ∀ j, 0 ≤ w j := hv 0
    have hv' : ∀ k j, 0 ≤ v' k j := fun k j => hv k.succ j
    have hinner : ∀ e : Fin n ↪ P, η * (∑ j, if j ∈ rg e then 0 else
        w j * ∏ j', if j' ∈ rg e ∨ j' = j then 1 else u j')
        ≤ ∏ j, if j ∈ rg e then 1 else u j + η * w j := by
      intro e
      set S : Finset P := univ.filter fun j => j ∉ rg e with hS
      have h1 := MarkedLog.eta_sum_erase_prod_le u w hu hw hη S
      have hL : (∑ j, if j ∈ rg e then 0 else w j * ∏ j', if j' ∈ rg e ∨ j' = j then 1 else u j')
          = ∑ j ∈ S, (∏ i ∈ S.erase j, u i) * w j := by
        rw [hS, Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs with hj
        · rfl
        · rw [mul_comm, prod_ite_rg_eq]
      have hR : (∏ j, if j ∈ rg e then 1 else u j + η * w j) = ∏ j ∈ S, (u j + η * w j) := by
        rw [hS, Finset.prod_filter]
        refine Finset.prod_congr rfl fun j _ => ?_
        split_ifs <;> rfl
      rw [hL, hR]; exact h1
    have hstep : η ^ (n + 1) * (∑ e : Fin n ↪ P, (∏ k, v' k (e k)) *
        ∑ j, if j ∈ rg e then 0 else w j * ∏ j', if j' ∈ rg e ∨ j' = j then 1 else u j')
        ≤ η ^ n * embSum (fun j => u j + η * w j) v' := by
      unfold embSum
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun e _ => ?_
      have hpv : 0 ≤ ∏ k, v' k (e k) := Finset.prod_nonneg fun k _ => hv' k _
      have hI := hinner e
      have hprod : (∏ j, if j ∈ rg e then 1 else u j + η * w j)
          = ∏ j, if j ∈ rg e then 1 else (fun j => u j + η * w j) j := rfl
      calc η ^ (n + 1) * ((∏ k, v' k (e k)) * ∑ j, if j ∈ rg e then 0 else
              w j * ∏ j', if j' ∈ rg e ∨ j' = j then 1 else u j')
          = η ^ n * (∏ k, v' k (e k)) * (η * ∑ j, if j ∈ rg e then 0 else
              w j * ∏ j', if j' ∈ rg e ∨ j' = j then 1 else u j') := by ring
        _ ≤ η ^ n * (∏ k, v' k (e k)) * ∏ j, if j ∈ rg e then 1 else u j + η * w j :=
            mul_le_mul_of_nonneg_left hI (mul_nonneg (pow_nonneg hη n) hpv)
        _ = η ^ n * ((∏ j, if j ∈ rg e then 1 else u j + η * w j) * ∏ k, v' k (e k)) := by ring
    have hIH := pow_mul_embSum_le n (fun j => u j + η * w j) v' (fun j => add_nonneg (hu j)
      (mul_nonneg hη (hw j))) hv' hη
    refine hstep.trans (hIH.trans (le_of_eq (Finset.prod_congr rfl fun j _ => ?_)))
    rw [Fin.sum_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ]
    ring

end Placements

/-- The placements are bounded by the placements of the absolute values. -/
lemma abs_embSum_le {P : Type*} [Fintype P] [DecidableEq P] {n : ℕ} (u : P → ℝ) (v : Fin n → P → ℝ) :
    |embSum u v| ≤ embSum (fun j => |u j|) (fun k j => |v k j|) := by
  unfold embSum
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => ?_)
  rw [abs_mul, Finset.abs_prod, Finset.abs_prod]
  refine le_of_eq ?_
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  split_ifs <;> simp

section Identity

open YM.Push.AbsoluteSums YM.Push.AbsoluteSums.Gas YM.Push.AbsoluteSums.Trees YM.Push.AbsoluteSums.Ursell
open YM.RG YM.Lattice Filter
open scoped BigOperators Classical Topology

variable {ι : Type*} (R : ι → ι → Prop)

/-- The bound with `n` marks: `‖b‖ + c Σ_k ‖L k‖`. -/
def domN {n : ℕ} (b : ι → ℝ) (L : Fin n → ι → ℝ) (c : ℝ) : ι → ℝ := fun i => ‖b i‖ + c * ∑ k, ‖L k i‖

lemma domN_nonneg {n : ℕ} (b : ι → ℝ) (L : Fin n → ι → ℝ) {c : ℝ} (hc : 0 ≤ c) (i : ι) : 0 ≤ domN b L c i :=
  add_nonneg (norm_nonneg _) (mul_nonneg hc (Finset.sum_nonneg fun _ _ => norm_nonneg _))

/-- **The cluster term with `n` marks**: the coefficient times the placements of the marks on the cluster's positions,
over `(m+1)!`. -/
def cTerm {n : ℕ} (b : ι → ℝ) (L : Fin n → ι → ℝ) (z : Clusters ι) : ℝ :=
  coefficient R z.2 * embSum (fun j => b (z.2 j)) (fun k j => L k (z.2 j)) / (z.1 + 1).factorial

/-- With no marks it is their cluster term. -/
lemma cTerm_zero (b : ι → ℝ) (L : Fin 0 → ι → ℝ) (z : Clusters ι) : cTerm R b L z = term R b z := by
  unfold cTerm term
  rw [embSum_zero]

/-- **One more mark is one more derivative of the cluster term.** -/
theorem hasDerivAt_cTerm {n : ℕ} (b W : ι → ℝ) (L : Fin n → ι → ℝ) (z : Clusters ι) (t : ℝ) :
    HasDerivAt (fun t => cTerm R (wAt b W t) L z) (cTerm R (wAt b W t) (Fin.cons W L) z) t := by
  have h := hasDerivAt_embSum (fun j => b (z.2 j)) (fun j => W (z.2 j)) (fun k j => L k (z.2 j)) t
  have hcons : (Fin.cons (fun j => W (z.2 j)) (fun k j => L k (z.2 j)) : Fin (n + 1) → _ → ℝ)
      = fun k j => (Fin.cons W L : Fin (n + 1) → ι → ℝ) k (z.2 j) := by
    funext k j
    refine Fin.cases ?_ (fun k => ?_) k <;> simp
  rw [hcons] at h
  have := (h.const_mul (coefficient R z.2)).div_const ((z.1 + 1).factorial : ℝ)
  unfold cTerm wAt
  exact this

/-- Their cluster term is monotone in nonnegative weights. -/
lemma norm_term_mono {w w' : ι → ℝ} (h0 : ∀ i, 0 ≤ w i) (hle : ∀ i, w i ≤ w' i) (z : Clusters ι) :
    ‖term R w z‖ ≤ ‖term R w' z‖ := by
  rw [term_nonneg, term_nonneg]
  unfold clusters
  have hF : (0 : ℝ) < (z.1 + 1).factorial := by exact_mod_cast Nat.factorial_pos _
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Finset.prod_le_prod
    (fun i _ => norm_nonneg _) fun i _ => ?_) (abs_nonneg _)) hF.le
  dsimp only
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (h0 _), abs_of_nonneg ((h0 _).trans (hle _))]
  exact hle _

/-- **The cluster term with `n` marks is bounded** by `η⁻ⁿ` times their term at the weights `domN b L η`. -/
theorem norm_cTerm_le {n : ℕ} (b : ι → ℝ) (L : Fin n → ι → ℝ) {η : ℝ} (hη : 0 < η) (z : Clusters ι) :
    ‖cTerm R b L z‖ ≤ (η ^ n)⁻¹ * ‖term R (domN b L η) z‖ := by
  have hF : (0 : ℝ) < (z.1 + 1).factorial := by exact_mod_cast Nat.factorial_pos _
  have hE := abs_embSum_le (fun j => b (z.2 j)) (fun k j => L k (z.2 j))
  have hB := pow_mul_embSum_le n (fun j => |b (z.2 j)|) (fun k j => |L k (z.2 j)|) (fun j => abs_nonneg _)
    (fun k j => abs_nonneg _) hη.le
  have hdom : (∏ j, (|b (z.2 j)| + η * ∑ k, |L k (z.2 j)|)) = ∏ j, domN b L η (z.2 j) := by
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [domN, Real.norm_eq_abs]
  rw [hdom] at hB
  have hterm : ‖term R (domN b L η) z‖
      = |coefficient R z.2| * (∏ j, domN b L η (z.2 j)) / (z.1 + 1).factorial := by
    rw [term_nonneg]
    unfold clusters
    congr 2
    refine Finset.prod_congr rfl fun j _ => ?_
    dsimp only
    rw [Real.norm_eq_abs, abs_of_nonneg (domN_nonneg b L hη.le _)]
  rw [hterm]
  unfold cTerm
  rw [norm_div, norm_mul, Real.norm_eq_abs (coefficient R z.2), Real.norm_eq_abs ((z.1 + 1).factorial : ℝ),
    abs_of_pos hF, Real.norm_eq_abs]
  have hηn : 0 < η ^ n := pow_pos hη n
  have h1 : |embSum (fun j => b (z.2 j)) (fun k j => L k (z.2 j))| ≤ (η ^ n)⁻¹ * ∏ j, domN b L η (z.2 j) := by
    refine hE.trans ?_
    rw [le_inv_mul_iff₀ hηn]
    exact hB
  calc |coefficient R z.2| * |embSum (fun j => b (z.2 j)) (fun k j => L k (z.2 j))| / (z.1 + 1).factorial
      ≤ |coefficient R z.2| * ((η ^ n)⁻¹ * ∏ j, domN b L η (z.2 j)) / (z.1 + 1).factorial :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)) hF.le
    _ = (η ^ n)⁻¹ * (|coefficient R z.2| * (∏ j, domN b L η (z.2 j)) / (z.1 + 1).factorial) := by ring

/-- **The cumulant of `n` marks**: the derivative of `log total` in the strength of each mark in turn, at `0`
(`kappa 0 = log total`; `kappa (n+1) L b = d/dt kappa n (tail L) (b + t L 0)` at `t = 0`). -/
def kappa : (n : ℕ) → (Fin n → ι → ℝ) → (ι → ℝ) → ℝ
  | 0, _, b => Real.log (total R b)
  | n + 1, L, b => deriv (fun t => kappa n (Fin.tail L) (wAt b (L 0) t)) 0

/-- **The marked logarithm identity, `n` marks.** For a hard-core gas on a finite alphabet whose weights
`domN b L (ε + η) = ‖b‖ + (ε + η) Σ_k ‖L k‖` satisfy their criterion `Ready` (`ε, η > 0`), the cumulant of the marks is
the sum over clusters of the cluster terms with the marks placed on distinct polymers of the cluster:
`kappa n L b = Σ_z coefficient(z) · Σ_{e : Fin n ↪ positions} ∏_{j unmarked} b(z_j) ∏_k L_k(z_{e k}) / (m+1)!`. -/
theorem marked_log [Fintype ι] (hr : Hard R) {N : Side} (X : ι → Support N) (B : ℕ) (ht : Tests R X)
    {a γ δ q ε η : ℝ} (ha : 0 ≤ a) (hε : 0 < ε) (hη : 0 < η) :
    ∀ (n : ℕ) (L : Fin n → ι → ℝ) (b : ι → ℝ), Ready X B (domN b L (ε + η)) a γ δ q →
      kappa R n L b = ∑' z, cTerm R b L z := by
  have hX : ∀ i, (X i).Nonempty := fun i => by
    obtain ⟨x, hx, -⟩ := ht i i (hr.diag i); exact ⟨x, hx⟩
  have hεη : 0 ≤ ε + η := by linarith
  intro n
  induction n with
  | zero =>
    intro L b h
    have hR : Ready X B (fun i => ‖b i‖) a γ δ q := by
      refine ready_mono h (fun i => norm_nonneg _) fun i => ?_
      simp [domN]
    have hp := price_log R b hr X B ht ha hR
    simp only [kappa]
    rw [hp.2.2.2.2]
    unfold logSum
    exact tsum_congr fun z => (cTerm_zero R b L z).symm
  | succ n ih =>
    intro L b h
    set W := L 0 with hW
    set L' := Fin.tail L with hL'
    have hL : (Fin.cons W L' : Fin (n + 1) → ι → ℝ) = L := Fin.cons_self_tail L
    -- the weights at `b + t W` stay under `domN b L (ε + η)` for `|t| ≤ ε`
    have hsplit : ∀ i, domN b L (ε + η) i = ‖b i‖ + (ε + η) * ‖W i‖ + (ε + η) * ∑ k, ‖L' k i‖ := by
      intro i
      simp only [domN, Fin.sum_univ_succ, hW, hL', Fin.tail]
      ring
    have hshift : ∀ t, |t| ≤ ε → ∀ i, domN (wAt b W t) L' (ε + η) i ≤ domN b L (ε + η) i := by
      intro t ht i
      rw [hsplit]
      have h1 := norm_wAt_le b W ht i
      simp only [dom] at h1
      simp only [domN]
      have : ε * ‖W i‖ ≤ (ε + η) * ‖W i‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      linarith
    have hIH : ∀ t, |t| ≤ ε → kappa R n L' (wAt b W t) = ∑' z, cTerm R (wAt b W t) L' z := fun t ht =>
      ih L' (wAt b W t) (ready_mono h (fun i => domN_nonneg _ _ hεη i) (hshift t ht))
    -- the uniform bound on the derivatives
    have hdomN : (fun i => ‖domN b L (ε + η) i‖) = domN b L (ε + η) := by
      funext i; rw [Real.norm_eq_abs, abs_of_nonneg (domN_nonneg b L hεη i)]
    have hRd : Ready X B (fun i => ‖domN b L (ε + η) i‖) a γ δ q := by rw [hdomN]; exact h
    have hsum := (absolute R (domN b L (ε + η)) X B ht hX ha hRd).2.1
    have hU : Summable fun z => (η ^ (n + 1))⁻¹ * ‖term R (domN b L (ε + η)) z‖ := hsum.mul_left _
    have hbound : ∀ z t, t ∈ Set.Ioo (-ε) ε →
        ‖cTerm R (wAt b W t) (Fin.cons W L') z‖ ≤ (η ^ (n + 1))⁻¹ * ‖term R (domN b L (ε + η)) z‖ := by
      intro z t htt
      have ht : |t| ≤ ε := abs_le.mpr ⟨htt.1.le, htt.2.le⟩
      refine (norm_cTerm_le R (wAt b W t) (Fin.cons W L') hη z).trans ?_
      refine mul_le_mul_of_nonneg_left (norm_term_mono R (fun i => domN_nonneg _ _ hη.le i) (fun i => ?_) z)
        (inv_nonneg.mpr (pow_nonneg hη.le _))
      have h1 := norm_wAt_le b W ht i
      simp only [dom] at h1
      rw [hsplit]
      simp only [domN, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      have hs : 0 ≤ ∑ k, ‖L' k i‖ := Finset.sum_nonneg fun k _ => norm_nonneg _
      nlinarith [norm_nonneg (W i)]
    have hS0 : Summable fun z => cTerm R (wAt b W 0) L' z := by
      refine Summable.of_norm_bounded (hsum.mul_left (η ^ n)⁻¹) fun z => ?_
      refine (norm_cTerm_le R (wAt b W 0) L' hη z).trans ?_
      refine mul_le_mul_of_nonneg_left (norm_term_mono R (fun i => domN_nonneg _ _ hη.le i) (fun i => ?_) z)
        (inv_nonneg.mpr (pow_nonneg hη.le _))
      rw [wAt_zero, hsplit]
      simp only [domN]
      have hs : 0 ≤ ∑ k, ‖L' k i‖ := Finset.sum_nonneg fun k _ => norm_nonneg _
      nlinarith [norm_nonneg (W i)]
    have hmem : (0 : ℝ) ∈ Set.Ioo (-ε) ε := ⟨by linarith, hε⟩
    have hD := hasDerivAt_tsum_of_isPreconnected hU isOpen_Ioo isPreconnected_Ioo
      (g := fun z t => cTerm R (wAt b W t) L' z) (g' := fun z t => cTerm R (wAt b W t) (Fin.cons W L') z)
      (fun z t _ => hasDerivAt_cTerm R b W L' z t) (fun z t ht => hbound z t ht) hmem hS0 hmem
    simp only [wAt_zero, hL] at hD
    -- the cumulant is that derivative
    have hev : (fun t => kappa R n L' (wAt b W t)) =ᶠ[𝓝 0] fun t => ∑' z, cTerm R (wAt b W t) L' z := by
      filter_upwards [Icc_mem_nhds (show -ε < 0 by linarith) hε] with t ht
      exact hIH t (abs_le.mpr ⟨ht.1, ht.2⟩)
    show deriv (fun t => kappa R n (Fin.tail L) (wAt b (L 0) t)) 0 = _
    exact (hD.congr_of_eventuallyEq hev).deriv

/-- **A cluster that misses a mark contributes nothing**: if some mark `k` is carried by no polymer of `z`, the
cluster term vanishes. So the cumulant is a sum over the clusters that touch every mark. -/
theorem cTerm_eq_zero {n : ℕ} (b : ι → ℝ) (L : Fin n → ι → ℝ) (z : Clusters ι) (k : Fin n)
    (hk : ∀ j, L k (z.2 j) = 0) : cTerm R b L z = 0 := by
  unfold cTerm embSum
  rw [Finset.sum_eq_zero, mul_zero, zero_div]
  intro e _
  rw [Finset.prod_eq_zero (mem_univ k) (hk (e k)), mul_zero]

/-- **The cumulant of `n` marks is local up to an exponential tail.** If the mark `k₀` sits on polymers through the
site `x` (`L k₀ i ≠ 0 → x ∈ X i`) and `Ready` holds at `domN b L η`, the clusters whose union has cover number at least `c`
weigh at most `η⁻ⁿ γ (1 − q)⁻¹ e^{−a c}` in all (their `log_hit_tail`). -/
theorem markedN_tail {N : Side} (X : ι → Support N) (B : ℕ) (ht : Tests R X) {a γ δ q η : ℝ} (ha : 0 ≤ a)
    (hη : 0 < η) {n : ℕ} (b : ι → ℝ) (L : Fin n → ι → ℝ) (h : Ready X B (domN b L η) a γ δ q) (k₀ : Fin n)
    (x : Site N) (hL : ∀ i, L k₀ i ≠ 0 → x ∈ X i) (c : ℝ) :
    SumBudget (fun z : Clusters ι =>
        if c ≤ (coverNumber B (unionOf X z.2) : ℝ) then ‖cTerm R b L z‖ else 0)
      ((η ^ n)⁻¹ * (γ * (1 - q)⁻¹) * Real.exp (-(a * c))) := by
  have hL0 := log_hit_tail R X B ht h ha 0 x
  simp only [pow_zero, mul_one, zero_le, true_and] at hL0
  have hS := budget_scale (show 0 ≤ (η ^ n)⁻¹ * Real.exp (-(a * c)) by positivity) hL0
  refine budget_loosen (budget_mono hS (fun z => ?_) fun z => ?_) (le_of_eq (by ring))
  · split_ifs
    · exact norm_nonneg _
    · exact le_rfl
  have hcl : 0 ≤ clusters R (domN b L η) z.2 := clusters_nonneg R (fun i => domN_nonneg b L hη.le i) z.2
  have hcur0 : 0 ≤ currency B a (unionOf X z.2) := (Real.exp_pos _).le
  have hpre : 0 ≤ (η ^ n)⁻¹ * Real.exp (-(a * c)) := by positivity
  have hrhs : 0 ≤ (η ^ n)⁻¹ * Real.exp (-(a * c)) * (if x ∈ unionOf X z.2 then
      clusters R (domN b L η) z.2 * currency B a (unionOf X z.2) else 0) := by
    by_cases hx : x ∈ unionOf X z.2
    · rw [if_pos hx]; exact mul_nonneg hpre (mul_nonneg hcl hcur0)
    · rw [if_neg hx, mul_zero]
  by_cases hc : c ≤ (coverNumber B (unionOf X z.2) : ℝ)
  · rw [if_pos hc]
    by_cases hz : ∀ j, L k₀ (z.2 j) = 0
    · rw [cTerm_eq_zero R b L z k₀ hz, norm_zero]; exact hrhs
    push Not at hz
    obtain ⟨j, hj⟩ := hz
    have hx : x ∈ unionOf X z.2 := Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hL _ hj⟩
    rw [if_pos hx]
    have h1 : ‖cTerm R b L z‖ ≤ (η ^ n)⁻¹ * clusters R (domN b L η) z.2 := by
      have := norm_cTerm_le R b L hη z
      rw [term_nonneg] at this
      have hdomN : (fun i => ‖domN b L η i‖) = domN b L η := by
        funext i; rw [Real.norm_eq_abs, abs_of_nonneg (domN_nonneg b L hη.le i)]
      rwa [hdomN] at this
    have hcur : Real.exp (a * c) ≤ currency B a (unionOf X z.2) := by
      unfold currency
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hc ha)
    have h2 : clusters R (domN b L η) z.2
        ≤ Real.exp (-(a * c)) * (clusters R (domN b L η) z.2 * currency B a (unionOf X z.2)) := by
      have he : Real.exp (-(a * c)) * Real.exp (a * c) = 1 := by rw [← Real.exp_add]; simp
      calc clusters R (domN b L η) z.2
          = Real.exp (-(a * c)) * (clusters R (domN b L η) z.2 * Real.exp (a * c)) := by
            rw [mul_comm (clusters _ _ _), ← mul_assoc, he, one_mul]
        _ ≤ _ := by gcongr
    calc ‖cTerm R b L z‖ ≤ (η ^ n)⁻¹ * clusters R (domN b L η) z.2 := h1
      _ ≤ (η ^ n)⁻¹ * (Real.exp (-(a * c)) * (clusters R (domN b L η) z.2 * currency B a (unionOf X z.2))) := by
        gcongr
      _ = (η ^ n)⁻¹ * Real.exp (-(a * c)) * (clusters R (domN b L η) z.2 * currency B a (unionOf X z.2)) := by
        ring
  · rw [if_neg hc]; exact hrhs

end Identity

end YangMills.MarkedLog
