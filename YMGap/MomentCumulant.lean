import YMGap.MarkedLogN

/-!
# The moment–cumulant formula for the marked gas (2026-11-22)

Tom, 2026-11-22: "Yes, build it" (the moment–cumulant formula, after the `n`-mark identity of `MarkedLogN`).

## What is here

* **Placements indexed by a finite set of marks.** For a set `S` of marks with weights `v m`, `placeS u v S` sums over
  the injective placements `e : S ↪ P` of `∏_{j unmarked} u j · ∏_m v m (e m)`. `placeS_empty`; **`placeS_insert`**
  (`↥(insert k S) ≃ Option ↥S`, then `optionEmbeddingEquiv`); **`hasDerivAt_placeS`** (along `u + t v k` the derivative
  adds the mark `k`); **`pow_mul_placeS_le`** (`η^{|S|} · placeS ≤ ∏ (u + η Σ_{m ∈ S} v m)`).
* **Moments and cumulants.** `Mo R b W S`: the moment, the sum over separated families of the placements of the marks
  `S` on distinct members (`Mo_empty`: their `total`). `Ka R b W S`: the cumulant, the sum over clusters of
  `cTermS` (`cTermS_empty`: their `term`, so `Ka ∅ = logSum = log total`). `hasDerivAt_Mo` (exact) and
  **`hasDerivAt_Ka`** (termwise, at a base of level `≤ |T|`): along `b + t W k`, `k ∉ S`, each gains the mark `k`.
  `cTermS_eq_zero`: a cluster missing a mark of `S` contributes nothing.
* The levels: `Good b₀ W T ε j b` (`‖b‖ ≤ ‖b₀‖ + j ε Σ_T ‖W‖`), `good_shift`, `good_dom`, `good_dom2`: one more
  derivative moves the base up one level, and every level up to `|T|` stays inside `Ready` at
  `‖b₀‖ + ((|T| + 1) ε + η) Σ_T ‖W‖`.
* **`moment_cumulant`** (by induction on `S`, `moment_cumulant_aux`): for `k₀ ∈ T`, `S ⊆ T ∖ {k₀}`,
  `Mo (insert k₀ S) = Σ_{U ⊆ S} Ka (insert k₀ (S ∖ U)) · Mo U`. The base is `d/dt log total = total′ / total`; each step
  differentiates the identity along the next mark (product rule) and regroups the subsets of `insert k S` by whether
  they contain `k` (`Finset.sum_powerset_insert`). Dividing by `Mo ∅ = total`: every readout `Mo T / total` is a sum of
  products of cumulants, each a sum over the clusters touching all its marks, with readouts of fewer marks; by
  induction, a polynomial in the cumulants of the subsets of `T`.

## What it does not do

The bridge from `Mo` to the part of their marked polymer sum `gasPoly` at a fixed field is not built, nor the
large-field regions (covered sums), nor `Ready` for their activities with insertions, nor the tail in physical
distance. `DescentLocal` and `ConditionalDecay` stay open; nothing here is a step on `WordLossContraction` by itself.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.MarkedLog

open Finset

section PlacementsS

variable {P : Type*} [Fintype P] [DecidableEq P] {K : Type*} [DecidableEq K]

/-- The positions taken by a placement of the marks `S`. -/
def rgS {S : Finset K} (e : S ↪ P) : Finset P := univ.map e

lemma mem_rgS {S : Finset K} (e : S ↪ P) (j : P) : j ∈ rgS e ↔ ∃ m, e m = j := by
  simp [rgS]

/-- **The placements of the marks `S`**: `Σ_{e : S ↪ P} ∏_{j ∉ range e} u j · ∏_{m ∈ S} v m (e m)`. -/
def placeS (u : P → ℝ) (v : K → P → ℝ) (S : Finset K) : ℝ :=
  ∑ e : S ↪ P, (∏ j, if j ∈ rgS e then 1 else u j) * ∏ m : S, v m (e m)

/-- With no marks, the placements give the product of the base values. -/
lemma placeS_empty (u : P → ℝ) (v : K → P → ℝ) : placeS u v ∅ = ∏ j, u j := by
  unfold placeS
  rw [Fintype.sum_unique]
  simp [rgS]

/-- The equivalence that adds the mark `k ∉ S`: a placement of `insert k S` is a placement of `S` and a free
position for `k`. -/
def insertEquiv {S : Finset K} {k : K} (h : k ∉ S) :
    ((insert k S : Finset K) ↪ P) ≃ Σ f : S ↪ P, ↥(Set.range f)ᶜ :=
  ((Finset.subtypeInsertEquivOption h).embeddingCongr (Equiv.refl P)).trans
    (Function.Embedding.optionEmbeddingEquiv S P)

lemma insertEquiv_fst {S : Finset K} {k : K} (h : k ∉ S) (e : (insert k S : Finset K) ↪ P) (m : S) :
    (insertEquiv h e).1 m = e ⟨m, Finset.mem_insert_of_mem m.2⟩ := by
  simp [insertEquiv, Equiv.embeddingCongr, Finset.subtypeInsertEquivOption]

lemma insertEquiv_snd {S : Finset K} {k : K} (h : k ∉ S) (e : (insert k S : Finset K) ↪ P) :
    ((insertEquiv h e).2 : P) = e ⟨k, Finset.mem_insert_self k S⟩ := by
  simp [insertEquiv, Equiv.embeddingCongr, Finset.subtypeInsertEquivOption]

/-- The product over the marks of `insert k S` splits off the mark `k`. -/
lemma prod_insert_marks {S : Finset K} {k : K} (h : k ∉ S) (F : K → ℝ) :
    ∏ m : (insert k S : Finset K), F m = F k * ∏ m : S, F m := by
  rw [Finset.prod_coe_sort (insert k S) F, Finset.prod_coe_sort S F, Finset.prod_insert h]

/-- The membership in the positions of a placement of `insert k S`. -/
lemma mem_rgS_insert {S : Finset K} {k : K} (h : k ∉ S) (e : (insert k S : Finset K) ↪ P) (j : P) :
    j ∈ rgS e ↔ j ∈ rgS (insertEquiv h e).1 ∨ j = (insertEquiv h e).2 := by
  simp only [mem_rgS, insertEquiv_fst, insertEquiv_snd]
  constructor
  · rintro ⟨⟨m, hm⟩, rfl⟩
    rcases Finset.mem_insert.mp hm with hmk | hmS
    · subst hmk; exact Or.inr rfl
    · exact Or.inl ⟨⟨m, hmS⟩, rfl⟩
  · rintro (⟨m, rfl⟩ | rfl)
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩

/-- **One more mark is a position not yet taken**, for marks indexed by a finite set. -/
lemma placeS_insert (u : P → ℝ) (v : K → P → ℝ) {S : Finset K} {k : K} (h : k ∉ S) :
    placeS u v (insert k S) = ∑ e : S ↪ P, (∏ m : S, v m (e m)) *
      ∑ j, if j ∈ rgS e then 0 else v k j * ∏ j', if j' ∈ rgS e ∨ j' = j then 1 else u j' := by
  unfold placeS
  rw [Fintype.sum_equiv (insertEquiv h) _
    (fun σ => (∏ j, if j ∈ rgS σ.1 ∨ j = σ.2.1 then 1 else u j) * (v k σ.2.1 * ∏ m : S, v m (σ.1 m)))
    (fun e => ?_)]
  · rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.mul_sum]
    rw [← Finset.sum_subtype (univ.filter fun j => j ∈ (Set.range e)ᶜ) (fun j => by simp)
      (fun j => (∏ j', if j' ∈ rgS e ∨ j' = j then 1 else u j') * (v k j * ∏ m : S, v m (e m)))]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hiff : (j ∈ (Set.range e)ᶜ) ↔ ¬ (j ∈ rgS e) := by simp [mem_rgS, Set.mem_range]
    by_cases hj : j ∈ rgS e
    · have : ¬ (j ∈ (Set.range e)ᶜ) := fun hh => (hiff.mp hh) hj
      simp only [this, if_false, hj, if_true, mul_zero]
    · have : j ∈ (Set.range e)ᶜ := hiff.mpr hj
      simp only [this, hj, if_false, if_true]
      ring
  · congr 1
    · refine Finset.prod_congr rfl fun j _ => ?_
      exact if_congr (mem_rgS_insert h e j) rfl rfl
    · set G : K → ℝ := fun x => if hx : x ∈ insert k S then v x (e ⟨x, hx⟩) else 1 with hG
      have key : ∏ m : (insert k S : Finset K), v m (e m) = ∏ m : (insert k S : Finset K), G m :=
        Finset.prod_congr rfl fun m _ => by rw [hG]; simp only [dif_pos m.2]
      rw [key, prod_insert_marks h G]
      congr 1
      · rw [hG]; simp only [dif_pos (Finset.mem_insert_self k S)]; rw [insertEquiv_snd]
      · refine Finset.prod_congr rfl fun m _ => ?_
        rw [hG]; simp only [dif_pos (Finset.mem_insert_of_mem m.2)]; rw [insertEquiv_fst]

lemma prod_erase_rgS {S : Finset K} (e : S ↪ P) (f : P → ℝ) (j : P) :
    ∏ j' ∈ univ.erase j, (if j' ∈ rgS e then 1 else f j') = ∏ j', if j' ∈ rgS e ∨ j' = j then 1 else f j' := by
  rw [← Finset.mul_prod_erase univ (fun j' => if j' ∈ rgS e ∨ j' = j then 1 else f j') (mem_univ j)]
  simp only [or_true, if_true, one_mul]
  refine Finset.prod_congr rfl fun j' hj' => ?_
  have : j' ≠ j := Finset.ne_of_mem_erase hj'
  simp [this]

/-- **Along `u + t v k` the placements of `S` gain the mark `k`** (`k ∉ S`). -/
theorem hasDerivAt_placeS (u : P → ℝ) (v : K → P → ℝ) {S : Finset K} {k : K} (h : k ∉ S) (t : ℝ) :
    HasDerivAt (fun t => placeS (fun j => u j + t * v k j) v S)
      (placeS (fun j => u j + t * v k j) v (insert k S)) t := by
  rw [placeS_insert _ v h]
  unfold placeS
  refine HasDerivAt.fun_sum fun e _ => ?_
  rw [mul_comm (∏ m : S, v m (e m))]
  refine HasDerivAt.mul_const ?_ _
  have hf : ∀ j ∈ (univ : Finset P), HasDerivAt (fun t => if j ∈ rgS e then 1 else u j + t * v k j)
      (if j ∈ rgS e then 0 else v k j) t := by
    intro j _
    split_ifs
    · exact hasDerivAt_const _ _
    · simpa using ((hasDerivAt_id t).mul_const (v k j)).const_add (u j)
  have hp := HasDerivAt.fun_finsetProd hf
  convert hp using 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_eq_mul, prod_erase_rgS]
  split_ifs with hj
  · simp
  · ring

lemma prod_ite_rgS_eq {S : Finset K} (e : S ↪ P) (u : P → ℝ) (j : P) :
    (∏ j', if j' ∈ rgS e ∨ j' = j then 1 else u j')
      = ∏ j' ∈ (univ.filter fun i => i ∉ rgS e).erase j, u j' := by
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul]
  refine Finset.prod_congr ?_ fun _ _ => rfl
  ext j'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, not_or]
  tauto

/-- **The bound on the placements of `S`**: for `u, v ≥ 0`, `η ≥ 0`,
`η^{|S|} · placeS u v S ≤ ∏_j (u j + η Σ_{m ∈ S} v m j)`. -/
theorem pow_mul_placeS_le (v : K → P → ℝ) (hv : ∀ m j, 0 ≤ v m j) {η : ℝ} (hη : 0 ≤ η) (S : Finset K) :
    ∀ u : P → ℝ, (∀ j, 0 ≤ u j) → η ^ S.card * placeS u v S ≤ ∏ j, (u j + η * ∑ m ∈ S, v m j) := by
  induction S using Finset.induction_on with
  | empty =>
    intro u _
    rw [placeS_empty]; simp
  | insert k S hk ih =>
    intro u hu
    rw [placeS_insert u v hk, Finset.card_insert_of_notMem hk]
    have hw : ∀ j, 0 ≤ v k j := hv k
    have hinner : ∀ e : S ↪ P, η * (∑ j, if j ∈ rgS e then 0 else
        v k j * ∏ j', if j' ∈ rgS e ∨ j' = j then 1 else u j')
        ≤ ∏ j, if j ∈ rgS e then 1 else u j + η * v k j := by
      intro e
      set T : Finset P := univ.filter fun j => j ∉ rgS e with hT
      have h1 := MarkedLog.eta_sum_erase_prod_le u (v k) hu hw hη T
      have hL : (∑ j, if j ∈ rgS e then 0 else v k j * ∏ j', if j' ∈ rgS e ∨ j' = j then 1 else u j')
          = ∑ j ∈ T, (∏ i ∈ T.erase j, u i) * v k j := by
        rw [hT, Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs with hj
        · rfl
        · rw [mul_comm, prod_ite_rgS_eq]
      have hR : (∏ j, if j ∈ rgS e then 1 else u j + η * v k j) = ∏ j ∈ T, (u j + η * v k j) := by
        rw [hT, Finset.prod_filter]
        refine Finset.prod_congr rfl fun j _ => ?_
        split_ifs <;> rfl
      rw [hL, hR]; exact h1
    have hstep : η ^ (S.card + 1) * (∑ e : S ↪ P, (∏ m : S, v m (e m)) *
        ∑ j, if j ∈ rgS e then 0 else v k j * ∏ j', if j' ∈ rgS e ∨ j' = j then 1 else u j')
        ≤ η ^ S.card * placeS (fun j => u j + η * v k j) v S := by
      unfold placeS
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun e _ => ?_
      have hpv : 0 ≤ ∏ m : S, v m (e m) := Finset.prod_nonneg fun m _ => hv m _
      calc η ^ (S.card + 1) * ((∏ m : S, v m (e m)) * ∑ j, if j ∈ rgS e then 0 else
              v k j * ∏ j', if j' ∈ rgS e ∨ j' = j then 1 else u j')
          = η ^ S.card * (∏ m : S, v m (e m)) * (η * ∑ j, if j ∈ rgS e then 0 else
              v k j * ∏ j', if j' ∈ rgS e ∨ j' = j then 1 else u j') := by ring
        _ ≤ η ^ S.card * (∏ m : S, v m (e m)) * ∏ j, if j ∈ rgS e then 1 else u j + η * v k j :=
            mul_le_mul_of_nonneg_left (hinner e) (mul_nonneg (pow_nonneg hη _) hpv)
        _ = η ^ S.card * ((∏ j, if j ∈ rgS e then 1 else u j + η * v k j) * ∏ m : S, v m (e m)) := by ring
    have hIH := ih (fun j => u j + η * v k j) fun j => add_nonneg (hu j) (mul_nonneg hη (hw j))
    refine hstep.trans (hIH.trans (le_of_eq (Finset.prod_congr rfl fun j _ => ?_)))
    rw [Finset.sum_insert hk]
    ring

/-- The placements are bounded by the placements of the absolute values. -/
lemma abs_placeS_le (u : P → ℝ) (v : K → P → ℝ) (S : Finset K) :
    |placeS u v S| ≤ placeS (fun j => |u j|) (fun m j => |v m j|) S := by
  unfold placeS
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => ?_)
  rw [abs_mul, Finset.abs_prod, Finset.abs_prod]
  refine le_of_eq ?_
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  split_ifs <;> simp

end PlacementsS

section MomentsCumulants

open YM.Push.AbsoluteSums YM.Push.AbsoluteSums.Gas YM.Push.AbsoluteSums.Trees YM.Push.AbsoluteSums.Ursell
open YM.RG YM.Lattice Filter
open scoped BigOperators Classical Topology

variable {ι : Type*} (R : ι → ι → Prop) {K : Type*} [DecidableEq K]

/-- The bound with the marks `S`: `‖b‖ + c Σ_{m ∈ S} ‖W m‖`. -/
def domS (b : ι → ℝ) (W : K → ι → ℝ) (S : Finset K) (c : ℝ) : ι → ℝ := fun i => ‖b i‖ + c * ∑ m ∈ S, ‖W m i‖

lemma domS_nonneg (b : ι → ℝ) (W : K → ι → ℝ) (S : Finset K) {c : ℝ} (hc : 0 ≤ c) (i : ι) :
    0 ≤ domS b W S c i :=
  add_nonneg (norm_nonneg _) (mul_nonneg hc (Finset.sum_nonneg fun _ _ => norm_nonneg _))

/-- **The cluster term with the marks `S`.** -/
def cTermS (b : ι → ℝ) (W : K → ι → ℝ) (S : Finset K) (z : Clusters ι) : ℝ :=
  coefficient R z.2 * placeS (fun j => b (z.2 j)) (fun m j => W m (z.2 j)) S / (z.1 + 1).factorial

/-- **The cumulant of the marks `S`**: the sum over clusters of the cluster terms with the marks `S`. -/
def Ka (b : ι → ℝ) (W : K → ι → ℝ) (S : Finset K) : ℝ := ∑' z, cTermS R b W S z

/-- **The moment of the marks `S`**: the sum over separated families of the placements of the marks on distinct
members of the family (the part of the marked total at `S`). -/
def Mo [Fintype ι] (b : ι → ℝ) (W : K → ι → ℝ) (S : Finset K) : ℝ :=
  ∑ F : Finset ι, if separated R F then placeS (fun j : F => b j) (fun m (j : F) => W m j) S else 0

lemma cTermS_empty (b : ι → ℝ) (W : K → ι → ℝ) (z : Clusters ι) : cTermS R b W ∅ z = term R b z := by
  unfold cTermS term; rw [placeS_empty]

lemma Mo_empty [Fintype ι] (b : ι → ℝ) (W : K → ι → ℝ) : Mo R b W ∅ = total R b := by
  unfold Mo total
  rw [tsum_fintype]
  refine Finset.sum_congr rfl fun F _ => ?_
  unfold value
  split_ifs
  · rw [placeS_empty, Finset.prod_coe_sort F b]
  · rfl

/-- **One more mark is one more derivative of the cluster term** (`k ∉ S`). -/
theorem hasDerivAt_cTermS (b : ι → ℝ) (W : K → ι → ℝ) {S : Finset K} {k : K} (h : k ∉ S) (z : Clusters ι)
    (t : ℝ) : HasDerivAt (fun t => cTermS R (wAt b (W k) t) W S z) (cTermS R (wAt b (W k) t) W (insert k S) z) t := by
  have hp := hasDerivAt_placeS (fun j => b (z.2 j)) (fun m j => W m (z.2 j)) h t
  have := (hp.const_mul (coefficient R z.2)).div_const ((z.1 + 1).factorial : ℝ)
  unfold cTermS wAt
  exact this

/-- **One more mark is one more derivative of the moment** (`k ∉ S`). -/
theorem hasDerivAt_Mo [Fintype ι] (b : ι → ℝ) (W : K → ι → ℝ) {S : Finset K} {k : K} (h : k ∉ S) (t : ℝ) :
    HasDerivAt (fun t => Mo R (wAt b (W k) t) W S) (Mo R (wAt b (W k) t) W (insert k S)) t := by
  unfold Mo
  refine HasDerivAt.fun_sum fun F _ => ?_
  split_ifs
  · have := hasDerivAt_placeS (fun j : F => b j) (fun m (j : F) => W m j) h t
    unfold wAt
    exact this
  · exact hasDerivAt_const _ _

lemma norm_cTermS_le (b : ι → ℝ) (W : K → ι → ℝ) (S : Finset K) {η : ℝ} (hη : 0 < η) (z : Clusters ι) :
    ‖cTermS R b W S z‖ ≤ (η ^ S.card)⁻¹ * ‖term R (domS b W S η) z‖ := by
  have hF : (0 : ℝ) < (z.1 + 1).factorial := by exact_mod_cast Nat.factorial_pos _
  have hE := abs_placeS_le (fun j => b (z.2 j)) (fun m j => W m (z.2 j)) S
  have hB := pow_mul_placeS_le (fun m j => |W m (z.2 j)|) (fun m j => abs_nonneg _) hη.le S
    (fun j => |b (z.2 j)|) (fun j => abs_nonneg _)
  have hdom : (∏ j, (|b (z.2 j)| + η * ∑ m ∈ S, |W m (z.2 j)|)) = ∏ j, domS b W S η (z.2 j) := by
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [domS, Real.norm_eq_abs]
  rw [hdom] at hB
  have hterm : ‖term R (domS b W S η) z‖
      = |coefficient R z.2| * (∏ j, domS b W S η (z.2 j)) / (z.1 + 1).factorial := by
    rw [term_nonneg]
    unfold clusters
    congr 2
    refine Finset.prod_congr rfl fun j _ => ?_
    dsimp only
    rw [Real.norm_eq_abs, abs_of_nonneg (domS_nonneg b W S hη.le _)]
  rw [hterm]
  unfold cTermS
  rw [norm_div, norm_mul, Real.norm_eq_abs (coefficient R z.2), Real.norm_eq_abs ((z.1 + 1).factorial : ℝ),
    abs_of_pos hF, Real.norm_eq_abs]
  have hηn : 0 < η ^ S.card := pow_pos hη _
  have h1 : |placeS (fun j => b (z.2 j)) (fun m j => W m (z.2 j)) S|
      ≤ (η ^ S.card)⁻¹ * ∏ j, domS b W S η (z.2 j) := by
    refine hE.trans ?_
    rw [le_inv_mul_iff₀ hηn]
    exact hB
  calc |coefficient R z.2| * |placeS (fun j => b (z.2 j)) (fun m j => W m (z.2 j)) S| / (z.1 + 1).factorial
      ≤ |coefficient R z.2| * ((η ^ S.card)⁻¹ * ∏ j, domS b W S η (z.2 j)) / (z.1 + 1).factorial :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)) hF.le
    _ = (η ^ S.card)⁻¹ * (|coefficient R z.2| * (∏ j, domS b W S η (z.2 j)) / (z.1 + 1).factorial) := by ring

/-- **A cluster that misses a mark of `S` contributes nothing.** -/
theorem cTermS_eq_zero (b : ι → ℝ) (W : K → ι → ℝ) {S : Finset K} (z : Clusters ι) {k : K} (hk : k ∈ S)
    (hz : ∀ j, W k (z.2 j) = 0) : cTermS R b W S z = 0 := by
  unfold cTermS placeS
  rw [Finset.sum_eq_zero, mul_zero, zero_div]
  intro e _
  exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ (⟨k, hk⟩ : S)) (hz (e ⟨k, hk⟩)))

/-! ### The levels of the induction -/

section Levels

variable {N : Side} (X : ι → Support N) (B : ℕ) {a γ δ q ε η : ℝ} (b₀ : ι → ℝ) (W : K → ι → ℝ) (T : Finset K)

/-- A base at level `j`: `‖b‖ ≤ ‖b₀‖ + j ε Σ_{m ∈ T} ‖W m‖`. -/
def Good (ε : ℝ) (j : ℕ) (b : ι → ℝ) : Prop := ∀ i, ‖b i‖ ≤ ‖b₀ i‖ + j * ε * ∑ m ∈ T, ‖W m i‖

lemma good_zero : Good b₀ W T ε 0 b₀ := fun i => by simp

lemma good_shift {ε : ℝ} (hε : 0 ≤ ε) {j : ℕ} {b : ι → ℝ} (hb : Good b₀ W T ε j b) {k : K} (hk : k ∈ T) {t : ℝ}
    (ht : |t| ≤ ε) : Good b₀ W T ε (j + 1) (wAt b (W k) t) := by
  intro i
  have h1 := norm_wAt_le b (W k) ht i
  simp only [dom] at h1
  have h2 : ‖W k i‖ ≤ ∑ m ∈ T, ‖W m i‖ :=
    Finset.single_le_sum (f := fun m => ‖W m i‖) (fun _ _ => norm_nonneg _) hk
  have h3 := hb i
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left h2 hε]

lemma good_dom {ε η : ℝ} (hε : 0 ≤ ε) (hη : 0 ≤ η) {j : ℕ} {b : ι → ℝ} (hb : Good b₀ W T ε j b) {n : ℕ}
    (hj : j ≤ n) {S : Finset K} (hS : S ⊆ T) {c : ℝ} (hc : c ≤ ε + η) (i : ι) :
    domS b W S c i ≤ domS b₀ W T ((n + 1) * ε + η) i := by
  have hsum : ∑ m ∈ S, ‖W m i‖ ≤ ∑ m ∈ T, ‖W m i‖ :=
    Finset.sum_le_sum_of_subset_of_nonneg hS fun _ _ _ => norm_nonneg _
  have hT0 : 0 ≤ ∑ m ∈ T, ‖W m i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hjn : (j : ℝ) ≤ n := by exact_mod_cast hj
  have h3 := hb i
  simp only [domS]
  have e1 : c * ∑ m ∈ S, ‖W m i‖ ≤ (ε + η) * ∑ m ∈ T, ‖W m i‖ :=
    mul_le_mul hc hsum (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by linarith)
  have e2 : (j : ℝ) * ε * ∑ m ∈ T, ‖W m i‖ ≤ n * ε * ∑ m ∈ T, ‖W m i‖ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hjn hε) hT0
  nlinarith

/-- At level `j ≤ n + 1` with margin `c ≤ η` the bound still holds. -/
lemma good_dom2 {ε η : ℝ} (hε : 0 ≤ ε) (hη : 0 ≤ η) {j : ℕ} {b : ι → ℝ} (hb : Good b₀ W T ε j b) {n : ℕ}
    (hj : j ≤ n + 1) {S : Finset K} (hS : S ⊆ T) {c : ℝ} (hc : c ≤ η) (i : ι) :
    domS b W S c i ≤ domS b₀ W T ((n + 1) * ε + η) i := by
  have hsum : ∑ m ∈ S, ‖W m i‖ ≤ ∑ m ∈ T, ‖W m i‖ :=
    Finset.sum_le_sum_of_subset_of_nonneg hS fun _ _ _ => norm_nonneg _
  have hT0 : 0 ≤ ∑ m ∈ T, ‖W m i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hjn : (j : ℝ) ≤ n + 1 := by exact_mod_cast hj
  have h3 := hb i
  simp only [domS]
  have e1 : c * ∑ m ∈ S, ‖W m i‖ ≤ η * ∑ m ∈ T, ‖W m i‖ :=
    mul_le_mul hc hsum (Finset.sum_nonneg fun _ _ => norm_nonneg _) hη
  have e2 : (j : ℝ) * ε * ∑ m ∈ T, ‖W m i‖ ≤ (n + 1) * ε * ∑ m ∈ T, ‖W m i‖ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hjn hε) hT0
  nlinarith

end Levels

/-- **The derivative of the cumulant along a new mark**: at a base of level `j ≤ n`, with `Ready` at
`domS b₀ W T ((n+1) ε + η)`, for `k ∈ T`, `k ∉ S`, `insert k S ⊆ T`, the cumulant of `S` along `b + t W k` has
derivative the cumulant of `insert k S` at `0`. -/
theorem hasDerivAt_Ka {N : Side} (X : ι → Support N) (B : ℕ) (ht : Tests R X) (hX : ∀ i, (X i).Nonempty)
    {a γ δ q ε η : ℝ} (ha : 0 ≤ a) (hε : 0 < ε) (hη : 0 < η) (b₀ : ι → ℝ) (W : K → ι → ℝ) (T : Finset K) {n : ℕ}
    (hR : Ready X B (domS b₀ W T ((n + 1) * ε + η)) a γ δ q) {j : ℕ} (hj : j ≤ n) {b : ι → ℝ}
    (hb : Good b₀ W T ε j b) {S : Finset K} {k : K} (hkS : k ∉ S) (hsub : insert k S ⊆ T) :
    HasDerivAt (fun t => Ka R (wAt b (W k) t) W S) (Ka R b W (insert k S)) 0 := by
  have hkT : k ∈ T := hsub (Finset.mem_insert_self k S)
  have hST : S ⊆ T := fun m hm => hsub (Finset.mem_insert_of_mem hm)
  have hD0 : 0 ≤ (n + 1) * ε + η := by positivity
  set D := domS b₀ W T ((n + 1) * ε + η) with hD
  have hDN : (fun i => ‖D i‖) = D := by
    funext i; rw [Real.norm_eq_abs, abs_of_nonneg (domS_nonneg b₀ W T hD0 i)]
  have hRd : Ready X B (fun i => ‖D i‖) a γ δ q := by rw [hDN]; exact hR
  have hsum := (absolute R D X B ht hX ha hRd).2.1
  have hU : Summable fun z => (η ^ (insert k S).card)⁻¹ * ‖term R D z‖ := hsum.mul_left _
  have hbound : ∀ z t, t ∈ Set.Ioo (-ε) ε →
      ‖cTermS R (wAt b (W k) t) W (insert k S) z‖ ≤ (η ^ (insert k S).card)⁻¹ * ‖term R D z‖ := by
    intro z t htt
    have htε : |t| ≤ ε := abs_le.mpr ⟨htt.1.le, htt.2.le⟩
    refine (norm_cTermS_le R (wAt b (W k) t) W (insert k S) hη z).trans ?_
    refine mul_le_mul_of_nonneg_left (norm_term_mono R (fun i => domS_nonneg _ _ _ hη.le i)
      (fun i => ?_) z) (inv_nonneg.mpr (pow_nonneg hη.le _))
    have hb' := good_shift b₀ W T hε.le hb hkT htε
    exact good_dom2 b₀ W T hε.le hη.le hb' (show j + 1 ≤ n + 1 by omega) hsub le_rfl i
  have hS0 : Summable fun z => cTermS R (wAt b (W k) 0) W S z := by
    refine Summable.of_norm_bounded (hsum.mul_left (η ^ S.card)⁻¹) fun z => ?_
    refine (norm_cTermS_le R (wAt b (W k) 0) W S hη z).trans ?_
    refine mul_le_mul_of_nonneg_left (norm_term_mono R (fun i => domS_nonneg _ _ _ hη.le i) (fun i => ?_) z)
      (inv_nonneg.mpr (pow_nonneg hη.le _))
    rw [wAt_zero]
    exact good_dom b₀ W T hε.le hη.le hb hj hST (by linarith) i
  have hmem : (0 : ℝ) ∈ Set.Ioo (-ε) ε := ⟨by linarith, hε⟩
  have hDer := hasDerivAt_tsum_of_isPreconnected hU isOpen_Ioo isPreconnected_Ioo
    (g := fun z t => cTermS R (wAt b (W k) t) W S z) (g' := fun z t => cTermS R (wAt b (W k) t) W (insert k S) z)
    (fun z t _ => hasDerivAt_cTermS R b W hkS z t) (fun z t ht => hbound z t ht) hmem hS0 hmem
  simp only [wAt_zero] at hDer
  exact hDer

/-- **The moment–cumulant recursion, at every level.** With `Ready` at `domS b₀ W T ((|T| + 1) ε + η)`, `k₀ ∈ T`,
for `S ⊆ T ∖ {k₀}` and every base `b` of level `j` with `j + |S| + 1 ≤ |T|`:
`Mo (insert k₀ S) b = Σ_{U ⊆ S} Ka (insert k₀ (S ∖ U)) b · Mo U b`. -/
theorem moment_cumulant_aux [Fintype ι] (hr : Hard R) {N : Side} (X : ι → Support N) (B : ℕ) (ht : Tests R X)
    {a γ δ q ε η : ℝ} (ha : 0 ≤ a) (hε : 0 < ε) (hη : 0 < η) (b₀ : ι → ℝ) (W : K → ι → ℝ) (T : Finset K)
    (hR : Ready X B (domS b₀ W T ((T.card + 1) * ε + η)) a γ δ q) {k₀ : K} (hk₀ : k₀ ∈ T) :
    ∀ S : Finset K, S ⊆ T.erase k₀ → ∀ (j : ℕ) (b : ι → ℝ), Good b₀ W T ε j b → j + S.card + 1 ≤ T.card →
      Mo R b W (insert k₀ S) = ∑ U ∈ S.powerset, Ka R b W (insert k₀ (S \ U)) * Mo R b W U := by
  have hX : ∀ i, (X i).Nonempty := fun i => by
    obtain ⟨x, hx, -⟩ := ht i i (hr.diag i); exact ⟨x, hx⟩
  -- at a base of level `≤ |T|` their identity holds and the total is positive
  have hready : ∀ (j : ℕ) (b : ι → ℝ), Good b₀ W T ε j b → j ≤ T.card →
      Ready X B (fun i => ‖b i‖) a γ δ q := by
    intro j b hb hj
    refine ready_mono hR (fun i => norm_nonneg _) fun i => ?_
    have := good_dom b₀ W T hε.le hη.le hb hj (Finset.empty_subset T) (c := 0) (by linarith) i
    simpa [domS] using this
  have hKa0 : ∀ b : ι → ℝ, Ka R b W ∅ = logSum R b := fun b => by
    unfold Ka logSum; exact tsum_congr fun z => cTermS_empty R b W z
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _ j b hb hjn
    simp only [Finset.card_empty, add_zero] at hjn
    rw [Finset.powerset_empty, Finset.sum_singleton, Finset.sdiff_empty]
    have hp := price_log R b hr X B ht ha (hready j b hb (by omega))
    have hZpos : 0 < Mo R b W ∅ := by rw [Mo_empty]; exact hp.2.2.2.1
    have hlog : ∀ t, |t| ≤ ε → Ka R (wAt b (W k₀) t) W ∅ = Real.log (Mo R (wAt b (W k₀) t) W ∅) := by
      intro t htt
      have hb' := good_shift b₀ W T hε.le hb hk₀ htt
      have hp' := price_log R _ hr X B ht ha (hready (j + 1) _ hb' (by omega))
      rw [Mo_empty, hp'.2.2.2.2, hKa0]
    have hK := hasDerivAt_Ka R X B ht hX ha hε hη b₀ W T hR (show j ≤ T.card by omega) hb
      (Finset.notMem_empty k₀) (by intro m hm; rw [Finset.mem_insert] at hm; rcases hm with rfl | hm
                                   · exact hk₀
                                   · exact absurd hm (Finset.notMem_empty m))
    have hM := hasDerivAt_Mo R b W (Finset.notMem_empty k₀) 0
    have hL : HasDerivAt (fun t => Real.log (Mo R (wAt b (W k₀) t) W ∅)) (Mo R b W (insert k₀ ∅) / Mo R b W ∅) 0 := by
      have := hM.log (by rw [wAt_zero]; exact hZpos.ne')
      simpa [wAt_zero] using this
    have hev : (fun t => Ka R (wAt b (W k₀) t) W ∅) =ᶠ[𝓝 0]
        fun t => Real.log (Mo R (wAt b (W k₀) t) W ∅) := by
      filter_upwards [Icc_mem_nhds (show -ε < 0 by linarith) hε] with t ht
      exact hlog t (abs_le.mpr ⟨ht.1, ht.2⟩)
    have hEq := hK.unique (hL.congr_of_eventuallyEq hev)
    rw [hEq]
    field_simp
  | insert k S hk ih =>
    intro hsub j b hb hjn
    have hkmem := Finset.mem_erase.mp (hsub (Finset.mem_insert_self k S))
    have hkT : k ∈ T := hkmem.2
    have hkk₀ : k ≠ k₀ := hkmem.1
    have hS : S ⊆ T.erase k₀ := fun m hm => hsub (Finset.mem_insert_of_mem hm)
    have hST : S ⊆ T := hS.trans (Finset.erase_subset _ _)
    rw [Finset.card_insert_of_notMem hk] at hjn
    -- the recursion at the shifted bases, from the induction
    have hIH : ∀ t, |t| ≤ ε → Mo R (wAt b (W k) t) W (insert k₀ S)
        = ∑ U ∈ S.powerset, Ka R (wAt b (W k) t) W (insert k₀ (S \ U)) * Mo R (wAt b (W k) t) W U :=
      fun t htt => ih hS (j + 1) _ (good_shift b₀ W T hε.le hb hkT htt) (by omega)
    have hknot : k ∉ insert k₀ S := by
      rw [Finset.mem_insert, not_or]; exact ⟨hkk₀, hk⟩
    have hLHS := hasDerivAt_Mo R b W hknot 0
    rw [wAt_zero] at hLHS
    have hRHS : HasDerivAt (fun t => ∑ U ∈ S.powerset,
          Ka R (wAt b (W k) t) W (insert k₀ (S \ U)) * Mo R (wAt b (W k) t) W U)
        (∑ U ∈ S.powerset, (Ka R b W (insert k (insert k₀ (S \ U))) * Mo R b W U
          + Ka R b W (insert k₀ (S \ U)) * Mo R b W (insert k U))) 0 := by
      refine HasDerivAt.fun_sum fun U hU => ?_
      have hUS : U ⊆ S := Finset.mem_powerset.mp hU
      have hkU : k ∉ U := fun h => hk (hUS h)
      have hkS' : k ∉ insert k₀ (S \ U) := by
        rw [Finset.mem_insert, not_or, Finset.mem_sdiff, not_and_or]; exact ⟨hkk₀, Or.inl hk⟩
      have hsub' : insert k (insert k₀ (S \ U)) ⊆ T := by
        intro m hm
        rcases Finset.mem_insert.mp hm with rfl | hm
        · exact hkT
        rcases Finset.mem_insert.mp hm with rfl | hm
        · exact hk₀
        · exact hST (Finset.mem_sdiff.mp hm).1
      have h1 := hasDerivAt_Ka R X B ht hX ha hε hη b₀ W T hR (show j ≤ T.card by omega) hb hkS' hsub'
      have h2 := hasDerivAt_Mo R b W hkU 0
      have h12 := h1.mul h2
      simp only [wAt_zero] at h12
      exact h12
    have hev : (fun t => Mo R (wAt b (W k) t) W (insert k₀ S)) =ᶠ[𝓝 0]
        fun t => ∑ U ∈ S.powerset, Ka R (wAt b (W k) t) W (insert k₀ (S \ U)) * Mo R (wAt b (W k) t) W U := by
      filter_upwards [Icc_mem_nhds (show -ε < 0 by linarith) hε] with t ht
      exact hIH t (abs_le.mpr ⟨ht.1, ht.2⟩)
    have hEq := hLHS.unique (hRHS.congr_of_eventuallyEq hev)
    rw [show insert k₀ (insert k S) = insert k (insert k₀ S) from Finset.insert_comm _ _ _, hEq,
      Finset.sum_powerset_insert hk, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun U hU => ?_
    have hUS : U ⊆ S := Finset.mem_powerset.mp hU
    have hkU : k ∉ U := fun h => hk (hUS h)
    rw [Finset.insert_sdiff_of_notMem _ hkU, Finset.insert_comm k₀ k, Finset.insert_sdiff_insert,
      Finset.sdiff_insert_of_notMem hk]

/-- **The moment–cumulant formula for the marked gas.** For a hard-core gas on a finite alphabet, marks `T` with
weights `W`, a base `b`, and their criterion `Ready` at `‖b‖ + ((|T| + 1) ε + η) Σ_{m ∈ T} ‖W m‖`: for `k₀ ∈ T` and
`S ⊆ T ∖ {k₀}`, the moment of `insert k₀ S` is `Σ_{U ⊆ S} Ka (insert k₀ (S ∖ U)) · Mo U`. Dividing by the total
`Mo ∅`: each readout is a sum of products of cumulants (sums over clusters touching all their marks) with readouts
of fewer marks. -/
theorem moment_cumulant [Fintype ι] (hr : Hard R) {N : Side} (X : ι → Support N) (B : ℕ) (ht : Tests R X)
    {a γ δ q ε η : ℝ} (ha : 0 ≤ a) (hε : 0 < ε) (hη : 0 < η) (b : ι → ℝ) (W : K → ι → ℝ) (T : Finset K)
    (hR : Ready X B (domS b W T ((T.card + 1) * ε + η)) a γ δ q) {k₀ : K} (hk₀ : k₀ ∈ T) {S : Finset K}
    (hS : S ⊆ T.erase k₀) :
    Mo R b W (insert k₀ S) = ∑ U ∈ S.powerset, Ka R b W (insert k₀ (S \ U)) * Mo R b W U := by
  have hcard : S.card + 1 ≤ T.card := by
    have h1 := Finset.card_le_card hS
    rw [Finset.card_erase_of_mem hk₀] at h1
    have : 0 < T.card := Finset.card_pos.mpr ⟨k₀, hk₀⟩
    omega
  exact moment_cumulant_aux R hr X B ht ha hε hη b W T hR hk₀ S hS 0 b (good_zero b W T) (by omega)

end MomentsCumulants

end YangMills.MarkedLog
