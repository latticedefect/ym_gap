import YMGap.ClosedGas
import YM.Push.ABSOLUTE_SUMS.Log
import YM.Corona.Fill

/-!
# The closed-field gas is ready for their cluster expansion (2026-11-19)

## Where this comes from

Step 2 of the dual `ℤ/2` start (Tom: "prove both"; plan `scratch_dualstart/PLAN.md`). `ClosedGas.closedSum_eq_gas`
writes `closedSum n y` as the hard-core gas of connected closed polymers. Their cluster expansion
(`YM.Push.AbsoluteSums.Gas.finite_log`) needs supports on which conflicts meet (`Ursell.Tests`) and the hit condition
`Trees.Ready` with cover radius `0`.

## What is here

* `natAbs_valMinAbs_le_one`, `pdist_le_one`, **`sep_adj`**: adjacent faces have base sites at separation at most one.
* `polySupp γ`: the radius-one halo of the base sites of `γ`. **`tests`**: conflicting polymers have meeting supports.
* **`coverNumber_le`**: `coverNumber 0 (polySupp γ) ≤ |polySupp γ| ≤ 81 |γ|` (the halo of a connected set of base
  sites is linked by steps of separation one).
* **`hit`**: per site, `∑_{γ : x ∈ polySupp γ} y^{|γ|} e^{c · coverNumber 0 (polySupp γ)} ≤ 972 · t`,
  `t = y e^{81c}`, when `486² t ≤ 1/2` (`Z2Animals.card_conn_le`).
* **`ready`**, **`log_closedSum`**: under `486² · y e^{81(a+1)} ≤ 1/2`, `Trees.Ready` holds with `B = 0`, `δ = 1`, and
  `log closedSum n y = Gas.logSum Clash (y^{|·|})`.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.ClosedGas

open YM YM.Lattice YM.Lattice.Corona Finset Matrix YangMills.Z2Poisson YangMills.Z2Torus YM.Push.AbsoluteSums
  Classical

variable (n : Side)

/-! ## Separation of adjacent faces -/

lemma natAbs_valMinAbs_le_one {m : ℕ} [NeZero m] (a : ZMod m) (ha : a = 0 ∨ a = 1 ∨ a = -1) :
    (a.valMinAbs).natAbs ≤ 1 := by
  have h1 : ((1 : ZMod m).valMinAbs).natAbs ≤ 1 := by
    rw [ZMod.valMinAbs_natAbs_eq_min]
    have : (1 : ZMod m).val ≤ 1 := by
      rcases Nat.lt_or_ge m 2 with h | h
      · have : m = 1 := by have := NeZero.pos m; omega
        subst this; exact (ZMod.val_lt (1 : ZMod 1)).le.trans (by norm_num)
      · haveI : Fact (1 < m) := ⟨h⟩; rw [ZMod.val_one]
    omega
  rcases ha with rfl | rfl | rfl
  · simp
  · exact h1
  · rw [ZMod.natAbs_valMinAbs_neg]; exact h1

lemma pdist_le_one (v : Site n) (hv : ∀ i, v i = 0 ∨ v i = 1 ∨ v i = -1) : pdist v ≤ 1 :=
  Finset.sup_le fun i _ => natAbs_valMinAbs_le_one (v i) (hv i)

lemma offs_vals (o : Axis → Fin 3) (i : Axis) :
    -(offs n o i) = 0 ∨ -(offs n o i) = 1 ∨ -(offs n o i) = -1 := by
  simp only [offs]
  have : (o i : ℕ) = 0 ∨ (o i : ℕ) = 1 ∨ (o i : ℕ) = 2 := by omega
  rcases this with h | h | h <;> rw [h] <;> simp
  · right; right; ring

/-- **Adjacent faces have base sites at separation at most one.** -/
lemma sep_adj {p p' : Face (Per n)} (h : Adj n p p') : separation p.1 p'.1 ≤ 1 := by
  obtain ⟨i, rfl⟩ := adj_nb n p p' h
  show pdist (p.1 - (p.1 + offs n i.1)) ≤ 1
  rw [sub_add_cancel_left]
  exact pdist_le_one n _ (offs_vals n i.1)

/-! ## Supports -/

/-- The base sites of a polymer. -/
def bases (γ : Poly n) : Support n := γ.1.image Prod.fst

/-- **The support of a polymer**: the radius-one halo of its base sites. -/
def polySupp (γ : Poly n) : Support n := halo 1 (bases n γ)

lemma base_mem {γ : Poly n} {p : Face (Per n)} (hp : p ∈ γ.1) : p.1 ∈ polySupp n γ :=
  halo_subset 1 _ (mem_image_of_mem _ hp)

/-- **Conflicting polymers have meeting supports.** -/
theorem tests : Ursell.Tests (Clash n) (polySupp n) := by
  rintro γ γ' ⟨p, hp, p', hp', h | h⟩
  · subst h; exact ⟨p.1, base_mem n hp, base_mem n hp'⟩
  · refine ⟨p.1, base_mem n hp, halo_spec.mpr ⟨p'.1, mem_image_of_mem _ hp', ?_⟩⟩
    rw [separation_comm]; exact sep_adj n h

lemma supp_nonempty (γ : Poly n) : (polySupp n γ).Nonempty := by
  obtain ⟨p, hp⟩ := γ.2.1; exact ⟨p.1, base_mem n hp⟩

/-! ## The cover number -/

lemma sep_zero {x y : Site n} (h : separation x y ≤ 0) : x = y := by
  have h0 : pdist (x - y) = 0 := Nat.le_zero.mp h
  have : x - y = 0 := by
    funext i
    have hi := component_le (x - y) i
    rw [h0] at hi
    have : (lift (x - y) i) = 0 := Int.natAbs_eq_zero.mp (Nat.le_zero.mp hi)
    have e := congrFun (wrap_lift (x - y)) i
    rw [← e]; simp [wrap, this]
  exact sub_eq_zero.mp this

lemma halo_zero (X : Support n) : halo 0 X = X := by
  ext y; rw [halo_spec]
  constructor
  · rintro ⟨x, hx, h⟩; exact (sep_zero n h) ▸ hx
  · intro hy; exact ⟨y, hy, by simp⟩

/-- The support of a polymer is linked by steps of separation one. -/
lemma linked (γ : Poly n) : ∀ x ∈ polySupp n γ, ∀ x' ∈ polySupp n γ, Relation.ReflTransGen
    (fun u v : Site n => u ∈ polySupp n γ ∧ v ∈ polySupp n γ ∧ separation u v ≤ 1) x x' := by
  -- base sites are linked through the adjacency of faces
  have hb : ∀ p ∈ γ.1, ∀ p' ∈ γ.1, Relation.ReflTransGen
      (fun u v : Site n => u ∈ polySupp n γ ∧ v ∈ polySupp n γ ∧ separation u v ≤ 1) p.1 p'.1 := by
    intro p hp p' hp'
    have hc := γ.2.2.1 p hp p' hp'
    induction hc with
    | refl => exact Relation.ReflTransGen.refl
    | @tail a b _ hab ih =>
      exact (ih hab.2.1).tail ⟨base_mem n hab.2.1, base_mem n hab.2.2, sep_adj n hab.1⟩
  have hx : ∀ x ∈ polySupp n γ, ∃ p ∈ γ.1, separation p.1 x ≤ 1 := by
    intro x hx
    obtain ⟨b, hb', hs⟩ := halo_spec.mp hx
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hb'
    exact ⟨p, hp, hs⟩
  intro x hxm x' hx'm
  obtain ⟨p, hp, hs⟩ := hx x hxm
  obtain ⟨p', hp', hs'⟩ := hx x' hx'm
  have h1 : Relation.ReflTransGen (fun u v : Site n => u ∈ polySupp n γ ∧ v ∈ polySupp n γ ∧ separation u v ≤ 1)
      x p.1 := Relation.ReflTransGen.single ⟨hxm, base_mem n hp, by rw [separation_comm]; exact hs⟩
  have h2 : Relation.ReflTransGen (fun u v : Site n => u ∈ polySupp n γ ∧ v ∈ polySupp n γ ∧ separation u v ≤ 1)
      p'.1 x' := Relation.ReflTransGen.single ⟨base_mem n hp', hx'm, hs'⟩
  exact (h1.trans (hb p hp p' hp')).trans h2

/-- **The cover number of a support is at most its size, at most `81 |γ|`.** -/
theorem coverNumber_le (γ : Poly n) : coverNumber 0 (polySupp n γ) ≤ 81 * γ.1.card := by
  have hcov : covers 0 (polySupp n γ) (polySupp n γ) := by
    refine ⟨by rw [halo_zero], ?_⟩
    rw [halo_zero]
    exact linked n γ
  have h1 : coverNumber 0 (polySupp n γ) ≤ (polySupp n γ).card := Nat.find_min' _ ⟨_, hcov, rfl⟩
  have h2 : (polySupp n γ).card ≤ (bases n γ).card * 81 := by
    have := halo_size (bases n γ) 1; simpa [polySupp] using this
  have h3 : (bases n γ).card ≤ γ.1.card := card_image_le
  nlinarith

/-! ## The hit condition -/

/-- The polymers through a face weigh at most `2t` when `486² t ≤ 1/2`. -/
lemma rooted_le (p₀ : Face (Per n)) {t : ℝ} (ht : 0 ≤ t) (hCt : (486 : ℝ) ^ 2 * t ≤ 1 / 2) :
    ∑ γ ∈ univ.filter (fun γ : Poly n => p₀ ∈ γ.1), t ^ γ.1.card ≤ 2 * t := by
  set x : ℝ := 486 ^ 2 * t with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x < 1 := by linarith
  set F : Finset (Finset (Face (Per n))) := (univ.filter (fun γ : Poly n => p₀ ∈ γ.1)).image (·.1) with hF
  have hinj : ∀ a ∈ univ.filter (fun γ : Poly n => p₀ ∈ γ.1), ∀ b ∈ univ.filter (fun γ : Poly n => p₀ ∈ γ.1),
      a.1 = b.1 → a = b := fun a _ b _ h => Subtype.ext h
  rw [← sum_image (f := fun γ : Finset (Face (Per n)) => t ^ γ.card) hinj]
  set N := Fintype.card (Face (Per n)) with hN
  have hmaps : ∀ γ ∈ F, γ.card ∈ Ico 1 (N + 1) := by
    intro γ hγ
    obtain ⟨γ', hγ', rfl⟩ := mem_image.mp hγ
    exact mem_Ico.mpr ⟨card_pos.mpr ⟨p₀, (mem_filter.mp hγ').2⟩, Nat.lt_succ_of_le (card_le_univ _)⟩
  rw [← sum_fiberwise_of_maps_to hmaps]
  have hk : ∀ k ∈ Ico 1 (N + 1), ∑ γ ∈ F.filter (fun γ => γ.card = k), t ^ γ.card ≤ t * x ^ (k - 1) := by
    intro k hk1
    rw [sum_congr rfl fun γ hγ => by rw [(mem_filter.mp hγ).2], sum_const, nsmul_eq_mul]
    have hcnt := YangMills.Animals.card_conn_le (Adj n) (nb n) (adj_symm n) (adj_nb n) p₀ F
      (fun γ hγ => by
        obtain ⟨γ', hγ', rfl⟩ := mem_image.mp hγ
        exact ⟨γ'.2.2.1, (mem_filter.mp hγ').2⟩) k
    rw [card_cand] at hcnt
    have hk1' : 1 ≤ k := (mem_Ico.mp hk1).1
    have hc' : ((F.filter fun γ => γ.card = k).card : ℝ) ≤ 486 ^ (2 * (k - 1)) := by exact_mod_cast hcnt
    calc ((F.filter fun γ => γ.card = k).card : ℝ) * t ^ k ≤ 486 ^ (2 * (k - 1)) * t ^ k :=
          mul_le_mul_of_nonneg_right hc' (by positivity)
      _ = t * x ^ (k - 1) := by
          rw [hx, mul_pow, ← pow_mul, show k = (k - 1) + 1 by omega, pow_succ]
          simp only [Nat.add_sub_cancel]; ring
  calc ∑ k ∈ Ico 1 (N + 1), ∑ γ ∈ F.filter (fun γ => γ.card = k), t ^ γ.card
      ≤ ∑ k ∈ Ico 1 (N + 1), t * x ^ (k - 1) := sum_le_sum hk
    _ = t * ∑ k ∈ range N, x ^ k := by
        rw [mul_sum, sum_Ico_eq_sum_range]; simp
    _ ≤ t * (1 / (1 - x)) := by
        refine mul_le_mul_of_nonneg_left ?_ ht
        have := geom_sum_Ico_le_of_lt_one (m := 0) (n := N) hx0 hx1
        rw [← range_eq_Ico, pow_zero] at this
        exact this
    _ ≤ 2 * t := by
        rw [mul_comm]; apply mul_le_mul_of_nonneg_right _ ht
        rw [div_le_iff₀ (by linarith)]; linarith

/-- The faces based within separation one of a site. -/
def nearFaces (x : Site n) : Finset (Face (Per n)) := univ.filter fun p => separation p.1 x ≤ 1

lemma card_nearFaces (x : Site n) : (nearFaces n x).card ≤ 486 := by
  have h1 : nearFaces n x ⊆ (YM.Push.AbsoluteSums.Animals.neighbors 1 x) ×ˢ (univ : Finset PlaqAxes) := by
    intro p hp
    refine mem_product.mpr ⟨?_, mem_univ _⟩
    rw [YM.Push.AbsoluteSums.Animals.neighbors_mem, separation_comm]
    exact (mem_filter.mp hp).2
  have h2 := card_le_card h1
  rw [card_product, card_univ, card_plaqAxes] at h2
  have h3 := YM.Push.AbsoluteSums.Animals.neighbors_card 1 x
  simp only [YM.Push.AbsoluteSums.Animals.ballCost] at h3
  omega

/-- **The hit condition**: per site, the polymers whose support holds it, weighed with the cover penalty. -/
theorem hit {y c : ℝ} (hy : 0 ≤ y) (hc : 0 ≤ c) (hCt : (486 : ℝ) ^ 2 * (y * Real.exp (81 * c)) ≤ 1 / 2) :
    Ac.Hit (polySupp n) 0 (fun γ => ‖wPoly n y γ‖) c (972 * (y * Real.exp (81 * c))) := by
  intro x
  set t := y * Real.exp (81 * c) with htdef
  have ht : 0 ≤ t := by positivity
  set f : Poly n → ℝ := fun γ => if x ∈ polySupp n γ then ‖wPoly n y γ‖ * Real.exp (c * coverNumber 0 (polySupp n γ))
    else 0 with hf
  have hf0 : ∀ γ, 0 ≤ f γ := fun γ => by simp only [hf]; split_ifs <;> positivity
  refine ⟨hf0, Summable.of_finite, ?_⟩
  rw [tsum_fintype]
  have hpt : ∀ γ : Poly n, f γ ≤ ∑ p ∈ nearFaces n x, if p ∈ γ.1 then t ^ γ.1.card else 0 := by
    intro γ
    simp only [hf]
    split_ifs with hx
    · obtain ⟨b, hb, hs⟩ := halo_spec.mp hx
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hb
      have hpn : p ∈ nearFaces n x := mem_filter.mpr ⟨mem_univ _, hs⟩
      have hle : ‖wPoly n y γ‖ * Real.exp (c * coverNumber 0 (polySupp n γ)) ≤ t ^ γ.1.card := by
        rw [wPoly, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hy _), htdef, mul_pow, ← Real.exp_nat_mul]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (pow_nonneg hy _)
        have := coverNumber_le n γ
        have h' : (coverNumber 0 (polySupp n γ) : ℝ) ≤ 81 * γ.1.card := by exact_mod_cast this
        nlinarith
      calc _ ≤ t ^ γ.1.card := hle
        _ = if p ∈ γ.1 then t ^ γ.1.card else 0 := by rw [if_pos hp]
        _ ≤ _ := single_le_sum (f := fun p => if p ∈ γ.1 then t ^ γ.1.card else 0)
            (fun _ _ => by split_ifs <;> positivity) hpn
    · exact sum_nonneg fun _ _ => by split_ifs <;> positivity
  calc ∑ γ, f γ ≤ ∑ γ : Poly n, ∑ p ∈ nearFaces n x, if p ∈ γ.1 then t ^ γ.1.card else 0 := sum_le_sum fun γ _ => hpt γ
    _ = ∑ p ∈ nearFaces n x, ∑ γ ∈ univ.filter (fun γ : Poly n => p ∈ γ.1), t ^ γ.1.card := by
        rw [sum_comm]; exact sum_congr rfl fun p _ => (sum_filter _ _).symm
    _ ≤ ∑ _p ∈ nearFaces n x, 2 * t := sum_le_sum fun p _ => rooted_le n p ht hCt
    _ = (nearFaces n x).card * (2 * t) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 486 * (2 * t) := mul_le_mul_of_nonneg_right (by exact_mod_cast card_nearFaces n x) (by positivity)
    _ = 972 * t := by ring

/-! ## Ready, and the logarithm -/

/-- **Their hit condition holds** with cover radius `0`, `δ = 1`. -/
theorem ready {y a : ℝ} (hy : 0 ≤ y) (ha : 0 ≤ a) (hsmall : (486 : ℝ) ^ 2 * (y * Real.exp (81 * (a + 1))) ≤ 1 / 2)
    (hy0 : 0 < y) :
    Trees.Ready (polySupp n) 0 (fun γ => ‖wPoly n y γ‖) a (972 * (y * Real.exp (81 * (a + 1)))) 1
      (4 * (972 * (y * Real.exp (81 * (a + 1))))) := by
  have hpos : 0 < y * Real.exp (81 * (a + 1)) := by positivity
  refine ⟨by positivity, one_pos, ?_, by nlinarith, fun _ => norm_nonneg _, ?_⟩
  · simp only [Trees.degreePrice, Trees.stretch, YM.Push.AbsoluteSums.Animals.ballCost]; norm_num
  · exact hit n hy (by linarith) hsmall

/-- **The cluster expansion of the closed sum**: `log closedSum n y = Gas.logSum Clash (y^{|·|})`. -/
theorem log_closedSum {y a : ℝ} (ha : 0 ≤ a) (hsmall : (486 : ℝ) ^ 2 * (y * Real.exp (81 * (a + 1))) ≤ 1 / 2)
    (hy0 : 0 < y) :
    Real.log (closedSum n y) = Gas.logSum (Clash n) (wPoly n y) := by
  have he := Gas.finite_log (Clash n) (wPoly n y) (clash_hard n) (polySupp n) 0 (tests n) (supp_nonempty n) ha
    (ready n hy0.le ha hsmall hy0)
  have ht : Gas.total (Clash n) (wPoly n y) = closedSum n y := by
    rw [Gas.total, tsum_fintype, closedSum_eq_gas]
  rw [← ht, ← he, Real.log_exp]

end YangMills.ClosedGas
