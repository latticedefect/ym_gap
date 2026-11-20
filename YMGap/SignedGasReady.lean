import YMGap.SignedGas
import YMGap.ClosedGasReady

/-!
# The signed closed-field gas on a torus with four periods is ready for their cluster expansion (2026-11-19)

## Where this comes from

Tom, 2026-11-19: "Yes, start (C)", the second half of step (C) of `scratch_z2sectors/PLAN.md`. `SignedGas.xG_eq_gas`
writes `G(τ)` on the torus with periods `x` as the hard-core gas of connected closed polymers with the activities
`y^{|γ|} (−1)^{τ·γ}`. Their cluster expansion (`YM.Push.AbsoluteSums.Gas.finite_log`) takes supports in
`Support N`, sets of sites of the cubic torus of side `N`, and the hit condition `Trees.Ready` with
`coverNumber 0`, the size of a connected cover. `ClosedGasReady` did it for the cubic torus.

## The supports

On a torus whose periods are all multiples of `N` (here `(M; n, n, n)` with `n ∣ M`, `N = n`), reduction mod `N`
(`red`, coordinatewise `ZMod.castHom`) is a group map onto `Site N` that keeps steps of separation one. The support of
a polymer is the radius-one halo of the images of its base sites. Conflicting polymers have meeting supports, the
support of a connected polymer is linked by steps of separation one, so its cover number is at most `81 |γ|`, as on the
cube. The hit condition counts the faces based in the preimage of a ball: the reduction is `K`-to-one at most, `K` the
size of its kernel (`fib`; it is `M/n` on `(M; n, n, n)`, two at `M = 2n`), and the condition costs that factor.

## What is here

* `red`, `red_add`, `red_sub`; `xd2_ne_zero`, **`adj_offset`** (adjacent faces have base sites differing by `0, ±1` in
  every coordinate), **`sep_adj`**; the candidate neighbours `nb` and **`adj_nb`**.
* `bases`, `polySupp`, **`tests`**, `linked`, **`coverNumber_le`**.
* `rooted_le`, `fib`, `card_fibre_le`, `card_nearFaces`, `norm_activity`, **`hit`**, **`ready`**.
* **`log_xG`**, **`xG_pos`**: under `486² · K · y e^{81(a+1)} ≤ 1/2`, `log G(τ) = Gas.logSum (Clash) (activity τ)` and
  `G(τ) > 0`, for every field `τ`.

## Not here

That a polymer which does not wrap round the torus is a coboundary, the bound on the clusters that wrap, the time
covering of fibre two, and `fib = M/n` on `(M; n, n, n)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.SignedGasReady

open YM YM.Lattice YM.Lattice.Corona Finset Matrix
open YangMills.Z2Poisson YangMills.Z2Torus YangMills.TorusLattice YangMills.SectorCycles YangMills.SignedGas
open YM.Push.AbsoluteSums
open scoped Classical

variable {x : Axis → Side} {N : Side} (hN : ∀ c, (N : ℕ) ∣ (x c : ℕ))

/-! ## Reduction to the cubic torus of side `N` -/

/-- **Reduction mod `N`**, coordinatewise. -/
def red (s : XSite x) : Site N := fun c => ZMod.castHom (hN c) (ZMod (N : ℕ)) (s c)

lemma red_add (s t : XSite x) : red hN (s + t) = red hN s + red hN t := funext fun _ => map_add _ _ _

lemma red_sub (s t : XSite x) : red hN (s - t) = red hN s - red hN t := funext fun _ => map_sub _ _ _

lemma red_vals {v : XSite x} (hv : ∀ k, v k = 0 ∨ v k = 1 ∨ v k = -1) (k : Axis) :
    red hN v k = 0 ∨ red hN v k = 1 ∨ red hN v k = -1 := by
  rcases hv k with h | h | h
  · left; show ZMod.castHom (hN k) (ZMod (N : ℕ)) (v k) = 0; rw [h, map_zero]
  · right; left; show ZMod.castHom (hN k) (ZMod (N : ℕ)) (v k) = 1; rw [h, map_one]
  · right; right; show ZMod.castHom (hN k) (ZMod (N : ℕ)) (v k) = -1; rw [h, map_neg, map_one]

lemma xd2_ne_zero {c : XCube x} {p : XFace x} (h : xd2 x c p ≠ 0) :
    p.1 = c.1 ∨ p.1 = c.1 + xstep x (thirdAx c.2 p.2) := by
  by_cases h0 : InQ c.2 p.2
  · simp [xd2, h0] at h
  · by_cases h1 : p.1 = c.1
    · exact Or.inl h1
    · by_cases h2 : p.1 = c.1 + xstep x (thirdAx c.2 p.2)
      · exact Or.inr h2
      · simp [xd2, h0, h1, h2] at h

lemma xstep_vals (j k : Axis) : xstep x j k = 0 ∨ xstep x j k = 1 := by
  unfold xstep
  by_cases h : k = j
  · subst h; exact Or.inr (Pi.single_eq_same _ _)
  · exact Or.inl (Pi.single_eq_of_ne h _)

lemma sub_vals {m : ℕ} (a b : ZMod m) (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    a - b = 0 ∨ a - b = 1 ∨ a - b = -1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp

/-- **Adjacent faces have base sites differing by `0`, `1` or `−1` in every coordinate.** -/
lemma adj_offset {p p' : XFace x} (h : Adj (xd2 x) p p') (k : Axis) :
    (p'.1 - p.1) k = 0 ∨ (p'.1 - p.1) k = 1 ∨ (p'.1 - p.1) k = -1 := by
  obtain ⟨-, c, h1, h2⟩ := h
  have hA : ∀ q : XFace x, xd2 x c q ≠ 0 → (q.1 - c.1) k = 0 ∨ (q.1 - c.1) k = 1 := by
    intro q hq
    rcases xd2_ne_zero hq with e | e
    · left; rw [e, sub_self]; rfl
    · rw [e, add_sub_cancel_left]; exact xstep_vals _ k
  have e : (p'.1 - p.1) k = (p'.1 - c.1) k - (p.1 - c.1) k := by
    show p'.1 k - p.1 k = (p'.1 k - c.1 k) - (p.1 k - c.1 k)
    ring
  rw [e]
  exact sub_vals _ _ (hA p' h2) (hA p h1)

/-- **Adjacent faces have base sites at separation at most one after reduction.** -/
lemma sep_adj {p p' : XFace x} (h : Adj (xd2 x) p p') : separation (red hN p.1) (red hN p'.1) ≤ 1 := by
  unfold separation
  rw [← red_sub]
  exact ClosedGas.pdist_le_one N _ (red_vals hN (adj_offset (adj_symm _ p p' h)))

/-- The candidate offsets on the torus with periods `x`. -/
def xoffs (o : Axis → Fin 3) : XSite x := fun a => ((o a : ℕ) : ZMod (x a : ℕ)) - 1

/-- The candidate neighbours of a face. -/
def nb (p : XFace x) (i : Cand) : XFace x := (p.1 + xoffs i.1, i.2)

lemma adj_nb (p p' : XFace x) (h : Adj (xd2 x) p p') : ∃ i : Cand, nb p i = p' := by
  set d : XSite x := p'.1 - p.1 with hd
  have hdv : ∀ a, d a = 0 ∨ d a = 1 ∨ d a = -1 := adj_offset h
  let o : Axis → Fin 3 := fun a => if d a = 1 then 2 else if d a = 0 then 1 else 0
  refine ⟨(o, p'.2), ?_⟩
  have ho : xoffs o = d := by
    funext a
    show (((o a : Fin 3) : ℕ) : ZMod (x a : ℕ)) - 1 = d a
    by_cases h1 : d a = 1
    · have : o a = 2 := by simp only [o, if_pos h1]
      rw [this, h1, show ((2 : Fin 3) : ℕ) = 2 from rfl]; push_cast; ring
    · by_cases h0 : d a = 0
      · have : o a = 1 := by simp only [o, if_neg h1, if_pos h0]
        rw [this, h0, show ((1 : Fin 3) : ℕ) = 1 from rfl]; push_cast; ring
      · have : o a = 0 := by simp only [o, if_neg h1, if_neg h0]
        have hm : d a = -1 := by
          rcases hdv a with h | h | h
          · exact absurd h h0
          · exact absurd h h1
          · exact h
        rw [this, hm, show ((0 : Fin 3) : ℕ) = 0 from rfl]; push_cast; ring
  simp only [nb, ho, hd, add_sub_cancel]

/-! ## Supports -/

/-- The base sites of a polymer, reduced. -/
def bases (γ : Poly (xd2 x)) : Support N := γ.1.image fun p => red hN p.1

/-- **The support of a polymer**: the radius-one halo of its reduced base sites. -/
def polySupp (γ : Poly (xd2 x)) : Support N := halo 1 (bases hN γ)

lemma base_mem {γ : Poly (xd2 x)} {p : XFace x} (hp : p ∈ γ.1) : red hN p.1 ∈ polySupp hN γ :=
  halo_subset 1 _ (mem_image_of_mem _ hp)

/-- **Conflicting polymers have meeting supports.** -/
theorem tests : Ursell.Tests (Clash (xd2 x)) (polySupp hN) := by
  rintro γ γ' ⟨p, hp, p', hp', h | h⟩
  · subst h; exact ⟨red hN p.1, base_mem hN hp, base_mem hN hp'⟩
  · refine ⟨red hN p.1, base_mem hN hp, halo_spec.mpr ⟨red hN p'.1, mem_image_of_mem _ hp', ?_⟩⟩
    rw [separation_comm]; exact sep_adj hN h

lemma supp_nonempty (γ : Poly (xd2 x)) : (polySupp hN γ).Nonempty := by
  obtain ⟨p, hp⟩ := γ.2.1; exact ⟨red hN p.1, base_mem hN hp⟩

/-- The support of a polymer is linked by steps of separation one. -/
lemma linked (γ : Poly (xd2 x)) : ∀ z ∈ polySupp hN γ, ∀ z' ∈ polySupp hN γ, Relation.ReflTransGen
    (fun u v : Site N => u ∈ polySupp hN γ ∧ v ∈ polySupp hN γ ∧ separation u v ≤ 1) z z' := by
  have hb : ∀ p ∈ γ.1, ∀ p' ∈ γ.1, Relation.ReflTransGen
      (fun u v : Site N => u ∈ polySupp hN γ ∧ v ∈ polySupp hN γ ∧ separation u v ≤ 1) (red hN p.1) (red hN p'.1) := by
    intro p hp p' hp'
    have hc := γ.2.2.1 p hp p' hp'
    induction hc with
    | refl => exact Relation.ReflTransGen.refl
    | @tail a b _ hab ih =>
      exact (ih hab.2.1).tail ⟨base_mem hN hab.2.1, base_mem hN hab.2.2, sep_adj hN hab.1⟩
  have hz : ∀ z ∈ polySupp hN γ, ∃ p ∈ γ.1, separation (red hN p.1) z ≤ 1 := by
    intro z hz
    obtain ⟨b, hb', hs⟩ := halo_spec.mp hz
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hb'
    exact ⟨p, hp, hs⟩
  intro z hzm z' hz'm
  obtain ⟨p, hp, hs⟩ := hz z hzm
  obtain ⟨p', hp', hs'⟩ := hz z' hz'm
  have h1 : Relation.ReflTransGen (fun u v : Site N => u ∈ polySupp hN γ ∧ v ∈ polySupp hN γ ∧ separation u v ≤ 1)
      z (red hN p.1) := Relation.ReflTransGen.single ⟨hzm, base_mem hN hp, by rw [separation_comm]; exact hs⟩
  have h2 : Relation.ReflTransGen (fun u v : Site N => u ∈ polySupp hN γ ∧ v ∈ polySupp hN γ ∧ separation u v ≤ 1)
      (red hN p'.1) z' := Relation.ReflTransGen.single ⟨base_mem hN hp', hz'm, hs'⟩
  exact (h1.trans (hb p hp p' hp')).trans h2

/-- **The cover number of a support is at most its size, at most `81 |γ|`.** -/
theorem coverNumber_le (γ : Poly (xd2 x)) : coverNumber 0 (polySupp hN γ) ≤ 81 * γ.1.card := by
  have hcov : covers 0 (polySupp hN γ) (polySupp hN γ) := by
    refine ⟨by rw [ClosedGas.halo_zero], ?_⟩
    rw [ClosedGas.halo_zero]
    exact linked hN γ
  have h1 : coverNumber 0 (polySupp hN γ) ≤ (polySupp hN γ).card := Nat.find_min' _ ⟨_, hcov, rfl⟩
  have h2 : (polySupp hN γ).card ≤ (bases hN γ).card * 81 := by
    have := halo_size (bases hN γ) 1; simpa [polySupp] using this
  have h3 : (bases hN γ).card ≤ γ.1.card := card_image_le
  nlinarith

/-! ## The hit condition -/

/-- The polymers through a face weigh at most `2t` when `486² t ≤ 1/2`. -/
lemma rooted_le (p₀ : XFace x) {t : ℝ} (ht : 0 ≤ t) (hCt : (486 : ℝ) ^ 2 * t ≤ 1 / 2) :
    ∑ γ ∈ univ.filter (fun γ : Poly (xd2 x) => p₀ ∈ γ.1), t ^ γ.1.card ≤ 2 * t := by
  set u : ℝ := 486 ^ 2 * t with hu
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u < 1 := by linarith
  set F : Finset (Finset (XFace x)) := (univ.filter (fun γ : Poly (xd2 x) => p₀ ∈ γ.1)).image (·.1) with hF
  have hinj : ∀ a ∈ univ.filter (fun γ : Poly (xd2 x) => p₀ ∈ γ.1),
      ∀ b ∈ univ.filter (fun γ : Poly (xd2 x) => p₀ ∈ γ.1), a.1 = b.1 → a = b := fun a _ b _ h => Subtype.ext h
  rw [← sum_image (f := fun γ : Finset (XFace x) => t ^ γ.card) hinj]
  set L := Fintype.card (XFace x) with hL
  have hmaps : ∀ γ ∈ F, γ.card ∈ Ico 1 (L + 1) := by
    intro γ hγ
    obtain ⟨γ', hγ', rfl⟩ := mem_image.mp hγ
    exact mem_Ico.mpr ⟨card_pos.mpr ⟨p₀, (mem_filter.mp hγ').2⟩, Nat.lt_succ_of_le (card_le_univ _)⟩
  rw [← sum_fiberwise_of_maps_to hmaps]
  have hk : ∀ k ∈ Ico 1 (L + 1), ∑ γ ∈ F.filter (fun γ => γ.card = k), t ^ γ.card ≤ t * u ^ (k - 1) := by
    intro k hk1
    rw [sum_congr rfl fun γ hγ => by rw [(mem_filter.mp hγ).2], sum_const, nsmul_eq_mul]
    have hcnt := YangMills.Animals.card_conn_le (Adj (xd2 x)) nb (adj_symm (xd2 x)) adj_nb p₀ F
      (fun γ hγ => by
        obtain ⟨γ', hγ', rfl⟩ := mem_image.mp hγ
        exact ⟨γ'.2.2.1, (mem_filter.mp hγ').2⟩) k
    rw [card_cand] at hcnt
    have hk1' : 1 ≤ k := (mem_Ico.mp hk1).1
    have hc' : ((F.filter fun γ => γ.card = k).card : ℝ) ≤ 486 ^ (2 * (k - 1)) := by exact_mod_cast hcnt
    calc ((F.filter fun γ => γ.card = k).card : ℝ) * t ^ k ≤ 486 ^ (2 * (k - 1)) * t ^ k :=
          mul_le_mul_of_nonneg_right hc' (by positivity)
      _ = t * u ^ (k - 1) := by
          rw [hu, mul_pow, ← pow_mul, show k = (k - 1) + 1 by omega, pow_succ]
          simp only [Nat.add_sub_cancel]; ring
  calc ∑ k ∈ Ico 1 (L + 1), ∑ γ ∈ F.filter (fun γ => γ.card = k), t ^ γ.card
      ≤ ∑ k ∈ Ico 1 (L + 1), t * u ^ (k - 1) := sum_le_sum hk
    _ = t * ∑ k ∈ range L, u ^ k := by
        rw [mul_sum, sum_Ico_eq_sum_range]; simp
    _ ≤ t * (1 / (1 - u)) := by
        refine mul_le_mul_of_nonneg_left ?_ ht
        have := geom_sum_Ico_le_of_lt_one (m := 0) (n := L) hu0 hu1
        rw [← range_eq_Ico, pow_zero] at this
        exact this
    _ ≤ 2 * t := by
        rw [mul_comm]; apply mul_le_mul_of_nonneg_right _ ht
        rw [div_le_iff₀ (by linarith)]; linarith

/-- The size of the kernel of the reduction: it bounds every fibre. -/
def fib : ℕ := (univ.filter fun s : XSite x => red hN s = 0).card

lemma one_le_fib : 1 ≤ fib hN := card_pos.mpr ⟨0, mem_filter.mpr ⟨mem_univ _, funext fun _ => map_zero _⟩⟩

lemma card_fibre_le (w : Site N) : (univ.filter fun s : XSite x => red hN s = w).card ≤ fib hN := by
  by_cases hne : (univ.filter fun s : XSite x => red hN s = w).Nonempty
  · obtain ⟨s₀, hs₀⟩ := hne
    have hs₀' : red hN s₀ = w := (mem_filter.mp hs₀).2
    refine card_le_card_of_injOn (fun s => s - s₀) (fun s hs => ?_) (fun a _ b _ h => sub_left_injective h)
    have hs' : red hN s = w := (mem_filter.mp hs).2
    exact mem_filter.mpr ⟨mem_univ _, by rw [red_sub, hs', hs₀', sub_self]⟩
  · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]; exact Nat.zero_le _

/-- The faces whose reduced base site is within separation one of a site. -/
def nearFaces (z : Site N) : Finset (XFace x) := univ.filter fun p => separation (red hN p.1) z ≤ 1

lemma card_nearFaces (z : Site N) : (nearFaces hN z).card ≤ 486 * fib hN := by
  set S : Finset (XSite x) := univ.filter fun s => red hN s ∈ Animals.neighbors 1 z with hS
  have h1 : nearFaces hN z ⊆ S ×ˢ (univ : Finset AxPair) := by
    intro p hp
    refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, mem_univ _⟩
    rw [Animals.neighbors_mem, separation_comm]
    exact (mem_filter.mp hp).2
  have h2 : S ⊆ (Animals.neighbors 1 z).biUnion fun w => univ.filter fun s : XSite x => red hN s = w := by
    intro s hs
    exact mem_biUnion.mpr ⟨red hN s, (mem_filter.mp hs).2, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  have h3 : S.card ≤ (Animals.neighbors 1 z).card * fib hN := by
    refine (card_le_card h2).trans (card_biUnion_le.trans ?_)
    rw [← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun w _ => card_fibre_le hN w
  have h4 := Animals.neighbors_card 1 z
  simp only [Animals.ballCost] at h4
  have h5 := card_le_card h1
  rw [card_product, card_univ, card_plaqAxes] at h5
  have h6 : (Animals.neighbors 1 z).card * fib hN ≤ 81 * fib hN := Nat.mul_le_mul_right _ h4
  omega

lemma norm_activity {y : ℝ} (hy : 0 ≤ y) (τ : XFace x → ZMod 2) (γ : Poly (xd2 x)) :
    ‖activity (xd2 x) y τ γ‖ = y ^ γ.1.card := by
  rw [activity, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hy _)]
  have : |sgn (τ ⬝ᵥ ind γ.1)| = 1 := by
    rcases zmod2_cases (τ ⬝ᵥ ind γ.1) with h | h <;> rw [h] <;> simp
  rw [this, mul_one]

/-- **The hit condition**: per site, the polymers whose support holds it, weighed with the cover penalty. -/
theorem hit {y c : ℝ} (hy : 0 ≤ y) (hc : 0 ≤ c) (hCt : (486 : ℝ) ^ 2 * (y * Real.exp (81 * c)) ≤ 1 / 2)
    (τ : XFace x → ZMod 2) :
    Ac.Hit (polySupp hN) 0 (fun γ => ‖activity (xd2 x) y τ γ‖) c (972 * fib hN * (y * Real.exp (81 * c))) := by
  intro z
  set t := y * Real.exp (81 * c) with htdef
  have ht : 0 ≤ t := by positivity
  set f : Poly (xd2 x) → ℝ := fun γ => if z ∈ polySupp hN γ then
    ‖activity (xd2 x) y τ γ‖ * Real.exp (c * coverNumber 0 (polySupp hN γ)) else 0 with hf
  have hf0 : ∀ γ, 0 ≤ f γ := fun γ => by simp only [hf]; split_ifs <;> positivity
  refine ⟨hf0, Summable.of_finite, ?_⟩
  rw [tsum_fintype]
  have hpt : ∀ γ : Poly (xd2 x), f γ ≤ ∑ p ∈ nearFaces hN z, if p ∈ γ.1 then t ^ γ.1.card else 0 := by
    intro γ
    simp only [hf]
    split_ifs with hz
    · obtain ⟨b, hb, hs⟩ := halo_spec.mp hz
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hb
      have hpn : p ∈ nearFaces hN z := mem_filter.mpr ⟨mem_univ _, hs⟩
      have hle : ‖activity (xd2 x) y τ γ‖ * Real.exp (c * coverNumber 0 (polySupp hN γ)) ≤ t ^ γ.1.card := by
        rw [norm_activity hy, htdef, mul_pow, ← Real.exp_nat_mul]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (pow_nonneg hy _)
        have := coverNumber_le hN γ
        have h' : (coverNumber 0 (polySupp hN γ) : ℝ) ≤ 81 * γ.1.card := by exact_mod_cast this
        nlinarith
      calc _ ≤ t ^ γ.1.card := hle
        _ = if p ∈ γ.1 then t ^ γ.1.card else 0 := by rw [if_pos hp]
        _ ≤ _ := single_le_sum (f := fun p => if p ∈ γ.1 then t ^ γ.1.card else 0)
            (fun _ _ => by split_ifs <;> positivity) hpn
    · exact sum_nonneg fun _ _ => by split_ifs <;> positivity
  calc ∑ γ, f γ ≤ ∑ γ : Poly (xd2 x), ∑ p ∈ nearFaces hN z, if p ∈ γ.1 then t ^ γ.1.card else 0 :=
        sum_le_sum fun γ _ => hpt γ
    _ = ∑ p ∈ nearFaces hN z, ∑ γ ∈ univ.filter (fun γ : Poly (xd2 x) => p ∈ γ.1), t ^ γ.1.card := by
        rw [sum_comm]; exact sum_congr rfl fun p _ => (sum_filter _ _).symm
    _ ≤ ∑ _p ∈ nearFaces hN z, 2 * t := sum_le_sum fun p _ => rooted_le p ht hCt
    _ = (nearFaces hN z).card * (2 * t) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (486 * fib hN : ℕ) * (2 * t) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast card_nearFaces hN z) (by positivity)
    _ = 972 * fib hN * t := by push_cast; ring

/-! ## Ready, and the logarithm -/

/-- **Their hit condition holds** with cover radius `0`, `δ = 1`, when `486² K y e^{81(a+1)} ≤ 1/2`. -/
theorem ready {y a : ℝ} (hy : 0 < y) (ha : 0 ≤ a)
    (hsmall : (486 : ℝ) ^ 2 * fib hN * (y * Real.exp (81 * (a + 1))) ≤ 1 / 2) (τ : XFace x → ZMod 2) :
    Trees.Ready (polySupp hN) 0 (fun γ => ‖activity (xd2 x) y τ γ‖) a
      (972 * fib hN * (y * Real.exp (81 * (a + 1)))) 1 (4 * (972 * fib hN * (y * Real.exp (81 * (a + 1))))) := by
  have hK : (1 : ℝ) ≤ fib hN := by exact_mod_cast one_le_fib hN
  have hpos : 0 < y * Real.exp (81 * (a + 1)) := by positivity
  have hsmall' : (486 : ℝ) ^ 2 * (y * Real.exp (81 * (a + 1))) ≤ 1 / 2 := by nlinarith
  refine ⟨by positivity, one_pos, ?_, by nlinarith, fun _ => norm_nonneg _, ?_⟩
  · simp only [Trees.degreePrice, Trees.stretch, Animals.ballCost]; norm_num
  · exact hit hN hy.le (by linarith) hsmall' τ

/-- **The cluster expansion of `G(τ)`** on a torus whose periods are multiples of `N`:
`log G(τ) = Gas.logSum (Clash) (y^{|γ|} (−1)^{τ·γ})`, for every field `τ`. -/
theorem log_xG {y a : ℝ} (hy : 0 < y) (ha : 0 ≤ a)
    (hsmall : (486 : ℝ) ^ 2 * fib hN * (y * Real.exp (81 * (a + 1))) ≤ 1 / 2) (τ : XFace x → ZMod 2) :
    Real.log (xG x y τ) = Gas.logSum (Clash (xd2 x)) (activity (xd2 x) y τ) := by
  have he := Gas.finite_log (Clash (xd2 x)) (activity (xd2 x) y τ) (clash_hard (xd2 x)) (polySupp hN) 0 (tests hN)
    (supp_nonempty hN) ha (ready hN hy ha hsmall τ)
  have ht : Gas.total (Clash (xd2 x)) (activity (xd2 x) y τ) = xG x y τ := by
    rw [Gas.total, tsum_fintype, xG_eq_gas]
  rw [← ht, ← he, Real.log_exp]

/-- **`G(τ)` is positive** for every field `τ`, at small `y`. -/
theorem xG_pos {y a : ℝ} (hy : 0 < y) (ha : 0 ≤ a)
    (hsmall : (486 : ℝ) ^ 2 * fib hN * (y * Real.exp (81 * (a + 1))) ≤ 1 / 2) (τ : XFace x → ZMod 2) :
    0 < xG x y τ := by
  have he := Gas.finite_log (Clash (xd2 x)) (activity (xd2 x) y τ) (clash_hard (xd2 x)) (polySupp hN) 0 (tests hN)
    (supp_nonempty hN) ha (ready hN hy ha hsmall τ)
  have ht : Gas.total (Clash (xd2 x)) (activity (xd2 x) y τ) = xG x y τ := by
    rw [Gas.total, tsum_fintype, xG_eq_gas]
  rw [← ht, ← he]
  exact Real.exp_pos _

/-- The periods `(M; n, n, n)` are multiples of `n` when `n ∣ M`: reduction mod `n` applies to the two tori of the
time defect (`M = n`, `M = 2n`). -/
lemma dvd_slabX {n M : Side} (h : (n : ℕ) ∣ (M : ℕ)) : ∀ c, (n : ℕ) ∣ (SectorTorus.slabX n M c : ℕ) := by
  intro c
  unfold SectorTorus.slabX
  split_ifs
  · exact h
  · exact dvd_refl _

end YangMills.SignedGasReady
