import YMGap.KineticSlice

/-!
# The kinetic count: a word on `k` links contracts by the one-link letter to the power `k` (2026-11-21)

## Where this comes from

Tom, 2026-11-21, to "prove the count on the kinetic step next?": "Yes, kinetic count". `CubeA1gCount` gives the open
step of the cube route if the cube-fixed block is counted by a code, the exponent being the count's minimum distance
in the count's own unit. On their kernel `heat = D · kin · D` the count is exact on the kinetic step: `kin` is a
product of one-link steps (`SliceTensor`), each of which fixes the functions that do not depend on its link and
contracts the functions with zero average over its link by the one-link letter.

What the record had: the product contracts every function of zero full average by **one** letter, in every volume
(`TensorContraction.norm_le_of_average_eq_zero`, `SliceTensor.norm_prodOp_le`, `KineticSlice.kineticContraction`), with
the Doeblin letter `ℓ = 1 − e^{−2β}/linkZ β`. What it did not have: the count by the number of links.

## What is here

**Abstractly** (a pre-Hilbert space, commuting one-link operators `K v` and averages `E v` as in `TensorContraction`):

* `sectorW E ℓ l h`: by recursion on the list of links, `‖h‖²` on the empty list and
  `W(E_v h) + ℓ² W(h − E_v h)` on `v :: l`. It is `Σ_S ℓ^{2|S|} ‖h_S‖²` over the sets `S` of links, `h_S` the part of
  `h` that has zero average over each link of `S` and does not depend on the others (never written as a sum here).
* **`normSq_list_prod_le_sectorW`**: `‖(∏ K_v) h‖² ≤ sectorW E ℓ l h`. Each part contracts by one letter for each
  of its links.
* `Far E l d h`: every part of `h` lives on at least `d` links (by the same recursion); `far_zero`, `far_mono`,
  `far_zero_vec`, `far_one_of_average_eq_zero` (zero full average is `d = 1`).
* **`sectorW_le_of_far`**, **`norm_list_prod_le_of_far`**: if every part of `h` lives on at least `d` links,
  `‖(∏ K_v) h‖ ≤ ℓ^d ‖h‖` (`0 ≤ ℓ ≤ 1`). At `d = 1` this is `norm_le_of_average_eq_zero`.
* **`far_of_kernels`**, **`norm_list_prod_le_of_kernels`**: a function with zero average over each of `k` different
  links (a word of `k` letters) has every part on at least `k` links, so it contracts by `ℓ^k`.

**On their slice** (`SliceTensor.Fn G ι`, the one-link steps of the Wilson weight):

* **`norm_list_nstep_le_of_kernels`**, **`norm_prodOp_le_of_kernels`**: for `β ≥ 0`, in every volume, a continuous
  function with zero average over each of `k` links satisfies
  `‖P h‖ ≤ linkZ^{#links} · (1 − e^{−2β}/linkZ)^k · ‖h‖`, `P` the product of the steps over all the links.
* **`kin_form_le`**, **`kin_form_le_of_kernels`**: the same for the form of the kinetic kernel `kin` (with the
  temporal gauge field): `Re ∬ h kin h ≤ linkZ^{#links} · ℓ^k · ∫ h²`.

**The potential's letter in the count** (Tom, 2026-11-21: "shouldn't they be the same thing"; "can we continue the
proof"):

* **`far_of_local`**, `norm_list_prod_le_of_local` (abstract; `far_add`, `far_mono_le`): an operator that commutes
  with the average over every link of the list except at most `m` moves a word by at most `m` links: if every part of
  `h` lives on at least `d` links, every part of `M h` lives on at least `d − m`.
* On their slice: `mulOp` (multiplication by a bounded continuous function, as an operator on the `L²` space),
  `avg_mulOp` (it commutes with the average over a link the function does not depend on), **`far_mulOp`**,
  **`norm_prodOp_mulOp_le`**: multiplying a word of `k` letters by a function of the links of `T` leaves a function that
  the product of the steps contracts by `ℓ^{k − |T|}`. A plaquette function has `|T| = 4`.

So in the count the step `heat = D · kin · D` reads: `kin` multiplies a word by at most `ℓ^weight`, and each plaquette
factor of `D` changes the weight by at most four links. The plaquette is the first word
(`PlaquetteLetter.kin_plaquette`) and the unit by which the potential moves words: one letter.

## What it gives

The count on the kinetic step, with the unit explicit: **a word's weight is the number of links it lives on, and one
kinetic step multiplies it by at most `ℓ^weight`**, `ℓ` the one-link letter at the lattice's coupling, in every volume.
The number of words is not bounded and does not enter. The exponent of a word in rungs is `weight · (−log ℓ / log φ)`
per step: it depends on the letter, that is on the coupling and the scale (Tom: `φ⁻ⁿ`, "depending on the
compression"; not a fixed power).

## Not here, and what was already here

* **The first word was already in the record, exactly** (`PlaquetteLetter`, 2026-11-16, not read before this file was
  proposed): the smallest gauge-invariant function of a slice is the trace of a spatial plaquette (`SliceGaussLaw`:
  only gauge-invariant functions propagate), and `PlaquetteLetter.kin_plaquette` proves it is an eigenfunction of `kin`
  with eigenvalue `linkZ^{#links} · letter⁴`, `letter` the sharp one-link letter, for an irreducible defining
  representation. This file adds the inequality for every function, by the number of its links, with the Doeblin
  constant in place of the sharp letter. Not written: that every gauge-invariant function of zero mean has all its
  parts on at least four links.
* **The potential is the same letter** (Tom, 2026-11-21: "shouldn't they be the same thing"). The transfer weight has
  the six orientations of the plaquette with one coupling: the three temporal ones are the kinetic step, the three
  spatial ones the potential `D = e^{−βV/2}` (`PlaquetteLetter`, header; `weight2 βs βt` gives them separate
  couplings). The count of this file is the case `βs = 0`. **What is open is one statement, not two: the count with the
  three spatial orientations switched on, `βs = βt`, relative to the true vacuum** (`PlaquetteLetter`: "with `βs > 0`
  the plaquette is not an exact eigenfunction; `letter⁴` is the leading term of its decay rate. No bound on the
  correction is proved"). The bounds here are in units of the kinetic vacuum `linkZ^{#links}`, far above the first
  eigenvalue of `heat` in a large volume (`EigenRatio`, header). In the form of the cube route it is
  `CubeA1gCount.A1gDominatedAt`.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.LinkCount

open YangMills.TensorContraction

section abstract

variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : Type*}

/-- **The weighted square norm of the parts of `h`**: `‖h‖²` with no link, and on `v :: l` the weight of the part
that does not depend on `v` plus `ℓ²` times the weight of the part with zero average over `v`. -/
def sectorW (E : ι → H →L[ℝ] H) (ℓ : ℝ) : List ι → H → ℝ
  | [], h => ‖h‖ ^ 2
  | v :: l, h => sectorW E ℓ l (E v h) + ℓ ^ 2 * sectorW E ℓ l (h - E v h)

/-- **Every part of `h` lives on at least `d` of the links of `l`.** With no link: `d = 0` or `h` is null. On
`v :: l`: the part that does not depend on `v` needs `d` of the others, the part with zero average over `v` needs
`d − 1`. -/
def Far (E : ι → H →L[ℝ] H) : List ι → ℕ → H → Prop
  | [], d, h => d = 0 ∨ ‖h‖ = 0
  | v :: l, d, h => Far E l d (E v h) ∧ Far E l (d - 1) (h - E v h)

lemma far_zero (E : ι → H →L[ℝ] H) (l : List ι) (h : H) : Far E l 0 h := by
  induction l generalizing h with
  | nil => exact Or.inl rfl
  | cons v l ih => exact ⟨ih _, ih _⟩

lemma far_zero_vec (E : ι → H →L[ℝ] H) (l : List ι) (d : ℕ) : Far E l d (0 : H) := by
  induction l generalizing d with
  | nil => exact Or.inr norm_zero
  | cons v l ih =>
    show Far E l d (E v 0) ∧ Far E l (d - 1) (0 - E v 0)
    rw [map_zero, sub_zero]
    exact ⟨ih d, ih (d - 1)⟩

lemma far_mono (E : ι → H →L[ℝ] H) (l : List ι) (d : ℕ) (h : H) (hF : Far E l (d + 1) h) : Far E l d h := by
  induction l generalizing d h with
  | nil =>
    rcases hF with h0 | h0
    · exact absurd h0 (Nat.succ_ne_zero d)
    · exact Or.inr h0
  | cons v l ih =>
    obtain ⟨F0, F1⟩ := hF
    rw [Nat.add_sub_cancel] at F1
    refine ⟨ih d _ F0, ?_⟩
    cases d with
    | zero => exact far_zero E l _
    | succ k =>
      rw [Nat.add_sub_cancel]
      exact ih k _ F1

/-- **Zero full average is the distance one.** -/
lemma far_one_of_average_eq_zero (E : ι → H →L[ℝ] H) (hEE : ∀ v w, Commute (E v) (E w)) (l : List ι) (h : H)
    (h0 : (l.map E).prod h = 0) : Far E l 1 h := by
  induction l generalizing h with
  | nil =>
    simp only [List.map_nil, List.prod_nil, one_apply_eq_self] at h0
    exact Or.inr (by rw [h0, norm_zero])
  | cons v l ih =>
    simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp] at h0
    have cE'E : (l.map E).prod (E v h) = E v ((l.map E).prod h) :=
      commute_apply (Commute.list_prod_left _ _ fun T hT => by
        obtain ⟨w, _, rfl⟩ := List.mem_map.mp hT
        exact hEE w v) h
    exact ⟨ih (E v h) (by rw [cE'E, h0]), far_zero E l _⟩

lemma pow_step {ℓ : ℝ} (h0 : 0 ≤ ℓ) (h1 : ℓ ≤ 1) (d : ℕ) : ℓ ^ 2 * ℓ ^ (2 * (d - 1)) ≤ ℓ ^ (2 * d) := by
  cases d with
  | zero => simpa using (pow_le_one₀ h0 h1 : ℓ ^ 2 ≤ 1)
  | succ k =>
    rw [Nat.add_sub_cancel, ← pow_add]
    exact le_of_eq (by congr 1; ring)

/-- **The parts contract, one letter for each link.** -/
theorem normSq_list_prod_le_sectorW (K E : ι → H →L[ℝ] H) (ℓ : ℝ)
    (hE_idem : ∀ v x, E v (E v x) = E v x)
    (hE_sa : ∀ v x y, inner ℝ (E v x) y = inner ℝ x (E v y))
    (hKE : ∀ v w, Commute (K v) (E w))
    (hKK : ∀ v w, Commute (K v) (K w))
    (hK_fix : ∀ v x, K v (E v x) = E v x)
    (hK_contr : ∀ v x, E v x = 0 → ‖K v x‖ ≤ ℓ * ‖x‖)
    (l : List ι) (h : H) :
    ‖(l.map K).prod h‖ ^ 2 ≤ sectorW E ℓ l h := by
  induction l generalizing h with
  | nil =>
    simp only [List.map_nil, List.prod_nil, one_apply_eq_self]
    exact le_refl _
  | cons v l ih =>
    simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp]
    have cK'E : ∀ x, (l.map K).prod (E v x) = E v ((l.map K).prod x) := fun x =>
      commute_apply (Commute.list_prod_left _ _ fun T hT => by
        obtain ⟨w, _, rfl⟩ := List.mem_map.mp hT
        exact hKE w v) x
    have cKvK' : ∀ x, K v ((l.map K).prod x) = (l.map K).prod (K v x) := fun x =>
      commute_apply (Commute.list_prod_right _ _ fun T hT => by
        obtain ⟨w, _, rfl⟩ := List.mem_map.mp hT
        exact hKK v w) x
    have cKvE : ∀ x, K v (E v x) = E v (K v x) := fun x => commute_apply (hKE v v) x
    have hEg : E v (h - E v h) = 0 := by rw [map_sub, hE_idem, sub_self]
    -- the image of `h`, in two pieces
    have e1 : K v ((l.map K).prod h) =
        (l.map K).prod (E v h) + K v ((l.map K).prod (h - E v h)) := by
      have h2 : (l.map K).prod h = (l.map K).prod (E v h) + (l.map K).prod (h - E v h) := by
        rw [← map_add, add_sub_cancel]
      rw [h2, map_add, cKvK' (E v h), hK_fix]
    -- the first piece lies in the range of the average, the second in its kernel
    have r1 : (l.map K).prod (E v h) = E v ((l.map K).prod (E v h)) := by rw [← cK'E, hE_idem]
    have hx0 : E v ((l.map K).prod (h - E v h)) = 0 := by rw [← cK'E, hEg, map_zero]
    have r2 : E v (K v ((l.map K).prod (h - E v h))) = 0 := by rw [← cKvE, hx0, map_zero]
    have hcross : inner ℝ ((l.map K).prod (E v h)) (K v ((l.map K).prod (h - E v h))) = 0 := by
      rw [r1, hE_sa, r2, inner_zero_right]
    have hsum : ‖(l.map K).prod (E v h) + K v ((l.map K).prod (h - E v h))‖ ^ 2 =
        ‖(l.map K).prod (E v h)‖ ^ 2 + ‖K v ((l.map K).prod (h - E v h))‖ ^ 2 := by
      have h1 := norm_add_sq_real ((l.map K).prod (E v h)) (K v ((l.map K).prod (h - E v h)))
      rw [hcross] at h1
      linarith
    have b1 := ih (E v h)
    have b2 : ‖K v ((l.map K).prod (h - E v h))‖ ^ 2 ≤ ℓ ^ 2 * sectorW E ℓ l (h - E v h) := by
      have h5 := hK_contr v ((l.map K).prod (h - E v h)) hx0
      have h6 := pow_le_pow_left₀ (norm_nonneg _) h5 2
      rw [mul_pow] at h6
      exact h6.trans (mul_le_mul_of_nonneg_left (ih (h - E v h)) (sq_nonneg ℓ))
    rw [e1, hsum]
    show _ ≤ sectorW E ℓ l (E v h) + ℓ ^ 2 * sectorW E ℓ l (h - E v h)
    exact add_le_add b1 b2

/-- **Parts on at least `d` links weigh at most `ℓ^{2d}`.** -/
theorem sectorW_le_of_far (E : ι → H →L[ℝ] H) {ℓ : ℝ} (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1)
    (hE_idem : ∀ v x, E v (E v x) = E v x)
    (hE_sa : ∀ v x y, inner ℝ (E v x) y = inner ℝ x (E v y))
    (l : List ι) (d : ℕ) (h : H) (hF : Far E l d h) :
    sectorW E ℓ l h ≤ ℓ ^ (2 * d) * ‖h‖ ^ 2 := by
  induction l generalizing d h with
  | nil =>
    show ‖h‖ ^ 2 ≤ ℓ ^ (2 * d) * ‖h‖ ^ 2
    rcases hF with rfl | h0
    · simp
    · rw [h0]
      simp
  | cons v l ih =>
    obtain ⟨F0, F1⟩ := hF
    have hEg : E v (h - E v h) = 0 := by rw [map_sub, hE_idem, sub_self]
    have horth : inner ℝ (E v h) (h - E v h) = 0 := by rw [hE_sa, hEg, inner_zero_right]
    have hpyth : ‖h‖ ^ 2 = ‖E v h‖ ^ 2 + ‖h - E v h‖ ^ 2 := by
      have h1 := norm_add_sq_real (E v h) (h - E v h)
      rw [add_sub_cancel, horth] at h1
      linarith
    have b0 := ih d (E v h) F0
    have b1 := ih (d - 1) (h - E v h) F1
    have hp := pow_step hℓ0 hℓ1 d
    have hn : 0 ≤ ‖h - E v h‖ ^ 2 := sq_nonneg _
    show sectorW E ℓ l (E v h) + ℓ ^ 2 * sectorW E ℓ l (h - E v h) ≤ ℓ ^ (2 * d) * ‖h‖ ^ 2
    calc sectorW E ℓ l (E v h) + ℓ ^ 2 * sectorW E ℓ l (h - E v h)
        ≤ ℓ ^ (2 * d) * ‖E v h‖ ^ 2 + ℓ ^ 2 * (ℓ ^ (2 * (d - 1)) * ‖h - E v h‖ ^ 2) :=
          add_le_add b0 (mul_le_mul_of_nonneg_left b1 (sq_nonneg ℓ))
      _ = ℓ ^ (2 * d) * ‖E v h‖ ^ 2 + (ℓ ^ 2 * ℓ ^ (2 * (d - 1))) * ‖h - E v h‖ ^ 2 := by ring
      _ ≤ ℓ ^ (2 * d) * ‖E v h‖ ^ 2 + ℓ ^ (2 * d) * ‖h - E v h‖ ^ 2 :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right hp hn)
      _ = ℓ ^ (2 * d) * ‖h‖ ^ 2 := by rw [hpyth]; ring

/-- **The count: every part on at least `d` links, the product of the steps contracts by `ℓ^d`.** -/
theorem norm_list_prod_le_of_far (K E : ι → H →L[ℝ] H) {ℓ : ℝ} (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1)
    (hE_idem : ∀ v x, E v (E v x) = E v x)
    (hE_sa : ∀ v x y, inner ℝ (E v x) y = inner ℝ x (E v y))
    (hKE : ∀ v w, Commute (K v) (E w))
    (hKK : ∀ v w, Commute (K v) (K w))
    (hK_fix : ∀ v x, K v (E v x) = E v x)
    (hK_contr : ∀ v x, E v x = 0 → ‖K v x‖ ≤ ℓ * ‖x‖)
    (l : List ι) (d : ℕ) (h : H) (hF : Far E l d h) :
    ‖(l.map K).prod h‖ ≤ ℓ ^ d * ‖h‖ := by
  have h1 := normSq_list_prod_le_sectorW K E ℓ hE_idem hE_sa hKE hKK hK_fix hK_contr l h
  have h2 := sectorW_le_of_far E hℓ0 hℓ1 hE_idem hE_sa l d h hF
  refine le_of_sq_le_sq ?_ (mul_nonneg (pow_nonneg hℓ0 d) (norm_nonneg _))
  rw [mul_pow, ← pow_mul, mul_comm d 2]
  exact h1.trans h2

/-- **A word of `k` letters is at the distance `k`**: zero average over each of `k` different links of the list. -/
theorem far_of_kernels [DecidableEq ι] (E : ι → H →L[ℝ] H) (hEE : ∀ v w, Commute (E v) (E w))
    (l : List ι) (hl : l.Nodup) (S : Finset ι) (hS : ∀ v ∈ S, v ∈ l) (h : H) (hk : ∀ v ∈ S, E v h = 0) :
    Far E l S.card h := by
  induction l generalizing S h with
  | nil =>
    rcases Finset.eq_empty_or_nonempty S with rfl | ⟨v, hv⟩
    · exact Or.inl Finset.card_empty
    · have := hS v hv
      simp at this
  | cons v l ih =>
    obtain ⟨hvl, hl'⟩ := List.nodup_cons.mp hl
    by_cases hv : v ∈ S
    · -- the first link is one of the word's
      have hS' : ∀ w ∈ S.erase v, w ∈ l := by
        intro w hw
        obtain ⟨hwv, hwS⟩ := Finset.mem_erase.mp hw
        rcases List.mem_cons.mp (hS w hwS) with h1 | h1
        · exact absurd h1 hwv
        · exact h1
      have hk' : ∀ w ∈ S.erase v, E w h = 0 := fun w hw => hk w (Finset.mem_erase.mp hw).2
      have hc : S.card - 1 = (S.erase v).card := (Finset.card_erase_of_mem hv).symm
      show Far E l S.card (E v h) ∧ Far E l (S.card - 1) (h - E v h)
      rw [hk v hv, sub_zero, hc]
      exact ⟨far_zero_vec E l _, ih hl' (S.erase v) hS' h hk'⟩
    · -- the first link is not one of the word's
      have hS' : ∀ w ∈ S, w ∈ l := by
        intro w hw
        rcases List.mem_cons.mp (hS w hw) with h1 | h1
        · exact absurd (h1 ▸ hw) hv
        · exact h1
      have hk0 : ∀ w ∈ S, E w (E v h) = 0 := fun w hw => by
        rw [commute_apply (hEE w v) h, hk w hw, map_zero]
      have hk1 : ∀ w ∈ S, E w (h - E v h) = 0 := fun w hw => by
        rw [map_sub, hk w hw, hk0 w hw, sub_zero]
      have F1 := ih hl' S hS' (h - E v h) hk1
      refine ⟨ih hl' S hS' (E v h) hk0, ?_⟩
      cases hc : S.card with
      | zero => exact far_zero E l _
      | succ k =>
        rw [hc] at F1
        rw [Nat.add_sub_cancel]
        exact far_mono E l k _ F1

/-- **A word of `k` letters contracts by `ℓ^k`.** -/
theorem norm_list_prod_le_of_kernels [DecidableEq ι] (K E : ι → H →L[ℝ] H) {ℓ : ℝ} (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1)
    (hE_idem : ∀ v x, E v (E v x) = E v x)
    (hE_sa : ∀ v x y, inner ℝ (E v x) y = inner ℝ x (E v y))
    (hEE : ∀ v w, Commute (E v) (E w))
    (hKE : ∀ v w, Commute (K v) (E w))
    (hKK : ∀ v w, Commute (K v) (K w))
    (hK_fix : ∀ v x, K v (E v x) = E v x)
    (hK_contr : ∀ v x, E v x = 0 → ‖K v x‖ ≤ ℓ * ‖x‖)
    (l : List ι) (hl : l.Nodup) (S : Finset ι) (hS : ∀ v ∈ S, v ∈ l) (h : H) (hk : ∀ v ∈ S, E v h = 0) :
    ‖(l.map K).prod h‖ ≤ ℓ ^ S.card * ‖h‖ :=
  norm_list_prod_le_of_far K E hℓ0 hℓ1 hE_idem hE_sa hKE hKK hK_fix hK_contr l S.card h
    (far_of_kernels E hEE l hl S hS h hk)

/-! ### How an operator that touches few links moves the count

The potential is a function of the plaquettes; multiplying by a function of the links of one plaquette commutes with
the average over every other link. Such an operator moves a word by at most as many links as it touches. -/

lemma far_add (E : ι → H →L[ℝ] H) (l : List ι) (d : ℕ) (a b : H) (ha : Far E l d a) (hb : Far E l d b) :
    Far E l d (a + b) := by
  induction l generalizing d a b with
  | nil =>
    rcases ha with h0 | ha0
    · exact Or.inl h0
    · rcases hb with h0 | hb0
      · exact Or.inl h0
      · refine Or.inr (le_antisymm ?_ (norm_nonneg _))
        calc ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
          _ = 0 := by rw [ha0, hb0, add_zero]
  | cons v l ih =>
    obtain ⟨a0, a1⟩ := ha
    obtain ⟨b0, b1⟩ := hb
    show Far E l d (E v (a + b)) ∧ Far E l (d - 1) (a + b - E v (a + b))
    rw [map_add, show a + b - (E v a + E v b) = (a - E v a) + (b - E v b) by abel]
    exact ⟨ih d _ _ a0 b0, ih (d - 1) _ _ a1 b1⟩

lemma far_mono_le (E : ι → H →L[ℝ] H) (l : List ι) {d d' : ℕ} (hle : d' ≤ d) (h : H) (hF : Far E l d h) :
    Far E l d' h := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction k with
  | zero => exact hF
  | succ k ih => exact ih (Nat.le_add_right _ _) (far_mono E l (d' + k) h hF)

/-- **An operator that touches at most `m` of the links moves a word by at most `m` links.** `M` commutes with the
average over every link of the list outside `P`; at most `m` links of the list are in `P`. If every part of `h` lives
on at least `d` links, every part of `M h` lives on at least `d − m`. -/
theorem far_of_local (E : ι → H →L[ℝ] H) (hEE : ∀ v w, Commute (E v) (E w))
    (P : ι → Prop) [DecidablePred P] (l : List ι) (M : H →L[ℝ] H)
    (hM : ∀ w ∈ l, ¬ P w → ∀ x, E w (M x) = M (E w x))
    (m : ℕ) (hm : (l.filter fun w => decide (P w)).length ≤ m) (d : ℕ) (h : H) (hF : Far E l d h) :
    Far E l (d - m) (M h) := by
  induction l generalizing M m d h with
  | nil =>
    rcases hF with rfl | h0
    · exact Or.inl (Nat.zero_sub m)
    · refine Or.inr (le_antisymm ?_ (norm_nonneg _))
      have := M.le_opNorm h
      rwa [h0, mul_zero] at this
  | cons v l ih =>
    obtain ⟨F0, F1⟩ := hF
    have hMl : ∀ w ∈ l, ¬ P w → ∀ x, E w (M x) = M (E w x) := fun w hw =>
      hM w (List.mem_cons_of_mem v hw)
    by_cases hv : P v
    · -- the first link is one the operator touches
      have hlen : (l.filter fun w => decide (P w)).length + 1 ≤ m := by
        rw [List.filter_cons_of_pos (by simp [hv]), List.length_cons] at hm
        exact hm
      have hN₀c : ∀ w ∈ l, ¬ P w → ∀ x, E w (((E v).comp M) x) = ((E v).comp M) (E w x) := by
        intro w hw hPw x
        show E w (E v (M x)) = E v (M (E w x))
        rw [commute_apply (hEE w v) (M x), hMl w hw hPw x]
      have hN₁c : ∀ w ∈ l, ¬ P w → ∀ x,
          E w ((M - (E v).comp M) x) = (M - (E v).comp M) (E w x) := by
        intro w hw hPw x
        show E w (M x - E v (M x)) = M (E w x) - E v (M (E w x))
        rw [map_sub, hMl w hw hPw x, commute_apply (hEE w v) (M x), hMl w hw hPw x]
      have hm' : (l.filter fun w => decide (P w)).length ≤ m - 1 := by omega
      have A0 := ih ((E v).comp M) hN₀c (m - 1) hm' d (E v h) F0
      have A1 := ih ((E v).comp M) hN₀c (m - 1) hm' (d - 1) (h - E v h) F1
      have B0 := ih (M - (E v).comp M) hN₁c (m - 1) hm' d (E v h) F0
      have B1 := ih (M - (E v).comp M) hN₁c (m - 1) hm' (d - 1) (h - E v h) F1
      have e0 : E v (M h) = ((E v).comp M) (E v h) + ((E v).comp M) (h - E v h) := by
        rw [← map_add, add_sub_cancel]
        rfl
      have e1 : M h - E v (M h) = (M - (E v).comp M) (E v h) + (M - (E v).comp M) (h - E v h) := by
        rw [← map_add, add_sub_cancel]
        rfl
      show Far E l (d - m) (E v (M h)) ∧ Far E l (d - m - 1) (M h - E v (M h))
      rw [e1, e0]
      exact ⟨far_add E l _ _ _ (far_mono_le E l (by omega) _ A0) (far_mono_le E l (by omega) _ A1),
        far_add E l _ _ _ (far_mono_le E l (by omega) _ B0) (far_mono_le E l (by omega) _ B1)⟩
    · -- the first link is one the operator does not touch
      have hm' : (l.filter fun w => decide (P w)).length ≤ m := by
        rw [List.filter_cons_of_neg (by simp [hv])] at hm
        exact hm
      have c := hM v (List.mem_cons.mpr (Or.inl rfl)) hv
      have A := ih M hMl m hm' d (E v h) F0
      have B := ih M hMl m hm' (d - 1) (h - E v h) F1
      show Far E l (d - m) (E v (M h)) ∧ Far E l (d - m - 1) (M h - E v (M h))
      rw [c h, ← map_sub, show d - m - 1 = d - 1 - m by omega]
      exact ⟨A, B⟩

/-- **The count after an operator that touches at most `m` links**: if every part of `h` lives on at least `d`
links, the product of the steps contracts `M h` by `ℓ^{d − m}`. -/
theorem norm_list_prod_le_of_local (K E : ι → H →L[ℝ] H) {ℓ : ℝ} (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1)
    (hE_idem : ∀ v x, E v (E v x) = E v x)
    (hE_sa : ∀ v x y, inner ℝ (E v x) y = inner ℝ x (E v y))
    (hEE : ∀ v w, Commute (E v) (E w))
    (hKE : ∀ v w, Commute (K v) (E w))
    (hKK : ∀ v w, Commute (K v) (K w))
    (hK_fix : ∀ v x, K v (E v x) = E v x)
    (hK_contr : ∀ v x, E v x = 0 → ‖K v x‖ ≤ ℓ * ‖x‖)
    (P : ι → Prop) [DecidablePred P] (l : List ι) (M : H →L[ℝ] H)
    (hM : ∀ w ∈ l, ¬ P w → ∀ x, E w (M x) = M (E w x))
    (m : ℕ) (hm : (l.filter fun w => decide (P w)).length ≤ m) (d : ℕ) (h : H) (hF : Far E l d h) :
    ‖(l.map K).prod (M h)‖ ≤ ℓ ^ (d - m) * ‖M h‖ :=
  norm_list_prod_le_of_far K E hℓ0 hℓ1 hE_idem hE_sa hKE hKK hK_fix hK_contr l (d - m) (M h)
    (far_of_local E hEE P l M hM m hm d h hF)

end abstract

/-! ## On their slice -/

section slice

open MeasureTheory YM Function
open YangMills.LatticeLetter YangMills.LetterCoupling YangMills.KineticDoeblin YangMills.SliceTensor

variable (G : Gauge) {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The averages over two links commute. -/
lemma avg_commute (v w : ι) : Commute (avg G v) (avg G w) := by
  by_cases hvw : v = w
  · subst hvw
    exact Commute.refl _
  · exact ContinuousLinearMap.ext fun f => step_comm G hvw 0 0 f

/-- **The count on the normalised steps**: every part of `h` on at least `d` links of the list, the product of the
normalised one-link steps contracts `h` by the one-link constant to the power `d`. -/
theorem norm_list_nstep_le_of_far {β : ℝ} (hβ : 0 ≤ β) (l : List ι) (d : ℕ) (h : Fn G ι)
    (hF : Far (avg G) l d h) :
    ‖(l.map fun v => nstep G v β).prod h‖ ≤ (1 - Real.exp (-(2 * β)) / linkZ G β) ^ d * ‖h‖ := by
  have hZ := linkZ_pos G hβ
  have hZ0 : linkZ G β ≠ 0 := hZ.ne'
  have hℓ : 0 ≤ 1 - Real.exp (-(2 * β)) / linkZ G β := by
    rw [sub_nonneg, div_le_one hZ]
    exact exp_le_linkZ G hβ
  have hℓ1 : 1 - Real.exp (-(2 * β)) / linkZ G β ≤ 1 :=
    sub_le_self _ (div_nonneg (Real.exp_pos _).le hZ.le)
  refine norm_list_prod_le_of_far (fun v => nstep G v β) (avg G) hℓ hℓ1
    (avg_idem G) (avg_sa G) ?_ ?_ ?_ ?_ l d h hF
  · -- a step commutes with an average
    intro v w
    refine ContinuousLinearMap.ext fun f => ?_
    show nstep G v β (avg G w f) = avg G w (nstep G v β f)
    unfold nstep
    rw [smul_apply, smul_apply, map_smul]
    by_cases hvw : v = w
    · subst hvw
      rw [step_avg', avg_step]
    · rw [step_comm G hvw β 0 f]
  · -- steps commute
    intro v w
    by_cases hvw : v = w
    · subst hvw
      exact Commute.refl _
    · refine ContinuousLinearMap.ext fun f => ?_
      show nstep G v β (nstep G w β f) = nstep G w β (nstep G v β f)
      unfold nstep
      simp only [smul_apply, map_smul]
      rw [step_comm G hvw β β f]
  · -- a step fixes what does not depend on its link
    intro v f
    unfold nstep
    rw [smul_apply, step_avg', smul_smul, inv_mul_cancel₀ hZ0, one_smul]
  · -- Doeblin
    intro v f hf
    have h0' : ∀ X, coordStep G v 0 f X = 0 := fun X => by
      have := DFunLike.congr_fun hf X
      exact this
    have h1 : ‖step G v β f‖ ≤ (linkZ G β - Real.exp (-(2 * β))) * ‖f‖ :=
      norm_le_of_sq_le G _ _ (sub_nonneg.mpr (exp_le_linkZ G hβ))
        (coordStep_sq_le G v hβ (Fn.continuous G f) h0')
    unfold nstep
    rw [smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hZ)]
    calc (linkZ G β)⁻¹ * ‖step G v β f‖
        ≤ (linkZ G β)⁻¹ * ((linkZ G β - Real.exp (-(2 * β))) * ‖f‖) :=
          mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hZ).le
      _ = (1 - Real.exp (-(2 * β)) / linkZ G β) * ‖f‖ := by field_simp

/-- **A word of `k` letters contracts by the one-link constant to the power `k`**, for the normalised steps over
any list of different links. -/
theorem norm_list_nstep_le_of_kernels {β : ℝ} (hβ : 0 ≤ β) (l : List ι) (hl : l.Nodup) (S : Finset ι)
    (hS : ∀ v ∈ S, v ∈ l) (h : Fn G ι) (hk : ∀ v ∈ S, avg G v h = 0) :
    ‖(l.map fun v => nstep G v β).prod h‖ ≤ (1 - Real.exp (-(2 * β)) / linkZ G β) ^ S.card * ‖h‖ :=
  norm_list_nstep_le_of_far G hβ l S.card h (far_of_kernels (avg G) (avg_commute G) l hl S hS h hk)

/-- **The count on the product of the steps over all the links**: every part of `h` on at least `d` links,
`‖P h‖ ≤ linkZ^{#links} (1 − e^{−2β}/linkZ)^d ‖h‖`, for `β ≥ 0`, in every volume. -/
theorem norm_prodOp_le_of_far {β : ℝ} (hβ : 0 ≤ β) (d : ℕ) (h : Fn G ι)
    (hF : Far (avg G) (Finset.univ : Finset ι).toList d h) :
    ‖prodOp G β h‖ ≤
      linkZ G β ^ Fintype.card ι * (1 - Real.exp (-(2 * β)) / linkZ G β) ^ d * ‖h‖ := by
  have hZ := linkZ_pos G hβ
  have hZN : 0 < linkZ G β ^ Fintype.card ι := pow_pos hZ _
  have h1 := norm_list_nstep_le_of_far G hβ (Finset.univ : Finset ι).toList d h hF
  rw [list_nstep, norm_smul, Finset.length_toList, Finset.card_univ, inv_pow,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hZN)] at h1
  have h2 := (inv_mul_le_iff₀ hZN).mp h1
  unfold prodOp
  linarith

/-- **The kinetic count on the product of the steps over all the links**: for `β ≥ 0`, in every volume, a function
with zero average over each of `k` links satisfies `‖P h‖ ≤ linkZ^{#links} (1 − e^{−2β}/linkZ)^k ‖h‖`. -/
theorem norm_prodOp_le_of_kernels {β : ℝ} (hβ : 0 ≤ β) (S : Finset ι) (h : Fn G ι)
    (hk : ∀ v ∈ S, avg G v h = 0) :
    ‖prodOp G β h‖ ≤
      linkZ G β ^ Fintype.card ι * (1 - Real.exp (-(2 * β)) / linkZ G β) ^ S.card * ‖h‖ :=
  norm_prodOp_le_of_far G hβ S.card h
    (far_of_kernels (avg G) (avg_commute G) _ (Finset.nodup_toList _) S
      (fun v _ => Finset.mem_toList.mpr (Finset.mem_univ v)) h hk)

/-! ### Multiplication by a function of few links: the potential's letter -/

/-- Multiplication by a continuous function, as a linear map of continuous functions. -/
def mulLin (g : Fn G ι) : Fn G ι →ₗ[ℝ] Fn G ι where
  toFun f := Fn.mk G (fun X => g X * f X) ((Fn.continuous G g).mul (Fn.continuous G f))
  map_add' f₁ f₂ := Fn.ext G fun X => by
    show g X * (f₁ + f₂) X = g X * f₁ X + g X * f₂ X
    rw [Fn.add_apply, mul_add]
  map_smul' c f := Fn.ext G fun X => by
    show g X * (c • f) X = c * (g X * f X)
    rw [Fn.smul_apply]
    ring

lemma norm_mulLin_le (g : Fn G ι) {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ X, |g X| ≤ C) (f : Fn G ι) :
    ‖mulLin G g f‖ ≤ C * ‖f‖ := by
  refine norm_le_of_sq_le G _ _ hC0 ?_
  rw [← integral_const_mul]
  refine integral_mono (integrable_compact _ ((Fn.continuous G _).pow 2))
    (integrable_compact _ (continuous_const.mul ((Fn.continuous G f).pow 2))) fun X => ?_
  show (g X * f X) ^ 2 ≤ C ^ 2 * f X ^ 2
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right
    (sq_le_sq' (abs_le.mp (hC X)).1 (abs_le.mp (hC X)).2) (sq_nonneg _)

/-- **Multiplication by a bounded continuous function**, as an operator on the `L²` space. -/
def mulOp (g : Fn G ι) (C : ℝ) (hC0 : 0 ≤ C) (hC : ∀ X, |g X| ≤ C) : Fn G ι →L[ℝ] Fn G ι :=
  (mulLin G g).mkContinuous C (norm_mulLin_le G g hC0 hC)

lemma mulOp_apply (g : Fn G ι) (C : ℝ) (hC0 : 0 ≤ C) (hC : ∀ X, |g X| ≤ C) (f : Fn G ι) (X : ι → G.El) :
    mulOp G g C hC0 hC f X = g X * f X := rfl

/-- Multiplication by a function that does not depend on the link `v` commutes with the average over `v`. -/
lemma avg_mulOp (g : Fn G ι) (C : ℝ) (hC0 : 0 ≤ C) (hC : ∀ X, |g X| ≤ C) (v : ι)
    (hg : ∀ (X : ι → G.El) (x : G.El), g (update X v x) = g X) (f : Fn G ι) :
    avg G v (mulOp G g C hC0 hC f) = mulOp G g C hC0 hC (avg G v f) := by
  refine Fn.ext G fun X => ?_
  show coordStep G v 0 (fun Z => g Z * f Z) X = g X * coordStep G v 0 f X
  rw [coordStep_zero_apply, coordStep_zero_apply]
  simp_rw [hg X]
  exact integral_const_mul _ _

/-- **A function of the links of `T` moves a word by at most `|T|` links.** -/
theorem far_mulOp (g : Fn G ι) (C : ℝ) (hC0 : 0 ≤ C) (hC : ∀ X, |g X| ≤ C) (T : Finset ι)
    (hg : ∀ v, v ∉ T → ∀ (X : ι → G.El) (x : G.El), g (update X v x) = g X)
    (l : List ι) (hl : l.Nodup) (d : ℕ) (h : Fn G ι) (hF : Far (avg G) l d h) :
    Far (avg G) l (d - T.card) (mulOp G g C hC0 hC h) := by
  refine far_of_local (avg G) (avg_commute G) (fun v => v ∈ T) l (mulOp G g C hC0 hC)
    (fun w _ hw x => avg_mulOp G g C hC0 hC w (hg w hw) x) T.card ?_ d h hF
  have hsub : (l.filter fun w => decide (w ∈ T)).toFinset ⊆ T := by
    intro w hw
    have := List.mem_toFinset.mp hw
    simpa using (List.mem_filter.mp this).2
  have hnd : (l.filter fun w => decide (w ∈ T)).Nodup := hl.filter _
  calc (l.filter fun w => decide (w ∈ T)).length
      = (l.filter fun w => decide (w ∈ T)).toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ ≤ T.card := Finset.card_le_card hsub

/-- **The potential's letter in the count.** Multiplying a word of `k` letters by a function of the links of `T` (a
plaquette function has `|T| = 4`) leaves a function that the product of the steps contracts by the one-link constant
to the power `k − |T|`: the potential moves a word by at most one plaquette. -/
theorem norm_prodOp_mulOp_le {β : ℝ} (hβ : 0 ≤ β) (g : Fn G ι) (C : ℝ) (hC0 : 0 ≤ C) (hC : ∀ X, |g X| ≤ C)
    (T : Finset ι) (hg : ∀ v, v ∉ T → ∀ (X : ι → G.El) (x : G.El), g (update X v x) = g X)
    (S : Finset ι) (h : Fn G ι) (hk : ∀ v ∈ S, avg G v h = 0) :
    ‖prodOp G β (mulOp G g C hC0 hC h)‖ ≤
      linkZ G β ^ Fintype.card ι * (1 - Real.exp (-(2 * β)) / linkZ G β) ^ (S.card - T.card)
        * ‖mulOp G g C hC0 hC h‖ :=
  norm_prodOp_le_of_far G hβ (S.card - T.card) _
    (far_mulOp G g C hC0 hC T hg _ (Finset.nodup_toList _) S.card h
      (far_of_kernels (avg G) (avg_commute G) _ (Finset.nodup_toList _) S
        (fun v _ => Finset.mem_toList.mpr (Finset.mem_univ v)) h hk))

end slice

/-! ## The kinetic kernel, with the temporal gauge field -/

section kinetic

open MeasureTheory YM YM.Lattice YM.Slice Function
open YangMills.LatticeLetter YangMills.PlaquetteLetter YangMills.LetterFlip YangMills.SliceTensor
open YangMills.SliceGaussLaw YangMills.KineticSlice

variable (G : Gauge) {n : Side} (a : Axis)

/-- **The form of the kinetic kernel from a bound on the product of the steps**: if `‖P h‖ ≤ c ‖h‖` for the product
`P` of the one-link steps over the links of the slice, then `Re ∬ h kin h ≤ c ∫ h²` (the proof of
`KineticSlice.kineticContraction`, with the constant left free: Cauchy–Schwarz for each temporal gauge field, and
the gauge invariance of the measure). -/
theorem kin_form_le (β : ℝ) {c : ℝ} (h : Leaf G a n → ℝ) (hh : Continuous h)
    (hP : ‖prodOp G β (Fn.mk G h hh : Fn G (Tile a n))‖ ≤ c * ‖(Fn.mk G h hh : Fn G (Tile a n))‖) :
    (∫ X, ∫ Y, (h X : ℂ) * kin G a β X Y * (h Y : ℂ) ∂(trans n G a) ∂(trans n G a)).re ≤
      c * ∫ X, h X ^ 2 ∂(trans n G a) := by
  set hF : Fn G (Tile a n) := Fn.mk G h hh with hFdef
  set P : Fn G (Tile a n) := prodOp G β hF with hPdef
  -- the form is real
  have e : ∀ X Y : Leaf G a n, (h X : ℂ) * kin G a β X Y * (h Y : ℂ) =
      ((h X * (kinR G a β X Y * h Y) : ℝ) : ℂ) := by
    intro X Y
    rw [kin_eq_ofReal]
    push_cast
    ring
  have eform : (∫ X, ∫ Y, (h X : ℂ) * kin G a β X Y * (h Y : ℂ) ∂(trans n G a) ∂(trans n G a)).re =
      ∫ X, ∫ Y, h X * (kinR G a β X Y * h Y) ∂(trans n G a) ∂(trans n G a) := by
    have e3 : ∀ X : Leaf G a n, ∫ Y, (h X : ℂ) * kin G a β X Y * (h Y : ℂ) ∂(trans n G a) =
        ((∫ Y, h X * (kinR G a β X Y * h Y) ∂(trans n G a) : ℝ) : ℂ) := by
      intro X
      simp_rw [e]
      exact integral_ofReal
    simp_rw [e3]
    have e4 : ∫ X, ((∫ Y, h X * (kinR G a β X Y * h Y) ∂(trans n G a) : ℝ) : ℂ) ∂(trans n G a) =
        ((∫ X, ∫ Y, h X * (kinR G a β X Y * h Y) ∂(trans n G a) ∂(trans n G a) : ℝ) : ℂ) :=
      integral_ofReal
    rw [e4]
    exact Complex.ofReal_re _
  -- the form as an integral over the temporal gauge field
  have hcF : Continuous fun p : Leaf G a n × Thread G a n => h p.1 * P (repaint a p.1 p.2⁻¹) :=
    (hh.comp continuous_fst).mul ((Fn.continuous G P).comp (continuous_repaint_inv G a))
  have hiF : Integrable (Function.uncurry fun (X : Leaf G a n) (u : Thread G a n) =>
      h X * P (repaint a X u⁻¹)) ((trans n G a).prod (threads n G a)) :=
    integrable_compact _ hcF
  have e2 : ∫ X, ∫ Y, h X * (kinR G a β X Y * h Y) ∂(trans n G a) ∂(trans n G a) =
      ∫ u, ∫ X, h X * P (repaint a X u⁻¹) ∂(trans n G a) ∂(threads n G a) := by
    rw [← integral_integral_swap hiF]
    refine integral_congr_ae (Filter.Eventually.of_forall fun X => ?_)
    show ∫ Y, h X * (kinR G a β X Y * h Y) ∂(trans n G a) =
      ∫ u, h X * P (repaint a X u⁻¹) ∂(threads n G a)
    rw [integral_const_mul, integral_const_mul]
    congr 1
    exact integral_kinR_mul G a β hF X
  -- Cauchy–Schwarz for each temporal gauge field, and gauge invariance of the measure
  have hpt : ∀ u : Thread G a n, ∫ X, h X * P (repaint a X u⁻¹) ∂(trans n G a) ≤ ‖hF‖ * ‖P‖ := by
    intro u
    have hcr : Continuous fun X : Leaf G a n => P (repaint a X u⁻¹) :=
      (Fn.continuous G P).comp (Continuous.comp
        (g := fun q : Leaf G a n × Thread G a n => repaint a q.1 q.2)
        (f := fun X : Leaf G a n => (X, u⁻¹)) (repaint_cont a) (by fun_prop))
    set r : Fn G (Tile a n) := Fn.mk G (fun X => P (repaint a X u⁻¹)) hcr with hrdef
    have h1 : ∫ X, h X * P (repaint a X u⁻¹) ∂(trans n G a) = inner ℝ hF r := rfl
    have h2 : ‖r‖ = ‖P‖ := by
      have hsq : ‖r‖ ^ 2 = ‖P‖ ^ 2 := by
        rw [norm_sq_eq, norm_sq_eq]
        have mp := measurePreserving_repaint (G := G) a u⁻¹
        have hP2 : Continuous fun X : Leaf G a n => P X ^ 2 := (Fn.continuous G P).pow 2
        calc ∫ X, r X ^ 2 ∂(law G (Tile a n))
            = ∫ X, (fun Z => P Z ^ 2) (repaint a X u⁻¹) ∂(trans n G a) := rfl
          _ = ∫ Z, P Z ^ 2 ∂(Measure.map (fun X : Leaf G a n => repaint a X u⁻¹) (trans n G a)) :=
              (integral_map mp.aemeasurable (by rw [mp.map_eq]; exact hP2.aestronglyMeasurable)).symm
          _ = ∫ Z, P Z ^ 2 ∂(law G (Tile a n)) := by rw [mp.map_eq]; rfl
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    rw [h1, ← h2]
    exact real_inner_le_norm hF r
  have hnorm : ‖hF‖ ^ 2 = ∫ X, h X ^ 2 ∂(trans n G a) := norm_sq_eq G hF
  rw [eform, e2]
  have hmono : ∫ u, ∫ X, h X * P (repaint a X u⁻¹) ∂(trans n G a) ∂(threads n G a) ≤
      ∫ _u : Thread G a n, ‖hF‖ * ‖P‖ ∂(threads n G a) :=
    integral_mono hiF.integral_prod_right (integrable_const _) hpt
  rw [integral_const] at hmono
  simp only [probReal_univ, one_smul] at hmono
  have hfin : ‖hF‖ * ‖P‖ ≤ ‖hF‖ * (c * ‖hF‖) := mul_le_mul_of_nonneg_left hP (norm_nonneg _)
  rw [← hnorm]
  nlinarith [hmono, hfin]

/-- **The kinetic count on the kinetic kernel**: for `β ≥ 0`, in every volume, a continuous function on the slice
with zero average over each of `k` links has `Re ∬ h kin h ≤ linkZ^{#links} (1 − e^{−2β}/linkZ)^k ∫ h²`. At `k = 1`
(zero average over one link) this already improves nothing on `kineticContraction`; the gain is the power. -/
theorem kin_form_le_of_kernels {β : ℝ} (hβ : 0 ≤ β) (S : Finset (Tile a n)) (h : Leaf G a n → ℝ)
    (hh : Continuous h) (hk : ∀ v ∈ S, avg G v (Fn.mk G h hh : Fn G (Tile a n)) = 0) :
    (∫ X, ∫ Y, (h X : ℂ) * kin G a β X Y * (h Y : ℂ) ∂(trans n G a) ∂(trans n G a)).re ≤
      linkZ G β ^ Fintype.card (Tile a n) * (1 - Real.exp (-(2 * β)) / linkZ G β) ^ S.card
        * ∫ X, h X ^ 2 ∂(trans n G a) :=
  kin_form_le G a β h hh (norm_prodOp_le_of_kernels G hβ S _ hk)

end kinetic

end YangMills.LinkCount
