import YMGap.TorusCover

/-!
# Polymers through the covering of the torus (2026-11-19)

## Where this comes from

Step 4b of the dual `ℤ/2` start (Tom: "prove both"; plan `scratch_dualstart/PLAN.md`). A polymer of the torus of side
`2n` whose faces lie near a site goes down the covering to a polymer of the torus of side `n`, and back; conflicts are
kept both ways.

## What is here

* `Near x r γ`: every face of `γ` has its base site within `r` of `x`.
* **`projPoly`**, **`liftPoly`**: the polymer down and up (`2r + 4 < n`); `projPoly_liftPoly`, `liftPoly_projPoly`;
  `card_projPoly`.
* **`clash_proj_iff`**: two polymers near `x` conflict exactly when their images do. `liftF_eq_liftS`, `near_lift`.

## Not yet

The bijection of clusters near a face, the remainder of clusters that are not near, and the assembly (plan, step 4).
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.TorusCover

open YM YM.Lattice Finset YangMills.Z2Torus YangMills.Animals YangMills.ClosedGas
open scoped Matrix

variable (n : Side)

/-- Every face of the polymer has its base site within `r` of `x`. -/
def Near {m : Side} (x : Site m) (r : ℕ) (γ : ClosedGas.Poly m) : Prop := ∀ p ∈ γ.1, separation x p.1 ≤ r

lemma near_proj {x : Site (2 * n)} {r : ℕ} {γ : ClosedGas.Poly (2 * n)} (h : Near x r γ) :
    ∀ q ∈ γ.1.image (projF n), separation (proj n x) q.1 ≤ r := by
  intro q hq
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
  exact (sep_proj_le n _ _).trans (h p hp)

/-- **A polymer near a site, down the covering.** -/
def projPoly {x : Site (2 * n)} {r : ℕ} (h2r : 2 * r + 4 < n.val) (γ : ClosedGas.Poly (2 * n)) (h : Near x r γ) : ClosedGas.Poly n :=
  ⟨γ.1.image (projF n), by
    obtain ⟨p, hp⟩ := γ.2.1; exact ⟨_, mem_image_of_mem _ hp⟩,
   by
    intro q hq q' hq'
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
    obtain ⟨p', hp', rfl⟩ := mem_image.mp hq'
    have hc := γ.2.2.1 p hp p' hp'
    induction hc with
    | refl => exact Relation.ReflTransGen.refl
    | @tail a b _ hab ih =>
      exact (ih hab.2.1 (mem_image_of_mem _ hab.2.1)).tail
        ⟨adj_proj n (by omega) hab.1, mem_image_of_mem _ hab.2.1, mem_image_of_mem _ hab.2.2⟩,
   closed_proj n h h2r γ.2.2.2⟩

lemma card_projPoly {x : Site (2 * n)} {r : ℕ} (h2r : 2 * r + 4 < n.val) (γ : ClosedGas.Poly (2 * n)) (h : Near x r γ) :
    (projPoly n h2r γ h).1.card = γ.1.card := by
  refine card_image_of_injOn fun p hp p' hp' he => projF_inj n ?_ he
  calc separation p.1 p'.1 ≤ separation p.1 x + separation x p'.1 := separation_triangle _ _ _
    _ ≤ r + r := by rw [separation_comm]; exact add_le_add (h p hp) (h p' hp')
    _ < n.val := by omega

lemma liftF_eq_liftS {x : Site (2 * n)} {r : ℕ} (h2r : 2 * r + 4 < n.val) {a b : Face (Per n)}
    (ha : separation (proj n x) a.1 ≤ r) (hb : separation (proj n x) b.1 ≤ r) (hab : separation a.1 b.1 ≤ 1) :
    liftF n (liftS n x a) b = liftS n x b := by
  refine projF_inj n ?_ (by rw [projF_liftF, projF_liftS])
  have e1 : separation (liftF n (liftS n x a) b).1 (liftS n x a).1 = separation a.1 b.1 := by
    rw [separation_comm, liftF, sep_liftAt]; simp [liftS, proj_liftAt]
  have e2 : separation (liftS n x a).1 x = separation (proj n x) a.1 := by rw [separation_comm, liftS, sep_liftAt]
  have e3 : separation x (liftS n x b).1 = separation (proj n x) b.1 := by rw [liftS, sep_liftAt]
  have t1 := separation_triangle (liftF n (liftS n x a) b).1 (liftS n x a).1 (liftS n x b).1
  have t2 := separation_triangle (liftS n x a).1 x (liftS n x b).1
  omega

/-- **A polymer near the image of a site, up the covering.** -/
def liftPoly {x : Site (2 * n)} {r : ℕ} (h2r : 2 * r + 4 < n.val) (γ : ClosedGas.Poly n)
    (h : ∀ p ∈ γ.1, separation (proj n x) p.1 ≤ r) : ClosedGas.Poly (2 * n) :=
  ⟨γ.1.image (liftS n x), by
    obtain ⟨p, hp⟩ := γ.2.1; exact ⟨_, mem_image_of_mem _ hp⟩,
   by
    intro q hq q' hq'
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
    obtain ⟨p', hp', rfl⟩ := mem_image.mp hq'
    have hc := γ.2.2.1 p hp p' hp'
    induction hc with
    | refl => exact Relation.ReflTransGen.refl
    | @tail a b _ hab ih =>
      have hadj : Adj (2 * n) (liftS n x a) (liftS n x b) := by
        have := adj_lift n (by omega) (p := liftS n x a) (p' := b) (by rw [projF_liftS]; exact hab.1)
        rwa [liftF_eq_liftS n h2r (h a hab.2.1) (h b hab.2.2) (sep_adj n hab.1)] at this
      exact (ih hab.2.1 (mem_image_of_mem _ hab.2.1)).tail
        ⟨hadj, mem_image_of_mem _ hab.2.1, mem_image_of_mem _ hab.2.2⟩,
   closed_lift n h h2r γ.2.2.2⟩

lemma near_lift {x : Site (2 * n)} {r : ℕ} (h2r : 2 * r + 4 < n.val) (γ : ClosedGas.Poly n)
    (h : ∀ p ∈ γ.1, separation (proj n x) p.1 ≤ r) : Near x r (liftPoly n h2r γ h) := by
  intro q hq
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
  rw [liftS, sep_liftAt]; exact h p hp

theorem projPoly_liftPoly {x : Site (2 * n)} {r : ℕ} (h2r : 2 * r + 4 < n.val) (γ : ClosedGas.Poly n)
    (h : ∀ p ∈ γ.1, separation (proj n x) p.1 ≤ r) :
    projPoly n h2r (liftPoly n h2r γ h) (near_lift n h2r γ h) = γ := by
  apply Subtype.ext
  show (γ.1.image (liftS n x)).image (projF n) = γ.1
  rw [image_image]
  conv_rhs => rw [← image_id (s := γ.1)]
  exact image_congr fun p _ => projF_liftS n x p

theorem liftPoly_projPoly {x : Site (2 * n)} {r : ℕ} (h2r : 2 * r + 4 < n.val) (γ : ClosedGas.Poly (2 * n))
    (h : Near x r γ) : liftPoly n h2r (projPoly n h2r γ h) (near_proj n h) = γ := by
  apply Subtype.ext
  show (γ.1.image (projF n)).image (liftS n x) = γ.1
  rw [image_image]
  conv_rhs => rw [← image_id (s := γ.1)]
  refine image_congr fun p hp => ?_
  show (liftAt n x (proj n p.1), p.2) = p
  rw [liftAt_proj n (by have := h p hp; omega)]

/-- **Two polymers near a site conflict exactly when their images do.** -/
theorem clash_proj_iff {x : Site (2 * n)} {r : ℕ} (h2r : 2 * r + 4 < n.val) {γ γ' : ClosedGas.Poly (2 * n)}
    (h : Near x r γ) (h' : Near x r γ') :
    Clash (2 * n) γ γ' ↔ Clash n (projPoly n h2r γ h) (projPoly n h2r γ' h') := by
  have hsep : ∀ p ∈ γ.1, ∀ p' ∈ γ'.1, separation p.1 p'.1 < n.val := fun p hp p' hp' => by
    have := separation_triangle p.1 x p'.1
    rw [separation_comm p.1 x] at this
    have := h p hp; have := h' p' hp'; omega
  constructor
  · rintro ⟨p, hp, p', hp', hc⟩
    refine ⟨projF n p, mem_image_of_mem _ hp, projF n p', mem_image_of_mem _ hp', ?_⟩
    rcases hc with he | ha
    · exact Or.inl (by rw [he])
    · exact Or.inr (adj_proj n (by omega) ha)
  · rintro ⟨q, hq, q', hq', hc⟩
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
    obtain ⟨p', hp', rfl⟩ := mem_image.mp hq'
    refine ⟨p, hp, p', hp', ?_⟩
    rcases hc with he | ha
    · exact Or.inl (projF_inj n (hsep p hp p' hp') he)
    · right
      have h1 := adj_lift n (by omega) ha
      have h2 : liftF n p (projF n p') = p' := by
        refine projF_inj n ?_ (projF_liftF n p (projF n p'))
        have e1 : separation (liftF n p (projF n p')).1 p.1 = separation (proj n p.1) (proj n p'.1) := by
          rw [separation_comm, liftF, sep_liftAt]; rfl
        have e2 : separation (proj n p.1) (proj n p'.1) ≤ 1 := sep_adj n ha
        have t := separation_triangle (liftF n p (projF n p')).1 p.1 p'.1
        have := h p hp; have := h' p' hp'
        have := separation_triangle p.1 x p'.1
        rw [separation_comm p.1 x] at this
        omega
      rwa [h2] at h1

end YangMills.TorusCover
