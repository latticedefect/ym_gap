import YMGap.TorusPoly
import YM.Push.ABSOLUTE_SUMS.Log

/-!
# Clusters through the covering of the torus (2026-11-19)

## Where this comes from

Step 4b of the dual `ℤ/2` start (Tom: "prove both"; plan `scratch_dualstart/PLAN.md`). The Ursell term of a cluster
depends on its polymers' sizes and on their conflict pattern (`coefficient R z = mass (pot R z)`); both are kept by
the covering for clusters whose polymers lie near one site.

## What is here

* `NearC x r z`: every polymer of the cluster `z` is near `x`. `projClu`: the cluster down the covering.
* **`term_projClu`**: the Ursell term is kept, `Gas.term (Clash n) (wPoly n y) (projClu z) =
  Gas.term (Clash (2n)) (wPoly (2n) y) z`.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.TorusCover

open YM YM.Lattice Finset YangMills.Z2Torus YangMills.Animals YangMills.ClosedGas YM.Push.AbsoluteSums
open scoped Matrix Classical

variable (n : Side)

/-- Every polymer of the cluster is near `x`. -/
def NearC {m : Side} (x : Site m) (r : ℕ) (z : Ursell.Clusters (ClosedGas.Poly m)) : Prop :=
  ∀ i, Near x r (z.2 i)

/-- **A cluster near a site, down the covering.** -/
def projClu {x : Site (2 * n)} {r : ℕ} (h2r : 2 * r + 4 < n.val) (z : Ursell.Clusters (ClosedGas.Poly (2 * n)))
    (hz : NearC x r z) : Ursell.Clusters (ClosedGas.Poly n) :=
  ⟨z.1, fun i => projPoly n h2r (z.2 i) (hz i)⟩

lemma pot_projClu {x : Site (2 * n)} {r : ℕ} (h2r : 2 * r + 4 < n.val) (z : Ursell.Clusters (ClosedGas.Poly (2 * n)))
    (hz : NearC x r z) : Ursell.pot (Clash n) (projClu n h2r z hz).2 = Ursell.pot (Clash (2 * n)) z.2 := by
  apply Finset.ext
  intro e
  refine (Ursell.potential_mem (Clash n) _ e).trans (Iff.trans ?_ (Ursell.potential_mem (Clash (2 * n)) z.2 e).symm)
  refine and_congr Iff.rfl ?_
  refine forall₂_congr fun i _ => forall₂_congr fun j _ => imp_congr_right fun _ => ?_
  exact (clash_proj_iff n h2r (hz i) (hz j)).symm

/-- **The Ursell term is kept by the covering.** -/
theorem term_projClu (y : ℝ) {x : Site (2 * n)} {r : ℕ} (h2r : 2 * r + 4 < n.val)
    (z : Ursell.Clusters (ClosedGas.Poly (2 * n))) (hz : NearC x r z) :
    Gas.term (Clash n) (wPoly n y) (projClu n h2r z hz) = Gas.term (Clash (2 * n)) (wPoly (2 * n) y) z := by
  unfold Gas.term Ursell.coefficient
  rw [pot_projClu]
  congr 2
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [wPoly, projClu, card_projPoly]

/-- **A cluster near the image of a site, up the covering.** -/
def liftClu {x : Site (2 * n)} {r : ℕ} (h2r : 2 * r + 4 < n.val) (w : Ursell.Clusters (ClosedGas.Poly n))
    (hw : NearC (proj n x) r w) : Ursell.Clusters (ClosedGas.Poly (2 * n)) :=
  ⟨w.1, fun i => liftPoly n h2r (w.2 i) (hw i)⟩

lemma nearC_lift {x : Site (2 * n)} {r : ℕ} (h2r : 2 * r + 4 < n.val) (w : Ursell.Clusters (ClosedGas.Poly n))
    (hw : NearC (proj n x) r w) : NearC x r (liftClu n h2r w hw) := fun i => near_lift n h2r (w.2 i) (hw i)

lemma nearC_proj {x : Site (2 * n)} {r : ℕ} (h2r : 2 * r + 4 < n.val) (z : Ursell.Clusters (ClosedGas.Poly (2 * n)))
    (hz : NearC x r z) : NearC (proj n x) r (projClu n h2r z hz) := fun i => near_proj n (hz i)

theorem projClu_liftClu {x : Site (2 * n)} {r : ℕ} (h2r : 2 * r + 4 < n.val) (w : Ursell.Clusters (ClosedGas.Poly n))
    (hw : NearC (proj n x) r w) : projClu n h2r (liftClu n h2r w hw) (nearC_lift n h2r w hw) = w := by
  obtain ⟨m, w⟩ := w
  simp only [projClu, liftClu]
  congr 1
  funext i
  exact projPoly_liftPoly n h2r (w i) (hw i)

theorem liftClu_projClu {x : Site (2 * n)} {r : ℕ} (h2r : 2 * r + 4 < n.val)
    (z : Ursell.Clusters (ClosedGas.Poly (2 * n))) (hz : NearC x r z) :
    liftClu n h2r (projClu n h2r z hz) (nearC_proj n h2r z hz) = z := by
  obtain ⟨m, z⟩ := z
  simp only [projClu, liftClu]
  congr 1
  funext i
  exact liftPoly_projPoly n h2r (z i) (hz i)

/-- The faces of a cluster. -/
def facesC {m : Side} (z : Ursell.Clusters (ClosedGas.Poly m)) : Finset (Face (Per m)) :=
  univ.biUnion fun i => (z.2 i).1

lemma facesC_proj {x : Site (2 * n)} {r : ℕ} (h2r : 2 * r + 4 < n.val) (z : Ursell.Clusters (ClosedGas.Poly (2 * n)))
    (hz : NearC x r z) : facesC (projClu n h2r z hz) = (facesC z).image (projF n) := by
  ext q
  simp only [facesC, projClu, projPoly, mem_biUnion, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨i, p, hp, rfl⟩; exact ⟨p, ⟨i, hp⟩, rfl⟩
  · rintro ⟨p, ⟨i, hp⟩, rfl⟩; exact ⟨i, p, hp, rfl⟩

lemma facesC_near {x : Site (2 * n)} {r : ℕ} {z : Ursell.Clusters (ClosedGas.Poly (2 * n))} (hz : NearC x r z) :
    ∀ p ∈ facesC z, separation x p.1 ≤ r := by
  intro p hp
  obtain ⟨i, -, hi⟩ := mem_biUnion.mp hp
  exact hz i p hi

lemma card_facesC_proj {x : Site (2 * n)} {r : ℕ} (h2r : 2 * r + 4 < n.val)
    (z : Ursell.Clusters (ClosedGas.Poly (2 * n))) (hz : NearC x r z) :
    (facesC (projClu n h2r z hz)).card = (facesC z).card := by
  rw [facesC_proj]
  refine card_image_of_injOn fun p hp p' hp' he => projF_inj n ?_ he
  have := facesC_near n hz p hp; have := facesC_near n hz p' hp'
  have := separation_triangle p.1 x p'.1
  rw [separation_comm p.1 x] at this
  omega

lemma mem_facesC_proj {x : Site (2 * n)} {r : ℕ} (h2r : 2 * r + 4 < n.val)
    (z : Ursell.Clusters (ClosedGas.Poly (2 * n))) (hz : NearC x r z) {f : Face (Per (2 * n))}
    (hf : separation x f.1 ≤ r) : projF n f ∈ facesC (projClu n h2r z hz) ↔ f ∈ facesC z := by
  rw [facesC_proj]
  constructor
  · intro h
    obtain ⟨p, hp, he⟩ := mem_image.mp h
    have := facesC_near n hz p hp
    have := separation_triangle p.1 x f.1
    rw [separation_comm p.1 x] at this
    rwa [projF_inj n (by omega) he] at hp
  · intro h; exact mem_image_of_mem _ h

end YangMills.TorusCover
