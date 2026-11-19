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

end YangMills.TorusCover
