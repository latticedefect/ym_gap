import YMGap.TimeCoverPoly

/-!
# Clusters through the time covering, and the clusters that reach far in time (2026-11-20)

## Where this comes from

Step (D3) of `scratch_z2sectors/PLAN.md`, its second and third stages. `TimeCoverPoly` has the covering
`XSite x' → XSite x` of a torus whose time period is a multiple of the base's, and the polymers within a time window
down and up it. Here: the clusters of the unsigned gas (`G(0)`), split by the face they are rooted at, as in
`DualStart` (the cubic analogue, fibre `16`); the near part goes down the covering with its term, and the far part is
paid from the activities themselves, as in `SignedTail`.

## What is proved

* `wY u y` (`γ ↦ y^{|γ|}`), `NearC`, `projClu`, **`term_projClu`** (the Ursell term is kept), `liftClu`,
  `projClu_liftClu`, `liftClu_projClu`, `facesC`, `card_facesC_proj`, `mem_facesC_proj`.
* `termY`, `share`, `Anear`, `Bfar`; **`logSum_split`**: `Gas.logSum = ∑_f (Anear f + Bfar f)`.
* `nearEquiv`, **`anear_proj`**: `Anear x' f = Anear x (projF f)`; `fibK`, `card_fibre`, `sum_projF`,
  **`sum_anear_eq`**: `∑_f Anear x' f = fibK · ∑_g Anear x g`; `card_xsite_eq`: `|XSite x'| = fibK · |XSite x|`.
* **`reach_faces`**: in a cluster with a nonzero Ursell coefficient, two faces `f`, `p` give
  `td f p + 1 ≤ |faces of the cluster|` (the conflict graph is connected, adjacent and conflicting faces are at time
  distance at most one).
* `term_le_ratio`: `‖term_y z‖ ≤ (y/t)^k ‖term_t z‖` when the cluster has at least `k` faces.
* **`abs_sum_bfar_le`**: `|∑_f Bfar f| ≤ (y/t)^{r+2} C` whenever `C` is a budget of `∑ ‖term_t‖`.

## How

A cluster through `f` that is not within time distance `r` of `f` holds a face `p` with `td f p > r`; its faces are
linked by steps of time distance at most one, so it has at least `r + 2` faces, and its activity
`∏ y^{|γ_i|} = y^{Σ |γ_i|}` pays `(y/t)^{r+2}` against the activity at `t`. The shares of a cluster over its faces add
up to its term, so the far shares over all faces are bounded by the cluster sum at `t`, their `Gas.absolute`.

## Not here

The assembly on `(M; n, n, n)` and `(2M; n, n, n)`: `TimeCover`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.TimeCover

open YM YM.Lattice Finset Matrix Relation
open YangMills.TorusLattice YangMills.SectorCycles YangMills.SignedGas YangMills.SignedGasReady
open YangMills.Z2Torus YM.Push.AbsoluteSums
open scoped Classical

/-- The unsigned activity `y^{|γ|}` on the torus with periods `u`. -/
def wY (u : Axis → Side) (y : ℝ) (γ : Poly (xd2 u)) : ℝ := y ^ γ.1.card

lemma activity_zero_eq (u : Axis → Side) (y : ℝ) : activity (xd2 u) y 0 = wY u y :=
  funext (activity_zero u y)

/-- Every polymer of the cluster is within time distance `r` of `s`. -/
def NearC {u : Axis → Side} (s : XSite u) (r : ℕ) (z : Ursell.Clusters (Poly (xd2 u))) : Prop :=
  ∀ i, Near s r (z.2 i)

/-- The faces of a cluster. -/
def facesC {u : Axis → Side} (z : Ursell.Clusters (Poly (xd2 u))) : Finset (XFace u) :=
  univ.biUnion fun i => (z.2 i).1

section Cover

variable {x x' : Axis → Side} (H : TimeCov x x')

/-- **A cluster within a time window, down the covering.** -/
def projClu {s : XSite x'} {r : ℕ} (h2r : 2 * r + 4 < (x timeAxis : ℕ)) (z : Ursell.Clusters (Poly (xd2 x')))
    (hz : NearC s r z) : Ursell.Clusters (Poly (xd2 x)) :=
  ⟨z.1, fun i => projPoly H h2r (z.2 i) (hz i)⟩

lemma pot_projClu {s : XSite x'} {r : ℕ} (h2r : 2 * r + 4 < (x timeAxis : ℕ)) (z : Ursell.Clusters (Poly (xd2 x')))
    (hz : NearC s r z) : Ursell.pot (Clash (xd2 x)) (projClu H h2r z hz).2 = Ursell.pot (Clash (xd2 x')) z.2 := by
  apply Finset.ext
  intro e
  refine (Ursell.potential_mem (Clash (xd2 x)) _ e).trans
    (Iff.trans ?_ (Ursell.potential_mem (Clash (xd2 x')) z.2 e).symm)
  refine and_congr Iff.rfl ?_
  refine forall₂_congr fun i _ => forall₂_congr fun j _ => imp_congr_right fun _ => ?_
  exact (clash_proj_iff H h2r (hz i) (hz j)).symm

/-- **The Ursell term is kept by the covering.** -/
theorem term_projClu (y : ℝ) {s : XSite x'} {r : ℕ} (h2r : 2 * r + 4 < (x timeAxis : ℕ))
    (z : Ursell.Clusters (Poly (xd2 x'))) (hz : NearC s r z) :
    Gas.term (Clash (xd2 x)) (wY x y) (projClu H h2r z hz) = Gas.term (Clash (xd2 x')) (wY x' y) z := by
  unfold Gas.term Ursell.coefficient
  rw [pot_projClu]
  congr 2
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [wY, projClu, card_projPoly]

/-- **A cluster within a time window of the image of a site, up the covering.** -/
def liftClu {s : XSite x'} {r : ℕ} (h2r : 2 * r + 4 < (x timeAxis : ℕ)) (w : Ursell.Clusters (Poly (xd2 x)))
    (hw : NearC (proj H s) r w) : Ursell.Clusters (Poly (xd2 x')) :=
  ⟨w.1, fun i => liftPoly H h2r (w.2 i) (hw i)⟩

lemma nearC_lift {s : XSite x'} {r : ℕ} (h2r : 2 * r + 4 < (x timeAxis : ℕ)) (w : Ursell.Clusters (Poly (xd2 x)))
    (hw : NearC (proj H s) r w) : NearC s r (liftClu H h2r w hw) := fun i => near_lift H h2r (w.2 i) (hw i)

lemma nearC_proj {s : XSite x'} {r : ℕ} (h2r : 2 * r + 4 < (x timeAxis : ℕ)) (z : Ursell.Clusters (Poly (xd2 x')))
    (hz : NearC s r z) : NearC (proj H s) r (projClu H h2r z hz) := fun i => near_proj H (hz i)

theorem projClu_liftClu {s : XSite x'} {r : ℕ} (h2r : 2 * r + 4 < (x timeAxis : ℕ))
    (w : Ursell.Clusters (Poly (xd2 x))) (hw : NearC (proj H s) r w) :
    projClu H h2r (liftClu H h2r w hw) (nearC_lift H h2r w hw) = w := by
  obtain ⟨m, w⟩ := w
  simp only [projClu, liftClu]
  congr 1
  funext i
  exact projPoly_liftPoly H h2r (w i) (hw i)

theorem liftClu_projClu {s : XSite x'} {r : ℕ} (h2r : 2 * r + 4 < (x timeAxis : ℕ))
    (z : Ursell.Clusters (Poly (xd2 x'))) (hz : NearC s r z) :
    liftClu H h2r (projClu H h2r z hz) (nearC_proj H h2r z hz) = z := by
  obtain ⟨m, z⟩ := z
  simp only [projClu, liftClu]
  congr 1
  funext i
  exact liftPoly_projPoly H h2r (z i) (hz i)

lemma facesC_proj {s : XSite x'} {r : ℕ} (h2r : 2 * r + 4 < (x timeAxis : ℕ)) (z : Ursell.Clusters (Poly (xd2 x')))
    (hz : NearC s r z) : facesC (projClu H h2r z hz) = (facesC z).image (projF H) := by
  ext q
  simp only [facesC, projClu, projPoly, mem_biUnion, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨i, p, hp, rfl⟩; exact ⟨p, ⟨i, hp⟩, rfl⟩
  · rintro ⟨p, ⟨i, hp⟩, rfl⟩; exact ⟨i, p, hp, rfl⟩

lemma facesC_near {u : Axis → Side} {s : XSite u} {r : ℕ} {z : Ursell.Clusters (Poly (xd2 u))}
    (hz : NearC s r z) : ∀ p ∈ facesC z, td s p.1 ≤ r := by
  intro p hp
  obtain ⟨i, -, hi⟩ := mem_biUnion.mp hp
  exact hz i p hi

lemma card_facesC_proj {s : XSite x'} {r : ℕ} (h2r : 2 * r + 4 < (x timeAxis : ℕ))
    (z : Ursell.Clusters (Poly (xd2 x'))) (hz : NearC s r z) :
    (facesC (projClu H h2r z hz)).card = (facesC z).card := by
  rw [facesC_proj]
  refine card_image_of_injOn fun p hp p' hp' he => projF_inj H ?_ he
  have := facesC_near hz p hp; have := facesC_near hz p' hp'
  have := td_triangle p.1 s p'.1
  rw [td_comm p.1 s] at this
  omega

lemma mem_facesC_proj {s : XSite x'} {r : ℕ} (h2r : 2 * r + 4 < (x timeAxis : ℕ))
    (z : Ursell.Clusters (Poly (xd2 x'))) (hz : NearC s r z) {f : XFace x'} (hf : td s f.1 ≤ r) :
    projF H f ∈ facesC (projClu H h2r z hz) ↔ f ∈ facesC z := by
  rw [facesC_proj]
  constructor
  · intro h
    obtain ⟨p, hp, he⟩ := mem_image.mp h
    have := facesC_near hz p hp
    have := td_triangle p.1 s f.1
    rw [td_comm p.1 s] at this
    rwa [projF_inj H (by omega) he] at hp
  · intro h; exact mem_image_of_mem _ h

end Cover

/-! ## The split over faces -/

section Split

variable (u : Axis → Side)

/-- The cluster term of the unsigned gas at `y`. -/
def termY (y : ℝ) (z : Ursell.Clusters (Poly (xd2 u))) : ℝ := Gas.term (Clash (xd2 u)) (wY u y) z

/-- The share of a cluster's term at one of its faces, when `P` holds of the cluster. -/
def share (y : ℝ) (P : Ursell.Clusters (Poly (xd2 u)) → Prop) (z : Ursell.Clusters (Poly (xd2 u))) : ℝ :=
  if P z then termY u y z / (facesC z).card else 0

/-- The share, rooted at the face `f`, of the clusters within time distance `r` of `f`. -/
def Anear (y : ℝ) (r : ℕ) (f : XFace u) : ℝ := ∑' z, share u y (fun z => NearC f.1 r z ∧ f ∈ facesC z) z

/-- The share, rooted at the face `f`, of the clusters through `f` that are not within time distance `r`. -/
def Bfar (y : ℝ) (r : ℕ) (f : XFace u) : ℝ := ∑' z, share u y (fun z => ¬ NearC f.1 r z ∧ f ∈ facesC z) z

variable {u}

lemma facesC_nonempty (z : Ursell.Clusters (Poly (xd2 u))) : (facesC z).Nonempty := by
  obtain ⟨p, hp⟩ := (z.2 none).2.1
  exact ⟨p, mem_biUnion.mpr ⟨none, mem_univ _, hp⟩⟩

lemma share_le (y : ℝ) (P : Ursell.Clusters (Poly (xd2 u)) → Prop) (z : Ursell.Clusters (Poly (xd2 u))) :
    ‖share u y P z‖ ≤ ‖termY u y z‖ := by
  unfold share
  split_ifs
  · rw [norm_div]
    have h1 : (1 : ℝ) ≤ ‖((facesC z).card : ℝ)‖ := by
      rw [Real.norm_natCast]; exact_mod_cast card_pos.mpr (facesC_nonempty z)
    exact div_le_self (norm_nonneg _) h1
  · simp

lemma summable_share {y : ℝ} (hs : Summable fun z => ‖termY u y z‖) (P : Ursell.Clusters (Poly (xd2 u)) → Prop) :
    Summable fun z => ‖share u y P z‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun z => share_le y P z) hs

/-- A cluster's term is the sum of its shares over its faces. -/
lemma termY_eq_sum (y : ℝ) (z : Ursell.Clusters (Poly (xd2 u))) :
    termY u y z = ∑ f, share u y (fun z => f ∈ facesC z) z := by
  have hc : ((facesC z).card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr (facesC_nonempty z)).ne'
  have hout : ∀ f ∈ (univ : Finset (XFace u)), f ∉ facesC z → share u y (fun z => f ∈ facesC z) z = 0 :=
    fun f _ hf => by simp [share, hf]
  have hin : ∀ f ∈ facesC z, share u y (fun z => f ∈ facesC z) z = termY u y z / (facesC z).card :=
    fun f hf => by simp [share, hf]
  rw [← Finset.sum_subset (subset_univ (facesC z)) hout, Finset.sum_congr rfl hin, sum_const, nsmul_eq_mul]
  field_simp

lemma share_split (y : ℝ) (r : ℕ) (f : XFace u) (z : Ursell.Clusters (Poly (xd2 u))) :
    share u y (fun z => f ∈ facesC z) z
      = share u y (fun z => NearC f.1 r z ∧ f ∈ facesC z) z
        + share u y (fun z => ¬ NearC f.1 r z ∧ f ∈ facesC z) z := by
  by_cases hf : f ∈ facesC z <;> by_cases hn : NearC f.1 r z <;> simp [share, hf, hn]

/-- **The cluster sum split over the faces**: `Gas.logSum = ∑_f (Anear f + Bfar f)`. -/
theorem logSum_split {y : ℝ} (hs : Summable fun z => ‖termY u y z‖) (r : ℕ) :
    Gas.logSum (Clash (xd2 u)) (wY u y) = ∑ f, (Anear u y r f + Bfar u y r f) := by
  have hsum := fun P => (summable_share hs P).of_norm
  have e1 : Gas.logSum (Clash (xd2 u)) (wY u y) = ∑' z, ∑ f, share u y (fun z => f ∈ facesC z) z :=
    tsum_congr (termY_eq_sum y)
  have e2 : ∑' z, ∑ f, share u y (fun z => f ∈ facesC z) z = ∑ f, ∑' z, share u y (fun z => f ∈ facesC z) z :=
    Summable.tsum_finsetSum fun f _ => hsum (fun z => f ∈ facesC z)
  have e3 : ∀ f, ∑' z, share u y (fun z => f ∈ facesC z) z = Anear u y r f + Bfar u y r f := fun f =>
    (tsum_congr (share_split y r f)).trans
      (Summable.tsum_add (hsum (fun z => NearC f.1 r z ∧ f ∈ facesC z))
        (hsum (fun z => ¬ NearC f.1 r z ∧ f ∈ facesC z)))
  rw [e1, e2]
  exact sum_congr rfl fun f _ => e3 f

/-- A share sum is the sum over the clusters where `P` holds. -/
lemma tsum_share (y : ℝ) (P : Ursell.Clusters (Poly (xd2 u)) → Prop) :
    ∑' z, share u y P z = ∑' z : {z // P z}, termY u y z.1 / (facesC z.1).card := by
  have h : share u y P = Set.indicator {z | P z} (fun z => termY u y z / (facesC z).card) := by
    funext z
    by_cases hz : P z
    · rw [Set.indicator_of_mem (show z ∈ {z | P z} from hz)]; simp [share, hz]
    · rw [Set.indicator_of_notMem (show z ∉ {z | P z} from hz)]; simp [share, hz]
  rw [h, ← _root_.tsum_subtype]
  rfl

end Split

/-! ## The near part through the covering -/

section Near

variable {x x' : Axis → Side} (H : TimeCov x x')

/-- **The clusters near a face, down and up the covering.** -/
def nearEquiv {r : ℕ} (h2r : 2 * r + 4 < (x timeAxis : ℕ)) (f : XFace x') :
    {z : Ursell.Clusters (Poly (xd2 x')) // NearC f.1 r z ∧ f ∈ facesC z} ≃
      {w : Ursell.Clusters (Poly (xd2 x)) // NearC (projF H f).1 r w ∧ projF H f ∈ facesC w} where
  toFun z := ⟨projClu H h2r z.1 z.2.1, nearC_proj H h2r z.1 z.2.1,
    (mem_facesC_proj H h2r z.1 z.2.1 (by rw [td_self]; exact Nat.zero_le _)).mpr z.2.2⟩
  invFun w := ⟨liftClu H (s := f.1) h2r w.1 w.2.1, nearC_lift H (s := f.1) h2r w.1 w.2.1, by
    have h := w.2.2
    rw [← projClu_liftClu H (s := f.1) h2r w.1 w.2.1] at h
    exact (mem_facesC_proj H h2r _ (nearC_lift H (s := f.1) h2r w.1 w.2.1)
      (by rw [td_self]; exact Nat.zero_le _)).mp h⟩
  left_inv z := Subtype.ext (liftClu_projClu H h2r z.1 z.2.1)
  right_inv w := Subtype.ext (projClu_liftClu H (s := f.1) h2r w.1 w.2.1)

/-- **The near share is kept by the covering**: `Anear x' f = Anear x (projF f)`. -/
theorem anear_proj (y : ℝ) {r : ℕ} (h2r : 2 * r + 4 < (x timeAxis : ℕ)) (f : XFace x') :
    Anear x' y r f = Anear x y r (projF H f) := by
  unfold Anear
  rw [tsum_share, tsum_share]
  refine Eq.trans ?_ ((nearEquiv H h2r f).tsum_eq fun w => termY x y w.1 / (facesC w.1).card)
  refine tsum_congr fun z => ?_
  show termY x' y z.1 / (facesC z.1).card
    = termY x y (projClu H h2r z.1 z.2.1) / (facesC (projClu H h2r z.1 z.2.1)).card
  rw [card_facesC_proj]
  unfold termY
  rw [term_projClu]

/-- The covering as an additive map. -/
def projHom : XSite x' →+ XSite x where
  toFun := proj H
  map_zero' := proj_zero H
  map_add' := proj_add H

/-- The number of points in each fibre of the covering. -/
def fibK : ℕ := #{s : XSite x' | proj H s = 0}

/-- Each fibre of the covering has `fibK` points. -/
lemma card_fibre (y : XSite x) : #{s : XSite x' | proj H s = y} = fibK H :=
  AddMonoidHom.card_fiber_eq_of_mem_range (projHom H) ⟨_, proj_liftV H y⟩ ⟨_, proj_liftV H 0⟩

/-- `|XSite x'| = fibK · |XSite x|`. -/
lemma card_xsite_eq : Fintype.card (XSite x') = fibK H * Fintype.card (XSite x) := by
  have htot : #(univ : Finset (XSite x')) = ∑ y : XSite x, #{s : XSite x' | proj H s = y} :=
    card_eq_sum_card_fiberwise fun s _ => mem_univ _
  rw [sum_congr rfl fun y _ => card_fibre H y, sum_const, card_univ, card_univ, smul_eq_mul] at htot
  rw [htot, mul_comm]

lemma sum_comp_proj (h : XSite x → ℝ) : ∑ s : XSite x', h (proj H s) = (fibK H : ℝ) * ∑ y, h y := by
  rw [Finset.sum_comp h (proj H), image_univ_of_surjective fun y => ⟨_, proj_liftV H y⟩, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [card_fibre, nsmul_eq_mul]

/-- **A sum over the faces of the cover through the covering is `fibK` times the sum below.** -/
theorem sum_projF (h : XFace x → ℝ) : ∑ f : XFace x', h (projF H f) = (fibK H : ℝ) * ∑ g, h g := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  exact sum_comp_proj H fun y => ∑ q, h (y, q)

/-- **The near parts add up through the covering**: `∑_f Anear x' f = fibK · ∑_g Anear x g`. -/
theorem sum_anear_eq (y : ℝ) {r : ℕ} (h2r : 2 * r + 4 < (x timeAxis : ℕ)) :
    ∑ f : XFace x', Anear x' y r f = (fibK H : ℝ) * ∑ g, Anear x y r g := by
  rw [← sum_projF H (Anear x y r)]
  exact sum_congr rfl fun f _ => anear_proj H y h2r f

end Near

/-! ## The clusters that reach far in time -/

section Far

variable {u : Axis → Side}

/-- **A set of faces linked by steps of time distance at most one, holding `a` and `b`, has at least
`td a b + 1` faces.** -/
theorem card_ge_td {U : Finset (XFace u)} {a b : XFace u} (ha : a ∈ U)
    (hab : ReflTransGen (fun p q : XFace u => p ∈ U ∧ q ∈ U ∧ td p.1 q.1 ≤ 1) a b) :
    td a.1 b.1 + 1 ≤ U.card := by
  have hval : ∀ v, ReflTransGen (fun p q : XFace u => p ∈ U ∧ q ∈ U ∧ td p.1 q.1 ≤ 1) a v →
      ∀ k ≤ td a.1 v.1, ∃ w ∈ U, td a.1 w.1 = k := by
    intro v hv
    induction hv with
    | refl => intro k hk; exact ⟨a, ha, by rw [td_self] at hk ⊢; omega⟩
    | @tail c d _ hcd ih =>
      intro k hk
      by_cases hk' : k ≤ td a.1 c.1
      · exact ih k hk'
      · have t := td_triangle a.1 c.1 d.1
        have : td a.1 d.1 = k := by have := hcd.2.2; omega
        exact ⟨d, hcd.2.1, this⟩
  have himg : range (td a.1 b.1 + 1) ⊆ U.image (fun w => td a.1 w.1) := by
    intro k hk
    obtain ⟨w, hw, he⟩ := hval b hab k (Nat.lt_succ_iff.mp (mem_range.mp hk))
    exact mem_image.mpr ⟨w, hw, he⟩
  calc td a.1 b.1 + 1 = (range (td a.1 b.1 + 1)).card := (card_range _).symm
    _ ≤ (U.image (fun w => td a.1 w.1)).card := card_le_card himg
    _ ≤ U.card := card_image_le

open Graph Ursell in
/-- **A cluster with a nonzero Ursell coefficient reaches far in time only with many faces**: two faces `f`, `p` of
its polymers give `td f p + 1 ≤ |facesC z|`. -/
theorem reach_faces (z : Ursell.Clusters (Poly (xd2 u))) (hco : coefficient (Clash (xd2 u)) z.2 ≠ 0)
    {f p : XFace u} (hf : f ∈ facesC z) (hp : p ∈ facesC z) : td f.1 p.1 + 1 ≤ (facesC z).card := by
  set T := pot (Clash (xd2 u)) z.2
  have hg : (connectedGroups T).Nonempty := by
    by_contra hh; rw [not_nonempty_iff_eq_empty] at hh
    exact hco (by change ∑ i ∈ connectedGroups T, alternating i = 0; rw [hh, sum_empty])
  obtain ⟨G, hG⟩ := hg
  obtain ⟨hsub, hrG⟩ := belongs.mp hG
  have hreach : ∀ i j, ReflTransGen (link T) i j := by
    intro i j
    have h := hrG i j
    induction h with
    | refl => exact ReflTransGen.refl
    | @tail a b _ hab ih => exact ih.tail ⟨hab.1, hsub hab.2⟩
  set L := fun p q : XFace u => p ∈ facesC z ∧ q ∈ facesC z ∧ td p.1 q.1 ≤ 1 with hL
  have hmem : ∀ k, ∀ q ∈ (z.2 k).1, q ∈ facesC z := fun k q hq => mem_biUnion.mpr ⟨k, mem_univ _, hq⟩
  have hpoly : ∀ k, ∀ a ∈ (z.2 k).1, ∀ b ∈ (z.2 k).1, ReflTransGen L a b := by
    intro k a ha b hb
    have hc := (z.2 k).2.2.1 a ha b hb
    induction hc with
    | refl => exact ReflTransGen.refl
    | @tail c d _ hcd ih => exact (ih hcd.2.1).tail ⟨hmem k c hcd.2.1, hmem k d hcd.2.2, td_adj hcd.1⟩
  obtain ⟨j, -, hj⟩ := mem_biUnion.mp hf
  obtain ⟨i, -, hi⟩ := mem_biUnion.mp hp
  have key : ∀ k, ReflTransGen (link T) j k → ∀ q ∈ (z.2 k).1, ReflTransGen L f q := by
    intro k hk
    induction hk with
    | refl => intro q hq; exact hpoly j f hj q hq
    | @tail k k' _ hkk' ih =>
      intro q hq
      obtain ⟨a, ha, b, hb, hab⟩ := allow (Clash (xd2 u)) z.2 hkk'
      have hstep : L a b := ⟨hmem k a ha, hmem k' b hb, by
        rcases hab with rfl | hab
        · rw [td_self]; exact Nat.zero_le _
        · exact td_adj hab⟩
      exact ((ih a ha).tail hstep).trans (hpoly k' b hb q hq)
  exact card_ge_td hf (key i (hreach j i) p hi)

lemma prod_wY (y : ℝ) (z : Ursell.Clusters (Poly (xd2 u))) :
    ∏ i, wY u y (z.2 i) = y ^ (∑ i, (z.2 i).1.card) := by
  simp only [wY]; exact prod_pow_eq_pow_sum _ _ _

lemma card_facesC_le (z : Ursell.Clusters (Poly (xd2 u))) : (facesC z).card ≤ ∑ i, (z.2 i).1.card :=
  card_biUnion_le

/-- **A cluster with at least `k` faces pays `(y/t)^k`**: `‖term_y z‖ ≤ (y/t)^k ‖term_t z‖`. -/
lemma term_le_ratio {y t : ℝ} (hy : 0 < y) (hyt : y ≤ t) (z : Ursell.Clusters (Poly (xd2 u))) {k : ℕ}
    (hk : k ≤ (facesC z).card) : ‖termY u y z‖ ≤ (y / t) ^ k * ‖termY u t z‖ := by
  have ht : 0 < t := hy.trans_le hyt
  unfold termY Gas.term
  rw [prod_wY, prod_wY]
  have hS : k ≤ ∑ i, (z.2 i).1.card := hk.trans (card_facesC_le z)
  have hp := SignedTail.pow_le_ratio hy hyt hS
  have hF : (0 : ℝ) < ((z.1 + 1).factorial : ℝ) := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_div, abs_mul, abs_mul, abs_of_pos (pow_pos hy _),
    abs_of_pos (pow_pos ht _), abs_of_pos hF]
  calc |Ursell.coefficient (Clash (xd2 u)) z.2| * y ^ (∑ i, (z.2 i).1.card) / ((z.1 + 1).factorial : ℝ)
      ≤ |Ursell.coefficient (Clash (xd2 u)) z.2| * ((y / t) ^ k * t ^ (∑ i, (z.2 i).1.card))
          / ((z.1 + 1).factorial : ℝ) := by gcongr
    _ = _ := by ring

/-- The far shares of one cluster over all faces are paid by `(y/t)^{r+2}` times its term at `t`. -/
lemma sum_share_far_le {y t : ℝ} (hy : 0 < y) (hyt : y ≤ t) (r : ℕ) (z : Ursell.Clusters (Poly (xd2 u))) :
    ∑ f : XFace u, ‖share u y (fun z => ¬ NearC f.1 r z ∧ f ∈ facesC z) z‖
      ≤ (y / t) ^ (r + 2) * ‖termY u t z‖ := by
  have hR : 0 ≤ (y / t) ^ (r + 2) * ‖termY u t z‖ :=
    mul_nonneg (pow_nonneg (div_nonneg hy.le (hy.le.trans hyt)) _) (norm_nonneg _)
  have hc : (0 : ℝ) < (facesC z).card := by exact_mod_cast card_pos.mpr (facesC_nonempty z)
  -- the far shares add up to at most the term
  have hsum : ∑ f : XFace u, ‖share u y (fun z => ¬ NearC f.1 r z ∧ f ∈ facesC z) z‖ ≤ ‖termY u y z‖ := by
    have hout : ∀ f ∈ (univ : Finset (XFace u)), f ∉ facesC z →
        ‖share u y (fun z => ¬ NearC f.1 r z ∧ f ∈ facesC z) z‖ = 0 := fun f _ hf => by simp [share, hf]
    rw [← Finset.sum_subset (subset_univ (facesC z)) hout]
    have hle : ∀ f ∈ facesC z, ‖share u y (fun z => ¬ NearC f.1 r z ∧ f ∈ facesC z) z‖
        ≤ ‖termY u y z‖ / (facesC z).card := by
      intro f _
      unfold share
      split_ifs
      · rw [norm_div, Real.norm_natCast]
      · rw [norm_zero]; positivity
    refine (sum_le_sum hle).trans (le_of_eq ?_)
    rw [sum_const, nsmul_eq_mul]
    field_simp
  by_cases hex : ∃ f : XFace u, ¬ NearC f.1 r z ∧ f ∈ facesC z
  · obtain ⟨f, hn, hf⟩ := hex
    by_cases hco : Ursell.coefficient (Clash (xd2 u)) z.2 = 0
    · have h0 : termY u y z = 0 := by unfold termY Gas.term; rw [hco, zero_mul, zero_div]
      rw [h0, norm_zero] at hsum
      exact hsum.trans hR
    · simp only [NearC, Near] at hn
      push Not at hn
      obtain ⟨i, p, hp, hlt⟩ := hn
      have hpF : p ∈ facesC z := mem_biUnion.mpr ⟨i, mem_univ _, hp⟩
      have hR' := reach_faces z hco hf hpF
      exact hsum.trans (term_le_ratio hy hyt z (by omega))
  · push Not at hex
    have h0 : ∀ f : XFace u, ‖share u y (fun z => ¬ NearC f.1 r z ∧ f ∈ facesC z) z‖ = 0 := by
      intro f
      by_cases hn : NearC f.1 r z
      · simp [share, hn]
      · simp [share, hn, hex f hn]
    rw [sum_congr rfl fun f _ => h0 f, sum_const_zero]
    exact hR

/-- **The far part is exponentially small**: `|∑_f Bfar f| ≤ (y/t)^{r+2} C` for a budget `C` of the cluster sum at
`t`. -/
theorem abs_sum_bfar_le {y t : ℝ} (hy : 0 < y) (hyt : y ≤ t) (r : ℕ) {C : ℝ}
    (hs : Summable fun z => ‖termY u y z‖) (hB : YM.RG.SumBudget (fun z => ‖termY u t z‖) C) :
    |∑ f : XFace u, Bfar u y r f| ≤ (y / t) ^ (r + 2) * C := by
  have hsf := fun f : XFace u => summable_share hs (fun z => ¬ NearC f.1 r z ∧ f ∈ facesC z)
  calc |∑ f : XFace u, Bfar u y r f| ≤ ∑ f : XFace u, ‖Bfar u y r f‖ := by
        rw [← Real.norm_eq_abs]; exact norm_sum_le _ _
    _ ≤ ∑ f : XFace u, ∑' z, ‖share u y (fun z => ¬ NearC f.1 r z ∧ f ∈ facesC z) z‖ :=
        sum_le_sum fun f _ => norm_tsum_le_tsum_norm (hsf f)
    _ = ∑' z, ∑ f : XFace u, ‖share u y (fun z => ¬ NearC f.1 r z ∧ f ∈ facesC z) z‖ :=
        (Summable.tsum_finsetSum fun f _ => hsf f).symm
    _ ≤ ∑' z, (y / t) ^ (r + 2) * ‖termY u t z‖ :=
        Summable.tsum_le_tsum (fun z => sum_share_far_le hy hyt r z) (summable_sum fun f _ => hsf f)
          (hB.2.1.mul_left _)
    _ = (y / t) ^ (r + 2) * ∑' z, ‖termY u t z‖ := tsum_mul_left
    _ ≤ (y / t) ^ (r + 2) * C :=
        mul_le_mul_of_nonneg_left hB.2.2 (pow_nonneg (div_nonneg hy.le (hy.le.trans hyt)) _)

end Far

end YangMills.TimeCover
