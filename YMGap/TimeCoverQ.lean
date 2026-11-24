import YMGap.TimeCover
import YMGap.SmallExactQ

/-!
# Doubling the time period: the covering of fibre two for the `ℤ_q` `G(0)` (2026-11-24)

## Where this comes from

Tom, 2026-11-24: "The ℤ_q gas (#1)", step (D3) of `scratch_zqsectors/PLAN.md`. The time defect
`2 log G_M(0) − log G_{2M}(0)` of the `ℤ_q` closed-field sum on the tori `(M; n, n, n)` and `(2M; n, n, n)`, as the
record did for `ℤ/2` in `TimeCoverPoly`, `TimeCoverClusters` and `TimeCover`.

## What changes from `ℤ/2`

The record's covering (`TimeCov`, `proj`, `liftAt`, `projF`, `liftS`, `adj_proj`, `adj_lift`, `liftS_liftS`, `fibK`,
`sum_projF`, `slabCov`, `fibK_slab`, `card_ge_td`, `budget`) is about sites and faces and is reused as it is: the
`ℤ_q` face graph is the `ℤ/2` one (`QGas.adj_eq`). The polymers are supports with no closedness, so their projection
and lift are simpler (`projPolyQ`, `liftPolyQ`). What is new is the activity: at `τ = 0` it is the sum over the closed
labellings of the support, and it is kept by the covering because the signed cube coboundary commutes with it near a
site (`d2q_proj`), so closed labellings push down and pull up (`push_closed`, `pull_closed`, **`act0_proj`**). The
cluster layer is written once for any activity bounded by `y^{|γ|}` (`termV`, `shareV`, `AnearV`, `BfarV`,
`term_le_ratioV`, `abs_sum_bfar_leV`), against the comparison gas `t^{|γ|}` (`wT`).

## What is here

* `xd2_ne_of`, `td_of_d2q`, `td_adjQ`, `conn_iff`; **`d2q_proj`**; `NearQ`, `inj_near`, **`projPolyQ`**,
  `card_projPolyQ`, **`liftPolyQ`**, `projPoly_liftPolyQ`, `liftPoly_projPolyQ`, **`clash_proj_iffQ`**.
* `mulVec_supp`, `prod_supp`, `push`, `pull`, **`push_closed`**, **`pull_closed`**, **`act0_proj`**.
* `A0`, `wT`, `NearCQ`, `facesCQ`, `projCluQ`, `pot_projCluQ`, **`term_projCluQ`**, `liftCluQ`, `nearEquivQ`,
  **`anear_projQ`**, **`sum_anear_eqQ`** (the near parts add up to `fibK` times the base's).
* `termV`, `shareV`, `AnearV`, `BfarV`, **`logSum_splitV`**; **`reach_facesQ`**, **`term_le_ratioV`**,
  **`abs_sum_bfar_leV`** (the far part is at most `(y/t)^{r+2}` times a budget of the comparison gas).
* `budget_ofQ`, `summable_A0`; **`time_defect_leQ`**: for every `t ≥ y_q(β)` at which `QGas.log_xGq`'s readiness holds
  on both tori and every `r` with `2r + 4 < M`,
  `|2 log G_M(0) − log G_{2M}(0)| ≤ (y_q/t)^{r+2} (2 budget(K_M) + budget(K_{2M}))`; **`time_defect_le_selfQ`**: at
  `M = n ≥ 5` the exponent is `(n − 5)/2 + 2`.

## Not here, and the route

The count of the `ℤ_q` cycles of a sector and the door (`CycleCountQ`, `CycleDoorQ`). On a route through
`CycleDoorQ.jointExistenceWithGap_of_blockTime`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.TimeCoverQ

open YM YM.Lattice Finset Matrix Relation
open YangMills.TorusLattice YangMills.SectorTorus YangMills.SectorCycles YangMills.SectorCyclesQ
open YangMills.Z2Torus YM.Push.AbsoluteSums YangMills.TimeCover
open scoped Classical

variable {q : ℕ} [NeZero q] [Fact (1 < q)]

/-! ## 1. Faces, cubes and polymers through the covering -/

lemma xd2_ne_of {u : Axis → Side} {c : XCube u} {p : XFace u} (h : xd2q q u c p ≠ 0) : xd2 u c p ≠ 0 := by
  have e := congrFun (congrFun (QGas.pat_xd2q (q := q) u) c) p
  unfold QGas.pat at e
  rw [if_neg h] at e
  rw [← e]; exact one_ne_zero

lemma td_of_d2q {u : Axis → Side} {c : XCube u} {p : XFace u} (h : xd2q q u c p ≠ 0) : td c.1 p.1 ≤ 1 :=
  td_of_d2 (xd2_ne_of h)

lemma td_adjQ {u : Axis → Side} {p p' : XFace u} (h : QGas.Adj (xd2q q u) p p') : td p.1 p'.1 ≤ 1 :=
  td_adj (by rw [← QGas.adj_eq (q := q) u]; exact h)

lemma conn_iff (u : Axis → Side) (S : Finset (XFace u)) :
    Animals.Conn (QGas.Adj (xd2q q u)) S ↔ Animals.Conn (SignedGas.Adj (xd2 u)) S := by
  rw [QGas.adj_eq u]

section Cover

variable {x x' : Axis → Side} (H : TimeCov x x')

/-- **The signed cube coboundary commutes with the covering** for a cube and a face close in time. -/
lemma d2q_proj {c : XCube x'} {p : XFace x'} (hs : td c.1 p.1 + 1 < (x timeAxis : ℕ)) :
    xd2q q x (projQ H c) (projF H p) = xd2q q x' c p := by
  simp only [xd2q, projQ, projF]
  by_cases h0 : InQ c.2 p.2
  · simp [h0]
  rw [if_neg h0, if_neg h0]
  have hA : (proj H p.1 = proj H c.1) ↔ p.1 = c.1 := by
    constructor
    · intro h; exact proj_inj H (by rw [td_comm]; omega) h
    · intro h; rw [h]
  have hB : (proj H p.1 = proj H c.1 + xstep x (thirdAx c.2 p.2)) ↔ p.1 = c.1 + xstep x' (thirdAx c.2 p.2) := by
    rw [← proj_xstep H, ← proj_add]
    constructor
    · intro h
      refine proj_inj H ?_ h
      have t1 := td_triangle p.1 c.1 (c.1 + xstep x' (thirdAx c.2 p.2))
      have t2 := td_step c.1 (thirdAx c.2 p.2)
      rw [td_comm p.1 c.1] at t1
      omega
    · intro h; rw [h]
  split_ifs <;> first | rfl | (exfalso; tauto)

/-- Every face of the polymer has its base site within time distance `r` of `s`. -/
def NearQ {y : Axis → Side} (s : XSite y) (r : ℕ) (γ : QGas.Poly (xd2q q y)) : Prop := ∀ p ∈ γ.1, td s p.1 ≤ r

lemma near_projQ {s : XSite x'} {r : ℕ} {γ : QGas.Poly (xd2q q x')} (h : NearQ s r γ) :
    ∀ p ∈ γ.1.image (projF H), td (proj H s) p.1 ≤ r := by
  intro p hp
  obtain ⟨p', hp', rfl⟩ := mem_image.mp hp
  exact (td_proj_le H _ _).trans (h p' hp')

lemma inj_near {s : XSite x'} {r : ℕ} (h2r : 2 * r + 4 < (x timeAxis : ℕ)) {S : Finset (XFace x')}
    (h : ∀ p ∈ S, td s p.1 ≤ r) : Set.InjOn (projF H) S := fun p hp p' hp' he => projF_inj H (by
  have := td_triangle p.1 s p'.1; rw [td_comm p.1 s] at this
  have := h p hp; have := h p' hp'; omega) he

/-- **A polymer within a time window, down the covering.** -/
def projPolyQ {s : XSite x'} {r : ℕ} (h2r : 2 * r + 4 < (x timeAxis : ℕ)) (γ : QGas.Poly (xd2q q x'))
    (h : NearQ s r γ) : QGas.Poly (xd2q q x) :=
  ⟨γ.1.image (projF H), by
    obtain ⟨p, hp⟩ := γ.2.1; exact ⟨_, mem_image_of_mem _ hp⟩,
   by
    rw [conn_iff]
    have hc0 := (conn_iff x' γ.1).1 γ.2.2
    intro a ha b hb
    obtain ⟨p, hp, rfl⟩ := mem_image.mp ha
    obtain ⟨p', hp', rfl⟩ := mem_image.mp hb
    have hc := hc0 p hp p' hp'
    induction hc with
    | refl => exact Relation.ReflTransGen.refl
    | @tail a b _ hab ih =>
      exact (ih hab.2.1 (mem_image_of_mem _ hab.2.1)).tail
        ⟨adj_proj H (by omega) hab.1, mem_image_of_mem _ hab.2.1, mem_image_of_mem _ hab.2.2⟩⟩

lemma card_projPolyQ {s : XSite x'} {r : ℕ} (h2r : 2 * r + 4 < (x timeAxis : ℕ)) (γ : QGas.Poly (xd2q q x'))
    (h : NearQ s r γ) : (projPolyQ H h2r γ h).1.card = γ.1.card :=
  card_image_of_injOn (inj_near H h2r h)

/-- **A polymer within a time window of the image of a site, up the covering.** -/
def liftPolyQ {s : XSite x'} {r : ℕ} (h2r : 2 * r + 4 < (x timeAxis : ℕ)) (γ : QGas.Poly (xd2q q x))
    (h : ∀ p ∈ γ.1, td (proj H s) p.1 ≤ r) : QGas.Poly (xd2q q x') :=
  ⟨γ.1.image (liftS H s), by
    obtain ⟨p, hp⟩ := γ.2.1; exact ⟨_, mem_image_of_mem _ hp⟩,
   by
    rw [conn_iff]
    have hc0 := (conn_iff x γ.1).1 γ.2.2
    intro a ha b hb
    obtain ⟨p, hp, rfl⟩ := mem_image.mp ha
    obtain ⟨p', hp', rfl⟩ := mem_image.mp hb
    have hc := hc0 p hp p' hp'
    induction hc with
    | refl => exact Relation.ReflTransGen.refl
    | @tail a b _ hab ih =>
      have hadj : SignedGas.Adj (xd2 x') (liftS H s a) (liftS H s b) := by
        have := adj_lift H (by omega) (p := liftS H s a) (p' := b) (by rw [projF_liftS]; exact hab.1)
        rwa [liftS_liftS H h2r (h a hab.2.1) (h b hab.2.2) (td_adj hab.1)] at this
      exact (ih hab.2.1 (mem_image_of_mem _ hab.2.1)).tail
        ⟨hadj, mem_image_of_mem _ hab.2.1, mem_image_of_mem _ hab.2.2⟩⟩

lemma near_liftQ {s : XSite x'} {r : ℕ} (h2r : 2 * r + 4 < (x timeAxis : ℕ)) (γ : QGas.Poly (xd2q q x))
    (h : ∀ p ∈ γ.1, td (proj H s) p.1 ≤ r) : NearQ s r (liftPolyQ H h2r γ h) := by
  intro p hp
  obtain ⟨p', hp', rfl⟩ := mem_image.mp hp
  rw [liftS, td_liftAt]; exact h p' hp'

theorem projPoly_liftPolyQ {s : XSite x'} {r : ℕ} (h2r : 2 * r + 4 < (x timeAxis : ℕ)) (γ : QGas.Poly (xd2q q x))
    (h : ∀ p ∈ γ.1, td (proj H s) p.1 ≤ r) :
    projPolyQ H h2r (liftPolyQ H h2r γ h) (near_liftQ H h2r γ h) = γ := by
  apply Subtype.ext
  show (γ.1.image (liftS H s)).image (projF H) = γ.1
  rw [image_image]
  conv_rhs => rw [← image_id (s := γ.1)]
  exact image_congr fun p _ => projF_liftS H s p

lemma liftS_projF {s : XSite x'} {r : ℕ} (h2r : 2 * r + 4 < (x timeAxis : ℕ)) {p : XFace x'} (hp : td s p.1 ≤ r) :
    liftS H s (projF H p) = p := by
  show (liftAt H s (proj H p.1), p.2) = p
  rw [liftAt_proj H (by omega)]

theorem liftPoly_projPolyQ {s : XSite x'} {r : ℕ} (h2r : 2 * r + 4 < (x timeAxis : ℕ)) (γ : QGas.Poly (xd2q q x'))
    (h : NearQ s r γ) : liftPolyQ H h2r (projPolyQ H h2r γ h) (near_projQ H h) = γ := by
  apply Subtype.ext
  show (γ.1.image (projF H)).image (liftS H s) = γ.1
  rw [image_image]
  conv_rhs => rw [← image_id (s := γ.1)]
  exact image_congr fun p hp => liftS_projF H h2r (h p hp)

/-- **Two polymers within a time window conflict exactly when their images do.** -/
theorem clash_proj_iffQ {s : XSite x'} {r : ℕ} (h2r : 2 * r + 4 < (x timeAxis : ℕ)) {γ γ' : QGas.Poly (xd2q q x')}
    (h : NearQ s r γ) (h' : NearQ s r γ') :
    QGas.Clash (xd2q q x') γ γ' ↔ QGas.Clash (xd2q q x) (projPolyQ H h2r γ h) (projPolyQ H h2r γ' h') := by
  have hsep : ∀ p ∈ γ.1, ∀ p' ∈ γ'.1, td p.1 p'.1 + 1 < (x timeAxis : ℕ) := fun p hp p' hp' => by
    have := td_triangle p.1 s p'.1
    rw [td_comm p.1 s] at this
    have := h p hp; have := h' p' hp'; omega
  have ea := QGas.adj_eq (q := q) x
  have ea' := QGas.adj_eq (q := q) x'
  constructor
  · rintro ⟨p, hp, p', hp', hc⟩
    refine ⟨projF H p, mem_image_of_mem _ hp, projF H p', mem_image_of_mem _ hp', ?_⟩
    rcases hc with he | ha
    · exact Or.inl (by rw [he])
    · right; rw [ea]; rw [ea'] at ha; exact adj_proj H (by omega) ha
  · rintro ⟨a, ha, b, hb, hc⟩
    obtain ⟨p, hp, rfl⟩ := mem_image.mp ha
    obtain ⟨p', hp', rfl⟩ := mem_image.mp hb
    refine ⟨p, hp, p', hp', ?_⟩
    rcases hc with he | hadj
    · exact Or.inl (projF_inj H (by have := hsep p hp p' hp'; omega) he)
    · right
      rw [ea] at hadj; rw [ea']
      have h1 := adj_lift H (by omega) hadj
      have h2 : liftS H p.1 (projF H p') = p' := by
        refine projF_inj H ?_ (projF_liftS H p.1 (projF H p'))
        have e1 : td (liftS H p.1 (projF H p')).1 p.1 = td (proj H p.1) (proj H p'.1) := by
          rw [td_comm, liftS, td_liftAt]; rfl
        have e2 : td (proj H p.1) (proj H p'.1) ≤ 1 := td_adj hadj
        have t := td_triangle (liftS H p.1 (projF H p')).1 p.1 p'.1
        have := hsep p hp p' hp'
        omega
      rwa [h2] at h1

/-! ## 2. The activity at `τ = 0` is kept by the covering -/

lemma mulVec_supp {F C : Type*} [Fintype F] [DecidableEq F] (D : Matrix C F (ZMod q)) {S : Finset F}
    {ω : F → ZMod q} (hS : QGas.supp ω ⊆ S) (c : C) : (D *ᵥ ω) c = ∑ p ∈ S, D c p * ω p := by
  simp only [mulVec, dotProduct]
  refine (sum_subset (subset_univ S) fun p _ hp => ?_).symm
  have : ω p = 0 := by by_contra h0; exact hp (hS ((QGas.mem_supp ω p).2 h0))
  rw [this, mul_zero]

lemma prod_supp {F : Type*} [Fintype F] [DecidableEq F] (w : ZMod q → ℝ) (hw0 : w 0 = 1) {S : Finset F}
    {ω : F → ZMod q} (hS : QGas.supp ω ⊆ S) : ∏ p, (w (ω p) : ℂ) = ∏ p ∈ S, (w (ω p) : ℂ) := by
  refine (prod_subset (subset_univ S) fun p _ hp => ?_).symm
  have : ω p = 0 := by by_contra h0; exact hp (hS ((QGas.mem_supp ω p).2 h0))
  rw [this, hw0, Complex.ofReal_one]

/-- The push of a field on `γ` down the covering. -/
def push (s : XSite x') (S : Finset (XFace x')) (ω : XFace x' → ZMod q) : XFace x → ZMod q := fun f =>
  if f ∈ S.image (projF H) then ω (liftS H s f) else 0

/-- The pull of a field on the image of `γ` up the covering. -/
def pull (S : Finset (XFace x')) (ω : XFace x → ZMod q) : XFace x' → ZMod q := fun f =>
  if f ∈ S then ω (projF H f) else 0

variable {H}

lemma push_closed {s : XSite x'} {r : ℕ} (h2r : 2 * r + 4 < (x timeAxis : ℕ)) {S : Finset (XFace x')}
    (hr : ∀ p ∈ S, td s p.1 ≤ r) {ω : XFace x' → ZMod q} (hsupp : QGas.supp ω = S) (hc : xd2q q x' *ᵥ ω = 0) :
    xd2q q x *ᵥ push H s S ω = 0 := by
  have hinj := inj_near H h2r hr
  have hsub : QGas.supp (push H s S ω) ⊆ S.image (projF H) := by
    intro f hf
    rw [QGas.mem_supp] at hf
    by_contra hn; exact hf (by simp [push, hn])
  funext c
  rw [mulVec_supp _ hsub, sum_image hinj, Pi.zero_apply]
  have hpush : ∀ p ∈ S, push H s S ω (projF H p) = ω p := fun p hp => by
    simp only [push, if_pos (mem_image_of_mem _ hp), liftS_projF H h2r (hr p hp)]
  rw [sum_congr rfl fun p hp => by rw [hpush p hp]]
  by_cases h : ∃ p ∈ S, xd2q q x c (projF H p) ≠ 0
  · obtain ⟨p, hp, hd⟩ := h
    have s1 := td_of_d2q hd
    set c' : XCube x' := (liftAt H s c.1, c.2) with hc'
    have hq : projQ H c' = c := by simp [projQ, hc', proj_liftAt]
    have hs : ∀ p' ∈ S, td c'.1 p'.1 + 1 < (x timeAxis : ℕ) := by
      intro p' hp'
      have a1 : td c'.1 s = td (proj H s) c.1 := by rw [td_comm, hc', td_liftAt]
      have a2 : td (proj H s) (proj H p.1) ≤ r := (td_proj_le H _ _).trans (hr p hp)
      have a3 : td (proj H p.1) c.1 ≤ 1 := by rw [td_comm]; simpa [projF] using s1
      have a4 := td_triangle (proj H s) (proj H p.1) c.1
      have a5 := td_triangle c'.1 s p'.1
      have a6 := hr p' hp'
      omega
    calc ∑ p' ∈ S, xd2q q x c (projF H p') * ω p' = ∑ p' ∈ S, xd2q q x' c' p' * ω p' :=
          sum_congr rfl fun p' hp' => by rw [← hq, d2q_proj H (hs p' hp')]
      _ = (xd2q q x' *ᵥ ω) c' := (mulVec_supp _ hsupp.le c').symm
      _ = 0 := by rw [hc]; rfl
  · push Not at h
    exact sum_eq_zero fun p hp => by rw [h p hp, zero_mul]

lemma pull_closed {s : XSite x'} {r : ℕ} (h2r : 2 * r + 4 < (x timeAxis : ℕ)) {S : Finset (XFace x')}
    (hr : ∀ p ∈ S, td s p.1 ≤ r) {ω : XFace x → ZMod q} (hsupp : QGas.supp ω = S.image (projF H))
    (hc : xd2q q x *ᵥ ω = 0) : xd2q q x' *ᵥ pull H S ω = 0 := by
  have hinj := inj_near H h2r hr
  have hsub : QGas.supp (pull H S ω) ⊆ S := by
    intro f hf
    rw [QGas.mem_supp] at hf
    by_contra hn; exact hf (by simp [pull, hn])
  funext c
  rw [mulVec_supp _ hsub, Pi.zero_apply]
  rw [sum_congr rfl fun p hp => by rw [show pull H S ω p = ω (projF H p) from if_pos hp]]
  by_cases h : ∃ p ∈ S, xd2q q x' c p ≠ 0
  · obtain ⟨p, hp, hd⟩ := h
    have s1 := td_of_d2q hd
    have hs : ∀ p' ∈ S, td c.1 p'.1 + 1 < (x timeAxis : ℕ) := by
      intro p' hp'
      have b1 := hr p hp
      have b2 := hr p' hp'
      have b3 := td_triangle c.1 p.1 s
      have b4 := td_triangle c.1 s p'.1
      rw [td_comm p.1 s] at b3
      omega
    calc ∑ p' ∈ S, xd2q q x' c p' * ω (projF H p') = ∑ p' ∈ S, xd2q q x (projQ H c) (projF H p') * ω (projF H p') :=
          sum_congr rfl fun p' hp' => by rw [d2q_proj H (hs p' hp')]
      _ = ∑ f ∈ S.image (projF H), xd2q q x (projQ H c) f * ω f :=
          (sum_image (f := fun f => xd2q q x (projQ H c) f * ω f) hinj).symm
      _ = (xd2q q x *ᵥ ω) (projQ H c) := (mulVec_supp _ hsupp.le _).symm
      _ = 0 := by rw [hc]; rfl
  · push Not at h
    exact sum_eq_zero fun p hp => by rw [h p hp, zero_mul]

/-- **The activity at `τ = 0` is kept by the covering**: `A_0(proj γ) = A_0(γ)` for a polymer within a time
window, through the bijection of the closed labellings (push and pull). -/
theorem act0_proj (β : ℝ) {s : XSite x'} {r : ℕ} (h2r : 2 * r + 4 < (x timeAxis : ℕ)) (γ : QGas.Poly (xd2q q x'))
    (h : NearQ s r γ) :
    QGas.act (xd2q q x) (wq q β) 0 (projPolyQ H h2r γ h) = QGas.act (xd2q q x') (wq q β) 0 γ := by
  unfold QGas.act
  congr 1
  unfold QGas.Zs
  set S := γ.1
  have hinj := inj_near H h2r h
  have hw0 := QGas.wq_zero (q := q) β
  symm
  refine sum_nbij' (push H s S) (pull H S) ?_ ?_ ?_ ?_ ?_
  · intro ω hω
    simp only [QGas.lab, mem_filter, mem_univ, true_and] at hω ⊢
    obtain ⟨hs, hc⟩ := hω
    refine ⟨?_, push_closed h2r h hs hc⟩
    ext f
    rw [QGas.mem_supp]
    show (if f ∈ S.image (projF H) then ω (liftS H s f) else 0) ≠ 0 ↔ f ∈ (projPolyQ H h2r γ h).1
    show _ ↔ f ∈ S.image (projF H)
    split_ifs with hf
    · obtain ⟨p, hp, rfl⟩ := mem_image.mp hf
      rw [liftS_projF H h2r (h p hp)]
      simp only [hf, iff_true]
      exact (QGas.mem_supp ω p).1 (by rw [hs]; exact hp)
    · simp [hf]
  · intro ω hω
    simp only [QGas.lab, mem_filter, mem_univ, true_and] at hω ⊢
    obtain ⟨hs, hc⟩ := hω
    refine ⟨?_, pull_closed h2r h hs hc⟩
    ext f
    rw [QGas.mem_supp]
    show (if f ∈ S then ω (projF H f) else 0) ≠ 0 ↔ f ∈ S
    split_ifs with hf
    · simp only [hf, iff_true]
      exact (QGas.mem_supp ω _).1 (by rw [hs]; exact mem_image_of_mem _ hf)
    · simp [hf]
  · intro ω hω
    simp only [QGas.lab, mem_filter, mem_univ, true_and] at hω
    funext f
    simp only [pull, push]
    split_ifs with h1 h2
    · rw [liftS_projF H h2r (h f h1)]
    · exact absurd (mem_image_of_mem _ h1) h2
    · symm; by_contra h0; exact h1 (by rw [← hω.1]; exact (QGas.mem_supp ω f).2 h0)
  · intro ω hω
    simp only [QGas.lab, mem_filter, mem_univ, true_and] at hω
    funext f
    simp only [pull, push]
    split_ifs with h1 h2
    · obtain ⟨p, hp, rfl⟩ := mem_image.mp h1
      rw [liftS_projF H h2r (h p hp)]
    · obtain ⟨p, hp, rfl⟩ := mem_image.mp h1
      exact absurd (by rw [liftS_projF H h2r (h p hp)]; exact hp) h2
    · symm; by_contra h0
      exact h1 (show f ∈ (projPolyQ H h2r γ h).1 by rw [← hω.1]; exact (QGas.mem_supp ω f).2 h0)
  · intro ω hω
    simp only [QGas.lab, mem_filter, mem_univ, true_and] at hω
    obtain ⟨hs, -⟩ := hω
    have hsub : QGas.supp (push H s S ω) ⊆ S.image (projF H) := by
      intro f hf
      rw [QGas.mem_supp] at hf
      by_contra hn; exact hf (by simp [push, hn])
    unfold QGas.summand
    simp only [zero_dotProduct, neg_zero, AddChar.map_zero_eq_one, mul_one]
    rw [prod_supp _ hw0 hs.le, prod_supp _ hw0 hsub, prod_image hinj]
    refine prod_congr rfl fun p hp => ?_
    simp only [push]
    rw [if_pos (mem_image_of_mem _ hp), liftS_projF H h2r (h p hp)]

end Cover

/-! ## 3. Clusters through the covering -/

/-- The activity at `τ = 0` on the torus with periods `u`. -/
def A0 (q : ℕ) [NeZero q] (u : Axis → Side) (β : ℝ) : QGas.Poly (xd2q q u) → ℝ := QGas.act (xd2q q u) (wq q β) 0

/-- The comparison activity `t^{|γ|}`. -/
def wT (q : ℕ) [NeZero q] (u : Axis → Side) (t : ℝ) : QGas.Poly (xd2q q u) → ℝ := fun γ => t ^ γ.1.card

/-- Every polymer of the cluster is within time distance `r` of `s`. -/
def NearCQ {u : Axis → Side} (s : XSite u) (r : ℕ) (z : Ursell.Clusters (QGas.Poly (xd2q q u))) : Prop :=
  ∀ i, NearQ s r (z.2 i)

/-- The faces of a cluster. -/
def facesCQ {u : Axis → Side} (z : Ursell.Clusters (QGas.Poly (xd2q q u))) : Finset (XFace u) :=
  univ.biUnion fun i => (z.2 i).1

section Cover

variable {x x' : Axis → Side} (H : TimeCov x x')

/-- **A cluster within a time window, down the covering.** -/
def projCluQ {s : XSite x'} {r : ℕ} (h2r : 2 * r + 4 < (x timeAxis : ℕ))
    (z : Ursell.Clusters (QGas.Poly (xd2q q x'))) (hz : NearCQ s r z) : Ursell.Clusters (QGas.Poly (xd2q q x)) :=
  ⟨z.1, fun i => projPolyQ H h2r (z.2 i) (hz i)⟩

lemma pot_projCluQ {s : XSite x'} {r : ℕ} (h2r : 2 * r + 4 < (x timeAxis : ℕ))
    (z : Ursell.Clusters (QGas.Poly (xd2q q x'))) (hz : NearCQ s r z) :
    Ursell.pot (QGas.Clash (xd2q q x)) (projCluQ H h2r z hz).2 = Ursell.pot (QGas.Clash (xd2q q x')) z.2 := by
  apply Finset.ext
  intro e
  refine (Ursell.potential_mem (QGas.Clash (xd2q q x)) _ e).trans
    (Iff.trans ?_ (Ursell.potential_mem (QGas.Clash (xd2q q x')) z.2 e).symm)
  refine and_congr Iff.rfl ?_
  refine forall₂_congr fun i _ => forall₂_congr fun j _ => imp_congr_right fun _ => ?_
  exact (clash_proj_iffQ H h2r (hz i) (hz j)).symm

/-- **The Ursell term of `G(0)` is kept by the covering.** -/
theorem term_projCluQ (β : ℝ) {s : XSite x'} {r : ℕ} (h2r : 2 * r + 4 < (x timeAxis : ℕ))
    (z : Ursell.Clusters (QGas.Poly (xd2q q x'))) (hz : NearCQ s r z) :
    Gas.term (QGas.Clash (xd2q q x)) (A0 q x β) (projCluQ H h2r z hz) = Gas.term (QGas.Clash (xd2q q x')) (A0 q x' β) z := by
  unfold Gas.term Ursell.coefficient
  rw [pot_projCluQ]
  congr 2
  refine Finset.prod_congr rfl fun i _ => ?_
  exact act0_proj β h2r (z.2 i) (hz i)

/-- **A cluster within a time window of the image of a site, up the covering.** -/
def liftCluQ {s : XSite x'} {r : ℕ} (h2r : 2 * r + 4 < (x timeAxis : ℕ))
    (w : Ursell.Clusters (QGas.Poly (xd2q q x))) (hw : NearCQ (proj H s) r w) :
    Ursell.Clusters (QGas.Poly (xd2q q x')) :=
  ⟨w.1, fun i => liftPolyQ H h2r (w.2 i) (hw i)⟩

lemma nearC_liftQ {s : XSite x'} {r : ℕ} (h2r : 2 * r + 4 < (x timeAxis : ℕ))
    (w : Ursell.Clusters (QGas.Poly (xd2q q x))) (hw : NearCQ (proj H s) r w) :
    NearCQ s r (liftCluQ H h2r w hw) := fun i => near_liftQ H h2r (w.2 i) (hw i)

lemma nearC_projQ {s : XSite x'} {r : ℕ} (h2r : 2 * r + 4 < (x timeAxis : ℕ))
    (z : Ursell.Clusters (QGas.Poly (xd2q q x'))) (hz : NearCQ s r z) :
    NearCQ (proj H s) r (projCluQ H h2r z hz) := fun i => near_projQ H (hz i)

theorem projClu_liftCluQ {s : XSite x'} {r : ℕ} (h2r : 2 * r + 4 < (x timeAxis : ℕ))
    (w : Ursell.Clusters (QGas.Poly (xd2q q x))) (hw : NearCQ (proj H s) r w) :
    projCluQ H h2r (liftCluQ H h2r w hw) (nearC_liftQ H h2r w hw) = w := by
  obtain ⟨m, w⟩ := w
  simp only [projCluQ, liftCluQ]
  congr 1
  funext i
  exact projPoly_liftPolyQ H h2r (w i) (hw i)

theorem liftClu_projCluQ {s : XSite x'} {r : ℕ} (h2r : 2 * r + 4 < (x timeAxis : ℕ))
    (z : Ursell.Clusters (QGas.Poly (xd2q q x'))) (hz : NearCQ s r z) :
    liftCluQ H h2r (projCluQ H h2r z hz) (nearC_projQ H h2r z hz) = z := by
  obtain ⟨m, z⟩ := z
  simp only [projCluQ, liftCluQ]
  congr 1
  funext i
  exact liftPoly_projPolyQ H h2r (z i) (hz i)

lemma facesC_projQ {s : XSite x'} {r : ℕ} (h2r : 2 * r + 4 < (x timeAxis : ℕ))
    (z : Ursell.Clusters (QGas.Poly (xd2q q x'))) (hz : NearCQ s r z) :
    facesCQ (projCluQ H h2r z hz) = (facesCQ z).image (projF H) := by
  ext f
  simp only [facesCQ, projCluQ, projPolyQ, mem_biUnion, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨i, p, hp, rfl⟩; exact ⟨p, ⟨i, hp⟩, rfl⟩
  · rintro ⟨p, ⟨i, hp⟩, rfl⟩; exact ⟨i, p, hp, rfl⟩

lemma facesC_nearQ {u : Axis → Side} {s : XSite u} {r : ℕ} {z : Ursell.Clusters (QGas.Poly (xd2q q u))}
    (hz : NearCQ s r z) : ∀ p ∈ facesCQ z, td s p.1 ≤ r := by
  intro p hp
  obtain ⟨i, -, hi⟩ := mem_biUnion.mp hp
  exact hz i p hi

lemma card_facesC_projQ {s : XSite x'} {r : ℕ} (h2r : 2 * r + 4 < (x timeAxis : ℕ))
    (z : Ursell.Clusters (QGas.Poly (xd2q q x'))) (hz : NearCQ s r z) :
    (facesCQ (projCluQ H h2r z hz)).card = (facesCQ z).card := by
  rw [facesC_projQ]
  exact card_image_of_injOn (inj_near H h2r (facesC_nearQ hz))

lemma mem_facesC_projQ {s : XSite x'} {r : ℕ} (h2r : 2 * r + 4 < (x timeAxis : ℕ))
    (z : Ursell.Clusters (QGas.Poly (xd2q q x'))) (hz : NearCQ s r z) {f : XFace x'} (hf : td s f.1 ≤ r) :
    projF H f ∈ facesCQ (projCluQ H h2r z hz) ↔ f ∈ facesCQ z := by
  rw [facesC_projQ]
  constructor
  · intro h
    obtain ⟨p, hp, he⟩ := mem_image.mp h
    have := facesC_nearQ hz p hp
    have := td_triangle p.1 s f.1
    rw [td_comm p.1 s] at this
    rwa [projF_inj H (by omega) he] at hp
  · intro h; exact mem_image_of_mem _ h

end Cover

/-! ## 4. The split over faces, for any activity -/

section Split

variable {u : Axis → Side} (v : QGas.Poly (xd2q q u) → ℝ)

/-- The cluster term of the gas with activity `v`. -/
def termV (z : Ursell.Clusters (QGas.Poly (xd2q q u))) : ℝ := Gas.term (QGas.Clash (xd2q q u)) v z

/-- The share of a cluster's term at one of its faces, when `P` holds of the cluster. -/
def shareV (P : Ursell.Clusters (QGas.Poly (xd2q q u)) → Prop) (z : Ursell.Clusters (QGas.Poly (xd2q q u))) : ℝ :=
  if P z then termV v z / (facesCQ z).card else 0

/-- The share, rooted at the face `f`, of the clusters within time distance `r` of `f`. -/
def AnearV (r : ℕ) (f : XFace u) : ℝ := ∑' z, shareV v (fun z => NearCQ f.1 r z ∧ f ∈ facesCQ z) z

/-- The share, rooted at the face `f`, of the clusters through `f` that are not within time distance `r`. -/
def BfarV (r : ℕ) (f : XFace u) : ℝ := ∑' z, shareV v (fun z => ¬ NearCQ f.1 r z ∧ f ∈ facesCQ z) z

lemma facesC_nonemptyQ (z : Ursell.Clusters (QGas.Poly (xd2q q u))) : (facesCQ z).Nonempty := by
  obtain ⟨p, hp⟩ := (z.2 none).2.1
  exact ⟨p, mem_biUnion.mpr ⟨none, mem_univ _, hp⟩⟩

lemma shareV_le (P : Ursell.Clusters (QGas.Poly (xd2q q u)) → Prop) (z : Ursell.Clusters (QGas.Poly (xd2q q u))) :
    ‖shareV v P z‖ ≤ ‖termV v z‖ := by
  unfold shareV
  split_ifs
  · rw [norm_div]
    have h1 : (1 : ℝ) ≤ ‖((facesCQ z).card : ℝ)‖ := by
      rw [Real.norm_natCast]; exact_mod_cast card_pos.mpr (facesC_nonemptyQ z)
    exact div_le_self (norm_nonneg _) h1
  · simp

lemma summable_shareV (hs : Summable fun z => ‖termV v z‖) (P : Ursell.Clusters (QGas.Poly (xd2q q u)) → Prop) :
    Summable fun z => ‖shareV v P z‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun z => shareV_le v P z) hs

lemma termV_eq_sum (z : Ursell.Clusters (QGas.Poly (xd2q q u))) :
    termV v z = ∑ f, shareV v (fun z => f ∈ facesCQ z) z := by
  have hc : ((facesCQ z).card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr (facesC_nonemptyQ z)).ne'
  have hout : ∀ f ∈ (univ : Finset (XFace u)), f ∉ facesCQ z → shareV v (fun z => f ∈ facesCQ z) z = 0 :=
    fun f _ hf => by simp [shareV, hf]
  have hin : ∀ f ∈ facesCQ z, shareV v (fun z => f ∈ facesCQ z) z = termV v z / (facesCQ z).card :=
    fun f hf => by simp [shareV, hf]
  rw [← Finset.sum_subset (subset_univ (facesCQ z)) hout, Finset.sum_congr rfl hin, sum_const, nsmul_eq_mul]
  field_simp

lemma shareV_split (r : ℕ) (f : XFace u) (z : Ursell.Clusters (QGas.Poly (xd2q q u))) :
    shareV v (fun z => f ∈ facesCQ z) z
      = shareV v (fun z => NearCQ f.1 r z ∧ f ∈ facesCQ z) z
        + shareV v (fun z => ¬ NearCQ f.1 r z ∧ f ∈ facesCQ z) z := by
  by_cases hf : f ∈ facesCQ z <;> by_cases hn : NearCQ f.1 r z <;> simp [shareV, hf, hn]

/-- **The cluster sum split over the faces**: `Gas.logSum = ∑_f (Anear f + Bfar f)`. -/
theorem logSum_splitV (hs : Summable fun z => ‖termV v z‖) (r : ℕ) :
    Gas.logSum (QGas.Clash (xd2q q u)) v = ∑ f, (AnearV v r f + BfarV v r f) := by
  have hsum := fun P => (summable_shareV v hs P).of_norm
  have e1 : Gas.logSum (QGas.Clash (xd2q q u)) v = ∑' z, ∑ f, shareV v (fun z => f ∈ facesCQ z) z :=
    tsum_congr (termV_eq_sum v)
  have e2 : ∑' z, ∑ f, shareV v (fun z => f ∈ facesCQ z) z = ∑ f, ∑' z, shareV v (fun z => f ∈ facesCQ z) z :=
    Summable.tsum_finsetSum fun f _ => hsum (fun z => f ∈ facesCQ z)
  have e3 : ∀ f, ∑' z, shareV v (fun z => f ∈ facesCQ z) z = AnearV v r f + BfarV v r f := fun f =>
    (tsum_congr (shareV_split v r f)).trans
      (Summable.tsum_add (hsum (fun z => NearCQ f.1 r z ∧ f ∈ facesCQ z))
        (hsum (fun z => ¬ NearCQ f.1 r z ∧ f ∈ facesCQ z)))
  rw [e1, e2]
  exact sum_congr rfl fun f _ => e3 f

lemma tsum_shareV (P : Ursell.Clusters (QGas.Poly (xd2q q u)) → Prop) :
    ∑' z, shareV v P z = ∑' z : {z // P z}, termV v z.1 / (facesCQ z.1).card := by
  have h : shareV v P = Set.indicator {z | P z} (fun z => termV v z / (facesCQ z).card) := by
    funext z
    by_cases hz : P z
    · rw [Set.indicator_of_mem (show z ∈ {z | P z} from hz)]; simp [shareV, hz]
    · rw [Set.indicator_of_notMem (show z ∉ {z | P z} from hz)]; simp [shareV, hz]
  rw [h, ← _root_.tsum_subtype]
  rfl

end Split

/-! ## 5. The near part through the covering -/

section Near

variable {x x' : Axis → Side} (H : TimeCov x x')

/-- **The clusters near a face, down and up the covering.** -/
def nearEquivQ {r : ℕ} (h2r : 2 * r + 4 < (x timeAxis : ℕ)) (f : XFace x') :
    {z : Ursell.Clusters (QGas.Poly (xd2q q x')) // NearCQ f.1 r z ∧ f ∈ facesCQ z} ≃
      {w : Ursell.Clusters (QGas.Poly (xd2q q x)) // NearCQ (projF H f).1 r w ∧ projF H f ∈ facesCQ w} where
  toFun z := ⟨projCluQ H h2r z.1 z.2.1, nearC_projQ H h2r z.1 z.2.1,
    (mem_facesC_projQ H h2r z.1 z.2.1 (by rw [td_self]; exact Nat.zero_le _)).mpr z.2.2⟩
  invFun w := ⟨liftCluQ H (s := f.1) h2r w.1 w.2.1, nearC_liftQ H (s := f.1) h2r w.1 w.2.1, by
    have h := w.2.2
    rw [← projClu_liftCluQ H (s := f.1) h2r w.1 w.2.1] at h
    exact (mem_facesC_projQ H h2r _ (nearC_liftQ H (s := f.1) h2r w.1 w.2.1)
      (by rw [td_self]; exact Nat.zero_le _)).mp h⟩
  left_inv z := Subtype.ext (liftClu_projCluQ H h2r z.1 z.2.1)
  right_inv w := Subtype.ext (projClu_liftCluQ H (s := f.1) h2r w.1 w.2.1)

/-- **The near share of `G(0)` is kept by the covering.** -/
theorem anear_projQ (β : ℝ) {r : ℕ} (h2r : 2 * r + 4 < (x timeAxis : ℕ)) (f : XFace x') :
    AnearV (A0 q x' β) r f = AnearV (A0 q x β) r (projF H f) := by
  unfold AnearV
  rw [tsum_shareV, tsum_shareV]
  refine Eq.trans ?_ ((nearEquivQ H h2r f).tsum_eq fun w => termV (A0 q x β) w.1 / (facesCQ w.1).card)
  refine tsum_congr fun z => ?_
  show termV (A0 q x' β) z.1 / (facesCQ z.1).card
    = termV (A0 q x β) (projCluQ H h2r z.1 z.2.1) / (facesCQ (projCluQ H h2r z.1 z.2.1)).card
  rw [card_facesC_projQ]
  unfold termV
  rw [term_projCluQ]

/-- **The near parts add up through the covering**: `∑_f Anear x' f = fibK · ∑_g Anear x g`. -/
theorem sum_anear_eqQ (β : ℝ) {r : ℕ} (h2r : 2 * r + 4 < (x timeAxis : ℕ)) :
    ∑ f : XFace x', AnearV (A0 q x' β) r f = (fibK H : ℝ) * ∑ g, AnearV (A0 q x β) r g := by
  rw [← sum_projF H (AnearV (A0 q x β) r)]
  exact sum_congr rfl fun f _ => anear_projQ H β h2r f

end Near

/-! ## 6. The clusters that reach far in time -/

section Far

variable {u : Axis → Side}

open Graph Ursell in
/-- **A cluster with a nonzero Ursell coefficient reaches far in time only with many faces.** -/
theorem reach_facesQ (z : Ursell.Clusters (QGas.Poly (xd2q q u))) (hco : coefficient (QGas.Clash (xd2q q u)) z.2 ≠ 0)
    {f p : XFace u} (hf : f ∈ facesCQ z) (hp : p ∈ facesCQ z) : td f.1 p.1 + 1 ≤ (facesCQ z).card := by
  set T := pot (QGas.Clash (xd2q q u)) z.2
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
  set L := fun a b : XFace u => a ∈ facesCQ z ∧ b ∈ facesCQ z ∧ td a.1 b.1 ≤ 1 with hL
  have hmem : ∀ k, ∀ g ∈ (z.2 k).1, g ∈ facesCQ z := fun k g hg => mem_biUnion.mpr ⟨k, mem_univ _, hg⟩
  have hpoly : ∀ k, ∀ a ∈ (z.2 k).1, ∀ b ∈ (z.2 k).1, ReflTransGen L a b := by
    intro k a ha b hb
    have hc := (z.2 k).2.2 a ha b hb
    induction hc with
    | refl => exact ReflTransGen.refl
    | @tail c d _ hcd ih => exact (ih hcd.2.1).tail ⟨hmem k c hcd.2.1, hmem k d hcd.2.2, td_adjQ hcd.1⟩
  obtain ⟨j, -, hj⟩ := mem_biUnion.mp hf
  obtain ⟨i, -, hi⟩ := mem_biUnion.mp hp
  have key : ∀ k, ReflTransGen (link T) j k → ∀ g ∈ (z.2 k).1, ReflTransGen L f g := by
    intro k hk
    induction hk with
    | refl => intro g hg; exact hpoly j f hj g hg
    | @tail k k' _ hkk' ih =>
      intro g hg
      obtain ⟨a, ha, b, hb, hab⟩ := allow (QGas.Clash (xd2q q u)) z.2 hkk'
      have hstep : L a b := ⟨hmem k a ha, hmem k' b hb, by
        rcases hab with rfl | hab
        · rw [td_self]; exact Nat.zero_le _
        · exact td_adjQ hab⟩
      exact ((ih a ha).tail hstep).trans (hpoly k' b hb g hg)
  exact card_ge_td hf (key i (hreach j i) p hi)

lemma card_facesC_leQ (z : Ursell.Clusters (QGas.Poly (xd2q q u))) : (facesCQ z).card ≤ ∑ i, (z.2 i).1.card :=
  card_biUnion_le

/-- **A cluster with at least `k` faces pays `(y/t)^k`** for any activity bounded by `y^{|γ|}`. -/
lemma term_le_ratioV {y t : ℝ} (hy : 0 < y) (hyt : y ≤ t) (v : QGas.Poly (xd2q q u) → ℝ)
    (hv : ∀ γ, ‖v γ‖ ≤ y ^ γ.1.card) (z : Ursell.Clusters (QGas.Poly (xd2q q u))) {k : ℕ}
    (hk : k ≤ (facesCQ z).card) : ‖termV v z‖ ≤ (y / t) ^ k * ‖termV (wT q u t) z‖ := by
  have ht : 0 < t := hy.trans_le hyt
  have hS : k ≤ ∑ i, (z.2 i).1.card := hk.trans (card_facesC_leQ z)
  have hp := SignedTail.pow_le_ratio hy hyt hS
  have hF : (0 : ℝ) < ((z.1 + 1).factorial : ℝ) := by positivity
  have e1 : ∏ i, ‖wT q u t (z.2 i)‖ = t ^ (∑ i, (z.2 i).1.card) := by
    simp only [wT, Real.norm_of_nonneg (pow_nonneg ht.le _)]; exact prod_pow_eq_pow_sum _ _ _
  have e2 : ∏ i, ‖v (z.2 i)‖ ≤ y ^ (∑ i, (z.2 i).1.card) := by
    rw [← prod_pow_eq_pow_sum]
    exact prod_le_prod (fun i _ => norm_nonneg _) fun i _ => hv _
  unfold termV Gas.term
  rw [norm_div, norm_mul, norm_prod, Real.norm_natCast, norm_div, norm_mul, norm_prod, Real.norm_natCast, e1]
  calc _ ≤ ‖Ursell.coefficient (QGas.Clash (xd2q q u)) z.2‖ * ((y / t) ^ k * t ^ (∑ i, (z.2 i).1.card))
        / ((z.1 + 1).factorial : ℝ) := by gcongr; exact e2.trans hp
    _ = _ := by ring

/-- The far shares of one cluster over all faces are paid by `(y/t)^{r+2}` times its comparison term. -/
lemma sum_share_far_leV {y t : ℝ} (hy : 0 < y) (hyt : y ≤ t) (v : QGas.Poly (xd2q q u) → ℝ)
    (hv : ∀ γ, ‖v γ‖ ≤ y ^ γ.1.card) (r : ℕ) (z : Ursell.Clusters (QGas.Poly (xd2q q u))) :
    ∑ f : XFace u, ‖shareV v (fun z => ¬ NearCQ f.1 r z ∧ f ∈ facesCQ z) z‖
      ≤ (y / t) ^ (r + 2) * ‖termV (wT q u t) z‖ := by
  have hR : 0 ≤ (y / t) ^ (r + 2) * ‖termV (wT q u t) z‖ :=
    mul_nonneg (pow_nonneg (div_nonneg hy.le (hy.le.trans hyt)) _) (norm_nonneg _)
  have hc : (0 : ℝ) < (facesCQ z).card := by exact_mod_cast card_pos.mpr (facesC_nonemptyQ z)
  have hsum : ∑ f : XFace u, ‖shareV v (fun z => ¬ NearCQ f.1 r z ∧ f ∈ facesCQ z) z‖ ≤ ‖termV v z‖ := by
    have hout : ∀ f ∈ (univ : Finset (XFace u)), f ∉ facesCQ z →
        ‖shareV v (fun z => ¬ NearCQ f.1 r z ∧ f ∈ facesCQ z) z‖ = 0 := fun f _ hf => by simp [shareV, hf]
    rw [← Finset.sum_subset (subset_univ (facesCQ z)) hout]
    have hle : ∀ f ∈ facesCQ z, ‖shareV v (fun z => ¬ NearCQ f.1 r z ∧ f ∈ facesCQ z) z‖
        ≤ ‖termV v z‖ / (facesCQ z).card := by
      intro f _
      unfold shareV
      split_ifs
      · rw [norm_div, Real.norm_natCast]
      · rw [norm_zero]; positivity
    refine (sum_le_sum hle).trans (le_of_eq ?_)
    rw [sum_const, nsmul_eq_mul]
    field_simp
  by_cases hex : ∃ f : XFace u, ¬ NearCQ f.1 r z ∧ f ∈ facesCQ z
  · obtain ⟨f, hn, hf⟩ := hex
    by_cases hco : Ursell.coefficient (QGas.Clash (xd2q q u)) z.2 = 0
    · have h0 : termV v z = 0 := by unfold termV Gas.term; rw [hco, zero_mul, zero_div]
      rw [h0, norm_zero] at hsum
      exact hsum.trans hR
    · simp only [NearCQ, NearQ] at hn
      push Not at hn
      obtain ⟨i, p, hp, hlt⟩ := hn
      have hpF : p ∈ facesCQ z := mem_biUnion.mpr ⟨i, mem_univ _, hp⟩
      have hR' := reach_facesQ z hco hf hpF
      exact hsum.trans (term_le_ratioV hy hyt v hv z (by omega))
  · push Not at hex
    have h0 : ∀ f : XFace u, ‖shareV v (fun z => ¬ NearCQ f.1 r z ∧ f ∈ facesCQ z) z‖ = 0 := by
      intro f
      by_cases hn : NearCQ f.1 r z
      · simp [shareV, hn]
      · simp [shareV, hn, hex f hn]
    rw [sum_congr rfl fun f _ => h0 f, sum_const_zero]
    exact hR

/-- **The far part is exponentially small**: `|∑_f Bfar f| ≤ (y/t)^{r+2} C` for a budget `C` of the comparison
gas at `t`. -/
theorem abs_sum_bfar_leV {y t : ℝ} (hy : 0 < y) (hyt : y ≤ t) (v : QGas.Poly (xd2q q u) → ℝ)
    (hv : ∀ γ, ‖v γ‖ ≤ y ^ γ.1.card) (r : ℕ) {C : ℝ} (hs : Summable fun z => ‖termV v z‖)
    (hB : YM.RG.SumBudget (fun z => ‖termV (wT q u t) z‖) C) :
    |∑ f : XFace u, BfarV v r f| ≤ (y / t) ^ (r + 2) * C := by
  have hsf := fun f : XFace u => summable_shareV v hs (fun z => ¬ NearCQ f.1 r z ∧ f ∈ facesCQ z)
  calc |∑ f : XFace u, BfarV v r f| ≤ ∑ f : XFace u, ‖BfarV v r f‖ := by
        rw [← Real.norm_eq_abs]; exact norm_sum_le _ _
    _ ≤ ∑ f : XFace u, ∑' z, ‖shareV v (fun z => ¬ NearCQ f.1 r z ∧ f ∈ facesCQ z) z‖ :=
        sum_le_sum fun f _ => norm_tsum_le_tsum_norm (hsf f)
    _ = ∑' z, ∑ f : XFace u, ‖shareV v (fun z => ¬ NearCQ f.1 r z ∧ f ∈ facesCQ z) z‖ :=
        (Summable.tsum_finsetSum fun f _ => hsf f).symm
    _ ≤ ∑' z, (y / t) ^ (r + 2) * ‖termV (wT q u t) z‖ :=
        Summable.tsum_le_tsum (fun z => sum_share_far_leV hy hyt v hv r z) (summable_sum fun f _ => hsf f)
          (hB.2.1.mul_left _)
    _ = (y / t) ^ (r + 2) * ∑' z, ‖termV (wT q u t) z‖ := tsum_mul_left
    _ ≤ (y / t) ^ (r + 2) * C :=
        mul_le_mul_of_nonneg_left hB.2.2 (pow_nonneg (div_nonneg hy.le (hy.le.trans hyt)) _)

end Far

/-! ## 7. The time defect of `G(0)` -/

open YangMills.SignedGasReady

/-- Their absolute bound on the comparison gas at `t`, under the readiness of `QGas.log_xGq`. -/
lemma budget_ofQ {u : Axis → Side} {n : Side} (hN : ∀ c, (n : ℕ) ∣ (u c : ℕ)) {t a : ℝ} (ht : 0 < t) (ha : 0 ≤ a)
    (hsmall : (486 : ℝ) ^ 2 * fib hN * (t * Real.exp (81 * (a + 1))) ≤ 1 / 2) :
    YM.RG.SumBudget (fun z => ‖termV (wT q u t) z‖) (budget (fib hN) n t a) :=
  Gas.absolute (QGas.Clash (xd2q q u)) (wT q u t) (QGas.polySupp hN) 0 (QGas.tests hN) (QGas.supp_nonempty hN) ha
    (QGas.ready_of_le hN ht ha hsmall _ fun γ => by simp only [wT, Real.norm_of_nonneg (pow_nonneg ht.le _), le_refl])

lemma summable_A0 {u : Axis → Side} {n : Side} (hN : ∀ c, (n : ℕ) ∣ (u c : ℕ)) {β a : ℝ} (hy : 0 < QGas.yq q β)
    (ha : 0 ≤ a) (hsmall : (486 : ℝ) ^ 2 * fib hN * (QGas.yq q β * Real.exp (81 * (a + 1))) ≤ 1 / 2) :
    Summable fun z => ‖termV (A0 q u β) z‖ :=
  (Gas.absolute (QGas.Clash (xd2q q u)) (A0 q u β) (QGas.polySupp hN) 0 (QGas.tests hN) (QGas.supp_nonempty hN) ha
    (QGas.ready hN hy ha hsmall 0)).2.1

/-- **The time defect of the `ℤ_q` `G(0)` is exponentially small**: doubling the time period of `(M; n, n, n)`,
`|2 log G_M(0) − log G_{2M}(0)| ≤ (y_q/t)^{r+2} (2 budget(K_M) + budget(K_{2M}))` for `2r + 4 < M`, every
`t ≥ y_q(β)` at which `QGas.log_xGq`'s readiness holds on both tori. -/
theorem time_defect_leQ {n M : Side} (h : (n : ℕ) ∣ (M : ℕ)) {β t a : ℝ} (hy : 0 < QGas.yq q β)
    (hyt : QGas.yq q β ≤ t) (ha : 0 ≤ a)
    (hsM : (486 : ℝ) ^ 2 * fib (dvd_slabX h) * (t * Real.exp (81 * (a + 1))) ≤ 1 / 2)
    (hs2M : (486 : ℝ) ^ 2 * fib (dvd_slabX (dvd_two h)) * (t * Real.exp (81 * (a + 1))) ≤ 1 / 2)
    {r : ℕ} (h2r : 2 * r + 4 < (M : ℕ)) :
    |2 * Real.log (xGq q (slabX n M) β 0).re - Real.log (xGq q (slabX n (2 * M)) β 0).re|
      ≤ (QGas.yq q β / t) ^ (r + 2)
        * (2 * budget (fib (dvd_slabX h)) n t a + budget (fib (dvd_slabX (dvd_two h))) n t a) := by
  have hN := dvd_slabX h
  have hN2 := dvd_slabX (dvd_two h)
  have ht : 0 < t := hy.trans_le hyt
  have hsy : (486 : ℝ) ^ 2 * fib hN * (QGas.yq q β * Real.exp (81 * (a + 1))) ≤ 1 / 2 := le_trans (by gcongr) hsM
  have hsy2 : (486 : ℝ) ^ 2 * fib hN2 * (QGas.yq q β * Real.exp (81 * (a + 1))) ≤ 1 / 2 :=
    le_trans (by gcongr) hs2M
  have H := slabCov n M
  have h2r' : 2 * r + 4 < ((slabX n M timeAxis : Side) : ℕ) := by rw [slabX_time]; exact h2r
  rw [(QGas.log_xGq hN hy ha hsy 0).2, (QGas.log_xGq hN2 hy ha hsy2 0).2]
  change |2 * Gas.logSum _ (A0 q (slabX n M) β) - Gas.logSum _ (A0 q (slabX n (2 * M)) β)| ≤ _
  rw [logSum_splitV _ (summable_A0 hN hy ha hsy) r, logSum_splitV _ (summable_A0 hN2 hy ha hsy2) r,
    sum_add_distrib, sum_add_distrib, sum_anear_eqQ H β h2r', fibK_slab H]
  have h1 := abs_sum_bfar_leV hy hyt (A0 q (slabX n M) β) (QGas.norm_xact_le β 0) r (summable_A0 hN hy ha hsy)
    (budget_ofQ hN ht ha hsM)
  have h2 := abs_sum_bfar_leV hy hyt (A0 q (slabX n (2 * M)) β) (QGas.norm_xact_le β 0) r
    (summable_A0 hN2 hy ha hsy2) (budget_ofQ hN2 ht ha hs2M)
  set c := (QGas.yq q β / t) ^ (r + 2)
  set KM := budget (fib hN) n t a
  set K2 := budget (fib hN2) n t a
  have e : c * (2 * KM + K2) = 2 * (c * KM) + c * K2 := by ring
  rw [e]
  push_cast
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- **The case `M = n`**: `|2 log G_n(0) − log G_{2n}(0)| ≤ (y_q/t)^{(n−5)/2 + 2} (2 budget(K_n) + budget(K_{2n}))`
for `n ≥ 5`. -/
theorem time_defect_le_selfQ {n : Side} (hn : 5 ≤ (n : ℕ)) {β t a : ℝ} (hy : 0 < QGas.yq q β)
    (hyt : QGas.yq q β ≤ t) (ha : 0 ≤ a)
    (hsM : (486 : ℝ) ^ 2 * fib (dvd_slabX (dvd_refl (n : ℕ))) * (t * Real.exp (81 * (a + 1))) ≤ 1 / 2)
    (hs2M : (486 : ℝ) ^ 2 * fib (dvd_slabX (dvd_two (dvd_refl (n : ℕ)))) * (t * Real.exp (81 * (a + 1))) ≤ 1 / 2) :
    |2 * Real.log (xGq q (slabX n n) β 0).re - Real.log (xGq q (slabX n (2 * n)) β 0).re|
      ≤ (QGas.yq q β / t) ^ (((n : ℕ) - 5) / 2 + 2)
        * (2 * budget (fib (dvd_slabX (dvd_refl (n : ℕ)))) n t a
          + budget (fib (dvd_slabX (dvd_two (dvd_refl (n : ℕ))))) n t a) :=
  time_defect_leQ (dvd_refl (n : ℕ)) hy hyt ha hsM hs2M (by omega)

end YangMills.TimeCoverQ
