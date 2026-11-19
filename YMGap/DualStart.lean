import YMGap.ClusterReach
import YMGap.TwistProduct

/-!
# The dual `ℤ/2` start at strong coupling (2026-11-19)

## Where this comes from

Tom, 2026-11-19: "prove both" (the door from a twist-kept start, and the dual `ℤ/2` start); "Do it here" for the dual
start. Plan: `scratch_dualstart/PLAN.md`. `TwistKept` bounds the defect of the electric-flux-zero sector by the dual
`ℤ/2` defect `dDual` plus Peierls terms; this file bounds `dDual`. Its logarithm is their cluster sum
(`ClosedGasReady.log_closedSum`). The sum is split over the faces each cluster contains; the clusters near the face go
down the 16-fold covering `T_{2n} → T_n` with their Ursell term, so they cancel in the doubling defect, and the
others reach far and are paid by their cover number in their tail bound (`Ursell.log_hit_tail`).

## What is here

* `termY`, `share`, `Anear`, `Bfar`: the cluster term, its share at one of its faces, and the shares rooted at a face
  of the clusters near that face and of the others. **`logSum_split`**: `Gas.logSum = ∑_f (Anear f + Bfar f)`.
* `nearEquiv`: the clusters near a face of `T_{2n}` and near its image in `T_n`, down and up the covering;
  **`anear_proj`**: `Anear (2n) f = Anear n (projF f)`. `card_fibre`: each fibre of the covering of sites has `16`
  points; `sum_projF`; **`sum_anear_double`**: `∑_f Anear (2n) f = 16 ∑_g Anear n g`.
* **`bfar_le`**: `‖Bfar f‖ ≤ epsFar y a r = e^{−a(r+1)} γ (1 − 4γ)⁻¹`, `γ = 972 y e^{81(a+1)}`
  (`ClusterReach.reach` and `Ursell.log_hit_tail`).
* **`closedSum_defect_le`**: `|log closedSum n y − log closedSum (2n) y / 16| ≤ 12 n⁴ epsFar y a r` for
  `2r + 4 < n` and `486² y e^{81(a+1)} ≤ 1/2`.
* **`dDual_eq`**: the dual defect `log Zs(n, r) − log Zs(2n, r)/16` at `r = (1 − y)/(1 + y)` is exactly the doubling
  defect of `closedSum` (`Zs_dual_eq`: `2^{2V} Zs(m, r) = (1 + r)^{6V} closedSum(m, y)`; the extensive factors cancel).
* **`twistKept_defect_le_dual`**, `twistKept_defect_ge_dual`: the twist-kept `ℤ/2` defect is `±12 n⁴ epsFar` up to
  the Peierls terms of `TwistKept`. **`twistKeptDefect₂_le_dual`**, **`twistKeptDefect₂_ge_dual`**: at
  `SO(3) × ℤ/2` (`y = e^{−8β/7}`) the twist-kept defect is `SO(3) ⊕ 1₄`'s doubling defect up to these terms.

## Not here

A door from a twist-kept start to the terminal: line A's doors use the plain torus. Tom's reading for it: the three
planes through the time axis are the three-colour plane, `ZK` the colour-neutral sector, and the gap is needed only on
colour-neutral states.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.TorusCover

open YM YM.Lattice Finset YangMills.Z2Torus YangMills.ClosedGas YM.Push.AbsoluteSums
open scoped Classical

/-- The cluster term at coupling `y`. -/
def termY (m : Side) (y : ℝ) (z : Ursell.Clusters (ClosedGas.Poly m)) : ℝ := Gas.term (Clash m) (wPoly m y) z

/-- The share of a cluster's term at one of its faces, when `P` holds of the cluster. -/
def share (m : Side) (y : ℝ) (P : Ursell.Clusters (ClosedGas.Poly m) → Prop) (z : Ursell.Clusters (ClosedGas.Poly m)) :
    ℝ :=
  if P z then termY m y z / (facesC z).card else 0

/-- The share, rooted at the face `f`, of the clusters near `f`. -/
def Anear (m : Side) (y : ℝ) (r : ℕ) (f : Face (Per m)) : ℝ :=
  ∑' z, share m y (fun z => NearC f.1 r z ∧ f ∈ facesC z) z

/-- The share, rooted at the face `f`, of the clusters through `f` that are not near it. -/
def Bfar (m : Side) (y : ℝ) (r : ℕ) (f : Face (Per m)) : ℝ :=
  ∑' z, share m y (fun z => ¬ NearC f.1 r z ∧ f ∈ facesC z) z

lemma facesC_nonempty {m : Side} (z : Ursell.Clusters (ClosedGas.Poly m)) : (facesC z).Nonempty := by
  obtain ⟨p, hp⟩ := (z.2 none).2.1
  exact ⟨p, mem_biUnion.mpr ⟨none, mem_univ _, hp⟩⟩

lemma summable_termY (m : Side) {y a : ℝ} (ha : 0 ≤ a) (hsmall : (486 : ℝ) ^ 2 * (y * Real.exp (81 * (a + 1))) ≤ 1 / 2)
    (hy0 : 0 < y) : Summable (termY m y) :=
  (Gas.absolute (Clash m) (wPoly m y) (polySupp m) 0 (tests m) (supp_nonempty m) ha
    (ready m hy0.le ha hsmall hy0)).2.1.of_norm

lemma share_le {m : Side} (y : ℝ) (P : Ursell.Clusters (ClosedGas.Poly m) → Prop) (z : Ursell.Clusters (ClosedGas.Poly m)) :
    ‖share m y P z‖ ≤ ‖termY m y z‖ := by
  unfold share
  split_ifs
  · rw [norm_div]
    have h1 : (1 : ℝ) ≤ ‖((facesC z).card : ℝ)‖ := by
      rw [Real.norm_natCast]; exact_mod_cast card_pos.mpr (facesC_nonempty z)
    exact div_le_self (norm_nonneg _) h1
  · simp

lemma summable_share (m : Side) {y a : ℝ} (ha : 0 ≤ a)
    (hsmall : (486 : ℝ) ^ 2 * (y * Real.exp (81 * (a + 1))) ≤ 1 / 2) (hy0 : 0 < y)
    (P : Ursell.Clusters (ClosedGas.Poly m) → Prop) : Summable (share m y P) :=
  Summable.of_norm_bounded (summable_termY m ha hsmall hy0).norm fun z => share_le y P z

/-- A cluster's term is the sum of its shares over its faces. -/
lemma termY_eq_sum (m : Side) (y : ℝ) (z : Ursell.Clusters (ClosedGas.Poly m)) :
    termY m y z = ∑ f, share m y (fun z => f ∈ facesC z) z := by
  have hc : ((facesC z).card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr (facesC_nonempty z)).ne'
  have hout : ∀ f ∈ (univ : Finset (Face (Per m))), f ∉ facesC z → share m y (fun z => f ∈ facesC z) z = 0 :=
    fun f _ hf => by simp [share, hf]
  have hin : ∀ f ∈ facesC z, share m y (fun z => f ∈ facesC z) z = termY m y z / (facesC z).card :=
    fun f hf => by simp [share, hf]
  rw [← Finset.sum_subset (subset_univ (facesC z)) hout, Finset.sum_congr rfl hin, sum_const, nsmul_eq_mul]
  field_simp

lemma share_split {m : Side} (y : ℝ) (r : ℕ) (f : Face (Per m)) (z : Ursell.Clusters (ClosedGas.Poly m)) :
    share m y (fun z => f ∈ facesC z) z
      = share m y (fun z => NearC f.1 r z ∧ f ∈ facesC z) z + share m y (fun z => ¬ NearC f.1 r z ∧ f ∈ facesC z) z := by
  by_cases hf : f ∈ facesC z <;> by_cases hn : NearC f.1 r z <;> simp [share, hf, hn]

/-- **The cluster sum split over the faces**: `Gas.logSum = ∑_f (Anear f + Bfar f)`. -/
theorem logSum_split (m : Side) {y a : ℝ} (ha : 0 ≤ a)
    (hsmall : (486 : ℝ) ^ 2 * (y * Real.exp (81 * (a + 1))) ≤ 1 / 2) (hy0 : 0 < y) (r : ℕ) :
    Gas.logSum (Clash m) (wPoly m y) = ∑ f, (Anear m y r f + Bfar m y r f) := by
  have hsum := summable_share m ha hsmall hy0
  have e1 : Gas.logSum (Clash m) (wPoly m y) = ∑' z, ∑ f, share m y (fun z => f ∈ facesC z) z :=
    tsum_congr (termY_eq_sum m y)
  have e2 : ∑' z, ∑ f, share m y (fun z => f ∈ facesC z) z = ∑ f, ∑' z, share m y (fun z => f ∈ facesC z) z :=
    Summable.tsum_finsetSum fun f _ => hsum (fun z => f ∈ facesC z)
  have e3 : ∀ f, ∑' z, share m y (fun z => f ∈ facesC z) z = Anear m y r f + Bfar m y r f := fun f =>
    (tsum_congr (share_split y r f)).trans
      (Summable.tsum_add (hsum (fun z => NearC f.1 r z ∧ f ∈ facesC z)) (hsum (fun z => ¬ NearC f.1 r z ∧ f ∈ facesC z)))
  rw [e1, e2]
  exact sum_congr rfl fun f _ => e3 f

/-! ### The near part through the covering -/

/-- A share sum is the sum over the clusters where `P` holds. -/
lemma tsum_share (m : Side) (y : ℝ) (P : Ursell.Clusters (ClosedGas.Poly m) → Prop) :
    ∑' z, share m y P z = ∑' z : {z // P z}, termY m y z.1 / (facesC z.1).card := by
  have h : share m y P = Set.indicator {z | P z} (fun z => termY m y z / (facesC z).card) := by
    funext z
    by_cases hz : P z
    · rw [Set.indicator_of_mem (show z ∈ {z | P z} from hz)]; simp [share, hz]
    · rw [Set.indicator_of_notMem (show z ∉ {z | P z} from hz)]; simp [share, hz]
  rw [h, ← _root_.tsum_subtype]
  rfl

section Cover

variable (n : Side)

/-- **The clusters near a face, down and up the covering.** -/
def nearEquiv {r : ℕ} (h2r : 2 * r + 4 < n.val) (f : Face (Per (2 * n))) :
    {z : Ursell.Clusters (ClosedGas.Poly (2 * n)) // NearC f.1 r z ∧ f ∈ facesC z} ≃
      {w : Ursell.Clusters (ClosedGas.Poly n) // NearC (projF n f).1 r w ∧ projF n f ∈ facesC w} where
  toFun z := ⟨projClu n h2r z.1 z.2.1, nearC_proj n h2r z.1 z.2.1,
    (mem_facesC_proj n h2r z.1 z.2.1 (by simp)).mpr z.2.2⟩
  invFun w := ⟨liftClu n (x := f.1) h2r w.1 w.2.1, nearC_lift n (x := f.1) h2r w.1 w.2.1, by
    have h := w.2.2
    rw [← projClu_liftClu n (x := f.1) h2r w.1 w.2.1] at h
    exact (mem_facesC_proj n h2r _ (nearC_lift n (x := f.1) h2r w.1 w.2.1) (by simp)).mp h⟩
  left_inv z := Subtype.ext (liftClu_projClu n h2r z.1 z.2.1)
  right_inv w := Subtype.ext (projClu_liftClu n (x := f.1) h2r w.1 w.2.1)

/-- **The near share is kept by the covering**: `Anear (2n) f = Anear n (projF f)`. -/
theorem anear_proj (y : ℝ) {r : ℕ} (h2r : 2 * r + 4 < n.val) (f : Face (Per (2 * n))) :
    Anear (2 * n) y r f = Anear n y r (projF n f) := by
  unfold Anear
  rw [tsum_share, tsum_share]
  refine Eq.trans ?_ ((nearEquiv n h2r f).tsum_eq fun w => termY n y w.1 / (facesC w.1).card)
  refine tsum_congr fun z => ?_
  show termY (2 * n) y z.1 / (facesC z.1).card
    = termY n y (projClu n h2r z.1 z.2.1) / (facesC (projClu n h2r z.1 z.2.1)).card
  rw [card_facesC_proj]
  unfold termY
  rw [term_projClu]

/-- Each fibre of the covering of sites has `16` points. -/
lemma card_fibre (y : Site n) : #{x : Site (2 * n) | proj n x = y} = 16 := by
  have hr : ∀ y : Site n, y ∈ Set.range (proj n) := fun y => ⟨liftV n y, proj_liftV n y⟩
  have he : ∀ y : Site n, #{x : Site (2 * n) | proj n x = y} = #{x : Site (2 * n) | proj n x = 0} :=
    fun y => AddMonoidHom.card_fiber_eq_of_mem_range (proj n) (hr y) (hr 0)
  have htot : #(univ : Finset (Site (2 * n))) = ∑ y : Site n, #{x : Site (2 * n) | proj n x = y} :=
    card_eq_sum_card_fiberwise fun x _ => mem_univ _
  rw [sum_congr rfl fun y _ => he y, sum_const, card_univ, card_univ, site_card, site_card] at htot
  have key : n.val ^ 4 * #{x : Site (2 * n) | proj n x = 0} = n.val ^ 4 * 16 := by
    rw [← smul_eq_mul, ← htot, two_val]; ring
  rw [he y]
  exact Nat.eq_of_mul_eq_mul_left (by positivity) key

lemma sum_comp_proj (H : Site n → ℝ) : ∑ x : Site (2 * n), H (proj n x) = 16 * ∑ y, H y := by
  rw [Finset.sum_comp H (proj n), image_univ_of_surjective fun y => ⟨liftV n y, proj_liftV n y⟩, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [card_fibre, nsmul_eq_mul]
  norm_num

/-- **A sum over the faces of the double torus through the covering is `16` times the sum below.** -/
theorem sum_projF (h : Face (Per n) → ℝ) : ∑ f : Face (Per (2 * n)), h (projF n f) = 16 * ∑ g, h g := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  exact sum_comp_proj n fun y => ∑ q, h (y, q)

/-- **The near parts double exactly**: `∑_f Anear (2n) f = 16 ∑_g Anear n g`. -/
theorem sum_anear_double (y : ℝ) {r : ℕ} (h2r : 2 * r + 4 < n.val) :
    ∑ f : Face (Per (2 * n)), Anear (2 * n) y r f = 16 * ∑ g, Anear n y r g := by
  rw [← sum_projF n (Anear n y r)]
  exact sum_congr rfl fun f _ => anear_proj n y h2r f

end Cover

/-! ### The far part -/

/-- The bound on the far share at one face: `e^{−a(r+1)} γ (1 − q)⁻¹`, `γ = 972 y e^{81(a+1)}`, `q = 4γ`. -/
def epsFar (y a : ℝ) (r : ℕ) : ℝ :=
  Real.exp (-(a * (r + 1))) * (972 * (y * Real.exp (81 * (a + 1)))
    * (1 - 4 * (972 * (y * Real.exp (81 * (a + 1)))))⁻¹)

/-- **The far share at a face is paid by the cover number**: `‖Bfar f‖ ≤ e^{−a(r+1)} γ (1 − q)⁻¹`. -/
theorem bfar_le (m : Side) {y a : ℝ} (ha : 0 ≤ a)
    (hsmall : (486 : ℝ) ^ 2 * (y * Real.exp (81 * (a + 1))) ≤ 1 / 2) (hy0 : 0 < y) (r : ℕ) (f : Face (Per m)) :
    ‖Bfar m y r f‖ ≤ epsFar y a r := by
  obtain ⟨h0, hS, hle⟩ :=
    Ursell.log_hit_tail (Clash m) (polySupp m) 0 (tests m) (ready m hy0.le ha hsmall hy0) ha 0 f.1
  have hw : ∀ γ, 0 ≤ ‖wPoly m y γ‖ := fun γ => norm_nonneg _
  unfold epsFar
  refine (tsum_of_norm_bounded (hS.mul_left (Real.exp (-(a * (r + 1))))).hasSum fun z => ?_).trans ?_
  · simp only [share]
    by_cases hP : ¬ NearC f.1 r z ∧ f ∈ facesC z
    · rw [if_pos hP]
      obtain ⟨hn, hf⟩ := hP
      obtain ⟨j, -, hj⟩ := mem_biUnion.mp hf
      have hfU : f.1 ∈ Ursell.unionOf (polySupp m) z.2 := mem_biUnion.mpr ⟨j, mem_univ _, base_mem m hj⟩
      rw [if_pos ⟨Nat.zero_le _, hfU⟩]
      have hnorm : ‖termY m y z / (facesC z).card‖ ≤ Ursell.clusters (Clash m) (fun γ => ‖wPoly m y γ‖) z.2 := by
        rw [← Gas.term_nonneg (Clash m) (wPoly m y) z, norm_div]
        have h1 : (1 : ℝ) ≤ ‖((facesC z).card : ℝ)‖ := by
          rw [Real.norm_natCast]; exact_mod_cast card_pos.mpr (facesC_nonempty z)
        exact div_le_self (norm_nonneg _) h1
      have hcl := Ursell.clusters_nonneg (Clash m) hw z.2
      by_cases hco : Ursell.coefficient (Clash m) z.2 = 0
      · have h0' : Ursell.clusters (Clash m) (fun γ => ‖wPoly m y γ‖) z.2 = 0 := by
          simp [Ursell.clusters, hco]
        rw [h0'] at hnorm
        rw [h0', zero_mul, mul_zero]
        exact hnorm
      · simp only [NearC, Near] at hn
        push Not at hn
        obtain ⟨i, p, hp, hlt⟩ := hn
        have hR := reach z.2 hco hj hp
        have hcur : Real.exp (a * (r + 1)) ≤ Trees.currency 0 a (Ursell.unionOf (polySupp m) z.2) := by
          unfold Trees.currency
          refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ ha)
          have : r + 1 ≤ coverNumber 0 (Ursell.unionOf (polySupp m) z.2) := by omega
          exact_mod_cast this
        calc ‖termY m y z / (facesC z).card‖
            ≤ Ursell.clusters (Clash m) (fun γ => ‖wPoly m y γ‖) z.2 := hnorm
          _ = Real.exp (-(a * (r + 1))) * (Ursell.clusters (Clash m) (fun γ => ‖wPoly m y γ‖) z.2
                * Real.exp (a * (r + 1))) := by
              rw [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
          _ ≤ _ := by gcongr
    · rw [if_neg hP, norm_zero]
      exact mul_nonneg (Real.exp_pos _).le (h0 z)
  · rw [tsum_mul_left]
    refine mul_le_mul_of_nonneg_left (hle.trans (le_of_eq ?_)) (Real.exp_pos _).le
    ring

lemma abs_sum_bfar_le (m : Side) {y a : ℝ} (ha : 0 ≤ a)
    (hsmall : (486 : ℝ) ^ 2 * (y * Real.exp (81 * (a + 1))) ≤ 1 / 2) (hy0 : 0 < y) (r : ℕ) :
    |∑ f : Face (Per m), Bfar m y r f| ≤ 6 * (m.val : ℝ) ^ 4 * epsFar y a r := by
  calc |∑ f : Face (Per m), Bfar m y r f| ≤ ∑ f : Face (Per m), |Bfar m y r f| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _f : Face (Per m), epsFar y a r :=
        sum_le_sum fun f _ => by rw [← Real.norm_eq_abs]; exact bfar_le m ha hsmall hy0 r f
    _ = 6 * (m.val : ℝ) ^ 4 * epsFar y a r := by
        rw [sum_const, card_univ, card_face, nsmul_eq_mul]; push_cast; ring

/-! ### The dual defect -/

/-- **The doubling defect of the closed-field sum decays with the radius**:
`|log closedSum n − log closedSum (2n)/16| ≤ 12 n⁴ e^{−a(r+1)} γ (1 − q)⁻¹` for `2r + 4 < n`. -/
theorem closedSum_defect_le (n : Side) {y a : ℝ} (ha : 0 ≤ a)
    (hsmall : (486 : ℝ) ^ 2 * (y * Real.exp (81 * (a + 1))) ≤ 1 / 2) (hy0 : 0 < y) {r : ℕ}
    (h2r : 2 * r + 4 < n.val) :
    |Real.log (closedSum n y) - Real.log (closedSum (2 * n) y) / 16| ≤ 12 * (n.val : ℝ) ^ 4 * epsFar y a r := by
  rw [log_closedSum n ha hsmall hy0, log_closedSum (2 * n) ha hsmall hy0, logSum_split n ha hsmall hy0 r,
    logSum_split (2 * n) ha hsmall hy0 r, sum_add_distrib, sum_add_distrib, sum_anear_double n y h2r]
  have h1 := abs_sum_bfar_le n ha hsmall hy0 r
  have h2 : |∑ f : Face (Per (2 * n)), Bfar (2 * n) y r f| ≤ 16 * (6 * (n.val : ℝ) ^ 4 * epsFar y a r) := by
    refine (abs_sum_bfar_le (2 * n) ha hsmall hy0 r).trans (le_of_eq ?_)
    rw [two_val]; push_cast; ring
  set K := 6 * (n.val : ℝ) ^ 4 * epsFar y a r with hK
  rw [show 12 * (n.val : ℝ) ^ 4 * epsFar y a r = 2 * K by rw [hK]; ring]
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-! ### Into the twist-kept defect -/

section Join

open YangMills.Z2Poisson YangMills.Centreless YangMills.TwistKept YangMills.TwistProduct

/-- `2^{2V} Zs(m, r) = (1 + r)^{6V} closedSum(m, y)` at `r = (1 − y)/(1 + y)` (the lines of `TwistKept.Zs_ge`). -/
lemma Zs_dual_eq (m : Side) {y : ℝ} (hy : 0 < y) (hy1 : y < 1) :
    2 ^ (2 * m.val ^ 4) * Zs m ((1 - y) / (1 + y))
      = (1 + (1 - y) / (1 + y)) ^ (6 * m.val ^ 4) * closedSum m y := by
  set r := (1 - y) / (1 + y) with hr
  set V := m.val ^ 4 with hV
  have hc := closedSum_eq m hy.le hy1
  have hT : ((kerT (d2 m)).card : ℝ) = (kerM (d1 m)).card := by exact_mod_cast card_kerT_d2_eq m
  rw [card_kerM_d2, hT] at hc
  have hK := card_kerM_d1_pos m
  have := hc
  rw [mul_assoc, mul_assoc] at this
  exact mul_left_cancel₀ hK.ne' (by linarith [this] : (kerM (d1 m)).card * (2 ^ (2 * V) * Zs m r)
    = (kerM (d1 m)).card * ((1 + r) ^ (6 * V) * closedSum m y))

/-- **The dual defect is the doubling defect of the closed-field sum**: the extensive factors cancel. -/
theorem dDual_eq (n : Side) {y : ℝ} (hy : 0 < y) (hy1 : y < 1) :
    Real.log (Zs n ((1 - y) / (1 + y))) - Real.log (Zs (2 * n) ((1 - y) / (1 + y))) / 16
      = Real.log (closedSum n y) - Real.log (closedSum (2 * n) y) / 16 := by
  have key : ∀ m : Side, Real.log (Zs m ((1 - y) / (1 + y)))
      = ((6 * m.val ^ 4 : ℕ) : ℝ) * Real.log (1 + (1 - y) / (1 + y)) + Real.log (closedSum m y)
        - ((2 * m.val ^ 4 : ℕ) : ℝ) * Real.log 2 := by
    intro m
    have h := Zs_dual_eq m hy hy1
    have hr : 0 < (1 - y) / (1 + y) := div_pos (by linarith) (by linarith)
    have hZ := Zs_pos m hr
    have hA := pow_pos (one_add_dual_pos hy.le hy1) (6 * m.val ^ 4)
    have hcl := closedSum_pos m hy
    have hl := congrArg Real.log h
    rw [Real.log_mul (by positivity) hZ.ne', Real.log_mul hA.ne' hcl.ne', Real.log_pow, Real.log_pow] at hl
    linarith
  rw [key n, key (2 * n), two_val]
  push_cast
  ring

/-- **The twist-kept defect at strong coupling, the dual defect bounded**: the defect of the electric-flux-zero
sector is at most `12 n⁴ e^{−a(r+1)} γ (1 − q)⁻¹` plus the Peierls terms of `TwistKept.twistKept_defect_le_decay`. -/
theorem twistKept_defect_le_dual (n : Side) {y a : ℝ} (ha : 0 ≤ a)
    (hsmall : (486 : ℝ) ^ 2 * (y * Real.exp (81 * (a + 1))) ≤ 1 / 2) (hy0 : 0 < y) {r : ℕ}
    (h2r : 2 * r + 4 < n.val)
    (hg1 : 12 * (n.val : ℝ) ^ 4 * (486 ^ 2 * y) ^ (n.val ^ 2) < 1)
    (hg2 : 12 * ((2 * n : Side).val : ℝ) ^ 4 * (486 ^ 2 * y) ^ ((2 * n : Side).val ^ 2) < 1) :
    Real.log (ZK n y) - Real.log (ZK (2 * n) y) / 16
      ≤ 12 * (n.val : ℝ) ^ 4 * epsFar y a r
        + Real.log (1 + 7 * (12 * (n.val : ℝ) ^ 4 * (486 ^ 2 * y) ^ (n.val ^ 2)
            / (1 - 12 * (n.val : ℝ) ^ 4 * (486 ^ 2 * y) ^ (n.val ^ 2))))
        - Real.log (1 - 12 * ((2 * n : Side).val : ℝ) ^ 4 * (486 ^ 2 * y) ^ ((2 * n : Side).val ^ 2)) / 16 := by
  have hE : 1 ≤ Real.exp (81 * (a + 1)) := Real.one_le_exp (by positivity)
  have hyE : y ≤ y * Real.exp (81 * (a + 1)) := le_mul_of_one_le_right hy0.le hE
  have hCy : (486 : ℝ) ^ 2 * y ≤ 1 / 2 := by linarith
  have hy1 : y < 1 := by linarith
  have h := twistKept_defect_le_decay n hy0 hy1 hCy hg1 hg2
  rw [dDual_eq n hy0 hy1] at h
  have hd := (abs_le.mp (closedSum_defect_le n ha hsmall hy0 h2r)).2
  linarith

/-- **At `SO(3) × ℤ/2`**: the twist-kept defect of the product is at most `SO(3) ⊕ 1₄`'s doubling defect plus
`12 m⁴ e^{−a(r+1)} γ (1 − q)⁻¹` plus the Peierls terms, at `y = e^{−2·(4/7)β}`. -/
theorem twistKeptDefect₂_le_dual (m : Side) {β a : ℝ} (hβ : 0 < β) (ha : 0 ≤ a)
    (hsmall : (486 : ℝ) ^ 2 * (Real.exp (-2 * (4 / 7 * β)) * Real.exp (81 * (a + 1))) ≤ 1 / 2) {r : ℕ}
    (h2r : 2 * r + 4 < m.val) :
    twistKeptDefect₂ m β ≤ StiffnessDoor.doublingDefect gaugeSO m β
      + (12 * (m.val : ℝ) ^ 4 * epsFar (Real.exp (-2 * (4 / 7 * β))) a r
        + Real.log (1 + 7 * (Gs m (Real.exp (-2 * (4 / 7 * β))) / Peven m (Real.exp (-2 * (4 / 7 * β)))))
        - Real.log (Peven (2 * m) (Real.exp (-2 * (4 / 7 * β)))) / 16) := by
  have hy0 : 0 < Real.exp (-2 * (4 / 7 * β)) := Real.exp_pos _
  have hy1 : Real.exp (-2 * (4 / 7 * β)) < 1 := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by nlinarith)
  have h := twistKeptDefect₂_le m hβ
  rw [dDual_eq m hy0 hy1] at h
  have hd := (abs_le.mp (closedSum_defect_le m ha hsmall hy0 h2r)).2
  linarith

/-- **From below**: the twist-kept `ℤ/2` defect is at least `−12 n⁴ e^{−a(r+1)} γ (1 − q)⁻¹` plus the Peierls terms of
`TwistKept.twistKept_defect_ge`. -/
theorem twistKept_defect_ge_dual (n : Side) {y a : ℝ} (ha : 0 ≤ a)
    (hsmall : (486 : ℝ) ^ 2 * (y * Real.exp (81 * (a + 1))) ≤ 1 / 2) (hy0 : 0 < y) {r : ℕ}
    (h2r : 2 * r + 4 < n.val) :
    -(12 * (n.val : ℝ) ^ 4 * epsFar y a r) + Real.log (Peven n y)
        - Real.log (1 + 7 * (Gs (2 * n) y / Peven (2 * n) y)) / 16
      ≤ Real.log (ZK n y) - Real.log (ZK (2 * n) y) / 16 := by
  have hE : 1 ≤ Real.exp (81 * (a + 1)) := Real.one_le_exp (by positivity)
  have hyE : y ≤ y * Real.exp (81 * (a + 1)) := le_mul_of_one_le_right hy0.le hE
  have hy1 : y < 1 := by linarith
  have h := twistKept_defect_ge n hy0 hy1
  rw [dDual_eq n hy0 hy1] at h
  have hd := (abs_le.mp (closedSum_defect_le n ha hsmall hy0 h2r)).1
  linarith

/-- **At `SO(3) × ℤ/2`, from below**: the twist-kept defect of the product is at least `SO(3) ⊕ 1₄`'s doubling defect
minus `12 m⁴ e^{−a(r+1)} γ (1 − q)⁻¹` plus the Peierls terms. With `twistKeptDefect₂_le_dual`: the two differ by terms
that fall with the side. -/
theorem twistKeptDefect₂_ge_dual (m : Side) {β a : ℝ} (hβ : 0 < β) (ha : 0 ≤ a)
    (hsmall : (486 : ℝ) ^ 2 * (Real.exp (-2 * (4 / 7 * β)) * Real.exp (81 * (a + 1))) ≤ 1 / 2) {r : ℕ}
    (h2r : 2 * r + 4 < m.val) :
    StiffnessDoor.doublingDefect gaugeSO m β
      + (-(12 * (m.val : ℝ) ^ 4 * epsFar (Real.exp (-2 * (4 / 7 * β))) a r)
        + Real.log (Peven m (Real.exp (-2 * (4 / 7 * β))))
        - Real.log (1 + 7 * (Gs (2 * m) (Real.exp (-2 * (4 / 7 * β)))
            / Peven (2 * m) (Real.exp (-2 * (4 / 7 * β))))) / 16)
      ≤ twistKeptDefect₂ m β := by
  have hy0 : 0 < Real.exp (-2 * (4 / 7 * β)) := Real.exp_pos _
  have hy1 : Real.exp (-2 * (4 / 7 * β)) < 1 := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by nlinarith)
  have h := twistKeptDefect₂_ge m hβ
  rw [dDual_eq m hy0 hy1] at h
  have hd := (abs_le.mp (closedSum_defect_le m ha hsmall hy0 h2r)).1
  linarith

end Join

end YangMills.TorusCover
