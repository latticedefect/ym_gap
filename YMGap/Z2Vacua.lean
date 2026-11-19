import YMGap.Z2Count

/-!
# The eight vacua of a `ℤ/2` gauge field: the doubling defect stays above `(45/16) log 2` (2026-11-19)

## Where this comes from

Tom, 2026-11-19, "Yes, prove it", and "if its degenerate doesn't noether theory with the momentum give positivty?".
A `ℤ/2` gauge field at weak coupling has, on each spatial slice of the torus, eight degenerate vacua (one per
`ℤ/2` holonomy class of the slice). The doubling defect of the torus then keeps the constant `(15/16) log 8`: it does
not fall exponentially. This file proves the inequality behind it, for the explicit sum
`Zs n q = ∑_s q^{|d1 s|}` over `ℤ/2` link fields (`q = e^{−2β}`).

## What is here

* `Zs n q`, `closedSum n q = ∑_{d2 ω = 0} q^{|ω|}`, `evenSum n q` (the same over the closed fields with zero flux
  through the six coordinate 2-tori), `Peven n q = evenSum / closedSum`.
* **`closedSum_eq`** (Poisson for `d2ᵀ`, and the duality of cubes and links):
  `|Z²| Zs(n, r) = |Z₃| (1 + r)^{6V} closedSum(n, q)` with `r = (1 − q)/(1 + q)`.
* **`Zs_lower`** (side `n`): `Zs(n, q) ≥ 2^{3+3V} Peven(n, q) Zs(n, r) / (1 + r)^{6V}`. The 64 classes of
  2-cycles (sums of coordinate tori plus boundaries) are distinct (`coset_injective`, by the co-tori), and their
  sum is `64 · evenSum` by the characters of `(ℤ/2)⁶`.
* **`Zs_upper`** (any side): `Zs(m, q) ≤ 2^{3+3V} Zs(m, r) / (1 + r)^{6V}`.
* **`vacuum_bound`**: `log Zs(n,q) − log Zs(2n,q)/16 ≥ (45/16) log 2 + log Peven(n,q) + (log Zs(n,r) − log Zs(2n,r)/16)`.

The counts enter only through `|Z¹| ≤ 2^{V+3}` (`card_kerM_d1_le`) and the rank of the transpose.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.Z2Torus

open YM YM.Lattice Finset Matrix YangMills.Z2Poisson

variable (n : Side)

lemma card_plaqAxes : Fintype.card PlaqAxes = 6 := by decide

lemma card_face : Fintype.card (Face (Per n)) = 6 * n.val ^ 4 := by
  rw [Fintype.card_prod, site_card, card_plaqAxes, mul_comm]

lemma card_edge : Fintype.card (Edge (Site n)) = 4 * n.val ^ 4 := by
  rw [Fintype.card_prod, site_card, Fintype.card_fin, mul_comm]

lemma card_cube : Fintype.card (Cube n) = 4 * n.val ^ 4 := card_edge n

/-- The `ℤ/2` gauge sum `∑_s q^{|d1 s|}`. -/
def Zs (q : ℝ) : ℝ := ∑ s : Edge (Site n) → ZMod 2, q ^ wt (d1 n *ᵥ s)

/-- The closed plaquette fields. -/
def closedSet : Finset (Face (Per n) → ZMod 2) := univ.filter fun ω => d2 n *ᵥ ω = 0

/-- The flux of `ω` through the six coordinate 2-tori through `0`. -/
def AllEven (ω : Face (Per n) → ZMod 2) : Prop := ∀ q : PlaqAxes, torus n q 0 ⬝ᵥ ω = 0

instance (ω : Face (Per n) → ZMod 2) : Decidable (AllEven n ω) := by unfold AllEven; infer_instance

def closedSum (q : ℝ) : ℝ := ∑ ω ∈ closedSet n, q ^ wt ω

def evenSum (q : ℝ) : ℝ := ∑ ω ∈ (closedSet n).filter (AllEven n), q ^ wt ω

/-- The probability that a closed field has even flux through all six coordinate tori. -/
def Peven (q : ℝ) : ℝ := evenSum n q / closedSum n q

lemma kerT_d2T : kerT (d2 n)ᵀ = closedSet n := by simp [kerT, closedSet, transpose_transpose]

lemma kerM_d2T : kerM (d2 n)ᵀ = kerT (d2 n) := rfl

lemma one_add_dual {q : ℝ} (hq : 0 ≤ q) : 1 + (1 - q) / (1 + q) = 2 / (1 + q) := by
  field_simp; ring

lemma dual_dual {q : ℝ} (hq : 0 ≤ q) : (1 - (1 - q) / (1 + q)) / (1 + (1 - q) / (1 + q)) = q := by
  have : (1 + q) ≠ 0 := by positivity
  field_simp; ring

lemma one_add_dual_pos {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) : 0 < 1 + (1 - q) / (1 + q) := by
  have : 0 < (1 - q) / (1 + q) := div_pos (by linarith) (by linarith)
  linarith

/-- **The closed sum is the dual gauge sum**: `|Z²| Zs(n, r) = |Z₃| (1 + r)^{6V} closedSum(n, q)`. -/
theorem closedSum_eq {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) :
    ((kerM (d2 n)).card : ℝ) * Zs n ((1 - q) / (1 + q))
      = ((kerT (d2 n)).card : ℝ) * (1 + (1 - q) / (1 + q)) ^ (6 * n.val ^ 4) * closedSum n q := by
  set r := (1 - q) / (1 + q) with hr
  have hP := poisson (d2 n)ᵀ (fun w => r ^ wt w) 0
  simp only [zero_add] at hP
  rw [kerT_d2T, kerM_d2T] at hP
  have hcard : ((kerT (d2 n)ᵀ).card : ℝ) = (kerM (d2 n)).card := by
    rw [kerT_d2T]; simp [closedSet, kerM]
  have hsum : ∑ σ : Cube n → ZMod 2, r ^ wt ((d2 n)ᵀ *ᵥ σ) = Zs n r := by
    rw [Zs]; exact sum_d2T_eq_sum_d1 n (fun k => r ^ k)
  have hr1 : 1 + r ≠ 0 := (one_add_dual_pos hq hq1).ne'
  simp only [hat_weight r hr1, card_face, dotProduct_zero, sgn_zero, mul_one] at hP
  rw [← kerT_d2T, hcard, hsum] at hP
  rw [hP, closedSum, mul_assoc]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun ω _ => ?_
  rw [hr, dual_dual hq]

/-- The cycle of class `h`: the sum of the coordinate tori with `h_q = 1`. -/
def cyc (h : PlaqAxes → ZMod 2) : Face (Per n) → ZMod 2 := fun p => ∑ q, h q * torus n q 0 p

lemma cotorus_dot_cyc (h : PlaqAxes → ZMod 2) (q : PlaqAxes) : cotorus n q ⬝ᵥ cyc n h = h q := by
  have : cotorus n q ⬝ᵥ cyc n h = ∑ q', h q' * (cotorus n q ⬝ᵥ torus n q' 0) := by
    simp only [dotProduct, cyc, mul_sum, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun q' _ => sum_congr rfl fun p _ => by ring
  rw [this, sum_eq_single q]
  · rw [cotorus_dot_torus, if_pos rfl, mul_one]
  · intro q' _ hq'; rw [cotorus_dot_torus, if_neg (Ne.symm hq'), mul_zero]
  · simp

lemma cotorus_dot_bdry (q : PlaqAxes) (σ : Cube n → ZMod 2) : cotorus n q ⬝ᵥ ((d2 n)ᵀ *ᵥ σ) = 0 := by
  rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec, cotorus_mem_kerM, dotProduct_zero]

lemma dot_cyc (ω : Face (Per n) → ZMod 2) (h : PlaqAxes → ZMod 2) :
    ω ⬝ᵥ cyc n h = ∑ q, h q * (torus n q 0 ⬝ᵥ ω) := by
  simp only [dotProduct, cyc, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => sum_congr rfl fun p _ => by ring

lemma d1T_d2T (σ : Cube n → ZMod 2) : (d1 n)ᵀ *ᵥ ((d2 n)ᵀ *ᵥ σ) = 0 := by
  rw [kerT_iff]
  intro s
  rw [mulVec_transpose, ← dotProduct_mulVec, d2_d1, dotProduct_zero]

lemma cyc_mem (h : PlaqAxes → ZMod 2) : (d1 n)ᵀ *ᵥ cyc n h = 0 := by
  have : cyc n h = ∑ q, h q • torus n q 0 := by
    funext p; simp [cyc, Finset.sum_apply, smul_eq_mul]
  rw [this, mulVec_sum]
  refine sum_eq_zero fun q _ => ?_
  rw [mulVec_smul, torus_mem_kerT, smul_zero]

/-- **The 64 classes are distinct.** -/
theorem coset_injective : Set.InjOn (fun x : (PlaqAxes → ZMod 2) × (Face (Per n) → ZMod 2) => cyc n x.1 + x.2)
    ((univ ×ˢ rangeM (d2 n)ᵀ : Finset ((PlaqAxes → ZMod 2) × (Face (Per n) → ZMod 2))) :
      Set ((PlaqAxes → ZMod 2) × (Face (Per n) → ZMod 2))) := by
  rintro ⟨h, u⟩ hu ⟨h', u'⟩ hu' heq
  simp only [coe_product, coe_univ, Set.mem_prod, Set.mem_univ, true_and, mem_coe] at hu hu'
  obtain ⟨σ, -, rfl⟩ := mem_image.mp hu
  obtain ⟨σ', -, rfl⟩ := mem_image.mp hu'
  simp only at heq
  have hh : h = h' := by
    funext q
    have := congrArg (cotorus n q ⬝ᵥ ·) heq
    simp only [dotProduct_add, cotorus_dot_cyc, cotorus_dot_bdry, add_zero] at this
    exact this
  subst hh
  simp only [Prod.mk.injEq, true_and]
  exact add_left_cancel heq

lemma sum_sgn_cyc (ω : Face (Per n) → ZMod 2) :
    ∑ h : PlaqAxes → ZMod 2, sgn (ω ⬝ᵥ cyc n h) = if AllEven n ω then 64 else 0 := by
  simp only [dot_cyc, sgn_sum]
  rw [show (univ : Finset (PlaqAxes → ZMod 2)) = Fintype.piFinset fun _ => univ from Fintype.piFinset_univ.symm,
    ← Finset.prod_univ_sum (t := fun _ => univ) (f := fun q a => sgn (a * (torus n q 0 ⬝ᵥ ω)))]
  have e : ∀ q : PlaqAxes, ∑ a : ZMod 2, sgn (a * (torus n q 0 ⬝ᵥ ω))
      = if torus n q 0 ⬝ᵥ ω = 0 then 2 else 0 := by
    intro q
    rw [show (univ : Finset (ZMod 2)) = {0, 1} from rfl, sum_pair (by decide)]
    rcases zmod2_cases (torus n q 0 ⬝ᵥ ω) with h | h <;> simp [h] <;> norm_num
  simp only [e]
  split_ifs with hall
  · rw [prod_congr rfl fun q _ => if_pos (hall q), prod_const, card_univ, card_plaqAxes]; norm_num
  · simp only [AllEven, not_forall] at hall
    obtain ⟨q, hq⟩ := hall
    exact prod_eq_zero (mem_univ q) (if_neg hq)

/-- **The sum over the 64 classes is `64 · evenSum`.** -/
theorem classes_eq {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) :
    ((kerM (d2 n)).card : ℝ) * ∑ h : PlaqAxes → ZMod 2, ∑ u ∈ rangeM (d2 n)ᵀ, ((1 - q) / (1 + q)) ^ wt (cyc n h + u)
      = (1 + (1 - q) / (1 + q)) ^ (6 * n.val ^ 4) * (64 * evenSum n q) := by
  set r := (1 - q) / (1 + q) with hr
  have hr1 : 1 + r ≠ 0 := (one_add_dual_pos hq hq1).ne'
  have hcoset : ∀ h, ((kerM (d2 n)).card : ℝ) * ∑ u ∈ rangeM (d2 n)ᵀ, r ^ wt (cyc n h + u)
      = (1 + r) ^ (6 * n.val ^ 4) * ∑ ω ∈ closedSet n, q ^ wt ω * sgn (ω ⬝ᵥ cyc n h) := by
    intro h
    have hP := poisson (d2 n)ᵀ (fun w => r ^ wt w) (cyc n h)
    rw [sum_comp_range (d2 n)ᵀ (fun u => r ^ wt (cyc n h + u)), kerT_d2T, kerM_d2T] at hP
    have hcard : ((closedSet n).card : ℝ) = (kerM (d2 n)).card := by simp [closedSet, kerM]
    have hk : ((kerT (d2 n)).card : ℝ) ≠ 0 := by
      have : 0 < (kerT (d2 n)).card := card_pos.mpr ⟨0, by simp [kerT]⟩
      exact_mod_cast this.ne'
    rw [hcard] at hP
    simp only [hat_weight r hr1, card_face] at hP
    have : ((kerM (d2 n)).card : ℝ) * ∑ u ∈ rangeM (d2 n)ᵀ, r ^ wt (cyc n h + u)
        = ∑ η ∈ closedSet n, (1 + r) ^ (6 * n.val ^ 4) * ((1 - r) / (1 + r)) ^ wt η * sgn (η ⬝ᵥ cyc n h) := by
      have h2 := hP
      rw [← mul_assoc, mul_comm ((kerM (d2 n)).card : ℝ), mul_assoc] at h2
      exact mul_left_cancel₀ hk h2
    rw [this, mul_sum]
    refine sum_congr rfl fun ω _ => ?_
    rw [hr, dual_dual hq]; ring
  rw [mul_sum, sum_congr rfl fun h _ => hcoset h, ← mul_sum, sum_comm]
  congr 1
  rw [evenSum, sum_filter, mul_sum]
  refine sum_congr rfl fun ω _ => ?_
  rw [← mul_sum, sum_sgn_cyc]
  split_ifs <;> ring

/-- `Zs` as the kernel count times the sum over 2-cycles (Poisson for `d1`). -/
theorem Zs_cycles {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) :
    ((kerT (d1 n)).card : ℝ) * Zs n q
      = ((kerM (d1 n)).card : ℝ) * (1 + q) ^ (6 * n.val ^ 4) *
        ∑ η ∈ kerT (d1 n), ((1 - q) / (1 + q)) ^ wt η := by
  have hP := poisson (d1 n) (fun w => q ^ wt w) 0
  simp only [zero_add, dotProduct_zero, sgn_zero, mul_one] at hP
  have hq1' : 1 + q ≠ 0 := by positivity
  simp only [hat_weight q hq1', card_face] at hP
  rw [Zs, hP, ← mul_sum, mul_assoc]

lemma pow_wt_nonneg {q : ℝ} (hq : 0 ≤ q) (w : Face (Per n) → ZMod 2) : 0 ≤ q ^ wt w := pow_nonneg hq _

/-- **The cycles contain the 64 classes.** -/
theorem cycles_ge {r : ℝ} (hr : 0 ≤ r) :
    ∑ h : PlaqAxes → ZMod 2, ∑ u ∈ rangeM (d2 n)ᵀ, r ^ wt (cyc n h + u) ≤ ∑ η ∈ kerT (d1 n), r ^ wt η := by
  rw [← sum_product']
  rw [← sum_image (s := univ ×ˢ rangeM (d2 n)ᵀ) (g := fun x => cyc n x.1 + x.2) (f := fun η => r ^ wt η)
    (coset_injective n)]
  refine sum_le_sum_of_subset_of_nonneg ?_ fun η _ _ => pow_nonneg hr _
  intro η hη
  obtain ⟨⟨h, u⟩, hu, rfl⟩ := mem_image.mp hη
  obtain ⟨σ, -, rfl⟩ := mem_image.mp (mem_product.mp hu).2
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  rw [mulVec_add, cyc_mem, d1T_d2T, add_zero]

lemma card_kerT_d1 : ((kerT (d1 n)).card : ℝ) = (kerM (d1 n)).card * 2 ^ (2 * n.val ^ 4) := by
  have h := card_ker_mul (d1 n)
  rw [card_face, card_edge] at h
  have h' : ((kerM (d1 n)).card : ℝ) * 2 ^ (6 * n.val ^ 4) = (kerT (d1 n)).card * 2 ^ (4 * n.val ^ 4) := by
    exact_mod_cast h
  have e : (2 : ℝ) ^ (6 * n.val ^ 4) = 2 ^ (2 * n.val ^ 4) * 2 ^ (4 * n.val ^ 4) := by rw [← pow_add]; ring_nf
  rw [e, ← mul_assoc] at h'
  exact (mul_right_cancel₀ (by positivity) h').symm

lemma card_kerM_d2 : ((kerM (d2 n)).card : ℝ) = (kerM (d1 n)).card * 2 ^ (2 * n.val ^ 4) := by
  have h := card_ker_mul (d2 n)
  rw [card_face, card_cube, card_kerT_d2_eq] at h
  have h' : ((kerM (d2 n)).card : ℝ) * 2 ^ (4 * n.val ^ 4) = (kerM (d1 n)).card * 2 ^ (6 * n.val ^ 4) := by
    exact_mod_cast h
  have e : (2 : ℝ) ^ (6 * n.val ^ 4) = 2 ^ (2 * n.val ^ 4) * 2 ^ (4 * n.val ^ 4) := by rw [← pow_add]; ring_nf
  rw [e, ← mul_assoc] at h'
  exact mul_right_cancel₀ (by positivity) h'

lemma card_kerM_d1_pos : (0 : ℝ) < (kerM (d1 n)).card := by
  have : 0 < (kerM (d1 n)).card := card_pos.mpr ⟨0, by simp [kerM]⟩
  exact_mod_cast this

lemma card_kerM_d1_le' : ((kerM (d1 n)).card : ℝ) ≤ 2 ^ (n.val ^ 4 + 3) := by
  exact_mod_cast card_kerM_d1_le n

lemma two_pow_V3 : ((2 : ℝ) ^ (n.val ^ 4 + 3)) = 8 * 2 ^ (n.val ^ 4) := by rw [pow_add]; ring

lemma one_add_mul_dual {q : ℝ} (hq : 0 ≤ q) : (1 + q) * (1 + (1 - q) / (1 + q)) = 2 := by
  rw [one_add_dual hq]; field_simp

lemma closedSum_pos {q : ℝ} (hq : 0 < q) : 0 < closedSum n q :=
  sum_pos (fun ω _ => pow_pos hq _) ⟨0, by simp [closedSet]⟩

set_option maxHeartbeats 1000000 in
/-- **The lower duality inequality** (side `n`). -/
theorem Zs_lower {q : ℝ} (hq : 0 < q) (hq1 : q < 1) :
    2 ^ (3 + 3 * n.val ^ 4) * Peven n q * Zs n ((1 - q) / (1 + q))
      ≤ (1 + (1 - q) / (1 + q)) ^ (6 * n.val ^ 4) * Zs n q := by
  set r := (1 - q) / (1 + q) with hr
  set V := n.val ^ 4 with hV
  have hr0 : 0 ≤ r := div_nonneg (by linarith) (by linarith)
  set X : ℝ := 2 ^ V with hXdef
  have hX : 0 < X := by positivity
  set K : ℝ := ((kerM (d1 n)).card : ℝ) with hKdef
  have hK : 0 < K := card_kerM_d1_pos n
  have hKle : K ≤ 8 * X := by have := card_kerM_d1_le' n; rw [two_pow_V3] at this; exact this
  set R : ℝ := (1 + r) ^ (6 * V) with hRdef
  set Q : ℝ := (1 + q) ^ (6 * V) with hQdef
  have hQR : Q * R = X ^ 6 := by
    rw [hQdef, hRdef, ← mul_pow, one_add_mul_dual hq.le, hXdef, ← pow_mul, mul_comm V 6]
  have hX2 : (2 : ℝ) ^ (2 * V) = X ^ 2 := by rw [hXdef, ← pow_mul, mul_comm]
  set Y := ∑ η ∈ kerT (d1 n), r ^ wt η with hY
  set S := ∑ h : PlaqAxes → ZMod 2, ∑ u ∈ rangeM (d2 n)ᵀ, r ^ wt (cyc n h + u) with hS
  set E := evenSum n q with hE
  set C := closedSum n q with hC
  have hcyc : K * X ^ 2 * Zs n q = K * Q * Y := by
    have := Zs_cycles n hq.le hq1; rw [card_kerT_d1, hX2] at this; exact this
  have hcls : K * X ^ 2 * S = R * (64 * E) := by
    have := classes_eq n hq.le hq1; rw [card_kerM_d2, hX2] at this; exact this
  have hcl : K * X ^ 2 * Zs n r = K * R * C := by
    have := closedSum_eq n hq.le hq1; rw [card_kerM_d2, card_kerT_d2_eq, hX2] at this; exact this
  have hS0 : 0 ≤ S := sum_nonneg fun h _ => sum_nonneg fun u _ => pow_nonneg hr0 _
  have hSY : S ≤ Y := cycles_ge n hr0
  have hC0 : 0 < C := closedSum_pos n hq
  have hPC : Peven n q * C = E := by rw [Peven, div_mul_cancel₀ _ hC0.ne']
  have hZr : Zs n r = R * C / X ^ 2 := by
    field_simp
    have := hcl; rw [show K * X ^ 2 * Zs n r = K * (X ^ 2 * Zs n r) by ring,
      show K * R * C = K * (R * C) by ring] at this
    have := mul_left_cancel₀ hK.ne' this; linarith
  have hZq : Zs n q = Q * Y / X ^ 2 := by
    field_simp
    have := hcyc; rw [show K * X ^ 2 * Zs n q = K * (X ^ 2 * Zs n q) by ring,
      show K * Q * Y = K * (Q * Y) by ring] at this
    have := mul_left_cancel₀ hK.ne' this; linarith
  have h3 : (2 : ℝ) ^ (3 + 3 * V) = 8 * X ^ 3 := by rw [pow_add, hXdef, ← pow_mul, mul_comm V 3]; norm_num
  rw [h3, hZr, hZq]
  have hRE : 8 * X * (R * E) = K * X ^ 3 * S / 8 := by
    have : R * E = K * X ^ 2 * S / 64 := by rw [hcls]; ring
    rw [this]; ring
  have lhs : 8 * X ^ 3 * Peven n q * (R * C / X ^ 2) = K * X ^ 3 * S / 8 := by
    rw [← hRE, ← hPC]; field_simp
  have rhs : R * (Q * Y / X ^ 2) = X ^ 4 * Y := by
    field_simp; rw [mul_comm R Q, hQR]; ring
  rw [lhs, rhs]
  have hX3 : 0 ≤ X ^ 3 := pow_nonneg hX.le 3
  have hX4 : 0 ≤ X ^ 4 := pow_nonneg hX.le 4
  have hstep : K * X ^ 3 * S ≤ 8 * X * X ^ 3 * S :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKle hX3) hS0
  calc K * X ^ 3 * S / 8 ≤ 8 * X * X ^ 3 * S / 8 := div_le_div_of_nonneg_right hstep (by norm_num)
    _ = X ^ 4 * S := by ring
    _ ≤ X ^ 4 * Y := mul_le_mul_of_nonneg_left hSY hX4

set_option maxHeartbeats 1000000 in
/-- **The upper duality inequality** (any side). -/
theorem Zs_upper {q : ℝ} (hq : 0 < q) (hq1 : q < 1) :
    (1 + (1 - q) / (1 + q)) ^ (6 * n.val ^ 4) * Zs n q ≤ 2 ^ (3 + 3 * n.val ^ 4) * Zs n ((1 - q) / (1 + q)) := by
  set r := (1 - q) / (1 + q) with hr
  set V := n.val ^ 4 with hV
  set X : ℝ := 2 ^ V with hXdef
  have hX : 0 < X := by positivity
  set K : ℝ := ((kerM (d1 n)).card : ℝ) with hKdef
  have hK : 0 < K := card_kerM_d1_pos n
  have hKle : K ≤ 8 * X := by have := card_kerM_d1_le' n; rw [two_pow_V3] at this; exact this
  set R : ℝ := (1 + r) ^ (6 * V) with hRdef
  have hR : 0 < R := pow_pos (one_add_dual_pos hq.le hq1) _
  have hX2 : (2 : ℝ) ^ (2 * V) = X ^ 2 := by rw [hXdef, ← pow_mul, mul_comm]
  set C := closedSum n q with hC
  have hcl : K * X ^ 2 * Zs n r = K * R * C := by
    have := closedSum_eq n hq.le hq1; rw [card_kerM_d2, card_kerT_d2_eq, hX2] at this; exact this
  -- `Zs n q = K · ∑_{range d1} q^{|ω|} ≤ K · closedSum`
  have hrange : Zs n q ≤ K * C := by
    rw [Zs, sum_comp_range (d1 n) (fun w => q ^ wt w)]
    refine mul_le_mul_of_nonneg_left ?_ hK.le
    refine sum_le_sum_of_subset_of_nonneg ?_ fun ω _ _ => pow_nonneg hq.le _
    intro ω hω
    obtain ⟨s, -, rfl⟩ := mem_image.mp hω
    exact mem_filter.mpr ⟨mem_univ _, d2_d1 n s⟩
  have hZr : R * C = X ^ 2 * Zs n r := by
    have := hcl; rw [show K * X ^ 2 * Zs n r = K * (X ^ 2 * Zs n r) by ring,
      show K * R * C = K * (R * C) by ring] at this
    exact (mul_left_cancel₀ hK.ne' this).symm
  have h3 : (2 : ℝ) ^ (3 + 3 * V) = 8 * X ^ 3 := by rw [pow_add, hXdef, ← pow_mul, mul_comm V 3]; norm_num
  rw [h3]
  have hC0 : 0 ≤ C := (closedSum_pos n hq).le
  calc R * Zs n q ≤ R * (K * C) := mul_le_mul_of_nonneg_left hrange hR.le
    _ = K * (R * C) := by ring
    _ ≤ 8 * X * (R * C) := mul_le_mul_of_nonneg_right hKle (by positivity)
    _ = 8 * X ^ 3 * Zs n r := by rw [hZr]; ring

lemma Zs_pos {q : ℝ} (hq : 0 < q) : 0 < Zs n q :=
  sum_pos (fun s _ => pow_pos hq _) ⟨0, mem_univ _⟩

lemma Peven_pos {q : ℝ} (hq : 0 < q) : 0 < Peven n q := by
  refine div_pos ?_ (closedSum_pos n hq)
  refine sum_pos (fun ω _ => pow_pos hq _) ⟨0, ?_⟩
  simp [closedSet, AllEven]

/-- **The vacuum bound**: the doubling defect of the `ℤ/2` sum at `q` is at least `(45/16) log 2 + log Peven` plus
the doubling defect at the dual parameter. -/
theorem vacuum_bound {q : ℝ} (hq : 0 < q) (hq1 : q < 1) :
    (45 / 16) * Real.log 2 + Real.log (Peven n q)
        + (Real.log (Zs n ((1 - q) / (1 + q))) - Real.log (Zs (2 * n) ((1 - q) / (1 + q))) / 16)
      ≤ Real.log (Zs n q) - Real.log (Zs (2 * n) q) / 16 := by
  set r := (1 - q) / (1 + q) with hr
  have hr0 : 0 < r := div_pos (by linarith) (by linarith)
  have hR1 : 0 < 1 + r := one_add_dual_pos hq.le hq1
  set V := n.val ^ 4 with hV
  have hV2 : (2 * n : Side).val ^ 4 = 16 * V := by simp [PNat.mul_coe, hV]; ring
  have hlow := Zs_lower n hq hq1
  have hup := Zs_upper (2 * n) hq hq1
  rw [hV2] at hup
  have hZn := Zs_pos n hq
  have hZ2 := Zs_pos (2 * n) hq
  have hZnr := Zs_pos n hr0
  have hZ2r := Zs_pos (2 * n) hr0
  have hP := Peven_pos n hq
  have hl := Real.log_le_log (by positivity) hlow
  have hu := Real.log_le_log (by positivity) hup
  rw [Real.log_mul (by positivity) hZn.ne', Real.log_mul (by positivity) hZnr.ne',
    Real.log_mul (by positivity) hP.ne', Real.log_pow, Real.log_pow] at hl
  rw [Real.log_mul (by positivity) hZ2.ne', Real.log_mul (by positivity) hZ2r.ne', Real.log_pow,
    Real.log_pow] at hu
  have hVr : ((V : ℕ) : ℝ) = ((n.val : ℕ) : ℝ) ^ 4 := by simp [hV]
  push_cast at hl hu
  rw [hVr] at hu
  nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]

end YangMills.Z2Torus
