import YMGap.Z2Peierls

/-!
# The twist kept: the `ℤ/2` field's doubling defect in one electric-flux sector (2026-11-19)

## Where this comes from

Tom, 2026-11-19, on `TwoComponent` (line A's start is false for `SO(3) × ℤ/2`): "well maybe the other session is
wronge did you try and fix it"; "they may have lost the twist"; then, offered "test the twist-kept start at
`SO(3) × ℤ/2`, or join its flux classes to `TwistFano`": "do both please".

`TwoComponent` bounds the doubling defect of the plain periodic torus. For the `ℤ/2` field that partition function is
`Zs n y = ∑_s y^{|d1 s|}` (`Z2Vacua`), and `vacuum_bound` shows its defect keeps the constant `(45/16) log 2`: it is
`(15/16) log 8`, the count of the degenerate vacua of a slice (the `ℤ/2` holonomies, `|ker d1| ≤ 2^{V+3}`). In the
transfer-matrix picture those vacua are told apart by the electric flux, the eigenvalue of the centre (twist)
symmetry on a slice; one electric-flux sector has one vacuum. The sector is the average of the torus partition
functions twisted in the three planes through the time axis. This file keeps the twist and computes that sector's
defect.

## What is here

* `coc h`: the closed plaquette field with flux `h q` through the co-torus of each type (`coc_closed`,
  `torus_dot_coc`); `Zt n y h = ∑_s y^{|coc h + d1 s|}`, the torus with the twist `h` (`Zt_zero`: no twist is `Zs`).
* **`Zt_le_Zs`**: a twist in some plane `q` costs at least the Peierls factor:
  `Zt n y h ≤ (G n q y / Peven n y) · Zs n y`, whatever `n`. The twisted coset lies in the odd-flux set of `q`
  (`coset_odd`, `oddSum_le`), and `Zs n y ≥ 2^{V+3} Peven n y · closedSum n y` (**`Zs_ge`**, from `Zs_lower` and
  `closedSum_eq`).
* `tsTwist k`: the twist `k ∈ (ℤ/2)³` in the planes `01, 02, 03`; **`ZK n y = (1/8) ∑_k Zt n y (tsTwist k)`**, the
  electric-flux-zero sector. **`ZK_ge`**, **`ZK_le`**: `Zs/8 ≤ ZK ≤ (Zs/8)(1 + 7 Gs/Peven)`, `Gs = ∑_q G n q y`.
* **`twistKept_defect_le`**, **`twistKept_defect_ge`**: with `r = (1 − y)/(1 + y)` the dual coupling,
  `dK(n) ≤ dDual(n) + log(1 + 7 Gs(n)/Peven(n)) − log Peven(2n)/16` and
  `dK(n) ≥ dDual(n) + log Peven(n) − log(1 + 7 Gs(2n)/Peven(2n))/16`, where `dK` is the defect of `ZK` and `dDual`
  that of `Zs` at `r`. **The constant `(45/16) log 2` is gone**: the twist-kept defect is the dual (strong-coupling)
  defect up to Peierls terms.
* **`G_le_decay`**, **`Peven_ge_decay`**: the Peierls terms fall with the side, `G n q y ≤ 2 n⁴ (C y)^{n²}`,
  `Peven n y ≥ 1 − 12 n⁴ (C y)^{n²}` (`C = 486²`; the proof of `G_le` without its last step).
  **`twistKept_defect_le_decay`**: `dK(n) ≤ dDual(n) + log(1 + 84 n⁴ x^{n²}/(1 − 12 n⁴ x^{n²}))
  − log(1 − 12 (2n)⁴ x^{4n²})/16`, `x = C y`.

## What it means

`TwoComponent`'s constant is the sum over the electric-flux sectors (the twist), not a property of one sector. Kept
in one sector, the `ℤ/2` field's doubling defect is the defect of the dual `ℤ/2` field at the strong coupling
`β* = −(1/2) log r` (about `y = e^{−2β}`), up to terms that fall like `n⁴ (C y)^{n²}`. So line A's start, asked with
the twist kept, is not refuted by the `ℤ/2` component; for that component it is the start of the dual field at strong
coupling, which is open here.

## Not here

* The dual start itself (the doubling defect of `ℤ/2` at strong coupling falls like `e^{−cn}`): the cluster
  expansion is not done for this field.
* The product: that the twisted torus of `SO(3) × ℤ/2` with the central element `diag(1₃, −1₄)` is `Z_{SO(3)⊕1₄}`
  times this `Zt` (as `TwoComponent.partition_eq₂` is for the plain torus), and a door to the terminal from a
  twist-kept start.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.TwistKept

open YM YM.Lattice Finset Matrix YangMills.Z2Poisson YangMills.Z2Torus YangMills.Animals Classical

variable (n : Side)

/-! ## The twisted torus -/

/-- The closed plaquette field with flux `h q` through the co-torus of each type. -/
def coc (h : PlaqAxes → ZMod 2) : Face (Per n) → ZMod 2 := ∑ q, h q • cotorus n q

lemma coc_closed (h : PlaqAxes → ZMod 2) : d2 n *ᵥ coc n h = 0 := by
  simp [coc, Matrix.mulVec_sum, Matrix.mulVec_smul, cotorus_mem_kerM]

lemma torus_dot_coc (q : PlaqAxes) (h : PlaqAxes → ZMod 2) : torus n q 0 ⬝ᵥ coc n h = h q := by
  simp only [coc, dotProduct_sum, dotProduct_smul, smul_eq_mul]
  rw [Finset.sum_eq_single q]
  · rw [dotProduct_comm, cotorus_dot_torus, if_pos rfl, mul_one]
  · intro q' _ hq'
    rw [dotProduct_comm, cotorus_dot_torus, if_neg hq', mul_zero]
  · simp

lemma torus_dot_d1 (q : PlaqAxes) (s : Edge (Site n) → ZMod 2) : torus n q 0 ⬝ᵥ (d1 n *ᵥ s) = 0 :=
  (kerT_iff (d1 n) (torus n q 0)).mp (torus_mem_kerT n q 0) s

/-- The torus with the twist `h`. -/
def Zt (y : ℝ) (h : PlaqAxes → ZMod 2) : ℝ := ∑ s : Edge (Site n) → ZMod 2, y ^ wt (coc n h + d1 n *ᵥ s)

lemma coc_zero : coc n 0 = 0 := by simp [coc]

lemma Zt_zero (y : ℝ) : Zt n y 0 = Zs n y := by
  simp [Zt, Zs, coc_zero]

lemma Zt_nonneg {y : ℝ} (hy : 0 ≤ y) (h : PlaqAxes → ZMod 2) : 0 ≤ Zt n y h :=
  sum_nonneg fun _ _ => pow_nonneg hy _

/-- The twisted coset lies in the odd-flux set of a plane where the twist is odd. -/
lemma coset_odd {h : PlaqAxes → ZMod 2} {q : PlaqAxes} (hq : h q = 1) (s : Edge (Site n) → ZMod 2) :
    coc n h + d1 n *ᵥ s ∈ oddSet n q := by
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
  · rw [mulVec_add, coc_closed, d2_d1, add_zero]
  · rw [dotProduct_add, torus_dot_coc, torus_dot_d1, hq, add_zero]

lemma Zt_le {y : ℝ} (hy : 0 ≤ y) {h : PlaqAxes → ZMod 2} {q : PlaqAxes} (hq : h q = 1) :
    Zt n y h ≤ ((kerM (d1 n)).card : ℝ) * (G n q y * closedSum n y) := by
  unfold Zt
  rw [sum_comp_range (d1 n) (fun u => y ^ wt (coc n h + u))]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc ∑ u ∈ rangeM (d1 n), y ^ wt (coc n h + u)
      = ∑ ω ∈ (rangeM (d1 n)).image (fun u => coc n h + u), y ^ wt ω := by
        rw [sum_image]; intro a _ b _ hab; exact add_left_cancel hab
    _ ≤ ∑ ω ∈ oddSet n q, y ^ wt ω := by
        refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => pow_nonneg hy _
        intro ω hω
        obtain ⟨u, hu, rfl⟩ := mem_image.mp hω
        obtain ⟨s, -, rfl⟩ := mem_image.mp hu
        exact coset_odd n hq s
    _ ≤ G n q y * closedSum n y := oddSum_le n q hy

/-- **The plain torus holds the closed fields with the holonomy count**: `Zs ≥ 2^{V+3} Peven · closedSum`. -/
theorem Zs_ge {y : ℝ} (hy : 0 < y) (hy1 : y < 1) :
    2 ^ (n.val ^ 4 + 3) * Peven n y * closedSum n y ≤ Zs n y := by
  set r := (1 - y) / (1 + y) with hr
  set V := n.val ^ 4 with hV
  have hl := Zs_lower n hy hy1
  have hc := closedSum_eq n hy.le hy1
  have hT : ((kerT (d2 n)).card : ℝ) = (kerM (d1 n)).card := by exact_mod_cast card_kerT_d2_eq n
  rw [card_kerM_d2, hT] at hc
  have hK := card_kerM_d1_pos n
  have hA : 0 < (1 + r) ^ (6 * V) := pow_pos (one_add_dual_pos hy.le hy1) _
  have h2 : (0 : ℝ) < 2 ^ (2 * V) := by positivity
  -- `2^{2V} Zs(n, r) = (1 + r)^{6V} closedSum(n, y)`
  have hc' : 2 ^ (2 * V) * Zs n r = (1 + r) ^ (6 * V) * closedSum n y := by
    have := hc
    rw [mul_assoc, mul_assoc] at this
    exact (mul_left_cancel₀ hK.ne' (by linarith [this] : (kerM (d1 n)).card * (2 ^ (2 * V) * Zs n r)
      = (kerM (d1 n)).card * ((1 + r) ^ (6 * V) * closedSum n y)))
  have hsplit : (2 : ℝ) ^ (3 + 3 * V) = 2 ^ (V + 3) * 2 ^ (2 * V) := by
    rw [← pow_add]; congr 1; ring
  rw [hsplit] at hl
  have : (1 + r) ^ (6 * V) * (2 ^ (V + 3) * Peven n y * closedSum n y) ≤ (1 + r) ^ (6 * V) * Zs n y := by
    calc (1 + r) ^ (6 * V) * (2 ^ (V + 3) * Peven n y * closedSum n y)
        = 2 ^ (V + 3) * Peven n y * ((1 + r) ^ (6 * V) * closedSum n y) := by ring
      _ = 2 ^ (V + 3) * Peven n y * (2 ^ (2 * V) * Zs n r) := by rw [hc']
      _ = 2 ^ (V + 3) * 2 ^ (2 * V) * Peven n y * Zs n r := by ring
      _ ≤ (1 + r) ^ (6 * V) * Zs n y := hl
  exact le_of_mul_le_mul_left this hA

lemma G_nonneg {y : ℝ} (hy : 0 ≤ y) (q : PlaqAxes) : 0 ≤ G n q y := sum_nonneg fun _ _ => pow_nonneg hy _

/-- **A twist costs the Peierls factor**: `Zt n y h ≤ (G n q y / Peven n y) · Zs n y` when `h q = 1`. -/
theorem Zt_le_Zs {y : ℝ} (hy : 0 < y) (hy1 : y < 1) {h : PlaqAxes → ZMod 2} {q : PlaqAxes} (hq : h q = 1) :
    Zt n y h ≤ G n q y / Peven n y * Zs n y := by
  have hP := Peven_pos n hy
  have hcl := closedSum_pos n hy
  have hG := G_nonneg n hy.le q
  have h1 := Zt_le n hy.le hq
  have h2 := card_kerM_d1_le' n
  have h3 := Zs_ge n hy hy1
  calc Zt n y h ≤ ((kerM (d1 n)).card : ℝ) * (G n q y * closedSum n y) := h1
    _ ≤ 2 ^ (n.val ^ 4 + 3) * (G n q y * closedSum n y) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = G n q y / Peven n y * (2 ^ (n.val ^ 4 + 3) * Peven n y * closedSum n y) := by
        field_simp
    _ ≤ G n q y / Peven n y * Zs n y := mul_le_mul_of_nonneg_left h3 (by positivity)

/-! ## The electric-flux-zero sector -/

/-- The twist `k` in the three planes through the time axis `0`. -/
def tsTwist (k : Fin 3 → ZMod 2) : PlaqAxes → ZMod 2 := fun q =>
  if q = q01 then k 0 else if q = q02 then k 1 else if q = q03 then k 2 else 0

lemma tsTwist_zero : tsTwist 0 = 0 := by
  funext q; simp [tsTwist]

lemma tsTwist_odd {k : Fin 3 → ZMod 2} (hk : k ≠ 0) : ∃ q, tsTwist k q = 1 := by
  by_contra hno
  push Not at hno
  apply hk
  funext i
  have h1 : ∀ a : ZMod 2, a ≠ 1 → a = 0 := by decide
  fin_cases i
  · exact h1 _ (by simpa [tsTwist] using hno q01)
  · exact h1 _ (by simpa [tsTwist, show q02 ≠ q01 by decide] using hno q02)
  · exact h1 _ (by simpa [tsTwist, show q03 ≠ q01 by decide, show q03 ≠ q02 by decide] using hno q03)

/-- **The electric-flux-zero sector**: the average of the torus over the eight twists in the planes through the
time axis. -/
def ZK (y : ℝ) : ℝ := (1 / 8) * ∑ k : Fin 3 → ZMod 2, Zt n y (tsTwist k)

/-- The Peierls weight of all six planes. -/
def Gs (y : ℝ) : ℝ := ∑ q, G n q y

lemma card_twists : (univ.erase (0 : Fin 3 → ZMod 2)).card = 7 := by
  rw [card_erase_of_mem (mem_univ _), card_univ]; rfl

lemma sum_twists (y : ℝ) :
    ∑ k : Fin 3 → ZMod 2, Zt n y (tsTwist k) = Zs n y + ∑ k ∈ univ.erase 0, Zt n y (tsTwist k) := by
  rw [← add_sum_erase _ _ (mem_univ 0), tsTwist_zero, Zt_zero]

theorem ZK_ge {y : ℝ} (hy : 0 ≤ y) : Zs n y / 8 ≤ ZK n y := by
  unfold ZK
  rw [sum_twists]
  have : 0 ≤ ∑ k ∈ univ.erase 0, Zt n y (tsTwist k) := sum_nonneg fun k _ => Zt_nonneg n hy _
  linarith

theorem ZK_le {y : ℝ} (hy : 0 < y) (hy1 : y < 1) :
    ZK n y ≤ Zs n y / 8 * (1 + 7 * (Gs n y / Peven n y)) := by
  unfold ZK
  rw [sum_twists]
  have hP := Peven_pos n hy
  have hZ := Zs_pos n hy
  have hb : ∀ k ∈ univ.erase (0 : Fin 3 → ZMod 2), Zt n y (tsTwist k) ≤ Gs n y / Peven n y * Zs n y := by
    intro k hk
    obtain ⟨q, hq⟩ := tsTwist_odd (ne_of_mem_erase hk)
    calc Zt n y (tsTwist k) ≤ G n q y / Peven n y * Zs n y := Zt_le_Zs n hy hy1 hq
      _ ≤ Gs n y / Peven n y * Zs n y := by
        refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ hP.le) hZ.le
        exact single_le_sum (fun q _ => G_nonneg n hy.le q) (mem_univ q)
  have hs := sum_le_sum hb
  rw [sum_const, card_twists, nsmul_eq_mul] at hs
  push_cast at hs
  nlinarith

lemma ZK_pos {y : ℝ} (hy : 0 < y) : 0 < ZK n y := lt_of_lt_of_le (by linarith [Zs_pos n hy]) (ZK_ge n hy.le)

/-! ## The defect with the twist kept -/

/-- The plain defect is at most the constant plus the dual defect (the mirror of `vacuum_bound`). -/
theorem plain_defect_le {y : ℝ} (hy : 0 < y) (hy1 : y < 1) :
    Real.log (Zs n y) - Real.log (Zs (2 * n) y) / 16
      ≤ (45 / 16) * Real.log 2 - Real.log (Peven (2 * n) y) / 16
        + (Real.log (Zs n ((1 - y) / (1 + y))) - Real.log (Zs (2 * n) ((1 - y) / (1 + y))) / 16) := by
  set r := (1 - y) / (1 + y) with hr
  have hr0 : 0 < r := div_pos (by linarith) (by linarith)
  have hR1 : 0 < 1 + r := one_add_dual_pos hy.le hy1
  set V := n.val ^ 4 with hV
  have hV2 : (2 * n : Side).val ^ 4 = 16 * V := by simp [PNat.mul_coe, hV]; ring
  have hup := Zs_upper n hy hy1
  have hlow := Zs_lower (2 * n) hy hy1
  rw [hV2] at hlow
  have hZn := Zs_pos n hy
  have hZ2 := Zs_pos (2 * n) hy
  have hZnr := Zs_pos n hr0
  have hZ2r := Zs_pos (2 * n) hr0
  have hP := Peven_pos (2 * n) hy
  have hu := Real.log_le_log (by positivity) hup
  have hl := Real.log_le_log (by positivity) hlow
  rw [Real.log_mul (by positivity) hZn.ne', Real.log_mul (by positivity) hZnr.ne', Real.log_pow,
    Real.log_pow] at hu
  rw [Real.log_mul (by positivity) hZ2.ne', Real.log_mul (by positivity) hZ2r.ne',
    Real.log_mul (by positivity) hP.ne', Real.log_pow, Real.log_pow] at hl
  have hVr : ((V : ℕ) : ℝ) = ((n.val : ℕ) : ℝ) ^ 4 := by simp [hV]
  push_cast at hl hu
  rw [hVr] at hl
  nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]

/-- **The defect with the twist kept, from above**: the dual defect plus Peierls terms; no constant. -/
theorem twistKept_defect_le {y : ℝ} (hy : 0 < y) (hy1 : y < 1) :
    Real.log (ZK n y) - Real.log (ZK (2 * n) y) / 16
      ≤ (Real.log (Zs n ((1 - y) / (1 + y))) - Real.log (Zs (2 * n) ((1 - y) / (1 + y))) / 16)
        + Real.log (1 + 7 * (Gs n y / Peven n y)) - Real.log (Peven (2 * n) y) / 16 := by
  have hZn := Zs_pos n hy
  have hZ2 := Zs_pos (2 * n) hy
  have hP := Peven_pos n hy
  have hGs : 0 ≤ Gs n y := sum_nonneg fun q _ => G_nonneg n hy.le q
  have hE : 0 < 1 + 7 * (Gs n y / Peven n y) := by positivity
  have h1 := Real.log_le_log (ZK_pos n hy) (ZK_le n hy hy1)
  have h2 := Real.log_le_log (by positivity) (ZK_ge (2 * n) hy.le)
  rw [Real.log_mul (by positivity) hE.ne', Real.log_div hZn.ne' (by norm_num)] at h1
  rw [Real.log_div hZ2.ne' (by norm_num)] at h2
  have h3 := plain_defect_le n hy hy1
  have h8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
  rw [h8] at h1 h2
  linarith

/-- **The defect with the twist kept, from below**: the dual defect minus Peierls terms. -/
theorem twistKept_defect_ge {y : ℝ} (hy : 0 < y) (hy1 : y < 1) :
    (Real.log (Zs n ((1 - y) / (1 + y))) - Real.log (Zs (2 * n) ((1 - y) / (1 + y))) / 16)
        + Real.log (Peven n y) - Real.log (1 + 7 * (Gs (2 * n) y / Peven (2 * n) y)) / 16
      ≤ Real.log (ZK n y) - Real.log (ZK (2 * n) y) / 16 := by
  have hZn := Zs_pos n hy
  have hZ2 := Zs_pos (2 * n) hy
  have hP2 := Peven_pos (2 * n) hy
  have hGs : 0 ≤ Gs (2 * n) y := sum_nonneg fun q _ => G_nonneg (2 * n) hy.le q
  have hE : 0 < 1 + 7 * (Gs (2 * n) y / Peven (2 * n) y) := by positivity
  have h1 := Real.log_le_log (by positivity) (ZK_ge n hy.le)
  have h2 := Real.log_le_log (ZK_pos (2 * n) hy) (ZK_le (2 * n) hy hy1)
  rw [Real.log_div hZn.ne' (by norm_num)] at h1
  rw [Real.log_mul (by positivity) hE.ne', Real.log_div hZ2.ne' (by norm_num)] at h2
  have h3 := vacuum_bound n hy hy1
  have h8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
  rw [h8] at h1 h2
  linarith

/-! ## The Peierls terms fall with the side -/

/-- **`G` falls with the side**: `G n q y ≤ 2 n⁴ (C y)^{n²}`, `C = 486²` (the proof of `G_le` without its last
step). -/
theorem G_le_decay (q : PlaqAxes) {y : ℝ} (hy : 0 ≤ y) (hCy : (486 : ℝ) ^ 2 * y ≤ 1 / 2) :
    G n q y ≤ 2 * (n.val : ℝ) ^ 4 * (486 ^ 2 * y) ^ (n.val ^ 2) := by
  set C : ℝ := 486 ^ 2 with hC
  set x : ℝ := C * y with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x < 1 := by linarith
  set T0 : Finset (Face (Per n)) := univ.filter fun p => p.2 = q ∧ Plane n q 0 p.1 with hT0
  let F : Face (Per n) → Finset (Finset (Face (Per n))) := fun p₀ =>
    univ.filter fun γ => Conn (Adj n) γ ∧ p₀ ∈ γ ∧ n.val ^ 2 ≤ γ.card
  have h1 : G n q y ≤ ∑ p₀ ∈ T0, ∑ γ ∈ F p₀, y ^ γ.card := by
    have hstep : ∀ γ ∈ bigConn n q, y ^ γ.card ≤ ∑ p₀ ∈ T0, if p₀ ∈ γ then y ^ γ.card else 0 := by
      intro γ hγ
      obtain ⟨-, -, ⟨p, hp, hpq, hpl⟩, -⟩ := mem_filter.mp hγ
      have hpT : p ∈ T0 := mem_filter.mpr ⟨mem_univ _, hpq, hpl⟩
      calc y ^ γ.card = if p ∈ γ then y ^ γ.card else 0 := by rw [if_pos hp]
        _ ≤ _ := single_le_sum (f := fun p₀ => if p₀ ∈ γ then y ^ γ.card else 0)
            (fun _ _ => by split_ifs <;> positivity) hpT
    calc G n q y ≤ ∑ γ ∈ bigConn n q, ∑ p₀ ∈ T0, if p₀ ∈ γ then y ^ γ.card else 0 := sum_le_sum hstep
      _ = ∑ p₀ ∈ T0, ∑ γ ∈ bigConn n q, if p₀ ∈ γ then y ^ γ.card else 0 := sum_comm
      _ ≤ ∑ p₀ ∈ T0, ∑ γ ∈ F p₀, y ^ γ.card := by
        refine sum_le_sum fun p₀ _ => ?_
        rw [← sum_filter]
        refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
        intro γ hγ
        obtain ⟨hγb, hp₀⟩ := mem_filter.mp hγ
        obtain ⟨-, hconn, -, hcard⟩ := mem_filter.mp hγb
        exact mem_filter.mpr ⟨mem_univ _, hconn, hp₀, hcard⟩
  have h2 : ∀ p₀, ∑ γ ∈ F p₀, y ^ γ.card ≤ 2 * x ^ (n.val ^ 2) := by
    intro p₀
    set N := Fintype.card (Face (Per n)) with hN
    have hmaps : ∀ γ ∈ F p₀, γ.card ∈ Ico (n.val ^ 2) (N + 1) := by
      intro γ hγ
      obtain ⟨-, -, -, hc⟩ := mem_filter.mp hγ
      exact mem_Ico.mpr ⟨hc, Nat.lt_succ_of_le (card_le_univ γ)⟩
    rw [← sum_fiberwise_of_maps_to hmaps]
    have hk : ∀ k ∈ Ico (n.val ^ 2) (N + 1),
        ∑ γ ∈ (F p₀).filter (fun γ => γ.card = k), y ^ γ.card ≤ x ^ k := by
      intro k _
      rw [sum_congr rfl fun γ hγ => by rw [(mem_filter.mp hγ).2], sum_const, nsmul_eq_mul]
      have hcnt := card_conn_le (Adj n) (nb n) (adj_symm n) (adj_nb n) p₀ (F p₀)
        (fun γ hγ => ⟨(mem_filter.mp hγ).2.1, (mem_filter.mp hγ).2.2.1⟩) k
      rw [card_cand] at hcnt
      have hc' : (((F p₀).filter fun γ => γ.card = k).card : ℝ) ≤ 486 ^ (2 * k) := by
        have : (486 : ℕ) ^ (2 * (k - 1)) ≤ 486 ^ (2 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)
        exact_mod_cast hcnt.trans this
      calc (((F p₀).filter fun γ => γ.card = k).card : ℝ) * y ^ k ≤ 486 ^ (2 * k) * y ^ k :=
            mul_le_mul_of_nonneg_right hc' (by positivity)
        _ = x ^ k := by rw [hx, hC, mul_pow, ← pow_mul]
    calc ∑ k ∈ Ico (n.val ^ 2) (N + 1), ∑ γ ∈ (F p₀).filter (fun γ => γ.card = k), y ^ γ.card
        ≤ ∑ k ∈ Ico (n.val ^ 2) (N + 1), x ^ k := sum_le_sum hk
      _ ≤ x ^ (n.val ^ 2) / (1 - x) := geom_sum_Ico_le_of_lt_one hx0 hx1
      _ ≤ 2 * x ^ (n.val ^ 2) := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith [pow_nonneg hx0 (n.val ^ 2)]
  have hT : (T0.card : ℝ) ≤ n.val ^ 4 := by
    have : T0.card ≤ Fintype.card (Site n) := by
      refine card_le_card_of_injOn (fun p => p.1) (t := univ) (fun _ _ => mem_univ _) ?_
      rintro ⟨a, qa⟩ ha ⟨b, qb⟩ hb hab
      have e1 := (mem_filter.mp ha).2.1
      have e2 := (mem_filter.mp hb).2.1
      simp only at hab e1 e2
      rw [hab, e1, e2]
    rw [site_card] at this; exact_mod_cast this
  calc G n q y ≤ ∑ p₀ ∈ T0, ∑ γ ∈ F p₀, y ^ γ.card := h1
    _ ≤ ∑ _p₀ ∈ T0, 2 * x ^ (n.val ^ 2) := sum_le_sum fun p₀ _ => h2 p₀
    _ = T0.card * (2 * x ^ (n.val ^ 2)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ n.val ^ 4 * (2 * x ^ (n.val ^ 2)) := mul_le_mul_of_nonneg_right hT (by positivity)
    _ = 2 * (n.val : ℝ) ^ 4 * (486 ^ 2 * y) ^ (n.val ^ 2) := by rw [hx, hC]; ring

/-- **`Gs` falls with the side.** -/
theorem Gs_le_decay {y : ℝ} (hy : 0 ≤ y) (hCy : (486 : ℝ) ^ 2 * y ≤ 1 / 2) :
    Gs n y ≤ 12 * (n.val : ℝ) ^ 4 * (486 ^ 2 * y) ^ (n.val ^ 2) := by
  calc Gs n y ≤ ∑ _q : PlaqAxes, 2 * (n.val : ℝ) ^ 4 * (486 ^ 2 * y) ^ (n.val ^ 2) :=
        sum_le_sum fun q _ => G_le_decay n q hy hCy
    _ = 12 * (n.val : ℝ) ^ 4 * (486 ^ 2 * y) ^ (n.val ^ 2) := by
        rw [sum_const, card_univ, card_plaqAxes]; ring

/-- **`Peven` tends to one with the side**: `Peven n y ≥ 1 − 12 n⁴ (C y)^{n²}`. -/
theorem Peven_ge_decay {y : ℝ} (hy : 0 < y) (hCy : (486 : ℝ) ^ 2 * y ≤ 1 / 2) :
    1 - 12 * (n.val : ℝ) ^ 4 * (486 ^ 2 * y) ^ (n.val ^ 2) ≤ Peven n y := by
  have hcl := closedSum_pos n hy
  have hsplit : closedSum n y = evenSum n y + ∑ ω ∈ (closedSet n).filter (fun ω => ¬ AllEven n ω), y ^ wt ω := by
    rw [closedSum, evenSum, sum_filter_add_sum_filter_not]
  have hodd : ∑ ω ∈ (closedSet n).filter (fun ω => ¬ AllEven n ω), y ^ wt ω
      ≤ ∑ q : PlaqAxes, ∑ ω ∈ oddSet n q, y ^ wt ω := by
    have hstep : ∀ ω ∈ (closedSet n).filter (fun ω => ¬ AllEven n ω),
        y ^ wt ω ≤ ∑ q : PlaqAxes, if ω ∈ oddSet n q then y ^ wt ω else 0 := by
      intro ω hω
      obtain ⟨hc, hne⟩ := mem_filter.mp hω
      simp only [AllEven, not_forall] at hne
      obtain ⟨q, hq⟩ := hne
      have hq1 : torus n q 0 ⬝ᵥ ω = 1 := by
        rcases zmod2_cases (torus n q 0 ⬝ᵥ ω) with h | h
        · exact absurd h hq
        · exact h
      have hmem : ω ∈ oddSet n q := mem_filter.mpr ⟨hc, hq1⟩
      calc y ^ wt ω = if ω ∈ oddSet n q then y ^ wt ω else 0 := by rw [if_pos hmem]
        _ ≤ _ := single_le_sum (f := fun q => if ω ∈ oddSet n q then y ^ wt ω else 0)
            (fun _ _ => by split_ifs <;> positivity) (mem_univ q)
    calc _ ≤ ∑ ω ∈ (closedSet n).filter (fun ω => ¬ AllEven n ω),
          ∑ q : PlaqAxes, (if ω ∈ oddSet n q then y ^ wt ω else 0) := sum_le_sum hstep
      _ = ∑ q : PlaqAxes, ∑ ω ∈ (closedSet n).filter (fun ω => ¬ AllEven n ω),
          (if ω ∈ oddSet n q then y ^ wt ω else 0) := sum_comm
      _ ≤ ∑ q : PlaqAxes, ∑ ω ∈ oddSet n q, y ^ wt ω := by
        refine sum_le_sum fun q _ => ?_
        rw [← sum_filter]
        refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
        intro ω hω
        exact (mem_filter.mp hω).2
  have hbound : ∑ q : PlaqAxes, ∑ ω ∈ oddSet n q, y ^ wt ω
      ≤ 12 * (n.val : ℝ) ^ 4 * (486 ^ 2 * y) ^ (n.val ^ 2) * closedSum n y := by
    calc ∑ q : PlaqAxes, ∑ ω ∈ oddSet n q, y ^ wt ω ≤ ∑ q : PlaqAxes, G n q y * closedSum n y :=
          sum_le_sum fun q _ => oddSum_le n q hy.le
      _ = Gs n y * closedSum n y := by rw [Gs, sum_mul]
      _ ≤ 12 * (n.val : ℝ) ^ 4 * (486 ^ 2 * y) ^ (n.val ^ 2) * closedSum n y :=
          mul_le_mul_of_nonneg_right (Gs_le_decay n hy.le hCy) hcl.le
  rw [Peven, le_div_iff₀ hcl]
  linarith

/-- **The twist kept, with the Peierls terms explicit**: the defect of the electric-flux-zero sector is at most the
dual defect plus terms that fall like `n⁴ (C y)^{n²}`. -/
theorem twistKept_defect_le_decay {y : ℝ} (hy : 0 < y) (hy1 : y < 1) (hCy : (486 : ℝ) ^ 2 * y ≤ 1 / 2)
    (hg1 : 12 * (n.val : ℝ) ^ 4 * (486 ^ 2 * y) ^ (n.val ^ 2) < 1)
    (hg2 : 12 * ((2 * n : Side).val : ℝ) ^ 4 * (486 ^ 2 * y) ^ ((2 * n : Side).val ^ 2) < 1) :
    Real.log (ZK n y) - Real.log (ZK (2 * n) y) / 16
      ≤ (Real.log (Zs n ((1 - y) / (1 + y))) - Real.log (Zs (2 * n) ((1 - y) / (1 + y))) / 16)
        + Real.log (1 + 7 * (12 * (n.val : ℝ) ^ 4 * (486 ^ 2 * y) ^ (n.val ^ 2)
            / (1 - 12 * (n.val : ℝ) ^ 4 * (486 ^ 2 * y) ^ (n.val ^ 2))))
        - Real.log (1 - 12 * ((2 * n : Side).val : ℝ) ^ 4 * (486 ^ 2 * y) ^ ((2 * n : Side).val ^ 2)) / 16 := by
  set g := 12 * (n.val : ℝ) ^ 4 * (486 ^ 2 * y) ^ (n.val ^ 2) with hg
  set g2 := 12 * ((2 * n : Side).val : ℝ) ^ 4 * (486 ^ 2 * y) ^ ((2 * n : Side).val ^ 2) with hg2'
  have h := twistKept_defect_le n hy hy1
  have hGs := Gs_le_decay n hy.le hCy
  have hP := Peven_ge_decay n hy hCy
  have hP2 := Peven_ge_decay (2 * n) hy hCy
  have hPpos := Peven_pos n hy
  have hGs0 : 0 ≤ Gs n y := sum_nonneg fun q _ => G_nonneg n hy.le q
  have hg0 : 0 ≤ g := by positivity
  have h1g : 0 < 1 - g := by linarith
  have h1g2 : 0 < 1 - g2 := by linarith
  have hq : Gs n y / Peven n y ≤ g / (1 - g) := by
    rw [div_le_div_iff₀ hPpos h1g]
    nlinarith
  have ha : Real.log (1 + 7 * (Gs n y / Peven n y)) ≤ Real.log (1 + 7 * (g / (1 - g))) :=
    Real.log_le_log (by positivity) (by linarith)
  have hb : Real.log (1 - g2) ≤ Real.log (Peven (2 * n) y) := Real.log_le_log h1g2 hP2
  linarith

end YangMills.TwistKept
