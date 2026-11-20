import YMGap.TimeCoverClusters

/-!
# The time covering of fibre two: the time defect of `G(0)` is exponentially small (2026-11-20)

## Where this comes from

Step (D3) of `scratch_z2sectors/PLAN.md`. On the torus `(M; n, n, n)` (`SectorTorus.slabX n M`, `n ∣ M`),
`SignedGasReady.log_xG` writes `log G(0)` as their cluster sum `Gas.logSum` of the gas of connected closed polymers
with the activities `y^{|γ|}`. Doubling the time period, the torus `(2M; n, n, n)` covers `(M; n, n, n)` two to one.

## What is proved

* `slabCov`: `(2M; n, n, n) → (M; n, n, n)` is a time covering (`TimeCov`); `card_slab`, **`fibK_slab`**: its
  fibres have two points.
* `budget K n t a = n⁴ γ (1 − 4γ)⁻¹`, `γ = 972 K t e^{81(a+1)}`, the budget of their `Gas.absolute` (`budget_of`).
* **`time_defect_le`**: for `n ∣ M`, `0 < y ≤ t`, `a ≥ 0`, the readiness of `log_xG` at `t` on both tori and
  `2r + 4 < M`,
  `|2 log G_M(0) − log G_{2M}(0)| ≤ (y/t)^{r+2} (2 budget(K_M) + budget(K_{2M}))`, `K` the kernel size `fib` of the
  reduction of each torus to `Site n`.
* **`time_defect_le_self`**: the case `M = n` used downstream, with `r = (n − 5)/2`.

## How

`TimeCoverClusters.logSum_split` splits each cluster sum over the faces each cluster contains, near (within time
distance `r` of the face) and far. The near shares of `(2M; n, n, n)` are those of `(M; n, n, n)` at the image face
(`anear_proj`: a cluster within a time window goes down the covering with its Ursell term, and back), and every face
below has two faces above (`fibK_slab`), so they cancel in `2 logSum_M − logSum_{2M}`. What is left is
`2 ∑ Bfar_M − ∑ Bfar_{2M}`; a far cluster has at least `r + 2` faces (`reach_faces`), so it pays `(y/t)^{r+2}` from
its own activity against the cluster sum at `t`, their `Gas.absolute` (`abs_sum_bfar_le`). The cubic analogue, all
four periods doubled, is `DualStart.closedSum_defect_le` (there the far part is paid by the cover number).

## Not here

The count of the cycles in a coset and the constants (E) of the plan; `fib = M/n` on `(M; n, n, n)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.TimeCover

open YM YM.Lattice Finset Matrix
open YangMills.TorusLattice YangMills.SectorTorus YangMills.SectorCycles YangMills.SignedGas
open YangMills.SignedGasReady YM.Push.AbsoluteSums
open scoped Classical

lemma two_mul_coe (M : Side) : ((2 * M : Side) : ℕ) = 2 * (M : ℕ) := by simp [PNat.mul_coe]

lemma dvd_two {n M : Side} (h : (n : ℕ) ∣ (M : ℕ)) : (n : ℕ) ∣ ((2 * M : Side) : ℕ) := by
  rw [two_mul_coe]; exact h.mul_left 2

/-- **The time covering** `(2M; n, n, n) → (M; n, n, n)`. -/
lemma slabCov (n M : Side) : TimeCov (slabX n M) (slabX n (2 * M)) where
  dvd c := by
    unfold slabX
    split_ifs
    · rw [two_mul_coe]; exact dvd_mul_left _ _
    · exact dvd_refl _
  same c hc := by unfold slabX; rw [if_neg hc, if_neg hc]

/-- `|XSite (M; n, n, n)| = n³ M`. -/
lemma card_slab (n M : Side) : Fintype.card (XSite (slabX n M)) = (n : ℕ) ^ 3 * M := by
  rw [Fintype.card_pi]
  simp only [ZMod.card]
  rw [Fin.prod_univ_castSucc]
  have h1 : ∀ i : Fin 3, ((slabX n M (Fin.castSucc i) : Side) : ℕ) = n := fun i => by
    unfold slabX; rw [if_neg (Fin.castSucc_ne_last i)]
  have h2 : ((slabX n M (Fin.last 3) : Side) : ℕ) = M := by unfold slabX; rw [if_pos rfl]
  rw [Finset.prod_congr rfl (fun i _ => h1 i), h2, prod_const, card_univ, Fintype.card_fin]

/-- **Each fibre of the time covering has two points.** -/
lemma fibK_slab {n M : Side} (H : TimeCov (slabX n M) (slabX n (2 * M))) : fibK H = 2 := by
  have h := card_xsite_eq H
  rw [card_slab, card_slab, two_mul_coe] at h
  have hp : 0 < (n : ℕ) ^ 3 * M := by positivity
  have e : fibK H * ((n : ℕ) ^ 3 * M) = 2 * ((n : ℕ) ^ 3 * M) := by rw [← h]; ring
  exact Nat.eq_of_mul_eq_mul_right hp e

/-- **The budget** of their `Gas.absolute` for the unsigned gas at `t`: `n⁴ γ (1 − 4γ)⁻¹`,
`γ = 972 K t e^{81(a+1)}`. -/
def budget (K : ℕ) (n : Side) (t a : ℝ) : ℝ :=
  ((n.val ^ 4 : ℕ) : ℝ) * (972 * (K : ℝ) * (t * Real.exp (81 * (a + 1))))
    * (1 - 4 * (972 * (K : ℝ) * (t * Real.exp (81 * (a + 1)))))⁻¹

/-- Their absolute bound on the cluster sum of the unsigned gas at `t`, under the readiness of `log_xG`. -/
lemma budget_of {u : Axis → Side} {n : Side} (hN : ∀ c, (n : ℕ) ∣ (u c : ℕ)) {t a : ℝ} (ht : 0 < t) (ha : 0 ≤ a)
    (hsmall : (486 : ℝ) ^ 2 * fib hN * (t * Real.exp (81 * (a + 1))) ≤ 1 / 2) :
    YM.RG.SumBudget (fun z => ‖termY u t z‖) (budget (fib hN) n t a) := by
  have hB := Gas.absolute (Clash (xd2 u)) (activity (xd2 u) t 0) (polySupp hN) 0 (tests hN) (supp_nonempty hN) ha
    (ready hN ht ha hsmall 0)
  rw [activity_zero_eq] at hB
  exact hB

/-- `log G(0)` is the cluster sum of the unsigned gas. -/
lemma log_xG_zero {u : Axis → Side} {n : Side} (hN : ∀ c, (n : ℕ) ∣ (u c : ℕ)) {y a : ℝ} (hy : 0 < y) (ha : 0 ≤ a)
    (hsmall : (486 : ℝ) ^ 2 * fib hN * (y * Real.exp (81 * (a + 1))) ≤ 1 / 2) :
    Real.log (xG u y 0) = Gas.logSum (Clash (xd2 u)) (wY u y) := by
  rw [log_xG hN hy ha hsmall 0, activity_zero_eq]

/-- **The time defect of `G(0)` is exponentially small**: doubling the time period of `(M; n, n, n)`,
`|2 log G_M(0) − log G_{2M}(0)| ≤ (y/t)^{r+2} (2 budget(K_M) + budget(K_{2M}))` for `2r + 4 < M`, every `t ≥ y` at
which `log_xG`'s readiness holds on both tori. -/
theorem time_defect_le {n M : Side} (h : (n : ℕ) ∣ (M : ℕ)) {y t a : ℝ} (hy : 0 < y) (hyt : y ≤ t) (ha : 0 ≤ a)
    (hsM : (486 : ℝ) ^ 2 * fib (dvd_slabX h) * (t * Real.exp (81 * (a + 1))) ≤ 1 / 2)
    (hs2M : (486 : ℝ) ^ 2 * fib (dvd_slabX (dvd_two h)) * (t * Real.exp (81 * (a + 1))) ≤ 1 / 2)
    {r : ℕ} (h2r : 2 * r + 4 < (M : ℕ)) :
    |2 * Real.log (xG (slabX n M) y 0) - Real.log (xG (slabX n (2 * M)) y 0)|
      ≤ (y / t) ^ (r + 2)
        * (2 * budget (fib (dvd_slabX h)) n t a + budget (fib (dvd_slabX (dvd_two h))) n t a) := by
  have hN := dvd_slabX h
  have hN2 := dvd_slabX (dvd_two h)
  have ht : 0 < t := hy.trans_le hyt
  have hsy : (486 : ℝ) ^ 2 * fib hN * (y * Real.exp (81 * (a + 1))) ≤ 1 / 2 := le_trans (by gcongr) hsM
  have hsy2 : (486 : ℝ) ^ 2 * fib hN2 * (y * Real.exp (81 * (a + 1))) ≤ 1 / 2 := le_trans (by gcongr) hs2M
  have H := slabCov n M
  have h2r' : 2 * r + 4 < ((slabX n M timeAxis : Side) : ℕ) := by rw [slabX_time]; exact h2r
  rw [log_xG_zero hN hy ha hsy, log_xG_zero hN2 hy ha hsy2,
    logSum_split (budget_of hN hy ha hsy).2.1 r, logSum_split (budget_of hN2 hy ha hsy2).2.1 r,
    sum_add_distrib, sum_add_distrib, sum_anear_eq H y h2r', fibK_slab H]
  have h1 := abs_sum_bfar_le hy hyt r (budget_of hN hy ha hsy).2.1 (budget_of hN ht ha hsM)
  have h2 := abs_sum_bfar_le hy hyt r (budget_of hN2 hy ha hsy2).2.1 (budget_of hN2 ht ha hs2M)
  set c := (y / t) ^ (r + 2)
  set KM := budget (fib hN) n t a
  set K2 := budget (fib hN2) n t a
  have e : c * (2 * KM + K2) = 2 * (c * KM) + c * K2 := by ring
  rw [e]
  push_cast
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- **The case `M = n`**: `|2 log G_n(0) − log G_{2n}(0)| ≤ (y/t)^{(n−5)/2 + 2} (2 budget(K_n) + budget(K_{2n}))` for
`n ≥ 5`, the tori `(n; n, n, n)` and `(2n; n, n, n)`. -/
theorem time_defect_le_self {n : Side} (hn : 5 ≤ (n : ℕ)) {y t a : ℝ} (hy : 0 < y) (hyt : y ≤ t) (ha : 0 ≤ a)
    (hsM : (486 : ℝ) ^ 2 * fib (dvd_slabX (dvd_refl (n : ℕ))) * (t * Real.exp (81 * (a + 1))) ≤ 1 / 2)
    (hs2M : (486 : ℝ) ^ 2 * fib (dvd_slabX (dvd_two (dvd_refl (n : ℕ)))) * (t * Real.exp (81 * (a + 1))) ≤ 1 / 2) :
    |2 * Real.log (xG (slabX n n) y 0) - Real.log (xG (slabX n (2 * n)) y 0)|
      ≤ (y / t) ^ (((n : ℕ) - 5) / 2 + 2)
        * (2 * budget (fib (dvd_slabX (dvd_refl (n : ℕ)))) n t a
          + budget (fib (dvd_slabX (dvd_two (dvd_refl (n : ℕ))))) n t a) :=
  time_defect_le (dvd_refl (n : ℕ)) hy hyt ha hsM hs2M (by omega)

end YangMills.TimeCover
