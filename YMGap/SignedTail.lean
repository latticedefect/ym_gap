import YMGap.SmallExact
import YMGap.SignedGasReady

/-!
# The signed gases of two 2-cycles differ by an exponentially small amount (2026-11-20)

## Where this comes from

Step (D2) of `scratch_z2sectors/PLAN.md`. `SignedGasReady.log_xG` writes `log G(τ)` on the torus `(M; n, n, n)`
(`slabX n M`, `n ∣ M`) as their cluster sum `Gas.logSum (Clash) (activity τ)` with the activities
`y^{|γ|} (−1)^{τ·γ}`. `SmallExact.activity_eq_of_small_slab`: for a 2-cycle `τ`, a polymer with fewer than `n` faces
has the activity `y^{|γ|}` of `τ = 0`. Every activity has norm `y^{|γ|}` (`SignedGasReady.norm_activity`).

## What is proved

* `prod_le_of_large`, **`abs_term_sub_le`**: for weights `w₁`, `w₂` that agree off a set `P` of labels and have norm
  at most `g`, with `g ≤ ‖w'‖` everywhere and `g ≤ c ‖w'‖` on `P`, the two cluster terms of a cluster differ by at
  most `2c ‖term w' z‖`, and by nothing when no entry of the cluster is in `P`. Any entry may be the large one.
* **`abs_logSum_sub_le`**: then `|logSum w₁ − logSum w₂| ≤ 2c C` whenever `∑ ‖term w'‖ ≤ C` (their `SumBudget`).
* **`log_xG_sub_le`**: on `(M; n, n, n)`, for every 2-cycle `τ` and every `t` with `y ≤ t`,
  `|log G(τ) − log G(0)| ≤ epsTail = 2 (y/t)^n · n⁴ γ_t (1 − 4γ_t)⁻¹`, `γ_t = 972 K t e^{81(a+1)}`, `K = fib` the
  size of the kernel of the reduction to `Site n`, under the readiness condition of `log_xG` at `t`:
  `486² K t e^{81(a+1)} ≤ 1/2`. The bound does not depend on `τ`.
* **`log_xG_sub_le_sqrt`**: at `t = √y`, `|log G(τ) − log G(0)| ≤ 2 (√y)^n n⁴ γ_{√y} (1 − 4γ_{√y})⁻¹`.

## How

`P γ := n ≤ |γ|`, `g γ = y^{|γ|}`, `w' = activity t 0` (`‖w'‖ = t^{|γ|}`), `c = (y/t)^n`: `y^{|γ|} ≤ (y/t)^n t^{|γ|}`
when `|γ| ≥ n`. In a cluster holding a large polymer that entry pays `(y/t)^n` and the others are bounded by
`t^{|γ|}`; the cluster sum at `t` is their `Gas.absolute` (`n⁴ γ_t (1 − q)⁻¹`). No cover-number lower bound is used:
the factor comes from the activity of the large polymer itself.

## Not here

The time covering of fibre two for `G(0)` (D3), the count of the cycles in a coset and the constants (E), and
`fib = M/n` on `(M; n, n, n)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.SignedTail

open Finset
open YM YM.Lattice
open YangMills.TorusLattice YangMills.SectorTorus YangMills.Z2Poisson YangMills.Z2Torus
open YangMills.SectorCycles YangMills.SignedGas YangMills.SignedGasReady YangMills.SmallExact
open YM.Push.AbsoluteSums
open scoped Classical

/-! ## Two gases that differ only at large labels -/

/-- A product over a tuple with one entry in `P` pays the factor `c` of that entry. -/
lemma prod_le_of_large {ι : Type*} {m : ℕ} (g g' : ι → ℝ) {c : ℝ} (hg : ∀ i, 0 ≤ g i) (hle : ∀ i, g i ≤ g' i)
    (P : ι → Prop) (hP : ∀ i, P i → g i ≤ c * g' i) (z : Ursell.Tuple ι m) (j : Option (Fin m)) (hj : P (z j)) :
    ∏ i, g (z i) ≤ c * ∏ i, g' (z i) := by
  rw [← Finset.mul_prod_erase univ (fun i => g (z i)) (mem_univ j),
    ← Finset.mul_prod_erase univ (fun i => g' (z i)) (mem_univ j), ← mul_assoc]
  exact mul_le_mul (hP _ hj) (prod_le_prod (fun i _ => hg _) (fun i _ => hle _)) (prod_nonneg fun i _ => hg _)
    ((hg _).trans (hP _ hj))

/-- **One cluster term, two weights that agree off `P`**: the terms differ by at most `2c ‖term w' z‖`, and by
nothing when no entry of the cluster lies in `P`. -/
theorem abs_term_sub_le {ι : Type*} (R : ι → ι → Prop) (w₁ w₂ g w' : ι → ℝ) (P : ι → Prop) {c : ℝ} (hc : 0 ≤ c)
    (hagree : ∀ i, ¬ P i → w₁ i = w₂ i) (h₁ : ∀ i, ‖w₁ i‖ ≤ g i) (h₂ : ∀ i, ‖w₂ i‖ ≤ g i)
    (hle : ∀ i, g i ≤ ‖w' i‖) (hP : ∀ i, P i → g i ≤ c * ‖w' i‖) (z : Ursell.Clusters ι) :
    ‖Gas.term R w₁ z - Gas.term R w₂ z‖ ≤ 2 * c * ‖Gas.term R w' z‖ := by
  have hg : ∀ i, 0 ≤ g i := fun i => (norm_nonneg _).trans (h₁ i)
  rw [Gas.term_nonneg R w']
  by_cases hz : ∃ j, P (z.2 j)
  · obtain ⟨j, hj⟩ := hz
    have hpr := prod_le_of_large g (fun i => ‖w' i‖) hg hle P hP z.2 j hj
    have hG : Ursell.clusters R g z.2 ≤ c * Ursell.clusters R (fun i => ‖w' i‖) z.2 := by
      unfold Ursell.clusters
      calc |Ursell.coefficient R z.2| * (∏ i, g (z.2 i)) / ((z.1 + 1).factorial : ℝ)
          ≤ |Ursell.coefficient R z.2| * (c * ∏ i, ‖w' (z.2 i)‖) / ((z.1 + 1).factorial : ℝ) := by gcongr
        _ = c * (|Ursell.coefficient R z.2| * (∏ i, ‖w' (z.2 i)‖) / ((z.1 + 1).factorial : ℝ)) := by ring
    have hN : ∀ v : ι → ℝ, (∀ i, ‖v i‖ ≤ g i) → ‖Gas.term R v z‖ ≤ Ursell.clusters R g z.2 := by
      intro v hv
      rw [Gas.term_nonneg]
      unfold Ursell.clusters
      gcongr with i
      exact hv _
    calc ‖Gas.term R w₁ z - Gas.term R w₂ z‖ ≤ ‖Gas.term R w₁ z‖ + ‖Gas.term R w₂ z‖ := norm_sub_le _ _
      _ ≤ Ursell.clusters R g z.2 + Ursell.clusters R g z.2 := add_le_add (hN w₁ h₁) (hN w₂ h₂)
      _ ≤ c * Ursell.clusters R (fun i => ‖w' i‖) z.2 + c * Ursell.clusters R (fun i => ‖w' i‖) z.2 :=
          add_le_add hG hG
      _ = 2 * c * Ursell.clusters R (fun i => ‖w' i‖) z.2 := by ring
  · push Not at hz
    have hp : ∏ i, w₁ (z.2 i) = ∏ i, w₂ (z.2 i) := prod_congr rfl fun i _ => hagree _ (hz i)
    have he : Gas.term R w₁ z = Gas.term R w₂ z := by simp only [Gas.term, hp]
    rw [he, sub_self, norm_zero]
    exact mul_nonneg (by positivity) (Ursell.clusters_nonneg R (fun _ => norm_nonneg _) z.2)

/-- **Two cluster sums whose weights agree off `P`**: `|logSum w₁ − logSum w₂| ≤ 2c C`, `C` a budget of the
cluster sum at `w'`. -/
theorem abs_logSum_sub_le {ι : Type*} (R : ι → ι → Prop) (w₁ w₂ g w' : ι → ℝ) (P : ι → Prop) {c C : ℝ}
    (hc : 0 ≤ c) (hagree : ∀ i, ¬ P i → w₁ i = w₂ i) (h₁ : ∀ i, ‖w₁ i‖ ≤ g i) (h₂ : ∀ i, ‖w₂ i‖ ≤ g i)
    (hle : ∀ i, g i ≤ ‖w' i‖) (hP : ∀ i, P i → g i ≤ c * ‖w' i‖)
    (hs₁ : Summable (Gas.term R w₁)) (hs₂ : Summable (Gas.term R w₂))
    (hB : YM.RG.SumBudget (fun z : Ursell.Clusters ι => ‖Gas.term R w' z‖) C) :
    |Gas.logSum R w₁ - Gas.logSum R w₂| ≤ 2 * c * C := by
  unfold Gas.logSum
  rw [← hs₁.tsum_sub hs₂, ← Real.norm_eq_abs]
  refine (tsum_of_norm_bounded (hB.2.1.hasSum.mul_left (2 * c))
    fun z => abs_term_sub_le R w₁ w₂ g w' P hc hagree h₁ h₂ hle hP z).trans ?_
  exact mul_le_mul_of_nonneg_left hB.2.2 (by positivity)

/-! ## On the torus `(M; n, n, n)` -/

/-- **The bound**: `2 (y/t)^n · n⁴ γ_t (1 − 4γ_t)⁻¹`, `γ_t = 972 K t e^{81(a+1)}`. -/
def epsTail (K : ℕ) (n : Side) (y t a : ℝ) : ℝ :=
  2 * (y / t) ^ (n : ℕ) * (((n.val ^ 4 : ℕ) : ℝ) * (972 * (K : ℝ) * (t * Real.exp (81 * (a + 1))))
    * (1 - 4 * (972 * (K : ℝ) * (t * Real.exp (81 * (a + 1)))))⁻¹)

lemma pow_le_ratio {y t : ℝ} (hy : 0 < y) (hyt : y ≤ t) {n k : ℕ} (hk : n ≤ k) :
    y ^ k ≤ (y / t) ^ n * t ^ k := by
  have ht : 0 < t := hy.trans_le hyt
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [show (y / t) ^ n * t ^ (n + d) = y ^ n * t ^ d by
    rw [div_pow, pow_add]; field_simp, pow_add]
  gcongr

/-- **The ℤ/2 gases of a 2-cycle and of `0` on `(M; n, n, n)` differ by an exponentially small amount, uniformly in
the cycle**: for every `t ≥ y` at which `log_xG`'s readiness holds,
`|log G(τ) − log G(0)| ≤ 2 (y/t)^n · n⁴ γ_t (1 − 4γ_t)⁻¹`. -/
theorem log_xG_sub_le {n M : Side} (h : (n : ℕ) ∣ (M : ℕ)) {y t a : ℝ} (hy : 0 < y) (hyt : y ≤ t) (ha : 0 ≤ a)
    (hsmall : (486 : ℝ) ^ 2 * fib (dvd_slabX h) * (t * Real.exp (81 * (a + 1))) ≤ 1 / 2)
    {τ : XFace (slabX n M) → ZMod 2} (hτ : τ ∈ kerT (xd1 (slabX n M))) :
    |Real.log (xG (slabX n M) y τ) - Real.log (xG (slabX n M) y 0)| ≤ epsTail (fib (dvd_slabX h)) n y t a := by
  have hN := dvd_slabX h
  have ht : 0 < t := hy.trans_le hyt
  have hsy : (486 : ℝ) ^ 2 * fib hN * (y * Real.exp (81 * (a + 1))) ≤ 1 / 2 :=
    le_trans (by gcongr) hsmall
  rw [log_xG hN hy ha hsy τ, log_xG hN hy ha hsy 0]
  have hs : ∀ σ : XFace (slabX n M) → ZMod 2, Summable (Gas.term (Clash (xd2 (slabX n M))) (activity _ y σ)) :=
    fun σ => (Gas.absolute _ _ (polySupp hN) 0 (tests hN) (supp_nonempty hN) ha (ready hN hy ha hsy σ)).2.1.of_norm
  have hB := Gas.absolute (Clash (xd2 (slabX n M))) (activity _ t 0) (polySupp hN) 0 (tests hN) (supp_nonempty hN) ha
    (ready hN ht ha hsmall 0)
  unfold epsTail
  refine abs_logSum_sub_le (Clash (xd2 (slabX n M))) (activity _ y τ) (activity _ y 0) (fun γ => y ^ γ.1.card)
    (activity _ t 0) (fun γ => (n : ℕ) ≤ γ.1.card) (c := (y / t) ^ (n : ℕ)) (by positivity) ?_ ?_ ?_ ?_ ?_
    (hs τ) (hs 0) hB
  · intro γ hγ
    rw [activity_eq_of_small_slab y hτ γ (not_le.mp hγ), activity_zero]
  · intro γ; rw [norm_activity hy.le]
  · intro γ; rw [norm_activity hy.le]
  · intro γ; rw [norm_activity ht.le]; exact pow_le_pow_left₀ hy.le hyt _
  · intro γ hγ; rw [norm_activity ht.le]; exact pow_le_ratio hy hyt hγ

/-- **At `t = √y`**: `|log G(τ) − log G(0)| ≤ 2 (√y)^n · n⁴ γ_{√y} (1 − 4γ_{√y})⁻¹` for every 2-cycle `τ`, under the
readiness condition at `√y` (`y ≤ 1`). -/
theorem log_xG_sub_le_sqrt {n M : Side} (h : (n : ℕ) ∣ (M : ℕ)) {y a : ℝ} (hy : 0 < y) (hy1 : y ≤ 1) (ha : 0 ≤ a)
    (hsmall : (486 : ℝ) ^ 2 * fib (dvd_slabX h) * (Real.sqrt y * Real.exp (81 * (a + 1))) ≤ 1 / 2)
    {τ : XFace (slabX n M) → ZMod 2} (hτ : τ ∈ kerT (xd1 (slabX n M))) :
    |Real.log (xG (slabX n M) y τ) - Real.log (xG (slabX n M) y 0)|
      ≤ 2 * Real.sqrt y ^ (n : ℕ) * (((n.val ^ 4 : ℕ) : ℝ)
          * (972 * (fib (dvd_slabX h) : ℝ) * (Real.sqrt y * Real.exp (81 * (a + 1))))
          * (1 - 4 * (972 * (fib (dvd_slabX h) : ℝ) * (Real.sqrt y * Real.exp (81 * (a + 1)))))⁻¹) := by
  have hyt : y ≤ Real.sqrt y := by
    have h0 := Real.sqrt_nonneg y
    have h1 : Real.sqrt y ≤ 1 := Real.sqrt_le_one.mpr hy1
    calc y = Real.sqrt y * Real.sqrt y := (Real.mul_self_sqrt hy.le).symm
      _ ≤ Real.sqrt y * 1 := mul_le_mul_of_nonneg_left h1 h0
      _ = Real.sqrt y := mul_one _
  have := log_xG_sub_le h hy hyt ha hsmall hτ
  unfold epsTail at this
  rwa [Real.div_sqrt] at this

end YangMills.SignedTail
