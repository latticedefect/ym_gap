import YM.Push.ABSOLUTE_SUMS.Log

/-!
# The marked logarithm identity, one mark: their cluster series differentiated (2026-11-22)

Tom, 2026-11-22: "Local: the words"; "Yes, dig for it" (`DescentLocal`); "Yes, build it" (the marked logarithm identity,
the piece that blocks both `DescentLocal` and the polymer term of `ConditionalDecay`).

## Where it stands

The readout of a group of insertions at a level is a marked density over the unmarked one
(`YM.Multi.modeReadout`); its locality up to tails, which `ProjectedLocality.DescentLocal` asks, is the cancellation of
the far polymers in that ratio: the logarithm identity for the marked polymer sum. Their library proves the identity
for a hard-core gas with real weights only (`YM.Push.AbsoluteSums.Gas.price_log`: under their convergence criterion
`Ready`, `log total = logSum`, `total` the sum over separated families, `logSum` the sum over clusters
`coefficient · ∏ w / (m+1)!`), by an ordinary differential equation on a real interval, and its headers say there is no
marked or complex version (`ReferenceLevel`, docstring of `ConditionalDecay`, item (2)). A marked part is a mixed
derivative of the real identity in one real parameter per mark. This file does one mark.

## What is here

* **`ready_mono`**: `Ready` is monotone in the weights (it is a budget).
* The weights `wAt w₀ w₁ s = w₀ + s w₁` and the bound `dom w₀ w₁ ε = ‖w₀‖ + ε ‖w₁‖`.
* **`eta_sum_erase_prod_le`**: for `u, v ≥ 0`, `η Σ_j v_j ∏_{i≠j} u_i ≤ ∏_i (u_i + η v_i)` (the derivative of a product
  of nonnegative factors is at most the difference quotient over `η`).
* **`hasDerivAt_term`**, **`norm_termD_le`**: each cluster term is differentiable in `s`, with derivative bounded on
  `|s| ≤ ε` by `η⁻¹` times the term at the weights `dom (ε + η)`.
* **`hasDerivAt_logSum`**: if `Ready` holds at `dom (ε + η)`, the cluster series is differentiable at `0`, termwise
  (Mathlib's `hasDerivAt_tsum_of_isPreconnected` on `(−ε, ε)`).
* **`hasDerivAt_total`**: on a finite alphabet the total is a polynomial in `s`; its derivative at `0` is the marked
  total `markedTotal R w₀ w₁ = Σ_{separated S} Σ_{j ∈ S} w₁(j) ∏_{i ∈ S, i ≠ j} w₀(i)`.
* **`marked_log_one`** (the identity): under `Ready` at `dom (ε + η)`,
  `markedTotal / total = Σ_clusters coefficient · (Σ_j w₁(z_j) ∏_{i≠j} w₀(z_i)) / (m+1)!`.
* **`markedTerm_eq_zero`**: a cluster none of whose polymers carries the mark (`w₁ = 0` on all of them) contributes
  nothing. So the ratio is a sum over the clusters that touch the mark.
* **`marked_tail`** (the locality): if the mark sits on polymers through a site `x`, the clusters whose union has cover
  number at least `c` contribute at most `η⁻¹ γ (1 − q)⁻¹ e^{−a c}` in all (their `log_hit_tail`, with the currency
  `e^{a · coverNumber}` paying for the spread). So the ratio is, up to `e^{−a c}`, the sum over the clusters through `x`
  of cover number below `c`: local up to an exponential tail, the shape `DescentLocal` asks.

## What it does not do

One mark only: a group of `n` insertions needs the mixed derivative in `n` parameters and the partition formula
(`part_t total / total = Σ_π ∏_B part_B logSum`). The tail is in cover number; turning it into the physical distance of
`DescentLocal` needs their `coverNumber` against distance (as in `YM.Multi.earned_le_of_separation`). The matching of
`markedTotal` with the part of their marked polymer sum `gasPoly` at a fixed field, including fields with large-field
regions (covered sums, where only their `Covered.exclusion` applies), is not done; nor that their activities with an
insertion meet `Ready` at `‖w₀‖ + (ε + η)‖w₁‖`. Nothing here is a step on `WordLossContraction` by itself.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.MarkedLog

open YM.Push.AbsoluteSums YM.Push.AbsoluteSums.Gas YM.Push.AbsoluteSums.Trees YM.Push.AbsoluteSums.Ursell
open YM.RG YM.Lattice Finset Filter
open scoped BigOperators Classical Topology

variable {ι : Type*} (R : ι → ι → Prop)

/-! ## The convergence criterion is monotone -/

/-- **`Ready` is monotone in the weights**: it is a budget on the weights, which smaller weights keep. -/
theorem ready_mono {n : Side} {X : ι → Support n} {B : ℕ} {w w' : ι → ℝ} {a γ δ q : ℝ}
    (h : Ready X B w a γ δ q) (h0 : ∀ i, 0 ≤ w' i) (hle : ∀ i, w' i ≤ w i) : Ready X B w' a γ δ q := by
  obtain ⟨hg, hd, hq, hq1, -, hh⟩ := h
  refine ⟨hg, hd, hq, hq1, h0, fun x => ?_⟩
  refine budget_mono (hh x) (fun i => ?_) (fun i => ?_)
  · split_ifs
    · exact mul_nonneg (h0 i) (Real.exp_pos _).le
    · exact le_rfl
  · split_ifs
    · exact mul_le_mul_of_nonneg_right (hle i) (Real.exp_pos _).le
    · exact le_rfl

/-! ## One real parameter for one mark -/

/-- The weights with the mark at strength `s`: `w₀ + s w₁`. -/
def wAt (w0 w1 : ι → ℝ) (s : ℝ) : ι → ℝ := fun i => w0 i + s * w1 i

/-- A bound for the weights at `|s| ≤ ε`: `‖w₀‖ + ε ‖w₁‖`. -/
def dom (w0 w1 : ι → ℝ) (ε : ℝ) : ι → ℝ := fun i => ‖w0 i‖ + ε * ‖w1 i‖

lemma wAt_zero (w0 w1 : ι → ℝ) : wAt w0 w1 0 = w0 := by
  funext i; simp [wAt]

lemma dom_nonneg (w0 w1 : ι → ℝ) {ε : ℝ} (hε : 0 ≤ ε) (i : ι) : 0 ≤ dom w0 w1 ε i :=
  add_nonneg (norm_nonneg _) (mul_nonneg hε (norm_nonneg _))

lemma norm_wAt_le (w0 w1 : ι → ℝ) {s ε : ℝ} (hs : |s| ≤ ε) (i : ι) : ‖wAt w0 w1 s i‖ ≤ dom w0 w1 ε i := by
  unfold wAt dom
  calc ‖w0 i + s * w1 i‖ ≤ ‖w0 i‖ + ‖s * w1 i‖ := norm_add_le _ _
    _ = ‖w0 i‖ + |s| * ‖w1 i‖ := by rw [norm_mul, Real.norm_eq_abs s]
    _ ≤ ‖w0 i‖ + ε * ‖w1 i‖ := by gcongr

lemma dom_mono (w0 w1 : ι → ℝ) {ε ε' : ℝ} (h : ε ≤ ε') (i : ι) : dom w0 w1 ε i ≤ dom w0 w1 ε' i := by
  unfold dom; gcongr

/-! ## The derivative of a product of nonnegative factors -/

/-- **`Q + η D ≤ P`**: with `P = ∏ (u + η v)`, `Q = ∏ u`, `D = Σ_j v_j ∏_{i≠j} u_i`, for `u, v ≥ 0`, `η ≥ 0`. -/
lemma prod_add_eta_sum_le {α : Type*} [DecidableEq α] (u v : α → ℝ) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    {η : ℝ} (hη : 0 ≤ η) (S : Finset α) :
    (∏ i ∈ S, u i) + η * ∑ j ∈ S, (∏ i ∈ S.erase j, u i) * v j ≤ ∏ i ∈ S, (u i + η * v i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha, Finset.erase_insert ha]
    have hsum : ∑ j ∈ S, (∏ i ∈ (insert a S).erase j, u i) * v j
        = u a * ∑ j ∈ S, (∏ i ∈ S.erase j, u i) * v j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hja : j ≠ a := fun h => ha (h ▸ hj)
      rw [Finset.erase_insert_of_ne (Ne.symm hja), Finset.prod_insert (fun h => ha (Finset.mem_of_mem_erase h))]
      ring
    rw [hsum]
    have hQ : 0 ≤ ∏ i ∈ S, u i := Finset.prod_nonneg fun i _ => hu i
    have hD : 0 ≤ ∑ j ∈ S, (∏ i ∈ S.erase j, u i) * v j :=
      Finset.sum_nonneg fun j _ => mul_nonneg (Finset.prod_nonneg fun i _ => hu i) (hv j)
    have hP : (∏ i ∈ S, u i) + η * ∑ j ∈ S, (∏ i ∈ S.erase j, u i) * v j ≤ ∏ i ∈ S, (u i + η * v i) := ih
    have hfa : 0 ≤ u a + η * v a := add_nonneg (hu a) (mul_nonneg hη (hv a))
    have key := mul_le_mul_of_nonneg_left hP hfa
    nlinarith [mul_nonneg (mul_nonneg hη hη) (mul_nonneg (hv a) hD), hu a, hv a]

/-- **The derivative of a product is at most the difference quotient**: `η Σ_j v_j ∏_{i≠j} u_i ≤ ∏ (u + η v)`. -/
lemma eta_sum_erase_prod_le {α : Type*} [DecidableEq α] (u v : α → ℝ) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    {η : ℝ} (hη : 0 ≤ η) (S : Finset α) :
    η * ∑ j ∈ S, (∏ i ∈ S.erase j, u i) * v j ≤ ∏ i ∈ S, (u i + η * v i) := by
  have := prod_add_eta_sum_le u v hu hv hη S
  have hQ : 0 ≤ ∏ i ∈ S, u i := Finset.prod_nonneg fun i _ => hu i
  linarith

/-! ## The cluster terms -/

/-- The derivative in `s` of the cluster term at `w₀ + s w₁`. -/
def termD (w0 w1 : ι → ℝ) (s : ℝ) (z : Clusters ι) : ℝ :=
  coefficient R z.2 * (∑ j, (∏ i ∈ univ.erase j, wAt w0 w1 s (z.2 i)) * w1 (z.2 j)) / (z.1 + 1).factorial

/-- The marked cluster term: the derivative at `s = 0`. -/
def markedTerm (w0 w1 : ι → ℝ) (z : Clusters ι) : ℝ :=
  coefficient R z.2 * (∑ j, (∏ i ∈ univ.erase j, w0 (z.2 i)) * w1 (z.2 j)) / (z.1 + 1).factorial

lemma termD_zero (w0 w1 : ι → ℝ) (z : Clusters ι) : termD R w0 w1 0 z = markedTerm R w0 w1 z := by
  unfold termD markedTerm; rw [wAt_zero]

/-- **Each cluster term is differentiable in the strength of the mark.** -/
theorem hasDerivAt_term (w0 w1 : ι → ℝ) (z : Clusters ι) (s : ℝ) :
    HasDerivAt (fun s => term R (wAt w0 w1 s) z) (termD R w0 w1 s z) s := by
  have hf : ∀ i ∈ (univ : Finset (Option (Fin z.1))),
      HasDerivAt (fun s => wAt w0 w1 s (z.2 i)) (w1 (z.2 i)) s := by
    intro i _
    unfold wAt
    simpa using ((hasDerivAt_id s).mul_const (w1 (z.2 i))).const_add (w0 (z.2 i))
  have hp := HasDerivAt.fun_finsetProd hf
  have := (hp.const_mul (coefficient R z.2)).div_const ((z.1 + 1).factorial : ℝ)
  unfold term termD
  simpa [smul_eq_mul, mul_comm] using this

/-- **The derivative of a cluster term is bounded on `|s| ≤ ε`** by `η⁻¹` times the term at the weights
`dom (ε + η)`. -/
theorem norm_termD_le (w0 w1 : ι → ℝ) {s ε η : ℝ} (hs : |s| ≤ ε) (hε : 0 ≤ ε) (hη : 0 < η) (z : Clusters ι) :
    ‖termD R w0 w1 s z‖ ≤ η⁻¹ * ‖term R (dom w0 w1 (ε + η)) z‖ := by
  set u : Option (Fin z.1) → ℝ := fun i => dom w0 w1 ε (z.2 i) with hu
  set v : Option (Fin z.1) → ℝ := fun i => ‖w1 (z.2 i)‖ with hv
  have hu0 : ∀ i, 0 ≤ u i := fun i => dom_nonneg w0 w1 hε _
  have hv0 : ∀ i, 0 ≤ v i := fun i => norm_nonneg _
  have hF : (0 : ℝ) < (z.1 + 1).factorial := by exact_mod_cast Nat.factorial_pos _
  -- the sum in the derivative, against `u` and `v`
  have hsum : ‖∑ j, (∏ i ∈ univ.erase j, wAt w0 w1 s (z.2 i)) * w1 (z.2 j)‖
      ≤ ∑ j, (∏ i ∈ univ.erase j, u i) * v j := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul, norm_prod]
    exact mul_le_mul_of_nonneg_right (Finset.prod_le_prod (fun i _ => norm_nonneg _)
      fun i _ => norm_wAt_le w0 w1 hs _) (norm_nonneg _)
  have heta := eta_sum_erase_prod_le u v hu0 hv0 hη.le (univ : Finset (Option (Fin z.1)))
  have hdom : ∏ i ∈ (univ : Finset (Option (Fin z.1))), (u i + η * v i)
      = ∏ i, dom w0 w1 (ε + η) (z.2 i) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [hu, hv, dom]; ring
  have hterm : ‖term R (dom w0 w1 (ε + η)) z‖
      = |coefficient R z.2| * (∏ i, dom w0 w1 (ε + η) (z.2 i)) / (z.1 + 1).factorial := by
    unfold term
    rw [norm_div, norm_mul, norm_prod, Real.norm_eq_abs]
    congr 1
    · congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (dom_nonneg w0 w1 (by linarith) _)]
    · rw [Real.norm_eq_abs, abs_of_pos hF]
  rw [hterm]
  unfold termD
  rw [norm_div, norm_mul, Real.norm_eq_abs (coefficient R z.2), Real.norm_eq_abs ((z.1 + 1).factorial : ℝ),
    abs_of_pos hF]
  have hc := abs_nonneg (coefficient R z.2)
  have h1 : |coefficient R z.2| * ‖∑ j, (∏ i ∈ univ.erase j, wAt w0 w1 s (z.2 i)) * w1 (z.2 j)‖
      ≤ |coefficient R z.2| * (η⁻¹ * ∏ i, dom w0 w1 (ε + η) (z.2 i)) := by
    refine mul_le_mul_of_nonneg_left (hsum.trans ?_) hc
    rw [← hdom, le_inv_mul_iff₀ hη]
    exact heta
  calc |coefficient R z.2| * ‖∑ j, (∏ i ∈ univ.erase j, wAt w0 w1 s (z.2 i)) * w1 (z.2 j)‖
        / (z.1 + 1).factorial
      ≤ |coefficient R z.2| * (η⁻¹ * ∏ i, dom w0 w1 (ε + η) (z.2 i)) / (z.1 + 1).factorial :=
        div_le_div_of_nonneg_right h1 hF.le
    _ = η⁻¹ * (|coefficient R z.2| * (∏ i, dom w0 w1 (ε + η) (z.2 i)) / (z.1 + 1).factorial) := by ring

/-! ## The cluster series, differentiated -/

/-- **The cluster series is differentiable at `0`, termwise**, when `Ready` holds at the weights `dom (ε + η)`. -/
theorem hasDerivAt_logSum {n : Side} (X : ι → Support n) (B : ℕ) (ht : Tests R X) (hX : ∀ i, (X i).Nonempty)
    {a γ δ q ε η : ℝ} (ha : 0 ≤ a) (hε : 0 < ε) (hη : 0 < η) (w0 w1 : ι → ℝ)
    (h : Ready X B (dom w0 w1 (ε + η)) a γ δ q) :
    HasDerivAt (fun s => logSum R (wAt w0 w1 s)) (∑' z, markedTerm R w0 w1 z) 0 := by
  have hεη : 0 ≤ ε + η := by linarith
  have hdomN : (fun i => ‖dom w0 w1 (ε + η) i‖) = dom w0 w1 (ε + η) := by
    funext i; rw [Real.norm_eq_abs, abs_of_nonneg (dom_nonneg w0 w1 hεη i)]
  have hR : Ready X B (fun i => ‖dom w0 w1 (ε + η) i‖) a γ δ q := by rw [hdomN]; exact h
  -- the bound on the derivatives is summable
  have hU : Summable fun z => η⁻¹ * ‖term R (dom w0 w1 (ε + η)) z‖ :=
    ((absolute R (dom w0 w1 (ε + η)) X B ht hX ha hR).2.1).mul_left _
  -- the series converges at `0`
  have hR0 : Ready X B (fun i => ‖w0 i‖) a γ δ q := by
    refine ready_mono h (fun i => norm_nonneg _) fun i => ?_
    have := dom_mono w0 w1 (show (0 : ℝ) ≤ ε + η by linarith) i
    simpa [dom] using this
  have hS0 : Summable fun z => term R (wAt w0 w1 0) z := by
    rw [wAt_zero]
    exact ((absolute R w0 X B ht hX ha hR0).2.1).of_norm
  have hmem : (0 : ℝ) ∈ Set.Ioo (-ε) ε := ⟨by linarith, hε⟩
  have := hasDerivAt_tsum_of_isPreconnected hU isOpen_Ioo isPreconnected_Ioo
    (g := fun z s => term R (wAt w0 w1 s) z) (g' := fun z s => termD R w0 w1 s z)
    (fun z s _ => hasDerivAt_term R w0 w1 z s)
    (fun z s hs => norm_termD_le R w0 w1 (abs_le.mpr ⟨hs.1.le, hs.2.le⟩) hε.le hη z) hmem hS0 hmem
  simp only [termD_zero] at this
  exact this

/-! ## The total, differentiated -/

/-- The marked total: the part of the total at the mark, `Σ_{separated S} Σ_{j ∈ S} w₁(j) ∏_{i ∈ S, i ≠ j} w₀(i)`. -/
def markedTotal [Fintype ι] (w0 w1 : ι → ℝ) : ℝ :=
  ∑ S : Finset ι, if separated R S then ∑ j ∈ S, (∏ i ∈ S.erase j, w0 i) * w1 j else 0

/-- **The total is a polynomial in the strength of the mark; its derivative at `0` is the marked total.** -/
theorem hasDerivAt_total [Fintype ι] (w0 w1 : ι → ℝ) :
    HasDerivAt (fun s => total R (wAt w0 w1 s)) (markedTotal R w0 w1) 0 := by
  have hval : ∀ S : Finset ι, HasDerivAt (fun s => value R (wAt w0 w1 s) S)
      (if separated R S then ∑ j ∈ S, (∏ i ∈ S.erase j, w0 i) * w1 j else 0) 0 := by
    intro S
    unfold value
    split_ifs with hS
    · have hf : ∀ i ∈ S, HasDerivAt (fun s => wAt w0 w1 s i) (w1 i) 0 := by
        intro i _
        unfold wAt
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (w1 i)).const_add (w0 i)
      have hp := HasDerivAt.fun_finsetProd hf
      simpa [smul_eq_mul, wAt_zero] using hp
    · exact hasDerivAt_const _ _
  have hsum := HasDerivAt.fun_sum (u := (univ : Finset (Finset ι))) fun S _ => hval S
  unfold total markedTotal
  simp_rw [tsum_fintype]
  exact hsum

/-! ## The identity -/

/-- **The marked logarithm identity, one mark.** For a hard-core gas on a finite alphabet whose weights
`dom w₀ w₁ (ε + η) = ‖w₀‖ + (ε + η)‖w₁‖` satisfy their convergence criterion `Ready` (`ε, η > 0`), the marked total over
the total is the sum over clusters of the marked cluster terms:
`markedTotal / total = Σ_z coefficient(z) · (Σ_j w₁(z_j) ∏_{i≠j} w₀(z_i)) / (m+1)!`. -/
theorem marked_log_one [Fintype ι] (hr : Hard R) {n : Side} (X : ι → Support n) (B : ℕ) (ht : Tests R X)
    {a γ δ q ε η : ℝ} (ha : 0 ≤ a) (hε : 0 < ε) (hη : 0 < η) (w0 w1 : ι → ℝ)
    (h : Ready X B (dom w0 w1 (ε + η)) a γ δ q) :
    markedTotal R w0 w1 / total R w0 = ∑' z, markedTerm R w0 w1 z := by
  have hX : ∀ i, (X i).Nonempty := fun i => by
    obtain ⟨x, hx, -⟩ := ht i i (hr.diag i); exact ⟨x, hx⟩
  -- on `(−ε, ε)` their identity holds at `w₀ + s w₁`
  have hready : ∀ s, |s| ≤ ε → Ready X B (fun i => ‖wAt w0 w1 s i‖) a γ δ q := fun s hs =>
    ready_mono h (fun i => norm_nonneg _)
      fun i => (norm_wAt_le w0 w1 hs i).trans (dom_mono w0 w1 (by linarith) i)
  have hlog : ∀ s, |s| ≤ ε → Real.log (total R (wAt w0 w1 s)) = logSum R (wAt w0 w1 s) := fun s hs =>
    (price_log R (wAt w0 w1 s) hr X B ht ha (hready s hs)).2.2.2.2
  have hpos : 0 < total R w0 := by
    have := (price_log R (wAt w0 w1 0) hr X B ht ha (hready 0 (by simp; linarith))).2.2.2.1
    rwa [wAt_zero] at this
  -- the two sides agree near `0`
  have hev : (fun s => Real.log (total R (wAt w0 w1 s))) =ᶠ[𝓝 0] fun s => logSum R (wAt w0 w1 s) := by
    have hnhds : Set.Icc (-ε) ε ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by linarith) hε
    filter_upwards [hnhds] with s hs
    exact hlog s (abs_le.mpr ⟨hs.1, hs.2⟩)
  have hL : HasDerivAt (fun s => Real.log (total R (wAt w0 w1 s))) (markedTotal R w0 w1 / total R w0) 0 := by
    have := (hasDerivAt_total R w0 w1).log (by rw [wAt_zero]; exact hpos.ne')
    simpa [wAt_zero] using this
  have hS := hasDerivAt_logSum R X B ht hX ha hε hη w0 w1 h
  exact hL.unique (hS.congr_of_eventuallyEq hev)

/-- **A cluster that does not touch the mark contributes nothing**: if `w₁` vanishes on every polymer of `z`, its
marked term is `0`. -/
theorem markedTerm_eq_zero (w0 w1 : ι → ℝ) (z : Clusters ι) (hz : ∀ j, w1 (z.2 j) = 0) :
    markedTerm R w0 w1 z = 0 := by
  unfold markedTerm
  simp [hz]

/-! ## The locality of the marked sum -/

/-- **The marked sum is local up to an exponential tail.** If the mark sits on polymers through the site `x`
(`w₁ i ≠ 0 → x ∈ X i`) and `Ready` holds at `dom w₀ w₁ (ε + η)`, the clusters whose union has cover number at least `c`
contribute at most `η⁻¹ γ (1 − q)⁻¹ e^{−a c}` in absolute value: the far clusters are exponentially small in their
cover number (their `log_hit_tail` at `m = 0`). -/
theorem marked_tail {n : Side} (X : ι → Support n) (B : ℕ) (ht : Tests R X) {a γ δ q ε η : ℝ} (ha : 0 ≤ a)
    (hε : 0 ≤ ε) (hη : 0 < η) (w0 w1 : ι → ℝ) (h : Ready X B (dom w0 w1 (ε + η)) a γ δ q) (x : Site n)
    (hw1 : ∀ i, w1 i ≠ 0 → x ∈ X i) (c : ℝ) :
    SumBudget (fun z : Clusters ι =>
        if c ≤ (coverNumber B (unionOf X z.2) : ℝ) then ‖markedTerm R w0 w1 z‖ else 0)
      (η⁻¹ * (γ * (1 - q)⁻¹) * Real.exp (-(a * c))) := by
  have hεη : 0 ≤ ε + η := by linarith
  have hL := log_hit_tail R X B ht h ha 0 x
  simp only [pow_zero, mul_one, zero_le, true_and] at hL
  have hS := budget_scale (show 0 ≤ η⁻¹ * Real.exp (-(a * c)) by positivity) hL
  refine budget_loosen (budget_mono hS (fun z => ?_) fun z => ?_) (le_of_eq (by ring))
  · split_ifs
    · exact norm_nonneg _
    · exact le_rfl
  have hcl : 0 ≤ clusters R (dom w0 w1 (ε + η)) z.2 := clusters_nonneg R (fun i => dom_nonneg w0 w1 hεη i) z.2
  have hcur0 : 0 ≤ currency B a (unionOf X z.2) := (Real.exp_pos _).le
  have hpre : 0 ≤ η⁻¹ * Real.exp (-(a * c)) := by positivity
  have hrhs : 0 ≤ η⁻¹ * Real.exp (-(a * c)) * (if x ∈ unionOf X z.2 then
      clusters R (dom w0 w1 (ε + η)) z.2 * currency B a (unionOf X z.2) else 0) := by
    by_cases hx : x ∈ unionOf X z.2
    · rw [if_pos hx]; exact mul_nonneg hpre (mul_nonneg hcl hcur0)
    · rw [if_neg hx, mul_zero]
  by_cases hc : c ≤ (coverNumber B (unionOf X z.2) : ℝ)
  · rw [if_pos hc]
    by_cases hz : ∀ j, w1 (z.2 j) = 0
    · rw [markedTerm_eq_zero R w0 w1 z hz, norm_zero]; exact hrhs
    push Not at hz
    obtain ⟨j, hj⟩ := hz
    have hx : x ∈ unionOf X z.2 := Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hw1 _ hj⟩
    rw [if_pos hx]
    -- the marked term against the cluster at `dom (ε + η)`, then against its currency
    have h1 : ‖markedTerm R w0 w1 z‖ ≤ η⁻¹ * clusters R (dom w0 w1 (ε + η)) z.2 := by
      have := norm_termD_le R w0 w1 (s := 0) (by simpa using hε) hε hη z
      rw [termD_zero, term_nonneg] at this
      have hdomN : (fun i => ‖dom w0 w1 (ε + η) i‖) = dom w0 w1 (ε + η) := by
        funext i; rw [Real.norm_eq_abs, abs_of_nonneg (dom_nonneg w0 w1 hεη i)]
      rwa [hdomN] at this
    have hcur : Real.exp (a * c) ≤ currency B a (unionOf X z.2) := by
      unfold currency
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hc ha)
    have h2 : clusters R (dom w0 w1 (ε + η)) z.2
        ≤ Real.exp (-(a * c)) * (clusters R (dom w0 w1 (ε + η)) z.2 * currency B a (unionOf X z.2)) := by
      have he : Real.exp (-(a * c)) * Real.exp (a * c) = 1 := by rw [← Real.exp_add]; simp
      calc clusters R (dom w0 w1 (ε + η)) z.2
          = Real.exp (-(a * c)) * (clusters R (dom w0 w1 (ε + η)) z.2 * Real.exp (a * c)) := by
            rw [mul_comm (clusters _ _ _), ← mul_assoc, he, one_mul]
        _ ≤ _ := by gcongr
    calc ‖markedTerm R w0 w1 z‖ ≤ η⁻¹ * clusters R (dom w0 w1 (ε + η)) z.2 := h1
      _ ≤ η⁻¹ * (Real.exp (-(a * c)) * (clusters R (dom w0 w1 (ε + η)) z.2 * currency B a (unionOf X z.2))) := by
        gcongr
      _ = η⁻¹ * Real.exp (-(a * c)) * (clusters R (dom w0 w1 (ε + η)) z.2 * currency B a (unionOf X z.2)) := by
        ring
  · rw [if_neg hc]; exact hrhs

end YangMills.MarkedLog
