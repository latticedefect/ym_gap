import Mathlib
import YMGap.SpatialCluster

/-!
# The first flip with the plaquettes on: every link is refreshed, in every volume (2026-11-17)

Tom, 2026-11-17: "okay now atatkc wordlosscontraction"; "Yes, prove it" (the first-flip bound on their kernel with
the plaquettes on).

Their kernel for one step in time is `D · kin · D` (`LetterFlip.heat_eq_evenPart_mul_kin`): the kinetic step, with
the weight `e^{−sV/2}` of the spatial plaquettes on both sides. Divided by its mass it is the kinetic law tilted by
the potential (`SpatialFirstOrder.tilt`, `weight2_ratio`). `KineticSlice.kineticContraction` is the Doeblin floor of
the kinetic step alone. This file is the floor with the plaquettes on.

## What is proved

* **`density_floor`.** In the tilted law at any slice `X`, the density in one link `v`, the other links held, at
  any value is at least `c′ = e^{−2β − sΩ/2}` times the density at any other value. `e^{−2β}` is the floor of the
  temporal plaquette on the link (`exp_le_linkWeight`); `Ω` is how far the potential can move when that one link
  moves. So given all the other links, the link is Haar with probability at least `c′`.
* **`abs_integral_mul_le_of_floor`**, **`abs_integral_mul_le_of_link_floor`**: against such a density, a function
  whose mean over the link is zero whatever the other links are has mean at most `(1 − c′)` times its bound.
* **`abs_tilt_le_of_link_mean_zero`**: so in the tilted kinetic law, from every slice `X`,
  `|tilt h| ≤ (1 − e^{−2β − sΩ/2}) · sup |h|` for every such `h`.
* **`abs_tilt_word_le`**: a word that uses the link once, with a class function of Haar mean zero, is such a
  function (`integral_word_link`, from `SpatialCluster.integral_update_word`).
* **`potential_osc`**, **`abs_tilt_word_le_words`**: for a potential that is a sum of prices of words, `Ω` is twice
  the number of those words through the link (the price is in `[0, 2]`), and the constant is
  `1 − e^{−2β − s·(words through the link)}`. (The count is a filter; its decidability is an argument, so that the
  statement at a concrete lattice carries the instance Lean finds there.)
* **On their slice.** `faces_through_card_le`: at most `3 · (pairs of directions)` spatial plaquettes pass through
  a link, whatever the side of the torus (the true number is `2 · (directions − 1)`; the bound is the cheap one).
  **`abs_weight2_word_le`**, **`abs_weight2_word_le_uniform`**: for their transfer weight, every starting slice and
  every temporal gauge field, a word of the next slice that uses a link once has normalised mean at most
  `(1 − e^{−2β − 3·(pairs)·s}) · sup |φ|`. The constant does not depend on the volume.

## What is not here

* **Nothing on `WordLossContraction`.** This is a bound on the first step. The loss ratio `D_{k+1}/D_k` never
  decreases (`LossContraction.loss_sq_le`), so no bound at the first step reaches the late ones. For the late steps
  the refreshed links have to cut the dependence between two copies of the chain, and the links that are not
  refreshed fail to percolate only when `c′` is near one. No door to `JointExistenceWithGap` is opened here.
* **The size of the constant.** `c′ = e^{−2β − 3·(pairs)·s}`: at the reference coupling (`β` above `6.5·10⁵`,
  PLAN F3) it is of the order `e^{−10⁶}`. The bound is true and uniform in the volume; it is not small.
* **The normalised step is not their step.** The statement is for the step divided by its mass at `X`
  (`weight2_ratio`); the mass depends on `X`, so this is the tilted law, not the symmetric kernel `D · kin · D`
  acting on `L²`. The comparison of the two is the first eigenvector, which is not controlled
  (`LetterFlip.lean`, "What is not here").
* **A word that uses a link twice**, or a function with no link over which its mean vanishes.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.FirstFlip

open MeasureTheory YM Function
open YangMills.LatticeLetter YangMills.KineticDoeblin YangMills.SliceTensor YangMills.WordHolonomy
open YangMills.WordHalfStep YangMills.SpatialFirstOrder YangMills.SpatialCluster
open scoped BigOperators

variable (G : Gauge) {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### One link -/

/-- **One link.** If a continuous density on the group is, at every point, at least `c` times its value at every
other point, then against it a function of Haar mean zero bounded by `M` has integral at most `(1 − c) M` times the
mass of the density: the part `c ·` (mass) of the density is Haar, and kills the function. -/
lemma abs_integral_mul_le_of_floor {D ψ : G.El → ℝ} (hD : Continuous D) (hψ : Continuous ψ)
    (hψ0 : ∫ g, ψ g ∂G.probHaar = 0) {M : ℝ} (hM : ∀ g, |ψ g| ≤ M) {c : ℝ}
    (hc : ∀ g g', c * D g' ≤ D g) :
    |∫ g, D g * ψ g ∂G.probHaar| ≤ (1 - c) * M * ∫ g, D g ∂G.probHaar := by
  have hDi : Integrable D G.probHaar := integrable_compact _ hD
  have hψi : Integrable ψ G.probHaar := integrable_compact _ hψ
  have hfloor : ∀ g, c * ∫ g', D g' ∂G.probHaar ≤ D g := by
    intro g
    have h : ∫ g', c * D g' ∂G.probHaar ≤ ∫ _g' : G.El, D g ∂G.probHaar :=
      integral_mono (hDi.const_mul c) (integrable_const _) (fun g' => hc g g')
    rw [integral_const_mul, integral_const] at h
    simpa using h
  have hsplit : ∫ g, D g * ψ g ∂G.probHaar
      = ∫ g, (D g - c * ∫ g', D g' ∂G.probHaar) * ψ g ∂G.probHaar := by
    have e : ∀ g, (D g - c * ∫ g', D g' ∂G.probHaar) * ψ g
        = D g * ψ g - c * (∫ g', D g' ∂G.probHaar) * ψ g := fun g => by ring
    have i1 : Integrable (fun g => D g * ψ g) G.probHaar := integrable_compact _ (hD.mul hψ)
    have i2 : Integrable (fun g => c * (∫ g', D g' ∂G.probHaar) * ψ g) G.probHaar := hψi.const_mul _
    simp_rw [e]
    rw [integral_sub i1 i2, integral_const_mul, hψ0, mul_zero, sub_zero]
  rw [hsplit]
  have hbound : ∀ g, ‖(D g - c * ∫ g', D g' ∂G.probHaar) * ψ g‖
      ≤ (D g - c * ∫ g', D g' ∂G.probHaar) * M := by
    intro g
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr (hfloor g))]
    exact mul_le_mul_of_nonneg_left (hM g) (sub_nonneg.mpr (hfloor g))
  have hint : Integrable (fun g => (D g - c * ∫ g', D g' ∂G.probHaar) * M) G.probHaar :=
    (hDi.sub (integrable_const _)).mul_const M
  have h := norm_integral_le_of_norm_le hint (Filter.Eventually.of_forall hbound)
  rw [Real.norm_eq_abs] at h
  refine h.trans (le_of_eq ?_)
  rw [integral_mul_const, integral_sub hDi (integrable_const _), integral_const]
  simp
  ring

/-- **One link of a field.** A continuous density on the fields that, in the link `v` with the others held, is at
every value at least `c` times its value at every other; a continuous function bounded by `M` whose mean over the
link `v` is zero whatever the other links are. Its integral against the density is at most `(1 − c) M` times the
mass. -/
lemma abs_integral_mul_le_of_link_floor (v : ι) {F h : (ι → G.El) → ℝ} (hF : Continuous F) (hh : Continuous h)
    (h0 : ∀ Y, ∫ g, h (update Y v g) ∂G.probHaar = 0) {M : ℝ} (hM : ∀ Y, |h Y| ≤ M) {c : ℝ}
    (hc : ∀ (Y : ι → G.El) (g g' : G.El), c * F (update Y v g') ≤ F (update Y v g)) :
    |∫ Y, F Y * h Y ∂(law G ι)| ≤ (1 - c) * M * ∫ Y, F Y ∂(law G ι) := by
  have hFh : Continuous fun Y => F Y * h Y := hF.mul hh
  rw [integral_resample G v hFh, integral_resample G v hF]
  have hA : Continuous fun Y : ι → G.El => ∫ g, F (update Y v g) ∂G.probHaar := by
    have hc0 := continuous_coordStep G v 0 hF
    have e : coordStep G v 0 F = fun Y => ∫ g, F (update Y v g) ∂G.probHaar :=
      funext (coordStep_zero_apply G v F)
    rwa [e] at hc0
  have hpt : ∀ Y : ι → G.El, ‖∫ g, F (update Y v g) * h (update Y v g) ∂G.probHaar‖
      ≤ (1 - c) * M * ∫ g, F (update Y v g) ∂G.probHaar := by
    intro Y
    have hu : Continuous fun g : G.El => update Y v g := continuous_const.update v continuous_id
    rw [Real.norm_eq_abs]
    exact abs_integral_mul_le_of_floor G (D := fun g => F (update Y v g)) (ψ := fun g => h (update Y v g))
      (hF.comp hu) (hh.comp hu) (h0 Y) (fun g => hM _) (hc Y)
  have hint : Integrable (fun Y : ι → G.El => (1 - c) * M * ∫ g, F (update Y v g) ∂G.probHaar) (law G ι) :=
    (integrable_compact _ hA).const_mul _
  have h := norm_integral_le_of_norm_le hint (Filter.Eventually.of_forall hpt)
  rw [Real.norm_eq_abs, integral_const_mul] at h
  exact h

/-! ### The tilted kinetic law -/

/-- The density of the tilted kinetic law from the slice `X`, not normalised: the temporal plaquettes of the step
from `X` to `Y`, and half the potential of `Y`. -/
def density (β s : ℝ) (V : (ι → G.El) → ℝ) (X Y : ι → G.El) : ℝ :=
  (∏ p, linkWeight G β ((X p)⁻¹ * Y p)) * Real.exp (-s * V Y / 2)

omit [DecidableEq ι] in
lemma density_pos (β s : ℝ) (V : (ι → G.El) → ℝ) (X Y : ι → G.El) : 0 < density G β s V X Y :=
  mul_pos (Finset.prod_pos fun _ _ => linkWeight_pos G β _) (Real.exp_pos _)

omit [DecidableEq ι] in
lemma continuous_density (β s : ℝ) {V : (ι → G.El) → ℝ} (hV : Continuous V) (X : ι → G.El) :
    Continuous (density G β s V X) :=
  (continuous_weight G β X).mul (Real.continuous_exp.comp ((continuous_const.mul hV).div_const 2))

omit [DecidableEq ι] in
/-- The tilted kinetic law is the mean against its density. -/
lemma tilt_eq_density {β : ℝ} (hβ : 0 ≤ β) (s : ℝ) (V h : (ι → G.El) → ℝ) (X : ι → G.El) :
    tilt G β s V h X
      = (∫ Y, density G β s V X Y * h Y ∂(law G ι)) / ∫ Y, density G β s V X Y ∂(law G ι) := by
  have hZ := (pow_pos (linkZ_pos G hβ) (Fintype.card ι)).ne'
  unfold tilt kinStep
  rw [div_div_div_cancel_right₀ hZ]
  unfold prodStep density
  simp only [mul_assoc]

omit [DecidableEq ι] in
lemma integral_density_pos (β s : ℝ) {V : (ι → G.El) → ℝ} (hV : Continuous V) (X : ι → G.El) :
    0 < ∫ Y, density G β s V X Y ∂(law G ι) := by
  have h := prodStep_pos G β (g := fun Y => Real.exp (-s * V Y / 2))
    (Real.continuous_exp.comp ((continuous_const.mul hV).div_const 2)) (fun Y => Real.exp_pos _) X
  unfold prodStep at h
  exact h

/-- **The floor of the density in one link.** If moving the link `v` alone moves the potential by at most `Ω`,
then for `β, s ≥ 0` the density at one value of the link is at least `e^{−2β − sΩ/2}` times the density at any
other value, the other links held: `e^{−2β}` from the temporal plaquette on the link, `e^{−sΩ/2}` from the
potential. -/
lemma density_floor {β s Ω : ℝ} (hβ : 0 ≤ β) (hs : 0 ≤ s) {V : (ι → G.El) → ℝ} (v : ι)
    (hΩ : ∀ (Y : ι → G.El) (g g' : G.El), V (update Y v g) ≤ V (update Y v g') + Ω)
    (X Y : ι → G.El) (g g' : G.El) :
    Real.exp (-(2 * β) - s * Ω / 2) * density G β s V X (update Y v g')
      ≤ density G β s V X (update Y v g) := by
  unfold density
  have hprod : ∀ x : G.El, ∏ p, linkWeight G β ((X p)⁻¹ * update Y v x p)
      = linkWeight G β ((X v)⁻¹ * x) * ∏ p ∈ Finset.univ.erase v, linkWeight G β ((X p)⁻¹ * Y p) := by
    intro x
    rw [← Finset.mul_prod_erase Finset.univ (fun p => linkWeight G β ((X p)⁻¹ * update Y v x p))
      (Finset.mem_univ v)]
    simp only [update_self]
    congr 1
    exact Finset.prod_congr rfl fun p hp => by rw [update_of_ne (Finset.ne_of_mem_erase hp)]
  rw [hprod g, hprod g']
  have hRpos : 0 < ∏ p ∈ Finset.univ.erase v, linkWeight G β ((X p)⁻¹ * Y p) :=
    Finset.prod_pos fun _ _ => linkWeight_pos G β _
  generalize (∏ p ∈ Finset.univ.erase v, linkWeight G β ((X p)⁻¹ * Y p)) = R at hRpos ⊢
  have h1 : Real.exp (-(2 * β)) ≤ linkWeight G β ((X v)⁻¹ * g) := exp_le_linkWeight G hβ _
  have h2 : linkWeight G β ((X v)⁻¹ * g') ≤ 1 := linkWeight_le_one G hβ _
  have h3 : Real.exp (-(s * Ω / 2)) * Real.exp (-s * V (update Y v g') / 2)
      ≤ Real.exp (-s * V (update Y v g) / 2) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hmul := mul_le_mul_of_nonneg_left (hΩ Y g g') hs
    nlinarith
  calc Real.exp (-(2 * β) - s * Ω / 2)
        * (linkWeight G β ((X v)⁻¹ * g') * R * Real.exp (-s * V (update Y v g') / 2))
      = Real.exp (-(2 * β)) * R * linkWeight G β ((X v)⁻¹ * g')
          * (Real.exp (-(s * Ω / 2)) * Real.exp (-s * V (update Y v g') / 2)) := by
        rw [sub_eq_add_neg, Real.exp_add]
        ring
    _ ≤ Real.exp (-(2 * β)) * R * 1 * Real.exp (-s * V (update Y v g) / 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h2 (mul_nonneg (Real.exp_pos _).le hRpos.le)) h3
          (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
          (mul_nonneg (mul_nonneg (Real.exp_pos _).le hRpos.le) zero_le_one)
    _ ≤ linkWeight G β ((X v)⁻¹ * g) * R * Real.exp (-s * V (update Y v g) / 2) := by
        rw [mul_one]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hRpos.le) (Real.exp_pos _).le

/-- **The first flip, with the plaquettes on.** `β, s ≥ 0`; a continuous potential `V` that moves by at most `Ω`
when the link `v` alone moves; a continuous `h`, bounded by `M`, whose mean over the link `v` is zero whatever the
other links are. Then from every slice `X` its mean in the tilted kinetic law is at most
`(1 − e^{−2β − sΩ/2}) M`. Nothing here depends on the number of links. -/
theorem abs_tilt_le_of_link_mean_zero {β s Ω : ℝ} (hβ : 0 ≤ β) (hs : 0 ≤ s) {V : (ι → G.El) → ℝ}
    (hV : Continuous V) (v : ι)
    (hΩ : ∀ (Y : ι → G.El) (g g' : G.El), V (update Y v g) ≤ V (update Y v g') + Ω)
    {h : (ι → G.El) → ℝ} (hh : Continuous h) (h0 : ∀ Y, ∫ g, h (update Y v g) ∂G.probHaar = 0)
    {M : ℝ} (hM : ∀ Y, |h Y| ≤ M) (X : ι → G.El) :
    |tilt G β s V h X| ≤ (1 - Real.exp (-(2 * β) - s * Ω / 2)) * M := by
  have hI := integral_density_pos G β s hV X
  rw [tilt_eq_density G hβ, abs_div, abs_of_pos hI, div_le_iff₀ hI]
  exact abs_integral_mul_le_of_link_floor G v (continuous_density G β s hV X) hh h0 hM
    (density_floor G hβ hs v hΩ X)

/-! ### A word that uses the link once -/

/-- Integrating a link that a word uses once makes its holonomy Haar distributed
(`SpatialCluster.integral_update_word`, with the word split at the link). -/
lemma integral_word_link (φ : G.El → ℝ) (γ : List (ι × Bool)) (hγ : (γ.map Prod.fst).Nodup) {v : ι}
    (hv : v ∈ γ.map Prod.fst) (Y : ι → G.El) :
    ∫ g, φ (hol G γ (update Y v g)) ∂G.probHaar = ∫ g, φ g ∂G.probHaar := by
  obtain ⟨⟨w, b⟩, hp, hwv⟩ := List.mem_map.mp hv
  have hwv' : w = v := hwv
  subst hwv'
  obtain ⟨γ₁, γ₂, rfl⟩ := List.append_of_mem hp
  rw [List.map_append, List.map_cons, List.nodup_middle] at hγ
  have hnot := (List.nodup_cons.mp hγ).1
  have h1 : ∀ r ∈ γ₁, r.1 ≠ w := fun r hr hrw =>
    hnot (List.mem_append_left _ (List.mem_map.mpr ⟨r, hr, hrw⟩))
  have h2 : ∀ r ∈ γ₂, r.1 ≠ w := fun r hr hrw =>
    hnot (List.mem_append_right _ (List.mem_map.mpr ⟨r, hr, hrw⟩))
  exact integral_update_word G φ γ₁ γ₂ w b h1 h2 Y

/-- **The first flip of a word.** A word `γ` whose links are all different, `v` one of them; `φ` continuous on the
group, of Haar mean zero, bounded by `M`; a potential that moves by at most `Ω` when `v` alone moves. From every
slice, the mean of `φ` of the holonomy of the word in the tilted kinetic law is at most
`(1 − e^{−2β − sΩ/2}) M`. -/
theorem abs_tilt_word_le {β s Ω : ℝ} (hβ : 0 ≤ β) (hs : 0 ≤ s) {V : (ι → G.El) → ℝ} (hV : Continuous V)
    {φ : G.El → ℝ} (hφ : Continuous φ) (hφ0 : ∫ g, φ g ∂G.probHaar = 0) {M : ℝ} (hM : ∀ g, |φ g| ≤ M)
    (γ : List (ι × Bool)) (hγ : (γ.map Prod.fst).Nodup) {v : ι} (hv : v ∈ γ.map Prod.fst)
    (hΩ : ∀ (Y : ι → G.El) (g g' : G.El), V (update Y v g) ≤ V (update Y v g') + Ω) (X : ι → G.El) :
    |tilt G β s V (fun Y => φ (hol G γ Y)) X| ≤ (1 - Real.exp (-(2 * β) - s * Ω / 2)) * M := by
  have h0 : ∀ Y : ι → G.El, ∫ g, φ (hol G γ (update Y v g)) ∂G.probHaar = 0 := fun Y => by
    rw [integral_word_link G φ γ hγ hv Y, hφ0]
  exact abs_tilt_le_of_link_mean_zero G hβ hs hV v hΩ (h := fun Y => φ (hol G γ Y))
    (hφ.comp (continuous_hol G γ)) h0 (fun Y => hM _) X

/-! ### A potential that is a sum of words -/

omit [Fintype ι] in
/-- **How far a sum of prices of words moves when one link moves:** at most twice the number of the words through
the link. A word that does not use the link does not move; the price of one that does is in `[0, 2]`. -/
lemma potential_osc {I : Type*} [Fintype I] (w : I → List (ι × Bool)) (v : ι)
    [DecidablePred fun f => v ∈ (w f).map Prod.fst] (Y : ι → G.El) (g g' : G.El) :
    ∑ f, G.price (hol G (w f) (update Y v g))
      ≤ ∑ f, G.price (hol G (w f) (update Y v g'))
        + 2 * ((Finset.univ.filter fun f => v ∈ (w f).map Prod.fst).card : ℝ) := by
  have key : ∀ f, G.price (hol G (w f) (update Y v g))
      ≤ G.price (hol G (w f) (update Y v g')) + (if v ∈ (w f).map Prod.fst then (2 : ℝ) else 0) := by
    intro f
    split_ifs with hf
    · have h1 := (G.price_range (hol G (w f) (update Y v g))).2
      have h2 := (G.price_range (hol G (w f) (update Y v g'))).1
      linarith
    · have e1 : G.price (hol G (w f) (update Y v g)) = G.price (hol G (w f) Y) :=
        ignores_word G G.price (w f) hf Y g
      have e2 : G.price (hol G (w f) (update Y v g')) = G.price (hol G (w f) Y) :=
        ignores_word G G.price (w f) hf Y g'
      rw [e1, e2, add_zero]
  calc ∑ f, G.price (hol G (w f) (update Y v g))
      ≤ ∑ f, (G.price (hol G (w f) (update Y v g'))
          + (if v ∈ (w f).map Prod.fst then (2 : ℝ) else 0)) := Finset.sum_le_sum fun f _ => key f
    _ = ∑ f, G.price (hol G (w f) (update Y v g'))
          + 2 * ((Finset.univ.filter fun f => v ∈ (w f).map Prod.fst).card : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero,
          nsmul_eq_mul, mul_comm]

/-- **The first flip of a word, the potential a sum of words.** The constant is
`1 − e^{−2β − s·N}`, `N` the number of words of the potential through the link. -/
theorem abs_tilt_word_le_words {I : Type*} [Fintype I] {β s : ℝ} (hβ : 0 ≤ β) (hs : 0 ≤ s)
    (w : I → List (ι × Bool)) {v : ι} [DecidablePred fun f => v ∈ (w f).map Prod.fst] {φ : G.El → ℝ}
    (hφ : Continuous φ) (hφ0 : ∫ g, φ g ∂G.probHaar = 0) {M : ℝ} (hM : ∀ g, |φ g| ≤ M)
    (γ : List (ι × Bool)) (hγ : (γ.map Prod.fst).Nodup) (hv : v ∈ γ.map Prod.fst) (X : ι → G.El) :
    |tilt G β s (fun Y => ∑ f, G.price (hol G (w f) Y)) (fun Y => φ (hol G γ Y)) X|
      ≤ (1 - Real.exp (-(2 * β)
          - s * ((Finset.univ.filter fun f => v ∈ (w f).map Prod.fst).card : ℝ))) * M := by
  have hV : Continuous fun Y : ι → G.El => ∑ f, G.price (hol G (w f) Y) :=
    continuous_finsetSum _ fun f _ => G.continuous_price.comp (continuous_hol G (w f))
  have h := abs_tilt_word_le G hβ hs hV hφ hφ0 hM γ hγ hv (fun Y g g' => potential_osc G w v Y g g') X
  have e : s * (2 * ((Finset.univ.filter fun f => v ∈ (w f).map Prod.fst).card : ℝ)) / 2
      = s * ((Finset.univ.filter fun f => v ∈ (w f).map Prod.fst).card : ℝ) := by ring
  rwa [e] at h

/-! ### On the slice of the submission -/

section slice

open YM.Lattice YM.Slice YangMills.PlaquetteLetter YangMills.KineticSlice

variable {n : Side} (a : Axis)

/-- **The first flip on their slice.** For their transfer weight with separate couplings, `β, s ≥ 0`, every slice
`X` and every temporal gauge field `u`: a word of the next slice whose links are all different, `v` one of them,
and `φ` of Haar mean zero bounded by `M`. The mean of `φ` of its holonomy in the step from `X`, divided by the mass
of the step, is at most `(1 − e^{−2β − s·N}) M`, `N` the number of spatial plaquettes through `v`. -/
theorem abs_weight2_word_le {β s : ℝ} (hβ : 0 ≤ β) (hs : 0 ≤ s) {φ : G.El → ℝ} (hφ : Continuous φ)
    (hφ0 : ∫ g, φ g ∂G.probHaar = 0) {M : ℝ} (hM : ∀ g, |φ g| ≤ M) (γ : List (Tile a n × Bool))
    (hγ : (γ.map Prod.fst).Nodup) {v : Tile a n} (hv : v ∈ γ.map Prod.fst) (X : Leaf G a n)
    (u : Thread G a n) :
    |(∫ Y, weight2 G a s β X Y u * φ (hol G γ Y) ∂(trans n G a))
        / (∫ Y, weight2 G a s β X Y u ∂(trans n G a))|
      ≤ (1 - Real.exp (-(2 * β) - s * ((Finset.univ.filter
          fun f : SmallFace a n => v ∈ (faceWord a f).map Prod.fst).card : ℝ))) * M := by
  have h := abs_tilt_word_le_words G hβ hs (fun f : SmallFace a n => faceWord a f) hφ hφ0 hM γ hγ hv
    (repaint a X u⁻¹)
  have e : (fun Y : Leaf G a n => potential a Y) = fun Y => ∑ f, G.price (hol G (faceWord a f) Y) :=
    funext fun Y => potential_eq G a Y
  rw [weight2_ratio G a hβ s (fun Y => φ (hol G γ Y)) X u, e]
  exact h

/-- **At most `3 · (pairs of directions)` spatial plaquettes pass through a link**, whatever the side of the
torus: the plaquette at `x` in the plane `(b, c)` uses the links at `x`, `x + b` and `x + c`, so `x` is the site of
the link or one step back from it. (The true number is smaller; this bound is enough for a constant that does not
depend on the volume.) -/
lemma faces_through_card_le (v : Tile a n) :
    (Finset.univ.filter fun f : SmallFace a n => v ∈ (faceWord a f).map Prod.fst).card
      ≤ 3 * Fintype.card (Pair a) := by
  classical
  have hsub : (Finset.univ.filter fun f : SmallFace a n => v ∈ (faceWord a f).map Prod.fst)
      ⊆ (Finset.univ : Finset (Pair a)).biUnion fun P =>
          ({(v.1, P), (v.1 - Pi.single P.1.1 1, P), (v.1 - Pi.single P.1.2 1, P)} :
            Finset (SmallFace a n)) := by
    rintro ⟨x, P⟩ hf
    have hf' : v = (x, P.1.1) ∨ v = (forward a x P.1.1, P.1.2) ∨ v = (forward a x P.1.2, P.1.1)
        ∨ v = (x, P.1.2) := by
      simpa [faceWord, plaquetteWord] using hf
    have hx : x = v.1 ∨ x = v.1 - Pi.single P.1.1 1 ∨ x = v.1 - Pi.single P.1.2 1 := by
      rcases hf' with h | h | h | h
      · left; rw [h]
      · right; left; rw [h]; simp [forward]
      · right; right; rw [h]; simp [forward]
      · left; rw [h]
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨P, ?_⟩
    rcases hx with h | h | h
    · left; rw [h]
    · right; left; rw [h]
    · right; right; rw [h]
  calc (Finset.univ.filter fun f : SmallFace a n => v ∈ (faceWord a f).map Prod.fst).card
      ≤ ((Finset.univ : Finset (Pair a)).biUnion fun P =>
          ({(v.1, P), (v.1 - Pi.single P.1.1 1, P), (v.1 - Pi.single P.1.2 1, P)} :
            Finset (SmallFace a n))).card := Finset.card_le_card hsub
    _ ≤ ∑ _P : Pair a, 3 := Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_le_three)
    _ = 3 * Fintype.card (Pair a) := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

/-- **The first flip on their slice, with a constant that does not depend on the volume.** As
`abs_weight2_word_le`, with the number of plaquettes through the link replaced by its bound: the constant is
`1 − e^{−2β − 3·(pairs of directions)·s}` on a torus of every side. -/
theorem abs_weight2_word_le_uniform {β s : ℝ} (hβ : 0 ≤ β) (hs : 0 ≤ s) {φ : G.El → ℝ} (hφ : Continuous φ)
    (hφ0 : ∫ g, φ g ∂G.probHaar = 0) {M : ℝ} (hM : ∀ g, |φ g| ≤ M) (γ : List (Tile a n × Bool))
    (hγ : (γ.map Prod.fst).Nodup) {v : Tile a n} (hv : v ∈ γ.map Prod.fst) (X : Leaf G a n)
    (u : Thread G a n) :
    |(∫ Y, weight2 G a s β X Y u * φ (hol G γ Y) ∂(trans n G a))
        / (∫ Y, weight2 G a s β X Y u ∂(trans n G a))|
      ≤ (1 - Real.exp (-(2 * β) - s * (3 * (Fintype.card (Pair a) : ℝ)))) * M := by
  have h := abs_weight2_word_le G a hβ hs hφ hφ0 hM γ hγ hv X u
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 1)
  have hN : ((Finset.univ.filter fun f : SmallFace a n => v ∈ (faceWord a f).map Prod.fst).card : ℝ)
      ≤ 3 * (Fintype.card (Pair a) : ℝ) := by exact_mod_cast faces_through_card_le a v
  refine h.trans (mul_le_mul_of_nonneg_right ?_ hM0)
  have hexp : Real.exp (-(2 * β) - s * (3 * (Fintype.card (Pair a) : ℝ)))
      ≤ Real.exp (-(2 * β) - s * ((Finset.univ.filter
          fun f : SmallFace a n => v ∈ (faceWord a f).map Prod.fst).card : ℝ)) :=
    Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hN hs])
  linarith

end slice

end YangMills.FirstFlip
