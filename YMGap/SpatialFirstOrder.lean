import Mathlib
import YMGap.WordHalfStep

/-!
# The spatial coupling to first order: only the plaquettes that touch a word act on it (2026-11-17)

Tom, 2026-11-17: "Spatial coupling" (to the question which open piece next).

`YMGap/WordHolonomy.lean` and `YMGap/WordHalfStep.lean` are at zero spatial coupling: only the kinetic step of the
slice acts. The transfer weight of the submission is `e^{−s V(X)/2} · (kinetic weight) · e^{−s V(Y)/2}` with
`V = potential`, the sum over the spatial plaquettes of the price of their holonomy (`YM/Slice/Hamilton.lean`;
`PlaquetteLetter.weight2`). This file takes the first step in `s`.

## What is here

For a finite family `ι` of links, `prodStep` the kinetic step on all the links (`SliceTensor.lean`).

* **Functions of different links step independently.** `Ignores h v`: the function `h` of the slice does not read
  the link `v`. `coordStep_mul_right`, `coordStep_mul_left`, `ignores_coordStep`; **`prodStep_mul`**: if `f` reads
  only the links of a set `S` and `g` only the links outside it, then
  `P (f · g) · linkZ^{#links} = P f · P g`. **`prodStep_two_words`**: two words with no common link, any functions
  of their holonomies; `prodStep_two_words_eq` with the one-link steps written out.
* **The normalised step and its covariance.** `kinStep = P / linkZ^{#links}` (`kinStep_one`, `kinStep_mul`,
  `kinStep_sum`, `abs_kinStep_le`: it is a mean). `kinCov f g = kinStep (f g) − kinStep f · kinStep g`;
  `kinCov_eq_zero` on different links, `kinCov_sum_left`, `abs_kinCov_le`.
* **The potential against a word.** For `V = Σ_p v_p`, each `v_p` reading the links of a set `S p`, and `w`
  reading the links of a set `A`: **`kinCov_potential`**: `kinCov V w = Σ_{p : S p meets A} kinCov (v_p) w`. The
  terms of the potential on links the word does not read drop out. **`abs_kinCov_potential_le`**: its size is at
  most the number of such `p` times `2 · sup|v| · sup|w|`, whatever the number of links.
* **It is the first order in the spatial coupling.** `tilt β s V h X`: the mean of `h` on the next slice, given
  the slice `X`, in the kinetic law tilted by `e^{−s V/2}`. **`hasDerivAt_tilt`**: its derivative in `s` at `s = 0`
  is `−½ · kinCov V h`. **`hasDerivAt_tilt_potential`**, `hasDerivAt_tilt_words`: so for a potential that is a sum
  over plaquettes, the derivative is `−½` times the sum of the covariances with the plaquettes that share a link
  with the word.
* **On a slice of the submission.** `faceWord`, `smallLoop_eq_hol`, `potential_eq`: their potential is a sum of
  words, one for each spatial plaquette. **`weight2_ratio`**: for every temporal gauge field `u`, the transfer
  weight `weight2` integrated against a function of the next slice and divided by its mass is `tilt` at the
  repainted slice. **`hasDerivAt_tilt_slice`**: the derivative at `s = 0`, for their potential, is `−½` times the
  sum over the spatial plaquettes that share a link with what the function reads.
  **`kinR_two_plaquettes`**: under their kinetic kernel `kinR` (the temporal gauge field integrated), two spatial
  plaquettes with no common link are independent, for functions invariant under conjugation.

## What is not here

* **The second order and beyond.** At order `s²` a plaquette that does not touch the word acts through a
  plaquette that does; the sum over such chains is the cluster expansion, and nothing here bounds it. No statement
  at a fixed `s > 0` is proved.
* **The gap.** The derivative is of the one-step mean of a word given the slice. It is not a statement about the
  spectrum of the transfer operator, and the vacuum of the coupled theory is not constructed.
* **The gauge average at `s ≠ 0`.** `weight2_ratio` and `hasDerivAt_tilt_slice` are for a fixed temporal gauge
  field. That the kinetic step of a gauge-invariant function is gauge invariant is proved only for functions of
  plaquettes (`kinR_two_plaquettes`), so the derivative is not restated for `kinR` or for the submission's `heat`.
* The covariances of the touching plaquettes are not computed; only their number and size are bounded.
* Anything on `WordLossContraction`.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.SpatialFirstOrder

open MeasureTheory YM Function
open YangMills.LatticeLetter YangMills.KineticDoeblin YangMills.SliceTensor YangMills.WordHolonomy
open scoped BigOperators

variable (G : Gauge) {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Functions that do not read a link -/

/-- The function `h` of the slice does not read the link `v`. -/
def Ignores (h : (ι → G.El) → ℝ) (v : ι) : Prop := ∀ (X : ι → G.El) (x : G.El), h (update X v x) = h X

omit [Fintype ι] in
/-- A function of the holonomy of a word reads only the links of the word. -/
lemma ignores_word (φ : G.El → ℝ) (γ : List (ι × Bool)) {v : ι} (hv : v ∉ γ.map Prod.fst) :
    Ignores G (fun Y => φ (hol G γ Y)) v := by
  intro X x
  show φ (hol G γ (update X v x)) = φ (hol G γ X)
  rw [hol_update_of_ne G γ (fun p hp hpv => hv (List.mem_map.mpr ⟨p, hp, hpv⟩))]

lemma coordStep_of_ignores (v : ι) (β : ℝ) {h : (ι → G.El) → ℝ} (hv : Ignores G h v) (X : ι → G.El) :
    coordStep G v β h X = linkZ G β * h X :=
  coordStep_of_const G v β (fun g => hv X g)

omit [Fintype ι] in
/-- The step on a link passes a factor that does not read it. -/
lemma coordStep_mul_right (v : ι) (β : ℝ) (f g : (ι → G.El) → ℝ) (hg : Ignores G g v) (X : ι → G.El) :
    coordStep G v β (fun Y => f Y * g Y) X = coordStep G v β f X * g X := by
  unfold coordStep
  rw [← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  show linkWeight G β ((X v)⁻¹ * y) * (f (update X v y) * g (update X v y))
    = linkWeight G β ((X v)⁻¹ * y) * f (update X v y) * g X
  rw [hg X y]
  ring

omit [Fintype ι] in
lemma coordStep_mul_left (v : ι) (β : ℝ) (f g : (ι → G.El) → ℝ) (hf : Ignores G f v) (X : ι → G.El) :
    coordStep G v β (fun Y => f Y * g Y) X = f X * coordStep G v β g X := by
  unfold coordStep
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  show linkWeight G β ((X v)⁻¹ * y) * (f (update X v y) * g (update X v y))
    = f X * (linkWeight G β ((X v)⁻¹ * y) * g (update X v y))
  rw [hf X y]
  ring

/-- A function that does not read a link still does not read it after the step on any link. -/
lemma ignores_coordStep (w v : ι) (β : ℝ) {h : (ι → G.El) → ℝ} (hv : Ignores G h v) :
    Ignores G (coordStep G w β h) v := by
  intro X x
  by_cases hwv : w = v
  · rw [hwv, coordStep_of_ignores G v β hv, coordStep_of_ignores G v β hv, hv X x]
  · unfold coordStep
    rw [update_of_ne hwv]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    show linkWeight G β ((X w)⁻¹ * y) * h (update (update X v x) w y)
      = linkWeight G β ((X w)⁻¹ * y) * h (update X w y)
    rw [update_comm (Ne.symm hwv) x y X, hv (update X w y) x]

/-! ### The kinetic step factorises over functions of different links -/

lemma ignores_list (β : ℝ) (l : List ι) (f : Fn G ι) {v : ι} (hv : Ignores G (⇑f) v) :
    Ignores G (⇑((l.map fun w => step G w β).prod f)) v := by
  induction l with
  | nil => exact hv
  | cons w l ih =>
    intro X x
    have h1 : ∀ Y, ((w :: l).map fun w => step G w β).prod f Y
        = coordStep G w β (⇑((l.map fun w => step G w β).prod f)) Y := fun Y => by
      rw [List.map_cons, List.prod_cons]
      rfl
    rw [h1, h1]
    exact ignores_coordStep G w v β ih X x

/-- The steps over a list of links, on a product of a function that reads only the links of `S` and one that
reads only the links outside `S`. -/
theorem list_step_mul (β : ℝ) (S : Set ι) (l : List ι) (f g : Fn G ι)
    (hf : ∀ v, v ∉ S → Ignores G (⇑f) v) (hg : ∀ v, v ∈ S → Ignores G (⇑g) v) (X : ι → G.El) :
    (l.map fun v => step G v β).prod
          (Fn.mk G (fun Y => f Y * g Y) ((Fn.continuous G f).mul (Fn.continuous G g))) X
        * linkZ G β ^ l.length
      = (l.map fun v => step G v β).prod f X * (l.map fun v => step G v β).prod g X := by
  induction l generalizing X with
  | nil =>
    show f X * g X * linkZ G β ^ 0 = f X * g X
    rw [pow_zero, mul_one]
  | cons v l ih =>
    obtain ⟨P, hP⟩ : ∃ P : Fn G ι →L[ℝ] Fn G ι, P = (l.map fun v => step G v β).prod := ⟨_, rfl⟩
    have hcons : ((v :: l).map fun v => step G v β).prod = step G v β * P := by
      rw [List.map_cons, List.prod_cons, hP]
    rw [hcons, List.length_cons]
    rw [← hP] at ih
    have hF : ∀ u, u ∉ S → Ignores G (⇑(P f)) u := fun u hu => by
      rw [hP]
      exact ignores_list G β l f (hf u hu)
    have hG : ∀ u, u ∈ S → Ignores G (⇑(P g)) u := fun u hu => by
      rw [hP]
      exact ignores_list G β l g (hg u hu)
    obtain ⟨Q, hQ⟩ : ∃ Q : Fn G ι,
        Q = P (Fn.mk G (fun Y => f Y * g Y) ((Fn.continuous G f).mul (Fn.continuous G g))) := ⟨_, rfl⟩
    rw [← hQ] at ih
    have hfun : (fun Y => linkZ G β ^ l.length * Q Y) = fun Y => P f Y * P g Y :=
      funext fun Y => by rw [← ih Y]; ring
    have hA : (step G v β * P)
          (Fn.mk G (fun Y => f Y * g Y) ((Fn.continuous G f).mul (Fn.continuous G g))) X
        = coordStep G v β (⇑Q) X := by
      rw [hQ]
      rfl
    have hB : (step G v β * P) f X = coordStep G v β (⇑(P f)) X := rfl
    have hC : (step G v β * P) g X = coordStep G v β (⇑(P g)) X := rfl
    have h1 : coordStep G v β (⇑Q) X * linkZ G β ^ l.length
        = coordStep G v β (fun Y => P f Y * P g Y) X := by
      rw [← hfun, coordStep_smul, mul_comm]
    rw [pow_succ, ← mul_assoc, hA, hB, hC, h1]
    by_cases hv : v ∈ S
    · rw [coordStep_mul_right G v β (⇑(P f)) (⇑(P g)) (hG v hv) X, coordStep_of_ignores G v β (hG v hv) X]
      ring
    · rw [coordStep_mul_left G v β (⇑(P f)) (⇑(P g)) (hF v hv) X, coordStep_of_ignores G v β (hF v hv) X]
      ring

/-- **The kinetic step of the slice factorises over functions of different links.** If `f` reads only the links
of `S` and `g` only the links outside `S`, then `P (f · g) · linkZ^{#links} = P f · P g`. -/
theorem prodStep_mul (β : ℝ) (S : Set ι) {f g : (ι → G.El) → ℝ} (hfc : Continuous f) (hgc : Continuous g)
    (hf : ∀ v, v ∉ S → Ignores G f v) (hg : ∀ v, v ∈ S → Ignores G g v) (X : ι → G.El) :
    prodStep G β (fun Y => f Y * g Y) X * linkZ G β ^ Fintype.card ι
      = prodStep G β f X * prodStep G β g X := by
  have h := list_step_mul G β S (Finset.univ : Finset ι).toList (Fn.mk G f hfc) (Fn.mk G g hgc) hf hg X
  rw [Finset.length_toList, Finset.card_univ] at h
  have e1 : prodOp G β (Fn.mk G (fun Y => f Y * g Y) (hfc.mul hgc)) X
      = prodStep G β (fun Y => f Y * g Y) X := prodOp_apply G β _ X
  have e2 : prodOp G β (Fn.mk G f hfc) X = prodStep G β f X := prodOp_apply G β _ X
  have e3 : prodOp G β (Fn.mk G g hgc) X = prodStep G β g X := prodOp_apply G β _ X
  rw [← e1, ← e2, ← e3]
  exact h

/-- **Two words with no common link step independently**, for any continuous functions of their holonomies. -/
theorem prodStep_two_words (β : ℝ) {φ ψ : G.El → ℝ} (hφ : Continuous φ) (hψ : Continuous ψ)
    (γ₁ γ₂ : List (ι × Bool)) (hd : ∀ v ∈ γ₁.map Prod.fst, v ∉ γ₂.map Prod.fst) (X : ι → G.El) :
    prodStep G β (fun Y => φ (hol G γ₁ Y) * ψ (hol G γ₂ Y)) X * linkZ G β ^ Fintype.card ι
      = prodStep G β (fun Y => φ (hol G γ₁ Y)) X * prodStep G β (fun Y => ψ (hol G γ₂ Y)) X :=
  prodStep_mul G β {v | v ∈ γ₁.map Prod.fst} (hφ.comp (continuous_hol G γ₁))
    (hψ.comp (continuous_hol G γ₂)) (fun _ hv => ignores_word G φ γ₁ hv)
    (fun v hv => ignores_word G ψ γ₂ (hd v hv)) X

/-- The same with the one-link steps written out, for words that use every link once. -/
theorem prodStep_two_words_eq (β : ℝ) {φ ψ : G.El → ℝ} (hφ : Continuous φ) (hψ : Continuous ψ)
    (γ₁ γ₂ : List (ι × Bool)) (h1 : (γ₁.map Prod.fst).Nodup) (h2 : (γ₂.map Prod.fst).Nodup)
    (hd : ∀ v ∈ γ₁.map Prod.fst, v ∉ γ₂.map Prod.fst) (X : ι → G.El) :
    prodStep G β (fun Y => φ (hol G γ₁ Y) * ψ (hol G γ₂ Y)) X * linkZ G β ^ Fintype.card ι
      = linkZ G β ^ (Fintype.card ι - γ₁.length) * (linkStep G β)^[γ₁.length] φ (hol G γ₁ X)
        * (linkZ G β ^ (Fintype.card ι - γ₂.length) * (linkStep G β)^[γ₂.length] ψ (hol G γ₂ X)) := by
  rw [prodStep_two_words G β hφ hψ γ₁ γ₂ hd X, prodStep_word G β hφ γ₁ h1 X, prodStep_word G β hψ γ₂ h2 X]

/-! ### The normalised step: a mean -/

/-- The kinetic step of the slice divided by its mass: the mean of a function of the next slice, given this
one, at zero spatial coupling. -/
def kinStep (β : ℝ) (h : (ι → G.El) → ℝ) (X : ι → G.El) : ℝ :=
  prodStep G β h X / linkZ G β ^ Fintype.card ι

lemma prodStep_one (β : ℝ) (X : ι → G.El) :
    prodStep G β (fun _ => (1 : ℝ)) X = linkZ G β ^ Fintype.card ι := by
  have h := prodStep_word G β (continuous_const (y := (1 : ℝ))) ([] : List (ι × Bool)) List.nodup_nil X
  simpa using h

lemma kinStep_one {β : ℝ} (hβ : 0 ≤ β) (X : ι → G.El) : kinStep G β (fun _ => (1 : ℝ)) X = 1 := by
  unfold kinStep
  rw [prodStep_one]
  exact div_self (pow_pos (linkZ_pos G hβ) _).ne'

omit [DecidableEq ι] in
lemma continuous_weight (β : ℝ) (X : ι → G.El) :
    Continuous fun Y : ι → G.El => ∏ p, linkWeight G β ((X p)⁻¹ * Y p) :=
  continuous_finsetProd _ fun p _ => (continuous_left G β (X p)).comp (continuous_apply p)

lemma abs_prodStep_le (β : ℝ) {h : (ι → G.El) → ℝ} (hh : Continuous h) {M : ℝ} (hM : ∀ Y, |h Y| ≤ M)
    (X : ι → G.El) : |prodStep G β h X| ≤ M * linkZ G β ^ Fintype.card ι := by
  have hWc := continuous_weight G β X
  have hW0 : ∀ Y : ι → G.El, 0 ≤ ∏ p, linkWeight G β ((X p)⁻¹ * Y p) := fun Y =>
    Finset.prod_nonneg fun p _ => (linkWeight_pos G β _).le
  have e : ∫ Y, ∏ p, linkWeight G β ((X p)⁻¹ * Y p) ∂(law G ι) = linkZ G β ^ Fintype.card ι := by
    rw [← prodStep_one G β X]
    unfold prodStep
    simp
  calc |prodStep G β h X|
      ≤ ∫ Y, |(∏ p, linkWeight G β ((X p)⁻¹ * Y p)) * h Y| ∂(law G ι) := abs_integral_le_integral_abs
    _ ≤ ∫ Y, (∏ p, linkWeight G β ((X p)⁻¹ * Y p)) * M ∂(law G ι) := by
        refine integral_mono (integrable_compact _ (hWc.mul hh).abs)
          (integrable_compact _ (hWc.mul continuous_const)) fun Y => ?_
        show |(∏ p, linkWeight G β ((X p)⁻¹ * Y p)) * h Y| ≤ (∏ p, linkWeight G β ((X p)⁻¹ * Y p)) * M
        rw [abs_mul, abs_of_nonneg (hW0 Y)]
        exact mul_le_mul_of_nonneg_left (hM Y) (hW0 Y)
    _ = M * linkZ G β ^ Fintype.card ι := by rw [integral_mul_const, e, mul_comm]

/-- **The normalised step is a mean**: it does not increase a bound. -/
theorem abs_kinStep_le {β : ℝ} (hβ : 0 ≤ β) {h : (ι → G.El) → ℝ} (hh : Continuous h) {M : ℝ}
    (hM : ∀ Y, |h Y| ≤ M) (X : ι → G.El) : |kinStep G β h X| ≤ M := by
  have hZ := pow_pos (linkZ_pos G hβ) (Fintype.card ι)
  unfold kinStep
  rw [abs_div, abs_of_pos hZ, div_le_iff₀ hZ]
  exact abs_prodStep_le G β hh hM X

/-- **The normalised step factorises over functions of different links.** -/
theorem kinStep_mul {β : ℝ} (hβ : 0 ≤ β) (S : Set ι) {f g : (ι → G.El) → ℝ} (hfc : Continuous f)
    (hgc : Continuous g) (hf : ∀ v, v ∉ S → Ignores G f v) (hg : ∀ v, v ∈ S → Ignores G g v)
    (X : ι → G.El) :
    kinStep G β (fun Y => f Y * g Y) X = kinStep G β f X * kinStep G β g X := by
  have h := prodStep_mul G β S hfc hgc hf hg X
  have hZ := (pow_pos (linkZ_pos G hβ) (Fintype.card ι)).ne'
  unfold kinStep
  rw [div_mul_div_comm, ← h, mul_div_mul_right _ _ hZ]

lemma prodStep_sum {I : Type*} [Fintype I] (β : ℝ) (h : I → (ι → G.El) → ℝ) (hh : ∀ p, Continuous (h p))
    (X : ι → G.El) : prodStep G β (fun Y => ∑ p, h p Y) X = ∑ p, prodStep G β (h p) X := by
  have e := WordHalfStep.prodStep_avg G β 1 h hh X
  simpa using e

lemma kinStep_sum {I : Type*} [Fintype I] (β : ℝ) (h : I → (ι → G.El) → ℝ) (hh : ∀ p, Continuous (h p))
    (X : ι → G.El) : kinStep G β (fun Y => ∑ p, h p Y) X = ∑ p, kinStep G β (h p) X := by
  unfold kinStep
  rw [prodStep_sum G β h hh X, Finset.sum_div]

/-! ### The covariance under the kinetic step -/

/-- The covariance of two functions of the next slice, given this one, at zero spatial coupling. -/
def kinCov (β : ℝ) (f g : (ι → G.El) → ℝ) (X : ι → G.El) : ℝ :=
  kinStep G β (fun Y => f Y * g Y) X - kinStep G β f X * kinStep G β g X

/-- **Functions of different links have covariance zero.** -/
theorem kinCov_eq_zero {β : ℝ} (hβ : 0 ≤ β) (S : Set ι) {f g : (ι → G.El) → ℝ} (hfc : Continuous f)
    (hgc : Continuous g) (hf : ∀ v, v ∉ S → Ignores G f v) (hg : ∀ v, v ∈ S → Ignores G g v)
    (X : ι → G.El) : kinCov G β f g X = 0 := by
  unfold kinCov
  rw [kinStep_mul G hβ S hfc hgc hf hg X, sub_self]

theorem kinCov_sum_left {I : Type*} [Fintype I] (β : ℝ) (v : I → (ι → G.El) → ℝ)
    (hv : ∀ p, Continuous (v p)) {w : (ι → G.El) → ℝ} (hw : Continuous w) (X : ι → G.El) :
    kinCov G β (fun Y => ∑ p, v p Y) w X = ∑ p, kinCov G β (v p) w X := by
  unfold kinCov
  have e : (fun Y => (∑ p, v p Y) * w Y) = fun Y => ∑ p, v p Y * w Y :=
    funext fun Y => Finset.sum_mul _ _ _
  rw [e, kinStep_sum G β (fun p Y => v p Y * w Y) (fun p => (hv p).mul hw) X, kinStep_sum G β v hv X,
    Finset.sum_mul, ← Finset.sum_sub_distrib]

theorem abs_kinCov_le {β : ℝ} (hβ : 0 ≤ β) {f g : (ι → G.El) → ℝ} (hf : Continuous f) (hg : Continuous g)
    {Mf Mg : ℝ} (hMf : ∀ Y, |f Y| ≤ Mf) (hMg : ∀ Y, |g Y| ≤ Mg) (X : ι → G.El) :
    |kinCov G β f g X| ≤ 2 * Mf * Mg := by
  have hMf0 : 0 ≤ Mf := (abs_nonneg _).trans (hMf X)
  have h1 : |kinStep G β (fun Y => f Y * g Y) X| ≤ Mf * Mg :=
    abs_kinStep_le G hβ (hf.mul hg) (fun Y => by
      show |f Y * g Y| ≤ Mf * Mg
      rw [abs_mul]
      exact mul_le_mul (hMf Y) (hMg Y) (abs_nonneg _) hMf0) X
  have h2 : |kinStep G β f X * kinStep G β g X| ≤ Mf * Mg := by
    rw [abs_mul]
    exact mul_le_mul (abs_kinStep_le G hβ hf hMf X) (abs_kinStep_le G hβ hg hMg X) (abs_nonneg _) hMf0
  obtain ⟨a1, a2⟩ := abs_le.mp h1
  obtain ⟨b1, b2⟩ := abs_le.mp h2
  unfold kinCov
  exact abs_le.mpr ⟨by linarith, by linarith⟩

open Classical in
/-- **The covariance of a potential with a function: only the terms that share a link with it.** For
`V = Σ_p v_p`, each `v_p` reading only the links of `S p`, and `w` reading only the links of `A`. -/
theorem kinCov_potential {I : Type*} [Fintype I] {β : ℝ} (hβ : 0 ≤ β) (v : I → (ι → G.El) → ℝ)
    (hv : ∀ p, Continuous (v p)) (S : I → Set ι) (hS : ∀ p u, u ∉ S p → Ignores G (v p) u)
    {w : (ι → G.El) → ℝ} (hw : Continuous w) (A : Set ι) (hA : ∀ u, u ∉ A → Ignores G w u)
    (X : ι → G.El) :
    kinCov G β (fun Y => ∑ p, v p Y) w X
      = ∑ p ∈ Finset.univ.filter (fun p => ¬ Disjoint (S p) A), kinCov G β (v p) w X := by
  rw [kinCov_sum_left G β v hv hw X]
  symm
  refine Finset.sum_filter_of_ne fun p _ hp => ?_
  intro hdis
  exact hp (kinCov_eq_zero G hβ (S p) (hv p) hw (hS p)
    (fun u hu => hA u (Set.disjoint_left.mp hdis hu)) X)

open Classical in
/-- **Its size is bounded by the number of terms that share a link with the function**, whatever the number of
links. -/
theorem abs_kinCov_potential_le {I : Type*} [Fintype I] {β : ℝ} (hβ : 0 ≤ β) (v : I → (ι → G.El) → ℝ)
    (hv : ∀ p, Continuous (v p)) (S : I → Set ι) (hS : ∀ p u, u ∉ S p → Ignores G (v p) u)
    {w : (ι → G.El) → ℝ} (hw : Continuous w) (A : Set ι) (hA : ∀ u, u ∉ A → Ignores G w u)
    {Mv Mw : ℝ} (hMv : ∀ p Y, |v p Y| ≤ Mv) (hMw : ∀ Y, |w Y| ≤ Mw) (X : ι → G.El) :
    |kinCov G β (fun Y => ∑ p, v p Y) w X|
      ≤ ((Finset.univ.filter fun p => ¬ Disjoint (S p) A).card : ℝ) * (2 * Mv * Mw) := by
  rw [kinCov_potential G hβ v hv S hS hw A hA X]
  calc |∑ p ∈ Finset.univ.filter (fun p => ¬ Disjoint (S p) A), kinCov G β (v p) w X|
      ≤ ∑ p ∈ Finset.univ.filter (fun p => ¬ Disjoint (S p) A), |kinCov G β (v p) w X| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ Finset.univ.filter (fun p => ¬ Disjoint (S p) A), 2 * Mv * Mw :=
        Finset.sum_le_sum fun p _ => abs_kinCov_le G hβ (hv p) hw (hMv p) hMw X
    _ = ((Finset.univ.filter fun p => ¬ Disjoint (S p) A).card : ℝ) * (2 * Mv * Mw) := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-! ### The first order in the spatial coupling -/

/-- **The kinetic law tilted by the potential.** The mean of `h` on the next slice, given the slice `X`, when
the kinetic weight is multiplied by `e^{−s V/2}` of the next slice: the transfer weight
`e^{−s V(X)/2} · kinetic · e^{−s V(Y)/2}`, integrated against `h` and divided by its mass. -/
def tilt (β s : ℝ) (V h : (ι → G.El) → ℝ) (X : ι → G.El) : ℝ :=
  kinStep G β (fun Y => Real.exp (-s * V Y / 2) * h Y) X
    / kinStep G β (fun Y => Real.exp (-s * V Y / 2)) X

omit [DecidableEq ι] in
theorem hasDerivAt_prodStep_exp (β : ℝ) {V h : (ι → G.El) → ℝ} (hV : Continuous V) (hh : Continuous h)
    (X : ι → G.El) :
    HasDerivAt (fun s : ℝ => prodStep G β (fun Y => Real.exp (-s * V Y / 2) * h Y) X)
      (-(1 / 2) * prodStep G β (fun Y => V Y * h Y) X) 0 := by
  obtain ⟨W, hW⟩ : ∃ W : (ι → G.El) → ℝ, W = fun Y => ∏ p, linkWeight G β ((X p)⁻¹ * Y p) := ⟨_, rfl⟩
  have hWc : Continuous W := by
    rw [hW]
    exact continuous_weight G β X
  have hFc : ∀ s : ℝ, Continuous fun Y => W Y * (Real.exp (-s * V Y / 2) * h Y) := fun s =>
    hWc.mul ((Real.continuous_exp.comp ((continuous_const.mul hV).div_const 2)).mul hh)
  have hF'c : Continuous fun Y => W Y * (-V Y / 2 * Real.exp (-(0 : ℝ) * V Y / 2) * h Y) :=
    hWc.mul (((hV.neg.div_const 2).mul
      (Real.continuous_exp.comp ((continuous_const.mul hV).div_const 2))).mul hh)
  have hbc : Continuous fun Y => |W Y| * (|V Y| / 2 * Real.exp (|V Y| / 2) * |h Y|) :=
    hWc.abs.mul (((hV.abs.div_const 2).mul (Real.continuous_exp.comp (hV.abs.div_const 2))).mul hh.abs)
  have hbound : ∀ Y, ∀ s ∈ Metric.ball (0 : ℝ) 1,
      ‖W Y * (-V Y / 2 * Real.exp (-s * V Y / 2) * h Y)‖
        ≤ |W Y| * (|V Y| / 2 * Real.exp (|V Y| / 2) * |h Y|) := by
    intro Y s hs
    have hs' : |s| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.mp hs
    have hexp : Real.exp (-s * V Y / 2) ≤ Real.exp (|V Y| / 2) := by
      apply Real.exp_le_exp.mpr
      have h1 : -s * V Y ≤ |s| * |V Y| := by
        calc -s * V Y ≤ |-s * V Y| := le_abs_self _
          _ = |s| * |V Y| := by rw [abs_mul, abs_neg]
      have h2 : |s| * |V Y| ≤ 1 * |V Y| := mul_le_mul_of_nonneg_right hs'.le (abs_nonneg (V Y))
      linarith
    have e2 : |(2 : ℝ)| = 2 := abs_of_pos two_pos
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_div, abs_neg, Real.abs_exp, e2]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp (by positivity)) (abs_nonneg _))
      (abs_nonneg _)
  have hdiff : ∀ Y, ∀ s ∈ Metric.ball (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => W Y * (Real.exp (-s * V Y / 2) * h Y))
        (W Y * (-V Y / 2 * Real.exp (-s * V Y / 2) * h Y)) s := by
    intro Y s _
    have h1 : HasDerivAt (fun s : ℝ => -s * V Y / 2) (-V Y / 2) s := by
      have h0 := (hasDerivAt_id' s).const_mul (-V Y / 2)
      have e : (fun s : ℝ => -s * V Y / 2) = fun s => -V Y / 2 * s := funext fun s => by ring
      rw [e]
      simpa using h0
    have h2 := (h1.exp.mul_const (h Y)).const_mul (W Y)
    exact h2.congr_deriv (by ring)
  have key : HasDerivAt (fun s : ℝ => ∫ Y, W Y * (Real.exp (-s * V Y / 2) * h Y) ∂(law G ι))
      (∫ Y, W Y * (-V Y / 2 * Real.exp (-(0 : ℝ) * V Y / 2) * h Y) ∂(law G ι)) 0 :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := law G ι)
      (F := fun (s : ℝ) (Y : ι → G.El) => W Y * (Real.exp (-s * V Y / 2) * h Y))
      (F' := fun (s : ℝ) (Y : ι → G.El) => W Y * (-V Y / 2 * Real.exp (-s * V Y / 2) * h Y))
      (x₀ := (0 : ℝ)) (bound := fun Y => |W Y| * (|V Y| / 2 * Real.exp (|V Y| / 2) * |h Y|))
      (Metric.ball_mem_nhds (0 : ℝ) one_pos)
      (Filter.Eventually.of_forall fun s => (hFc s).aestronglyMeasurable)
      (integrable_compact _ (hFc 0)) hF'c.aestronglyMeasurable
      (Filter.Eventually.of_forall hbound) (integrable_compact _ hbc)
      (Filter.Eventually.of_forall hdiff)).2
  have e : ∫ Y, W Y * (-V Y / 2 * Real.exp (-(0 : ℝ) * V Y / 2) * h Y) ∂(law G ι)
      = -(1 / 2) * prodStep G β (fun Y => V Y * h Y) X := by
    unfold prodStep
    rw [← integral_const_mul, hW]
    refine integral_congr_ae (Filter.Eventually.of_forall fun Y => ?_)
    show (∏ p, linkWeight G β ((X p)⁻¹ * Y p)) * (-V Y / 2 * Real.exp (-(0 : ℝ) * V Y / 2) * h Y)
      = -(1 / 2) * ((∏ p, linkWeight G β ((X p)⁻¹ * Y p)) * (V Y * h Y))
    rw [neg_zero, zero_mul, zero_div, Real.exp_zero]
    ring
  rw [e, hW] at key
  exact key

omit [DecidableEq ι] in
theorem hasDerivAt_kinStep_exp (β : ℝ) {V h : (ι → G.El) → ℝ} (hV : Continuous V) (hh : Continuous h)
    (X : ι → G.El) :
    HasDerivAt (fun s : ℝ => kinStep G β (fun Y => Real.exp (-s * V Y / 2) * h Y) X)
      (-(1 / 2) * kinStep G β (fun Y => V Y * h Y) X) 0 := by
  have h1 := (hasDerivAt_prodStep_exp G β hV hh X).div_const (linkZ G β ^ Fintype.card ι)
  unfold kinStep
  exact h1.congr_deriv (by ring)

/-- **The first order in the spatial coupling is the covariance with the potential.** The derivative at `s = 0`
of the mean of `h` in the tilted kinetic law is `−½ · kinCov V h`. -/
theorem hasDerivAt_tilt {β : ℝ} (hβ : 0 ≤ β) {V h : (ι → G.El) → ℝ} (hV : Continuous V) (hh : Continuous h)
    (X : ι → G.El) :
    HasDerivAt (fun s : ℝ => tilt G β s V h X) (-(1 / 2) * kinCov G β V h X) 0 := by
  have hN := hasDerivAt_kinStep_exp G β hV hh X
  have hD := hasDerivAt_kinStep_exp G β hV (continuous_const (y := (1 : ℝ))) X
  simp only [mul_one] at hD
  have hN0 : kinStep G β (fun Y => Real.exp (-(0 : ℝ) * V Y / 2) * h Y) X = kinStep G β h X := by
    simp
  have hD0 : kinStep G β (fun Y => Real.exp (-(0 : ℝ) * V Y / 2)) X = 1 := by
    simp [kinStep_one G hβ X]
  have hq := hN.div hD (by
    show kinStep G β (fun Y => Real.exp (-(0 : ℝ) * V Y / 2)) X ≠ 0
    rw [hD0]
    exact one_ne_zero)
  unfold tilt
  refine hq.congr_deriv ?_
  simp only [hN0, hD0]
  unfold kinCov
  ring

open Classical in
/-- **To first order in the spatial coupling, only the terms of the potential that share a link with a function
act on it.** For `V = Σ_p v_p`, each `v_p` reading only the links of `S p`, and `w` reading only the links of `A`:
the derivative at `s = 0` of the mean of `w` in the tilted kinetic law is `−½` times the sum of the covariances
with the `v_p` whose links meet `A`. -/
theorem hasDerivAt_tilt_potential {I : Type*} [Fintype I] {β : ℝ} (hβ : 0 ≤ β) (v : I → (ι → G.El) → ℝ)
    (hv : ∀ p, Continuous (v p)) (S : I → Set ι) (hS : ∀ p u, u ∉ S p → Ignores G (v p) u)
    {w : (ι → G.El) → ℝ} (hw : Continuous w) (A : Set ι) (hA : ∀ u, u ∉ A → Ignores G w u)
    (X : ι → G.El) :
    HasDerivAt (fun s : ℝ => tilt G β s (fun Y => ∑ p, v p Y) w X)
      (-(1 / 2) * ∑ p ∈ Finset.univ.filter (fun p => ¬ Disjoint (S p) A), kinCov G β (v p) w X) 0 := by
  have h := hasDerivAt_tilt G hβ (V := fun Y => ∑ p, v p Y)
    (continuous_finsetSum Finset.univ fun p _ => hv p) hw X
  rw [kinCov_potential G hβ v hv S hS hw A hA X] at h
  exact h

open Classical in
/-- **For words.** The potential a sum of functions of the holonomies of plaquettes `π p`, the function a word
`φ ∘ hol γ`: to first order in the spatial coupling only the plaquettes that share a link with `γ` act on it. -/
theorem hasDerivAt_tilt_words {I : Type*} [Fintype I] {β : ℝ} (hβ : 0 ≤ β) (v : I → G.El → ℝ)
    (hv : ∀ p, Continuous (v p)) (π : I → List (ι × Bool)) {φ : G.El → ℝ} (hφ : Continuous φ)
    (γ : List (ι × Bool)) (X : ι → G.El) :
    HasDerivAt (fun s : ℝ => tilt G β s (fun Y => ∑ p, v p (hol G (π p) Y)) (fun Y => φ (hol G γ Y)) X)
      (-(1 / 2) * ∑ p ∈ Finset.univ.filter
          (fun p => ¬ Disjoint {u | u ∈ (π p).map Prod.fst} {u | u ∈ γ.map Prod.fst}),
        kinCov G β (fun Y => v p (hol G (π p) Y)) (fun Y => φ (hol G γ Y)) X) 0 :=
  hasDerivAt_tilt_potential G hβ (fun p Y => v p (hol G (π p) Y))
    (fun p => (hv p).comp (continuous_hol G (π p))) (fun p => {u | u ∈ (π p).map Prod.fst})
    (fun p _ hu => ignores_word G (v p) (π p) hu) (hφ.comp (continuous_hol G γ))
    {u | u ∈ γ.map Prod.fst} (fun _ hu => ignores_word G φ γ hu) X

/-! ### On a slice of the submission -/

section slice

open YM.Lattice YM.Slice YangMills.PlaquetteLetter YangMills.KineticSlice

variable {n : Side} (a : Axis)

/-- The word of a spatial plaquette of the slice. -/
def faceWord (f : SmallFace a n) : List (Tile a n × Bool) := plaquetteWord a f.1 f.2.1.1 f.2.1.2

lemma faceWord_length (f : SmallFace a n) : (faceWord a f).length = 4 := rfl

/-- The holonomy of a spatial plaquette is the holonomy of its word. -/
lemma smallLoop_eq_hol (Y : Leaf G a n) (f : SmallFace a n) : smallLoop a Y f = hol G (faceWord a f) Y := by
  obtain ⟨x, ⟨b, c⟩, hb⟩ := f
  show Y (x, b) * Y (forward a x b, c) * (Y (forward a x c, b))⁻¹ * (Y (x, c))⁻¹ = _
  simp [faceWord, plaquetteWord, hol, val, mul_assoc]

/-- **The potential of a slice is a sum of words**, one for each spatial plaquette. -/
lemma potential_eq (Y : Leaf G a n) : potential a Y = ∑ f, G.price (hol G (faceWord a f) Y) := by
  unfold potential
  exact Finset.sum_congr rfl fun f _ => by rw [smallLoop_eq_hol]

/-- On a torus of side at least two the four links of a spatial plaquette are different. -/
lemma faceWord_nodup (hn : 1 < n.val) (f : SmallFace a n) : ((faceWord a f).map Prod.fst).Nodup := by
  obtain ⟨x, ⟨b, c⟩, hb⟩ := f
  have hbc : b ≠ c := by
    rintro rfl
    exact lt_irrefl _ hb
  have hfb := forward_ne a hn x b
  have hfc := forward_ne a hn x c
  have d12 : ((x, b) : Tile a n) ≠ (forward a x b, c) := fun h => hbc (Prod.mk.inj h).2
  have d13 : ((x, b) : Tile a n) ≠ (forward a x c, b) := fun h => hfc (Prod.mk.inj h).1.symm
  have d14 : ((x, b) : Tile a n) ≠ (x, c) := fun h => hbc (Prod.mk.inj h).2
  have d23 : ((forward a x b, c) : Tile a n) ≠ (forward a x c, b) := fun h => hbc (Prod.mk.inj h).2.symm
  have d24 : ((forward a x b, c) : Tile a n) ≠ (x, c) := fun h => hfb (Prod.mk.inj h).1
  have d34 : ((forward a x c, b) : Tile a n) ≠ (x, c) := fun h => hbc (Prod.mk.inj h).2
  show ((plaquetteWord a x b c).map Prod.fst).Nodup
  simp [plaquetteWord, d12, d13, d14, d23, d24, d34]

/-- The transfer weight with separate couplings, integrated against a function of the next slice: the potential
weight of this slice times the kinetic step of the potential weight times the function, at the repainted slice. -/
lemma integral_weight2 (β s : ℝ) (w : Leaf G a n → ℝ) (X : Leaf G a n) (u : Thread G a n) :
    ∫ Y, weight2 G a s β X Y u * w Y ∂(trans n G a)
      = Real.exp (-s * potential a X / 2)
        * prodStep G β (fun Y => Real.exp (-s * potential a Y / 2) * w Y) (repaint a X u⁻¹) := by
  have e : ∀ Y : Leaf G a n, weight2 G a s β X Y u * w Y
      = Real.exp (-s * potential a X / 2) * ((∏ p, linkWeight G β ((repaint a X u⁻¹ p)⁻¹ * Y p))
          * (Real.exp (-s * potential a Y / 2) * w Y)) := fun Y => by
    unfold weight2
    rw [exp_transition_repaint]
    ring
  simp_rw [e]
  rw [integral_const_mul]
  rfl

/-- **The transfer weight, divided by its mass, is the tilted kinetic law**, for every temporal gauge field: the
factor `e^{−s V(X)/2}` of this slice cancels. -/
theorem weight2_ratio {β : ℝ} (hβ : 0 ≤ β) (s : ℝ) (w : Leaf G a n → ℝ) (X : Leaf G a n) (u : Thread G a n) :
    (∫ Y, weight2 G a s β X Y u * w Y ∂(trans n G a)) / (∫ Y, weight2 G a s β X Y u ∂(trans n G a))
      = tilt G β s (fun Y => potential a Y) w (repaint a X u⁻¹) := by
  have hZ := (pow_pos (linkZ_pos G hβ) (Fintype.card (Tile a n))).ne'
  have h1 := integral_weight2 G a β s w X u
  have h2 := integral_weight2 G a β s (fun _ => 1) X u
  simp only [mul_one] at h2
  rw [h1, h2, mul_div_mul_left _ _ (Real.exp_pos _).ne']
  unfold tilt kinStep
  rw [div_div_div_cancel_right₀ hZ]

open Classical in
/-- **First order in the spatial coupling on a slice of the submission.** For their potential and a function `w`
of the next slice that reads only the links of `A`: the derivative at `s = 0` of the mean of `w` in the tilted
kinetic law is `−½` times the sum, over the spatial plaquettes that share a link with `A`, of the covariance of
the price of the plaquette with `w`. -/
theorem hasDerivAt_tilt_slice {β : ℝ} (hβ : 0 ≤ β) {w : Leaf G a n → ℝ} (hw : Continuous w)
    (A : Set (Tile a n)) (hA : ∀ u, u ∉ A → Ignores G w u) (X : Leaf G a n) :
    HasDerivAt (fun s : ℝ => tilt G β s (fun Y => potential a Y) w X)
      (-(1 / 2) * ∑ f ∈ Finset.univ.filter
          (fun f : SmallFace a n => ¬ Disjoint {u | u ∈ (faceWord a f).map Prod.fst} A),
        kinCov G β (fun Y => G.price (hol G (faceWord a f) Y)) w X) 0 := by
  have e : (fun Y : Leaf G a n => potential a Y) = fun Y => ∑ f, G.price (hol G (faceWord a f) Y) :=
    funext fun Y => potential_eq G a Y
  rw [e]
  exact hasDerivAt_tilt_potential G hβ (fun f Y => G.price (hol G (faceWord a f) Y))
    (fun f => G.continuous_price.comp (continuous_hol G (faceWord a f)))
    (fun f => {u | u ∈ (faceWord a f).map Prod.fst})
    (fun f _ hu => ignores_word G G.price (faceWord a f) hu) hw A hA X

/-- The kinetic step of a function of a plaquette's holonomy, invariant under conjugation, at a repainted
slice. -/
lemma prodStep_face_repaint (β : ℝ) (hn : 1 < n.val) {φ : G.El → ℝ} (hφ : Continuous φ)
    (hcl : ∀ a y : G.El, φ (a * y * a⁻¹) = φ y) (X : Leaf G a n) (u : Thread G a n) (f : SmallFace a n) :
    prodStep G β (fun Y => φ (hol G (faceWord a f) Y)) (repaint a X u⁻¹)
      = linkZ G β ^ (Fintype.card (Tile a n) - 4) * (linkStep G β)^[4] φ (smallLoop a X f) := by
  have h := prodStep_word G β hφ (faceWord a f) (faceWord_nodup a hn f) (repaint a X u⁻¹)
  rw [faceWord_length, ← smallLoop_eq_hol G a (repaint a X u⁻¹) f, smallLoop_repaint,
    iterate_conj G β hcl] at h
  exact h

/-- **Under the submission's kinetic kernel, two spatial plaquettes with no common link are independent**, for
functions of their holonomies invariant under conjugation: the kernel applied to the product, times its mass, is
the product of the kernel applied to each. -/
theorem kinR_two_plaquettes (β : ℝ) (hn : 1 < n.val) {φ ψ : G.El → ℝ} (hφ : Continuous φ)
    (hψ : Continuous ψ) (hclφ : ∀ a y : G.El, φ (a * y * a⁻¹) = φ y)
    (hclψ : ∀ a y : G.El, ψ (a * y * a⁻¹) = ψ y) (X : Leaf G a n) (f f' : SmallFace a n)
    (hd : ∀ v ∈ (faceWord a f).map Prod.fst, v ∉ (faceWord a f').map Prod.fst) :
    (∫ Y, kinR G a β X Y * (φ (smallLoop a Y f) * ψ (smallLoop a Y f')) ∂(trans n G a))
        * linkZ G β ^ Fintype.card (Tile a n)
      = (∫ Y, kinR G a β X Y * φ (smallLoop a Y f) ∂(trans n G a))
        * (∫ Y, kinR G a β X Y * ψ (smallLoop a Y f') ∂(trans n G a)) := by
  obtain ⟨A, hA⟩ : ∃ A : ℝ,
      A = linkZ G β ^ (Fintype.card (Tile a n) - 4) * (linkStep G β)^[4] φ (smallLoop a X f) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ,
      B = linkZ G β ^ (Fintype.card (Tile a n) - 4) * (linkStep G β)^[4] ψ (smallLoop a X f') := ⟨_, rfl⟩
  rw [kinR_plaquette_word G a β hn hφ hclφ X f, kinR_plaquette_word G a β hn hψ hclψ X f', ← hA, ← hB]
  have hc : Continuous fun Y : Leaf G a n => φ (hol G (faceWord a f) Y) * ψ (hol G (faceWord a f') Y) :=
    (hφ.comp (continuous_hol G _)).mul (hψ.comp (continuous_hol G _))
  have e3 : ∫ Y, kinR G a β X Y * (φ (smallLoop a Y f) * ψ (smallLoop a Y f')) ∂(trans n G a)
      = ∫ Y, kinR G a β X Y * (Fn.mk G _ hc) Y ∂(trans n G a) :=
    integral_congr_ae (Filter.Eventually.of_forall fun Y => by
      show kinR G a β X Y * (φ (smallLoop a Y f) * ψ (smallLoop a Y f'))
        = kinR G a β X Y * (φ (hol G (faceWord a f) Y) * ψ (hol G (faceWord a f') Y))
      rw [smallLoop_eq_hol, smallLoop_eq_hol])
  have inner : ∀ u : Thread G a n,
      prodOp G β (Fn.mk G _ hc) (repaint a X u⁻¹) * linkZ G β ^ Fintype.card (Tile a n) = A * B := by
    intro u
    rw [prodOp_apply]
    have h := prodStep_two_words G β hφ hψ (faceWord a f) (faceWord a f') hd (repaint a X u⁻¹)
    rw [prodStep_face_repaint G a β hn hφ hclφ X u f, prodStep_face_repaint G a β hn hψ hclψ X u f',
      ← hA, ← hB] at h
    exact h
  rw [e3, integral_kinR_mul G a β (Fn.mk G _ hc) X, ← integral_mul_const]
  simp_rw [inner]
  rw [integral_const]
  simp

end slice

end YangMills.SpatialFirstOrder
