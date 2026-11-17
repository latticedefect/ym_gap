import Mathlib
import YMGap.KineticSlice
import YMGap.ClassHolonomy

/-!
# A word is carried by its holonomy (2026-11-17)

## Where this comes from

`YMGap/ClassHolonomy.lean` proves the inequality of the open statement for observables of a lattice class and one
holonomy, and ends: "no map from that theory's words to observables of the class and its holonomy is given here".
Asked what should carry a word of the Wilson theory to the classes, Tom, 2026-11-17: "Its holonomy".

A word of the Wilson theory on a slice is a function of the holonomy of the gauge field round a closed curve of
links: the trace of that holonomy in a representation, or any other function of it. This file takes the holonomy
itself as the map. For a word `γ` (a list of oriented links, each link used once) and a function `φ` on the group,
the observable of the slice is `φ ∘ hol γ`. The statement is that this map intertwines the kinetic step of the slice
with the one-link kinetic step on the group, one link of the word at a time.

## What is here

On any finite family of links `ι`, with the product `law` of the Haar probability (`YMGap/SliceTensor.lean`):

* `linkStep_shift`, `linkStep_shift_inv`: `∫ w(x⁻¹ g) φ(A g^{±1} B) dg = (K φ)(A x^{±1} B)` for every `φ`: the
  one-link step commutes with multiplication on both sides. `linkStep_conj`, `iterate_conj`: it keeps the functions
  invariant under conjugation.
* `val`, `hol γ X`: the holonomy of the configuration `X` along the word `γ`.
* **`coordStep_hol_mem`**, `coordStep_hol_not_mem`: the kinetic step on one link `v` of the slice acts on
  `φ ∘ hol γ` as `(K φ) ∘ hol γ` if `v` is a link of the word, and as multiplication by `linkZ` if it is not.
* **`prodStep_word`**: so the kinetic step on all the links (in the temporal gauge) is
  `P (φ ∘ hol γ) = linkZ^{#links − |γ|} · (K^{|γ|} φ) ∘ hol γ`: in one time step the holonomy of a word of `|γ|`
  links takes `|γ|` steps of the one-link walk on the group. No hypothesis on `φ` or on the group.
* **`integral_word`**: the holonomy of a non-empty word is Haar distributed, so the map `φ ↦ φ ∘ hol γ` keeps
  integrals and square norms.
* `continuous_iterate`, `integral_iterate`, `iterate_sq_le`: the iterates of the one-link step.
* **`word_sq_le`**: the square norm of every word of mean zero contracts under the normalised kinetic step by
  `((1 − e^{−2β}/linkZ β)²)^{|γ|}`, in every volume: the rate of `ClassHolonomy.holonomyStep_sq_le` within a class,
  once for each link of the word.

On the submission's own kinetic kernel (`KineticSlice.kinR`, the temporal gauge field integrated):

* **`kinR_plaquette_word`**: for a spatial plaquette `f` on a torus of side at least two and every continuous
  function `φ` of the group invariant under conjugation,
  `∫ kin(X, Y) φ(smallLoop Y f) dY = linkZ^{#links − 4} · (K⁴ φ)(smallLoop X f)`.
  `PlaquetteLetter.kin_plaquette` is the case of the trace in the defining representation; this is every function
  of the plaquette's holonomy at once.

## What is not here

* **The spatial coupling.** With the potential of the slice (`heat = D · kin · D`) the function `D · (φ ∘ hol γ)` is
  not a function of the holonomy of `γ` alone, and the intertwining is not exact. Nothing here bounds the correction.
* **The class.** A word lives on a lattice; the half-step of `YMGap/HalfStep.lean` carries a field to a sublattice
  and reads a coarse link as a path of fine links. That the holonomy of a coarse word is the holonomy of the fine
  word made of those paths is not stated here, so the walk on the classes of `ClassHolonomy.holonomyStep` is not
  yet joined to this map.
* Words longer than a plaquette on the submission's kernel (the general statement is on a family of links); words
  that use a link twice.
* Nothing here is a step on `WordLossContraction`, whose words are those of the mixed limit with the spatial
  coupling present.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.WordHolonomy

open MeasureTheory YM Function
open YangMills.LatticeLetter YangMills.KineticDoeblin YangMills.SliceTensor
open scoped BigOperators

variable (G : Gauge)

/-! ### One link: the step commutes with multiplication on both sides -/

/-- `∫ w(x⁻¹ g) φ(A g B) dg = (K φ)(A x B)`, for every `φ`. -/
theorem linkStep_shift (β : ℝ) (φ : G.El → ℝ) (A B x : G.El) :
    ∫ g, linkWeight G β (x⁻¹ * g) * φ (A * g * B) ∂G.probHaar = linkStep G β φ (A * x * B) := by
  have s1 := integral_mul_right_eq_self (μ := G.probHaar)
    (fun g => linkWeight G β ((A * x * B)⁻¹ * (A * g)) * φ (A * g)) B
  have s2 := integral_mul_left_eq_self (μ := G.probHaar)
    (fun y => linkWeight G β ((A * x * B)⁻¹ * y) * φ y) A
  show _ = ∫ y, linkWeight G β ((A * x * B)⁻¹ * y) * φ y ∂G.probHaar
  calc ∫ g, linkWeight G β (x⁻¹ * g) * φ (A * g * B) ∂G.probHaar
      = ∫ g, linkWeight G β ((A * x * B)⁻¹ * (A * (g * B))) * φ (A * (g * B)) ∂G.probHaar :=
        integral_congr_ae (Filter.Eventually.of_forall fun g => by
          show linkWeight G β (x⁻¹ * g) * φ (A * g * B)
            = linkWeight G β ((A * x * B)⁻¹ * (A * (g * B))) * φ (A * (g * B))
          have e1 : (A * x * B)⁻¹ * (A * (g * B)) = B⁻¹ * ((x⁻¹ * g) * B) := by group
          rw [e1, linkWeight_conj', mul_assoc])
    _ = ∫ g, linkWeight G β ((A * x * B)⁻¹ * (A * g)) * φ (A * g) ∂G.probHaar := s1
    _ = ∫ y, linkWeight G β ((A * x * B)⁻¹ * y) * φ y ∂G.probHaar := s2

/-- `∫ w(x⁻¹ g) φ(A g⁻¹ B) dg = (K φ)(A x⁻¹ B)`, for every `φ`. -/
theorem linkStep_shift_inv (β : ℝ) (φ : G.El → ℝ) (A B x : G.El) :
    ∫ g, linkWeight G β (x⁻¹ * g) * φ (A * g⁻¹ * B) ∂G.probHaar = linkStep G β φ (A * x⁻¹ * B) := by
  have s1 := integral_mul_right_eq_self (μ := G.probHaar)
    (fun g => linkWeight G β ((A * x⁻¹ * B)⁻¹ * (A * g)) * φ (A * g)) B
  have s2 := integral_mul_left_eq_self (μ := G.probHaar)
    (fun y => linkWeight G β ((A * x⁻¹ * B)⁻¹ * y) * φ y) A
  have s3 := integral_inv_eq_self
    (fun g => linkWeight G β ((A * x⁻¹ * B)⁻¹ * (A * (g * B))) * φ (A * (g * B))) G.probHaar
  show _ = ∫ y, linkWeight G β ((A * x⁻¹ * B)⁻¹ * y) * φ y ∂G.probHaar
  calc ∫ g, linkWeight G β (x⁻¹ * g) * φ (A * g⁻¹ * B) ∂G.probHaar
      = ∫ g, linkWeight G β ((A * x⁻¹ * B)⁻¹ * (A * (g⁻¹ * B))) * φ (A * (g⁻¹ * B)) ∂G.probHaar :=
        integral_congr_ae (Filter.Eventually.of_forall fun g => by
          show linkWeight G β (x⁻¹ * g) * φ (A * g⁻¹ * B)
            = linkWeight G β ((A * x⁻¹ * B)⁻¹ * (A * (g⁻¹ * B))) * φ (A * (g⁻¹ * B))
          have e1 : (A * x⁻¹ * B)⁻¹ * (A * (g⁻¹ * B)) = B⁻¹ * ((x * g⁻¹) * B) := by group
          rw [e1, linkWeight_conj', KineticSlice.linkWeight_mul_inv, mul_assoc])
    _ = ∫ g, linkWeight G β ((A * x⁻¹ * B)⁻¹ * (A * (g * B))) * φ (A * (g * B)) ∂G.probHaar := s3
    _ = ∫ g, linkWeight G β ((A * x⁻¹ * B)⁻¹ * (A * g)) * φ (A * g) ∂G.probHaar := s1
    _ = ∫ y, linkWeight G β ((A * x⁻¹ * B)⁻¹ * y) * φ y ∂G.probHaar := s2

/-- The one-link step keeps the functions invariant under conjugation. -/
theorem linkStep_conj (β : ℝ) {φ : G.El → ℝ} (hcl : ∀ a y : G.El, φ (a * y * a⁻¹) = φ y) (a x : G.El) :
    linkStep G β φ (a * x * a⁻¹) = linkStep G β φ x := by
  rw [← linkStep_shift G β φ a a⁻¹ x]
  show ∫ g, linkWeight G β (x⁻¹ * g) * φ (a * g * a⁻¹) ∂G.probHaar
    = ∫ y, linkWeight G β (x⁻¹ * y) * φ y ∂G.probHaar
  simp_rw [hcl]

/-- So do its iterates. -/
theorem iterate_conj (β : ℝ) {φ : G.El → ℝ} (hcl : ∀ a y : G.El, φ (a * y * a⁻¹) = φ y) (k : ℕ)
    (a x : G.El) : (linkStep G β)^[k] φ (a * x * a⁻¹) = (linkStep G β)^[k] φ x := by
  induction k generalizing a x with
  | zero => exact hcl a x
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact linkStep_conj G β (fun a y => ih a y) a x

/-! ### The iterates of the one-link step -/

lemma continuous_iterate (β : ℝ) {φ : G.El → ℝ} (hφ : Continuous φ) (k : ℕ) :
    Continuous ((linkStep G β)^[k] φ) := by
  induction k with
  | zero => exact hφ
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ClassHolonomy.continuous_linkStep G β ih

lemma integral_iterate (β : ℝ) {φ : G.El → ℝ} (hφ : Continuous φ) (k : ℕ) :
    ∫ g, (linkStep G β)^[k] φ g ∂G.probHaar = linkZ G β ^ k * ∫ g, φ g ∂G.probHaar := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ClassHolonomy.integral_linkStep G β (continuous_iterate G β hφ k), ih,
      pow_succ]
    ring

/-- `k` steps contract a function of mean zero by `(linkZ − e^{−2β})^{2k}` in square norm. -/
theorem iterate_sq_le {β : ℝ} (hβ : 0 ≤ β) {φ : G.El → ℝ} (hφ : Continuous φ)
    (h0 : ∫ g, φ g ∂G.probHaar = 0) (k : ℕ) :
    ∫ g, ((linkStep G β)^[k] φ g) ^ 2 ∂G.probHaar
      ≤ ((linkZ G β - Real.exp (-(2 * β))) ^ 2) ^ k * ∫ g, φ g ^ 2 ∂G.probHaar := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hm : ∫ g, (linkStep G β)^[k] φ g ∂G.probHaar = 0 := by
      rw [integral_iterate G β hφ k, h0, mul_zero]
    have h := linkStep_sq_le G hβ (continuous_iterate G β hφ k) hm
    calc ∫ g, (linkStep G β ((linkStep G β)^[k] φ) g) ^ 2 ∂G.probHaar
        ≤ (linkZ G β - Real.exp (-(2 * β))) ^ 2 * ∫ g, ((linkStep G β)^[k] φ g) ^ 2 ∂G.probHaar := h
      _ ≤ (linkZ G β - Real.exp (-(2 * β))) ^ 2
            * (((linkZ G β - Real.exp (-(2 * β))) ^ 2) ^ k * ∫ g, φ g ^ 2 ∂G.probHaar) :=
          mul_le_mul_of_nonneg_left ih (sq_nonneg _)
      _ = ((linkZ G β - Real.exp (-(2 * β))) ^ 2) ^ (k + 1) * ∫ g, φ g ^ 2 ∂G.probHaar := by ring

/-! ### The holonomy of a word -/

variable {ι : Type*}

/-- The value of an oriented link in a configuration: the link variable, or its inverse. -/
def val (X : ι → G.El) (p : ι × Bool) : G.El := if p.2 then X p.1 else (X p.1)⁻¹

/-- **The holonomy of a configuration along a word**: the product of the values of its oriented links. -/
def hol (γ : List (ι × Bool)) (X : ι → G.El) : G.El := (γ.map (val G X)).prod

lemma hol_cons (p : ι × Bool) (γ : List (ι × Bool)) (X : ι → G.El) :
    hol G (p :: γ) X = val G X p * hol G γ X := by
  unfold hol
  rw [List.map_cons, List.prod_cons]

lemma hol_append (γ₁ γ₂ : List (ι × Bool)) (X : ι → G.El) :
    hol G (γ₁ ++ γ₂) X = hol G γ₁ X * hol G γ₂ X := by
  unfold hol
  rw [List.map_append, List.prod_append]

lemma continuous_val (p : ι × Bool) : Continuous fun X : ι → G.El => val G X p := by
  obtain ⟨v, s⟩ := p
  cases s
  · show Continuous fun X : ι → G.El => (X v)⁻¹
    exact (continuous_apply v).inv
  · show Continuous fun X : ι → G.El => X v
    exact continuous_apply v

lemma continuous_hol (γ : List (ι × Bool)) : Continuous fun X : ι → G.El => hol G γ X := by
  induction γ with
  | nil =>
    show Continuous fun _ : ι → G.El => (1 : G.El)
    exact continuous_const
  | cons p γ ih =>
    have e : (fun X : ι → G.El => hol G (p :: γ) X) = fun X => val G X p * hol G γ X :=
      funext fun X => hol_cons G p γ X
    rw [e]
    exact (continuous_val G p).mul ih

variable [DecidableEq ι]

lemma val_update_of_ne (X : ι → G.El) {v : ι} (g : G.El) {p : ι × Bool} (hp : p.1 ≠ v) :
    val G (update X v g) p = val G X p := by
  unfold val
  rw [update_of_ne hp]

lemma hol_update_of_ne (γ : List (ι × Bool)) {v : ι} (h : ∀ p ∈ γ, p.1 ≠ v) (X : ι → G.El) (g : G.El) :
    hol G γ (update X v g) = hol G γ X := by
  unfold hol
  rw [List.map_congr_left fun p hp => val_update_of_ne G X g (h p hp)]

/-! ### One link of the slice acting on a function of the holonomy -/

variable [Fintype ι]

omit [Fintype ι] in
/-- **On a link of the word, the kinetic step of the slice is the one-link step on the holonomy.** -/
theorem coordStep_hol_mem (β : ℝ) (φ : G.El → ℝ) (γ₁ γ₂ : List (ι × Bool)) (v : ι) (s : Bool)
    (h1 : ∀ p ∈ γ₁, p.1 ≠ v) (h2 : ∀ p ∈ γ₂, p.1 ≠ v) (X : ι → G.El) :
    coordStep G v β (fun Y => φ (hol G (γ₁ ++ (v, s) :: γ₂) Y)) X
      = linkStep G β φ (hol G (γ₁ ++ (v, s) :: γ₂) X) := by
  cases s
  · have hu : ∀ g, hol G (γ₁ ++ (v, false) :: γ₂) (update X v g) = hol G γ₁ X * g⁻¹ * hol G γ₂ X := by
      intro g
      have hv : val G (update X v g) (v, false) = g⁻¹ := by
        show (update X v g v)⁻¹ = g⁻¹
        rw [update_self]
      rw [hol_append, hol_cons, hol_update_of_ne G γ₁ h1, hol_update_of_ne G γ₂ h2, hv, mul_assoc]
    have hX : hol G (γ₁ ++ (v, false) :: γ₂) X = hol G γ₁ X * (X v)⁻¹ * hol G γ₂ X := by
      have hv : val G X (v, false) = (X v)⁻¹ := rfl
      rw [hol_append, hol_cons, hv, mul_assoc]
    unfold coordStep
    simp_rw [hu]
    rw [hX]
    exact linkStep_shift_inv G β φ _ _ _
  · have hu : ∀ g, hol G (γ₁ ++ (v, true) :: γ₂) (update X v g) = hol G γ₁ X * g * hol G γ₂ X := by
      intro g
      have hv : val G (update X v g) (v, true) = g := by
        show update X v g v = g
        rw [update_self]
      rw [hol_append, hol_cons, hol_update_of_ne G γ₁ h1, hol_update_of_ne G γ₂ h2, hv, mul_assoc]
    have hX : hol G (γ₁ ++ (v, true) :: γ₂) X = hol G γ₁ X * X v * hol G γ₂ X := by
      have hv : val G X (v, true) = X v := rfl
      rw [hol_append, hol_cons, hv, mul_assoc]
    unfold coordStep
    simp_rw [hu]
    rw [hX]
    exact linkStep_shift G β φ _ _ _

/-- Off the word, the kinetic step of a link multiplies by the vacuum weight. -/
theorem coordStep_hol_not_mem (β : ℝ) (φ : G.El → ℝ) (γ : List (ι × Bool)) (v : ι)
    (h : ∀ p ∈ γ, p.1 ≠ v) (X : ι → G.El) :
    coordStep G v β (fun Y => φ (hol G γ Y)) X = linkZ G β * φ (hol G γ X) :=
  coordStep_of_const G v β (h := fun Y => φ (hol G γ Y)) (fun g => by
    show φ (hol G γ (update X v g)) = φ (hol G γ X)
    rw [hol_update_of_ne G γ h])

/-! ### All the links: the kinetic step of the slice on a word -/

/-- The word `φ ∘ hol γ` as a continuous function of the family of links. -/
def wordFn {φ : G.El → ℝ} (hφ : Continuous φ) (γ : List (ι × Bool)) : Fn G ι :=
  Fn.mk G (fun X => φ (hol G γ X)) (hφ.comp (continuous_hol G γ))

theorem list_step_word (β : ℝ) {φ : G.El → ℝ} (hφ : Continuous φ) (γ : List (ι × Bool))
    (hγ : (γ.map Prod.fst).Nodup) (L : List ι) :
    ∃ a b : ℕ, a + b = L.length ∧ b = (L.filter fun v => decide (v ∈ γ.map Prod.fst)).length ∧
      ∀ X, (L.map fun v => step G v β).prod (wordFn G hφ γ) X
        = linkZ G β ^ a * (linkStep G β)^[b] φ (hol G γ X) := by
  induction L with
  | nil =>
    refine ⟨0, 0, rfl, rfl, fun X => ?_⟩
    show (1 : Fn G ι →L[ℝ] Fn G ι) (wordFn G hφ γ) X = linkZ G β ^ 0 * (linkStep G β)^[0] φ (hol G γ X)
    rw [pow_zero, one_mul]
    rfl
  | cons v L ih =>
    obtain ⟨a, b, hab, hb, ih⟩ := ih
    have hfun : (⇑((L.map fun v => step G v β).prod (wordFn G hφ γ)) : (ι → G.El) → ℝ)
        = fun Y => linkZ G β ^ a * (linkStep G β)^[b] φ (hol G γ Y) := funext ih
    have hstep : ∀ X, ((v :: L).map fun v => step G v β).prod (wordFn G hφ γ) X
        = linkZ G β ^ a * coordStep G v β (fun Y => (linkStep G β)^[b] φ (hol G γ Y)) X := by
      intro X
      rw [List.map_cons, List.prod_cons]
      show coordStep G v β (⇑((L.map fun v => step G v β).prod (wordFn G hφ γ))) X = _
      rw [hfun, coordStep_smul]
    by_cases hv : v ∈ γ.map Prod.fst
    · refine ⟨a, b + 1, ?_, ?_, fun X => ?_⟩
      · rw [List.length_cons]
        omega
      · rw [List.filter_cons_of_pos (by simpa using hv), List.length_cons, hb]
      · obtain ⟨⟨w, s⟩, hp, hwv⟩ := List.mem_map.mp hv
        have hwv' : w = v := hwv
        subst hwv'
        obtain ⟨γ₁, γ₂, rfl⟩ := List.append_of_mem hp
        have hnd := hγ
        rw [List.map_append, List.map_cons, List.nodup_middle] at hnd
        have hnot := (List.nodup_cons.mp hnd).1
        have h1 : ∀ r ∈ γ₁, r.1 ≠ w := fun r hr hrw =>
          hnot (List.mem_append_left _ (List.mem_map.mpr ⟨r, hr, hrw⟩))
        have h2 : ∀ r ∈ γ₂, r.1 ≠ w := fun r hr hrw =>
          hnot (List.mem_append_right _ (List.mem_map.mpr ⟨r, hr, hrw⟩))
        rw [hstep X, coordStep_hol_mem G β ((linkStep G β)^[b] φ) γ₁ γ₂ w s h1 h2 X,
          Function.iterate_succ_apply']
    · refine ⟨a + 1, b, ?_, ?_, fun X => ?_⟩
      · rw [List.length_cons]
        omega
      · rw [List.filter_cons_of_neg (by simpa using hv)]
        exact hb
      · have h : ∀ p ∈ γ, p.1 ≠ v := fun p hp hpv => hv (List.mem_map.mpr ⟨p, hp, hpv⟩)
        rw [hstep X, coordStep_hol_not_mem G β ((linkStep G β)^[b] φ) γ v h X, pow_succ]
        ring

/-- **The kinetic step of the slice on a word is the one-link step on its holonomy, once for each link of the
word.** For a word `γ` whose links are different and every continuous `φ` on the group,
`P (φ ∘ hol γ) = linkZ^{#links − |γ|} · (K^{|γ|} φ) ∘ hol γ`. -/
theorem prodStep_word (β : ℝ) {φ : G.El → ℝ} (hφ : Continuous φ) (γ : List (ι × Bool))
    (hγ : (γ.map Prod.fst).Nodup) (X : ι → G.El) :
    prodStep G β (fun Y => φ (hol G γ Y)) X
      = linkZ G β ^ (Fintype.card ι - γ.length) * (linkStep G β)^[γ.length] φ (hol G γ X) := by
  obtain ⟨a, b, hab, hb, h⟩ := list_step_word G β hφ γ hγ (Finset.univ : Finset ι).toList
  have hb' : b = γ.length := by
    rw [hb]
    have hperm : ((Finset.univ : Finset ι).toList.filter fun v => decide (v ∈ γ.map Prod.fst)).Perm
        (γ.map Prod.fst) :=
      List.perm_of_nodup_nodup_toFinset_eq ((Finset.nodup_toList _).filter _) hγ (by ext x; simp)
    rw [hperm.length_eq, List.length_map]
  have ha' : a = Fintype.card ι - γ.length := by
    rw [Finset.length_toList, Finset.card_univ] at hab
    omega
  calc prodStep G β (fun Y => φ (hol G γ Y)) X
      = prodOp G β (wordFn G hφ γ) X := (prodOp_apply G β (wordFn G hφ γ) X).symm
    _ = linkZ G β ^ a * (linkStep G β)^[b] φ (hol G γ X) := h X
    _ = linkZ G β ^ (Fintype.card ι - γ.length) * (linkStep G β)^[γ.length] φ (hol G γ X) := by
        rw [ha', hb']

/-! ### The law of the holonomy -/

/-- **The holonomy of a non-empty word is Haar distributed.** -/
theorem integral_word {ψ : G.El → ℝ} (hψ : Continuous ψ) (p : ι × Bool) (γ : List (ι × Bool))
    (hγ : ((p :: γ).map Prod.fst).Nodup) :
    ∫ X, ψ (hol G (p :: γ) X) ∂(law G ι) = ∫ g, ψ g ∂G.probHaar := by
  obtain ⟨v, s⟩ := p
  rw [List.map_cons, List.nodup_cons] at hγ
  have h2 : ∀ r ∈ γ, r.1 ≠ v := fun r hr hrv => hγ.1 (List.mem_map.mpr ⟨r, hr, hrv⟩)
  have inner : ∀ X : ι → G.El,
      ∫ g, ψ (hol G ((v, s) :: γ) (update X v g)) ∂G.probHaar = ∫ g, ψ g ∂G.probHaar := by
    intro X
    cases s
    · have hu : ∀ g, hol G ((v, false) :: γ) (update X v g) = g⁻¹ * hol G γ X := by
        intro g
        have hv : val G (update X v g) (v, false) = g⁻¹ := by
          show (update X v g v)⁻¹ = g⁻¹
          rw [update_self]
        rw [hol_cons, hol_update_of_ne G γ h2, hv]
      simp_rw [hu]
      have s1 := integral_inv_eq_self (fun g => ψ (g * hol G γ X)) G.probHaar
      have s2 := integral_mul_right_eq_self (μ := G.probHaar) ψ (hol G γ X)
      exact s1.trans s2
    · have hu : ∀ g, hol G ((v, true) :: γ) (update X v g) = g * hol G γ X := by
        intro g
        have hv : val G (update X v g) (v, true) = g := by
          show update X v g v = g
          rw [update_self]
        rw [hol_cons, hol_update_of_ne G γ h2, hv]
      simp_rw [hu]
      exact integral_mul_right_eq_self (μ := G.probHaar) ψ (hol G γ X)
  have hc : ∫ _X : ι → G.El, (∫ g, ψ g ∂G.probHaar) ∂(law G ι) = ∫ g, ψ g ∂G.probHaar := by
    unfold law
    rw [integral_const]
    simp
  calc ∫ X, ψ (hol G ((v, s) :: γ) X) ∂(law G ι)
      = ∫ X, ∫ g, ψ (hol G ((v, s) :: γ) (update X v g)) ∂G.probHaar ∂(law G ι) :=
        integral_resample G v (hψ.comp (continuous_hol G _))
    _ = ∫ _X : ι → G.El, (∫ g, ψ g ∂G.probHaar) ∂(law G ι) :=
        integral_congr_ae (Filter.Eventually.of_forall inner)
    _ = ∫ g, ψ g ∂G.probHaar := hc

/-! ### The word contracts, once for each of its links -/

/-- **The square norm of a word of mean zero contracts under the normalised kinetic step of the slice by
`((1 − e^{−2β}/linkZ β)²)^{|γ|}`**, in every volume. -/
theorem word_sq_le {β : ℝ} (hβ : 0 ≤ β) {φ : G.El → ℝ} (hφ : Continuous φ)
    (h0 : ∫ g, φ g ∂G.probHaar = 0) (p : ι × Bool) (γ : List (ι × Bool))
    (hγ : ((p :: γ).map Prod.fst).Nodup) :
    ∫ X, (prodStep G β (fun Y => φ (hol G (p :: γ) Y)) X / linkZ G β ^ Fintype.card ι) ^ 2 ∂(law G ι)
      ≤ ((1 - Real.exp (-(2 * β)) / linkZ G β) ^ 2) ^ (p :: γ).length
          * ∫ X, φ (hol G (p :: γ) X) ^ 2 ∂(law G ι) := by
  have hZ := linkZ_pos G hβ
  have hlen : (p :: γ).length ≤ Fintype.card ι := by
    have h := List.Nodup.length_le_card hγ
    rwa [List.length_map] at h
  obtain ⟨L, hL⟩ : ∃ L : ℕ, L = (p :: γ).length := ⟨_, rfl⟩
  rw [← hL] at hlen ⊢
  have hpt : ∀ X : ι → G.El,
      (prodStep G β (fun Y => φ (hol G (p :: γ) Y)) X / linkZ G β ^ Fintype.card ι) ^ 2
        = ((linkStep G β)^[L] φ (hol G (p :: γ) X)) ^ 2 / (linkZ G β ^ L) ^ 2 := by
    intro X
    rw [prodStep_word G β hφ (p :: γ) hγ X, ← hL]
    have e : linkZ G β ^ Fintype.card ι = linkZ G β ^ (Fintype.card ι - L) * linkZ G β ^ L := by
      rw [← pow_add, Nat.sub_add_cancel hlen]
    rw [e]
    have h1 : linkZ G β ^ (Fintype.card ι - L) ≠ 0 := (pow_pos hZ _).ne'
    have h2 : linkZ G β ^ L ≠ 0 := (pow_pos hZ _).ne'
    field_simp
  have e1 : ∫ X, (prodStep G β (fun Y => φ (hol G (p :: γ) Y)) X / linkZ G β ^ Fintype.card ι) ^ 2
        ∂(law G ι)
      = (∫ g, ((linkStep G β)^[L] φ g) ^ 2 ∂G.probHaar) / (linkZ G β ^ L) ^ 2 := by
    simp_rw [hpt]
    rw [integral_div]
    congr 1
    exact integral_word G (ψ := fun g => ((linkStep G β)^[L] φ g) ^ 2)
      ((continuous_iterate G β hφ L).pow 2) p γ hγ
  have e2 : ∫ X, φ (hol G (p :: γ) X) ^ 2 ∂(law G ι) = ∫ g, φ g ^ 2 ∂G.probHaar :=
    integral_word G (ψ := fun g => φ g ^ 2) (hφ.pow 2) p γ hγ
  rw [e1, e2, div_le_iff₀ (pow_pos (pow_pos hZ L) 2)]
  have h := iterate_sq_le G hβ hφ h0 L
  have e3 : ((1 - Real.exp (-(2 * β)) / linkZ G β) ^ 2) ^ L * (∫ g, φ g ^ 2 ∂G.probHaar)
        * (linkZ G β ^ L) ^ 2
      = ((linkZ G β - Real.exp (-(2 * β))) ^ 2) ^ L * ∫ g, φ g ^ 2 ∂G.probHaar := by
    have e4 : linkZ G β - Real.exp (-(2 * β)) = (1 - Real.exp (-(2 * β)) / linkZ G β) * linkZ G β := by
      field_simp
    rw [e4]
    generalize (1 - Real.exp (-(2 * β)) / linkZ G β) = ℓ
    ring
  rw [e3]
  exact h

/-! ### On the submission's kinetic kernel: every function of a plaquette's holonomy -/

section slice

open YM.Lattice YM.Slice YangMills.PlaquetteLetter YangMills.KineticSlice

variable {n : Side} (a : Axis)

/-- The four oriented links of the spatial plaquette at `x` in the directions `b`, `c`. -/
def plaquetteWord (x : Row a n) (b c : Flat a) : List (Tile a n × Bool) :=
  [((x, b), true), ((forward a x b, c), true), ((forward a x c, b), false), ((x, c), false)]

/-- **Every function of the holonomy of a spatial plaquette is carried by the kinetic kernel to four steps of the
one-link walk on that holonomy.** On a torus of side at least two, for `φ` continuous and invariant under
conjugation: `∫ kin(X, Y) φ(smallLoop Y f) dY = linkZ^{#links − 4} · (K⁴ φ)(smallLoop X f)`. -/
theorem kinR_plaquette_word (β : ℝ) (hn : 1 < n.val) {φ : G.El → ℝ} (hφ : Continuous φ)
    (hcl : ∀ a y : G.El, φ (a * y * a⁻¹) = φ y) (X : Leaf G a n) (f : SmallFace a n) :
    ∫ Y, kinR G a β X Y * φ (smallLoop a Y f) ∂(trans n G a)
      = linkZ G β ^ (Fintype.card (Tile a n) - 4) * (linkStep G β)^[4] φ (smallLoop a X f) := by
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
  have hnd : ((plaquetteWord a x b c).map Prod.fst).Nodup := by
    simp [plaquetteWord, d12, d13, d14, d23, d24, d34]
  have hhol : ∀ Y : Leaf G a n,
      smallLoop a Y (x, ⟨(b, c), hb⟩) = hol G (plaquetteWord a x b c) Y := by
    intro Y
    show Y (x, b) * Y (forward a x b, c) * (Y (forward a x c, b))⁻¹ * (Y (x, c))⁻¹ = _
    simp [plaquetteWord, hol, val, mul_assoc]
  have hlen : (plaquetteWord a x b c).length = 4 := rfl
  have e1 : ∫ Y, kinR G a β X Y * φ (smallLoop a Y (x, ⟨(b, c), hb⟩)) ∂(trans n G a)
      = ∫ Y, kinR G a β X Y * (wordFn G hφ (plaquetteWord a x b c)) Y ∂(trans n G a) :=
    integral_congr_ae (Filter.Eventually.of_forall fun Y => by
      show kinR G a β X Y * φ (smallLoop a Y (x, ⟨(b, c), hb⟩))
        = kinR G a β X Y * φ (hol G (plaquetteWord a x b c) Y)
      rw [hhol Y])
  have inner : ∀ u : Thread G a n,
      prodOp G β (wordFn G hφ (plaquetteWord a x b c)) (repaint a X u⁻¹)
        = linkZ G β ^ (Fintype.card (Tile a n) - 4)
            * (linkStep G β)^[4] φ (smallLoop a X (x, ⟨(b, c), hb⟩)) := by
    intro u
    have h := prodStep_word G β hφ (plaquetteWord a x b c) hnd (repaint a X u⁻¹)
    rw [hlen, ← hhol (repaint a X u⁻¹), smallLoop_repaint, iterate_conj G β hcl] at h
    rw [prodOp_apply]
    exact h
  rw [e1, integral_kinR_mul G a β (wordFn G hφ (plaquetteWord a x b c)) X]
  simp_rw [inner]
  rw [integral_const]
  simp

end slice

end YangMills.WordHolonomy
