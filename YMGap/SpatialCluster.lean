import Mathlib
import YMGap.SpatialFirstOrder

/-!
# The coupling through the half-step at first order, and at all orders through the cluster of a word (2026-11-17)

Tom, 2026-11-17: "try the half step then all orders in s".

`YMGap/SpatialFirstOrder.lean` has the first order in the spatial coupling for one slice: only the plaquettes that
share a link with a word act on it. This file does the two things asked next.

## The half-step at first order

At zero temporal coupling the kinetic law is the Haar product (`kinStep_zero`), and `tilt G 0 s V h` is the mean of
`h` in the law with density proportional to `e^{−s V/2}` against it: a Wilson law on a finite family of links, at
first order in its coupling.

* **`integral_word_mul`**, **`kinCov_zero_word`**: in the Haar law, a word that uses every link once is
  uncorrelated with every function that does not read one of its links. (Integrating that one link makes the
  holonomy Haar distributed, whatever the other links are.)
* **`hasDerivAt_tilt_haar`**: so to first order in the coupling a function `w` is moved only by the plaquettes all
  of whose links `w` reads. In the kinetic law of a slice (`SpatialFirstOrder.lean`) one common link is enough; in
  the Haar law all four are needed.
* **Through the half-step.** `ignores_block`: a function of the half-stepped field reads only the links on the
  paths of the half-step. **`hasDerivAt_tilt_haar_block`**: to first order the half-stepped field is moved only by
  the fine plaquettes all of whose links lie on paths. **`hasDerivAt_tilt_haar_block_word`**, for a coarse word:
  only by the fine plaquettes inside its fine word; **`hasDerivAt_tilt_haar_block_word_zero`**: if there are none,
  the derivative is zero.
* **`no_inner_plaquette_α₃`**: for the half-step by `1 + i + j` on `ℤ⁴`, the fine loop of the coarse plaquette at
  the origin, in each of the six planes, contains no fine plaquette. So a coarse plaquette of that half-step is not
  moved at first order: the coupling of the coarse field begins at a higher order of the fine one.

## All orders

* `prodStep_pos`, `kinStep_pos`: the step of a positive function is positive.
* **`tilt_add_far`**: at every coupling `s`, a part of the potential on links that neither the word nor the rest
  of the potential reads drops out of the mean of the word, exactly.
* **`tilt_cluster`**, **`tilt_cluster_couplings`**: for a potential `Σ_p t_p v_p` with a coupling `t_p` on every
  plaquette, and a set `C` of plaquettes such that no plaquette outside `C` with `t ≠ 0` shares a link with the
  word or with a plaquette of `C`: the mean of the word is the mean for the potential restricted to `C`, at every
  value of the couplings. **`tilt_cluster_congr`**: it does not depend on the couplings outside `C`.

  This is the statement of connected clusters without cumulants. As a function of the couplings `t`, the mean of a
  word depends on `t_q` only if the plaquette `q` is joined to the word by a chain of plaquettes with `t ≠ 0`, each
  sharing a link with the next. So in its expansion in the `t_p` a monomial has a nonzero coefficient only if its
  plaquettes, together with the word, are connected.

## The Haar law at every coupling

* **`tilt_haar_free_link`**: in the Haar law, at every coupling, a plaquette with a link that neither the rest of
  the potential nor the word reads drops out of the mean of the word, exactly. **`tilt_haar_drop`** (peeling): with
  a coupling `t_p` on every plaquette, a plaquette that has a link read by no other plaquette with `t ≠ 0` and not
  by the word can be left out. Applied again and again: the mean of a word depends only on sets of plaquettes in
  which every link is read twice, by two plaquettes or by a plaquette and the word. For a coarse word these are the
  sets of fine plaquettes that close up with its fine loop.

## What is not here

* **The expansion itself.** The power series in the couplings is not written, its coefficients are not bounded,
  and no radius of convergence is proved. `tilt_cluster` is exact but it does not say how fast the dependence on a
  far plaquette decays when every coupling is switched on: on a connected lattice with all `t_p ≠ 0` the cluster
  of a word is everything. A volume-uniform statement at a fixed small coupling is not proved.
* **The order at which a coarse plaquette first moves.** The first order vanishes, and by `tilt_haar_drop` only
  sets of fine plaquettes with no free link can move it. The smallest such set for the loop of `1 + i + j` is not
  found here (found since, `YMGap/SpatialClosedSet.lean`: seven plaquettes in each plane, and the mean of the
  coarse plaquette moves at the seventh order or later); that the first order allowed is not zero is not proved,
  and the coupling of the half-stepped law is not defined.
* **The half-step on a finite lattice.** The measure statements are for a finite family of links with paths;
  `no_inner_plaquette_α₃` is combinatorics on `ℤ⁴` at the origin (other coarse sites by translation, not written);
  the finite torus that would join them is not set up.
* **The kinetic law through the half-step.** At nonzero temporal coupling the first order through the half-step
  is `SpatialFirstOrder.hasDerivAt_tilt_words` applied to the fine word: the fine plaquettes that share a link with
  it. It is not restated here.
* The gap, and anything on `WordLossContraction`.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.SpatialCluster

open MeasureTheory YM Function
open YangMills.LatticeLetter YangMills.KineticDoeblin YangMills.SliceTensor YangMills.WordHolonomy
open YangMills.WordHalfStep YangMills.SpatialFirstOrder
open scoped BigOperators

variable (G : Gauge) {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Zero temporal coupling: the Haar law -/

lemma linkZ_zero : linkZ G 0 = 1 := by
  simp [linkZ, linkWeight]

omit [DecidableEq ι] in
lemma prodStep_zero (h : (ι → G.El) → ℝ) (X : ι → G.El) : prodStep G 0 h X = ∫ Y, h Y ∂(law G ι) := by
  unfold prodStep
  simp [linkWeight]

omit [DecidableEq ι] in
/-- At zero temporal coupling the normalised step is the mean in the Haar product. -/
lemma kinStep_zero (h : (ι → G.El) → ℝ) (X : ι → G.El) : kinStep G 0 h X = ∫ Y, h Y ∂(law G ι) := by
  unfold kinStep
  rw [prodStep_zero, linkZ_zero, one_pow, div_one]

/-- Integrating one link of a word that uses it once makes the holonomy Haar distributed. -/
lemma integral_update_word (φ : G.El → ℝ) (γ₁ γ₂ : List (ι × Bool)) (v : ι) (s : Bool)
    (h1 : ∀ p ∈ γ₁, p.1 ≠ v) (h2 : ∀ p ∈ γ₂, p.1 ≠ v) (X : ι → G.El) :
    ∫ g, φ (hol G (γ₁ ++ (v, s) :: γ₂) (update X v g)) ∂G.probHaar = ∫ g, φ g ∂G.probHaar := by
  have h := coordStep_hol_mem G 0 φ γ₁ γ₂ v s h1 h2 X
  rw [coordStep_zero_apply] at h
  rw [h]
  unfold linkStep
  simp [linkWeight]

/-- **In the Haar law, a word and a function that does not read one of its links are independent.** -/
theorem integral_word_mul {φ : G.El → ℝ} (hφ : Continuous φ) (γ : List (ι × Bool))
    (hγ : (γ.map Prod.fst).Nodup) {Ψ : (ι → G.El) → ℝ} (hΨ : Continuous Ψ) {v : ι}
    (hv : v ∈ γ.map Prod.fst) (hΨv : Ignores G Ψ v) :
    ∫ X, φ (hol G γ X) * Ψ X ∂(law G ι) = (∫ g, φ g ∂G.probHaar) * ∫ X, Ψ X ∂(law G ι) := by
  obtain ⟨⟨w, s⟩, hp, hwv⟩ := List.mem_map.mp hv
  have hwv' : w = v := hwv
  subst hwv'
  obtain ⟨γ₁, γ₂, rfl⟩ := List.append_of_mem hp
  rw [List.map_append, List.map_cons, List.nodup_middle] at hγ
  have hnot := (List.nodup_cons.mp hγ).1
  have h1 : ∀ r ∈ γ₁, r.1 ≠ w := fun r hr hrw =>
    hnot (List.mem_append_left _ (List.mem_map.mpr ⟨r, hr, hrw⟩))
  have h2 : ∀ r ∈ γ₂, r.1 ≠ w := fun r hr hrw =>
    hnot (List.mem_append_right _ (List.mem_map.mpr ⟨r, hr, hrw⟩))
  have hc : Continuous fun X => φ (hol G (γ₁ ++ (w, s) :: γ₂) X) * Ψ X :=
    (hφ.comp (continuous_hol G _)).mul hΨ
  have inner : ∀ X : ι → G.El,
      ∫ g, φ (hol G (γ₁ ++ (w, s) :: γ₂) (update X w g)) * Ψ (update X w g) ∂G.probHaar
        = (∫ g, φ g ∂G.probHaar) * Ψ X := by
    intro X
    simp_rw [hΨv X]
    rw [integral_mul_const, integral_update_word G φ γ₁ γ₂ w s h1 h2 X]
  rw [integral_resample G w hc]
  simp_rw [inner]
  rw [integral_const_mul]

/-- **In the Haar law a word is uncorrelated with every function that does not read one of its links.** -/
theorem kinCov_zero_word {φ : G.El → ℝ} (hφ : Continuous φ) (γ : List (ι × Bool))
    (hγ : (γ.map Prod.fst).Nodup) {Ψ : (ι → G.El) → ℝ} (hΨ : Continuous Ψ) {v : ι}
    (hv : v ∈ γ.map Prod.fst) (hΨv : Ignores G Ψ v) (X : ι → G.El) :
    kinCov G 0 (fun Y => φ (hol G γ Y)) Ψ X = 0 := by
  have hne : γ ≠ [] := by
    rintro rfl
    simp at hv
  unfold kinCov
  rw [kinStep_zero, kinStep_zero, kinStep_zero, integral_word_mul G hφ γ hγ hΨ hv hΨv,
    integral_word_ne G hφ γ hne hγ, sub_self]

/-- **In the Haar law, to first order in the coupling a function is moved only by the plaquettes all of whose
links it reads.** For plaquette words `π p` that use every link once and `w` reading only the links of `A`: the
derivative at `s = 0` of the mean of `w` in the law `e^{−s V/2}` against the Haar product is `−½` times the sum of
the covariances with the plaquettes whose links are all in `A`. -/
theorem hasDerivAt_tilt_haar {I : Type*} [Fintype I] (v : I → G.El → ℝ) (hv : ∀ p, Continuous (v p))
    (π : I → List (ι × Bool)) (hπ : ∀ p, ((π p).map Prod.fst).Nodup) {w : (ι → G.El) → ℝ}
    (hw : Continuous w) (A : Set ι) [DecidablePred fun p => ∀ u ∈ (π p).map Prod.fst, u ∈ A]
    (hA : ∀ u, u ∉ A → Ignores G w u) (X : ι → G.El) :
    HasDerivAt (fun s : ℝ => tilt G 0 s (fun Y => ∑ p, v p (hol G (π p) Y)) w X)
      (-(1 / 2) * ∑ p ∈ Finset.univ.filter (fun p => ∀ u ∈ (π p).map Prod.fst, u ∈ A),
        kinCov G 0 (fun Y => v p (hol G (π p) Y)) w X) 0 := by
  have hc : ∀ p, Continuous fun Y : ι → G.El => v p (hol G (π p) Y) := fun p =>
    (hv p).comp (continuous_hol G (π p))
  have h := hasDerivAt_tilt G (le_refl (0 : ℝ)) (V := fun Y => ∑ p, v p (hol G (π p) Y))
    (continuous_finsetSum Finset.univ fun p _ => hc p) hw X
  rw [kinCov_sum_left G 0 (fun p Y => v p (hol G (π p) Y)) hc hw X] at h
  have e : ∑ p, kinCov G 0 (fun Y => v p (hol G (π p) Y)) w X
      = ∑ p ∈ Finset.univ.filter (fun p => ∀ u ∈ (π p).map Prod.fst, u ∈ A),
          kinCov G 0 (fun Y => v p (hol G (π p) Y)) w X := by
    symm
    refine Finset.sum_filter_of_ne fun p _ hp => ?_
    by_contra hni
    obtain ⟨u, hu'⟩ := not_forall.mp hni
    obtain ⟨hu, huA⟩ := Classical.not_imp.mp hu'
    exact hp (kinCov_zero_word G (hv p) (π p) (hπ p) hw hu (hA u huA) X)
  rw [e] at h
  exact h

/-! ### Through the half-step -/

section block

variable {κ : Type*}

omit [Fintype ι] in
/-- A function of the half-stepped field reads only the links on the paths of the half-step. -/
lemma ignores_block (paths : κ → List (ι × Bool)) (Φ : (κ → G.El) → ℝ) {u : ι}
    (hu : ∀ c, u ∉ (paths c).map Prod.fst) : Ignores G (fun Y => Φ (block G paths Y)) u := by
  intro X x
  show Φ (block G paths (update X u x)) = Φ (block G paths X)
  have e : block G paths (update X u x) = block G paths X := funext fun c =>
    hol_update_of_ne G (paths c) (fun p hp hpu => hu c (List.mem_map.mpr ⟨p, hp, hpu⟩)) X x
  rw [e]

open Classical in
/-- **In the Haar law, to first order in the coupling the half-stepped field is moved only by the fine plaquettes
all of whose links lie on the paths of the half-step.** -/
theorem hasDerivAt_tilt_haar_block {I : Type*} [Fintype I] (v : I → G.El → ℝ) (hv : ∀ p, Continuous (v p))
    (π : I → List (ι × Bool)) (hπ : ∀ p, ((π p).map Prod.fst).Nodup) (paths : κ → List (ι × Bool))
    {Φ : (κ → G.El) → ℝ} (hΦ : Continuous Φ) (X : ι → G.El) :
    HasDerivAt (fun s : ℝ => tilt G 0 s (fun Y => ∑ p, v p (hol G (π p) Y))
        (fun Y => Φ (block G paths Y)) X)
      (-(1 / 2) * ∑ p ∈ Finset.univ.filter
          (fun p => ∀ u ∈ (π p).map Prod.fst, u ∈ {u | ∃ c, u ∈ (paths c).map Prod.fst}),
        kinCov G 0 (fun Y => v p (hol G (π p) Y)) (fun Y => Φ (block G paths Y)) X) 0 :=
  hasDerivAt_tilt_haar G v hv π hπ (hΦ.comp (continuous_pi fun c => continuous_hol G (paths c)))
    {u | ∃ c, u ∈ (paths c).map Prod.fst}
    (fun _ hu => ignores_block G paths Φ (fun c hc => hu ⟨c, hc⟩)) X

open Classical in
/-- **For a coarse word: only the fine plaquettes inside its fine word.** -/
theorem hasDerivAt_tilt_haar_block_word {I : Type*} [Fintype I] (v : I → G.El → ℝ)
    (hv : ∀ p, Continuous (v p)) (π : I → List (ι × Bool)) (hπ : ∀ p, ((π p).map Prod.fst).Nodup)
    (paths : κ → List (ι × Bool)) {ψ : G.El → ℝ} (hψ : Continuous ψ) (γ : List (κ × Bool))
    (X : ι → G.El) :
    HasDerivAt (fun s : ℝ => tilt G 0 s (fun Y => ∑ p, v p (hol G (π p) Y))
        (fun Y => ψ (hol G γ (block G paths Y))) X)
      (-(1 / 2) * ∑ p ∈ Finset.univ.filter
          (fun p => ∀ u ∈ (π p).map Prod.fst, u ∈ {u | u ∈ (fineWord paths γ).map Prod.fst}),
        kinCov G 0 (fun Y => v p (hol G (π p) Y)) (fun Y => ψ (hol G γ (block G paths Y))) X) 0 := by
  have e : (fun Y : ι → G.El => ψ (hol G γ (block G paths Y)))
      = fun Y => ψ (hol G (fineWord paths γ) Y) :=
    funext fun Y => congrArg ψ (hol_block G paths γ Y)
  rw [e]
  exact hasDerivAt_tilt_haar G v hv π hπ (hψ.comp (continuous_hol G (fineWord paths γ)))
    {u | u ∈ (fineWord paths γ).map Prod.fst} (fun _ hu => ignores_word G ψ (fineWord paths γ) hu) X

/-- **If no fine plaquette lies inside the fine word of a coarse word, the coarse word is not moved at first
order.** -/
theorem hasDerivAt_tilt_haar_block_word_zero {I : Type*} [Fintype I] (v : I → G.El → ℝ)
    (hv : ∀ p, Continuous (v p)) (π : I → List (ι × Bool)) (hπ : ∀ p, ((π p).map Prod.fst).Nodup)
    (paths : κ → List (ι × Bool)) {ψ : G.El → ℝ} (hψ : Continuous ψ) (γ : List (κ × Bool))
    (hout : ∀ p, ∃ u ∈ (π p).map Prod.fst, u ∉ (fineWord paths γ).map Prod.fst) (X : ι → G.El) :
    HasDerivAt (fun s : ℝ => tilt G 0 s (fun Y => ∑ p, v p (hol G (π p) Y))
        (fun Y => ψ (hol G γ (block G paths Y))) X) 0 0 := by
  refine (hasDerivAt_tilt_haar_block_word G v hv π hπ paths hψ γ X).congr_deriv ?_
  rw [Finset.sum_eq_zero, mul_zero]
  intro p hp
  obtain ⟨u, hu, hnot⟩ := hout p
  exact absurd ((Finset.mem_filter.mp hp).2 u hu) hnot

end block

/-! ### The half-step by `1 + i + j`: no fine plaquette inside a coarse plaquette -/

section lattice

open YangMills.HalfBlock

set_option maxRecDepth 100000 in
lemma no_inner_plaquette_α₃_aux : ∀ μ ν : Fin 4, μ ≠ ν →
    ∀ l ∈ (fineWord (quatWord α₃) (WordHalfStep.plaquette 0 μ ν)).map Prod.fst, ∀ μ' ν' : Fin 4, μ' ≠ ν' →
      ∃ u ∈ (WordHalfStep.plaquette l.1 μ' ν').map Prod.fst,
        u ∉ (fineWord (quatWord α₃) (WordHalfStep.plaquette 0 μ ν)).map Prod.fst := by
  decide +kernel

/-- **For the half-step by `1 + i + j`, the fine loop of the coarse plaquette at the origin contains no fine
plaquette**, in each of the six planes: every fine plaquette has a link that is not on the loop. -/
theorem no_inner_plaquette_α₃ (μ ν : Fin 4) (h : μ ≠ ν) (z : Q4) (μ' ν' : Fin 4) (h' : μ' ≠ ν') :
    ∃ u ∈ (WordHalfStep.plaquette z μ' ν').map Prod.fst,
      u ∉ (fineWord (quatWord α₃) (WordHalfStep.plaquette 0 μ ν)).map Prod.fst := by
  by_cases hz : (z, μ') ∈ (fineWord (quatWord α₃) (WordHalfStep.plaquette 0 μ ν)).map Prod.fst
  · exact no_inner_plaquette_α₃_aux μ ν h (z, μ') hz μ' ν' h'
  · exact ⟨(z, μ'), by simp [WordHalfStep.plaquette], hz⟩

end lattice

/-! ### All orders: the cluster of a word -/

omit [DecidableEq ι] in
/-- The kinetic step of a positive function is positive. -/
lemma prodStep_pos (β : ℝ) {g : (ι → G.El) → ℝ} (hg : Continuous g) (hpos : ∀ Y, 0 < g Y) (X : ι → G.El) :
    0 < prodStep G β g X := by
  have hWc := continuous_weight G β X
  have hF : ∀ Y : ι → G.El, 0 < (∏ p, linkWeight G β ((X p)⁻¹ * Y p)) * g Y := fun Y =>
    mul_pos (Finset.prod_pos fun p _ => linkWeight_pos G β _) (hpos Y)
  have hs : Function.support (fun Y : ι → G.El => (∏ p, linkWeight G β ((X p)⁻¹ * Y p)) * g Y)
      = Set.univ := Set.eq_univ_of_forall fun Y => (hF Y).ne'
  unfold prodStep
  rw [integral_pos_iff_support_of_nonneg (fun Y => (hF Y).le) (integrable_compact _ (hWc.mul hg)), hs,
    measure_univ]
  exact one_pos

omit [DecidableEq ι] in
lemma kinStep_pos {β : ℝ} (hβ : 0 ≤ β) {g : (ι → G.El) → ℝ} (hg : Continuous g) (hpos : ∀ Y, 0 < g Y)
    (X : ι → G.El) : 0 < kinStep G β g X :=
  div_pos (prodStep_pos G β hg hpos X) (pow_pos (linkZ_pos G hβ) _)

omit [Fintype ι] in
lemma ignores_sum {I : Type*} (T : Finset I) (v : I → (ι → G.El) → ℝ) {u : ι}
    (h : ∀ p ∈ T, Ignores G (v p) u) : Ignores G (fun Y => ∑ p ∈ T, v p Y) u :=
  fun X x => Finset.sum_congr rfl fun p hp => h p hp X x

/-- **At every coupling, a part of the potential on links that neither the word nor the rest of the potential
reads drops out of the mean of the word.** `Vc` and `w` read only the links of `B`; `Vd` reads none of them. -/
theorem tilt_add_far {β : ℝ} (hβ : 0 ≤ β) (s : ℝ) (B : Set ι) {Vc Vd w : (ι → G.El) → ℝ}
    (hVc : Continuous Vc) (hVd : Continuous Vd) (hw : Continuous w)
    (hc : ∀ u, u ∉ B → Ignores G Vc u) (hwB : ∀ u, u ∉ B → Ignores G w u)
    (hd : ∀ u, u ∈ B → Ignores G Vd u) (X : ι → G.El) :
    tilt G β s (fun Y => Vc Y + Vd Y) w X = tilt G β s Vc w X := by
  have he : ∀ Y, Real.exp (-s * (Vc Y + Vd Y) / 2)
      = Real.exp (-s * Vc Y / 2) * Real.exp (-s * Vd Y / 2) := fun Y => by
    rw [← Real.exp_add]
    congr 1
    ring
  have hEc : Continuous fun Y => Real.exp (-s * Vc Y / 2) :=
    Real.continuous_exp.comp ((continuous_const.mul hVc).div_const 2)
  have hEd : Continuous fun Y => Real.exp (-s * Vd Y / 2) :=
    Real.continuous_exp.comp ((continuous_const.mul hVd).div_const 2)
  have iEc : ∀ u, u ∉ B → Ignores G (fun Y => Real.exp (-s * Vc Y / 2)) u := fun u hu X x => by
    show Real.exp (-s * Vc (update X u x) / 2) = Real.exp (-s * Vc X / 2)
    rw [hc u hu X x]
  have iEd : ∀ u, u ∈ B → Ignores G (fun Y => Real.exp (-s * Vd Y / 2)) u := fun u hu X x => by
    show Real.exp (-s * Vd (update X u x) / 2) = Real.exp (-s * Vd X / 2)
    rw [hd u hu X x]
  have iEcw : ∀ u, u ∉ B → Ignores G (fun Y => Real.exp (-s * Vc Y / 2) * w Y) u := fun u hu X x => by
    show Real.exp (-s * Vc (update X u x) / 2) * w (update X u x) = Real.exp (-s * Vc X / 2) * w X
    rw [hc u hu X x, hwB u hu X x]
  have eN : kinStep G β (fun Y => Real.exp (-s * (Vc Y + Vd Y) / 2) * w Y) X
      = kinStep G β (fun Y => Real.exp (-s * Vc Y / 2) * w Y) X
        * kinStep G β (fun Y => Real.exp (-s * Vd Y / 2)) X := by
    have e : (fun Y => Real.exp (-s * (Vc Y + Vd Y) / 2) * w Y)
        = fun Y => (Real.exp (-s * Vc Y / 2) * w Y) * Real.exp (-s * Vd Y / 2) :=
      funext fun Y => by rw [he Y]; ring
    rw [e]
    exact kinStep_mul G hβ B (hEc.mul hw) hEd iEcw iEd X
  have eD : kinStep G β (fun Y => Real.exp (-s * (Vc Y + Vd Y) / 2)) X
      = kinStep G β (fun Y => Real.exp (-s * Vc Y / 2)) X
        * kinStep G β (fun Y => Real.exp (-s * Vd Y / 2)) X := by
    have e : (fun Y => Real.exp (-s * (Vc Y + Vd Y) / 2))
        = fun Y => Real.exp (-s * Vc Y / 2) * Real.exp (-s * Vd Y / 2) := funext he
    rw [e]
    exact kinStep_mul G hβ B hEc hEd iEc iEd X
  have hpos : kinStep G β (fun Y => Real.exp (-s * Vd Y / 2)) X ≠ 0 :=
    (kinStep_pos G hβ hEd (fun Y => Real.exp_pos _) X).ne'
  unfold tilt
  rw [eN, eD, mul_div_mul_right _ _ hpos]

open Classical in
/-- **At every coupling the mean of a word depends only on a closed set of terms of the potential.** `C` is a set
of terms and `B` a set of links such that the terms of `C` and the word read only the links of `B`, and the other
terms read none of them. -/
theorem tilt_cluster {I : Type*} [Fintype I] {β : ℝ} (hβ : 0 ≤ β) (s : ℝ) (v : I → (ι → G.El) → ℝ)
    (hv : ∀ p, Continuous (v p)) (C : Finset I) (B : Set ι)
    (hC : ∀ p ∈ C, ∀ u, u ∉ B → Ignores G (v p) u) (hfar : ∀ p, p ∉ C → ∀ u, u ∈ B → Ignores G (v p) u)
    {w : (ι → G.El) → ℝ} (hw : Continuous w) (hwB : ∀ u, u ∉ B → Ignores G w u) (X : ι → G.El) :
    tilt G β s (fun Y => ∑ p, v p Y) w X = tilt G β s (fun Y => ∑ p ∈ C, v p Y) w X := by
  have e : (fun Y => ∑ p, v p Y) = fun Y => (∑ p ∈ C, v p Y) + ∑ p ∈ Cᶜ, v p Y :=
    funext fun Y => (Finset.sum_add_sum_compl C fun p => v p Y).symm
  rw [e]
  exact tilt_add_far G hβ s B (continuous_finsetSum C fun p _ => hv p)
    (continuous_finsetSum Cᶜ fun p _ => hv p) hw
    (fun u hu => ignores_sum G C v fun p hp => hC p hp u hu) hwB
    (fun u hu => ignores_sum G Cᶜ v fun p hp => hfar p (Finset.mem_compl.mp hp) u hu) X

open Classical in
/-- **The mean of a word depends only on the couplings of its cluster, at every value of the couplings.** The
potential is `Σ_p t_p v_p`, each `v_p` reading only the links of `S p`, the word reading only the links of `A`.
`C` is a set of plaquettes such that no plaquette outside `C` with `t ≠ 0` shares a link with the word or with a
plaquette of `C`. -/
theorem tilt_cluster_couplings {I : Type*} [Fintype I] {β : ℝ} (hβ : 0 ≤ β) (s : ℝ) (t : I → ℝ)
    (v : I → (ι → G.El) → ℝ) (hv : ∀ p, Continuous (v p)) (S : I → Set ι)
    (hS : ∀ p u, u ∉ S p → Ignores G (v p) u) {w : (ι → G.El) → ℝ} (hw : Continuous w) (A : Set ι)
    (hA : ∀ u, u ∉ A → Ignores G w u) (C : Finset I)
    (hsep : ∀ q, q ∉ C → t q ≠ 0 → Disjoint (S q) A ∧ ∀ p ∈ C, Disjoint (S q) (S p)) (X : ι → G.El) :
    tilt G β s (fun Y => ∑ p, t p * v p Y) w X = tilt G β s (fun Y => ∑ p ∈ C, t p * v p Y) w X := by
  refine tilt_cluster G hβ s (fun p Y => t p * v p Y) (fun p => continuous_const.mul (hv p)) C
    (A ∪ ⋃ p ∈ C, S p) ?_ ?_ hw (fun u hu => hA u fun huA => hu (Or.inl huA)) X
  · intro p hp u hu X x
    show t p * v p (update X u x) = t p * v p X
    have huS : u ∉ S p := fun h => hu (Or.inr (Set.mem_biUnion hp h))
    rw [hS p u huS X x]
  · intro q hq u hu X x
    show t q * v q (update X u x) = t q * v q X
    by_cases ht : t q = 0
    · rw [ht, zero_mul, zero_mul]
    · obtain ⟨h1, h2⟩ := hsep q hq ht
      have huS : u ∉ S q := by
        intro huq
        rcases hu with huA | huC
        · exact Set.disjoint_left.mp h1 huq huA
        · obtain ⟨p, hp, hup⟩ := Set.mem_iUnion₂.mp huC
          exact Set.disjoint_left.mp (h2 p hp) huq hup
      rw [hS q u huS X x]

open Classical in
/-- **The mean of a word does not depend on the couplings outside its cluster.** Two families of couplings that
agree on `C`, with `C` closed for both. -/
theorem tilt_cluster_congr {I : Type*} [Fintype I] {β : ℝ} (hβ : 0 ≤ β) (s : ℝ) (t t' : I → ℝ)
    (v : I → (ι → G.El) → ℝ) (hv : ∀ p, Continuous (v p)) (S : I → Set ι)
    (hS : ∀ p u, u ∉ S p → Ignores G (v p) u) {w : (ι → G.El) → ℝ} (hw : Continuous w) (A : Set ι)
    (hA : ∀ u, u ∉ A → Ignores G w u) (C : Finset I) (htt : ∀ p ∈ C, t p = t' p)
    (hsep : ∀ q, q ∉ C → t q ≠ 0 → Disjoint (S q) A ∧ ∀ p ∈ C, Disjoint (S q) (S p))
    (hsep' : ∀ q, q ∉ C → t' q ≠ 0 → Disjoint (S q) A ∧ ∀ p ∈ C, Disjoint (S q) (S p)) (X : ι → G.El) :
    tilt G β s (fun Y => ∑ p, t p * v p Y) w X = tilt G β s (fun Y => ∑ p, t' p * v p Y) w X := by
  rw [tilt_cluster_couplings G hβ s t v hv S hS hw A hA C hsep X,
    tilt_cluster_couplings G hβ s t' v hv S hS hw A hA C hsep' X]
  have e : (fun Y => ∑ p ∈ C, t p * v p Y) = fun Y => ∑ p ∈ C, t' p * v p Y :=
    funext fun Y => Finset.sum_congr rfl fun p hp => by rw [htt p hp]
  rw [e]

/-! ### The Haar law at every coupling: a plaquette with a free link drops out -/

/-- **In the Haar law, at every coupling, a plaquette with a link that neither the rest of the potential nor
the word reads drops out of the mean of the word.** Integrating that link makes its holonomy Haar distributed, so
its weight is a constant factor of the numerator and of the denominator. -/
theorem tilt_haar_free_link (s : ℝ) {v : G.El → ℝ} (hv : Continuous v) (π : List (ι × Bool))
    (hπ : (π.map Prod.fst).Nodup) {u : ι} (hu : u ∈ π.map Prod.fst) {V' w : (ι → G.El) → ℝ}
    (hV' : Continuous V') (hw : Continuous w) (hV'u : Ignores G V' u) (hwu : Ignores G w u)
    (X : ι → G.El) :
    tilt G 0 s (fun Y => v (hol G π Y) + V' Y) w X = tilt G 0 s V' w X := by
  obtain ⟨φ, hφdef⟩ : ∃ φ : G.El → ℝ, φ = fun g => Real.exp (-s * v g / 2) := ⟨_, rfl⟩
  have hφ : Continuous φ := by
    rw [hφdef]
    exact Real.continuous_exp.comp ((continuous_const.mul hv).div_const 2)
  have hφpos : 0 < ∫ g, φ g ∂G.probHaar := by
    have hpos : ∀ g, 0 < φ g := fun g => by
      rw [hφdef]
      exact Real.exp_pos _
    have hs : Function.support φ = Set.univ := Set.eq_univ_of_forall fun g => (hpos g).ne'
    rw [integral_pos_iff_support_of_nonneg (fun g => (hpos g).le) (integrable_of_continuous G hφ), hs,
      measure_univ]
    exact one_pos
  have he : ∀ Y, Real.exp (-s * (v (hol G π Y) + V' Y) / 2)
      = φ (hol G π Y) * Real.exp (-s * V' Y / 2) := fun Y => by
    rw [hφdef, ← Real.exp_add]
    congr 1
    ring
  have hE : Continuous fun Y => Real.exp (-s * V' Y / 2) :=
    Real.continuous_exp.comp ((continuous_const.mul hV').div_const 2)
  have iE : Ignores G (fun Y => Real.exp (-s * V' Y / 2)) u := fun X x => by
    show Real.exp (-s * V' (update X u x) / 2) = Real.exp (-s * V' X / 2)
    rw [hV'u X x]
  have iEw : Ignores G (fun Y => Real.exp (-s * V' Y / 2) * w Y) u := fun X x => by
    show Real.exp (-s * V' (update X u x) / 2) * w (update X u x) = Real.exp (-s * V' X / 2) * w X
    rw [hV'u X x, hwu X x]
  have eN : kinStep G 0 (fun Y => Real.exp (-s * (v (hol G π Y) + V' Y) / 2) * w Y) X
      = (∫ g, φ g ∂G.probHaar) * kinStep G 0 (fun Y => Real.exp (-s * V' Y / 2) * w Y) X := by
    have e : (fun Y => Real.exp (-s * (v (hol G π Y) + V' Y) / 2) * w Y)
        = fun Y => φ (hol G π Y) * (Real.exp (-s * V' Y / 2) * w Y) :=
      funext fun Y => by rw [he Y, mul_assoc]
    rw [e, kinStep_zero, kinStep_zero]
    exact integral_word_mul G hφ π hπ (hE.mul hw) hu iEw
  have eD : kinStep G 0 (fun Y => Real.exp (-s * (v (hol G π Y) + V' Y) / 2)) X
      = (∫ g, φ g ∂G.probHaar) * kinStep G 0 (fun Y => Real.exp (-s * V' Y / 2)) X := by
    have e : (fun Y => Real.exp (-s * (v (hol G π Y) + V' Y) / 2))
        = fun Y => φ (hol G π Y) * Real.exp (-s * V' Y / 2) := funext he
    rw [e, kinStep_zero, kinStep_zero]
    exact integral_word_mul G hφ π hπ hE hu iE
  unfold tilt
  rw [eN, eD, mul_div_mul_left _ _ hφpos.ne']

/-- **Peeling.** With a coupling `t_p` on every plaquette: a plaquette `q` with a link read by no other plaquette
with `t ≠ 0` and not by the word can be left out, at every value of the couplings. -/
theorem tilt_haar_drop {I : Type*} [Fintype I] [DecidableEq I] (s : ℝ) (t : I → ℝ) (v : I → G.El → ℝ)
    (hv : ∀ p, Continuous (v p)) (π : I → List (ι × Bool)) (hπ : ∀ p, ((π p).map Prod.fst).Nodup)
    {w : (ι → G.El) → ℝ} (hw : Continuous w) (q : I) {u : ι} (hu : u ∈ (π q).map Prod.fst)
    (hfree : ∀ p, p ≠ q → t p ≠ 0 → u ∉ (π p).map Prod.fst) (hwu : Ignores G w u) (X : ι → G.El) :
    tilt G 0 s (fun Y => ∑ p, t p * v p (hol G (π p) Y)) w X
      = tilt G 0 s (fun Y => ∑ p ∈ Finset.univ.erase q, t p * v p (hol G (π p) Y)) w X := by
  have e : (fun Y => ∑ p, t p * v p (hol G (π p) Y))
      = fun Y => (fun g => t q * v q g) (hol G (π q) Y)
          + ∑ p ∈ Finset.univ.erase q, t p * v p (hol G (π p) Y) :=
    funext fun Y => (Finset.add_sum_erase Finset.univ (fun p => t p * v p (hol G (π p) Y))
      (Finset.mem_univ q)).symm
  rw [e]
  refine tilt_haar_free_link G s (continuous_const.mul (hv q)) (π q) (hπ q) hu
    (continuous_finsetSum _ fun p _ => continuous_const.mul ((hv p).comp (continuous_hol G (π p)))) hw
    (ignores_sum G (Finset.univ.erase q) (fun p Y => t p * v p (hol G (π p) Y)) fun p hp => ?_) hwu X
  intro X x
  show t p * v p (hol G (π p) (update X u x)) = t p * v p (hol G (π p) X)
  by_cases ht : t p = 0
  · rw [ht, zero_mul, zero_mul]
  · rw [hol_update_of_ne G (π p) (fun r hr hru =>
      hfree p (Finset.ne_of_mem_erase hp) ht (List.mem_map.mpr ⟨r, hr, hru⟩))]

end YangMills.SpatialCluster
