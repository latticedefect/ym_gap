import Mathlib
import YMGap.ClassField
import YMGap.RepLetter

/-!
# A gauge field on the lattice classes: Gauss's law gives the holonomy model, and the holonomy contracts (2026-11-17)

## Where this comes from

Tom, 2026-11-17, on the sessions that read *The Hawking–Page transition at weak coupling* (hexagon:2611.00175v1):
"you compacted after reading the paper vs. trying to use it". The paper was read again in full (§1–§10) for this
file. Its first step is used here, on the lattice classes.

The paper's §2: the fields are open letters; on a compact space Gauss's law keeps the singlets; the projection is an
integral over the holonomy `U` of the gauge field round the time circle, `Z = ∫ dU Tr(x^H Û)` (10); at a fixed
holonomy the trace of free letters is elementary, a product over the letters (11); what is left is a model of the
holonomy alone, with a term `1` from the Haar measure and a term `z_n` from the letters (13).

Until now the holonomy model on the lattice classes was put there by hand (`PolyakovClasses.lean`: "The
holonomies here are placed on the classes by hand; no gauge field, no transfer matrix in time, and no measure on
the phases is constructed"). Here it is derived. Take a gauge field whose links are the half-steps between the
classes, with the submission's kinetic weight on each link and no spatial plaquette. Then:

* the integral over the links at fixed holonomies is a product over the links (`graph_partition_fixed`), so the
  partition function is a model of one holonomy per class (`graph_partition`): the paper's (10) and (11);
* the weight of a link between holonomies `g` and `h` is `edgeKernel β g h = ∫ w_β(U h U⁻¹ g⁻¹) dU`: a class
  function of each, symmetric, between `e^{−2β}` and `1`, of total mass `linkZ β` (Ward). Its mass is the paper's
  `1`; on a function of the holonomy that is invariant under conjugation it acts as the one-link kinetic step
  (`integral_edgeKernel_mul`), so on the character of an irreducible representation it acts as that
  representation's letter (`linkStep_character`): the paper's `z`;
* the half-step with a holonomy (`holonomyStep`): go to one of the `q + 1` sublattices and carry the holonomy
  through the normalised link weight. It contracts **every** continuous observable of the class and its holonomy:
  the part between the classes by `4q/(q+1)²` (the bound of Ramanujan and Deligne), the part within a class by
  `(1 − e^{−2β}/linkZ β)²` (the floor of the link weight) (`holonomyStep_sq_le`, `holonomyStep_contracts`).
  At level 167 for the norms 2 and 3 there is no hypothesis (`level167_two_holonomy`, `level167_three_holonomy`);
* **the inequality of the open statement holds for this theory** (`holonomyStep_loss_le`). The half-step is
  symmetric (`pair_holonomyStep`) and keeps the constants (`holonomyStep_add_const`), so with the time step
  `E_s = M²` the losses `D_k = ‖M^k f‖² − ‖M^{k+1} f‖²` of `LossContraction.lean` satisfy `D_{k+1} ≤ κ D_k` at
  every step and for every observable, with `κ` the rate above; nothing is subtracted (Ward). At level 167 with
  no hypothesis (`level167_two_holonomy_loss`, `level167_three_holonomy_loss`).

`ClassSplit.lean` records that the bound reaches the class part "and nothing else", and that "a contraction of the
fluctuation within a class has to come from the field's own law". For the holonomy it does: that contraction is the
letter.

## What is here

* `edgeKernel`, `exp_le_edgeKernel`, `edgeKernel_le_one`, `edgeKernel_symm`, `edgeKernel_conj_right`,
  `edgeKernel_conj_left`, **`integral_edgeKernel`** (Ward).
* **`integral_edgeKernel_mul`**: for a continuous class function `f`, `∫ edgeKernel β g h · f h dh` is the one-link
  kinetic step of `f` at `g`.
* **`graph_partition_fixed`**, **`graph_partition`**: for a finite graph given by `src tgt : E → V`, any weight.
* `continuous_linkStep`, `integral_linkStep`, `linkStep_sub_const`, `linkStep_const_mul`, `linkStep_sum`,
  **`linkStep_normalised_sq_le`**: `∫ (K f / linkZ)² ≤ (∫ f)² + ℓ² ∫ (f − ∫ f)²` with `ℓ = 1 − e^{−2β}/linkZ`.
* **`linkStep_character`**: the real part of the character of an irreducible representation is an eigenfunction of
  the one-link step, with the numerator of `RepLetter.lean` as eigenvalue.
* `walk_ip_step_le`: a reversible walk does not increase the square norm of any observable.
* `holonomyStep`, `classMean`, `sqNorm`, `between`, `within`, `sqNorm_eq` (`sqNorm = between + within`).
* **`holonomyStep_polyakov`**, **`holonomyStep_character`**: on `u_j · χ_R(holonomy)` the step is
  `letter_R · (P u)_i · χ_R`: the Polyakov loop of `R` hops between the classes with the letter of `R`.
* **`holonomyStep_eq_edge`**: on class functions the step is the average over the half-steps of the link weight of
  the gauge field, normalised.
* **`holonomyStep_sq_le`**, **`holonomyStep_contracts`**, `ell_mem`, `rate_lt_one`.
* `level167_two_holonomy` (`max (8/9) ℓ²`), `level167_three_holonomy` (`max (3/4) ℓ²`).
* `pair`, `wmean`, `loss`, `pair_sq_le`, **`pair_holonomyStep`** (symmetry), `holonomyStep_add_const`,
  `wmean_holonomyStep`, `loss_add_const` (Ward), **`holonomyStep_loss_le`**, `level167_two_holonomy_loss`,
  `level167_three_holonomy_loss`.

## What is not here

* **The spatial coupling.** There is no plaquette. This is the zero-spatial-coupling theory on the graph of classes,
  the same limit as `LetterCoupling.lean` and `PlaquetteDecay.lean`.
* **Time periods above one.** `graph_partition` is stated for any weight on the temporal plaquette. With the
  one-step weight it is the torus of time period one. For period `n` the weight is the `n`-fold convolution of the
  one-step weight; that the cyclic integral of `n` steps collapses to one holonomy per class is not proved here.
* **The Gibbs weight is not the walk.** `graph_partition` has a product over all the links at once. `holonomyStep`
  averages over the half-steps of one class, as the walk of `LatticeClasses.lean` does. On the tree that covers the
  classes the two agree (a product of Markov weights along a tree is a Markov chain); on the classes themselves that
  is not proved and is not claimed.
* **The field within a class is one group element.** Nothing here is a statement about a gauge field on the lattice
  of a class.
* Completeness of the characters (Peter–Weyl), so the letters are eigenvalues and not the whole spectrum.
* `holonomyStep_loss_le` is the inequality of `WordLossContraction` for this theory. It is not a step on
  `WordLossContraction` itself, which is about the mixed limit of the submission's construction: no map from that
  theory's words to observables of the class and its holonomy is given here.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.ClassHolonomy

open MeasureTheory YM Finset
open YangMills.LatticeLetter YangMills.KineticDoeblin
open scoped BigOperators

variable (G : Gauge)

/-! ### The weight of a link at fixed holonomies -/

/-- **The weight of one link between two holonomies.** The link `U` runs from a class with holonomy `g` to a class
with holonomy `h`; the temporal plaquette through it is `U h U⁻¹ g⁻¹`; the link is integrated. -/
def edgeKernel (β : ℝ) (g h : G.El) : ℝ :=
  ∫ U, linkWeight G β (U * h * U⁻¹ * g⁻¹) ∂G.probHaar

lemma continuous_plaq (β : ℝ) (g h : G.El) :
    Continuous fun U : G.El => linkWeight G β (U * h * U⁻¹ * g⁻¹) := by
  have hc : Continuous fun U : G.El => U * h * U⁻¹ * g⁻¹ :=
    ((continuous_id.mul continuous_const).mul continuous_inv).mul continuous_const
  exact Continuous.comp (g := linkWeight G β) (f := fun U : G.El => U * h * U⁻¹ * g⁻¹)
    (continuous_linkWeight G β) hc

lemma integral_const_prob (c : ℝ) : ∫ _U : G.El, c ∂G.probHaar = c := by
  rw [integral_const]
  simp

/-- The floor of the link weight. -/
theorem exp_le_edgeKernel {β : ℝ} (hβ : 0 ≤ β) (g h : G.El) :
    Real.exp (-(2 * β)) ≤ edgeKernel G β g h := by
  have h1 := integral_mono (μ := G.probHaar) (integrable_const (Real.exp (-(2 * β))))
    (integrable_of_continuous G (continuous_plaq G β g h)) (fun U => exp_le_linkWeight G hβ _)
  rw [integral_const_prob] at h1
  exact h1

theorem edgeKernel_le_one {β : ℝ} (hβ : 0 ≤ β) (g h : G.El) : edgeKernel G β g h ≤ 1 := by
  have h1 := integral_mono (μ := G.probHaar) (integrable_of_continuous G (continuous_plaq G β g h))
    (integrable_const (1 : ℝ)) (fun U => linkWeight_le_one G hβ _)
  rw [integral_const_prob] at h1
  exact h1

/-- **The link weight is symmetric in the two holonomies.** -/
theorem edgeKernel_symm (β : ℝ) (g h : G.El) : edgeKernel G β h g = edgeKernel G β g h := by
  unfold edgeKernel
  rw [← integral_inv_eq_self (fun U => linkWeight G β (U * g * U⁻¹ * h⁻¹)) G.probHaar]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  show linkWeight G β (U⁻¹ * g * U⁻¹⁻¹ * h⁻¹) = linkWeight G β (U * h * U⁻¹ * g⁻¹)
  calc linkWeight G β (U⁻¹ * g * U⁻¹⁻¹ * h⁻¹)
      = linkWeight G β ((U⁻¹ * g * U⁻¹⁻¹ * h⁻¹)⁻¹) := (linkWeight_inv G β _).symm
    _ = linkWeight G β (U * (U⁻¹ * g * U⁻¹⁻¹ * h⁻¹)⁻¹ * U⁻¹) := (linkWeight_conj G β U _).symm
    _ = linkWeight G β (U * h * U⁻¹ * g⁻¹) := by
        congr 1
        group

/-- **The link weight is a class function of the holonomy at its far end.** -/
theorem edgeKernel_conj_right (β : ℝ) (g h a : G.El) :
    edgeKernel G β g (a * h * a⁻¹) = edgeKernel G β g h := by
  unfold edgeKernel
  rw [← integral_mul_right_eq_self (μ := G.probHaar)
    (fun U => linkWeight G β (U * h * U⁻¹ * g⁻¹)) a]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  show linkWeight G β (U * (a * h * a⁻¹) * U⁻¹ * g⁻¹) = linkWeight G β (U * a * h * (U * a)⁻¹ * g⁻¹)
  congr 1
  group

/-- **The link weight is a class function of the holonomy at its near end.** -/
theorem edgeKernel_conj_left (β : ℝ) (g h a : G.El) :
    edgeKernel G β (a * g * a⁻¹) h = edgeKernel G β g h := by
  rw [← edgeKernel_symm G β (a * g * a⁻¹) h, edgeKernel_conj_right, edgeKernel_symm G β g h]

lemma integral_plaq_far (β : ℝ) (U g : G.El) :
    ∫ h, linkWeight G β (U * h * U⁻¹ * g⁻¹) ∂G.probHaar = linkZ G β := by
  have s1 := integral_mul_right_eq_self (μ := G.probHaar) (fun h => linkWeight G β (U * h)) (U⁻¹ * g⁻¹)
  have s2 := integral_mul_left_eq_self (μ := G.probHaar) (fun h => linkWeight G β h) U
  have e : (fun h : G.El => linkWeight G β (U * h * U⁻¹ * g⁻¹))
      = fun h => linkWeight G β (U * (h * (U⁻¹ * g⁻¹))) := by
    funext h
    congr 1
    group
  rw [e]
  exact s1.trans s2

lemma continuous_plaq_pair (β : ℝ) (g : G.El) :
    Continuous fun p : G.El × G.El => linkWeight G β (p.2 * p.1 * p.2⁻¹ * g⁻¹) := by
  have hm : Continuous fun p : G.El × G.El => p.2 * p.1 * p.2⁻¹ * g⁻¹ :=
    ((continuous_snd.mul continuous_fst).mul continuous_snd.inv).mul continuous_const
  exact Continuous.comp (g := linkWeight G β) (f := fun p : G.El × G.El => p.2 * p.1 * p.2⁻¹ * g⁻¹)
    (continuous_linkWeight G β) hm

/-- **Ward: the link weight has the same mass `linkZ β` at every holonomy.** This is the paper's `1`: the measure
of the holonomy at the far end, with nothing to distinguish its values. -/
theorem integral_edgeKernel (β : ℝ) (g : G.El) :
    ∫ h, edgeKernel G β g h ∂G.probHaar = linkZ G β := by
  have hi := LetterCoupling.integrable_two G (continuous_plaq_pair G β g)
  have hswap := integral_integral_swap (μ := G.probHaar) (ν := G.probHaar)
    (f := fun h U : G.El => linkWeight G β (U * h * U⁻¹ * g⁻¹)) hi
  calc ∫ h, edgeKernel G β g h ∂G.probHaar
      = ∫ U, ∫ h, linkWeight G β (U * h * U⁻¹ * g⁻¹) ∂G.probHaar ∂G.probHaar := hswap
    _ = ∫ _U : G.El, linkZ G β ∂G.probHaar :=
        integral_congr_ae (Filter.Eventually.of_forall fun U => integral_plaq_far G β U g)
    _ = linkZ G β := integral_const_prob G _

/-- **On the invariant functions of a holonomy the link weight is the one-link kinetic step.** For a continuous
`f` with `f (a y a⁻¹) = f y`, `∫ edgeKernel β g h · f h dh = (K f)(g)`. The holonomy at the far end is the one at
the near end times one kinetic step, in a random gauge. -/
theorem integral_edgeKernel_mul (β : ℝ) (g : G.El) {f : G.El → ℝ} (hf : Continuous f)
    (hcl : ∀ a y : G.El, f (a * y * a⁻¹) = f y) :
    ∫ h, edgeKernel G β g h * f h ∂G.probHaar = linkStep G β f g := by
  have hc : Continuous fun p : G.El × G.El => linkWeight G β (p.2 * p.1 * p.2⁻¹ * g⁻¹) * f p.1 :=
    (continuous_plaq_pair G β g).mul (hf.comp continuous_fst)
  have hi := LetterCoupling.integrable_two G hc
  have hswap := integral_integral_swap (μ := G.probHaar) (ν := G.probHaar)
    (f := fun h U : G.El => linkWeight G β (U * h * U⁻¹ * g⁻¹) * f h) hi
  have e1 : ∫ h, edgeKernel G β g h * f h ∂G.probHaar
      = ∫ h, ∫ U, linkWeight G β (U * h * U⁻¹ * g⁻¹) * f h ∂G.probHaar ∂G.probHaar :=
    integral_congr_ae (Filter.Eventually.of_forall fun h => (integral_mul_const _ _).symm)
  have inner : ∀ U : G.El,
      ∫ h, linkWeight G β (U * h * U⁻¹ * g⁻¹) * f h ∂G.probHaar = linkStep G β f g := by
    intro U
    have s1 := integral_mul_right_eq_self (μ := G.probHaar)
      (fun h => linkWeight G β (g⁻¹ * (U * h)) * f (U * h)) U⁻¹
    have s2 := integral_mul_left_eq_self (μ := G.probHaar)
      (fun y => linkWeight G β (g⁻¹ * y) * f y) U
    have e : (fun h : G.El => linkWeight G β (U * h * U⁻¹ * g⁻¹) * f h)
        = fun h => linkWeight G β (g⁻¹ * (U * (h * U⁻¹))) * f (U * (h * U⁻¹)) := by
      funext h
      have h1 : f (U * (h * U⁻¹)) = f h := by
        rw [← mul_assoc]
        exact hcl U h
      have h2 : linkWeight G β (g⁻¹ * (U * (h * U⁻¹))) = linkWeight G β (U * h * U⁻¹ * g⁻¹) := by
        rw [← linkWeight_conj' G β g (U * h * U⁻¹ * g⁻¹)]
        congr 1
        group
      rw [h1, h2]
    rw [e]
    exact s1.trans s2
  calc ∫ h, edgeKernel G β g h * f h ∂G.probHaar
      = ∫ h, ∫ U, linkWeight G β (U * h * U⁻¹ * g⁻¹) * f h ∂G.probHaar ∂G.probHaar := e1
    _ = ∫ U, ∫ h, linkWeight G β (U * h * U⁻¹ * g⁻¹) * f h ∂G.probHaar ∂G.probHaar := hswap
    _ = ∫ _U : G.El, linkStep G β f g ∂G.probHaar :=
        integral_congr_ae (Filter.Eventually.of_forall inner)
    _ = linkStep G β f g := integral_const_prob G _

/-! ### Gauss's law on a graph: the integral over the links at fixed holonomies -/

section graph

variable {V E : Type*} [Fintype E]

/-- **At fixed holonomies the integral over the links is a product over the links.** A gauge field on a finite
graph (`src tgt : E → V`), a holonomy `v x` at each vertex, a weight `W` of the temporal plaquette
`U_e v_{tgt e} U_e⁻¹ v_{src e}⁻¹` of each link, and no spatial plaquette. This is the paper's (11): the trace of
free letters in a background holonomy is elementary. -/
theorem graph_partition_fixed (W : G.El → ℝ) (src tgt : E → V) (v : V → G.El) :
    ∫ U : E → G.El, ∏ e, W (U e * v (tgt e) * (U e)⁻¹ * (v (src e))⁻¹)
        ∂(Measure.pi fun _ : E => G.probHaar)
      = ∏ e, ∫ u, W (u * v (tgt e) * u⁻¹ * (v (src e))⁻¹) ∂G.probHaar :=
  integral_fintype_prod_eq_prod (μ := fun _ : E => G.probHaar)
    (fun e (u : G.El) => W (u * v (tgt e) * u⁻¹ * (v (src e))⁻¹))

/-- **Gauss's law on the graph.** The partition function of the gauge field with the kinetic weight, with the
temporal links (the holonomies) integrated last, is a model of the holonomies alone, with the weight
`edgeKernel β` on each link. This is the paper's (10) with (11), for the torus of time period one. -/
theorem graph_partition [Fintype V] (β : ℝ) (src tgt : E → V) :
    ∫ v : V → G.El, ∫ U : E → G.El, ∏ e, linkWeight G β (U e * v (tgt e) * (U e)⁻¹ * (v (src e))⁻¹)
        ∂(Measure.pi fun _ : E => G.probHaar) ∂(Measure.pi fun _ : V => G.probHaar)
      = ∫ v : V → G.El, ∏ e, edgeKernel G β (v (src e)) (v (tgt e))
          ∂(Measure.pi fun _ : V => G.probHaar) :=
  integral_congr_ae (Filter.Eventually.of_forall fun v =>
    graph_partition_fixed G (linkWeight G β) src tgt v)

end graph

/-! ### The one-link step: continuity, mean, linearity, and the contraction in two parts -/

lemma continuous_linkStep (β : ℝ) {φ : G.El → ℝ} (hφ : Continuous φ) : Continuous (linkStep G β φ) := by
  have hc : Continuous (Function.uncurry fun x y : G.El => linkWeight G β (x⁻¹ * y) * φ y) := by
    show Continuous fun p : G.El × G.El => linkWeight G β (p.1⁻¹ * p.2) * φ p.2
    exact (continuous_pair G β).mul (hφ.comp continuous_snd)
  have h := continuous_parametric_integral_of_continuous (μ := G.probHaar) hc isCompact_univ
  show Continuous fun x => ∫ y, linkWeight G β (x⁻¹ * y) * φ y ∂G.probHaar
  simpa [Measure.restrict_univ] using h

/-- The step keeps the mean, up to the vacuum weight. -/
lemma integral_linkStep (β : ℝ) {φ : G.El → ℝ} (hφ : Continuous φ) :
    ∫ x, linkStep G β φ x ∂G.probHaar = linkZ G β * ∫ y, φ y ∂G.probHaar := by
  have h := linkStep_symm G β hφ (continuous_const (y := (1 : ℝ)))
  simp only [one_mul, linkStep_const G, mul_one] at h
  rw [h, integral_const_mul]

lemma linkStep_sub_const (β : ℝ) {φ : G.El → ℝ} (hφ : Continuous φ) (b : ℝ) (x : G.El) :
    linkStep G β (fun y => φ y - b) x = linkStep G β φ x - linkZ G β * b := by
  unfold linkStep
  have i1 : Integrable (fun y => linkWeight G β (x⁻¹ * y) * φ y) G.probHaar :=
    integrable_of_continuous G ((continuous_left G β x).mul hφ)
  have i2 : Integrable (fun y => linkWeight G β (x⁻¹ * y) * b) G.probHaar :=
    (integrable_of_continuous G (continuous_left G β x)).mul_const b
  have e : (fun y => linkWeight G β (x⁻¹ * y) * (φ y - b))
      = fun y => linkWeight G β (x⁻¹ * y) * φ y - linkWeight G β (x⁻¹ * y) * b := by
    funext y
    ring
  rw [e, integral_sub i1 i2, integral_mul_const, integral_linkWeight_left]

lemma linkStep_const_mul (β : ℝ) (a : ℝ) (φ : G.El → ℝ) (x : G.El) :
    linkStep G β (fun y => a * φ y) x = a * linkStep G β φ x := by
  unfold linkStep
  rw [← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y => mul_left_comm _ _ _)

lemma linkStep_sum {κ : Type*} (β : ℝ) (s : Finset κ) (φ : κ → G.El → ℝ) (hφ : ∀ k, Continuous (φ k))
    (x : G.El) :
    linkStep G β (fun y => ∑ k ∈ s, φ k y) x = ∑ k ∈ s, linkStep G β (φ k) x := by
  unfold linkStep
  have hi : ∀ k ∈ s, Integrable (fun y => linkWeight G β (x⁻¹ * y) * φ k y) G.probHaar := fun k _ =>
    integrable_of_continuous G ((continuous_left G β x).mul (hφ k))
  rw [← integral_finsetSum s hi]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y => Finset.mul_sum _ _ _)

/-- The square of a function is its mean squared plus the square of its deviation. -/
lemma integral_sq_eq {φ : G.El → ℝ} (hφ : Continuous φ) :
    ∫ y, φ y ^ 2 ∂G.probHaar
      = (∫ y, φ y ∂G.probHaar) ^ 2 + ∫ y, (φ y - ∫ z, φ z ∂G.probHaar) ^ 2 ∂G.probHaar := by
  obtain ⟨b, hb⟩ : ∃ b, b = ∫ y, φ y ∂G.probHaar := ⟨_, rfl⟩
  rw [← hb]
  have i1 : Integrable (fun y => φ y ^ 2) G.probHaar := integrable_of_continuous G (hφ.pow 2)
  have i2 : Integrable (fun y => 2 * b * φ y) G.probHaar := (integrable_of_continuous G hφ).const_mul _
  have e : (fun y => (φ y - b) ^ 2) = (fun y => φ y ^ 2) - (fun y => 2 * b * φ y) + fun _ => b ^ 2 := by
    funext y
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  rw [e, integral_add' (i1.sub i2) (integrable_const _), integral_sub' i1 i2, integral_const_mul, ← hb,
    integral_const_prob]
  ring

/-- **The normalised one-link step, in two parts.** With `ℓ = 1 − e^{−2β}/linkZ β`: the mean is kept and the
deviation from the mean contracts by `ℓ` in norm. -/
theorem linkStep_normalised_sq_le {β : ℝ} (hβ : 0 ≤ β) {φ : G.El → ℝ} (hφ : Continuous φ) :
    ∫ x, (linkStep G β φ x / linkZ G β) ^ 2 ∂G.probHaar
      ≤ (∫ y, φ y ∂G.probHaar) ^ 2
        + (1 - Real.exp (-(2 * β)) / linkZ G β) ^ 2
            * ∫ y, (φ y - ∫ z, φ z ∂G.probHaar) ^ 2 ∂G.probHaar := by
  obtain ⟨b, hb⟩ : ∃ b, b = ∫ y, φ y ∂G.probHaar := ⟨_, rfl⟩
  rw [← hb]
  have hZ := linkZ_pos G hβ
  have hφ₀ : Continuous fun y => φ y - b := hφ.sub continuous_const
  have hmean : ∫ y, (φ y - b) ∂G.probHaar = 0 := by
    rw [integral_sub (integrable_of_continuous G hφ) (integrable_const _), integral_const_prob, ← hb]
    ring
  have hS : ∀ x, linkStep G β φ x / linkZ G β = linkStep G β (fun y => φ y - b) x / linkZ G β + b := by
    intro x
    rw [linkStep_sub_const G β hφ b x]
    field_simp
    ring
  have hSc : Continuous fun x => linkStep G β (fun y => φ y - b) x / linkZ G β :=
    (continuous_linkStep G β hφ₀).div_const _
  have hSint : ∫ x, linkStep G β (fun y => φ y - b) x / linkZ G β ∂G.probHaar = 0 := by
    rw [integral_div, integral_linkStep G β hφ₀, hmean]
    simp
  have hsq := linkStep_sq_le G hβ hφ₀ hmean
  have j1 : Integrable (fun x => (linkStep G β (fun y => φ y - b) x / linkZ G β) ^ 2) G.probHaar :=
    integrable_of_continuous G (hSc.pow 2)
  have j2 : Integrable (fun x => 2 * b * (linkStep G β (fun y => φ y - b) x / linkZ G β)) G.probHaar :=
    (integrable_of_continuous G hSc).const_mul _
  have e : ∫ x, (linkStep G β φ x / linkZ G β) ^ 2 ∂G.probHaar
      = (∫ x, (linkStep G β (fun y => φ y - b) x / linkZ G β) ^ 2 ∂G.probHaar) + b ^ 2 := by
    have e1 : (fun x => (linkStep G β φ x / linkZ G β) ^ 2)
        = (fun x => (linkStep G β (fun y => φ y - b) x / linkZ G β) ^ 2)
          + (fun x => 2 * b * (linkStep G β (fun y => φ y - b) x / linkZ G β)) + fun _ => b ^ 2 := by
      funext x
      simp only [Pi.add_apply]
      rw [hS x]
      ring
    rw [e1, integral_add' (j1.add j2) (integrable_const _), integral_add' j1 j2, integral_const_mul, hSint,
      integral_const_prob]
    ring
  have e2 : ∫ x, (linkStep G β (fun y => φ y - b) x / linkZ G β) ^ 2 ∂G.probHaar
      = (∫ x, linkStep G β (fun y => φ y - b) x ^ 2 ∂G.probHaar) / linkZ G β ^ 2 := by
    rw [← integral_div]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    show (linkStep G β (fun y => φ y - b) x / linkZ G β) ^ 2 = _
    rw [div_pow]
  have hdiv : (∫ x, linkStep G β (fun y => φ y - b) x ^ 2 ∂G.probHaar) / linkZ G β ^ 2
      ≤ (1 - Real.exp (-(2 * β)) / linkZ G β) ^ 2 * ∫ y, (φ y - b) ^ 2 ∂G.probHaar := by
    rw [div_le_iff₀ (pow_pos hZ 2)]
    have e3 : (1 - Real.exp (-(2 * β)) / linkZ G β) ^ 2 * (∫ y, (φ y - b) ^ 2 ∂G.probHaar) * linkZ G β ^ 2
        = (linkZ G β - Real.exp (-(2 * β))) ^ 2 * ∫ y, (φ y - b) ^ 2 ∂G.probHaar := by
      field_simp
    rw [e3]
    exact hsq
  rw [e, e2]
  linarith

/-- **The character of an irreducible representation is an eigenfunction of the one-link step**, with the
numerator of that representation: the Polyakov loop in `R` is carried across a link with the letter of `R`. -/
theorem linkStep_character {d : ℕ} (R : RepLetter.Rep G d) (hd : d ≠ 0) (hirr : RepLetter.Irreducible R)
    (β : ℝ) (x : G.El) :
    linkStep G β (fun g => (R.mat g).trace.re) x = RepLetter.num R β * (R.mat x).trace.re := by
  have e : ∀ g : G.El, (R.mat g).trace.re = ∑ i, (R.mat g i i).re := fun g => by
    simp [Matrix.trace]
  simp_rw [e]
  rw [linkStep_sum G β Finset.univ (fun i g => (R.mat g i i).re)
    (fun i => Complex.continuous_re.comp (R.continuous_entry i i)), Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => RepLetter.linkStep_re_entry R hd hirr β i i x

/-! ### The walk does not increase a square norm -/

/-- A reversible walk does not increase the square norm of any observable of the class. -/
theorem walk_ip_step_le {ι : Type*} [Fintype ι] (w : Walk ι) (u : ι → ℝ) :
    w.ip (w.step u) (w.step u) ≤ w.ip u u := by
  have hpt : ∀ i, w.step u i * w.step u i ≤ ∑ j, w.P i j * u j ^ 2 := by
    intro i
    have h0 : 0 ≤ ∑ j, w.P i j * (u j - w.step u i) ^ 2 :=
      Finset.sum_nonneg fun j _ => mul_nonneg (w.P_nonneg i j) (sq_nonneg _)
    have e : ∑ j, w.P i j * (u j - w.step u i) ^ 2
        = ∑ j, w.P i j * u j ^ 2 - 2 * w.step u i * ∑ j, w.P i j * u j
          + w.step u i ^ 2 * ∑ j, w.P i j := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hs : ∑ j, w.P i j * u j = w.step u i := rfl
    rw [e, hs, w.ward i] at h0
    nlinarith
  calc w.ip (w.step u) (w.step u) = ∑ i, w.π i * (w.step u i * w.step u i) := rfl
    _ ≤ ∑ i, w.π i * ∑ j, w.P i j * u j ^ 2 :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hpt i) (w.π_pos i).le
    _ = ∑ i, ∑ j, w.π j * w.P j i * u j ^ 2 := Finset.sum_congr rfl fun i _ => by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [← mul_assoc, w.balance i j]
    _ = ∑ j, ∑ i, w.π j * w.P j i * u j ^ 2 := Finset.sum_comm
    _ = ∑ j, w.π j * (u j * u j) := Finset.sum_congr rfl fun j _ => by
        have e : ∑ i, w.π j * w.P j i * u j ^ 2 = w.π j * u j ^ 2 * ∑ i, w.P j i := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
        rw [e, w.ward j]
        ring
    _ = w.ip u u := rfl

/-! ### The half-step with a holonomy -/

variable {ι : Type*} [Fintype ι] (F : HalfStepFamily ι)

/-- **The half-step with a holonomy.** An observable `f j y` of a class `j` and a holonomy `y` there. From the
class `i` with holonomy `g`: go to one of the `q + 1` half-step sublattices, each with the same chance, and carry
the holonomy through one normalised kinetic step. -/
def holonomyStep (β : ℝ) (f : ι → G.El → ℝ) (i : ι) (g : G.El) : ℝ :=
  linkStep G β (fun y => F.walk.step (fun j => f j y) i) g / linkZ G β

/-- The mean of an observable over the holonomy of the class `j`. -/
def classMean (f : ι → G.El → ℝ) (j : ι) : ℝ := ∫ g, f j g ∂G.probHaar

/-- The square norm of an observable of the class and its holonomy. -/
def sqNorm (f : ι → G.El → ℝ) : ℝ := ∑ j, F.mass j * ∫ g, f j g ^ 2 ∂G.probHaar

/-- The part between the classes: the square norm of the class means. -/
def between (f : ι → G.El → ℝ) : ℝ := ∑ j, F.mass j * classMean G f j ^ 2

/-- The part within the classes: the variance over the holonomy, summed over the classes. -/
def within (f : ι → G.El → ℝ) : ℝ :=
  ∑ j, F.mass j * ∫ g, (f j g - classMean G f j) ^ 2 ∂G.probHaar

lemma between_nonneg (f : ι → G.El → ℝ) : 0 ≤ between G F f :=
  Finset.sum_nonneg fun j _ => mul_nonneg (F.mass_pos j).le (sq_nonneg _)

lemma within_nonneg (f : ι → G.El → ℝ) : 0 ≤ within G F f :=
  Finset.sum_nonneg fun j _ => mul_nonneg (F.mass_pos j).le (integral_nonneg fun _ => sq_nonneg _)

/-- **The square norm is the part between the classes plus the part within.** -/
theorem sqNorm_eq {f : ι → G.El → ℝ} (hf : ∀ j, Continuous (f j)) :
    sqNorm G F f = between G F f + within G F f := by
  unfold sqNorm between within classMean
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_sq_eq G (hf j)]
  ring

lemma continuous_stepAt {f : ι → G.El → ℝ} (hf : ∀ j, Continuous (f j)) (i : ι) :
    Continuous fun y => F.walk.step (fun j => f j y) i := by
  show Continuous fun y => ∑ j, F.walk.P i j * f j y
  exact continuous_finsetSum _ fun j _ => continuous_const.mul (hf j)

lemma integral_stepAt {f : ι → G.El → ℝ} (hf : ∀ j, Continuous (f j)) (i : ι) :
    ∫ y, F.walk.step (fun j => f j y) i ∂G.probHaar = F.walk.step (classMean G f) i := by
  show ∫ y, ∑ j, F.walk.P i j * f j y ∂G.probHaar = ∑ j, F.walk.P i j * ∫ y, f j y ∂G.probHaar
  rw [integral_finsetSum _ fun j _ => (integrable_of_continuous G (hf j)).const_mul _]
  exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _

lemma stepAt_sub (f : ι → G.El → ℝ) (i : ι) (y : G.El) :
    F.walk.step (fun j => f j y) i - F.walk.step (classMean G f) i
      = F.walk.step (fun j => f j y - classMean G f j) i := by
  show ∑ j, F.walk.P i j * f j y - ∑ j, F.walk.P i j * classMean G f j
    = ∑ j, F.walk.P i j * (f j y - classMean G f j)
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **The Polyakov loop hops between the classes with its letter.** If `φ` is an eigenfunction of the one-link
step with eigenvalue `c`, then on `u_j · φ(holonomy)` the half-step is `(c/linkZ) · (P u)_i · φ`. -/
theorem holonomyStep_polyakov (β : ℝ) (u : ι → ℝ) {φ : G.El → ℝ} {c : ℝ}
    (hφ : ∀ x, linkStep G β φ x = c * φ x) (i : ι) (g : G.El) :
    holonomyStep G F β (fun j y => u j * φ y) i g = c / linkZ G β * (F.walk.step u i * φ g) := by
  have e : (fun y => F.walk.step (fun j => u j * φ y) i) = fun y => F.walk.step u i * φ y := by
    funext y
    show ∑ j, F.walk.P i j * (u j * φ y) = (∑ j, F.walk.P i j * u j) * φ y
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm
  show linkStep G β (fun y => F.walk.step (fun j => u j * φ y) i) g / linkZ G β = _
  rw [e, linkStep_const_mul, hφ g]
  ring

/-- **The Polyakov loop of an irreducible representation `R` hops between the classes with the letter of `R`**,
`num R β / linkZ β`: the paper's `z`, on the walk of the classes. -/
theorem holonomyStep_character {d : ℕ} (R : RepLetter.Rep G d) (hd : d ≠ 0) (hirr : RepLetter.Irreducible R)
    (β : ℝ) (u : ι → ℝ) (i : ι) (g : G.El) :
    holonomyStep G F β (fun j y => u j * (R.mat y).trace.re) i g
      = RepLetter.num R β / linkZ G β * (F.walk.step u i * (R.mat g).trace.re) :=
  holonomyStep_polyakov G F β u (fun x => linkStep_character G R hd hirr β x) i g

/-- **On the invariant functions of the holonomy, the half-step is the link weight of the gauge field**, averaged
over the half-steps and normalised by its mass. -/
theorem holonomyStep_eq_edge (β : ℝ) {f : ι → G.El → ℝ} (hf : ∀ j, Continuous (f j))
    (hcl : ∀ (j : ι) (a y : G.El), f j (a * y * a⁻¹) = f j y) (i : ι) (g : G.El) :
    holonomyStep G F β f i g
      = ∑ j, F.walk.P i j * ((∫ h, edgeKernel G β g h * f j h ∂G.probHaar) / linkZ G β) := by
  show linkStep G β (fun y => ∑ j, F.walk.P i j * f j y) g / linkZ G β = _
  rw [linkStep_sum G β Finset.univ (fun j y => F.walk.P i j * f j y)
    (fun j => continuous_const.mul (hf j)), Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [linkStep_const_mul, integral_edgeKernel_mul G β g (hf j) (hcl j), mul_div_assoc]

/-- **The half-step with a holonomy contracts both parts.** With the bound of Ramanujan and Deligne, for a
continuous observable whose mean over the classes and the holonomy vanishes: the part between the classes
contracts by `4q/(q+1)²` and the part within the classes by `(1 − e^{−2β}/linkZ β)²`. -/
theorem holonomyStep_sq_le {β : ℝ} (hβ : 0 ≤ β) (hR : F.Ramanujan)
    {f : ι → G.El → ℝ} (hf : ∀ j, Continuous (f j))
    (h0 : ∑ j, F.mass j * classMean G f j = 0) :
    sqNorm G F (holonomyStep G F β f)
      ≤ F.kappa * between G F f
        + (1 - Real.exp (-(2 * β)) / linkZ G β) ^ 2 * within G F f := by
  have hrc : ∀ j, Continuous fun y => f j y - classMean G f j := fun j => (hf j).sub continuous_const
  -- one class
  have hcls : ∀ i, ∫ g, holonomyStep G F β f i g ^ 2 ∂G.probHaar
      ≤ F.walk.step (classMean G f) i ^ 2
        + (1 - Real.exp (-(2 * β)) / linkZ G β) ^ 2
          * ∫ y, F.walk.step (fun j => f j y - classMean G f j) i ^ 2 ∂G.probHaar := by
    intro i
    have h := linkStep_normalised_sq_le G hβ (continuous_stepAt G F hf i)
    have e1 := integral_stepAt G F hf i
    have e2 : ∫ y, (F.walk.step (fun j => f j y) i
          - ∫ z, F.walk.step (fun j => f j z) i ∂G.probHaar) ^ 2 ∂G.probHaar
        = ∫ y, F.walk.step (fun j => f j y - classMean G f j) i ^ 2 ∂G.probHaar := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      show (F.walk.step (fun j => f j y) i - ∫ z, F.walk.step (fun j => f j z) i ∂G.probHaar) ^ 2 = _
      rw [e1, stepAt_sub G F f i y]
    rw [e2, e1] at h
    exact h
  -- the sum over the classes
  have hsum : sqNorm G F (holonomyStep G F β f)
      ≤ ∑ i, F.mass i * F.walk.step (classMean G f) i ^ 2
        + (1 - Real.exp (-(2 * β)) / linkZ G β) ^ 2
          * ∑ i, F.mass i * ∫ y, F.walk.step (fun j => f j y - classMean G f j) i ^ 2 ∂G.probHaar := by
    unfold sqNorm
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    refine (mul_le_mul_of_nonneg_left (hcls i) (F.mass_pos i).le).trans (le_of_eq ?_)
    ring
  -- between: the bound of Ramanujan and Deligne
  have hbet : ∑ i, F.mass i * F.walk.step (classMean G f) i ^ 2 ≤ F.kappa * between G F f := by
    have hc := F.contracts hR (classMean G f) h0
    have a1 : F.walk.ip (F.walk.step (classMean G f)) (F.walk.step (classMean G f))
        = ∑ i, F.mass i * F.walk.step (classMean G f) i ^ 2 :=
      Finset.sum_congr rfl fun i _ => by rw [sq]; rfl
    have a2 : F.walk.ip (classMean G f) (classMean G f) = between G F f :=
      Finset.sum_congr rfl fun i _ => by rw [sq]; rfl
    rw [a1, a2] at hc
    exact hc
  -- within: the walk does not increase it, pointwise in the holonomy
  have hwit : ∑ i, F.mass i * ∫ y, F.walk.step (fun j => f j y - classMean G f j) i ^ 2 ∂G.probHaar
      ≤ within G F f := by
    have hsc : ∀ i, Continuous fun y => F.walk.step (fun j => f j y - classMean G f j) i ^ 2 :=
      fun i => (continuous_stepAt G F hrc i).pow 2
    have e1 : ∑ i, F.mass i * ∫ y, F.walk.step (fun j => f j y - classMean G f j) i ^ 2 ∂G.probHaar
        = ∫ y, ∑ i, F.mass i * F.walk.step (fun j => f j y - classMean G f j) i ^ 2 ∂G.probHaar := by
      rw [integral_finsetSum _ fun i _ => (integrable_of_continuous G (hsc i)).const_mul _]
      exact Finset.sum_congr rfl fun i _ => (integral_const_mul _ _).symm
    have e2 : within G F f = ∫ y, ∑ j, F.mass j * (f j y - classMean G f j) ^ 2 ∂G.probHaar := by
      unfold within
      have hi : ∀ j ∈ (Finset.univ : Finset ι),
          Integrable (fun y => F.mass j * (f j y - classMean G f j) ^ 2) G.probHaar :=
        fun j _ => (integrable_of_continuous G ((hrc j).pow 2)).const_mul _
      rw [integral_finsetSum _ hi]
      exact Finset.sum_congr rfl fun j _ => (integral_const_mul _ _).symm
    rw [e1, e2]
    refine integral_mono
      (integrable_of_continuous G (continuous_finsetSum _ fun i _ => continuous_const.mul (hsc i)))
      (integrable_of_continuous G
        (continuous_finsetSum _ fun j _ => continuous_const.mul ((hrc j).pow 2))) fun y => ?_
    have h := walk_ip_step_le F.walk (fun j => f j y - classMean G f j)
    have a1 : F.walk.ip (F.walk.step fun j => f j y - classMean G f j)
          (F.walk.step fun j => f j y - classMean G f j)
        = ∑ i, F.mass i * F.walk.step (fun j => f j y - classMean G f j) i ^ 2 :=
      Finset.sum_congr rfl fun i _ => by rw [sq]; rfl
    have a2 : F.walk.ip (fun j => f j y - classMean G f j) (fun j => f j y - classMean G f j)
        = ∑ j, F.mass j * (f j y - classMean G f j) ^ 2 :=
      Finset.sum_congr rfl fun j _ => by rw [sq]; rfl
    rw [a1, a2] at h
    exact h
  exact hsum.trans (add_le_add hbet (mul_le_mul_of_nonneg_left hwit (sq_nonneg _)))

/-- `0 ≤ ℓ < 1` for `ℓ = 1 − e^{−2β}/linkZ β`, `β ≥ 0`. -/
lemma ell_mem {β : ℝ} (hβ : 0 ≤ β) :
    0 ≤ 1 - Real.exp (-(2 * β)) / linkZ G β ∧ 1 - Real.exp (-(2 * β)) / linkZ G β < 1 := by
  have hZ := linkZ_pos G hβ
  have hle := exp_le_linkZ G hβ
  have hpos : 0 < Real.exp (-(2 * β)) / linkZ G β := div_pos (Real.exp_pos _) hZ
  refine ⟨?_, by linarith⟩
  rw [sub_nonneg, div_le_one hZ]
  exact hle

/-- The rate of the half-step with a holonomy is below one. -/
theorem rate_lt_one {β : ℝ} (hβ : 0 ≤ β) {κ : ℝ} (hκ : κ < 1) :
    max κ ((1 - Real.exp (-(2 * β)) / linkZ G β) ^ 2) < 1 := by
  obtain ⟨h0, h1⟩ := ell_mem G hβ
  exact max_lt hκ (pow_lt_one₀ h0 h1 (by norm_num))

/-- **One rate for every observable of the class and its holonomy.** With the bound, the half-step with a
holonomy contracts the square norm of every continuous observable of mean zero by
`max (4q/(q+1)²) (1 − e^{−2β}/linkZ β)²`. -/
theorem holonomyStep_contracts {β : ℝ} (hβ : 0 ≤ β) (hR : F.Ramanujan)
    {f : ι → G.El → ℝ} (hf : ∀ j, Continuous (f j))
    (h0 : ∑ j, F.mass j * classMean G f j = 0) :
    sqNorm G F (holonomyStep G F β f)
      ≤ max F.kappa ((1 - Real.exp (-(2 * β)) / linkZ G β) ^ 2) * sqNorm G F f := by
  have h := holonomyStep_sq_le G F hβ hR hf h0
  rw [sqNorm_eq G F hf, mul_add]
  exact h.trans (add_le_add
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (between_nonneg G F f))
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (within_nonneg G F f)))

/-! ### The loss of the half-step with a holonomy: the inequality of the open statement

`YMGap/LossContraction.lean` states the open statement for a word `W` with `C(t) = ⟪z, E_t z⟫` and the losses
`D_k = C(ks) − C((k+1)s)`: `D_{m+1} ≤ κ D_m`. Here the time step is two half-steps, `E_s = M²` with `M` the
half-step with a holonomy, so `C(ks) = ‖M^k f‖²` and `D_k = loss (M^k f)`. The ground space (the constants) drops
out, as there (Ward). -/

/-- The pairing of two observables of the class and its holonomy. -/
def pair (f h : ι → G.El → ℝ) : ℝ := ∑ j, F.mass j * ∫ g, f j g * h j g ∂G.probHaar

/-- The mean of an observable over the classes and the holonomy (not normalised by the total mass). -/
def wmean (f : ι → G.El → ℝ) : ℝ := ∑ j, F.mass j * classMean G f j

/-- **The loss of one half-step**: the square norm before minus the square norm after. -/
def loss (β : ℝ) (f : ι → G.El → ℝ) : ℝ := sqNorm G F f - sqNorm G F (holonomyStep G F β f)

lemma sqNorm_nonneg (f : ι → G.El → ℝ) : 0 ≤ sqNorm G F f :=
  Finset.sum_nonneg fun j _ => mul_nonneg (F.mass_pos j).le (integral_nonneg fun _ => sq_nonneg _)

lemma pair_self (f : ι → G.El → ℝ) : pair G F f f = sqNorm G F f :=
  Finset.sum_congr rfl fun j _ => by
    congr 1
    exact integral_congr_ae (Filter.Eventually.of_forall fun g => (sq (f j g)).symm)

lemma integral_sq_add_mul {φ ψ : G.El → ℝ} (hφ : Continuous φ) (hψ : Continuous ψ) (t : ℝ) :
    ∫ y, (φ y + t * ψ y) ^ 2 ∂G.probHaar
      = ∫ y, φ y ^ 2 ∂G.probHaar + 2 * t * ∫ y, φ y * ψ y ∂G.probHaar
        + t ^ 2 * ∫ y, ψ y ^ 2 ∂G.probHaar := by
  have i1 : Integrable (fun y => φ y ^ 2) G.probHaar := integrable_of_continuous G (hφ.pow 2)
  have i2 : Integrable (fun y => 2 * t * (φ y * ψ y)) G.probHaar :=
    (integrable_of_continuous G (hφ.mul hψ)).const_mul _
  have i3 : Integrable (fun y => t ^ 2 * ψ y ^ 2) G.probHaar :=
    (integrable_of_continuous G (hψ.pow 2)).const_mul _
  have e : (fun y => (φ y + t * ψ y) ^ 2)
      = (fun y => φ y ^ 2) + (fun y => 2 * t * (φ y * ψ y)) + fun y => t ^ 2 * ψ y ^ 2 := by
    funext y
    simp only [Pi.add_apply]
    ring
  rw [e, integral_add' (i1.add i2) i3, integral_add' i1 i2, integral_const_mul, integral_const_mul]

lemma sqNorm_add_mul {f h : ι → G.El → ℝ} (hf : ∀ j, Continuous (f j)) (hh : ∀ j, Continuous (h j))
    (t : ℝ) :
    sqNorm G F (fun j y => f j y + t * h j y)
      = sqNorm G F f + 2 * t * pair G F f h + t ^ 2 * sqNorm G F h := by
  unfold sqNorm pair
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_sq_add_mul G (hf j) (hh j) t]
  ring

/-- The Cauchy–Schwarz inequality of the pairing. -/
theorem pair_sq_le {f h : ι → G.El → ℝ} (hf : ∀ j, Continuous (f j)) (hh : ∀ j, Continuous (h j)) :
    pair G F f h ^ 2 ≤ sqNorm G F f * sqNorm G F h := by
  have key := sq_le_mul_of_quadratic_nonneg (A := sqNorm G F h) (B := pair G F f h)
    (C := sqNorm G F f) (sqNorm_nonneg G F h) (fun t => by
      have h0 := sqNorm_nonneg G F (fun j y => f j y + -t * h j y)
      rw [sqNorm_add_mul G F hf hh (-t)] at h0
      linarith [h0, (by ring : (-t) ^ 2 = t ^ 2)])
  rw [mul_comm]
  exact key

lemma sqNorm_add_const {f : ι → G.El → ℝ} (hf : ∀ j, Continuous (f j)) (a : ℝ) :
    sqNorm G F (fun j y => f j y + a)
      = sqNorm G F f + 2 * a * wmean G F f + a ^ 2 * ∑ j, F.mass j := by
  have h := sqNorm_add_mul G F hf (h := fun _ _ => (1 : ℝ)) (fun _ => continuous_const) a
  have e1 : (fun (j : ι) (y : G.El) => f j y + a * 1) = fun j y => f j y + a := by
    funext j y
    ring
  have e2 : pair G F f (fun _ _ => (1 : ℝ)) = wmean G F f := by
    unfold pair wmean classMean
    simp
  have e3 : sqNorm G F (fun (_ : ι) (_ : G.El) => (1 : ℝ)) = ∑ j, F.mass j := by
    unfold sqNorm
    simp
  rw [e1, e2, e3] at h
  exact h

lemma continuous_holonomyStep (β : ℝ) {f : ι → G.El → ℝ} (hf : ∀ j, Continuous (f j)) (i : ι) :
    Continuous (holonomyStep G F β f i) :=
  (continuous_linkStep G β (continuous_stepAt G F hf i)).div_const _

lemma holonomyStep_eq_sum (β : ℝ) {f : ι → G.El → ℝ} (hf : ∀ j, Continuous (f j)) (i : ι) (g : G.El) :
    holonomyStep G F β f i g = ∑ j, F.walk.P i j * (linkStep G β (f j) g / linkZ G β) := by
  show linkStep G β (fun y => ∑ j, F.walk.P i j * f j y) g / linkZ G β = _
  rw [linkStep_sum G β Finset.univ (fun j y => F.walk.P i j * f j y)
    (fun j => continuous_const.mul (hf j)), Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [linkStep_const_mul, mul_div_assoc]

lemma integral_holonomyStep_mul (β : ℝ) {f : ι → G.El → ℝ} (hf : ∀ j, Continuous (f j))
    {ψ : G.El → ℝ} (hψ : Continuous ψ) (i : ι) :
    ∫ g, holonomyStep G F β f i g * ψ g ∂G.probHaar
      = ∑ j, F.walk.P i j / linkZ G β * ∫ g, linkStep G β (f j) g * ψ g ∂G.probHaar := by
  have e : (fun g => holonomyStep G F β f i g * ψ g)
      = fun g => ∑ j, F.walk.P i j / linkZ G β * (linkStep G β (f j) g * ψ g) := by
    funext g
    rw [holonomyStep_eq_sum G F β hf i g, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hi : ∀ j ∈ (Finset.univ : Finset ι),
      Integrable (fun g => F.walk.P i j / linkZ G β * (linkStep G β (f j) g * ψ g)) G.probHaar :=
    fun j _ => (integrable_of_continuous G ((continuous_linkStep G β (hf j)).mul hψ)).const_mul _
  rw [e, integral_finsetSum _ hi]
  exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _

/-- **The half-step with a holonomy is symmetric** for the pairing: detailed balance of the walk on the classes
and symmetry of the one-link step. -/
theorem pair_holonomyStep (β : ℝ) {f h : ι → G.El → ℝ} (hf : ∀ j, Continuous (f j))
    (hh : ∀ j, Continuous (h j)) :
    pair G F (holonomyStep G F β f) h = pair G F f (holonomyStep G F β h) := by
  have hL : pair G F (holonomyStep G F β f) h
      = ∑ i, ∑ j, F.mass i * F.walk.P i j / linkZ G β
          * ∫ g, linkStep G β (f j) g * h i g ∂G.probHaar :=
    Finset.sum_congr rfl fun i _ => by
      rw [integral_holonomyStep_mul G F β hf (hh i) i, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
  have hR : pair G F f (holonomyStep G F β h)
      = ∑ j, ∑ i, F.mass j * F.walk.P j i / linkZ G β
          * ∫ g, linkStep G β (f j) g * h i g ∂G.probHaar :=
    Finset.sum_congr rfl fun j _ => by
      have e : (fun g => f j g * holonomyStep G F β h j g)
          = fun g => holonomyStep G F β h j g * f j g := by
        funext g
        ring
      rw [e, integral_holonomyStep_mul G F β hh (hf j) j, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have s := linkStep_symm G β (hf j) (hh i)
      have s' : ∫ g, linkStep G β (h i) g * f j g ∂G.probHaar
          = ∫ g, linkStep G β (f j) g * h i g ∂G.probHaar := by
        rw [← s]
        exact integral_congr_ae (Filter.Eventually.of_forall fun g => mul_comm _ _)
      rw [s']
      ring
  rw [hL, hR, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have hb : F.mass i * F.walk.P i j = F.mass j * F.walk.P j i := F.walk.balance i j
  rw [hb]

/-- **Ward: the half-step with a holonomy keeps the constants.** -/
lemma holonomyStep_add_const {β : ℝ} (hβ : 0 ≤ β) {f : ι → G.El → ℝ} (hf : ∀ j, Continuous (f j))
    (a : ℝ) (i : ι) (g : G.El) :
    holonomyStep G F β (fun j y => f j y + a) i g = holonomyStep G F β f i g + a := by
  have e : (fun y => F.walk.step (fun j => f j y + a) i)
      = fun y => F.walk.step (fun j => f j y) i - (-a) := by
    funext y
    rw [F.walk.step_add_const (fun j => f j y) a i]
    ring
  show linkStep G β (fun y => F.walk.step (fun j => f j y + a) i) g / linkZ G β
    = linkStep G β (fun y => F.walk.step (fun j => f j y) i) g / linkZ G β + a
  rw [e, linkStep_sub_const G β (continuous_stepAt G F hf i) (-a) g,
    div_add' _ _ _ (linkZ_pos G hβ).ne']
  congr 1
  ring

lemma classMean_holonomyStep {β : ℝ} (hβ : 0 ≤ β) {f : ι → G.El → ℝ} (hf : ∀ j, Continuous (f j))
    (i : ι) : classMean G (holonomyStep G F β f) i = F.walk.step (classMean G f) i := by
  show ∫ g, linkStep G β (fun y => F.walk.step (fun j => f j y) i) g / linkZ G β ∂G.probHaar = _
  rw [integral_div, integral_linkStep G β (continuous_stepAt G F hf i), integral_stepAt G F hf i,
    mul_div_cancel_left₀ _ (linkZ_pos G hβ).ne']

/-- The half-step keeps the mean over the classes and the holonomy. -/
lemma wmean_holonomyStep {β : ℝ} (hβ : 0 ≤ β) {f : ι → G.El → ℝ} (hf : ∀ j, Continuous (f j)) :
    wmean G F (holonomyStep G F β f) = wmean G F f :=
  calc wmean G F (holonomyStep G F β f) = ∑ i, F.mass i * F.walk.step (classMean G f) i :=
        Finset.sum_congr rfl fun i _ => by rw [classMean_holonomyStep G F hβ hf i]
    _ = wmean G F f := F.walk.wsum_step (classMean G f)

/-- **Ward: the constants drop out of the loss.** -/
lemma loss_add_const {β : ℝ} (hβ : 0 ≤ β) {f : ι → G.El → ℝ} (hf : ∀ j, Continuous (f j)) (a : ℝ) :
    loss G F β (fun j y => f j y + a) = loss G F β f := by
  have e : holonomyStep G F β (fun j y => f j y + a) = fun j y => holonomyStep G F β f j y + a := by
    funext j y
    exact holonomyStep_add_const G F hβ hf a j y
  unfold loss
  rw [e, sqNorm_add_const G F hf a, sqNorm_add_const G F (continuous_holonomyStep G F β hf) a,
    wmean_holonomyStep G F hβ hf]
  ring

/-- **The loss contracts at every half-step, for every observable of the class and its holonomy.** With the
bound of Ramanujan and Deligne, the loss of each step is at most `max (4q/(q+1)²) (1 − e^{−2β}/linkZ β)²` times the
loss of the step before. Nothing is subtracted from the observable. This is the inequality that
`WordLossContraction` asks of the mixed theory, for the gauge field on the lattice classes with no spatial
plaquette. -/
theorem holonomyStep_loss_le [Nonempty ι] {β : ℝ} (hβ : 0 ≤ β) (hR : F.Ramanujan)
    {f : ι → G.El → ℝ} (hf : ∀ j, Continuous (f j)) :
    loss G F β (holonomyStep G F β f)
      ≤ max F.kappa ((1 - Real.exp (-(2 * β)) / linkZ G β) ^ 2) * loss G F β f := by
  have hT : 0 < ∑ j, F.mass j := Finset.sum_pos (fun j _ => F.mass_pos j) Finset.univ_nonempty
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = -(wmean G F f) / ∑ j, F.mass j := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ι → G.El → ℝ, v = fun j y => f j y + a := ⟨_, rfl⟩
  have hvc : ∀ j, Continuous (v j) := by
    intro j
    rw [hv]
    exact (hf j).add continuous_const
  have hv0 : ∑ j, F.mass j * classMean G v j = 0 := by
    have e : ∀ j, classMean G v j = classMean G f j + a := by
      intro j
      rw [hv]
      unfold classMean
      rw [integral_add (integrable_of_continuous G (hf j)) (integrable_const _), integral_const_prob]
    have e' : ∑ j, F.mass j * classMean G v j = wmean G F f + a * ∑ j, F.mass j := by
      unfold wmean
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [e j]; ring
    rw [e', ha, div_mul_cancel₀ _ hT.ne']
    ring
  have e1 : loss G F β f = loss G F β v := by rw [hv, loss_add_const G F hβ hf a]
  have hMv : holonomyStep G F β v = fun j y => holonomyStep G F β f j y + a := by
    rw [hv]
    funext j y
    exact holonomyStep_add_const G F hβ hf a j y
  have e2 : loss G F β (holonomyStep G F β f) = loss G F β (holonomyStep G F β v) := by
    rw [hMv, loss_add_const G F hβ (continuous_holonomyStep G F β hf) a]
  rw [e1, e2]
  have hMvc := continuous_holonomyStep G F β hvc
  have hMMvc := continuous_holonomyStep G F β hMvc
  have h1 := holonomyStep_contracts G F hβ hR hvc hv0
  have hcs : sqNorm G F (holonomyStep G F β v) ^ 2
      ≤ sqNorm G F v * sqNorm G F (holonomyStep G F β (holonomyStep G F β v)) := by
    have h := pair_sq_le G F hvc hMMvc
    have e : pair G F v (holonomyStep G F β (holonomyStep G F β v))
        = sqNorm G F (holonomyStep G F β v) := by
      rw [← pair_holonomyStep G F β hvc hMvc, pair_self]
    rwa [e] at h
  have hκ1 : max F.kappa ((1 - Real.exp (-(2 * β)) / linkZ G β) ^ 2) ≤ 1 :=
    max_le F.kappa_le_one (pow_le_one₀ (ell_mem G hβ).1 (ell_mem G hβ).2.le)
  exact Walk.gap_form_of_sq (sqNorm_nonneg G F v) (sqNorm_nonneg G F _) (sqNorm_nonneg G F _) hκ1 h1 hcs

/-! ### Level 167, with no hypothesis -/

/-- **At level 167, norm 2: every observable of the fifteen classes and a holonomy contracts**, by
`max (8/9) (1 − e^{−2β}/linkZ β)²` at every half-step. No hypothesis. -/
theorem level167_two_holonomy {β : ℝ} (hβ : 0 ≤ β) {f : Fin 15 → G.El → ℝ} (hf : ∀ j, Continuous (f j))
    (h0 : ∑ j, level167_two.mass j * classMean G f j = 0) :
    sqNorm G level167_two (holonomyStep G level167_two β f)
      ≤ max (8 / 9) ((1 - Real.exp (-(2 * β)) / linkZ G β) ^ 2) * sqNorm G level167_two f := by
  have h := holonomyStep_contracts G level167_two hβ level167_two_ramanujan hf h0
  have e : level167_two.kappa = 8 / 9 := by
    unfold HalfStepFamily.kappa
    simp [level167_two]
    norm_num
  rwa [e] at h

/-- **At level 167, norm 3**: the same with `3/4`. No hypothesis. -/
theorem level167_three_holonomy {β : ℝ} (hβ : 0 ≤ β) {f : Fin 15 → G.El → ℝ} (hf : ∀ j, Continuous (f j))
    (h0 : ∑ j, level167_three.mass j * classMean G f j = 0) :
    sqNorm G level167_three (holonomyStep G level167_three β f)
      ≤ max (3 / 4) ((1 - Real.exp (-(2 * β)) / linkZ G β) ^ 2) * sqNorm G level167_three f := by
  have h := holonomyStep_contracts G level167_three hβ level167_three_ramanujan hf h0
  have e : level167_three.kappa = 3 / 4 := by
    unfold HalfStepFamily.kappa
    simp [level167_three]
    norm_num
  rwa [e] at h

/-- **At level 167, norm 2: the loss of every observable of the fifteen classes and a holonomy contracts** by
`max (8/9) (1 − e^{−2β}/linkZ β)²` at every half-step: the inequality of `WordLossContraction`, with no
hypothesis. -/
theorem level167_two_holonomy_loss {β : ℝ} (hβ : 0 ≤ β) {f : Fin 15 → G.El → ℝ}
    (hf : ∀ j, Continuous (f j)) :
    loss G level167_two β (holonomyStep G level167_two β f)
      ≤ max (8 / 9) ((1 - Real.exp (-(2 * β)) / linkZ G β) ^ 2) * loss G level167_two β f := by
  have h := holonomyStep_loss_le G level167_two hβ level167_two_ramanujan hf
  have e : level167_two.kappa = 8 / 9 := by
    unfold HalfStepFamily.kappa
    simp [level167_two]
    norm_num
  rwa [e] at h

/-- **At level 167, norm 3**: the same with `3/4`. No hypothesis. -/
theorem level167_three_holonomy_loss {β : ℝ} (hβ : 0 ≤ β) {f : Fin 15 → G.El → ℝ}
    (hf : ∀ j, Continuous (f j)) :
    loss G level167_three β (holonomyStep G level167_three β f)
      ≤ max (3 / 4) ((1 - Real.exp (-(2 * β)) / linkZ G β) ^ 2) * loss G level167_three β f := by
  have h := holonomyStep_loss_le G level167_three hβ level167_three_ramanujan hf
  have e : level167_three.kappa = 3 / 4 := by
    unfold HalfStepFamily.kappa
    simp [level167_three]
    norm_num
  rwa [e] at h

end YangMills.ClassHolonomy
