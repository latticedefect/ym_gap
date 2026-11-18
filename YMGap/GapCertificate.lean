import YMGap.PhaseGap
import YMGap.RicciFlow
import YMGap.SpectralTriple
import YMGap.KreinPencil
import YMGap.LatticeClasses

/-!
# Certificates: the photon's payment, the Bochner form, the commutator sum rule, the spectral triple (2026-11-17)

Tom, 2026-11-17: "so we need certifactes of words it seems"; "A sum rule that words satisfy and a free massless
field's words do not.. isn't this non communicative algebra of e spectral geometry of the caylel dixson"; "yeah and
the spectral tripple"; on my remark that there was no Riemannian geometry at the pin: "we define have riemannan
geometry if you look"; "maybe check the rh-lean repo".

## The certificate, in the form of the record (restated the same day)

Tom, on "a sum rule that words satisfy and a free massless field's words do not": "don't be so quick there is a lot
of differnece between the two"; "rh the photon is no words.. mass has words the gap defect in colour"; "Yes,
restate it". The phrase about a free massless field's words was an earlier reading of mine, which the plan itself
marks as not in the record; the photon has no words to compare against.

**The pole-paid form.** A pencil `P(u)`, a photon part `φ(u)` and a payment `c`, with

  `P(u) + c · φ(u)² = Σ_k a_k · l_k(u)²`,  `a_k ≥ 0`,

for every `u` (`PolePaid`). The term added is the photon's alone. A word is a `u` with no photon part, and for a
word the pencil is a sum of squares (`PolePaid.word`); a vector with a negative pencil has a photon part
(`PolePaid.photon_ne_zero`). In the terms of the certificate track: the sum rule is `φ(u) = 0`, the completion is
the photon's payment, the lift is the sum of squares.

**It has an instance: the walk of the lattice classes.** `classPencil F m u = 4q Σ m u² − Σ m (Bu)²`,
`classPhoton m u = Σ m u`. **`certificate_identity`**: the identity inside
`HalfStepFamily.ramanujan_of_certificate`, stated for every observable:
`N (T · P(u) + (q − 1)² φ(u)²) = Σ a_k (Σ_i V_ki u_i)²`. **`polePaid_of_certificate`**: so a certificate of the
family is a pole-paid certificate with payment `(q − 1)²/T`. **`level167_two_polePaid`**: at level 167, norm 2, with
the kernel-checked certificate `cert167`, no hypothesis. **`classPencil_const`**: on the constants the pencil is
`−(q − 1)² Σ m`: the photon is the one direction below zero, and `(q − 1)²` is minus four times the determinant of
the pencil's metric at the pole (`WilsonPencil.vacuum_metric`). **`photon_pays_exactly`**: with `T = Σ m` the
payment cancels it exactly; the sum of squares vanishes on the photon. `level167_photon_pencil`: at 167 it is `−83`.

**The payment and the constant of the Poincaré inequality** (Tom: "perfect chase that"). With
`A u = (q + 1)u − Bu` (at norm 2, the thesis's `D² = 3 − B₂`) and `s² = q`:

* `classPencil_eq`: `P(u) = 2(q + 1)⟪u, A u⟫ − ‖A u‖² − (q − 1)²‖u‖²`. The payment is the coefficient of the
  square norm. `payment_factor`: `(q − 1)² = (√q − 1)²(√q + 1)²`, the product of the two edges `g₋`, `g₊` of the band
  in which `A` lies on the words.
* **`poincare_identity`**: `P(u) + ‖(A − g₋)u‖² = 4√q (⟪u, A u⟫ − g₋‖u‖²)`, for every observable: the pencil and one
  perfect square are the Poincaré form with the constant `g₋ = (√q − 1)²`.
* **`gapForm_identity`**: `‖A u‖² − g₋⟪u, A u⟫ = (1 + g₋/4√q)‖(A − g₋)u‖² + (g₋/4√q)·P(u)`: the gap form of
  section 1 is squares plus the pencil.
* `word_poincare`, `word_gapForm`: so a pole-paid certificate is, with one more perfect square, a certificate of
  the Poincaré inequality and of the gap form on words. **`level167_two_word_poincare`**,
  **`level167_two_word_gapForm`**: at level 167, with the constant `(√2 − 1)²`, no hypothesis.

The inequality itself is in the record from the bound of Ramanujan (`HalfStepFamily.poincare`, the same constant
over `q + 1`); what is new is the identity with its squares, and that the payment is `g₋ g₊`. The constant `g₋` is
the one the Ricci form supplies on the gauge group (`sum_sq_second_ge`), and under scaling it tends to the curvature
gap of the plane, `(√(e^h) − 1)²/h² → ¼` (`LadderGap.tree_gap_scaling`). Not shown: that `g₋` is a Ricci curvature
of anything. It has that role in two places.

**On their chamber.** `PaidAt V ℓ w`: `pencil V ℓ w u + (1 − w²)|⟪Ω, u⟫|² ≥ 0` for every vector
(`KreinPencil.contractsAt_iff_pencil_paid`). `vacuum_pays_exactly`: on the vacuum the payment cancels the pencil.
`ConstructedPolePaid`, **`constructedBlockContraction_iff_polePaid`**, **`jointExistenceWithGap_of_polePaid`**. For
the Wilson theory it is the one-scale inequality, open: no sum of squares is exhibited there.

The rest of this file is the same statement with no vacuum term (the gap form), the Bochner form of a certificate
and the commutator identity. The curvature term of that identity is zero when the bracket vanishes, as the photon
carries no word. On the class walk the payment is joined to the constant of the Poincaré inequality by the
identities above; an identification of that constant with a curvature is not shown.

## Where this comes from

`PLAN.md` §2 H and Line C (C1–C4): the certificate track, not started before this file. Its open input (C4) is
"an exact sum rule that words satisfy and a free massless field's words do not". The record already holds the
pieces this file joins.

* **The gap form.** `SecondDifference.GapAbove V ℓ κ`: `κ‖u‖² − (1 + κ)‖e^{−ℓH}u‖² + ‖e^{−2ℓH}u‖² ≥ 0` for every
  vector, no vacuum subtracted. With `A = 1 − e^{−2ℓH}` it reads `‖A u‖² ≥ (1 − κ)⟪u, A u⟫` (`gapAbove_iff_gapForm`
  below): the energy of the energy dominates the energy.
* **The spectral triple.** `SpectralTriple.lean`: in the vacuum's frame `λ − (step)` is `d*d` for the incidence
  differential `d` on pairs of slices (`energy_eq`, `sliceEnergy_eq`), the commutator of `d` with a function is its
  jump (`d_mul`), and the gap is a Poincaré inequality for the jump energy (`slice_gap_iff_poincare`; proved in
  every finite volume, `TripleRatio.slice_poincare`).
* **Certificates that exist.** On the walk of the lattice classes the bound of Ramanujan is proved from a
  certificate, `HalfStepFamily.ramanujan_of_certificate` (`LatticeClasses.lean`): the pencil form plus the pole
  term, `N(T(4qM − BᵀMB) + (q − 1)² m mᵀ)`, is a sum of squares `Σ a_k v_k v_kᵀ`, entry by entry; `(q − 1)²` is
  minus four times the determinant of the pencil's metric at the pole (`WilsonPencil.vacuum_metric`). Its chamber
  form is `KreinPencil.contractsAt_iff_pencil_paid` ("pole-paid positivity"). rh-lean has the same certificate as an
  exact `LDLᵀ` (`intake/raw/plans_2026-11-01/ricci_brandt/DelignePSD167Kernel.lean`).
* **Riemannian geometry.** It is there, in three places; `RicciFlow.lean`'s remark "no Riemannian geometry of the
  group at the pin", which I repeated to Tom, is too strong.
  - Their library has the geometry of the gauge group in algebraic form: the Lie algebra and its bracket
    (`YM/Gauge/Lie.lean`), the colours with their metric, `ad` and the exponential (`Colors.lean`: `Color`, `ad`,
    `lieExp`), `ad_jacobi`, **`ad_skew`** (the metric is invariant), `minusKilling_sq`
    (`−tr ad_x² = Σ ‖[x, eᵢ]‖²`) and `trace_adjoint` (`Casimir.lean`), the analytic exponential chart
    (`Chart.lean`: `plog`, `splitDiff`), and iterated left derivatives of a function of the lattice field
    (`YM/RG/Masks.lean`: `increment`, `leftDerivs`). `RicciFlow.ricciForm` is `¼ Σ ‖[x, eᵢ]‖²`, and the group is
    Einstein (`ricciForm_eq`).
  - Mathlib at this pin has Riemannian metrics (`Mathlib/Geometry/Manifold/Riemannian/`) and covariant derivatives
    with torsion and metric compatibility (`.../VectorBundle/CovariantDerivative/`), and the Lie algebra of a Lie
    group (`GroupLieAlgebra.lean`).
  - This folder has curvature and a gap from it: `LadderGap.lean` (Tom, 2026-11-15, on the Bolza surfaces and the
    `(2,3,n)` ladder). The Gaussian curvature from the Riemann tensor, on OpenAI's own definitions
    (`OAI/Geometry/IsometricImmersion/Metric.lean`, Christoffel symbols; `gaussianCurvature_hyperbolic`), Liouville's
    formula (`halfPlane_curvature`), Gauss–Bonnet for the triangle (`gaussBonnet_triangle`), and the gap
    `|K|/4` (`mckean_halfplane`, `ladder_massGap`), which is zero at the flat rung `n = 6` (`ladderGap_six`). Its
    proof is a certificate of the kind meant here: `hardy_halfline` completes the square against `√y`, the vacuum of
    that problem.
  - rh-lean has the Ricci operator of the Brandt graph, from the thesis: `intake/raw/plans_2026-11-01/ricci_brandt/`
    (`RicciClip.lean`: the flow `x ↦ x − dt·Hx`, `H = (3 − B)D`, converging to the photon line at the rate of the gap;
    `Ricci167.lean`: the gap `3 − 2√2` discharged from the sealed certificate; `QuadBound.lean`: a bound on the
    eigenvalues off the photon is a bound on the quadratic form; `RicciFlowMassGap.lean`). `H` on the vertices is the
    `D² = 3 − B₂` of the thesis's Brandt-graph triple. And the compact rungs of the ladder (Tom: "bolza, brings
    curve"): sealed `RH.TriangleFamily` (`isHyperbolic_bring`, `groupArea_bring`: `(2,4,5)` has area `π/10`;
    `bring_riemann_hurwitz`: `120 · π/10 = 4π(4 − 1)`; `isHyperbolic_klein`; `triangle_geometric_limit`: the
    `(2,3,n)` kernels against the modular one as `n → ∞`) and `RH.RHCurves` (`bolza_tri`: `(2,3,8)` in
    `GL₂(𝔽₃)`; the Bolza curve's point counts and `bolza_hasse_weil`); notes
    `intake/raw/plans_2026-11-03/triangle_family/NOTES.md`. Another pin; cited, not imported.

## What is here

**1. The class.**

* `GapForm 𝕜 A ρ`: `ρ ⟪u, A u⟫ ≤ ‖A u‖²` for every `u`.
* `Certified 𝕜 A ρ`: a sum rule and two signs. Functions `S`, `R` of the vector with `‖A u‖² = S u + R u`, `S ≥ 0`
  and `R u ≥ ρ ⟪u, A u⟫`. `gapForm_of_certified`. **`certified_iff`**: as an existence statement it is the gap form
  and no more. Content comes from a particular `S`, `R`, as with `HeckeStep.contractsAt_of_intertwiner`.
* **`Bochner 𝕜 A d hess curv ρ`**: the particular form. A differential `d` into a second space with
  `⟪u, A u⟫ = ‖d u‖²` (`A = d*d`: the spectral triple's `energy_eq`), a sum rule
  `‖A u‖² = ‖hess u‖² + ⟪d u, curv (d u)⟫` (Bochner's identity: the square of the Laplacian is the square of the
  second differential plus a curvature term on the pairs), and `curv ≥ ρ`. `Bochner.certified`,
  **`Bochner.gapForm`**. This is Lichnerowicz's argument with the spaces left abstract.
* **`gapForm_sum_perturbed`**, `gapForm_sum`: for `A = Σᵢ Aᵢ`, each `Aᵢ` with the gap form at `ρ`, the sum has it at
  `ρ − ε` when the cross terms `Σ_{i ≠ j} ⟪Aᵢ u, Aⱼ u⟫` are at least `−ε ⟪u, A u⟫`; at `ρ` when every cross term is
  nonnegative. The number of terms does not enter. This is the skeleton of the curvature criterion: for a product
  the cross terms are squares of mixed second derivatives, and a potential adds its Hessian to them.

**2. The commutator sum rule, at a point, on their gauge group.**

* `ad_antisymm`: `[x, y] = −[y, x]` (from `colorMat_ad`).
* **`sum_sq_second`**: let `v` be the gradient of a function at a point and `Hs x y` its second derivatives along
  `x` then `y`, with `Hs x y − Hs y x = ⟪[x, y], v⟫` (two derivatives along the group commute up to the derivative
  along the bracket). Then over the standard basis
  `Σᵢⱼ Hs(eᵢ, eⱼ)² = Σᵢⱼ (symmetric part)² + ricciForm G v`. The curvature term is exactly the antisymmetric part
  of the second derivatives. **`sum_sq_second_ge`**: for a simple group, `Σᵢⱼ Hs(eᵢ, eⱼ)² ≥ ricci G · ‖v‖²`.
  **`ricciForm_eq_zero_of_commutative`**: if the bracket vanishes the term is zero. This is the sum rule a
  commutative theory does not have.

**3. The spectral triple.** For the finite triple of `SpectralTriple.lean`, with `frameA f = λ f − (step f)` in the
frame of `Ω`: **`frameA_energy`** (`Σ Ω² f · A f = energy f`: the first field of `Bochner`), **`frameA_eq_div`**
(`Ω² · A f = −Σ_y cond · d f`: `A` is minus the divergence of `d f`), `frameA_sq` (so `Σ Ω² (A f)²` is the sum over
slices of the squared divergence over `Ω²`). A Bochner certificate on the triple is an expression of that sum as a
square plus a curvature term on the pairs.

**4. The door.** `stepA V ℓ u = u − e^{−2ℓH}u`. **`gapAbove_iff_gapForm`**: `GapAbove V ℓ κ ↔ GapForm ℂ (stepA V ℓ)
(1 − κ)`. `ConstructedCertificate`: for every `Final`, a certificate of the step of its limit.
**`constructedCertificate_iff`**: it is `OneScaleGap`. **`jointExistenceWithGap_of_certificate`**.

## What this is not

No certificate is exhibited for the Wilson theory. `ConstructedCertificate` is equivalent to `OneScaleGap`
(`constructedCertificate_iff`), so the door adds a form, not a weaker statement. What would make it a proof is a
`Bochner` datum for their step, and three things are missing for that.

* **The identity on functions.** `sum_sq_second` is at one point and takes the commutation of the two derivatives
  as its hypothesis. That their `leftDerivs` satisfy it (increments on one link commute up to the bracket), and the
  integration by parts against Haar measure that turns the pointwise identity into `‖A f‖² = …`, are not proved here.
* **The step is a product, not a sum.** `gapForm_sum` is for an additive `A` (a generator); their step is
  `D · kin · D` with `kin` a product over the links, for which the statement of this kind is
  `TensorContraction`/`SliceTensor.norm_prodOp_le`. With the plaquettes on, the cross terms carry the Hessian of the
  potential, of size `β`, against a curvature `ricci G / β` per link in the action's metric
  (`RicciFlow.curvature_anti`): the criterion closes only at strong coupling (`β < 1/12` for SU(2) in the
  literature), and their reference coupling is above `6.5·10⁵`.
* **The triple's certificate.** Part 3 states what has to be decomposed and does not decompose it.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills

open YM YM.Spec YM.OPE YM.OPE.Orbits YM.Boundary
open Function Set MeasureTheory Filter
open scoped Topology NNReal InnerProductSpace

namespace GapCertificate

/-! ## 0. The pole-paid certificate, and the class walk as its instance -/

section PolePaid

/-- **A pole-paid certificate.** The pencil plus the photon's payment is a sum of squares with nonnegative
weights, for every vector. -/
def PolePaid {E : Type*} (pencil photon : E → ℝ) (c : ℝ) : Prop :=
  ∃ (r : ℕ) (a : Fin r → ℝ) (l : Fin r → E → ℝ), (∀ k, 0 ≤ a k) ∧
    ∀ u, pencil u + c * photon u ^ 2 = ∑ k, a k * l k u ^ 2

variable {E : Type*} {pencil photon : E → ℝ} {c : ℝ}

/-- The pencil with the photon's payment is nonnegative on every vector. -/
theorem PolePaid.paid (h : PolePaid pencil photon c) (u : E) : 0 ≤ pencil u + c * photon u ^ 2 := by
  obtain ⟨r, a, l, ha, hsum⟩ := h
  rw [hsum u]
  exact Finset.sum_nonneg fun k _ => mul_nonneg (ha k) (sq_nonneg _)

/-- **A word has no photon part, and its pencil is nonnegative.** -/
theorem PolePaid.word (h : PolePaid pencil photon c) {u : E} (hu : photon u = 0) : 0 ≤ pencil u := by
  have h1 := h.paid u
  rw [hu] at h1
  simpa using h1

/-- **Only the photon is below zero**: a vector with a negative pencil has a photon part. -/
theorem PolePaid.photon_ne_zero (h : PolePaid pencil photon c) {u : E} (hneg : pencil u < 0) :
    photon u ≠ 0 :=
  fun h0 => absurd (h.word h0) (not_le.mpr hneg)

end PolePaid

section ClassWalk

variable {n : ℕ} (F : HalfStepFamily (Fin n)) (m : Fin n → ℕ)

/-- The pencil of the walk of the classes: `4q Σ m u² − Σ m (Bu)²`. -/
def classPencil (u : Fin n → ℝ) : ℝ :=
  4 * (F.q : ℝ) * ∑ i, (m i : ℝ) * u i ^ 2 - ∑ i, (m i : ℝ) * (∑ j, (F.count i j : ℝ) * u j) ^ 2

/-- The photon part of an observable of the classes: `Σ m u`. -/
def classPhoton (u : Fin n → ℝ) : ℝ := ∑ i, (m i : ℝ) * u i

/-- **The certificate identity, for every observable.** The identity inside
`HalfStepFamily.ramanujan_of_certificate`, before the photon part is set to zero. -/
theorem certificate_identity {r : ℕ} (T N : ℤ) (a : Fin r → ℤ) (V : Fin r → Fin n → ℤ)
    (entry : ∀ i j : Fin n,
      N * (T * (4 * (F.q : ℤ) * (if i = j then (m i : ℤ) else 0)
            - ∑ k, (m k : ℤ) * (F.count k i : ℤ) * (F.count k j : ℤ))
          + ((F.q : ℤ) - 1) ^ 2 * ((m i : ℤ) * (m j : ℤ)))
        = ∑ k, a k * V k i * V k j)
    (u : Fin n → ℝ) :
    (N : ℝ) * ((T : ℝ) * classPencil F m u + ((F.q : ℝ) - 1) ^ 2 * classPhoton m u ^ 2)
      = ∑ k, (a k : ℝ) * (∑ i, (V k i : ℝ) * u i) ^ 2 := by
  unfold classPencil classPhoton
  rw [sum_sq_diag (fun i => (m i : ℝ)) u,
    sum_sq_linear (fun k => (m k : ℝ)) (fun k i => (F.count k i : ℝ)) u,
    sum_sq_linear (fun k => (a k : ℝ)) (fun k i => (V k i : ℝ)) u,
    sq_linear (fun i => (m i : ℝ)) u, qf_comb]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have e' : (N : ℝ) * ((T : ℝ) * (4 * (F.q : ℝ) * (if i = j then (m i : ℝ) else 0)
        - ∑ k, (m k : ℝ) * (F.count k i : ℝ) * (F.count k j : ℝ))
      + ((F.q : ℝ) - 1) ^ 2 * ((m i : ℝ) * (m j : ℝ)))
      = ∑ k, (a k : ℝ) * (V k i : ℝ) * (V k j : ℝ) := by
    exact_mod_cast entry i j
  rw [e']

/-- **A certificate of the family is a pole-paid certificate**, with the payment `(q − 1)²/T`. -/
theorem polePaid_of_certificate {r : ℕ} (T N : ℤ) (hT : 0 < T) (hN : 0 < N) (a : Fin r → ℤ)
    (ha : ∀ k, 0 ≤ a k) (V : Fin r → Fin n → ℤ)
    (entry : ∀ i j : Fin n,
      N * (T * (4 * (F.q : ℤ) * (if i = j then (m i : ℤ) else 0)
            - ∑ k, (m k : ℤ) * (F.count k i : ℤ) * (F.count k j : ℤ))
          + ((F.q : ℤ) - 1) ^ 2 * ((m i : ℤ) * (m j : ℤ)))
        = ∑ k, a k * V k i * V k j) :
    PolePaid (classPencil F m) (classPhoton m) (((F.q : ℝ) - 1) ^ 2 / (T : ℝ)) := by
  have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hTr : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  refine ⟨r, fun k => (a k : ℝ) / ((N : ℝ) * (T : ℝ)), fun k u => ∑ i, (V k i : ℝ) * u i,
    fun k => div_nonneg (by exact_mod_cast ha k) (mul_pos hNr hTr).le, fun u => ?_⟩
  have key := certificate_identity F m T N a V entry u
  have e : ∑ k, (a k : ℝ) / ((N : ℝ) * (T : ℝ)) * (∑ i, (V k i : ℝ) * u i) ^ 2 =
      (∑ k, (a k : ℝ) * (∑ i, (V k i : ℝ) * u i) ^ 2) / ((N : ℝ) * (T : ℝ)) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [e, ← key]
  field_simp

/-- **The photon is the one direction below zero**: on the constants the pencil is `−(q − 1)² Σ m`. -/
theorem classPencil_const : classPencil F m (fun _ => 1) = -((F.q : ℝ) - 1) ^ 2 * ∑ i, (m i : ℝ) := by
  unfold classPencil
  have hw : ∀ i, ∑ j, (F.count i j : ℝ) = (F.q : ℝ) + 1 := fun i => by
    have h := F.ward i
    exact_mod_cast h
  simp only [mul_one, one_pow, hw]
  rw [← Finset.sum_mul]
  ring

theorem classPhoton_const : classPhoton m (fun _ => 1) = ∑ i, (m i : ℝ) := by
  unfold classPhoton
  simp

/-- **The photon pays exactly its own deficit.** With `T = Σ m` the payment `(q − 1)²/T` cancels the pencil of
the constants: the sum of squares vanishes on the photon. -/
theorem photon_pays_exactly (T : ℝ) (hT : T = ∑ i, (m i : ℝ)) (hT0 : T ≠ 0) :
    classPencil F m (fun _ => 1) + ((F.q : ℝ) - 1) ^ 2 / T * classPhoton m (fun _ => 1) ^ 2 = 0 := by
  rw [classPencil_const, classPhoton_const, ← hT]
  have e : ((F.q : ℝ) - 1) ^ 2 / T * T ^ 2 = ((F.q : ℝ) - 1) ^ 2 * T := by
    rw [pow_two T, ← mul_assoc, div_mul_cancel₀ _ hT0]
  rw [e]
  ring

/-! ### The photon's payment and the constant of the Poincaré inequality

`A u = (q + 1) u − B u` is the photon's eigenvalue minus the half-steps (on the classes at norm 2, the thesis's
`D² = 3 − B₂`). On words its spectrum lies in the band from `g₋ = (√q − 1)²` to `g₊ = (√q + 1)²`, and the pencil is
`(A − g₋)(g₊ − A)` as a form. The payment is the product of the two edges. -/

/-- `A u = (q + 1) u − B u`. -/
def classA (u : Fin n → ℝ) (i : Fin n) : ℝ := ((F.q : ℝ) + 1) * u i - ∑ j, (F.count i j : ℝ) * u j

/-- The energy `⟪u, A u⟫` in the masses. -/
def classEnergy (u : Fin n → ℝ) : ℝ := ∑ i, (m i : ℝ) * (u i * classA F u i)

/-- The square norm in the masses. -/
def classNorm (u : Fin n → ℝ) : ℝ := ∑ i, (m i : ℝ) * u i ^ 2

/-- **The pencil in terms of `A`**: `P(u) = 2(q + 1)⟪u, A u⟫ − ‖A u‖² − (q − 1)²‖u‖²`. The photon's payment
`(q − 1)²` is the coefficient of the square norm. -/
theorem classPencil_eq (u : Fin n → ℝ) :
    classPencil F m u = 2 * ((F.q : ℝ) + 1) * classEnergy F m u - ∑ i, (m i : ℝ) * classA F u i ^ 2
      - ((F.q : ℝ) - 1) ^ 2 * classNorm m u := by
  unfold classPencil classEnergy classNorm
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold classA
  ring

/-- The payment is the product of the two edges of the band: `(q − 1)² = (√q − 1)² (√q + 1)²`, written with
`s² = q`. -/
theorem payment_factor (s : ℝ) : (s ^ 2 - 1) ^ 2 = (s - 1) ^ 2 * (s + 1) ^ 2 := by ring

private lemma sum_shift_sq (g : ℝ) (u : Fin n → ℝ) :
    ∑ i, (m i : ℝ) * (classA F u i - g * u i) ^ 2 =
      (∑ i, (m i : ℝ) * classA F u i ^ 2) - 2 * g * classEnergy F m u + g ^ 2 * classNorm m u := by
  unfold classEnergy classNorm
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **The pencil and one perfect square are the Poincaré form.** With `s² = q` and `g₋ = (s − 1)²`:
`P(u) + ‖(A − g₋)u‖² = 4s (⟪u, A u⟫ − g₋ ‖u‖²)`, for every observable. -/
theorem poincare_identity (s : ℝ) (hs : s ^ 2 = (F.q : ℝ)) (u : Fin n → ℝ) :
    classPencil F m u + ∑ i, (m i : ℝ) * (classA F u i - (s - 1) ^ 2 * u i) ^ 2 =
      4 * s * (classEnergy F m u - (s - 1) ^ 2 * classNorm m u) := by
  rw [classPencil_eq, sum_shift_sq, ← hs]
  ring

/-- **The gap form of `A` is squares plus the pencil.** With `s² = q`, `s > 0`, `g₋ = (s − 1)²`:
`‖A u‖² − g₋ ⟪u, A u⟫ = (1 + g₋/(4s)) ‖(A − g₋)u‖² + (g₋/(4s)) P(u)`. -/
theorem gapForm_identity (s : ℝ) (hs0 : 0 < s) (hs : s ^ 2 = (F.q : ℝ)) (u : Fin n → ℝ) :
    (∑ i, (m i : ℝ) * classA F u i ^ 2) - (s - 1) ^ 2 * classEnergy F m u =
      (1 + (s - 1) ^ 2 / (4 * s)) * ∑ i, (m i : ℝ) * (classA F u i - (s - 1) ^ 2 * u i) ^ 2
        + (s - 1) ^ 2 / (4 * s) * classPencil F m u := by
  have h := poincare_identity F m s hs u
  have hsq := sum_shift_sq F m ((s - 1) ^ 2) u
  have hs' : s ≠ 0 := hs0.ne'
  have hP : classPencil F m u = 4 * s * (classEnergy F m u - (s - 1) ^ 2 * classNorm m u)
      - ∑ i, (m i : ℝ) * (classA F u i - (s - 1) ^ 2 * u i) ^ 2 := by linarith
  rw [hP, hsq]
  field_simp
  ring

/-- **On a word the certificate gives the Poincaré inequality as a sum of squares**: if the pencil is pole-paid
and `u` has no photon part, `(√q − 1)² ‖u‖² ≤ ⟪u, A u⟫`. -/
theorem word_poincare {c : ℝ} (hpaid : PolePaid (classPencil F m) (classPhoton m) c) (s : ℝ) (hs0 : 0 < s)
    (hs : s ^ 2 = (F.q : ℝ)) {u : Fin n → ℝ} (hu : classPhoton m u = 0) :
    (s - 1) ^ 2 * classNorm m u ≤ classEnergy F m u := by
  have h := poincare_identity F m s hs u
  have hP := hpaid.word hu
  have hsq : 0 ≤ ∑ i, (m i : ℝ) * (classA F u i - (s - 1) ^ 2 * u i) ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have h4 : 0 ≤ 4 * s * (classEnergy F m u - (s - 1) ^ 2 * classNorm m u) := by linarith
  have h5 : 0 ≤ classEnergy F m u - (s - 1) ^ 2 * classNorm m u := by
    have h6 : (0 : ℝ) < 4 * s := by linarith
    exact (mul_nonneg_iff_of_pos_left h6).mp h4
  linarith

/-- **On a word the certificate gives the gap form of `A`**: `(√q − 1)² ⟪u, A u⟫ ≤ ‖A u‖²`. -/
theorem word_gapForm {c : ℝ} (hpaid : PolePaid (classPencil F m) (classPhoton m) c) (s : ℝ) (hs0 : 0 < s)
    (hs : s ^ 2 = (F.q : ℝ)) {u : Fin n → ℝ} (hu : classPhoton m u = 0) :
    (s - 1) ^ 2 * classEnergy F m u ≤ ∑ i, (m i : ℝ) * classA F u i ^ 2 := by
  have h := gapForm_identity F m s hs0 hs u
  have hP := hpaid.word hu
  have hsq : 0 ≤ ∑ i, (m i : ℝ) * (classA F u i - (s - 1) ^ 2 * u i) ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have hg : 0 ≤ (s - 1) ^ 2 / (4 * s) := div_nonneg (sq_nonneg _) (by linarith)
  have h1 : 0 ≤ (1 + (s - 1) ^ 2 / (4 * s)) * ∑ i, (m i : ℝ) * (classA F u i - (s - 1) ^ 2 * u i) ^ 2 :=
    mul_nonneg (by linarith) hsq
  have h2 : 0 ≤ (s - 1) ^ 2 / (4 * s) * classPencil F m u := mul_nonneg hg hP
  linarith

end ClassWalk

/-- **Level 167, norm 2: a pole-paid certificate, with no hypothesis.** The pencil of `B₂(167)` on the fifteen
classes plus the photon's payment is the sum of squares of `cert167`. -/
theorem level167_two_polePaid :
    PolePaid (classPencil level167_two mass167) (classPhoton mass167)
      (((level167_two.q : ℝ) - 1) ^ 2 / ((83 : ℤ) : ℝ)) :=
  polePaid_of_certificate level167_two mass167 83 cert167N (by norm_num) cert167N_pos cert167a
    cert167a_nonneg cert167V cert167_entry

/-- At level 167 a word of the classes, an observable with no photon part, has a nonnegative pencil. -/
theorem level167_two_word {u : Fin 15 → ℝ} (hu : classPhoton mass167 u = 0) :
    0 ≤ classPencil level167_two mass167 u :=
  level167_two_polePaid.word hu

private lemma sqrt_two_sq : Real.sqrt 2 ^ 2 = (level167_two.q : ℝ) := by
  have hq : (level167_two.q : ℝ) = 2 := by simp [level167_two]
  rw [hq]
  exact Real.sq_sqrt (by norm_num)

/-- **At level 167 the Poincaré inequality on words, from the certificate**: `(√2 − 1)² ‖u‖² ≤ ⟪u, (3 − B₂)u⟫`
for every observable of the fifteen classes with no photon part. No hypothesis. -/
theorem level167_two_word_poincare {u : Fin 15 → ℝ} (hu : classPhoton mass167 u = 0) :
    (Real.sqrt 2 - 1) ^ 2 * classNorm mass167 u ≤ classEnergy level167_two mass167 u :=
  word_poincare level167_two mass167 level167_two_polePaid (Real.sqrt 2) (Real.sqrt_pos.mpr (by norm_num))
    sqrt_two_sq hu

/-- **At level 167 the gap form on words, from the certificate**: `(√2 − 1)² ⟪u, A u⟫ ≤ ‖A u‖²`. -/
theorem level167_two_word_gapForm {u : Fin 15 → ℝ} (hu : classPhoton mass167 u = 0) :
    (Real.sqrt 2 - 1) ^ 2 * classEnergy level167_two mass167 u ≤
      ∑ i, (mass167 i : ℝ) * classA level167_two u i ^ 2 :=
  word_gapForm level167_two mass167 level167_two_polePaid (Real.sqrt 2) (Real.sqrt_pos.mpr (by norm_num))
    sqrt_two_sq hu

/-- At level 167 the photon's pencil is `−83`. -/
theorem level167_photon_pencil : classPencil level167_two mass167 (fun _ => 1) = -83 := by
  rw [classPencil_const]
  have hq : (level167_two.q : ℝ) = 2 := by simp [level167_two]
  have hs : ∑ i, (mass167 i : ℝ) = 83 := by
    have h : ∑ i, mass167 i = 83 := by decide
    exact_mod_cast h
  rw [hq, hs]
  norm_num

section ChamberPaid

variable {G : YM.Gauge} {C : YM.Family G} {S : YM.Table C.book} {V : YM.OS.Chamber S YM.timeAxis}

/-- **The pole-paid form on their chamber**: the pencil plus the vacuum's payment is nonnegative on every vector. -/
def PaidAt (V : YM.OS.Chamber S YM.timeAxis) (ℓ : ℝ≥0) (w : ℝ) : Prop :=
  ∀ u : V.H, 0 ≤ pencil V ℓ w u + (1 - w ^ 2) * ‖inner ℂ V.omega u‖ ^ 2

/-- On the vacuum the payment cancels the pencil exactly. -/
theorem vacuum_pays_exactly (hb : S.Basic) (ℓ : ℝ≥0) (w : ℝ) :
    pencil V ℓ w V.omega + (1 - w ^ 2) * ‖inner ℂ V.omega V.omega‖ ^ 2 = 0 := by
  have hnorm : ‖V.omega‖ = 1 := YM.OS.nil_norm V.GNS hb
  rw [pencil_omega hb, inner_self_eq_norm_sq_to_K, hnorm]
  simp

end ChamberPaid

/-- **The pole-paid statement for the constructed limit** (open: it is the one-scale inequality). -/
def ConstructedPolePaid : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∃ C : Family g.core, WilsonRegularity (wilsonFamily C) ∧
    ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧
      ∃ (o : Extraction.Order) (S : Table C.book) (F : Final C o S)
        (Q : Reader F.sector.derivatives F.sector.turns F.room.kernel.spin),
        (hierarchy F Q).Properties (p ∘ q) ∧
          ∃ (ℓ : ℝ≥0) (w : ℝ), 0 < ℓ ∧ 0 ≤ w ∧ w < 1 ∧ PaidAt F.α.room ℓ w

/-- The one-scale statement is the pole-paid statement. -/
theorem constructedBlockContraction_iff_polePaid : ConstructedBlockContraction ↔ ConstructedPolePaid := by
  constructor
  · intro h g hg
    obtain ⟨C, hreg, horders⟩ := h g hg
    refine ⟨C, hreg, fun p hp => ?_⟩
    obtain ⟨q, hq, o, S, F, Q, hT, ℓ, w, hℓ, hw1, hc⟩ := horders p hp
    have hc' : ContractsAt F.α.room ℓ (max w 0) := hc.mono (le_max_left _ _)
    exact ⟨q, hq, o, S, F, Q, hT, ℓ, max w 0, hℓ, le_max_right _ _, max_lt hw1 one_pos,
      (contractsAt_iff_pencil_paid F.room.kernel.laws (le_max_right _ _)).mp hc'⟩
  · intro h g hg
    obtain ⟨C, hreg, horders⟩ := h g hg
    refine ⟨C, hreg, fun p hp => ?_⟩
    obtain ⟨q, hq, o, S, F, Q, hT, ℓ, w, hℓ, hw0, hw1, hp'⟩ := horders p hp
    exact ⟨q, hq, o, S, F, Q, hT, ℓ, w, hℓ, hw1,
      (contractsAt_iff_pencil_paid F.room.kernel.laws hw0).mpr hp'⟩

/-! ## 1. The class -/

section Abstract

variable (𝕜 : Type*) [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- The gap form of `A` at the rate `ρ`: `ρ ⟪u, A u⟫ ≤ ‖A u‖²` for every `u`. -/
def GapForm (A : H → H) (ρ : ℝ) : Prop := ∀ u : H, ρ * RCLike.re (inner 𝕜 u (A u)) ≤ ‖A u‖ ^ 2

/-- **A certificate of the gap form**: a sum rule and two signs. -/
def Certified (A : H → H) (ρ : ℝ) : Prop :=
  ∃ S R : H → ℝ, (∀ u, ‖A u‖ ^ 2 = S u + R u) ∧ (∀ u, 0 ≤ S u) ∧
    ∀ u, ρ * RCLike.re (inner 𝕜 u (A u)) ≤ R u

theorem gapForm_of_certified {A : H → H} {ρ : ℝ} (h : Certified 𝕜 A ρ) : GapForm 𝕜 A ρ := by
  obtain ⟨S, R, hsum, hS, hR⟩ := h
  intro u
  rw [hsum u]
  linarith [hS u, hR u]

/-- As an existence statement a certificate is the gap form and no more. -/
theorem certified_iff {A : H → H} {ρ : ℝ} : Certified 𝕜 A ρ ↔ GapForm 𝕜 A ρ := by
  refine ⟨gapForm_of_certified 𝕜, fun h => ?_⟩
  exact ⟨fun u => ‖A u‖ ^ 2 - ρ * RCLike.re (inner 𝕜 u (A u)), fun u => ρ * RCLike.re (inner 𝕜 u (A u)),
    fun u => by ring, fun u => by linarith [h u], fun u => le_rfl⟩

variable {K K₂ : Type*} [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [NormedAddCommGroup K₂]

/-- **A Bochner certificate.** `A = d*d` for a differential `d` into a second space; the square of `A` is the
square of a second differential plus a curvature term on that space; the curvature is at least `ρ`. -/
structure Bochner (A : H → H) (d : H → K) (hess : H → K₂) (curv : K → K) (ρ : ℝ) : Prop where
  energy : ∀ u, RCLike.re (inner 𝕜 u (A u)) = ‖d u‖ ^ 2
  sumRule : ∀ u, ‖A u‖ ^ 2 = ‖hess u‖ ^ 2 + RCLike.re (inner 𝕜 (d u) (curv (d u)))
  curvature : ∀ w, ρ * ‖w‖ ^ 2 ≤ RCLike.re (inner 𝕜 w (curv w))

theorem Bochner.certified {A : H → H} {d : H → K} {hess : H → K₂} {curv : K → K} {ρ : ℝ}
    (h : Bochner 𝕜 A d hess curv ρ) : Certified 𝕜 A ρ :=
  ⟨fun u => ‖hess u‖ ^ 2, fun u => RCLike.re (inner 𝕜 (d u) (curv (d u))), h.sumRule,
    fun u => sq_nonneg _, fun u => by rw [h.energy]; exact h.curvature (d u)⟩

/-- **A Bochner certificate gives the gap form** (Lichnerowicz's argument). -/
theorem Bochner.gapForm {A : H → H} {d : H → K} {hess : H → K₂} {curv : K → K} {ρ : ℝ}
    (h : Bochner 𝕜 A d hess curv ρ) : GapForm 𝕜 A ρ :=
  gapForm_of_certified 𝕜 h.certified

/-- **The gap form of a sum.** Each `Aᵢ` has the gap form at `ρ`; the cross terms are at least `−ε` times the
energy of the sum. Then the sum has the gap form at `ρ − ε`. The number of terms does not enter. -/
theorem gapForm_sum_perturbed {ι : Type*} [DecidableEq ι] (s : Finset ι) (A : ι → H → H) (ρ ε : ℝ)
    (hone : ∀ i ∈ s, GapForm 𝕜 (A i) ρ)
    (hcross : ∀ u : H, -(ε * RCLike.re (inner 𝕜 u (∑ i ∈ s, A i u))) ≤
      ∑ i ∈ s, ∑ j ∈ s.erase i, RCLike.re (inner 𝕜 (A i u) (A j u))) :
    GapForm 𝕜 (fun u => ∑ i ∈ s, A i u) (ρ - ε) := by
  intro u
  have hnorm : ‖∑ i ∈ s, A i u‖ ^ 2 =
      ∑ i ∈ s, ‖A i u‖ ^ 2 + ∑ i ∈ s, ∑ j ∈ s.erase i, RCLike.re (inner 𝕜 (A i u) (A j u)) := by
    rw [norm_sq_eq_re_inner (𝕜 := 𝕜) (∑ i ∈ s, A i u), sum_inner, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have e := Finset.add_sum_erase s (fun j => RCLike.re (inner 𝕜 (A i u) (A j u))) hi
    rw [inner_sum, map_sum, ← e, norm_sq_eq_re_inner (𝕜 := 𝕜) (A i u)]
  have hlin : RCLike.re (inner 𝕜 u (∑ i ∈ s, A i u)) = ∑ i ∈ s, RCLike.re (inner 𝕜 u (A i u)) := by
    rw [inner_sum, map_sum]
  have h1 : ρ * ∑ i ∈ s, RCLike.re (inner 𝕜 u (A i u)) ≤ ∑ i ∈ s, ‖A i u‖ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => hone i hi u
  have h2 := hcross u
  show (ρ - ε) * RCLike.re (inner 𝕜 u (∑ i ∈ s, A i u)) ≤ ‖∑ i ∈ s, A i u‖ ^ 2
  rw [hnorm]
  rw [hlin] at h2 ⊢
  linarith

/-- **The gap form of a sum with nonnegative cross terms**: the same rate, whatever the number of terms. -/
theorem gapForm_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (A : ι → H → H) (ρ : ℝ)
    (hone : ∀ i ∈ s, GapForm 𝕜 (A i) ρ)
    (hcross : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ u : H, 0 ≤ RCLike.re (inner 𝕜 (A i u) (A j u))) :
    GapForm 𝕜 (fun u => ∑ i ∈ s, A i u) ρ := by
  have h := gapForm_sum_perturbed 𝕜 s A ρ 0 hone (fun u => by
    rw [zero_mul, neg_zero]
    exact Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj =>
      hcross i hi j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj).symm u)
  rwa [sub_zero] at h

end Abstract

/-! ## 2. The commutator sum rule at a point, on their gauge group -/

section Group

variable {G : YM.Gauge}

open RicciFlow

local notation "𝐞" => EuclideanSpace.basisFun (YM.Gauge.ColorIndex G) ℝ

/-- The bracket is antisymmetric. -/
lemma ad_antisymm (x y : G.Color) : G.ad x y = -G.ad y x := by
  apply G.colorMat_injective
  rw [map_neg, YM.Gauge.colorMat_ad, YM.Gauge.colorMat_ad, neg_sub]

/-- **The commutator sum rule at a point.** `v` the gradient, `Hs x y` the second derivatives along `x` then `y`,
commuting up to the derivative along the bracket. Then the sum of the squares of the second derivatives over the
standard basis is the sum of the squares of their symmetric parts plus the Ricci form of the gradient. -/
theorem sum_sq_second (v : G.Color) (Hs : G.Color → G.Color → ℝ)
    (hcomm : ∀ x y, Hs x y - Hs y x = ⟪G.ad x y, v⟫_ℝ) :
    ∑ i, ∑ j, Hs (𝐞 i) (𝐞 j) ^ 2 =
      ∑ i, ∑ j, ((Hs (𝐞 i) (𝐞 j) + Hs (𝐞 j) (𝐞 i)) / 2) ^ 2 + ricciForm G v := by
  have hsplit : ∀ i j, Hs (𝐞 i) (𝐞 j) =
      (Hs (𝐞 i) (𝐞 j) + Hs (𝐞 j) (𝐞 i)) / 2 + ⟪G.ad (𝐞 i) (𝐞 j), v⟫_ℝ / 2 := by
    intro i j
    rw [← hcomm]
    ring
  have hanti : ∀ i j, ⟪G.ad (𝐞 j) (𝐞 i), v⟫_ℝ = -⟪G.ad (𝐞 i) (𝐞 j), v⟫_ℝ := by
    intro i j
    rw [ad_antisymm (𝐞 j) (𝐞 i), inner_neg_left]
  have hcross : ∑ i, ∑ j, (Hs (𝐞 i) (𝐞 j) + Hs (𝐞 j) (𝐞 i)) / 2 * (⟪G.ad (𝐞 i) (𝐞 j), v⟫_ℝ / 2) = 0 := by
    have hswap : ∑ i, ∑ j, (Hs (𝐞 i) (𝐞 j) + Hs (𝐞 j) (𝐞 i)) / 2 * (⟪G.ad (𝐞 i) (𝐞 j), v⟫_ℝ / 2) =
        ∑ i, ∑ j, -((Hs (𝐞 i) (𝐞 j) + Hs (𝐞 j) (𝐞 i)) / 2 * (⟪G.ad (𝐞 i) (𝐞 j), v⟫_ℝ / 2)) := by
      conv_lhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hanti i j]
      ring
    simp only [Finset.sum_neg_distrib] at hswap
    linarith
  have hA : ∑ i, ∑ j, (⟪G.ad (𝐞 i) (𝐞 j), v⟫_ℝ / 2) ^ 2 = ricciForm G v := by
    unfold ricciForm
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : ∀ j, ⟪G.ad (𝐞 i) (𝐞 j), v⟫_ℝ = -⟪𝐞 j, G.ad (𝐞 i) v⟫_ℝ := fun j =>
      YM.Gauge.ad_skew (𝐞 i) (𝐞 j) v
    have h2 : ∑ j, ⟪𝐞 j, G.ad (𝐞 i) v⟫_ℝ ^ 2 = ‖G.ad (𝐞 i) v‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      exact Finset.sum_congr rfl fun j _ => by rw [EuclideanSpace.basisFun_inner]
    have h3 : ‖G.ad (𝐞 i) v‖ = ‖G.ad v (𝐞 i)‖ := by rw [ad_antisymm (𝐞 i) v, norm_neg]
    calc ∑ j, (⟪G.ad (𝐞 i) (𝐞 j), v⟫_ℝ / 2) ^ 2
        = 1 / 4 * ∑ j, ⟪𝐞 j, G.ad (𝐞 i) v⟫_ℝ ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [h1 j]
          ring
      _ = 1 / 4 * ‖G.ad v (𝐞 i)‖ ^ 2 := by rw [h2, h3]
  calc ∑ i, ∑ j, Hs (𝐞 i) (𝐞 j) ^ 2
      = ∑ i, ∑ j, (((Hs (𝐞 i) (𝐞 j) + Hs (𝐞 j) (𝐞 i)) / 2) ^ 2 + (⟪G.ad (𝐞 i) (𝐞 j), v⟫_ℝ / 2) ^ 2 +
          2 * ((Hs (𝐞 i) (𝐞 j) + Hs (𝐞 j) (𝐞 i)) / 2 * (⟪G.ad (𝐞 i) (𝐞 j), v⟫_ℝ / 2))) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        conv_lhs => rw [hsplit i j]
        ring
    _ = ∑ i, ∑ j, ((Hs (𝐞 i) (𝐞 j) + Hs (𝐞 j) (𝐞 i)) / 2) ^ 2 + ricciForm G v := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [hA, hcross]
        ring

/-- **For a simple group the second derivatives dominate the gradient**: `Σᵢⱼ Hs(eᵢ, eⱼ)² ≥ ricci G · ‖v‖²`. -/
theorem sum_sq_second_ge (h : G.Simple) (v : G.Color) (Hs : G.Color → G.Color → ℝ)
    (hcomm : ∀ x y, Hs x y - Hs y x = ⟪G.ad x y, v⟫_ℝ) :
    ricci G * ‖v‖ ^ 2 ≤ ∑ i, ∑ j, Hs (𝐞 i) (𝐞 j) ^ 2 := by
  rw [sum_sq_second v Hs hcomm, ← ricciForm_eq h v]
  have : 0 ≤ ∑ i, ∑ j, ((Hs (𝐞 i) (𝐞 j) + Hs (𝐞 j) (𝐞 i)) / 2) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  linarith

/-- **A commutative theory has no such term**: if the bracket vanishes, so does the Ricci form. -/
theorem ricciForm_eq_zero_of_commutative (hab : ∀ x y : G.Color, G.ad x y = 0) (v : G.Color) :
    ricciForm G v = 0 := by
  unfold ricciForm
  simp [hab]

end Group

/-! ## 3. The spectral triple: what a certificate on it has to decompose -/

section Triple

variable {ι : Type*} [Fintype ι]

/-- `λ − (step)` in the frame of `Ω`, on functions of the vertices. -/
def frameA (k : ι → ι → ℝ) (Ω : ι → ℝ) (lam : ℝ) (f : ι → ℝ) (x : ι) : ℝ :=
  lam * f x - (∑ y, k x y * Ω y * f y) / Ω x

/-- **`A` is minus the divergence of `d f`**: `Ω(x)² · (A f)(x) = −Σ_y cond(x, y) · d f(x, y)`. -/
theorem frameA_eq_div {k : ι → ι → ℝ} {Ω : ι → ℝ} {lam : ℝ} (hpos : ∀ x, 0 < Ω x)
    (hΩ : ∀ x, ∑ y, k x y * Ω y = lam * Ω x) (f : ι → ℝ) (x : ι) :
    Ω x ^ 2 * frameA k Ω lam f x = -∑ y, SpectralTriple.cond k Ω x y * SpectralTriple.d f x y := by
  have hx := (hpos x).ne'
  have e : ∑ y, SpectralTriple.cond k Ω x y * SpectralTriple.d f x y =
      Ω x * ∑ y, k x y * Ω y * f y - Ω x * f x * ∑ y, k x y * Ω y := by
    unfold SpectralTriple.cond SpectralTriple.d
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [e, hΩ x]
  unfold frameA
  field_simp
  ring

/-- **The energy is `⟪f, A f⟫` in the measure `Ω²`**: the first field of a Bochner certificate on the triple. -/
theorem frameA_energy {k : ι → ι → ℝ} {Ω : ι → ℝ} {lam : ℝ} (hs : ∀ x y, k x y = k y x)
    (hpos : ∀ x, 0 < Ω x) (hΩ : ∀ x, ∑ y, k x y * Ω y = lam * Ω x) (f : ι → ℝ) :
    ∑ x, Ω x ^ 2 * (f x * frameA k Ω lam f x) = SpectralTriple.energy k Ω f := by
  rw [SpectralTriple.energy_eq hs hΩ f]
  unfold SpectralTriple.form
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hx := (hpos x).ne'
  have e : ∑ y, f x * Ω x * k x y * (f y * Ω y) = f x * Ω x * ∑ y, k x y * Ω y * f y := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [e]
  unfold frameA
  field_simp

/-- The square of `A f` in the measure `Ω²` is the squared divergence of `d f` over `Ω²`. -/
theorem frameA_sq {k : ι → ι → ℝ} {Ω : ι → ℝ} {lam : ℝ} (hpos : ∀ x, 0 < Ω x)
    (hΩ : ∀ x, ∑ y, k x y * Ω y = lam * Ω x) (f : ι → ℝ) :
    ∑ x, Ω x ^ 2 * frameA k Ω lam f x ^ 2 = ∑ x, (∑ y, SpectralTriple.cond k Ω x y * SpectralTriple.d f x y) ^ 2 / Ω x ^ 2 := by
  refine Finset.sum_congr rfl fun x _ => ?_
  have hx := (hpos x).ne'
  have h := frameA_eq_div hpos hΩ f x
  have h2 : (∑ y, SpectralTriple.cond k Ω x y * SpectralTriple.d f x y) ^ 2 = (Ω x ^ 2 * frameA k Ω lam f x) ^ 2 := by
    rw [h]
    ring
  rw [h2]
  field_simp

end Triple

/-! ## 4. The door -/

section Chamber

variable {G : YM.Gauge} {C : YM.Family G} {S : YM.Table C.book} {V : YM.OS.Chamber S YM.timeAxis}

/-- The defect of one step of time `2ℓ`: `A = 1 − e^{−2ℓH}`. -/
def stepA (V : YM.OS.Chamber S YM.timeAxis) (ℓ : ℝ≥0) (u : V.H) : V.H := u - V.flow.E (ℓ + ℓ) u

lemma re_inner_stepA (ℓ : ℝ≥0) (u : V.H) :
    RCLike.re (inner ℂ u (stepA V ℓ u)) = ‖u‖ ^ 2 - ‖V.flow.E ℓ u‖ ^ 2 := by
  unfold stepA
  have h2 : RCLike.re (((‖V.flow.E ℓ u‖ ^ 2 : ℝ) : ℂ)) = ‖V.flow.E ℓ u‖ ^ 2 := Complex.ofReal_re _
  rw [inner_sub_right, map_sub, inner_E_add_self, ← norm_sq_eq_re_inner (𝕜 := ℂ) u, h2]

lemma norm_stepA_sq (ℓ : ℝ≥0) (u : V.H) :
    ‖stepA V ℓ u‖ ^ 2 = ‖u‖ ^ 2 - 2 * ‖V.flow.E ℓ u‖ ^ 2 + ‖V.flow.E (ℓ + ℓ) u‖ ^ 2 := by
  unfold stepA
  have h2 : RCLike.re (((‖V.flow.E ℓ u‖ ^ 2 : ℝ) : ℂ)) = ‖V.flow.E ℓ u‖ ^ 2 := Complex.ofReal_re _
  rw [norm_sub_sq (𝕜 := ℂ), inner_E_add_self, h2]

/-- **The gap above the ground space is the gap form of the step's defect**: `GapAbove V ℓ κ` says
`‖A u‖² ≥ (1 − κ) ⟪u, A u⟫` for `A = 1 − e^{−2ℓH}`. -/
theorem gapAbove_iff_gapForm {ℓ : ℝ≥0} {κ : ℝ} :
    GapAbove V ℓ κ ↔ GapForm ℂ (stepA V ℓ) (1 - κ) := by
  unfold GapAbove GapForm
  refine forall_congr' fun u => ?_
  rw [norm_stepA_sq, re_inner_stepA]
  constructor <;> intro h <;> linarith

end Chamber

/-- **A certificate for the constructed limit** (the input of the certificate track). For every `Final`: a step
`ℓ > 0`, a `κ < 1` and a certificate of the gap form of the step's defect at the rate `1 − κ`. -/
def ConstructedCertificate : Prop :=
  ∀ (g : GaugeGroup), g.IsSimple → ∀ (C : YM.Family g.core) (o : Extraction.Order) (S : Table C.book)
    (F : Final C o S), ∃ (ℓ : ℝ≥0) (κ : ℝ), 0 < ℓ ∧ 0 ≤ κ ∧ κ < 1 ∧
      Certified ℂ (stepA F.α.room ℓ) (1 - κ)

/-- A certificate gives the gap inequality on the lattices. -/
theorem oneScaleGap_of_certificate (h : ConstructedCertificate) : OneScaleGap := by
  intro g hg C o S F
  obtain ⟨ℓ, κ, hℓ, hκ0, hκ1, hc⟩ := h g hg C o S F
  exact ⟨ℓ, κ, hℓ, hκ0, hκ1,
    latticeGapAbove_of_gapAbove F (gapAbove_iff_gapForm.mpr (gapForm_of_certified ℂ hc))⟩

/-- The gap inequality on the lattices gives a certificate. -/
theorem certificate_of_oneScaleGap (h : OneScaleGap) : ConstructedCertificate := by
  intro g hg C o S F
  obtain ⟨ℓ, κ, hℓ, hκ0, hκ1, hl⟩ := h g hg C o S F
  exact ⟨ℓ, κ, hℓ, hκ0, hκ1,
    (certified_iff ℂ).mpr (gapAbove_iff_gapForm.mp (gapAbove_of_lattice F hl))⟩

/-- **As a statement, a certificate for the constructed limit is the gap inequality.** -/
theorem constructedCertificate_iff : ConstructedCertificate ↔ OneScaleGap :=
  ⟨oneScaleGap_of_certificate, certificate_of_oneScaleGap⟩

end GapCertificate

open GapCertificate

/-- **The terminal from a certificate of the constructed limit.** -/
theorem jointExistenceWithGap_of_certificate (h : ConstructedCertificate) : JointExistenceWithGap :=
  jointExistenceWithGap_of_gap (oneScaleGap_of_certificate h)

/-- **The terminal from the pole-paid statement.** -/
theorem jointExistenceWithGap_of_polePaid (h : ConstructedPolePaid) : JointExistenceWithGap :=
  jointExistenceWithGap_of_blockContraction (constructedBlockContraction_iff_polePaid.mpr h)

end YangMills

#print axioms YangMills.GapCertificate.certified_iff
#print axioms YangMills.GapCertificate.Bochner.gapForm
#print axioms YangMills.GapCertificate.gapForm_sum_perturbed
#print axioms YangMills.GapCertificate.gapForm_sum
#print axioms YangMills.GapCertificate.sum_sq_second
#print axioms YangMills.GapCertificate.sum_sq_second_ge
#print axioms YangMills.GapCertificate.frameA_eq_div
#print axioms YangMills.GapCertificate.frameA_energy
#print axioms YangMills.GapCertificate.frameA_sq
#print axioms YangMills.GapCertificate.gapAbove_iff_gapForm
#print axioms YangMills.GapCertificate.constructedCertificate_iff
#print axioms YangMills.jointExistenceWithGap_of_certificate
#print axioms YangMills.GapCertificate.certificate_identity
#print axioms YangMills.GapCertificate.polePaid_of_certificate
#print axioms YangMills.GapCertificate.level167_two_polePaid
#print axioms YangMills.GapCertificate.photon_pays_exactly
#print axioms YangMills.GapCertificate.level167_photon_pencil
#print axioms YangMills.GapCertificate.vacuum_pays_exactly
#print axioms YangMills.GapCertificate.constructedBlockContraction_iff_polePaid
#print axioms YangMills.jointExistenceWithGap_of_polePaid
#print axioms YangMills.GapCertificate.poincare_identity
#print axioms YangMills.GapCertificate.gapForm_identity
#print axioms YangMills.GapCertificate.level167_two_word_poincare
#print axioms YangMills.GapCertificate.level167_two_word_gapForm
