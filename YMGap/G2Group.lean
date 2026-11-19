import YMGap.CentrelessDoors

/-!
# `G₂`, the automorphisms of the octonions, as a gauge group (2026-11-19)

## Where this comes from

Tom, 2026-11-19: "read https://math.ucr.edu/home/baez/patterns/patterns.pdf and apply to ymgap"; to the choice
"Build the G₂ gauge group, record the map only, or something else": "Build G₂ group".

Baez's talk ("Hidden patterns in the Standard Model", Higgs Colloquium, 22 October 2026) writes colour as the
octonions on 3-bit strings, `(i, j, k)(i′, j′, k′) = ±(i + i′, j + j′, k + k′)`, and states (slide 23) that the
automorphisms of `𝕆` fixing a square root of `−1` form `SU(3)`. `CentrelessGroup` listed "`G₂` as a `GaugeGroup`"
under *Not here*: the terminal `JointExistenceWithGap` asks the gap of every simple group, and `CentrelessGroup`,
`CentrelessDoors` showed the vortex inputs at a group with no centre with `O(3) ⊕ 1₄`, `SO(3) ⊕ 1₄`, which carry four
spectator coordinates. `G₂ = Aut(𝕆)` acts on `Im 𝕆 = ℝ⁷` irreducibly, is simple and has no centre.

## What is here

* **The octonions.** `epsZ`: the structure constants on the Fano lines `{i, i + 1, i + 3}` mod `7`, with
  `e_i e_{i+1} = e_{i+3}` (`scratch_g2/g2_design.py` checks `|xy|² = |x|²|y|²`); `phi`: the three-form
  `φ(x, y, z) = Σ ε_{abc} x_a y_b z_c`. `Pres M`: `M` preserves `φ`.
* **The group.** `image`: the real unitary `7 × 7` matrices preserving `φ` (`pres_one`, `Pres.mul`, `Pres.star_of`);
  `isClosed_image`; **`gaugeG2`**, a `GaugeGroup` with their `YM.Gauge.lie` as Lie algebra.
* **Its Lie algebra** (**`mem_lie_iff`**): the real skew matrices that are derivations of `φ`, `derB X a b c = 0`
  for all `a, b, c`. One way by differentiating `φ(e^{tX}x, e^{tX}y, e^{tX}z) = φ(x, y, z)` at `t = 0`
  (`der_of_pres`, through `hasDerivAt_phi`, `phi_left`/`_mid`/`_right`, `der_iff`); the other because the derivative
  of that function is the derivation defect at the moving point, so it is constant (`pres_of_der`), with `e^{tX}`
  unitary and real.
* **A root basis.** At the point `e₆` (the unit `ℓ`), `H₁ = R₀₂ − R₁₅`, `H₂ = R₁₅ − R₃₄` span a Cartan subalgebra
  (`e₀e₂ = e₁e₅ = e₃e₄ = e₆`); twelve integer root vectors `E_r, F_r` for the long roots `(2, −1)`, `(1, −2)`, `(1, 1)`
  and the short roots `(1, −1)`, `(1, 0)`, `(0, 1)` (values on `H₁`, `H₂`). `Bc_mem`: all fourteen are in the Lie
  algebra (skewness and the 343 derivation equations by `decide` over `ℤ`). **`lie_eq`**: every element is
  `bvec (crd x)`, the coordinates read off its entries through the seven derivation relations, one per point of the
  Fano plane (`rel_of_der`).
* **Simplicity** (**`isSimpleG2`**). Seven polynomials in `ad H₁`, `ad H₂`, `ad(H₁ + H₂)` act on the basis as a
  nonzero scalar on one block (the Cartan block or one root plane) and zero on the others (`projH_tab`,
  `proj1_tab` … `proj6_tab`, by `decide`); they preserve an ideal, so a nonzero ideal contains a nonzero element of
  one block. A root plane gives `[E, F]` in the Cartan subalgebra (`root_case`, `block_mem`); a nonzero Cartan element
  gives `H₁` and `H₂` through the two short roots `(1, 0)`, `(0, 1)` (`from_cartan`); `H₁`, `H₂` give every root plane
  (`pair_of_H`). Not abelian: `[H₁, E₁] = 2F₁`.
* **No centre** (**`noCentreG2`**, `noCentre`). A central element commutes with the fourteen basis matrices
  (`comm_of_central`, by differentiating along `e^{tX}`); each entry off the diagonal and each difference of diagonal
  entries is alone in one of those equations (`scratch_g2/g2_lean_data.py` lists which), so it is a scalar, and
  **`scalar_eq_one`**: a real scalar preserving the cubic form has `ω³ = 1`, so `ω = 1`.
* **Colour** (**`stab_ell`**): an element of `g₂` kills `ℓ = e₆` exactly when its six short-root coordinates vanish.
  The stabiliser of `ℓ` is the span of `H₁`, `H₂` and the three long root planes, eight-dimensional, with the roots of
  `A₂`: Baez's `SU(3)` as the automorphisms of `𝕆` fixing a square root of `−1`, at the level of the Lie algebra.
* **The doors** (**`torusStartG2_of_familyCentreHalves`**, `_of_areaStartHalves`, `_of_vortexTwistHalves`,
  `_of_sheetPurityHalves`; `not_familyScalarCentreHalves`): with `CentrelessDoors`, each vortex input that carries a
  `NoFluxDecay` asks line A's start along a family of `G₂` made by their construction, and
  `FamilyScalarCentreHalves` is false at `G₂`.

## What it means for the routes

Fact F7 (`PLAN.md`) now stands on a group with no spectator coordinates: `G₂` in its seven-dimensional
representation, simple, with no centre (and simply connected, which is not proved here). At `G₂` there are no
't Hooft flux sectors at all, so the vortex line (route R7) carries nothing and every vortex door asks line A's start
(`FamilyOwnStart`) there. No open input is weakened; the gap of `G₂` is asked by the terminal and has to come from line
A, line B, R1 or R5.

## Not here

* The group-level statement that the stabiliser of `ℓ` in `G₂` is `SU(3)` (only the Lie algebra, `stab_ell`).
* A join of this octonion table to `PlaquetteCell.code`, `E8Block`'s product or `TwistFano` (different labellings of
  the Fano plane; the Fano lines here are `{i, i + 1, i + 3}`).
* Simple connectedness of `G₂`; any bound on its Wilson loops.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.G2Group

open Matrix NormedSpace
open scoped Matrix.Norms.Frobenius

abbrev I7 := Fin (6 + 1)
abbrev V7 := I7 → ℂ
abbrev M7 := Matrix I7 I7 ℂ

def epsZ (a b c : I7) : ℤ :=
  if (b = a + 1 ∧ c = a + 3) ∨ (b = a + 2 ∧ c = a + 6) ∨ (b = a + 4 ∧ c = a + 5) then 1
  else if (c = a + 1 ∧ b = a + 3) ∨ (c = a + 2 ∧ b = a + 6) ∨ (c = a + 4 ∧ b = a + 5) then -1 else 0

def phi (x y z : V7) : ℂ := ∑ a, ∑ b, ∑ c, (epsZ a b c : ℂ) * x a * y b * z c

def derB (X : M7) (i j k : I7) : ℂ :=
  ∑ p, ((epsZ p j k : ℂ) * X p i + (epsZ i p k : ℂ) * X p j + (epsZ i j p : ℂ) * X p k)

lemma sum3_swap13 (g : I7 → I7 → I7 → ℂ) : ∑ b, ∑ c, ∑ q, g b c q = ∑ q, ∑ c, ∑ b, g b c q := by
  calc ∑ b, ∑ c, ∑ q, g b c q = ∑ b, ∑ q, ∑ c, g b c q := Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ q, ∑ b, ∑ c, g b c q := Finset.sum_comm
    _ = ∑ q, ∑ c, ∑ b, g b c q := Finset.sum_congr rfl fun q _ => Finset.sum_comm

lemma sum4_swap14 (f : I7 → I7 → I7 → I7 → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ q, f a b c q = ∑ q, ∑ b, ∑ c, ∑ a, f a b c q := by
  calc ∑ a, ∑ b, ∑ c, ∑ q, f a b c q = ∑ a, ∑ q, ∑ c, ∑ b, f a b c q :=
        Finset.sum_congr rfl fun a _ => sum3_swap13 (fun b c q => f a b c q)
    _ = ∑ q, ∑ a, ∑ c, ∑ b, f a b c q := Finset.sum_comm
    _ = ∑ q, ∑ b, ∑ c, ∑ a, f a b c q :=
        Finset.sum_congr rfl fun q _ => sum3_swap13 (fun a c b => f a b c q)

lemma phi_left (X : M7) (x y z : V7) :
    phi (X *ᵥ x) y z = ∑ i, ∑ j, ∑ k, x i * y j * z k * ∑ p, (epsZ p j k : ℂ) * X p i := by
  simp only [phi, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  rw [sum4_swap14]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun p _ => by ring

lemma phi_mid (X : M7) (x y z : V7) :
    phi x (X *ᵥ y) z = ∑ i, ∑ j, ∑ k, x i * y j * z k * ∑ p, (epsZ i p k : ℂ) * X p j := by
  simp only [phi, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum3_swap13]
  refine Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun p _ => by ring

lemma phi_right (X : M7) (x y z : V7) :
    phi x y (X *ᵥ z) = ∑ i, ∑ j, ∑ k, x i * y j * z k * ∑ p, (epsZ i j p : ℂ) * X p k := by
  simp only [phi, Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun p _ => by ring

/-- The derivation defect of `X` at three vectors. -/
def D (X : M7) (x y z : V7) : ℂ := phi (X *ᵥ x) y z + phi x (X *ᵥ y) z + phi x y (X *ᵥ z)

lemma D_eq (X : M7) (x y z : V7) : D X x y z = ∑ i, ∑ j, ∑ k, x i * y j * z k * derB X i j k := by
  simp only [D, phi_left, phi_mid, phi_right, derB, Finset.sum_add_distrib, mul_add]

lemma D_single (X : M7) (a b c : I7) :
    D X (Pi.single a 1) (Pi.single b 1) (Pi.single c 1) = derB X a b c := by
  rw [D_eq]
  simp [Pi.single_apply]

theorem der_iff (X : M7) : (∀ x y z, D X x y z = 0) ↔ ∀ a b c, derB X a b c = 0 := by
  constructor
  · intro h a b c; rw [← D_single]; exact h _ _ _
  · intro h x y z; rw [D_eq]; simp [h]

lemma hasDerivAt_entry {F : ℝ → M7} {F' : M7} {t : ℝ} (h : HasDerivAt F F' t) (i j : I7) :
    HasDerivAt (fun s => F s i j) (F' i j) t := by
  exact ((Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap).hasFDerivAt.comp_hasDerivAt t h

lemma hasDerivAt_mulVec {F : ℝ → M7} {F' : M7} {t : ℝ} (h : HasDerivAt F F' t) (v : V7) :
    HasDerivAt (fun s => F s *ᵥ v) (F' *ᵥ v) t := by
  rw [hasDerivAt_pi]
  intro i
  simp only [Matrix.mulVec, dotProduct]
  exact HasDerivAt.fun_sum fun k _ => (hasDerivAt_entry h i k).mul_const (v k)

lemma hasDerivAt_phi {x y z : ℝ → V7} {x' y' z' : V7} {t : ℝ} (hx : HasDerivAt x x' t)
    (hy : HasDerivAt y y' t) (hz : HasDerivAt z z' t) :
    HasDerivAt (fun s => phi (x s) (y s) (z s)) (phi x' (y t) (z t) + phi (x t) y' (z t) + phi (x t) (y t) z') t := by
  have hxa := hasDerivAt_pi.1 hx
  have hyb := hasDerivAt_pi.1 hy
  have hzc := hasDerivAt_pi.1 hz
  have H : HasDerivAt (fun s => phi (x s) (y s) (z s))
      (∑ a, ∑ b, ∑ c, (epsZ a b c : ℂ) * ((x' a * y t b + x t a * y' b) * z t c + x t a * y t b * z' c)) t := by
    unfold phi
    refine HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ => HasDerivAt.fun_sum fun c _ => ?_
    have h3 := (((hxa a).fun_mul (hyb b)).fun_mul (hzc c)).const_mul (epsZ a b c : ℂ)
    refine (h3.congr_deriv (by ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    simp only [mul_assoc]
  convert H using 1
  simp only [phi, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring

/-- Preservation of the octonion three-form. -/
def Pres (M : M7) : Prop := ∀ x y z, phi (M *ᵥ x) (M *ᵥ y) (M *ᵥ z) = phi x y z

/-- **A one-parameter group of three-form preserving matrices has a derivation for tangent.** -/
theorem der_of_pres {X : M7} (h : ∀ t : ℝ, Pres (exp (t • X))) (x y z : V7) : D X x y z = 0 := by
  have e0 : HasDerivAt (fun t : ℝ => exp (t • X)) X 0 := by
    simpa using! (hasDerivAt_exp_smul_const X (0 : ℝ))
  have d := hasDerivAt_phi (hasDerivAt_mulVec e0 x) (hasDerivAt_mulVec e0 y) (hasDerivAt_mulVec e0 z)
  have hc : (fun s : ℝ => phi (exp (s • X) *ᵥ x) (exp (s • X) *ᵥ y) (exp (s • X) *ᵥ z)) = fun _ => phi x y z :=
    funext fun s => h s x y z
  rw [hc] at d
  have := d.unique (hasDerivAt_const _ _)
  simpa [D] using this

/-- **A derivation exponentiates to three-form preserving matrices.** -/
theorem pres_of_der {X : M7} (h : ∀ x y z, D X x y z = 0) (t : ℝ) : Pres (exp (t • X)) := by
  intro x y z
  let f : ℝ → ℂ := fun s => phi (exp (s • X) *ᵥ x) (exp (s • X) *ᵥ y) (exp (s • X) *ᵥ z)
  have hd : ∀ s, HasDerivAt f 0 s := by
    intro s
    have e := hasDerivAt_exp_smul_const' (𝕂 := ℝ) X s
    have d := hasDerivAt_phi (hasDerivAt_mulVec e x) (hasDerivAt_mulVec e y) (hasDerivAt_mulVec e z)
    have h0 := h (exp (s • X) *ᵥ x) (exp (s • X) *ᵥ y) (exp (s • X) *ᵥ z)
    simp only [D, Matrix.mulVec_mulVec] at h0
    exact d.congr_deriv h0
  have := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
  simpa [f] using this

/-! ## The group -/

/-- A matrix with real entries. -/
def IsReal (M : M7) : Prop := ∀ i j, star (M i j) = M i j

lemma isReal_one : IsReal 1 := by
  intro i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
lemma IsReal.mul {M N : M7} (hM : IsReal M) (hN : IsReal N) : IsReal (M * N) := by
  intro i j
  simp only [Matrix.mul_apply, star_sum, star_mul']
  exact Finset.sum_congr rfl fun k _ => by rw [hM i k, hN k j]
lemma IsReal.star {M : M7} (hM : IsReal M) : IsReal (star M) := by
  intro i j; simp [Matrix.star_apply, hM j i]

lemma pres_one : Pres 1 := by intro x y z; simp

lemma Pres.mul {M N : M7} (hM : Pres M) (hN : Pres N) : Pres (M * N) := by
  intro x y z
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hM, hN]

lemma Pres.star_of {M : M7} (hu : M * star M = 1) (h : Pres M) : Pres (star M) := by
  intro x y z
  have := h (star M *ᵥ x) (star M *ᵥ y) (star M *ᵥ z)
  simp only [Matrix.mulVec_mulVec, hu, Matrix.one_mulVec] at this
  exact this.symm

/-- **`G₂` inside `U(7)`**: the real unitary matrices preserving the octonion three-form. -/
def image : Subgroup (Matrix.unitaryGroup I7 ℂ) where
  carrier := {u | IsReal (u : M7) ∧ Pres (u : M7)}
  one_mem' := ⟨isReal_one, pres_one⟩
  mul_mem' := by
    rintro u v ⟨hu, hu'⟩ ⟨hv, hv'⟩
    exact ⟨hu.mul hv, hu'.mul hv'⟩
  inv_mem' := by
    rintro u ⟨hu, hu'⟩
    refine ⟨?_, ?_⟩
    · show IsReal (star (u : M7))
      exact hu.star
    · show Pres (star (u : M7))
      exact hu'.star_of (Matrix.mem_unitaryGroup_iff.mp u.2)

lemma continuous_phi : Continuous fun p : V7 × V7 × V7 => phi p.1 p.2.1 p.2.2 := by
  unfold phi; fun_prop

lemma continuous_pres (x y z : V7) :
    Continuous fun u : Matrix.unitaryGroup I7 ℂ => phi ((u : M7) *ᵥ x) ((u : M7) *ᵥ y) ((u : M7) *ᵥ z) := by
  have hc : Continuous fun u : Matrix.unitaryGroup I7 ℂ => (u : M7) := continuous_subtype_val
  have hx : Continuous fun u : Matrix.unitaryGroup I7 ℂ => (u : M7) *ᵥ x := hc.matrix_mulVec continuous_const
  have hy : Continuous fun u : Matrix.unitaryGroup I7 ℂ => (u : M7) *ᵥ y := hc.matrix_mulVec continuous_const
  have hz : Continuous fun u : Matrix.unitaryGroup I7 ℂ => (u : M7) *ᵥ z := hc.matrix_mulVec continuous_const
  exact continuous_phi.comp (f := fun u : Matrix.unitaryGroup I7 ℂ => ((u : M7) *ᵥ x, (u : M7) *ᵥ y, (u : M7) *ᵥ z))
    (hx.prodMk (hy.prodMk hz))

lemma isClosed_image : IsClosed (image : Set (Matrix.unitaryGroup I7 ℂ)) := by
  have h1 : IsClosed {u : Matrix.unitaryGroup I7 ℂ | IsReal (u : M7)} := by
    simp only [IsReal, Set.setOf_forall]
    refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_eq ?_ ?_
    · exact (continuous_star.comp ((continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)))
    · exact ((continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val))
  have h2 : IsClosed {u : Matrix.unitaryGroup I7 ℂ | Pres (u : M7)} := by
    have e : {u : Matrix.unitaryGroup I7 ℂ | Pres (u : M7)} =
        ⋂ x, ⋂ y, ⋂ z, {u : Matrix.unitaryGroup I7 ℂ |
          phi ((u : M7) *ᵥ x) ((u : M7) *ᵥ y) ((u : M7) *ᵥ z) = phi x y z} := by
      ext u; simp [Pres]
    rw [e]
    exact isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun z =>
      isClosed_eq (continuous_pres x y z) continuous_const
  exact h1.inter h2

/-- The gauge structure of their library. -/
abbrev G : YM.Gauge := ⟨6, image, isClosed_image⟩

/-- **`G₂` as a `GaugeGroup`**, with their `YM.Gauge.lie` as its Lie algebra. -/
def gaugeG2 : GaugeGroup where
  n := 6
  image := image
  imageClosed := isClosed_image
  lieAlgebra := G.lie
  generates _ := Iff.rfl

/-! ## Its Lie algebra: the real skew derivations of the octonions -/

lemma exp_curve (X : M7) : HasDerivAt (fun t : ℝ => exp (t • X)) X 0 := by
  simpa using! (hasDerivAt_exp_smul_const X (0 : ℝ))

lemma lie_real {X : M7} (h : X ∈ G.lie) : IsReal X := by
  let f : M7 →+* M7 := (starRingEnd ℂ).mapMatrix
  have hf : Continuous f := continuous_id.matrix_map Complex.continuous_conj
  have hc : (fun t : ℝ => exp (t • X.map (starRingEnd ℂ))) = fun t : ℝ => exp (t • X) := by
    funext t
    obtain ⟨u, hu⟩ := (YM.Gauge.mem_lie G).mp h t
    have hr : IsReal (exp (t • X)) := by
      have h1 : IsReal (G.mat u) := u.2.1
      rw [hu] at h1
      exact h1
    have e1 : (t • X).map (starRingEnd ℂ) = t • X.map (starRingEnd ℂ) := by
      ext i j; simp [Matrix.smul_apply, Complex.real_smul, Complex.conj_ofReal]
    have e2 : f (exp (t • X)) = exp (t • X) := by
      ext i j; exact hr i j
    rw [← e1, ← e2]
    exact (NormedSpace.map_exp f hf (t • X)).symm
  have d := exp_curve (X.map (starRingEnd ℂ))
  rw [hc] at d
  have e := d.unique (exp_curve X)
  intro i j
  exact congrFun (congrFun e i) j

lemma exp_real {X : M7} (hr : IsReal X) (t : ℝ) : IsReal (exp (t • X)) := by
  let f : M7 →+* M7 := (starRingEnd ℂ).mapMatrix
  have hf : Continuous f := continuous_id.matrix_map Complex.continuous_conj
  have e1 : f (t • X) = t • X := by
    ext i j
    simp only [f, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, Complex.real_smul, map_mul,
      Complex.conj_ofReal]
    rw [show (starRingEnd ℂ) (X i j) = X i j from hr i j]
  have e2 := NormedSpace.map_exp f hf (t • X)
  rw [e1] at e2
  intro i j
  exact congrFun (congrFun e2 i) j

lemma exp_unitary {X : M7} (hs : star X = -X) (t : ℝ) : exp (t • X) ∈ Matrix.unitaryGroup I7 ℂ := by
  haveI : NormedAlgebra ℚ M7 := .restrictScalars ℚ ℝ _
  apply exp_mem_unitary_of_mem_skewAdjoint
  change star (t • X) = -(t • X)
  rw [star_smul, hs, star_trivial, smul_neg]

/-- **The Lie algebra of `G₂`**: the real skew matrices that are derivations of the three-form. -/
theorem mem_lie_iff {X : M7} : X ∈ G.lie ↔ IsReal X ∧ star X = -X ∧ ∀ a b c, derB X a b c = 0 := by
  constructor
  · intro h
    refine ⟨lie_real h, G.generates_skew h, (der_iff X).mp (der_of_pres fun t => ?_)⟩
    obtain ⟨u, hu⟩ := (YM.Gauge.mem_lie G).mp h t
    have h2 : Pres (G.mat u) := u.2.2
    rwa [hu] at h2
  · rintro ⟨hr, hs, hd⟩ t
    exact ⟨⟨⟨exp (t • X), exp_unitary hs t⟩, exp_real hr t, pres_of_der ((der_iff X).mpr hd) t⟩, rfl⟩

/-! ## A root basis, as integer matrices -/

/-- Integer matrices into complex ones. -/
def castR : Matrix I7 I7 ℤ →+* M7 := (Int.castRingHom ℂ).mapMatrix

@[simp] lemma castR_apply (M : Matrix I7 I7 ℤ) (i j : I7) : castR M i j = (M i j : ℂ) := rfl

/-- The Cartan subalgebra at `e₆`: `H₁ = R₀₂ − R₁₅`, `H₂ = R₁₅ − R₃₄` (`R_{uv}` the rotation taking `e_v` to `e_u`;
`e₀e₂ = e₁e₅ = e₃e₄ = e₆`). -/
def H1z : Matrix I7 I7 ℤ := !![0, 0, 1, 0, 0, 0, 0; 0, 0, 0, 0, 0, -1, 0; -1, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0]
def H2z : Matrix I7 I7 ℤ := !![0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, -1, 0, 0; 0, 0, 0, 1, 0, 0, 0; 0, -1, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0]
/-- The long roots `(2, −1)`, `(1, −2)`, `(1, 1)` (values on `H₁`, `H₂`). -/
def E1z : Matrix I7 I7 ℤ := !![0, 1, 0, 0, 0, 0, 0; -1, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, -1, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0]
def F1z : Matrix I7 I7 ℤ := !![0, 0, 0, 0, 0, 1, 0; 0, 0, 1, 0, 0, 0, 0; 0, -1, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; -1, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0]
def E2z : Matrix I7 I7 ℤ := !![0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, -1, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, -1, 0; 0, 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 0, 0, 0]
def F2z : Matrix I7 I7 ℤ := !![0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, -1, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, -1, 0; 0, 1, 0, 0, 0, 0, 0; 0, 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0]
def E3z : Matrix I7 I7 ℤ := !![0, 0, 0, -1, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, -1, 0, 0; 1, 0, 0, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0]
def F3z : Matrix I7 I7 ℤ := !![0, 0, 0, 0, -1, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 1, 0, 0, 0; 0, 0, -1, 0, 0, 0, 0; 1, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0]
/-- The short roots `(1, −1)`, `(1, 0)`, `(0, 1)`. -/
def E4z : Matrix I7 I7 ℤ := !![0, 0, 0, -1, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 1, 0, 0; 1, 0, 0, 0, 0, 0, 0; 0, 0, -1, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, -2; 0, 0, 0, 0, 0, 2, 0]
def F4z : Matrix I7 I7 ℤ := !![0, 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 0, 0, 2; 0, 0, 0, 1, 0, 0, 0; 0, 0, -1, 0, 0, 0, 0; -1, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, -2, 0, 0, 0, 0, 0]
def E5z : Matrix I7 I7 ℤ := !![0, 0, 0, 0, 0, 0, 0; 0, 0, 0, -1, 0, 0, 0; 0, 0, 0, 0, 0, 0, 2; 0, 1, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, -1, 0; 0, 0, 0, 0, 1, 0, 0; 0, 0, -2, 0, 0, 0, 0]
def F5z : Matrix I7 I7 ℤ := !![0, 0, 0, 0, 0, 0, 2; 0, 0, 0, 0, -1, 0, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 1, 0; 0, 1, 0, 0, 0, 0, 0; 0, 0, 0, -1, 0, 0, 0; -2, 0, 0, 0, 0, 0, 0]
def E6z : Matrix I7 I7 ℤ := !![0, 1, 0, 0, 0, 0, 0; -1, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, -1, 0; 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, -2; 0, 0, 1, 0, 0, 0, 0; 0, 0, 0, 0, 2, 0, 0]
def F6z : Matrix I7 I7 ℤ := !![0, 0, 0, 0, 0, -1, 0; 0, 0, 1, 0, 0, 0, 0; 0, -1, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 2; 0, 0, 0, 0, 0, 0, 0; 1, 0, 0, 0, 0, 0, 0; 0, 0, 0, -2, 0, 0, 0]

/-- The basis `H₁, H₂, E₁, F₁, …, E₆, F₆`. -/
def Bz : Fin 14 → Matrix I7 I7 ℤ :=
  ![H1z, H2z, E1z, F1z, E2z, F2z, E3z, F3z, E4z, F4z, E5z, F5z, E6z, F6z]

/-- The basis as complex matrices. -/
def Bc (k : Fin 14) : M7 := castR (Bz k)

/-- The derivation equations for an integer matrix. -/
def derBz (M : Matrix I7 I7 ℤ) (i j k : I7) : ℤ :=
  ∑ p, (epsZ p j k * M p i + epsZ i p k * M p j + epsZ i j p * M p k)

lemma derB_castR (M : Matrix I7 I7 ℤ) (i j k : I7) : derB (castR M) i j k = (derBz M i j k : ℂ) := by
  simp [derB, derBz]

set_option maxRecDepth 100000 in
lemma Bz_skew : ∀ k, (Bz k).transpose = -Bz k := by decide

set_option maxRecDepth 100000 in
lemma Bz_der : ∀ k a b c, derBz (Bz k) a b c = 0 := by decide

/-- **The fourteen basis matrices are in the Lie algebra of `G₂`.** -/
lemma Bc_mem (k : Fin 14) : Bc k ∈ G.lie := by
  refine mem_lie_iff.mpr ⟨fun i j => by simp [Bc], ?_, fun a b c => by rw [Bc, derB_castR, Bz_der]; simp⟩
  ext i j
  have := congrFun (congrFun (Bz_skew k) j) i
  simp only [Matrix.transpose_apply, Matrix.neg_apply] at this
  simp [Bc, Matrix.star_apply, this]

/-! ## Coordinates -/

/-- The coordinates of a derivation in the root basis, from its entries. -/
def crd (x : I7 → I7 → ℝ) : Fin 14 → ℝ :=
  ![x 0 2, -x 3 4, (x 0 1 + x 2 5) / 2, (x 0 5 + x 1 2) / 2, (x 1 3 - x 4 5) / 2, (-x 1 4 - x 3 5) / 2,
    (-x 0 3 - x 2 4) / 2, (-x 0 4 + x 2 3) / 2, (-x 0 3 + x 2 4 - 2 * x 5 6) / 6,
    (x 0 4 + 2 * x 1 6 + x 2 3) / 6, (-x 1 3 + 2 * x 2 6 - x 4 5) / 6, (2 * x 0 6 - x 1 4 + x 3 5) / 6,
    (x 0 1 - x 2 5 - 2 * x 4 6) / 6, (-x 0 5 + x 1 2 + 2 * x 3 6) / 6]

/-- A real combination of the basis. -/
def bvec (c : Fin 14 → ℝ) : M7 := ∑ k, c k • Bc k

lemma bvec_apply (c : Fin 14 → ℝ) (i j : I7) : bvec c i j = ((∑ k, c k * (Bz k i j : ℝ) : ℝ) : ℂ) := by
  simp [bvec, Matrix.sum_apply, Matrix.smul_apply, Bc, Complex.real_smul]

/-- The seven derivation relations, one for each point of the Fano plane, read off the entries. -/
lemma rel_of_der {X : M7} (hd : ∀ a b c, derB X a b c = 0) (a b c : I7) :
    ∑ p, ((epsZ p b c : ℝ) * (X p a).re + (epsZ a p c : ℝ) * (X p b).re + (epsZ a b p : ℝ) * (X p c).re) = 0 := by
  have := congrArg Complex.re (hd a b c)
  simpa [derB, Complex.re_sum] using this

set_option maxHeartbeats 1600000 in
/-- **Every element of the Lie algebra of `G₂` is a real combination of the fourteen basis matrices**, with the
coordinates `crd` read off its entries. -/
theorem lie_eq {X : M7} (h : X ∈ G.lie) : X = bvec (crd fun i j => (X i j).re) := by
  obtain ⟨hr, hs, hd⟩ := mem_lie_iff.mp h
  have hsk : ∀ i j, (X j i).re = -(X i j).re := by
    intro i j
    have := congrFun (congrFun hs i) j
    simp only [Matrix.star_apply, Matrix.neg_apply, hr j i] at this
    simp [this]
  have r0 := rel_of_der hd 1 2 5
  have r1 := rel_of_der hd 0 2 5
  have r2 := rel_of_der hd 0 1 5
  have r3 := rel_of_der hd 0 2 4
  have r4 := rel_of_der hd 0 1 6
  have r5 := rel_of_der hd 0 1 2
  have r6 := rel_of_der hd 0 1 4
  simp [Fin.sum_univ_succ, epsZ] at r0 r1 r2 r3 r4 r5 r6
  have key : ∀ i j, (X i j).re = ∑ k, crd (fun i j => (X i j).re) k * (Bz k i j : ℝ) := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_succ, crd, Bz, H1z, H2z, E1z, F1z, E2z, F2z, E3z, F3z, E4z, F4z, E5z, F5z, E6z, F6z] <;>
      linarith [hsk 0 0, hsk 0 1, hsk 0 2, hsk 0 3, hsk 0 4, hsk 0 5, hsk 0 6, hsk 1 1, hsk 1 2, hsk 1 3, hsk 1 4, hsk 1 5, hsk 1 6, hsk 2 2, hsk 2 3, hsk 2 4, hsk 2 5, hsk 2 6, hsk 3 3, hsk 3 4, hsk 3 5, hsk 3 6, hsk 4 4, hsk 4 5, hsk 4 6, hsk 5 5, hsk 5 6, hsk 6 6]
  ext i j
  rw [bvec_apply, ← key i j]
  exact (Complex.conj_eq_iff_re.mp (hr i j)).symm

/-! ## The bracket table and simplicity -/

/-- The bracket, in any ring. -/
def adG {R : Type*} [Ring R] (H M : R) : R := H * M - M * H
/-- `(ad H)²`. -/
def sqG {R : Type*} [Ring R] (H M : R) : R := adG H (adG H M)
/-- `(A + 1)(A + 4)(B + 1)` with `A = (ad H)²`, `B = (ad K)²`. -/
def pHG {R : Type*} [Ring R] (H K M : R) : R :=
  sqG H (sqG H (sqG K M + M) + 4 • (sqG K M + M)) + (sqG H (sqG K M + M) + 4 • (sqG K M + M))
/-- `A (A + 1)`. -/
def pLG {R : Type*} [Ring R] (H M : R) : R := sqG H (sqG H M + M)
/-- `(A + 1)(A + 4) B`. -/
def pABG {R : Type*} [Ring R] (H K M : R) : R :=
  sqG H (sqG H (sqG K M) + 4 • sqG K M) + (sqG H (sqG K M) + 4 • sqG K M)

/-- `H₃ = H₁ + H₂`. -/
def H3z : Matrix I7 I7 ℤ := H1z + H2z

/-- The seven projections, on the basis: each is a multiple of the identity on one block of the root
decomposition (the Cartan block, or one root plane) and zero on the others. -/
def tabH : Fin 14 → ℤ := ![4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def tab1 : Fin 14 → ℤ := ![0, 0, 12, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def tab2 : Fin 14 → ℤ := ![0, 0, 0, 0, 12, 12, 0, 0, 0, 0, 0, 0, 0, 0]
def tab3 : Fin 14 → ℤ := ![0, 0, 0, 0, 0, 0, 12, 12, 0, 0, 0, 0, 0, 0]
def tab4 : Fin 14 → ℤ := ![0, 0, 0, 0, 0, 0, 0, 0, -4, -4, 0, 0, 0, 0]
def tab5 : Fin 14 → ℤ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, -4, 0, 0]
def tab6 : Fin 14 → ℤ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, -4]

set_option maxRecDepth 100000 in
lemma projH_tab : ∀ k, pHG H1z H2z (Bz k) = tabH k • Bz k := by decide +kernel
set_option maxRecDepth 100000 in
lemma proj1_tab : ∀ k, pLG H1z (Bz k) = tab1 k • Bz k := by decide +kernel
set_option maxRecDepth 100000 in
lemma proj2_tab : ∀ k, pLG H2z (Bz k) = tab2 k • Bz k := by decide +kernel
set_option maxRecDepth 100000 in
lemma proj3_tab : ∀ k, pLG H3z (Bz k) = tab3 k • Bz k := by decide +kernel
set_option maxRecDepth 100000 in
lemma proj4_tab : ∀ k, pABG H3z H1z (Bz k) = tab4 k • Bz k := by decide +kernel
set_option maxRecDepth 100000 in
lemma proj5_tab : ∀ k, pABG H2z H1z (Bz k) = tab5 k • Bz k := by decide +kernel
set_option maxRecDepth 100000 in
lemma proj6_tab : ∀ k, pABG H1z H2z (Bz k) = tab6 k • Bz k := by decide +kernel

/-! ### The operators on complex matrices -/

lemma sqG_add (H M N : M7) : sqG H (M + N) = sqG H M + sqG H N := by
  simp only [sqG, adG]; noncomm_ring

lemma sqG_smul (H M : M7) (r : ℝ) : sqG H (r • M) = r • sqG H M := by
  simp only [sqG, adG, mul_smul_comm, smul_mul_assoc, ← smul_sub]

lemma pHG_add (H K M N : M7) : pHG H K (M + N) = pHG H K M + pHG H K N := by
  simp only [pHG, sqG_add, smul_add]; abel
lemma pHG_smul (H K M : M7) (r : ℝ) : pHG H K (r • M) = r • pHG H K M := by
  simp only [pHG, sqG_add, sqG_smul, smul_comm (4 : ℕ) r, ← smul_add]
lemma pLG_add (H M N : M7) : pLG H (M + N) = pLG H M + pLG H N := by
  simp only [pLG, sqG_add]; abel
lemma pLG_smul (H M : M7) (r : ℝ) : pLG H (r • M) = r • pLG H M := by
  simp only [pLG, sqG_add, sqG_smul, ← smul_add]
lemma pABG_add (H K M N : M7) : pABG H K (M + N) = pABG H K M + pABG H K N := by
  simp only [pABG, sqG_add, smul_add]; abel
lemma pABG_smul (H K M : M7) (r : ℝ) : pABG H K (r • M) = r • pABG H K M := by
  simp only [pABG, sqG_add, sqG_smul, smul_comm (4 : ℕ) r, ← smul_add]

/-- An additive, `ℝ`-homogeneous operator, as a linear map. -/
def opLin (P : M7 → M7) (ha : ∀ M N, P (M + N) = P M + P N) (hs : ∀ M (r : ℝ), P (r • M) = r • P M) :
    M7 →ₗ[ℝ] M7 where
  toFun := P
  map_add' := ha
  map_smul' r M := hs M r

lemma castR_sqG (H M : Matrix I7 I7 ℤ) : castR (sqG H M) = sqG (castR H) (castR M) := by
  simp [sqG, adG]
lemma castR_pHG (H K M : Matrix I7 I7 ℤ) : castR (pHG H K M) = pHG (castR H) (castR K) (castR M) := by
  simp only [pHG, castR_sqG, map_add, map_nsmul]
lemma castR_pLG (H M : Matrix I7 I7 ℤ) : castR (pLG H M) = pLG (castR H) (castR M) := by
  simp only [pLG, castR_sqG, map_add]
lemma castR_pABG (H K M : Matrix I7 I7 ℤ) : castR (pABG H K M) = pABG (castR H) (castR K) (castR M) := by
  simp only [pABG, castR_sqG, map_add, map_nsmul]

lemma castR_zsmul (n : ℤ) (M : Matrix I7 I7 ℤ) : castR (n • M) = (n : ℝ) • castR M := by
  rw [map_zsmul, Int.cast_smul_eq_zsmul]

/-- A linear operator acting on the basis by the scalars `tab`. -/
lemma lin_bvec (P : M7 →ₗ[ℝ] M7) (tab : Fin 14 → ℤ) (hP : ∀ k, P (Bc k) = (tab k : ℝ) • Bc k) (c : Fin 14 → ℝ) :
    P (bvec c) = bvec fun k => (tab k : ℝ) * c k := by
  simp only [bvec, map_sum, map_smul, hP, smul_smul]
  exact Finset.sum_congr rfl fun k _ => by rw [mul_comm]

/-- The bracket of a combination of two matrices. -/
lemma ad_comb (X P Q : M7) (a b : ℝ) :
    X * (a • P + b • Q) - (a • P + b • Q) * X = -(a • (P * X - X * P) + b • (Q * X - X * Q)) := by
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]; module

lemma castR_ad (H M : Matrix I7 I7 ℤ) : castR H * castR M - castR M * castR H = castR (adG H M) := by
  simp [adG]

/-- A bracket of basis matrices from the integer table. -/
lemma cad {H M N : Matrix I7 I7 ℤ} {n : ℤ} (h : adG H M = n • N) :
    castR H * castR M - castR M * castR H = (n : ℝ) • castR N := by
  rw [castR_ad, h, castR_zsmul]

/-- A bracket landing in the Cartan subalgebra. -/
lemma cad2 {M N : Matrix I7 I7 ℤ} {a b : ℤ} (h : adG M N = a • Bz 0 + b • Bz 1) :
    castR M * castR N - castR N * castR M = (a : ℝ) • Bc 0 + (b : ℝ) • Bc 1 := by
  rw [castR_ad, h, map_add, castR_zsmul, castR_zsmul]; rfl

/-- A bracket of basis matrices, with a real scalar. -/
lemma cadB {i j k : Fin 14} (n : ℤ) (r : ℝ) (hr : (n : ℝ) = r) (h : adG (Bz i) (Bz j) = n • Bz k) :
    Bc i * Bc j - Bc j * Bc i = r • Bc k := by
  rw [← hr]; exact cad h

/-- A bracket of basis matrices landing in the Cartan subalgebra. -/
lemma cad2B {i j : Fin 14} (a b : ℤ) (h : adG (Bz i) (Bz j) = a • Bz 0 + b • Bz 1) :
    Bc i * Bc j - Bc j * Bc i = (a : ℝ) • Bc 0 + (b : ℝ) • Bc 1 := cad2 h

lemma unsmul {I : Submodule ℝ M7} {r : ℝ} {X : M7} (hr : r ≠ 0) (h : r • X ∈ I) : X ∈ I :=
  (I.smul_mem_iff hr).mp h

lemma bvec_tabH (c : Fin 14 → ℝ) : bvec (fun k => (tabH k : ℝ) * c k) = (4 * c 0) • Bc 0 + (4 * c 1) • Bc 1 := by
  simp [bvec, Fin.sum_univ_succ, tabH]
lemma bvec_tab1 (c : Fin 14 → ℝ) : bvec (fun k => (tab1 k : ℝ) * c k) = (12 * c 2) • Bc 2 + (12 * c 3) • Bc 3 := by
  simp [bvec, Fin.sum_univ_succ, tab1]
lemma bvec_tab2 (c : Fin 14 → ℝ) : bvec (fun k => (tab2 k : ℝ) * c k) = (12 * c 4) • Bc 4 + (12 * c 5) • Bc 5 := by
  simp [bvec, Fin.sum_univ_succ, tab2]
lemma bvec_tab3 (c : Fin 14 → ℝ) : bvec (fun k => (tab3 k : ℝ) * c k) = (12 * c 6) • Bc 6 + (12 * c 7) • Bc 7 := by
  simp [bvec, Fin.sum_univ_succ, tab3]
lemma bvec_tab4 (c : Fin 14 → ℝ) : bvec (fun k => (tab4 k : ℝ) * c k) = (-4 * c 8) • Bc 8 + (-4 * c 9) • Bc 9 := by
  simp [bvec, Fin.sum_univ_succ, tab4]
lemma bvec_tab5 (c : Fin 14 → ℝ) :
    bvec (fun k => (tab5 k : ℝ) * c k) = (-4 * c 10) • Bc 10 + (-4 * c 11) • Bc 11 := by
  simp [bvec, Fin.sum_univ_succ, tab5]
lemma bvec_tab6 (c : Fin 14 → ℝ) :
    bvec (fun k => (tab6 k : ℝ) * c k) = (-4 * c 12) • Bc 12 + (-4 * c 13) • Bc 13 := by
  simp [bvec, Fin.sum_univ_succ, tab6]

/-! ### An ideal that contains one block contains everything -/

section Ideal

variable {I : Submodule ℝ M7} (hbr : ∀ X ∈ G.lie, ∀ Y ∈ I, X * Y - Y * X ∈ I)
include hbr

lemma sqG_mem {H Y : M7} (hH : H ∈ G.lie) (hY : Y ∈ I) : sqG H Y ∈ I := hbr H hH _ (hbr H hH Y hY)

lemma pHG_mem {H K Y : M7} (hH : H ∈ G.lie) (hK : K ∈ G.lie) (hY : Y ∈ I) : pHG H K Y ∈ I := by
  have h1 : sqG K Y + Y ∈ I := I.add_mem (sqG_mem hbr hK hY) hY
  have h2 : sqG H (sqG K Y + Y) + 4 • (sqG K Y + Y) ∈ I := I.add_mem (sqG_mem hbr hH h1) (nsmul_mem h1 4)
  exact I.add_mem (sqG_mem hbr hH h2) h2

lemma pLG_mem {H Y : M7} (hH : H ∈ G.lie) (hY : Y ∈ I) : pLG H Y ∈ I :=
  sqG_mem hbr hH (I.add_mem (sqG_mem hbr hH hY) hY)

lemma pABG_mem {H K Y : M7} (hH : H ∈ G.lie) (hK : K ∈ G.lie) (hY : Y ∈ I) : pABG H K Y ∈ I := by
  have h1 : sqG K Y ∈ I := sqG_mem hbr hK hY
  have h2 : sqG H (sqG K Y) + 4 • sqG K Y ∈ I := I.add_mem (sqG_mem hbr hH h1) (nsmul_mem h1 4)
  exact I.add_mem (sqG_mem hbr hH h2) h2

/-- **A root plane**: if `[H, E] = αF`, `[H, F] = −αE` with `α ≠ 0`, a nonzero `xE + yF` in the ideal puts `E` and
`F` in it. -/
lemma block_mem {H E F : M7} (hH : H ∈ G.lie) {α : ℝ} (hα : α ≠ 0) (hE : H * E - E * H = α • F)
    (hF : H * F - F * H = -α • E) {x y : ℝ} (hxy : x ≠ 0 ∨ y ≠ 0) (hv : x • E + y • F ∈ I) :
    E ∈ I ∧ F ∈ I := by
  have hw : H * (x • E + y • F) - (x • E + y • F) * H = (α * x) • F - (α * y) • E := by
    have e : H * (x • E + y • F) - (x • E + y • F) * H = x • (H * E - E * H) + y • (H * F - F * H) := by
      simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]; module
    rw [e, hE, hF]; module
  have hwI : (α * x) • F - (α * y) • E ∈ I := hw ▸ hbr H hH _ hv
  have hn : α * (x ^ 2 + y ^ 2) ≠ 0 := mul_ne_zero hα (by rcases hxy with h | h <;> positivity)
  constructor
  · apply unsmul hn
    have := I.sub_mem (I.smul_mem (α * x) hv) (I.smul_mem y hwI)
    convert this using 1; module
  · apply unsmul hn
    have := I.add_mem (I.smul_mem (α * y) hv) (I.smul_mem x hwI)
    convert this using 1; module

/-- **A nonzero element of the Cartan subalgebra in the ideal puts `H₁` and `H₂` in it**, through the two short
roots `(1, 0)` and `(0, 1)`. -/
lemma from_cartan {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) (ht : a • Bc 0 + b • Bc 1 ∈ I) : Bc 0 ∈ I ∧ Bc 1 ∈ I := by
  have e5 := cadB (i := 0) (j := 10) (k := 11) 1 1 (by norm_num) (by decide +kernel)
  have f5 := cadB (i := 0) (j := 11) (k := 10) (-1) (-1) (by norm_num) (by decide +kernel)
  have e5' := cadB (i := 1) (j := 10) (k := 11) 0 0 (by norm_num) (by decide +kernel)
  have f5' := cadB (i := 1) (j := 11) (k := 10) 0 0 (by norm_num) (by decide +kernel)
  have e6 := cadB (i := 1) (j := 12) (k := 13) 1 1 (by norm_num) (by decide +kernel)
  have f6 := cadB (i := 1) (j := 13) (k := 12) (-1) (-1) (by norm_num) (by decide +kernel)
  have e6' := cadB (i := 0) (j := 12) (k := 13) 0 0 (by norm_num) (by decide +kernel)
  have f6' := cadB (i := 0) (j := 13) (k := 12) 0 0 (by norm_num) (by decide +kernel)
  have ef5 := cad2B (i := 10) (j := 11) 4 2 (by decide +kernel)
  have ef6 := cad2B (i := 12) (j := 13) 2 4 (by decide +kernel)
  have hF5 : (-a) • Bc 11 ∈ I := by
    have := hbr (Bc 10) (Bc_mem 10) _ ht
    rwa [ad_comb, e5, e5', show -(a • (1 : ℝ) • Bc 11 + b • (0 : ℝ) • Bc 11) = (-a) • Bc 11 by module] at this
  have hE5 : a • Bc 10 ∈ I := by
    have := hbr (Bc 11) (Bc_mem 11) _ ht
    rwa [ad_comb, f5, f5', show -(a • (-1 : ℝ) • Bc 10 + b • (0 : ℝ) • Bc 10) = a • Bc 10 by module] at this
  have hF6 : (-b) • Bc 13 ∈ I := by
    have := hbr (Bc 12) (Bc_mem 12) _ ht
    rwa [ad_comb, e6, e6', show -(a • (0 : ℝ) • Bc 13 + b • (1 : ℝ) • Bc 13) = (-b) • Bc 13 by module] at this
  have hE6 : b • Bc 12 ∈ I := by
    have := hbr (Bc 13) (Bc_mem 13) _ ht
    rwa [ad_comb, f6, f6', show -(a • (0 : ℝ) • Bc 12 + b • (-1 : ℝ) • Bc 12) = b • Bc 12 by module] at this
  have hu : a ≠ 0 → ((4 : ℤ) : ℝ) • Bc 0 + ((2 : ℤ) : ℝ) • Bc 1 ∈ I := fun ha =>
    ef5 ▸ hbr (Bc 10) (Bc_mem 10) _ (unsmul (neg_ne_zero.mpr ha) hF5)
  have hv : b ≠ 0 → ((2 : ℤ) : ℝ) • Bc 0 + ((4 : ℤ) : ℝ) • Bc 1 ∈ I := fun hb =>
    ef6 ▸ hbr (Bc 12) (Bc_mem 12) _ (unsmul (neg_ne_zero.mpr hb) hF6)
  by_cases ha : a = 0
  · have hb : b ≠ 0 := hab.resolve_left (not_not.mpr ha)
    have hH2 : Bc 1 ∈ I := unsmul hb (by simpa [ha] using ht)
    have hH1 : Bc 0 ∈ I := by
      have := I.sub_mem (hv hb) (I.smul_mem 4 hH2)
      exact unsmul (two_ne_zero (α := ℝ)) (by convert this using 1; push_cast; module)
    exact ⟨hH1, hH2⟩
  · by_cases hb : b = 0
    · have hH1 : Bc 0 ∈ I := unsmul ha (by simpa [hb] using ht)
      have hH2 : Bc 1 ∈ I := by
        have := I.sub_mem (hu ha) (I.smul_mem 4 hH1)
        exact unsmul (two_ne_zero (α := ℝ)) (by convert this using 1; push_cast; module)
      exact ⟨hH1, hH2⟩
    · have u := hu ha
      have v := hv hb
      constructor
      · have := I.sub_mem (I.smul_mem (1 / 3) u) (I.smul_mem (1 / 6) v)
        convert this using 1; push_cast; module
      · have := I.sub_mem (I.smul_mem (1 / 3) v) (I.smul_mem (1 / 6) u)
        convert this using 1; push_cast; module

/-- **A root plane in the ideal puts `H₁` and `H₂` in it**: `[E, F]` is a nonzero element of the Cartan
subalgebra. -/
lemma root_case {H E F : M7} (hH : H ∈ G.lie) (hEl : E ∈ G.lie) {α : ℝ} (hα : α ≠ 0)
    (he : H * E - E * H = α • F) (hf : H * F - F * H = -α • E) {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0)
    (hef : E * F - F * E = a • Bc 0 + b • Bc 1) {x y : ℝ} (hxy : x ≠ 0 ∨ y ≠ 0) (hv : x • E + y • F ∈ I) :
    Bc 0 ∈ I ∧ Bc 1 ∈ I := by
  obtain ⟨-, hF⟩ := block_mem hbr hH hα he hf hxy hv
  exact from_cartan hbr hab (hef ▸ hbr E hEl F hF)

/-- **With `H` in the ideal, its root plane is in it.** -/
lemma pair_of_H {H E F : M7} (hHI : H ∈ I) (hE : E ∈ G.lie) (hF : F ∈ G.lie) {α : ℝ} (hα : α ≠ 0)
    (he : H * E - E * H = α • F) (hf : H * F - F * H = -α • E) : E ∈ I ∧ F ∈ I := by
  constructor
  · have := hbr F hF H hHI
    rw [show F * H - H * F = α • E by rw [← neg_sub, hf]; module] at this
    exact unsmul hα this
  · have := hbr E hE H hHI
    rw [show E * H - H * E = (-α) • F by rw [← neg_sub, he]; module] at this
    exact unsmul (neg_ne_zero.mpr hα) this

end Ideal

/-- The brackets of the root planes with the Cartan subalgebra used below, and `[E, F]` for each root. -/
lemma root_tables :
    (Bc 0 * Bc 2 - Bc 2 * Bc 0 = (2 : ℝ) • Bc 3 ∧ Bc 0 * Bc 3 - Bc 3 * Bc 0 = -(2 : ℝ) • Bc 2) ∧
    (Bc 0 * Bc 4 - Bc 4 * Bc 0 = (1 : ℝ) • Bc 5 ∧ Bc 0 * Bc 5 - Bc 5 * Bc 0 = -(1 : ℝ) • Bc 4) ∧
    (Bc 0 * Bc 6 - Bc 6 * Bc 0 = (1 : ℝ) • Bc 7 ∧ Bc 0 * Bc 7 - Bc 7 * Bc 0 = -(1 : ℝ) • Bc 6) ∧
    (Bc 0 * Bc 8 - Bc 8 * Bc 0 = (1 : ℝ) • Bc 9 ∧ Bc 0 * Bc 9 - Bc 9 * Bc 0 = -(1 : ℝ) • Bc 8) ∧
    (Bc 0 * Bc 10 - Bc 10 * Bc 0 = (1 : ℝ) • Bc 11 ∧ Bc 0 * Bc 11 - Bc 11 * Bc 0 = -(1 : ℝ) • Bc 10) ∧
    (Bc 1 * Bc 12 - Bc 12 * Bc 1 = (1 : ℝ) • Bc 13 ∧ Bc 1 * Bc 13 - Bc 13 * Bc 1 = -(1 : ℝ) • Bc 12) :=
  ⟨⟨cadB 2 2 (by norm_num) (by decide +kernel), cadB (-2) (-2) (by norm_num) (by decide +kernel)⟩,
   ⟨cadB 1 1 (by norm_num) (by decide +kernel), cadB (-1) (-1) (by norm_num) (by decide +kernel)⟩,
   ⟨cadB 1 1 (by norm_num) (by decide +kernel), cadB (-1) (-1) (by norm_num) (by decide +kernel)⟩,
   ⟨cadB 1 1 (by norm_num) (by decide +kernel), cadB (-1) (-1) (by norm_num) (by decide +kernel)⟩,
   ⟨cadB 1 1 (by norm_num) (by decide +kernel), cadB (-1) (-1) (by norm_num) (by decide +kernel)⟩,
   ⟨cadB 1 1 (by norm_num) (by decide +kernel), cadB (-1) (-1) (by norm_num) (by decide +kernel)⟩⟩

lemma ef_tables :
    Bc 2 * Bc 3 - Bc 3 * Bc 2 = ((2 : ℤ) : ℝ) • Bc 0 + ((0 : ℤ) : ℝ) • Bc 1 ∧
    Bc 4 * Bc 5 - Bc 5 * Bc 4 = ((0 : ℤ) : ℝ) • Bc 0 + ((-2 : ℤ) : ℝ) • Bc 1 ∧
    Bc 6 * Bc 7 - Bc 7 * Bc 6 = ((2 : ℤ) : ℝ) • Bc 0 + ((2 : ℤ) : ℝ) • Bc 1 ∧
    Bc 8 * Bc 9 - Bc 9 * Bc 8 = ((2 : ℤ) : ℝ) • Bc 0 + ((-2 : ℤ) : ℝ) • Bc 1 ∧
    Bc 10 * Bc 11 - Bc 11 * Bc 10 = ((4 : ℤ) : ℝ) • Bc 0 + ((2 : ℤ) : ℝ) • Bc 1 ∧
    Bc 12 * Bc 13 - Bc 13 * Bc 12 = ((2 : ℤ) : ℝ) • Bc 0 + ((4 : ℤ) : ℝ) • Bc 1 :=
  ⟨cad2B 2 0 (by decide +kernel), cad2B 0 (-2) (by decide +kernel), cad2B 2 2 (by decide +kernel), cad2B 2 (-2) (by decide +kernel),
   cad2B 4 2 (by decide +kernel), cad2B 2 4 (by decide +kernel)⟩

lemma castR_H3 : castR H3z = Bc 0 + Bc 1 := by simp [H3z, Bc, Bz]

/-- **`G₂` is simple**: its Lie algebra `g₂` has no ideal but `0` and itself, and it is not abelian. -/
theorem isSimpleG2 : gaugeG2.IsSimple := by
  unfold gaugeG2 GaugeGroup.IsSimple
  dsimp only
  obtain ⟨⟨e1, f1⟩, ⟨e2, f2⟩, ⟨e3, f3⟩, ⟨e4, f4⟩, ⟨e5, f5⟩, ⟨e6, f6⟩⟩ := root_tables
  obtain ⟨ef1, ef2, ef3, ef4, ef5, ef6⟩ := ef_tables
  refine ⟨⟨Bc 0, Bc_mem 0, Bc 2, Bc_mem 2, ?_⟩, ?_⟩
  · rw [e1]
    intro h
    have := congrFun (congrFun h 0) 5
    simp [Bc, Bz, F1z] at this
  intro I hI hbr
  by_cases hbot : I = ⊥
  · exact Or.inl hbot
  right
  obtain ⟨Y, hY, hY0⟩ := (Submodule.ne_bot_iff I).mp hbot
  set c := crd fun i j => (Y i j).re
  have hYe : Y = bvec c := lie_eq (hI hY)
  have hH3 : Bc 0 + Bc 1 ∈ G.lie := G.lie.add_mem (Bc_mem 0) (Bc_mem 1)
  have proj : ∀ (P : M7 →ₗ[ℝ] M7) (tab : Fin 14 → ℤ), (∀ k, P (Bc k) = (tab k : ℝ) • Bc k) →
      P Y ∈ I → bvec (fun k => (tab k : ℝ) * c k) ∈ I := fun P tab hP hm => by
    rw [← lin_bvec P tab hP c, ← hYe]; exact hm
  have tabP : ∀ (Q : Matrix I7 I7 ℤ → Matrix I7 I7 ℤ) (Qc : M7 → M7) (tab : Fin 14 → ℤ),
      (∀ k, Q (Bz k) = tab k • Bz k) → (∀ k, Qc (Bc k) = castR (Q (Bz k))) →
      ∀ k, Qc (Bc k) = (tab k : ℝ) • Bc k := fun Q Qc tab hQ hc k => by
    rw [hc, hQ, castR_zsmul]; rfl
  have PH := proj (opLin _ (pHG_add (Bc 0) (Bc 1)) (pHG_smul (Bc 0) (Bc 1))) tabH
    (tabP _ _ tabH projH_tab fun k => (castR_pHG _ _ _).symm) (pHG_mem hbr (Bc_mem 0) (Bc_mem 1) hY)
  have P1 := proj (opLin _ (pLG_add (Bc 0)) (pLG_smul (Bc 0))) tab1
    (tabP _ _ tab1 proj1_tab fun k => (castR_pLG _ _).symm) (pLG_mem hbr (Bc_mem 0) hY)
  have P2 := proj (opLin _ (pLG_add (Bc 1)) (pLG_smul (Bc 1))) tab2
    (tabP _ _ tab2 proj2_tab fun k => (castR_pLG _ _).symm) (pLG_mem hbr (Bc_mem 1) hY)
  have P3 := proj (opLin _ (pLG_add (Bc 0 + Bc 1)) (pLG_smul (Bc 0 + Bc 1))) tab3
    (tabP _ _ tab3 proj3_tab fun k => by rw [castR_pLG, castR_H3]; rfl) (pLG_mem hbr hH3 hY)
  have P4 := proj (opLin _ (pABG_add (Bc 0 + Bc 1) (Bc 0)) (pABG_smul (Bc 0 + Bc 1) (Bc 0))) tab4
    (tabP _ _ tab4 proj4_tab fun k => by rw [castR_pABG, castR_H3]; rfl) (pABG_mem hbr hH3 (Bc_mem 0) hY)
  have P5 := proj (opLin _ (pABG_add (Bc 1) (Bc 0)) (pABG_smul (Bc 1) (Bc 0))) tab5
    (tabP _ _ tab5 proj5_tab fun k => (castR_pABG _ _ _).symm) (pABG_mem hbr (Bc_mem 1) (Bc_mem 0) hY)
  have P6 := proj (opLin _ (pABG_add (Bc 0) (Bc 1)) (pABG_smul (Bc 0) (Bc 1))) tab6
    (tabP _ _ tab6 proj6_tab fun k => (castR_pABG _ _ _).symm) (pABG_mem hbr (Bc_mem 0) (Bc_mem 1) hY)
  rw [bvec_tabH] at PH
  rw [bvec_tab1] at P1
  rw [bvec_tab2] at P2
  rw [bvec_tab3] at P3
  rw [bvec_tab4] at P4
  rw [bvec_tab5] at P5
  rw [bvec_tab6] at P6
  have hc : ∃ k, c k ≠ 0 := by
    by_contra hn
    push Not at hn
    exact hY0 (by rw [hYe]; simp [bvec, hn])
  have h12 : (12 : ℝ) ≠ 0 := by norm_num
  have h4 : (-4 : ℝ) ≠ 0 := by norm_num
  have hH : Bc 0 ∈ I ∧ Bc 1 ∈ I := by
    obtain ⟨k, hk⟩ := hc
    fin_cases k
    · exact from_cartan hbr (Or.inl (mul_ne_zero four_ne_zero hk)) PH
    · exact from_cartan hbr (Or.inr (mul_ne_zero four_ne_zero hk)) PH
    · exact root_case hbr (Bc_mem 0) (Bc_mem 2) two_ne_zero e1 f1 (by norm_num) ef1
        (Or.inl (mul_ne_zero h12 hk)) P1
    · exact root_case hbr (Bc_mem 0) (Bc_mem 2) two_ne_zero e1 f1 (by norm_num) ef1
        (Or.inr (mul_ne_zero h12 hk)) P1
    · exact root_case hbr (Bc_mem 0) (Bc_mem 4) one_ne_zero e2 f2 (by norm_num) ef2
        (Or.inl (mul_ne_zero h12 hk)) P2
    · exact root_case hbr (Bc_mem 0) (Bc_mem 4) one_ne_zero e2 f2 (by norm_num) ef2
        (Or.inr (mul_ne_zero h12 hk)) P2
    · exact root_case hbr (Bc_mem 0) (Bc_mem 6) one_ne_zero e3 f3 (by norm_num) ef3
        (Or.inl (mul_ne_zero h12 hk)) P3
    · exact root_case hbr (Bc_mem 0) (Bc_mem 6) one_ne_zero e3 f3 (by norm_num) ef3
        (Or.inr (mul_ne_zero h12 hk)) P3
    · exact root_case hbr (Bc_mem 0) (Bc_mem 8) one_ne_zero e4 f4 (by norm_num) ef4
        (Or.inl (mul_ne_zero h4 hk)) P4
    · exact root_case hbr (Bc_mem 0) (Bc_mem 8) one_ne_zero e4 f4 (by norm_num) ef4
        (Or.inr (mul_ne_zero h4 hk)) P4
    · exact root_case hbr (Bc_mem 0) (Bc_mem 10) one_ne_zero e5 f5 (by norm_num) ef5
        (Or.inl (mul_ne_zero h4 hk)) P5
    · exact root_case hbr (Bc_mem 0) (Bc_mem 10) one_ne_zero e5 f5 (by norm_num) ef5
        (Or.inr (mul_ne_zero h4 hk)) P5
    · exact root_case hbr (Bc_mem 1) (Bc_mem 12) one_ne_zero e6 f6 (by norm_num) ef6
        (Or.inl (mul_ne_zero h4 hk)) P6
    · exact root_case hbr (Bc_mem 1) (Bc_mem 12) one_ne_zero e6 f6 (by norm_num) ef6
        (Or.inr (mul_ne_zero h4 hk)) P6
  obtain ⟨hH1, hH2⟩ := hH
  have hall : ∀ k, Bc k ∈ I := by
    have q1 := pair_of_H hbr hH1 (Bc_mem 2) (Bc_mem 3) two_ne_zero e1 f1
    have q2 := pair_of_H hbr hH1 (Bc_mem 4) (Bc_mem 5) one_ne_zero e2 f2
    have q3 := pair_of_H hbr hH1 (Bc_mem 6) (Bc_mem 7) one_ne_zero e3 f3
    have q4 := pair_of_H hbr hH1 (Bc_mem 8) (Bc_mem 9) one_ne_zero e4 f4
    have q5 := pair_of_H hbr hH1 (Bc_mem 10) (Bc_mem 11) one_ne_zero e5 f5
    have q6 := pair_of_H hbr hH2 (Bc_mem 12) (Bc_mem 13) one_ne_zero e6 f6
    intro k
    fin_cases k
    exacts [hH1, hH2, q1.1, q1.2, q2.1, q2.2, q3.1, q3.2, q4.1, q4.2, q5.1, q5.2, q6.1, q6.2]
  refine le_antisymm hI fun X hX => ?_
  rw [lie_eq hX]
  exact Submodule.sum_mem _ fun k _ => I.smul_mem _ (hall k)

/-! ## No centre -/

/-- A central element commutes, as a matrix, with every element of the Lie algebra. -/
lemma comm_of_central (z : G.El) (hz : ∀ h : G.El, z * h = h * z) {X : M7} (hX : X ∈ G.lie) :
    G.mat z * X = X * G.mat z := by
  have hc : (fun t : ℝ => G.mat z * exp (t • X)) = fun t => exp (t • X) * G.mat z := by
    funext t
    obtain ⟨u, hu⟩ := (YM.Gauge.mem_lie G).mp hX t
    rw [← hu, ← YM.Gauge.mat_mul, ← YM.Gauge.mat_mul, hz u]
  have d1 := (exp_curve X).const_mul (G.mat z)
  have d2 := (exp_curve X).mul_const (G.mat z)
  rw [hc] at d1
  exact d1.unique d2

lemma phi_single (a b c : I7) : phi (Pi.single a 1) (Pi.single b 1) (Pi.single c 1) = epsZ a b c := by
  simp [phi, Pi.single_apply]

lemma phi_smul (ω : ℂ) (x y z : V7) : phi (ω • x) (ω • y) (ω • z) = ω ^ 3 * phi x y z := by
  simp only [phi, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => by ring

/-- **The only scalar matrix in `G₂` is the identity**: a real scalar `ω` with `ω³ = 1` (the three-form is cubic). -/
theorem scalar_eq_one {Z : M7} {ω : ℂ} (hZ : Z = ω • 1) (hr : IsReal Z) (hp : Pres Z) : ω = 1 := by
  have hω : star ω = ω := by
    have := hr 0 0
    rw [hZ] at this
    simpa using this
  have h3 : ω ^ 3 = 1 := by
    have := hp (Pi.single 0 1) (Pi.single 1 1) (Pi.single 3 1)
    rw [hZ] at this
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, phi_smul, phi_single] at this
    have e : epsZ 0 1 3 = 1 := by decide +kernel
    rw [e] at this
    simpa using this
  obtain ⟨r, rfl⟩ : ∃ r : ℝ, ω = r := ⟨ω.re, (Complex.conj_eq_iff_re.mp hω).symm⟩
  have hr3 : r ^ 3 = 1 := by exact_mod_cast h3
  have h1 : (r - 1) * (r ^ 2 + r + 1) = 0 := by linear_combination hr3
  have h2 : r ^ 2 + r + 1 ≠ 0 := (by nlinarith [sq_nonneg (r + 1 / 2)] : (0 : ℝ) < r ^ 2 + r + 1).ne'
  have : r = 1 := by linarith [(mul_eq_zero.mp h1).resolve_right h2]
  rw [this]; simp

set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
/-- **`G₂` has no centre**: a central element commutes with the fourteen basis matrices of its Lie algebra, and
each entry off the diagonal, and each difference of two diagonal entries, is alone in one of those equations; so it
is a scalar, hence the identity. -/
theorem noCentreG2 : ∀ z : G.El, (∀ h : G.El, z * h = h * z) → z = 1 := by
  intro z hz
  have hc : ∀ k, G.mat z * Bc k = Bc k * G.mat z := fun k => comm_of_central z hz (Bc_mem k)
  have hr : IsReal (G.mat z) := z.2.1
  have hp : Pres (G.mat z) := z.2.2
  generalize hZ : G.mat z = Z at hc hr hp
  have fact : ∀ k i j, ∑ l, (Z i l * (Bz k l j : ℂ) - (Bz k i l : ℂ) * Z l j) = 0 := by
    intro k i j
    have := congrFun (congrFun (hc k) i) j
    simp only [Matrix.mul_apply, Bc, castR_apply] at this
    rw [Finset.sum_sub_distrib, this, sub_self]
  have f01 : Z 0 1 = 0 := by
    have h := fact 1 0 5
    simp [Fin.sum_univ_succ, Bz, H1z, H2z, E1z, F1z, E2z, F2z, E3z, F3z, E4z, F4z, E5z, F5z, E6z, F6z] at h
    first | exact h | exact h.symm | linear_combination h | linear_combination -h | linear_combination h / 2 | linear_combination -h / 2
  have f02 : Z 0 2 = 0 := by
    have h := fact 10 0 6
    simp [Fin.sum_univ_succ, Bz, H1z, H2z, E1z, F1z, E2z, F2z, E3z, F3z, E4z, F4z, E5z, F5z, E6z, F6z] at h
    first | exact h | exact h.symm | linear_combination h | linear_combination -h | linear_combination h / 2 | linear_combination -h / 2
  have f03 : Z 0 3 = 0 := by
    have h := fact 0 2 3
    simp [Fin.sum_univ_succ, Bz, H1z, H2z, E1z, F1z, E2z, F2z, E3z, F3z, E4z, F4z, E5z, F5z, E6z, F6z] at h
    first | exact h | exact h.symm | linear_combination h | linear_combination -h | linear_combination h / 2 | linear_combination -h / 2
  have f04 : Z 0 4 = 0 := by
    have h := fact 0 2 4
    simp [Fin.sum_univ_succ, Bz, H1z, H2z, E1z, F1z, E2z, F2z, E3z, F3z, E4z, F4z, E5z, F5z, E6z, F6z] at h
    first | exact h | exact h.symm | linear_combination h | linear_combination -h | linear_combination h / 2 | linear_combination -h / 2
  have f05 : Z 0 5 = 0 := by
    have h := fact 1 0 1
    simp [Fin.sum_univ_succ, Bz, H1z, H2z, E1z, F1z, E2z, F2z, E3z, F3z, E4z, F4z, E5z, F5z, E6z, F6z] at h
    first | exact h | exact h.symm | linear_combination h | linear_combination -h | linear_combination h / 2 | linear_combination -h / 2
  have f06 : Z 0 6 = 0 := by
    have h := fact 0 2 6
    simp [Fin.sum_univ_succ, Bz, H1z, H2z, E1z, F1z, E2z, F2z, E3z, F3z, E4z, F4z, E5z, F5z, E6z, F6z] at h
    first | exact h | exact h.symm | linear_combination h | linear_combination -h | linear_combination h / 2 | linear_combination -h / 2
  have f10 : Z 1 0 = 0 := by
    have h := fact 1 5 0
    simp [Fin.sum_univ_succ, Bz, H1z, H2z, E1z, F1z, E2z, F2z, E3z, F3z, E4z, F4z, E5z, F5z, E6z, F6z] at h
    first | exact h | exact h.symm | linear_combination h | linear_combination -h | linear_combination h / 2 | linear_combination -h / 2
  have f12 : Z 1 2 = 0 := by
    have h := fact 1 5 2
    simp [Fin.sum_univ_succ, Bz, H1z, H2z, E1z, F1z, E2z, F2z, E3z, F3z, E4z, F4z, E5z, F5z, E6z, F6z] at h
    first | exact h | exact h.symm | linear_combination h | linear_combination -h | linear_combination h / 2 | linear_combination -h / 2
  have f13 : Z 1 3 = 0 := by
    have h := fact 0 5 3
    simp [Fin.sum_univ_succ, Bz, H1z, H2z, E1z, F1z, E2z, F2z, E3z, F3z, E4z, F4z, E5z, F5z, E6z, F6z] at h
    first | exact h | exact h.symm | linear_combination h | linear_combination -h | linear_combination h / 2 | linear_combination -h / 2
  have f14 : Z 1 4 = 0 := by
    have h := fact 0 5 4
    simp [Fin.sum_univ_succ, Bz, H1z, H2z, E1z, F1z, E2z, F2z, E3z, F3z, E4z, F4z, E5z, F5z, E6z, F6z] at h
    first | exact h | exact h.symm | linear_combination h | linear_combination -h | linear_combination h / 2 | linear_combination -h / 2
  have f15 : Z 1 5 = 0 := by
    have h := fact 8 1 6
    simp [Fin.sum_univ_succ, Bz, H1z, H2z, E1z, F1z, E2z, F2z, E3z, F3z, E4z, F4z, E5z, F5z, E6z, F6z] at h
    first | exact h | exact h.symm | linear_combination h | linear_combination -h | linear_combination h / 2 | linear_combination -h / 2
  have f16 : Z 1 6 = 0 := by
    have h := fact 0 5 6
    simp [Fin.sum_univ_succ, Bz, H1z, H2z, E1z, F1z, E2z, F2z, E3z, F3z, E4z, F4z, E5z, F5z, E6z, F6z] at h
    first | exact h | exact h.symm | linear_combination h | linear_combination -h | linear_combination h / 2 | linear_combination -h / 2
  have f20 : Z 2 0 = 0 := by
    have h := fact 10 6 0
    simp [Fin.sum_univ_succ, Bz, H1z, H2z, E1z, F1z, E2z, F2z, E3z, F3z, E4z, F4z, E5z, F5z, E6z, F6z] at h
    first | exact h | exact h.symm | linear_combination h | linear_combination -h | linear_combination h / 2 | linear_combination -h / 2
  have f21 : Z 2 1 = 0 := by
    have h := fact 1 2 5
    simp [Fin.sum_univ_succ, Bz, H1z, H2z, E1z, F1z, E2z, F2z, E3z, F3z, E4z, F4z, E5z, F5z, E6z, F6z] at h
    first | exact h | exact h.symm | linear_combination h | linear_combination -h | linear_combination h / 2 | linear_combination -h / 2
  have f23 : Z 2 3 = 0 := by
    have h := fact 0 0 3
    simp [Fin.sum_univ_succ, Bz, H1z, H2z, E1z, F1z, E2z, F2z, E3z, F3z, E4z, F4z, E5z, F5z, E6z, F6z] at h
    first | exact h | exact h.symm | linear_combination h | linear_combination -h | linear_combination h / 2 | linear_combination -h / 2
  have f24 : Z 2 4 = 0 := by
    have h := fact 0 0 4
    simp [Fin.sum_univ_succ, Bz, H1z, H2z, E1z, F1z, E2z, F2z, E3z, F3z, E4z, F4z, E5z, F5z, E6z, F6z] at h
    first | exact h | exact h.symm | linear_combination h | linear_combination -h | linear_combination h / 2 | linear_combination -h / 2
  have f25 : Z 2 5 = 0 := by
    have h := fact 1 2 1
    simp [Fin.sum_univ_succ, Bz, H1z, H2z, E1z, F1z, E2z, F2z, E3z, F3z, E4z, F4z, E5z, F5z, E6z, F6z] at h
    first | exact h | exact h.symm | linear_combination h | linear_combination -h | linear_combination h / 2 | linear_combination -h / 2
  have f26 : Z 2 6 = 0 := by
    have h := fact 0 0 6
    simp [Fin.sum_univ_succ, Bz, H1z, H2z, E1z, F1z, E2z, F2z, E3z, F3z, E4z, F4z, E5z, F5z, E6z, F6z] at h
    first | exact h | exact h.symm | linear_combination h | linear_combination -h | linear_combination h / 2 | linear_combination -h / 2
  have f30 : Z 3 0 = 0 := by
    have h := fact 0 3 2
    simp [Fin.sum_univ_succ, Bz, H1z, H2z, E1z, F1z, E2z, F2z, E3z, F3z, E4z, F4z, E5z, F5z, E6z, F6z] at h
    first | exact h | exact h.symm | linear_combination h | linear_combination -h | linear_combination h / 2 | linear_combination -h / 2
  have f31 : Z 3 1 = 0 := by
    have h := fact 0 3 5
    simp [Fin.sum_univ_succ, Bz, H1z, H2z, E1z, F1z, E2z, F2z, E3z, F3z, E4z, F4z, E5z, F5z, E6z, F6z] at h
    first | exact h | exact h.symm | linear_combination h | linear_combination -h | linear_combination h / 2 | linear_combination -h / 2
  have f32 : Z 3 2 = 0 := by
    have h := fact 0 3 0
    simp [Fin.sum_univ_succ, Bz, H1z, H2z, E1z, F1z, E2z, F2z, E3z, F3z, E4z, F4z, E5z, F5z, E6z, F6z] at h
    first | exact h | exact h.symm | linear_combination h | linear_combination -h | linear_combination h / 2 | linear_combination -h / 2
  have f34 : Z 3 4 = 0 := by
    have h := fact 12 3 6
    simp [Fin.sum_univ_succ, Bz, H1z, H2z, E1z, F1z, E2z, F2z, E3z, F3z, E4z, F4z, E5z, F5z, E6z, F6z] at h
    first | exact h | exact h.symm | linear_combination h | linear_combination -h | linear_combination h / 2 | linear_combination -h / 2
  have f35 : Z 3 5 = 0 := by
    have h := fact 0 3 1
    simp [Fin.sum_univ_succ, Bz, H1z, H2z, E1z, F1z, E2z, F2z, E3z, F3z, E4z, F4z, E5z, F5z, E6z, F6z] at h
    first | exact h | exact h.symm | linear_combination h | linear_combination -h | linear_combination h / 2 | linear_combination -h / 2
  have f36 : Z 3 6 = 0 := by
    have h := fact 1 4 6
    simp [Fin.sum_univ_succ, Bz, H1z, H2z, E1z, F1z, E2z, F2z, E3z, F3z, E4z, F4z, E5z, F5z, E6z, F6z] at h
    first | exact h | exact h.symm | linear_combination h | linear_combination -h | linear_combination h / 2 | linear_combination -h / 2
  have f40 : Z 4 0 = 0 := by
    have h := fact 0 4 2
    simp [Fin.sum_univ_succ, Bz, H1z, H2z, E1z, F1z, E2z, F2z, E3z, F3z, E4z, F4z, E5z, F5z, E6z, F6z] at h
    first | exact h | exact h.symm | linear_combination h | linear_combination -h | linear_combination h / 2 | linear_combination -h / 2
  have f41 : Z 4 1 = 0 := by
    have h := fact 0 4 5
    simp [Fin.sum_univ_succ, Bz, H1z, H2z, E1z, F1z, E2z, F2z, E3z, F3z, E4z, F4z, E5z, F5z, E6z, F6z] at h
    first | exact h | exact h.symm | linear_combination h | linear_combination -h | linear_combination h / 2 | linear_combination -h / 2
  have f42 : Z 4 2 = 0 := by
    have h := fact 0 4 0
    simp [Fin.sum_univ_succ, Bz, H1z, H2z, E1z, F1z, E2z, F2z, E3z, F3z, E4z, F4z, E5z, F5z, E6z, F6z] at h
    first | exact h | exact h.symm | linear_combination h | linear_combination -h | linear_combination h / 2 | linear_combination -h / 2
  have f43 : Z 4 3 = 0 := by
    have h := fact 12 6 3
    simp [Fin.sum_univ_succ, Bz, H1z, H2z, E1z, F1z, E2z, F2z, E3z, F3z, E4z, F4z, E5z, F5z, E6z, F6z] at h
    first | exact h | exact h.symm | linear_combination h | linear_combination -h | linear_combination h / 2 | linear_combination -h / 2
  have f45 : Z 4 5 = 0 := by
    have h := fact 0 4 1
    simp [Fin.sum_univ_succ, Bz, H1z, H2z, E1z, F1z, E2z, F2z, E3z, F3z, E4z, F4z, E5z, F5z, E6z, F6z] at h
    first | exact h | exact h.symm | linear_combination h | linear_combination -h | linear_combination h / 2 | linear_combination -h / 2
  have f46 : Z 4 6 = 0 := by
    have h := fact 1 3 6
    simp [Fin.sum_univ_succ, Bz, H1z, H2z, E1z, F1z, E2z, F2z, E3z, F3z, E4z, F4z, E5z, F5z, E6z, F6z] at h
    first | exact h | exact h.symm | linear_combination h | linear_combination -h | linear_combination h / 2 | linear_combination -h / 2
  have f50 : Z 5 0 = 0 := by
    have h := fact 1 1 0
    simp [Fin.sum_univ_succ, Bz, H1z, H2z, E1z, F1z, E2z, F2z, E3z, F3z, E4z, F4z, E5z, F5z, E6z, F6z] at h
    first | exact h | exact h.symm | linear_combination h | linear_combination -h | linear_combination h / 2 | linear_combination -h / 2
  have f51 : Z 5 1 = 0 := by
    have h := fact 8 6 1
    simp [Fin.sum_univ_succ, Bz, H1z, H2z, E1z, F1z, E2z, F2z, E3z, F3z, E4z, F4z, E5z, F5z, E6z, F6z] at h
    first | exact h | exact h.symm | linear_combination h | linear_combination -h | linear_combination h / 2 | linear_combination -h / 2
  have f52 : Z 5 2 = 0 := by
    have h := fact 1 1 2
    simp [Fin.sum_univ_succ, Bz, H1z, H2z, E1z, F1z, E2z, F2z, E3z, F3z, E4z, F4z, E5z, F5z, E6z, F6z] at h
    first | exact h | exact h.symm | linear_combination h | linear_combination -h | linear_combination h / 2 | linear_combination -h / 2
  have f53 : Z 5 3 = 0 := by
    have h := fact 0 1 3
    simp [Fin.sum_univ_succ, Bz, H1z, H2z, E1z, F1z, E2z, F2z, E3z, F3z, E4z, F4z, E5z, F5z, E6z, F6z] at h
    first | exact h | exact h.symm | linear_combination h | linear_combination -h | linear_combination h / 2 | linear_combination -h / 2
  have f54 : Z 5 4 = 0 := by
    have h := fact 0 1 4
    simp [Fin.sum_univ_succ, Bz, H1z, H2z, E1z, F1z, E2z, F2z, E3z, F3z, E4z, F4z, E5z, F5z, E6z, F6z] at h
    first | exact h | exact h.symm | linear_combination h | linear_combination -h | linear_combination h / 2 | linear_combination -h / 2
  have f56 : Z 5 6 = 0 := by
    have h := fact 0 1 6
    simp [Fin.sum_univ_succ, Bz, H1z, H2z, E1z, F1z, E2z, F2z, E3z, F3z, E4z, F4z, E5z, F5z, E6z, F6z] at h
    first | exact h | exact h.symm | linear_combination h | linear_combination -h | linear_combination h / 2 | linear_combination -h / 2
  have f60 : Z 6 0 = 0 := by
    have h := fact 0 6 2
    simp [Fin.sum_univ_succ, Bz, H1z, H2z, E1z, F1z, E2z, F2z, E3z, F3z, E4z, F4z, E5z, F5z, E6z, F6z] at h
    first | exact h | exact h.symm | linear_combination h | linear_combination -h | linear_combination h / 2 | linear_combination -h / 2
  have f61 : Z 6 1 = 0 := by
    have h := fact 0 6 5
    simp [Fin.sum_univ_succ, Bz, H1z, H2z, E1z, F1z, E2z, F2z, E3z, F3z, E4z, F4z, E5z, F5z, E6z, F6z] at h
    first | exact h | exact h.symm | linear_combination h | linear_combination -h | linear_combination h / 2 | linear_combination -h / 2
  have f62 : Z 6 2 = 0 := by
    have h := fact 0 6 0
    simp [Fin.sum_univ_succ, Bz, H1z, H2z, E1z, F1z, E2z, F2z, E3z, F3z, E4z, F4z, E5z, F5z, E6z, F6z] at h
    first | exact h | exact h.symm | linear_combination h | linear_combination -h | linear_combination h / 2 | linear_combination -h / 2
  have f63 : Z 6 3 = 0 := by
    have h := fact 1 6 4
    simp [Fin.sum_univ_succ, Bz, H1z, H2z, E1z, F1z, E2z, F2z, E3z, F3z, E4z, F4z, E5z, F5z, E6z, F6z] at h
    first | exact h | exact h.symm | linear_combination h | linear_combination -h | linear_combination h / 2 | linear_combination -h / 2
  have f64 : Z 6 4 = 0 := by
    have h := fact 1 6 3
    simp [Fin.sum_univ_succ, Bz, H1z, H2z, E1z, F1z, E2z, F2z, E3z, F3z, E4z, F4z, E5z, F5z, E6z, F6z] at h
    first | exact h | exact h.symm | linear_combination h | linear_combination -h | linear_combination h / 2 | linear_combination -h / 2
  have f65 : Z 6 5 = 0 := by
    have h := fact 0 6 1
    simp [Fin.sum_univ_succ, Bz, H1z, H2z, E1z, F1z, E2z, F2z, E3z, F3z, E4z, F4z, E5z, F5z, E6z, F6z] at h
    first | exact h | exact h.symm | linear_combination h | linear_combination -h | linear_combination h / 2 | linear_combination -h / 2
  have d1 : Z 1 1 = Z 0 0 := by
    have h := fact 2 0 1
    simp [Fin.sum_univ_succ, Bz, H1z, H2z, E1z, F1z, E2z, F2z, E3z, F3z, E4z, F4z, E5z, F5z, E6z, F6z] at h
    first | exact h | exact h.symm | linear_combination h | linear_combination -h | linear_combination h / 2 | linear_combination -h / 2
  have d2 : Z 2 2 = Z 0 0 := by
    have h := fact 0 0 2
    simp [Fin.sum_univ_succ, Bz, H1z, H2z, E1z, F1z, E2z, F2z, E3z, F3z, E4z, F4z, E5z, F5z, E6z, F6z] at h
    first | exact h | exact h.symm | linear_combination h | linear_combination -h | linear_combination h / 2 | linear_combination -h / 2
  have d3 : Z 3 3 = Z 0 0 := by
    have h := fact 6 0 3
    simp [Fin.sum_univ_succ, Bz, H1z, H2z, E1z, F1z, E2z, F2z, E3z, F3z, E4z, F4z, E5z, F5z, E6z, F6z] at h
    first | exact h | exact h.symm | linear_combination h | linear_combination -h | linear_combination h / 2 | linear_combination -h / 2
  have d4 : Z 4 4 = Z 0 0 := by
    have h := fact 7 0 4
    simp [Fin.sum_univ_succ, Bz, H1z, H2z, E1z, F1z, E2z, F2z, E3z, F3z, E4z, F4z, E5z, F5z, E6z, F6z] at h
    first | exact h | exact h.symm | linear_combination h | linear_combination -h | linear_combination h / 2 | linear_combination -h / 2
  have d5 : Z 5 5 = Z 0 0 := by
    have h := fact 3 0 5
    simp [Fin.sum_univ_succ, Bz, H1z, H2z, E1z, F1z, E2z, F2z, E3z, F3z, E4z, F4z, E5z, F5z, E6z, F6z] at h
    first | exact h | exact h.symm | linear_combination h | linear_combination -h | linear_combination h / 2 | linear_combination -h / 2
  have d6 : Z 6 6 = Z 0 0 := by
    have h := fact 11 0 6
    simp [Fin.sum_univ_succ, Bz, H1z, H2z, E1z, F1z, E2z, F2z, E3z, F3z, E4z, F4z, E5z, F5z, E6z, F6z] at h
    first | exact h | exact h.symm | linear_combination h | linear_combination -h | linear_combination h / 2 | linear_combination -h / 2
  have hdiag : Z = Z 0 0 • (1 : M7) := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp <;> assumption
  have h1 : Z = 1 := by rw [hdiag, scalar_eq_one hdiag hr hp, one_smul]
  exact G.mat_injective (hZ.trans (h1.trans G.mat_one.symm))


/-! ## Colour: the stabiliser of the unit `ℓ = e₆` -/

/-- **The derivations that kill `ℓ = e₆` are the Cartan subalgebra and the three long root planes**: an element
of `g₂` kills `e₆` exactly when its six short-root coordinates vanish. Column `6` of the basis is zero on `H₁`, `H₂`
and the long root vectors, and `±2` on one entry of each short root vector. So the stabiliser of `ℓ` in `g₂` is the
eight-dimensional span of `H₁`, `H₂`, `E₁, F₁, E₂, F₂, E₃, F₃`, whose roots `±(2, −1)`, `±(1, −2)`, `±(1, 1)` are
the root system `A₂` of `su(3)`: Baez's colour group as the automorphisms of `𝕆` fixing a square root of `−1`. -/
theorem stab_ell {X : M7} (h : X ∈ G.lie) :
    X *ᵥ Pi.single 6 1 = 0 ↔ ∀ k : Fin 14, 8 ≤ k.val → crd (fun i j => (X i j).re) k = 0 := by
  set c := crd fun i j => (X i j).re
  have hX : X = bvec c := lie_eq h
  have col : ∀ i, (X *ᵥ Pi.single 6 1) i = X i 6 := fun i => by simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have e : ∀ i, X i 6 = ((∑ k, c k * (Bz k i 6 : ℝ) : ℝ) : ℂ) := fun i => by rw [hX, bvec_apply]
  constructor
  · intro h0
    have z : ∀ i, (∑ k, c k * (Bz k i 6 : ℝ)) = 0 := fun i => by
      have := col i
      rw [h0, e, Pi.zero_apply] at this
      exact_mod_cast this.symm
    have z0 := z 0
    have z1 := z 1
    have z2 := z 2
    have z3 := z 3
    have z4 := z 4
    have z5 := z 5
    simp [Fin.sum_univ_succ, Bz, H1z, H2z, E1z, F1z, E2z, F2z, E3z, F3z, E4z, F4z, E5z, F5z, E6z, F6z]
      at z0 z1 z2 z3 z4 z5
    intro k hk
    fin_cases k <;> simp at hk <;> assumption
  · intro hs
    ext i
    rw [col, e]
    have h8 := hs 8 (by decide +kernel)
    have h9 := hs 9 (by decide +kernel)
    have h10 := hs 10 (by decide +kernel)
    have h11 := hs 11 (by decide +kernel)
    have h12 := hs 12 (by decide +kernel)
    have h13 := hs 13 (by decide +kernel)
    fin_cases i <;>
      simp [Fin.sum_univ_succ, Bz, H1z, H2z, E1z, F1z, E2z, F2z, E3z, F3z, E4z, F4z, E5z, F5z, E6z, F6z,
        h8, h9, h10, h11, h12, h13]


/-! ## The vortex doors at `G₂` -/

/-- **`G₂` has no centre**, in the form of `CentrelessDoors`. -/
theorem noCentre : CentrelessDoors.NoCentre gaugeG2 := noCentreG2

/-- **`FamilyScalarCentreHalves` is false at `G₂`**: simple, and its only scalar is the identity. -/
theorem not_familyScalarCentreHalves : ¬ WilsonAreaLaw.FamilyScalarCentreHalves :=
  Centreless.not_familyScalarCentreHalves_of isSimpleG2 fun z ω hz =>
    scalar_eq_one (show (z.val.val : M7) = ω • 1 from hz) z.2.1 z.2.2

open CentrelessDoors VortexDecay

/-- **`FamilyCentreHalves` gives line A's start along a family of `G₂`** that their construction makes. -/
theorem torusStartG2_of_familyCentreHalves (h : FamilyCentreHalves) :
    ∃ (C : YM.Family gaugeG2.core) (o : YM.Extraction.Order), C.Makes ∧ TorusStartAt C o := by
  obtain ⟨C, -, hm, -, horders⟩ := YangMills.constructed.{0, 0} gaugeG2 isSimpleG2 1 one_pos
  obtain ⟨q, S, F, -⟩ := horders Centreless.fullOrder
  exact ⟨C, _, hm, torusStart_of_familyCentreHalves h isSimpleG2 noCentre C hm _ S F⟩

/-- The same for `FluxTelescope.FamilyAreaStartHalves`. -/
theorem torusStartG2_of_areaStartHalves (h : FluxTelescope.FamilyAreaStartHalves) :
    ∃ (C : YM.Family gaugeG2.core) (o : YM.Extraction.Order), C.Makes ∧ TorusStartAt C o := by
  obtain ⟨C, -, hm, -, horders⟩ := YangMills.constructed.{0, 0} gaugeG2 isSimpleG2 1 one_pos
  obtain ⟨q, S, F, -⟩ := horders Centreless.fullOrder
  exact ⟨C, _, hm, torusStart_of_areaStartHalves h isSimpleG2 noCentre C hm _ S F⟩

/-- The same for `SheetDoor.FamilyVortexTwistHalves`. -/
theorem torusStartG2_of_vortexTwistHalves (h : SheetDoor.FamilyVortexTwistHalves) :
    ∃ (C : YM.Family gaugeG2.core) (o : YM.Extraction.Order), C.Makes ∧ TorusStartAt C o := by
  obtain ⟨C, -, hm, -, horders⟩ := YangMills.constructed.{0, 0} gaugeG2 isSimpleG2 1 one_pos
  obtain ⟨q, S, F, -⟩ := horders Centreless.fullOrder
  exact ⟨C, _, hm, torusStart_of_vortexTwistHalves h isSimpleG2 noCentre C hm _ S F⟩

/-- The same for `SheetDoor.FamilySheetPurityHalves`. -/
theorem torusStartG2_of_sheetPurityHalves (h : SheetDoor.FamilySheetPurityHalves) :
    ∃ (C : YM.Family gaugeG2.core) (o : YM.Extraction.Order), C.Makes ∧ TorusStartAt C o := by
  obtain ⟨C, -, hm, -, horders⟩ := YangMills.constructed.{0, 0} gaugeG2 isSimpleG2 1 one_pos
  obtain ⟨q, S, F, -⟩ := horders Centreless.fullOrder
  exact ⟨C, _, hm, torusStart_of_sheetPurityHalves h isSimpleG2 noCentre C hm _ S F⟩

end YangMills.G2Group
