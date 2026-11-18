import YMGap.FluxSectors

/-!
# The Tomboulis–Yaffe inequality: the statement, and its vortex lemma on their lattice (2026-11-18)

Tom, 2026-11-18: "Go to C3" (PLAN §2 C, item C3: "the Tomboulis–Yaffe inequality … Kanazawa's form for SU(N).
Check the exact statement against the paper first").

## The paper, read

T. Kanazawa, *Generalizing the Tomboulis–Yaffe inequality to SU(N) lattice gauge theories and general classical
spin systems*, Ann. Phys. 324 (2009) 1634, arXiv:0808.3442 (read §1–§3.2, pp. 1–20). On a periodic hypercubic
lattice `Λ` with sides `L_μ`, a **vortex** `V` is a stacked set of plaquettes winding round the `d − 2` periodic
directions other than `μ`, `ν`. With `z = e^{2πi/N}`:

* (5)–(6) `Z_Λ` and `Z_Λ^{[k]}`, the Wilson partition function with `Re Tr(z^k U_p)` on the plaquettes of `V`;
* (8) the vortex `⟨O^{[k]}[V]⟩ = Z^{[k]}/Z`; (9) the electric flux `⟨F^{[m]}[V]⟩ = (1/N) Σ_k z^{mk} ⟨O^{[k]}[V]⟩`;
* Lemma 1 (11)–(14): for homologous vortices, `O^{[k]}O^{[k']} = O^{[k+k']}`, `Σ_m F^{[m]} = 1`, and the `F^{[m]}` are
  orthogonal projections (by changes of variables `U → z^k U`);
* **Lemma 2 (17)–(18)**: `0 ≤ ⟨O^{[k]}⟩ ≤ 1` and `0 ≤ ⟨F^{[m]}⟩ ≤ 1` (by site-reflection positivity and the Schwarz
  inequality);
* **Theorem 2 (26)–(28)**: for a rectangle `C` in the plane `(μ, ν)` with area `A_C`, `L_μ = 2^p l_μ`,
  `L_ν = 2^q l_ν`, and a representation `R` of nonzero `N`-ality,

  `|⟨W_R(C)⟩| ≤ 2 {1 − ⟨F^{[0]}[V]⟩}^{A_C/(L_μ L_ν)} = 2 {1 − (1/N) Σ_k ⟨O^{[k]}[V]⟩}^{A_C/(L_μ L_ν)}`.

  The proof: split `⟨W⟩ = ⟨(1 − F^{[0]}[V]) W⟩ + ⟨F^{[0]}[V] W⟩`; move `V` off the loop in the second term (one link of
  `C` changes by `z^k`, so it becomes `⟨F^{[±N(R)]}[V'] W⟩`); bound each term by the Schwarz inequality of reflection
  positivity in a plane through an edge of `C`, which doubles the rectangle (34)–(39), using the projection property
  to merge the reflected vortex; repeat `p + q` times until the rectangle fills the plane.

So the area law follows when `1 − ⟨F^{[0]}⟩ ≈ e^{−ρ L_μ L_ν}` (the vortex free energy decays exponentially in the
cross-section). It is a statement about Wilson loops (confinement), not about the mass gap; for spin systems the
paper's Theorem 5 is the counterpart for two-point functions.

## What is here

On their lattice (`YM.Wilson.Config`), with the vortex `V` the sheet of `FluxSectors.sheetTwist` (the plaquettes in
the plane (`a`, `i`) at one time step and one value of `xᵢ`, wound round the two other directions), on every cubic
torus of even side:

* `vortex`: `⟨O^{[k]}[V]⟩ = Z^{[k]}/Z`; **`vortex_pos`**, **`vortex_le_one`**: Lemma 2 (17).
* `electric`: `⟨F^{[m]}[V]⟩ = (1/q) Σ_k χ(m k) ⟨O^{[k]}[V]⟩`; **`electric_eq_flux`**: it is the flux sector
  `Z_{−m}/Z` of `FluxSectors`; **`electric_nonneg`**, **`electric_le_one`**, `electric_im`: Lemma 2 (18);
  **`sum_electric`**: `Σ_m ⟨F^{[m]}⟩ = 1`, (12).
* **`vortexDeficit`**: `1 − ⟨F^{[0]}⟩ = 1 − (1/q) Σ_k ⟨O^{[k]}⟩`, the base of Theorem 2, and `vortexDeficit_mem`:
  it lies in `[0, 1]`.
* `rectWalk`, `wilsonRect`: the rectangular Wilson loop in the defining representation, and **`TYInequality`**:
  Theorem 2 as a statement, for rectangles in the plane of the vortex (open here).

The positivity here comes from the transfer matrix (`FluxSectors.flux_nonneg`), not from site reflections: it is the
same Lemma 2 by another proof.

## What is not here

Theorem 2 itself. What it needs on their lattice, and what exists:

* reflection positivity in a plane perpendicular to either axis of the rectangle, as a Schwarz inequality for
  observables of a closed half-space: their `YM.Slice.reflected_positive` gives the positivity for any `Cut`; the
  Schwarz form, and the reflection of the vortex operators and of a Wilson line through the plane, are not written;
* the projection identities of Lemma 1 with a Wilson loop inserted, when the change of variables does not touch the
  loop (on the public specification's lattice `TwistedTrace.twistedPartition_add_coboundary` and
  `twistedLoop_add_coboundary` are the two identities without and with a loop);
* the doubling of the rectangle and its closing when it fills the plane.

**The closing, checked 2026-11-18 (before building the doubling).** One doubling step is sound: with the plane `π`
through a leg `CD` of the loop, `W(C) = (1/d) Σ_{αβ} Z_{αβ} (U_{CD})_{βα}` with `Z` the rest of the loop, and the
Schwarz inequality plus `Σ_β |U_{βα}|² = 1` give `|⟨G W(C)⟩| ≤ ⟨G θG · (1/d) tr(Z θZ†)⟩^{1/2}`, where
`(1/d) tr(Z θZ†)` is the Wilson loop of the doubled rectangle. Followed to the end, the doubled loop fills the
plane and becomes `(1/d) tr(P Q P⁻¹ Q⁻¹)`, the commutator of the two Polyakov loops through one point, not `1`.
Kanazawa (§2.2) and Kovács–Tomboulis (hep-lat/0108017, §2, read) state that the loop factors are "completely
eliminated by virtue of the lattice periodicity" and cite Tomboulis–Yaffe, Commun. Math. Phys. 100 (1985) 313, which
was not available here. The step `⟨(1 − F^{[0]}) (1/d) tr(P Q P⁻¹ Q⁻¹)⟩ ≤ ⟨1 − F^{[0]}⟩` is therefore not checked: the
commutator loop is invariant under every central change of variables, but `1 − F^{[0]}` is not pointwise nonnegative,
so no pointwise bound closes it.

`WordLossContraction` is not reduced by this file.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.TomboulisYaffe

open MeasureTheory
open YM YM.Lattice YM.Wilson YM.Slice YangMills.SliceGaussLaw YangMills.FluxSectors
open scoped ComplexOrder

variable {G : Gauge} {n : Side} (a : Axis) {q : ℕ} [NeZero q]

/-- **The vortex** `⟨O^{[k]}[V]⟩ = Z^{[k]}/Z`, for the sheet `V` of the plane (`a`, `i`) at `xᵢ = s`. -/
def vortex (β : ℝ) (z : G.El) (i : Flat a) (s : Per n) (k : ZMod q) : ℝ :=
  twistZ (G := G) (n := n) (sheetTwist a (z ^ k.val) i s) β / partition G n β

/-- **The electric flux** `⟨F^{[m]}[V]⟩ = (1/q) Σ_k χ(m k) ⟨O^{[k]}[V]⟩`. -/
def electric (β : ℝ) (z : G.El) (i : Flat a) (s : Per n) (m : ZMod q) : ℂ :=
  (q : ℂ)⁻¹ * ∑ k : ZMod q, chi q (m * k) * (vortex a β z i s k : ℂ)

/-- **The base of the Tomboulis–Yaffe bound**: `1 − ⟨F^{[0]}⟩ = 1 − (1/q) Σ_k ⟨O^{[k]}⟩`. -/
def vortexDeficit (β : ℝ) (z : G.El) (i : Flat a) (s : Per n) : ℝ :=
  1 - (q : ℝ)⁻¹ * ∑ k : ZMod q, vortex (q := q) a β z i s k

variable {a}

lemma partition_ne (β : ℝ) : (partition G n β : ℂ) ≠ 0 := by
  exact_mod_cast (partition_pos (G := G) (n := n) β).ne'

/-- The vortex is the twisted trace over the partition function. -/
lemma vortex_eq {β : ℝ} {z : G.El} (hz : ∀ h, z * h = h * z) (hzq : z ^ q = 1) (i : Flat a) (s : Per n)
    (k : ZMod q) {N : ℕ} (hN : (n : ℕ) = N + 1) :
    (vortex a β z i s k : ℂ) = twTrace (trans n G a) (heat a β) ((centreTwists a hzq i s).act k) N
      / partition G n β := by
  unfold vortex
  push_cast
  rw [twistZ_eq_twTrace a β hz hzq i s k hN]

lemma twEnergy_cont (τ : Face (Per n) → G.El) : Continuous (twEnergy (G := G) (n := n) τ) := by
  unfold twEnergy faceValue
  fun_prop

/-- **Lemma 2 (17), first half**: the vortex is positive. -/
theorem vortex_pos (β : ℝ) (z : G.El) (i : Flat a) (s : Per n) (k : ZMod q) : 0 < vortex a β z i s k := by
  unfold vortex twistZ
  refine div_pos ?_ (partition_pos (G := G) (n := n) β)
  have hc : Continuous fun U : Config G n => Real.exp (-β * twEnergy (sheetTwist a (z ^ k.val) i s) U) :=
    Real.continuous_exp.comp (continuous_const.mul (twEnergy_cont _))
  refine (integral_pos_iff_support_of_nonneg (fun _ => (Real.exp_pos _).le)
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mpr ?_
  simp only [Function.support, ne_eq, (Real.exp_pos _).ne', not_false_eq_true, Set.setOf_true]
  simp

/-- **Lemma 2 (17), second half**: the vortex is at most one, on every cubic torus of even side. -/
theorem vortex_le_one {β : ℝ} (hβ : 0 ≤ β) {z : G.El} (hz : ∀ h, z * h = h * z) (hzq : z ^ q = 1) (i : Flat a)
    (s : Per n) (k : ZMod q) {m : ℕ} (hn : (n : ℕ) = 2 * m + 1 + 1) : vortex a β z i s k ≤ 1 := by
  unfold vortex
  rw [div_le_one (partition_pos (G := G) (n := n) β)]
  exact (le_abs_self _).trans (abs_twistZ_le a hβ hz hzq i s k hn)

/-- **The electric flux is the flux sector** `Z_{−m}/Z` of `FluxSectors`. -/
theorem electric_eq_flux {β : ℝ} {z : G.El} (hz : ∀ h, z * h = h * z) (hzq : z ^ q = 1) (i : Flat a)
    (s : Per n) (m : ZMod q) {N : ℕ} (hN : (n : ℕ) = N + 1) :
    electric a β z i s m = flux (centreTwists a hzq i s) (heat a β) N (-m) / partition G n β := by
  unfold electric flux
  simp_rw [vortex_eq hz hzq i s _ hN]
  rw [div_eq_mul_inv, mul_assoc, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show -(k * -m) = m * k by ring, div_eq_mul_inv, mul_assoc]

/-- **Lemma 2 (18), first half**: the electric flux is a nonnegative real, on every cubic torus of even side. -/
theorem electric_nonneg {β : ℝ} (hβ : 0 ≤ β) {z : G.El} (hz : ∀ h, z * h = h * z) (hzq : z ^ q = 1)
    (i : Flat a) (s : Per n) (m' : ZMod q) {m : ℕ} (hn : (n : ℕ) = 2 * m + 1 + 1) :
    0 ≤ electric a β z i s m' := by
  rw [electric_eq_flux hz hzq i s m' hn, div_eq_mul_inv]
  refine mul_nonneg (wilson_flux_nonneg hβ hzq i s m (-m')) ?_
  rw [← Complex.ofReal_inv]
  exact Complex.zero_le_real.mpr (inv_nonneg.mpr (partition_pos (G := G) (n := n) β).le)

theorem electric_im {β : ℝ} (hβ : 0 ≤ β) {z : G.El} (hz : ∀ h, z * h = h * z) (hzq : z ^ q = 1)
    (i : Flat a) (s : Per n) (m' : ZMod q) {m : ℕ} (hn : (n : ℕ) = 2 * m + 1 + 1) :
    (electric a β z i s m').im = 0 :=
  ((Complex.nonneg_iff.mp (electric_nonneg hβ hz hzq i s m' hn)).2).symm

/-- **(12)**: the electric fluxes add up to one. -/
theorem sum_electric (β : ℝ) {z : G.El} (hz : ∀ h, z * h = h * z) (hzq : z ^ q = 1) (i : Flat a) (s : Per n)
    {N : ℕ} (hN : (n : ℕ) = N + 1) : ∑ m : ZMod q, electric a β z i s m = 1 := by
  simp_rw [electric_eq_flux hz hzq i s _ hN]
  rw [← Finset.sum_div]
  rw [show ∑ m : ZMod q, flux (centreTwists a hzq i s) (heat a β) N (-m)
      = ∑ m, flux (centreTwists a hzq i s) (heat a β) N m from
    Equiv.sum_comp (Equiv.neg (ZMod q)) _]
  rw [wilson_sum_flux, ← hN, periodZ_side]
  exact div_self (partition_ne β)

/-- **Lemma 2 (18), second half**: each electric flux is at most one. -/
theorem electric_le_one {β : ℝ} (hβ : 0 ≤ β) {z : G.El} (hz : ∀ h, z * h = h * z) (hzq : z ^ q = 1)
    (i : Flat a) (s : Per n) (m' : ZMod q) {m : ℕ} (hn : (n : ℕ) = 2 * m + 1 + 1) :
    (electric a β z i s m').re ≤ 1 := by
  have hsum := congrArg Complex.re (sum_electric β hz hzq i s hn)
  rw [Complex.re_sum, Complex.one_re] at hsum
  rw [← hsum]
  exact Finset.single_le_sum (f := fun m => (electric a β z i s m).re)
    (fun m _ => (Complex.nonneg_iff.mp (electric_nonneg hβ hz hzq i s m hn)).1) (Finset.mem_univ m')

/-- The base of the bound is `1 − ⟨F^{[0]}⟩`. -/
theorem vortexDeficit_eq (β : ℝ) (z : G.El) (i : Flat a) (s : Per n) :
    ((vortexDeficit (q := q) a β z i s : ℝ) : ℂ) = 1 - electric (q := q) a β z i s 0 := by
  unfold vortexDeficit electric
  push_cast
  simp

/-- **The base of the bound lies in `[0, 1]`**, on every cubic torus of even side. -/
theorem vortexDeficit_mem {β : ℝ} (hβ : 0 ≤ β) {z : G.El} (hz : ∀ h, z * h = h * z) (hzq : z ^ q = 1)
    (i : Flat a) (s : Per n) {m : ℕ} (hn : (n : ℕ) = 2 * m + 1 + 1) :
    0 ≤ vortexDeficit (q := q) a β z i s ∧ vortexDeficit (q := q) a β z i s ≤ 1 := by
  have h := congrArg Complex.re (vortexDeficit_eq (q := q) β z i s)
  rw [Complex.ofReal_re, Complex.sub_re, Complex.one_re] at h
  have h0 := (Complex.nonneg_iff.mp (electric_nonneg (q := q) hβ hz hzq i s 0 hn)).1
  have h1 := electric_le_one (q := q) hβ hz hzq i s 0 hn
  constructor <;> linarith

/-! ### The statement of Theorem 2 -/

/-- The boundary of the `R × T` rectangle in the plane (`μ`, `ν`), as a walk. -/
def rectWalk (μ ν : Axis) (R T : ℕ) : Walk :=
  List.replicate R (posDir μ) ++ List.replicate T (posDir ν) ++ List.replicate R (negDir μ)
    ++ List.replicate T (negDir ν)

/-- The rectangular Wilson loop in the defining representation, normalised: `(1/d) tr` of the holonomy. -/
def wilsonRect (U : Config G n) (x : Site n) (μ ν : Axis) (R T : ℕ) : ℂ :=
  (G.mat (travel U x (rectWalk μ ν R T))).trace / G.repDim

variable (a)

/-- **The Tomboulis–Yaffe inequality, Theorem 2 of Kanazawa, for rectangles in the plane of the vortex (open).**
On the cubic torus of side `n`, for every rectangle `R × T` in the plane (`a`, `i`) with `n = 2^p R` and
`n = 2^p' T`, `|⟨W(C)⟩| ≤ 2 (1 − ⟨F^{[0]}[V]⟩)^{R T / n²}`, for a central `z` whose powers move the loop
(`z ↦ ω`, `ω ≠ 1`, in the defining representation). -/
def TYInequality (β : ℝ) (z : G.El) (i : Flat a) (s : Per n) : Prop :=
  ∀ (x : Site n) (R T p p' : ℕ), (n : ℕ) = 2 ^ p * R → (n : ℕ) = 2 ^ p' * T →
    ‖moment β (fun U : Config G n => wilsonRect U x a i.val R T)‖
      ≤ 2 * vortexDeficit (q := q) a β z i s ^ ((R * T : ℝ) / ((n : ℝ) * n))

end YangMills.TomboulisYaffe
