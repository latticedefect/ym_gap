import YMGap.SliceGaussLaw
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-!
# The twisted trace and the flux sectors (2026-11-18)

Tom, 2026-11-18: "Twisted trace (C1)" (PLAN §2 C, item C1: the twisted partition function as a trace, `|Z_twisted| ≤ Z`
and the flux sectors). `TwistedTrace.lean` has the twisted partition function of the lattice law and says that its
identification with a trace over the states of a spatial torus is not formalised. This file does the trace side on
their transfer kernel.

## The twist

On a slice of their lattice (`Leaf G a n`, the spatial links of one time) the **sheet field** is `w` on the links
along a direction `i` in the plane `xᵢ = s` and `1` elsewhere (`sheetField`). For a central `w`:

* the spatial plaquettes do not see it (`smallLoop_sheet`, `potential_sheet`);
* twisting both slices of a time step leaves every temporal plaquette unchanged (`connect_sheet`), so the twist is a
  **symmetry of their kernel**, `K(κX, κY) = K(X, Y)` (`weight_sheet`, **`heat_sheet`**);
* twisting only the later slice multiplies exactly the temporal plaquettes of the sheet by `w⁻¹`
  (`connect_sheet_right`): **one twisted time step is their transfer weight with the 't Hooft twist on the sheet of
  temporal plaquettes in the plane (time, `i`)** (`weight_sheet_right`, `heat_sheet_right`).

For `z` with `z^q = 1` the powers give an action of `ZMod q` on the slices by measure-preserving homeomorphisms
(`sheetPow`, `centreTwists`).

## The twisted trace and the sectors, for any kernel

For a kernel `T` on a compact metric space with a finite measure and an action `κ` of `ZMod q` by
measure-preserving continuous maps (`Twists`):

* `twTrace μ T φ N`: the cyclic integral of `N + 1` kernels `T`, the last followed by `φ`; with `φ` a symmetry of
  `T` it is `Tr(φ T^{N+1})`. `twTrace_id`: with no twist it is their `closed μ (replicate (N + 1) T)`.
* `flux ρ T N e = (1/q) Σ_k χ(−k e) Z(κᵏ)`, `χ` the standard character of `ZMod q`: the sector `e`.
  **`sum_flux`**: `Σₑ Z_e = Z`; **`twTrace_eq_sum_flux`**: `Z(κʳ) = Σₑ χ(r e) Z_e`.
* `closedF_change`: a measure-preserving substitution in each slot. **`closedF_pairFamily`**: the pairing of two
  twisted halves `∫ op(Tκʲ) T ⋯ T (Tκᵏ)` is the twisted trace `Z(κ^{k−j})`.
* **`flux_nonneg`**, `flux_im`: for a continuous Hermitian `T` and an even number `2m + 2` of kernels, every sector
  is real and nonnegative. The sector is the limit of `Tr(Yᴴ Y)`, `Y = Σ_k χ(−k e) S^m B_k`, over their quadrature
  matrices (`TimeKernel.learns`): the sector `e` of the half `T^{m+1}`, squared.
* **`norm_twTrace_le`**: so `|Z(κʳ)| ≤ Z` at every even number of kernels.

The positivity uses neither the symmetry nor centrality: it holds for any measure-preserving action. The symmetry
is what makes the sectors the sectors of a superselection rule: with `K(κX, κY) = K(X, Y)` the twist commutes with
the transfer operator, and `Z_e` is the trace over the states of flux `e`.

## On their kernel

* `heat_star`: their kernel is Hermitian (from `step_positive`).
* **`wilson_flux_nonneg`**: the flux sectors of their transfer kernel are nonnegative at every even time period.
* **`wilson_sum_flux`**: they add up to `periodZ a β (N + 1)`, the Wilson partition function with that time period.
* **`wilson_twisted_le`**: `‖Z(κᵏ)‖ ≤ Z` at every even time period `2m + 2`.

Their tori have sides divisible by four (`Schedule.side_four`), so at the torus's own time period the bound and the
sectors apply.

## The whole torus (Tom, 2026-11-18: "Yes, write it")

* `sheetTwist`: the 't Hooft twist on the faces of their lattice: the plaquettes in the plane (`a`, `i`) at the
  time step from `−1` to `0` whose corner has `xᵢ = s` carry `w` when oriented `(a, i)` (`w⁻¹` oriented `(i, a)`);
  every other face carries `1`. `twEnergy τ`: the Wilson energy with the twist `τ f` multiplying the holonomy of
  every face; **`twistZ τ β`**, the twisted partition function; `twistZ_one`: with no twist it is their `partition`.
* `twCost_spatial`, **`twCost_timely`**: the spatial plaquettes carry no twist, and a twisted temporal plaquette is
  the temporal plaquette of a slice multiplied by the sheet field, in both orientations. **`twEnergy_chain`**,
  **`twBare_chain`**: the twisted energy is the sum over the layers, and the twisted weight the product of the layer
  weights, with the later slice of the step `−1 → 0` twisted.
* `integral_cycle_threads_dep`, **`integral_circle_twisted`**: a circle of layers with one twisted step is the cyclic
  integral `k, …, k, k'`.
* **`twistZ_eq_twTrace`**: on the cubic torus of side `n = N + 1`,
  `Z_twisted = twTrace (heat) κᵏ N`, the trace `Tr(κᵏ K^n)` of their transfer kernel with the centre twist inserted.
* **`abs_twistZ_le`**: so `|Z_twisted| ≤ Z` for the twisted partition function of the whole torus, at every even
  side.

## What is not here

* **The other lattice.** `TwistedTrace.twistedPartition` is on the lattice of the public specification
  (`YangMills.Configuration`), with the twist given by an integer function; the bridge between that lattice and
  theirs (`YM.Wilson.Config`) is not written. The statements here are on their lattice.
* **Odd periods.** The positivity is proved at an even number of kernels; at odd periods it would need the positivity
  of the kernel as an operator, which holds (`step_positive`) but is not used here.
* **The vortex free energy.** `Z(κ)/Z = Σₑ χ(e) Z_e / Σₑ Z_e` is a weighted mean of characters over the flux sectors.
  Tomboulis–Yaffe bound a Wilson loop by a power of `1 − Re Z(κ)/Z`; that inequality (C3) and the decay of the vortex
  free energy are not proved. Nothing here is a step on `WordLossContraction` or on `FamilyOwnStart`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.FluxSectors

open MeasureTheory Filter Function Matrix
open YM YM.TimeKernel YM.Analysis
open scoped Topology BigOperators ComplexOrder ComplexConjugate

/-! ### Cyclic integrals of a family of kernels -/

section Family

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

/-- The cyclic integral of a family of kernels indexed by `Fin N`. -/
def closedF {N : ℕ} (k : Fin N → K X) : ℂ := ∫ p, cycle k p ∂(Measure.pi fun _ : Fin N => μ)

/-- Their cyclic integral of a list is the cyclic integral of the family it lists. -/
theorem closed_ofFn {N : ℕ} (k : Fin N → K X) : closed μ (List.ofFn k) = closedF μ k := by
  have key : ∀ (l : List (K X)) (n : ℕ) (h : l.length = n) (v : Fin n → K X),
      (∀ i, l.get i = v (Fin.cast h i)) → closed μ l = closedF μ v := by
    intro l n h v hv
    subst h
    unfold closed closedF
    rw [show l.get = v from funext fun i => by simpa using hv i]
  exact key (List.ofFn k) N (List.length_ofFn) k (fun i => by simp; rfl)

theorem closed_replicate (N : ℕ) (T : K X) :
    closed μ (List.replicate N T) = closedF μ (fun _ : Fin N => T) := by
  rw [← closed_ofFn, List.ofFn_const]

/-- **A change of variables in every slot.** For measure-preserving equivalences `e i`, the cyclic integral of
`k` is that of the family `k i (e i x) (e (i + 1) y)`. -/
theorem closedF_change [SigmaFinite μ] {N : ℕ} (k : Fin N → K X) (e : Fin N → X ≃ᵐ X)
    (he : ∀ i, MeasurePreserving (e i) μ μ) :
    closedF μ k = closedF μ (fun i x y => k i (e i x) (e (finRotate N i) y)) := by
  unfold closedF
  have hmp : MeasurePreserving (MeasurableEquiv.piCongrRight e) (Measure.pi fun _ : Fin N => μ)
      (Measure.pi fun _ : Fin N => μ) := measurePreserving_pi _ _ he
  rw [← hmp.integral_comp' (cycle k)]
  rfl

end Family

/-! ### Twists -/

section Twist

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] (μ : Measure X)

/-- **An action of `ZMod q` by twists**: continuous maps, adding, preserving `μ`. -/
structure Twists (q : ℕ) where
  act : ZMod q → X → X
  act_add : ∀ j k x, act (j + k) x = act j (act k x)
  act_zero : ∀ x, act 0 x = x
  cont : ∀ k, Continuous (act k)
  preserves : ∀ k, MeasurePreserving (act k) μ μ

variable {μ} {q : ℕ}

lemma Twists.act_neg_act (ρ : Twists μ q) (k : ZMod q) (x : X) : ρ.act (-k) (ρ.act k x) = x := by
  rw [← ρ.act_add, neg_add_cancel, ρ.act_zero]

lemma Twists.act_act_neg (ρ : Twists μ q) (k : ZMod q) (x : X) : ρ.act k (ρ.act (-k) x) = x := by
  rw [← ρ.act_add, add_neg_cancel, ρ.act_zero]

variable [BorelSpace X]

/-- A twist as a measurable equivalence. -/
def Twists.equiv (ρ : Twists μ q) (k : ZMod q) : X ≃ᵐ X where
  toFun := ρ.act k
  invFun := ρ.act (-k)
  left_inv x := ρ.act_neg_act k x
  right_inv x := ρ.act_act_neg k x
  measurable_toFun := (ρ.cont k).measurable
  measurable_invFun := (ρ.cont (-k)).measurable

@[simp] lemma Twists.equiv_apply (ρ : Twists μ q) (k : ZMod q) (x : X) : ρ.equiv k x = ρ.act k x := rfl

end Twist

/-! ### The twisted trace and the flux sectors, for any kernel -/

section Flux

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] (μ : Measure X)

/-- The kernel `T` followed by the map `φ`. -/
def tw (T : K X) (φ : X → X) : K X := fun x y => T x (φ y)

/-- **The twisted trace**: `N + 1` kernels `T` round the circle, the last one followed by the map `φ`. With `φ` a
symmetry of `T` this is `Tr(φ T^{N+1})`, the trace with `φ` inserted once. -/
def twTrace (T : K X) (φ : X → X) (N : ℕ) : ℂ :=
  closedF μ (Fin.snoc (α := fun _ => K X) (fun _ : Fin N => T) (tw T φ))

/-- With no twist it is their cyclic integral of `N + 1` kernels. -/
theorem twTrace_id (T : K X) (N : ℕ) : twTrace μ T id N = closed μ (List.replicate (N + 1) T) := by
  rw [closed_replicate]
  unfold twTrace
  congr 1
  funext i
  induction i using Fin.lastCases with
  | last => rw [Fin.snoc_last]; rfl
  | cast j => rw [Fin.snoc_castSucc]

variable {μ} {q : ℕ} [NeZero q]

/-- The standard character `k ↦ e^{2πik/q}` of `ZMod q`. -/
abbrev chi (q : ℕ) [NeZero q] : AddChar (ZMod q) ℂ := ZMod.stdAddChar (N := q)

lemma chi_star (a : ZMod q) : star (chi q a) = chi q (-a) := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]
  rfl

lemma norm_chi (a : ZMod q) : ‖chi q a‖ = 1 := by
  rw [ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

/-- Orthogonality: `Σₑ χ(−k e) = q` at `k = 0` and `0` otherwise. -/
lemma sum_chi_neg (k : ZMod q) : ∑ e : ZMod q, chi q (-(k * e)) = if k = 0 then (q : ℂ) else 0 := by
  have h := AddChar.sum_mulShift (ψ := chi q) (-k) (ZMod.isPrimitive_stdAddChar q)
  rw [ZMod.card] at h
  rw [show (fun e : ZMod q => chi q (-(k * e))) = fun e => chi q (e * -k) from
    funext fun e => by ring_nf, h]
  simp [neg_eq_zero]

variable (ρ : Twists μ q) (T : K X)

/-- **The flux sectors**: `Z_e = (1/q) Σ_k χ(−k e) · Z(κᵏ)`, the Fourier transform of the twisted traces over the
twists. -/
def flux (N : ℕ) (e : ZMod q) : ℂ :=
  (q : ℂ)⁻¹ * ∑ k : ZMod q, chi q (-(k * e)) * twTrace μ T (ρ.act k) N

/-- **The sectors add up to the trace**: `Σₑ Z_e = Z(κ⁰)`. -/
theorem sum_flux (N : ℕ) : ∑ e, flux ρ T N e = twTrace μ T (ρ.act 0) N := by
  unfold flux
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [← Finset.sum_mul, sum_chi_neg, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  field_simp

/-- **Each twisted trace is a sum over the sectors**: `Z(κʳ) = Σₑ χ(r e) Z_e`. -/
theorem twTrace_eq_sum_flux (N : ℕ) (r : ZMod q) :
    twTrace μ T (ρ.act r) N = ∑ e, chi q (r * e) * flux ρ T N e := by
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  symm
  calc ∑ e, chi q (r * e) * flux ρ T N e
      = ∑ k, ∑ e, (q : ℂ)⁻¹ * twTrace μ T (ρ.act k) N * chi q (-((k - r) * e)) := by
        unfold flux
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun e _ => ?_
        have he : chi q (r * e) * chi q (-(k * e)) = chi q (-((k - r) * e)) := by
          rw [← AddChar.map_add_eq_mul]; congr 1; ring
        rw [← he]; ring
    _ = ∑ k, (q : ℂ)⁻¹ * twTrace μ T (ρ.act k) N * ∑ e, chi q (-((k - r) * e)) := by
        simp_rw [Finset.mul_sum]
    _ = twTrace μ T (ρ.act r) N := by
        simp_rw [sum_chi_neg, sub_eq_zero, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        field_simp

end Flux

/-! ### The sectors are nonnegative, at an even number of kernels -/

section Positive

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X] [CompactSpace X]
  [SecondCountableTopology X] {μ : Measure X} [IsFiniteMeasure μ] {q : ℕ} [NeZero q]
  (ρ : Twists μ q) (T : K X)

/-- The family of `2m + 2` kernels `op(T κʲ), T, …, T, T κᵏ`: the pairing of two twisted halves. -/
def pairFamily (m : ℕ) (j k : ZMod q) : Fin (2 * m + 1 + 1) → K X :=
  Fin.cons (α := fun _ => K X) (op (tw T (ρ.act j)))
    (Fin.snoc (α := fun _ => K X) (fun _ : Fin (2 * m) => T) (tw T (ρ.act k)))

lemma finRotate_eq_zero_iff {n : ℕ} (i : Fin (n + 1)) : finRotate (n + 1) i = 0 ↔ i = Fin.last n := by
  constructor
  · intro h
    by_contra hne
    have h1 := coe_finRotate_of_ne_last hne
    rw [h] at h1
    simp at h1
  · rintro rfl
    exact finRotate_last

/-- **The pairing of two twisted halves is a twisted trace.** The substitution `x₀ ↦ κ^{−j} x₀` in the first slot
moves the twist `κʲ` of the first kernel onto the last: `∫ op(Tκʲ) T ⋯ T (Tκᵏ) = Z(κ^{k−j})`. -/
theorem closedF_pairFamily (hH : ∀ x y, star (T x y) = T y x) (m : ℕ) (j k : ZMod q) :
    closedF μ (pairFamily ρ T m j k) = twTrace μ T (ρ.act (k - j)) (2 * m + 1) := by
  classical
  rw [closedF_change μ (pairFamily ρ T m j k)
    (fun i => if i = 0 then ρ.equiv (-j) else MeasurableEquiv.refl X) (fun i => by
      by_cases hi : i = 0
      · simp only [hi, if_true]; exact ρ.preserves (-j)
      · simp only [hi, if_false]; exact MeasurePreserving.id μ)]
  unfold twTrace
  congr 1
  funext i x y
  induction i using Fin.cases with
  | zero =>
    have h0 : finRotate (2 * m + 1 + 1) 0 ≠ 0 := by
      rw [Ne, finRotate_eq_zero_iff]
      exact (Fin.last_pos (n := 2 * m)).ne
    simp only [if_true, h0, if_false, MeasurableEquiv.refl_apply, Twists.equiv_apply]
    have hR : Fin.snoc (α := fun _ => K X) (fun _ : Fin (2 * m + 1) => T) (tw T (ρ.act (k - j))) 0 = T := by
      rw [show (0 : Fin (2 * m + 1 + 1)) = Fin.castSucc 0 from rfl, Fin.snoc_castSucc]
    rw [hR]
    simp only [pairFamily, Fin.cons_zero, op, tw]
    rw [ρ.act_act_neg, hH]
  | succ l =>
    induction l using Fin.lastCases with
    | last =>
      have h1 : (Fin.last (2 * m)).succ ≠ 0 := Fin.succ_ne_zero _
      have h2 : finRotate (2 * m + 1 + 1) (Fin.last (2 * m)).succ = 0 := by
        rw [Fin.succ_last]; exact finRotate_last
      simp only [h1, if_false, h2, if_true, MeasurableEquiv.refl_apply, Twists.equiv_apply]
      rw [Fin.succ_last, Fin.snoc_last]
      simp only [pairFamily]
      rw [← Fin.succ_last, Fin.cons_succ, Fin.snoc_last]
      simp only [tw]
      rw [← ρ.act_add, sub_eq_add_neg]
    | cast l =>
      have h1 : (Fin.castSucc l).succ ≠ 0 := Fin.succ_ne_zero _
      have h2 : finRotate (2 * m + 1 + 1) (Fin.castSucc l).succ ≠ 0 := by
        rw [Ne, finRotate_eq_zero_iff, Fin.succ_castSucc]
        exact Fin.castSucc_ne_last _
      simp only [h1, if_false, h2, MeasurableEquiv.refl_apply]
      simp only [pairFamily, Fin.cons_succ, Fin.snoc_castSucc]
      rw [Fin.succ_castSucc, Fin.snoc_castSucc]

/-- The quadrature matrices of the pair family multiply to `op(Bʲ) S^{2m} Bᵏ`. -/
lemma prod_pairFamily (Q : Quad X) (m : ℕ) (j k : ZMod q) :
    ((List.ofFn (pairFamily ρ T m j k)).map (sample μ Q)).prod
      = sample μ Q (op (tw T (ρ.act j))) * (sample μ Q T ^ (2 * m) * sample μ Q (tw T (ρ.act k))) := by
  rw [List.map_ofFn, List.ofFn_succ, List.prod_cons, List.ofFn_succ']
  simp [pairFamily, List.ofFn_const, List.prod_replicate]

lemma continuous_pairFamily (hT : Continuous (uncurry T)) (m : ℕ) (j k : ZMod q) (i : Fin (2 * m + 1 + 1)) :
    Continuous (uncurry (pairFamily ρ T m j k i)) := by
  induction i using Fin.cases with
  | zero =>
    simp only [pairFamily, Fin.cons_zero]
    exact continuous_star.comp (hT.comp (continuous_snd.prodMk ((ρ.cont j).comp continuous_fst)))
  | succ l =>
    induction l using Fin.lastCases with
    | last =>
      simp only [pairFamily, Fin.cons_succ, Fin.snoc_last]
      exact hT.comp (continuous_fst.prodMk ((ρ.cont k).comp continuous_snd))
    | cast l =>
      simp only [pairFamily, Fin.cons_succ, Fin.snoc_castSucc]
      exact hT

/-- **The flux sectors are nonnegative**, at an even number `2m + 2` of kernels, for a continuous Hermitian kernel
and any action by twists. `Z_e` is the limit of `Tr(Yᴴ Y)`, `Y = Σ_k χ(−k e) S^m B_k`, over quadratures: the sector
`e` of the half `T^{m+1}`, squared. -/
theorem flux_nonneg (hT : Continuous (uncurry T)) (hH : ∀ x y, star (T x y) = T y x) (m : ℕ) (e : ZMod q) :
    0 ≤ flux ρ T (2 * m + 1) e := by
  set c : ZMod q → ℂ := fun k => chi q (-(k * e)) with hc
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  -- the limit of the traces
  have hlim : Tendsto (fun i => ∑ j, ∑ k, star (c j) * c k *
      (((List.ofFn (pairFamily ρ T m j k)).map (sample μ (Quad.shrink X i))).prod).trace) atTop
      (𝓝 (∑ j, ∑ k, star (c j) * c k * twTrace μ T (ρ.act (k - j)) (2 * m + 1))) := by
    refine tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun k _ => ?_
    refine Tendsto.const_mul _ ?_
    rw [← closedF_pairFamily ρ T hH m j k, ← closed_ofFn]
    refine learns μ _ (by simp [List.ofFn_succ]) fun f hf => ?_
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp hf
    exact continuous_pairFamily ρ T hT m j k i
  -- each term is the trace of `Yᴴ Y`
  have hpos : ∀ i, 0 ≤ ∑ j, ∑ k, star (c j) * c k *
      (((List.ofFn (pairFamily ρ T m j k)).map (sample μ (Quad.shrink X i))).prod).trace := by
    intro i
    set Q := Quad.shrink X i
    set S := sample μ Q T with hSdef
    set B : ZMod q → Holder.M (Fin Q.size) := fun k => sample μ Q (tw T (ρ.act k)) with hBdef
    have hS : Sᴴ = S := by
      rw [hSdef, oriented]
      congr 1
      funext x y
      exact hH y x
    have hterm : ∀ j k, (((List.ofFn (pairFamily ρ T m j k)).map (sample μ Q)).prod).trace
        = ((S ^ m * B j)ᴴ * (S ^ m * B k)).trace := by
      intro j k
      rw [prod_pairFamily, ← oriented, conjTranspose_mul, conjTranspose_pow, hS, two_mul, pow_add]
      simp only [Matrix.mul_assoc, hBdef]
      rfl
    simp_rw [hterm]
    set Y : Holder.M (Fin Q.size) := ∑ k, c k • (S ^ m * B k) with hY
    have hYY : ((Yᴴ * Y).trace) = ∑ j, ∑ k, star (c j) * c k * ((S ^ m * B j)ᴴ * (S ^ m * B k)).trace := by
      rw [hY, conjTranspose_sum, Finset.sum_mul, trace_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, trace_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [conjTranspose_smul, smul_mul_smul_comm, trace_smul, smul_eq_mul]
    rw [← hYY]
    exact (posSemidef_conjTranspose_mul_self Y).trace_nonneg
  have hR := ge_of_tendsto' hlim hpos
  -- the double sum is `q² Z_e`
  have hsum : ∑ j, ∑ k, star (c j) * c k * twTrace μ T (ρ.act (k - j)) (2 * m + 1)
      = (q : ℂ) * ((q : ℂ) * flux ρ T (2 * m + 1) e) := by
    have hf : ∀ j : ZMod q, ∑ k, star (c j) * c k * twTrace μ T (ρ.act (k - j)) (2 * m + 1)
        = ∑ r, chi q (-(r * e)) * twTrace μ T (ρ.act r) (2 * m + 1) := by
      intro j
      have h1 : ∀ k : ZMod q, star (c j) * c k * twTrace μ T (ρ.act (k - j)) (2 * m + 1)
          = (fun r => chi q (-(r * e)) * twTrace μ T (ρ.act r) (2 * m + 1)) (k - j) := by
        intro k
        simp only [hc, chi_star, neg_neg]
        rw [← AddChar.map_add_eq_mul]
        congr 2
        ring
      simp_rw [h1]
      exact Equiv.sum_comp (Equiv.subRight j) (fun r => chi q (-(r * e)) * twTrace μ T (ρ.act r) (2 * m + 1))
    simp_rw [hf]
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    unfold flux
    field_simp
  rw [hsum] at hR
  have hflux : flux ρ T (2 * m + 1) e = (((q : ℝ) * q)⁻¹ : ℝ) * ((q : ℂ) * ((q : ℂ) * flux ρ T (2 * m + 1) e)) := by
    push_cast
    field_simp
  rw [hflux]
  exact mul_nonneg (Complex.zero_le_real.mpr (by positivity)) hR

/-- The sectors are real. -/
theorem flux_im (hT : Continuous (uncurry T)) (hH : ∀ x y, star (T x y) = T y x) (m : ℕ) (e : ZMod q) :
    (flux ρ T (2 * m + 1) e).im = 0 :=
  ((Complex.nonneg_iff.mp (flux_nonneg ρ T hT hH m e)).2).symm

/-- **A twisted trace is at most the untwisted one**: `|Z(κʳ)| ≤ Z`, at an even number of kernels. -/
theorem norm_twTrace_le (hT : Continuous (uncurry T)) (hH : ∀ x y, star (T x y) = T y x) (m : ℕ) (r : ZMod q) :
    ‖twTrace μ T (ρ.act r) (2 * m + 1)‖ ≤ (closed μ (List.replicate (2 * m + 1 + 1) T)).re := by
  have h0 : twTrace μ T (ρ.act 0) (2 * m + 1) = closed μ (List.replicate (2 * m + 1 + 1) T) := by
    rw [← twTrace_id]
    congr 1
    funext x
    exact ρ.act_zero x
  have hn : ∀ e, ‖flux ρ T (2 * m + 1) e‖ = (flux ρ T (2 * m + 1) e).re := by
    intro e
    have h := Complex.nonneg_iff.mp (flux_nonneg ρ T hT hH m e)
    rw [← Complex.re_add_im (flux ρ T (2 * m + 1) e), ← h.2]
    simp [abs_of_nonneg h.1]
  rw [twTrace_eq_sum_flux, ← h0, ← sum_flux, Complex.re_sum]
  calc ‖∑ e, chi q (r * e) * flux ρ T (2 * m + 1) e‖
      ≤ ∑ e, ‖chi q (r * e) * flux ρ T (2 * m + 1) e‖ := norm_sum_le _ _
    _ = ∑ e, (flux ρ T (2 * m + 1) e).re := by
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [norm_mul, norm_chi, one_mul, hn]

end Positive

/-! ### Central elements -/

section Central

variable {M : Type*} [Group M] {c d : M}

lemma inv_central (hc : ∀ h, c * h = h * c) (h : M) : c⁻¹ * h = h * c⁻¹ := by
  calc c⁻¹ * h = c⁻¹ * (h * c) * c⁻¹ := by group
    _ = c⁻¹ * (c * h) * c⁻¹ := by rw [hc h]
    _ = h * c⁻¹ := by group

/-- A plaquette whose links are multiplied by central elements, opposite links by the same one, is unchanged. -/
lemma loop_central (hc : ∀ h, c * h = h * c) (hd : ∀ h, d * h = h * d) (x1 x2 x3 x4 : M) :
    c * x1 * (d * x2) * (c * x3)⁻¹ * (d * x4)⁻¹ = x1 * x2 * x3⁻¹ * x4⁻¹ := by
  calc c * x1 * (d * x2) * (c * x3)⁻¹ * (d * x4)⁻¹
      = x1 * (c * (x2 * d)) * (c⁻¹ * x3⁻¹) * (d⁻¹ * x4⁻¹) := by rw [hc x1, hd x2, hc x3, hd x4]; group
    _ = x1 * (x2 * d * c) * (c⁻¹ * x3⁻¹) * (d⁻¹ * x4⁻¹) := by rw [hc (x2 * d)]
    _ = x1 * x2 * (d * x3⁻¹) * d⁻¹ * x4⁻¹ := by group
    _ = x1 * x2 * (x3⁻¹ * d) * d⁻¹ * x4⁻¹ := by rw [hd x3⁻¹]
    _ = x1 * x2 * x3⁻¹ * x4⁻¹ := by group

/-- A temporal plaquette whose two spatial links are multiplied by the same central element is unchanged. -/
lemma loop_central_one (hc : ∀ h, c * h = h * c) (x1 x2 x3 x4 : M) :
    c * x1 * x2 * (c * x3)⁻¹ * x4⁻¹ = x1 * x2 * x3⁻¹ * x4⁻¹ := by
  calc c * x1 * x2 * (c * x3)⁻¹ * x4⁻¹ = x1 * (c * x2) * (c⁻¹ * x3⁻¹) * x4⁻¹ := by
        rw [hc x1, hc x3]; group
    _ = x1 * (x2 * c) * (c⁻¹ * x3⁻¹) * x4⁻¹ := by rw [hc x2]
    _ = x1 * x2 * x3⁻¹ * x4⁻¹ := by group

/-- If only the later one is multiplied by `c`, the plaquette is multiplied by `c⁻¹`. -/
lemma loop_central_right (hc : ∀ h, c * h = h * c) (x1 x2 x3 x4 : M) :
    x1 * x2 * (c * x3)⁻¹ * x4⁻¹ = c⁻¹ * (x1 * x2 * x3⁻¹ * x4⁻¹) := by
  have hci := inv_central hc
  calc x1 * x2 * (c * x3)⁻¹ * x4⁻¹ = x1 * x2 * x3⁻¹ * (c⁻¹ * x4⁻¹) := by group
    _ = x1 * x2 * x3⁻¹ * (x4⁻¹ * c⁻¹) := by rw [hci x4⁻¹]
    _ = (x1 * x2 * x3⁻¹ * x4⁻¹) * c⁻¹ := by group
    _ = c⁻¹ * (x1 * x2 * x3⁻¹ * x4⁻¹) := (hci _).symm

lemma pow_mod_of_pow_eq_one {z : M} {q : ℕ} (hq : z ^ q = 1) (m : ℕ) : z ^ (m % q) = z ^ m := by
  conv_rhs => rw [← Nat.div_add_mod m q, pow_add, pow_mul, hq, one_pow, one_mul]

end Central

/-! ### On their slice: the centre twist on a sheet -/

section Wilson

open YM.Lattice YM.Wilson YM.Slice YangMills.SliceGaussLaw
open scoped Matrix.Norms.Frobenius

variable {G : Gauge} {n : Side} (a : Axis)

/-- **The sheet field**: `w` on the links along the direction `i` of the slice in the plane `xᵢ = s`, and `1` on
the other links. Multiplying a slice by it is the centre twist of 't Hooft on that sheet. -/
def sheetField (w : G.El) (i : Flat a) (s : Per n) : Leaf G a n := fun p => if p.2 = i ∧ p.1 i = s then w else 1

variable {a}

lemma sheetField_central {w : G.El} (hw : ∀ h, w * h = h * w) (i : Flat a) (s : Per n) (p : Tile a n) (h : G.El) :
    sheetField a w i s p * h = h * sheetField a w i s p := by
  unfold sheetField
  split_ifs
  · exact hw h
  · simp

/-- Moving a link of direction `b` along another direction `c` does not move it off the sheet or onto it. -/
lemma sheetField_forward (w : G.El) (i : Flat a) (s : Per n) (v : Row a n) {b c : Flat a} (hbc : b ≠ c) :
    sheetField a w i s (forward a v c, b) = sheetField a w i s (v, b) := by
  unfold sheetField
  by_cases hb : b = i
  · subst hb
    have h1 : forward a v c b = v b := by
      simp [forward, hbc]
    simp only [h1]
  · simp [hb]

/-- **The spatial plaquettes do not see the centre twist.** -/
theorem smallLoop_sheet {w : G.El} (hw : ∀ h, w * h = h * w) (i : Flat a) (s : Per n) (X : Leaf G a n)
    (f : SmallFace a n) : smallLoop a (sheetField a w i s * X) f = smallLoop a X f := by
  obtain ⟨v, ⟨⟨b, c⟩, hbc⟩⟩ := f
  have hne : b ≠ c := by
    intro h
    rw [h] at hbc
    exact lt_irrefl _ hbc
  simp only [smallLoop, Pi.mul_apply]
  rw [sheetField_forward w i s v hne, sheetField_forward w i s v (Ne.symm hne)]
  exact loop_central (sheetField_central hw i s _) (sheetField_central hw i s _) _ _ _ _

theorem potential_sheet {w : G.El} (hw : ∀ h, w * h = h * w) (i : Flat a) (s : Per n) (X : Leaf G a n) :
    potential a (sheetField a w i s * X) = potential a X := by
  unfold potential
  simp_rw [smallLoop_sheet hw i s X]

/-- **The centre twist of both slices leaves every temporal plaquette unchanged.** -/
theorem connect_sheet {w : G.El} (hw : ∀ h, w * h = h * w) (i : Flat a) (s : Per n) (X Y : Leaf G a n)
    (u : Thread G a n) (p : Tile a n) :
    connect a (sheetField a w i s * X) (sheetField a w i s * Y) u p = connect a X Y u p := by
  simp only [connect, Pi.mul_apply]
  exact loop_central_one (sheetField_central hw i s p) _ _ _ _

/-- **The centre twist of the later slice is the 't Hooft twist of the temporal plaquettes on the sheet**: each is
multiplied by `w⁻¹`, the others are unchanged. -/
theorem connect_sheet_right {w : G.El} (hw : ∀ h, w * h = h * w) (i : Flat a) (s : Per n) (X Y : Leaf G a n)
    (u : Thread G a n) (p : Tile a n) :
    connect a X (sheetField a w i s * Y) u p = (sheetField a w i s p)⁻¹ * connect a X Y u p := by
  simp only [connect, Pi.mul_apply]
  exact loop_central_right (sheetField_central hw i s p) _ _ _ _

theorem weight_sheet {w : G.El} (hw : ∀ h, w * h = h * w) (i : Flat a) (s : Per n) (β : ℝ)
    (X Y : Leaf G a n) (u : Thread G a n) :
    YM.Slice.weight a β (sheetField a w i s * X) (sheetField a w i s * Y) u = YM.Slice.weight a β X Y u := by
  unfold YM.Slice.weight evenPart transition
  simp_rw [potential_sheet hw i s, connect_sheet hw i s]

/-- **The centre twist is a symmetry of their transfer kernel**: `K(κX, κY) = K(X, Y)`. -/
theorem heat_sheet {w : G.El} (hw : ∀ h, w * h = h * w) (i : Flat a) (s : Per n) (β : ℝ) (X Y : Leaf G a n) :
    heat a β (sheetField a w i s * X) (sheetField a w i s * Y) = heat a β X Y := by
  unfold heat
  simp_rw [weight_sheet hw i s]

/-- **One twisted time step is the transfer weight with the 't Hooft twist on the sheet**: the temporal plaquettes
of the sheet carry `w⁻¹`. -/
theorem weight_sheet_right {w : G.El} (hw : ∀ h, w * h = h * w) (i : Flat a) (s : Per n) (β : ℝ)
    (X Y : Leaf G a n) (u : Thread G a n) :
    YM.Slice.weight a β X (sheetField a w i s * Y) u
      = evenPart a β X * Real.exp (-β * ∑ v, G.price ((sheetField a w i s v)⁻¹ * connect a X Y u v))
        * evenPart a β Y := by
  unfold YM.Slice.weight transition
  rw [show evenPart a β (sheetField a w i s * Y) = evenPart a β Y by
    unfold evenPart; rw [potential_sheet hw i s]]
  simp_rw [connect_sheet_right hw i s]

/-- The kernel `K(X, κY)` is the thread integral of the twisted weight. -/
theorem heat_sheet_right {w : G.El} (hw : ∀ h, w * h = h * w) (i : Flat a) (s : Per n) (β : ℝ)
    (X Y : Leaf G a n) :
    heat a β X (sheetField a w i s * Y) = ∫ u, ((evenPart a β X * Real.exp (-β * ∑ v,
      G.price ((sheetField a w i s v)⁻¹ * connect a X Y u v)) * evenPart a β Y : ℝ) : ℂ) ∂(threads n G a) := by
  unfold heat
  simp_rw [weight_sheet_right hw i s]

/-! ### The action of `ZMod q` -/

variable {q : ℕ} [NeZero q] {z : G.El}

/-- The `k`-th power of the sheet field. -/
def sheetPow (z : G.El) (i : Flat a) (s : Per n) (k : ZMod q) : Leaf G a n := sheetField a (z ^ k.val) i s

lemma sheetPow_add (hzq : z ^ q = 1) (i : Flat a) (s : Per n) (j k : ZMod q) :
    sheetPow (a := a) z i s (j + k) = sheetPow z i s j * sheetPow z i s k := by
  funext p
  simp only [sheetPow, sheetField, Pi.mul_apply]
  split_ifs
  · rw [ZMod.val_add, pow_mod_of_pow_eq_one hzq, pow_add]
  · simp

lemma sheetPow_zero (i : Flat a) (s : Per n) : sheetPow (a := a) (q := q) z i s 0 = 1 := by
  funext p
  simp [sheetPow, sheetField]

variable (a)

/-- **The centre twists on a sheet**, an action of `ZMod q` on the slices, for a central `z` with `z^q = 1`. -/
def centreTwists (hzq : z ^ q = 1) (i : Flat a) (s : Per n) :
    Twists (trans n G a) q where
  act k X := sheetPow z i s k * X
  act_add j k X := by rw [sheetPow_add hzq, mul_assoc]
  act_zero X := by rw [sheetPow_zero, one_mul]
  cont k := continuous_const_mul _
  preserves k := measurePreserving_mul_left (trans n G a) _

variable {a}

lemma centreTwists_act (hzq : z ^ q = 1) (i : Flat a) (s : Per n) (k : ZMod q)
    (X : Leaf G a n) : (centreTwists a hzq i s).act k X = sheetField a (z ^ k.val) i s * X := rfl

lemma pow_central (hz : ∀ h, z * h = h * z) (m : ℕ) (h : G.El) : z ^ m * h = h * z ^ m :=
  ((Commute.pow_left (show Commute z h from hz h) m)).eq

/-- Their kernel is Hermitian, for `β ≥ 0`. -/
theorem heat_star {β : ℝ} (hβ : 0 ≤ β) (X Y : Leaf G a n) : star (heat a β X Y) = heat a β Y X := by
  have h := (step_positive a (G := G) (n := n) hβ 2 ![X, Y]).isHermitian.apply 1 0
  simpa using h

/-- **The flux sectors of their kernel are nonnegative**, at every even time period `2m + 2`. -/
theorem wilson_flux_nonneg {β : ℝ} (hβ : 0 ≤ β) (hzq : z ^ q = 1) (i : Flat a)
    (s : Per n) (m : ℕ) (e : ZMod q) :
    0 ≤ flux (centreTwists a hzq i s) (heat a β) (2 * m + 1) e := by
  letI : @BorelSpace (Leaf G a n) (MetricSpace.toPseudoMetricSpace (α := Leaf G a n)).toUniformSpace.toTopologicalSpace (inferInstance : MeasurableSpace _) := instBorelSpaceLeaf _
  letI : @SecondCountableTopology (Leaf G a n) (MetricSpace.toPseudoMetricSpace (α := Leaf G a n)).toUniformSpace.toTopologicalSpace := instSecondCountableTopologyLeaf _
  letI : @CompactSpace (Leaf G a n) (MetricSpace.toPseudoMetricSpace (α := Leaf G a n)).toUniformSpace.toTopologicalSpace := (inferInstance : CompactSpace (Leaf G a n))
  exact flux_nonneg (centreTwists a hzq i s) (heat a β) (heat_cont a β) (heat_star hβ) m e

/-- **The flux sectors add up to the partition function** with time period `N + 1`. -/
theorem wilson_sum_flux (β : ℝ) (hzq : z ^ q = 1) (i : Flat a) (s : Per n) (N : ℕ) :
    ∑ e, flux (centreTwists a hzq i s) (heat a β) N e = periodZ (G := G) (n := n) a β (N + 1) := by
  rw [sum_flux, periodZ, ← twTrace_id]
  congr 1
  funext X
  exact (centreTwists a hzq i s).act_zero X

/-- **The twisted partition function is at most the untwisted one**, at every even time period `2m + 2`:
`|Tr(κᵏ K^{2m+2})| ≤ Tr(K^{2m+2})`. -/
theorem wilson_twisted_le {β : ℝ} (hβ : 0 ≤ β) (hzq : z ^ q = 1) (i : Flat a)
    (s : Per n) (m : ℕ) (k : ZMod q) :
    ‖twTrace (trans n G a) (heat a β) ((centreTwists a hzq i s).act k) (2 * m + 1)‖
      ≤ (periodZ (G := G) (n := n) a β (2 * m + 1 + 1)).re := by
  letI : @BorelSpace (Leaf G a n) (MetricSpace.toPseudoMetricSpace (α := Leaf G a n)).toUniformSpace.toTopologicalSpace (inferInstance : MeasurableSpace _) := instBorelSpaceLeaf _
  letI : @SecondCountableTopology (Leaf G a n) (MetricSpace.toPseudoMetricSpace (α := Leaf G a n)).toUniformSpace.toTopologicalSpace := instSecondCountableTopologyLeaf _
  letI : @CompactSpace (Leaf G a n) (MetricSpace.toPseudoMetricSpace (α := Leaf G a n)).toUniformSpace.toTopologicalSpace := (inferInstance : CompactSpace (Leaf G a n))
  exact norm_twTrace_le (centreTwists a hzq i s) (heat a β) (heat_cont a β) (heat_star hβ) m k

end Wilson

/-! ### The whole torus: the twisted lattice integral is the twisted trace -/

section Circle

variable {L T : Type*}
  [TopologicalSpace L] [CompactSpace L] [MeasurableSpace L] [BorelSpace L] [SecondCountableTopology L]
  [TopologicalSpace T] [CompactSpace T] [MeasurableSpace T] [BorelSpace T] [SecondCountableTopology T]
  (μL : Measure L) [IsFiniteMeasure μL] (μT : Measure T) [IsFiniteMeasure μT]

/-- The threads integrate layer by layer, with a weight that may depend on the layer (`TorusLattice`'s
`integral_cycle_threads` with `w i` in place of `w`). -/
theorem integral_cycle_threads_dep {ι : Type*} [Fintype ι] (s : ι → ι) (w : ι → L → L → T → ℝ)
    (hw : ∀ i, Continuous fun z : L × L × T => w i z.1 z.2.1 z.2.2) :
    ∫ F : ι → L × T, ∏ i, w i (F i).1 (F (s i)).1 (F i).2 ∂(Measure.pi fun _ => μL.prod μT)
      = ∫ X : ι → L, ∏ i, (∫ u, w i (X i) (X (s i)) u ∂μT) ∂(Measure.pi fun _ => μL) := by
  have he := measurePreserving_arrowProdEquivProdArrow L T ι (fun _ => μL) (fun _ => μT)
  have h1 : ∫ F : ι → L × T, ∏ i, w i (F i).1 (F (s i)).1 (F i).2 ∂(Measure.pi fun _ => μL.prod μT)
      = ∫ p : (ι → L) × (ι → T), ∏ i, w i (p.1 i) (p.1 (s i)) (p.2 i)
          ∂((Measure.pi fun _ => μL).prod (Measure.pi fun _ => μT)) :=
    he.integral_comp' (fun p : (ι → L) × (ι → T) => ∏ i, w i (p.1 i) (p.1 (s i)) (p.2 i))
  have hc : Continuous fun p : (ι → L) × (ι → T) => ∏ i, w i (p.1 i) (p.1 (s i)) (p.2 i) :=
    continuous_finsetProd _ fun i _ =>
      (hw i).comp (show Continuous fun p : (ι → L) × (ι → T) => (p.1 i, p.1 (s i), p.2 i) by fun_prop)
  have hint : Integrable (fun p : (ι → L) × (ι → T) => ∏ i, w i (p.1 i) (p.1 (s i)) (p.2 i))
      ((Measure.pi fun _ => μL).prod (Measure.pi fun _ => μT)) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [h1, integral_prod _ hint]
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  exact integral_fintype_prod_eq_prod (fun i x => w i (X i) (X (s i)) x)

/-- **A circle of layers with one twisted step is a cyclic integral.** The step from the layer `−1` to the layer
`0` has the weight `w'`, the others `w`; with `k`, `k'` their thread integrals, the integral over the circle of
layers is the cyclic integral of `k, …, k, k'`. -/
theorem integral_circle_twisted (N : ℕ) [NeZero N] (w w' : L → L → T → ℝ)
    (hw : Continuous fun z : L × L × T => w z.1 z.2.1 z.2.2)
    (hw' : Continuous fun z : L × L × T => w' z.1 z.2.1 z.2.2) (k k' : K L)
    (hk : ∀ X Y, k X Y = ((∫ u, w X Y u ∂μT : ℝ) : ℂ)) (hk' : ∀ X Y, k' X Y = ((∫ u, w' X Y u ∂μT : ℝ) : ℂ)) :
    ((∫ F : ZMod N → L × T, ∏ t, (if t = -1 then w' else w) (F t).1 (F (t + 1)).1 (F t).2
        ∂(Measure.pi fun _ => μL.prod μT) : ℝ) : ℂ)
      = closedF μL (fun i : Fin N => if (i : ℕ) = N - 1 then k' else k) := by
  cases N with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m =>
    have h1 := integral_cycle_threads_dep μL μT (ι := Fin (m + 1)) (fun i => i + 1)
      (fun t => if t = -1 then w' else w) (fun t => by split_ifs; exacts [hw', hw])
    have hi : ∀ i : Fin (m + 1), (i : ℕ) = m ↔ i = -1 := by
      intro i
      rw [Fin.ext_iff, Fin.coe_neg_one]
    have h2 : closedF μL (fun i : Fin (m + 1) => if (i : ℕ) = m + 1 - 1 then k' else k)
        = ((∫ X : Fin (m + 1) → L, ∏ i, (∫ u, (if i = -1 then w' else w) (X i) (X (i + 1)) u ∂μT)
            ∂(Measure.pi fun _ => μL) : ℝ) : ℂ) := by
      unfold closedF
      rw [show (fun p : Fin (m + 1) → L => cycle (fun i : Fin (m + 1) => if (i : ℕ) = m + 1 - 1 then k' else k) p)
          = fun p => (((∏ i, (∫ u, (if i = -1 then w' else w) (p i) (p (i + 1)) u ∂μT)) : ℝ) : ℂ) from
        funext fun p => by
          unfold cycle
          push_cast
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [finRotate_apply]
          by_cases h : i = -1
          · rw [if_pos ((hi i).mpr h), if_pos h, hk']
          · rw [if_neg (mt (hi i).mp h), if_neg h, hk]]
      exact integral_ofReal
    rw [h2, ← h1]
    rfl

end Circle

section Torus

open YM.Lattice YM.Wilson YM.Slice YangMills.SliceGaussLaw
open scoped Matrix.Norms.Frobenius

variable {G : Gauge} {n : Side} (a : Axis)

/-- **The 't Hooft twist on a sheet, on the faces of their lattice.** The plaquettes in the plane of the axis `a`
and the direction `i`, at the time step from `−1` to `0` along `a`, whose corner has `xᵢ = s`, carry `w⁻¹` when
oriented `(i, a)` and `w` when oriented `(a, i)`: the plaquette oriented `(a, i)` carries `w`. Every other face
carries `1`. -/
def sheetTwist (w : G.El) (i : Flat a) (s : Per n) (f : Face (Per n)) : G.El :=
  if f.1 a = -1 ∧ f.1 i.val = s then
    (if f.2.val = (i.val, a) then w⁻¹ else if f.2.val = (a, i.val) then w else 1)
  else 1

/-- **The Wilson energy with a twist** `τ f` multiplying the holonomy of every face. -/
def twEnergy (τ : Face (Per n) → G.El) (U : Config G n) : ℝ := ∑ p, G.price (τ p * faceValue U p)

/-- **The partition function with a twist.** -/
def twistZ (τ : Face (Per n) → G.El) (β : ℝ) : ℝ := ∫ U, Real.exp (-β * twEnergy τ U) ∂(prior G n)

/-- With no twist it is their partition function. -/
theorem twistZ_one (β : ℝ) : twistZ (G := G) (n := n) (fun _ => 1) β = partition G n β := by
  unfold twistZ partition bare twEnergy energy
  simp

variable {a}

lemma sheetField_one (i : Flat a) (s : Per n) : sheetField a (1 : G.El) i s = 1 := by
  funext p
  simp [sheetField]

lemma ite_central {w : G.El} (hw : ∀ h, w * h = h * w) (P : Prop) [Decidable P] (h : G.El) :
    (if P then w else 1) * h = h * (if P then w else 1) := by
  split_ifs
  · exact hw h
  · simp

/-- The spatial plaquettes carry no twist. -/
lemma sheetTwist_spatial (w : G.El) (i : Flat a) (s : Per n) (z : Per n) (f : SmallFace a n) :
    sheetTwist a w i s (spatialFace a z f) = 1 := by
  obtain ⟨v, ⟨⟨b, c⟩, h⟩⟩ := f
  have h1 : ((b.val, c.val) : Axis × Axis) ≠ (i.val, a) := fun e => c.property (congrArg Prod.snd e)
  have h2 : ((b.val, c.val) : Axis × Axis) ≠ (a, i.val) := fun e => b.property (congrArg Prod.fst e)
  unfold sheetTwist spatialFace
  simp [h1, h2]

lemma twCost_spatial (w : G.El) (i : Flat a) (s : Per n) (x : Circle G a n) (z : Per n) (f : SmallFace a n) :
    G.price (sheetTwist a w i s (spatialFace a z f) * faceValue (chain a x) (spatialFace a z f))
      = G.price (smallLoop a (x z).1 f) := by
  rw [sheetTwist_spatial, one_mul, raw_cost]

/-- **A temporal plaquette with the twist is the temporal plaquette of a twisted later slice**: at the step from
`−1` to `0` the later slice is multiplied by the sheet field; at the other steps nothing changes. -/
lemma twCost_timely {w : G.El} (hw : ∀ h, w * h = h * w) (i : Flat a) (s : Per n) (x : Circle G a n)
    (z : Per n) (v : Tile a n) :
    G.price (sheetTwist a w i s (timely a z v) * faceValue (chain a x) (timely a z v))
      = G.price (connect a (x z).1 (sheetField a (if z = -1 then w else 1) i s * (x (z + 1)).1) (x z).2 v) := by
  obtain ⟨u, b⟩ := v
  have hc := sheetField_central (ite_central hw (z = -1)) i s (u, b)
  rw [connect_sheet_right (ite_central hw (z = -1)) i s]
  have he : travel (chain a x) (plane a z u) (square b.val a) = connect a (x z).1 (x (z + 1)).1 (x z).2 (u, b) := by
    rw [square_val]; simp [connect]
  have hbi : ((b : Axis) = (i : Axis)) ↔ b = i := Subtype.val_inj
  rcases lt_or_gt_of_ne b.property with h | h
  · have hf : faceValue (chain a x) (timely a z (u, b)) = connect a (x z).1 (x (z + 1)).1 (x z).2 (u, b) := by
      simp only [timely, PlaqAxes.ordered, min_eq_left h.le, max_eq_right h.le, faceValue, he]
    have hτ : sheetTwist a w i s (timely a z (u, b)) = (sheetField a (if z = -1 then w else 1) i s (u, b))⁻¹ := by
      unfold sheetTwist timely sheetField
      simp only [PlaqAxes.ordered, min_eq_left h.le, max_eq_right h.le, plane_pos, plane_row]
      have hne : ((b : Axis), a) ≠ (a, (i : Axis)) := fun e => b.property (congrArg Prod.fst e)
      by_cases hz : z = -1 <;> by_cases hb : b = i <;> by_cases hu : u i = s <;>
        simp [hz, hb, hu, hne, Prod.ext_iff, hbi]
    rw [hτ, hf]
  · have hf : faceValue (chain a x) (timely a z (u, b)) = (connect a (x z).1 (x (z + 1)).1 (x z).2 (u, b))⁻¹ := by
      simp only [timely, PlaqAxes.ordered, min_eq_right h.le, max_eq_left h.le, faceValue]
      rw [← he]
      exact oriented_swap _ _ _ _
    have hτ : sheetTwist a w i s (timely a z (u, b)) = sheetField a (if z = -1 then w else 1) i s (u, b) := by
      unfold sheetTwist timely sheetField
      simp only [PlaqAxes.ordered, min_eq_right h.le, max_eq_left h.le, plane_pos, plane_row]
      have hne : (a, (b : Axis)) ≠ ((i : Axis), a) := fun e => i.property (congrArg Prod.fst e).symm
      have hia : (i : Axis) ≠ a := i.property
      by_cases hz : z = -1 <;> by_cases hb : b = i <;> by_cases hu : u i = s <;>
        simp [hz, hb, hu, hne, Prod.ext_iff, hbi, hia, Ne.symm hia]
    rw [hτ, hf]
    -- `price (c · X⁻¹) = price (c⁻¹ · X)` for central `c`
    set c := sheetField a (if z = -1 then w else 1) i s (u, b)
    set X := connect a (x z).1 (x (z + 1)).1 (x z).2 (u, b)
    rw [show c * X⁻¹ = (X * c⁻¹)⁻¹ by group, G.price_inv, ← inv_central hc]

/-- **The twisted energy is the sum over the layers, with the later slice of the last step twisted.** -/
theorem twEnergy_chain {w : G.El} (hw : ∀ h, w * h = h * w) (i : Flat a) (s : Per n) (x : Circle G a n) :
    twEnergy (sheetTwist a w i s) (chain a x) = ∑ t : Per n, (potential a (x t).1
      + transition a (x t).1 (sheetField a (if t = -1 then w else 1) i s * (x (t + 1)).1) (x t).2) := by
  rw [twEnergy, ← Equiv.sum_comp (Equiv.ofBijective _ (calendar (n := n) a)), Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type, Equiv.ofBijective_apply, Sum.elim_inl, Sum.elim_inr, twCost_spatial,
    twCost_timely hw]
  simp [potential, transition, Fintype.sum_prod_type, Finset.sum_add_distrib]

/-- **The twisted Wilson weight is the product of the layer weights, the last one twisted.** -/
theorem twBare_chain {w : G.El} (hw : ∀ h, w * h = h * w) (i : Flat a) (s : Per n) (x : Circle G a n) (β : ℝ) :
    Real.exp (-β * twEnergy (sheetTwist a w i s) (chain a x))
      = ∏ t, (if t = -1 then (fun X Y u => YM.Slice.weight a β X (sheetField a w i s * Y) u)
          else YM.Slice.weight a β) (x t).1 (x (t + 1)).1 (x t).2 := by
  have hW : ∀ t : Per n, (if t = -1 then (fun X Y u => YM.Slice.weight a β X (sheetField a w i s * Y) u)
        else YM.Slice.weight a β) (x t).1 (x (t + 1)).1 (x t).2
      = evenPart a β (x t).1 * Real.exp (-β * transition a (x t).1
          (sheetField a (if t = -1 then w else 1) i s * (x (t + 1)).1) (x t).2) * evenPart a β (x (t + 1)).1 := by
    intro t
    by_cases ht : t = -1
    · simp only [ht, if_true]
      unfold YM.Slice.weight
      rw [show evenPart a β (sheetField a w i s * (x (-1 + 1)).1) = evenPart a β (x (-1 + 1)).1 by
        unfold evenPart; rw [potential_sheet hw]]
    · simp only [ht, if_false, sheetField_one, one_mul]
      rfl
  simp_rw [hW]
  rw [twEnergy_chain hw]
  unfold evenPart
  simp_rw [← Real.exp_add, ← Real.exp_sum]
  congr 1
  have he : ∑ t : Per n, potential a (x (t + 1)).1 = ∑ t, potential a (x t).1 :=
    Equiv.sum_comp (Equiv.addRight (1 : Per n)) fun t => potential a (x t).1
  simp only [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, he]
  ring

/-- Their slicing as a homeomorphism. -/
def sliceHomeo : Config G n ≃ₜ Circle G a n where
  toEquiv := (slice (G := G) (n := n) a).toEquiv
  continuous_toFun := leaves_cont a
  continuous_invFun := chain_cont a

variable (a)

/-- **The twisted partition function is the twisted trace.** On the cubic torus of side `n = N + 1`, the integral of
the Wilson weight with the 't Hooft twist `z^k` on the sheet (`sheetTwist`) is the cyclic integral of their transfer
kernel, `N + 1` times, with the centre twist `κᵏ` after the last: `Z_twisted = Tr(κᵏ K^n)`. -/
theorem twistZ_eq_twTrace (β : ℝ) {q : ℕ} [NeZero q] {z : G.El} (hz : ∀ h, z * h = h * z) (hzq : z ^ q = 1)
    (i : Flat a) (s : Per n) (k : ZMod q) {N : ℕ} (hN : (n : ℕ) = N + 1) :
    (twistZ (G := G) (n := n) (sheetTwist a (z ^ k.val) i s) β : ℂ)
      = twTrace (trans n G a) (heat a β) ((centreTwists a hzq i s).act k) N := by
  have hw : ∀ h, z ^ k.val * h = h * z ^ k.val := pow_central hz k.val
  have h1 : twistZ (G := G) (n := n) (sheetTwist a (z ^ k.val) i s) β
      = ∫ F, Real.exp (-β * twEnergy (sheetTwist a (z ^ k.val) i s) (chain a F)) ∂(spread n G a) := by
    unfold twistZ
    exact ((chain_volume a).integral_comp (sliceHomeo (a := a)).symm.toMeasurableEquiv.measurableEmbedding
      (fun U => Real.exp (-β * twEnergy (sheetTwist a (z ^ k.val) i s) U))).symm
  have h2 : twistZ (G := G) (n := n) (sheetTwist a (z ^ k.val) i s) β
      = ∫ F : Circle G a n, ∏ t, (if t = -1 then
          (fun X Y u => YM.Slice.weight a β X (sheetField a (z ^ k.val) i s * Y) u)
          else YM.Slice.weight a β) (F t).1 (F (t + 1)).1 (F t).2 ∂(spread n G a) := by
    rw [h1]
    exact integral_congr_ae (Eventually.of_forall fun F => twBare_chain hw i s F β)
  haveI : NeZero (n : ℕ) := ⟨n.pos.ne'⟩
  have hcw : Continuous fun p : Leaf G a n × Leaf G a n × Thread G a n =>
      YM.Slice.weight a β p.1 (sheetField a (z ^ k.val) i s * p.2.1) p.2.2 := by
    unfold YM.Slice.weight evenPart transition connect potential
    fun_prop
  have hk1 : ∀ X Y : Leaf G a n, heat a β X Y = ((∫ u, YM.Slice.weight a β X Y u ∂(threads n G a) : ℝ) : ℂ) :=
    fun X Y => integral_ofReal
  have hk2 : ∀ X Y : Leaf G a n, tw (heat a β) ((centreTwists a hzq i s).act k) X Y
      = ((∫ u, YM.Slice.weight a β X (sheetField a (z ^ k.val) i s * Y) u ∂(threads n G a) : ℝ) : ℂ) :=
    fun X Y => integral_ofReal
  have h3 := integral_circle_twisted (trans n G a) (threads n G a) (n : ℕ)
    (YM.Slice.weight a β) (fun X Y u => YM.Slice.weight a β X (sheetField a (z ^ k.val) i s * Y) u)
    (weight_cont a β) hcw (heat a β) (tw (heat a β) ((centreTwists a hzq i s).act k)) hk1 hk2
  rw [h2]
  unfold spread layerLaw at *
  rw [h3]
  unfold twTrace
  obtain ⟨v, hv⟩ := n
  simp only [PNat.mk_coe] at hN
  subst hN
  congr 1
  funext j
  induction j using Fin.lastCases with
  | last => simp [Fin.snoc_last]
  | cast j =>
    rw [Fin.snoc_castSucc, if_neg]
    simp only [Fin.val_castSucc, PNat.mk_coe, Nat.add_sub_cancel]
    exact j.isLt.ne

/-- With `w = 1` the sheet carries no twist. -/
lemma sheetTwist_one (i : Flat a) (s : Per n) : sheetTwist a (1 : G.El) i s = fun _ => 1 := by
  funext f
  unfold sheetTwist
  simp

/-- **The twisted partition function of the torus is at most the untwisted one**, `|Z_twisted| ≤ Z`, on every
cubic torus of even side (their tori have sides divisible by four). -/
theorem abs_twistZ_le {β : ℝ} (hβ : 0 ≤ β) {q : ℕ} [NeZero q] {z : G.El} (hz : ∀ h, z * h = h * z)
    (hzq : z ^ q = 1) (i : Flat a) (s : Per n) (k : ZMod q) {m : ℕ} (hn : (n : ℕ) = 2 * m + 1 + 1) :
    |twistZ (G := G) (n := n) (sheetTwist a (z ^ k.val) i s) β| ≤ partition G n β := by
  have h1 := twistZ_eq_twTrace a β hz hzq i s k hn
  have h2 := wilson_twisted_le (G := G) (n := n) (a := a) hβ hzq i s m k
  rw [← h1, Complex.norm_real, Real.norm_eq_abs, ← hn, periodZ_side, Complex.ofReal_re] at h2
  exact h2

end Torus

end YangMills.FluxSectors
