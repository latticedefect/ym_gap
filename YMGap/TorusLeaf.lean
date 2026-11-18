import YMGap.SpaceTick

/-!
# The transfer kernel on a cross-section with three different periods (2026-11-18)

Tom, 2026-11-18, to "Build the general-period lattice here, over several turns?": "Yes, here". This is the first
of three modules (plan T6): the kernel on any cross-section. The second is the lattice with four periods and its
cyclic identity along each axis; the third is the positivity in every direction and `CubicRoute.CubicExtension`.

## What their library has, and what this generalises

Their lattice has one side: `YM.Lattice.Site n = Four (ZMod n)`. Their transfer kernel along an axis `a`
(`YM/Slice/Levels.lean`, `Hamilton.lean`, `Mirror.lean`, `Positive.lean`) lives on the leaf
`Leaf G a n = (Row a n × Flat a) → G.El`, with `Row a n = Flat a → ZMod n` the sites of the cross-section. Read in
full for this: none of those four files uses that the three periods of the cross-section are equal. They use the
group `Row a n` and the step `forward` in it.

So here the cross-section has its own periods `y : Flat a → Side`, and `GRow a y = ∀ i : Flat a, ZMod (y i)`.
Everything below is their text with `Row a n` replaced by `GRow a y`; the names carry a `g`. Their proofs go
through unchanged.

## What is here

* The leaf: `GRow`, `GTile`, `GLeaf`, `GThread`, `gforward`; the measures `gtrans`, `gthreads` (Haar products).
* The weight: `gsmallLoop`, `gconnect`, `gpotential`, `gtransition`, `gweight`, continuous and positive, with the
  reflection `gweight_reflect`; `grepaint` (a gauge transformation of the leaf) and `gtogether`.
* **The kernel**: `gheat a β X Y = ∫ gweight a β X Y u du`. **`gheat_cont`**: continuous.
  **`gstep_positive`**: a positive kernel for `β ≥ 0`.
* Bounds: `e^{−β E} ≤ gweight ≤ 1` with `E = gstepEnergy a y`, so the kernel is real and between the same bounds
  (`gheat_eq_heatR`, `gexp_le_heatR`, `gheatR_le_one`).
* **The cyclic integrals**: `gZ G a y β N = closed (gtrans G a y) (replicate N (gheat a β))`, the partition function
  with period `N` along `a` over the cross-section `y`. `gZ_pos`: positive.
* **The line of a cross-section** (`gL`, with `SpaceTick`): `gL_nonneg`, `gL_sq`: the defect of doubling the period
  along `a` is nonnegative and squares from `1/4` down, for every cross-section and every `β ≥ 0`.
* **Agreement with theirs**: at equal periods the leaf, the measure and the kernel are theirs
  (`gtrans_const`, `gheat_const`), so `gZ G a (fun _ => n) β N = SliceGaussLaw.periodZ a β N` (`gZ_const`).

## What is not here

The lattice whose partition function these cyclic integrals are. `gZ G a y β N` is defined by the kernel; that it
is the integral of the Wilson weight over the gauge fields on the torus with period `N` along `a` and periods `y`
across, and so the same number whichever axis it is cut along, is the second module. Until then the lines of
different axes are not joined.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.TorusLeaf

open Function Set Filter MeasureTheory
open YM YM.Lattice YM.Wilson YM.Slice YM.Cells YM.TimeKernel YM.Analysis
open YangMills.SliceGaussLaw YangMills.SliceGap YangMills.SpaceTick
open scoped Topology BigOperators Matrix.Norms.Frobenius ComplexOrder ComplexConjugate

/-! ### The leaf -/

/-- The sites of the cross-section transverse to `a`, with period `y i` along the axis `i ≠ a`. -/
abbrev GRow (a : Axis) (y : Flat a → Side) := ∀ i : Flat a, Per (y i)

/-- The links of the cross-section. -/
abbrev GTile (a : Axis) (y : Flat a → Side) := GRow a y × Flat a

/-- A gauge field on the links of the cross-section. -/
abbrev GLeaf (G : Gauge) (a : Axis) (y : Flat a → Side) := GTile a y → G.El

/-- A gauge field on the links along `a` leaving one layer. -/
abbrev GThread (G : Gauge) (a : Axis) (y : Flat a → Side) := GRow a y → G.El

/-- The plaquettes of the cross-section. -/
abbrev GSmallFace (a : Axis) (y : Flat a → Side) := GRow a y × Pair a

variable {G : Gauge} (a : Axis) {y : Flat a → Side}

/-- One step in the cross-section. -/
def gforward (v : GRow a y) (p : Flat a) : GRow a y := v + Pi.single p 1

def gsmallLoop (X : GLeaf G a y) (f : GSmallFace a y) :=
  let b := f.2.val.1
  let c := f.2.val.2
  X (f.1,b) * X (gforward a f.1 b,c) * (X (gforward a f.1 c,b))⁻¹ * (X (f.1,c))⁻¹

/-- First space then time. -/
def gconnect (X Y : GLeaf G a y) (U : GThread G a y) (p : GTile a y) :=
  X p * U (gforward a p.1 p.2) * (Y p)⁻¹ * (U p.1)⁻¹

@[fun_prop] lemma gsmall_con (f : GSmallFace a y) : Continuous (fun X : GLeaf G a y => gsmallLoop a X f) := by
  unfold gsmallLoop; fun_prop

def gpotential (X : GLeaf G a y) := ∑ i, G.price (gsmallLoop a X i)

def gtransition (X Y : GLeaf G a y) (u : GThread G a y) := ∑ v, G.price (gconnect a X Y u v)

def gevenPart (β : ℝ) (X : GLeaf G a y) := Real.exp (-β*gpotential a X/2)

def gweight (β : ℝ) (X Y : GLeaf G a y) (u : GThread G a y) :=
  gevenPart a β X * Real.exp (-β * gtransition a X Y u) * gevenPart a β Y

@[fun_prop] lemma gweight_cont (β : ℝ) : Continuous fun z : GLeaf G a y × GLeaf G a y × GThread G a y =>
    gweight a β z.1 z.2.1 z.2.2 := by
  unfold gweight gevenPart gtransition gconnect gpotential
  fun_prop

theorem gweight_pos (β : ℝ) (X Y : GLeaf G a y) (u) : 0 < gweight a β X Y u := by
  unfold gweight gevenPart; positivity

/-- Reversal of the threads takes the adjoint. -/
theorem gtransition_reflect (X Y : GLeaf G a y) (u) : gtransition a Y X u⁻¹ = gtransition a X Y u := by
  unfold gtransition; apply Finset.sum_congr rfl; intro v _
  rw [show gconnect a Y X u⁻¹ v = (u v.1)⁻¹ * (gconnect a X Y u v)⁻¹ * (u v.1) by simp [gconnect,mul_assoc]]
  simpa using G.price_conj (u v.1)⁻¹ (gconnect a X Y u v)⁻¹

theorem gweight_reflect (β : ℝ) (X Y : GLeaf G a y) (u) : gweight a β Y X u⁻¹ = gweight a β X Y u := by
  unfold gweight; rw [gtransition_reflect]; ring

/-! ### The gauge transformations of a leaf -/

def grepaint (X : GLeaf G a y) (u : GThread G a y) : GLeaf G a y := fun p =>
  u p.1 * X p * (u (gforward a p.1 p.2))⁻¹

@[fun_prop] lemma grepaint_cont : Continuous fun p : GLeaf G a y × GThread G a y => grepaint a p.1 p.2 := by
  unfold grepaint; fun_prop

@[simp] lemma grepaint_one (X : GLeaf G a y) : grepaint a X 1 = X := by ext; simp [grepaint]

@[simp] lemma grepaint_split (X : GLeaf G a y) (u v) : grepaint a (grepaint a X u) v = grepaint a X (v*u) := by
  ext; simp [grepaint, mul_assoc]

private lemma gforward_comm (x : GRow a y) (b c : Flat a) :
    gforward a (gforward a x b) c = gforward a (gforward a x c) b := by
  unfold gforward; abel

theorem gcost_same (X : GLeaf G a y) (u) : gpotential a (grepaint a X u)=gpotential a X := by
  unfold gpotential
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨x,⟨b,c⟩, hb⟩ := i
  rw [show gsmallLoop a (grepaint a X u) (x,⟨(b,c),hb⟩) = u x * gsmallLoop a X (x,⟨(b,c),hb⟩) * (u x)⁻¹ by
    simp [gsmallLoop, grepaint,gforward_comm a x b c,mul_assoc]]
  exact G.price_conj _ _

lemma gweight_second (β) (X Y : GLeaf G a y) u :
    gweight a β X Y u = gweight a β X (grepaint a Y u) 1 := by
  rw [gweight,gweight,gevenPart,gevenPart,gevenPart,gcost_same]
  rw [show gtransition a X (grepaint a Y u) 1 = gtransition a X Y u by
    unfold gtransition
    apply Finset.sum_congr rfl; intro i _; simp [gconnect,grepaint,mul_assoc]]

theorem gtogether (β) (X Y : GLeaf G a y) (u) :
    gweight a β (grepaint a X u) (grepaint a Y u) 1 = gweight a β X Y 1 := by
  rw [← gweight_second, ← gweight_reflect a β, gweight_second, grepaint_split, inv_mul_cancel,grepaint_one,
    ← gweight_reflect]; simp

/-! ### The measures -/

/-- The Haar product on the leaves. -/
def gtrans (G : Gauge) (a : Axis) (y : Flat a → Side) : Measure (GLeaf G a y) :=
  Measure.pi fun _ : GTile a y => G.probHaar

/-- The Haar product on the threads. -/
def gthreads (G : Gauge) (a : Axis) (y : Flat a → Side) : Measure (GThread G a y) :=
  Measure.pi fun _ : GRow a y => G.probHaar

instance probGTrans : IsProbabilityMeasure (gtrans G a y) := by unfold gtrans; infer_instance
instance probGThreads : IsProbabilityMeasure (gthreads G a y) := by unfold gthreads; infer_instance
instance borelGLeaf : BorelSpace (GLeaf G a y) := by unfold GLeaf; infer_instance
instance borelGThread : BorelSpace (GThread G a y) := by unfold GThread; infer_instance
instance haarGTrans : Measure.IsHaarMeasure (gtrans G a y) := by unfold gtrans; constructor
instance haarGThreads : Measure.IsHaarMeasure (gthreads G a y) := by unfold gthreads; constructor
instance secondGLeaf : SecondCountableTopology (GLeaf G a y) := by unfold GLeaf; infer_instance
instance secondGThread : SecondCountableTopology (GThread G a y) := by unfold GThread; infer_instance

/-! ### Positivity of the kernel -/

private lemma goverlap (G : Gauge) :
    NNKernel fun (x y : G.El) => (((G.mat x * star (G.mat y)).trace.re : ℝ) : ℂ) := by
  let A (i j : Fin G.repDim) (u : G.El) := (((G.mat u i j).re : ℝ) : ℂ)
  let B (i j : Fin G.repDim) (u : G.El) := (((G.mat u i j).im : ℝ) : ℂ)
  let K (i j : Fin G.repDim) (x y) := star (A i j x) * A i j y + star (B i j x) * B i j y
  have he i j : NNKernel (K i j) := (NNKernel.gram (A i j)).plus (NNKernel.gram (B i j))
  convert NNKernel.adds (fun i x y => ∑ j, K i j x y) Finset.univ
    (fun i _ => NNKernel.adds (K i) Finset.univ (fun j _ => he i j)) using 1
  ext1 x; ext1 y
  simp [Matrix.trace, Matrix.mul_apply, Matrix.star_eq_conjTranspose,Complex.mul_re,K,A,B]

theorem gpositive_weight {β : ℝ} (h : 0 ≤ β) : NNKernel fun (X Y : GLeaf G a y) =>
    ((gweight a β X Y 1 : ℝ) : ℂ) := by
  let c : ℝ := β / G.repDim
  let e (X : GLeaf G a y) := ((gevenPart a β X : ℝ) : ℂ)
  let v (X Y : GLeaf G a y) := ((Real.exp (-β * Fintype.card (GTile a y)) : ℝ) : ℂ)
  let M (X Y : GLeaf G a y) := (∑ p : GTile a y, (G.mat (X p) * star (G.mat (Y p))).trace.re)
  have hp : NNKernel fun x y => (M x y : ℂ) := by
    simp_rw [M, Complex.ofReal_sum]
    exact NNKernel.adds (fun (i : GTile a y) (x y : GLeaf G a y) =>
      ((G.mat (x i) * star (G.mat (y i))).trace.re : ℂ)) Finset.univ
      fun p _ => (goverlap G).titled (fun (x : GLeaf G a y) => x p)
  have hs : NNKernel v := by
    have ht := (NNKernel.one (X := GLeaf G a y)).scaled
      (c := ((Real.exp (-β * Fintype.card (GTile a y)) : ℝ):ℂ)) (by positivity)
    simpa only [mul_one, v] using ht
  have hc : 0 ≤ c := div_nonneg h (by positivity)
  have he : NNKernel (fun x y => Complex.exp ((c:ℂ)*(M x y : ℂ))) :=
    (hp.scaled (show 0 ≤ (c : ℂ) by exact_mod_cast hc)).exp
  convert (hs.times (NNKernel.gram e)).times he using 1
  funext x z
  have hm : gtransition a x z 1 = Fintype.card (GTile a y) - M x z / G.repDim := by
    unfold gtransition
    simp [gconnect,Gauge.price,Finset.sum_sub_distrib,M,Finset.sum_div]
  unfold gweight
  rw [hm,show -β*_ = -β * Fintype.card (GTile a y) + c * M x z by unfold c; ring,Real.exp_add]
  simp [e,v,Complex.ofReal_exp]; ring

/-- **The transfer kernel of the cross-section `y`**: the weight of one step along `a`, the threads integrated. -/
def gheat (β : ℝ) (X Y : GLeaf G a y) : ℂ := ∫ u, ((gweight a β X Y u : ℝ) : ℂ) ∂(gthreads G a y)

private lemma gheart (β) : Continuous fun z : (GLeaf G a y × GLeaf G a y) × GThread G a y =>
    ((gweight a β z.1.1 z.1.2 z.2 : ℝ) : ℂ) := by
  have h := (gweight_cont a β).comp
    (show Continuous (fun z : (GLeaf G a y × GLeaf G a y) × GThread G a y => (z.1.1,z.1.2,z.2)) from by fun_prop)
  exact Complex.continuous_ofReal.comp h

theorem gheat_cont (β) : Continuous fun p : GLeaf G a y × GLeaf G a y => gheat a β p.1 p.2 := by
  have h := gheart a (G := G) (y := y) β
  obtain ⟨c,hc⟩ := h.bounded_above_of_compact_support (HasCompactSupport.of_compactSpace _)
  refine continuous_iff_continuousAt.mpr fun x => tendsto_integral_filter_of_dominated_convergence
    (bound := fun _ => c)
    (F := fun z : GLeaf G a y × GLeaf G a y => fun u => ((gweight a β z.1 z.2 u : ℝ) : ℂ))
    (Eventually.of_forall fun i =>
      (h.comp (show Continuous (fun p : GThread G a y => (i,p)) from by fun_prop)).aestronglyMeasurable) ?_
    (integrable_const _) ?_
  · exact Eventually.of_forall fun i => Eventually.of_forall fun u => hc (i,u)
  refine Eventually.of_forall fun u => ?_
  exact (h.comp (show Continuous fun p : GLeaf G a y × GLeaf G a y => (p, u) from by fun_prop)).continuousAt.tendsto

lemma gaveraged (β) (X Y : GLeaf G a y) : gheat a β X Y = ∫ u, ∫ v,
    ((gweight a β (grepaint a X u) (grepaint a Y v) 1 : ℝ) : ℂ) ∂(gthreads G a y) ∂(gthreads G a y) := by
  have he (u) : (∫ v, ((gweight a β (grepaint a X u) (grepaint a Y v) 1 : ℝ) : ℂ) ∂(gthreads G a y))
      = gheat a β X Y := by
    rw [← integral_mul_left_eq_self (μ := gthreads G a y)
      (fun v => ((gweight a β (grepaint a X u) (grepaint a Y v) 1 : ℝ) : ℂ)) u]
    unfold gheat
    apply integral_congr_ae; filter_upwards with v
    rw [gweight_second a β X Y]; simp only [← grepaint_split, gtogether]
  simp_rw [he]; simp

/-- **The kernel of every cross-section is positive**, for `β ≥ 0`. -/
theorem gstep_positive {β : ℝ} (h : 0 ≤ β) : NNKernel (gheat a (G := G) (y := y) β) := by
  rw [show gheat a (G := G) (y := y) β = _ from funext fun x => funext fun z => gaveraged a β x z]
  haveI : @BorelSpace (GThread G a y) (MetricSpace.toPseudoMetricSpace (α := GThread G a y)).toUniformSpace.toTopologicalSpace (inferInstance : MeasurableSpace _) := borelGThread _
  haveI : @SecondCountableTopology (GThread G a y) (MetricSpace.toPseudoMetricSpace (α := GThread G a y)).toUniformSpace.toTopologicalSpace := secondGThread _
  haveI : @CompactSpace (GThread G a y) (MetricSpace.toPseudoMetricSpace (α := GThread G a y)).toUniformSpace.toTopologicalSpace := (inferInstance : CompactSpace (GThread G a y))
  refine NNKernel.accumulate (X := GThread G a y) (A := GLeaf G a y) (B := GLeaf G a y) (gthreads G a y)
    (g := fun X u => grepaint a X u) (gpositive_weight a h) ?_
  intro b c
  apply (gheart a (G := G) (y := y) β).comp (show Continuous (fun p : GThread G a y × GThread G a y =>
    ((grepaint a b p.1, grepaint a c p.2), (1 : GThread G a y))) from ?_)
  exact (((grepaint_cont a (G := G) (y := y)).comp
    (show Continuous (fun p : GThread G a y × GThread G a y => (b, p.1)) from by fun_prop)).prodMk
    ((grepaint_cont a (G := G) (y := y)).comp
      (show Continuous (fun p : GThread G a y × GThread G a y => (c, p.2)) from by fun_prop))).prodMk
        continuous_const

/-! ### The kernel is real, between `e^{−βE}` and `1` -/

/-- A bound on the energy of one step along `a`: two for every plaquette of the cross-section and two for every
link of it. -/
def gstepEnergy (a : Axis) (y : Flat a → Side) : ℝ :=
  2 * Fintype.card (GSmallFace a y) + 2 * Fintype.card (GTile a y)

lemma gpotential_mem (X : GLeaf G a y) :
    0 ≤ gpotential a X ∧ gpotential a X ≤ 2 * Fintype.card (GSmallFace a y) := by
  unfold gpotential
  refine ⟨Finset.sum_nonneg fun i _ => (G.price_range _).1, ?_⟩
  calc ∑ i, G.price (gsmallLoop a X i) ≤ ∑ _i : GSmallFace a y, (2 : ℝ) :=
        Finset.sum_le_sum fun i _ => (G.price_range _).2
    _ = 2 * Fintype.card (GSmallFace a y) := by simp [mul_comm]

lemma gtransition_mem (X Y : GLeaf G a y) (u : GThread G a y) :
    0 ≤ gtransition a X Y u ∧ gtransition a X Y u ≤ 2 * Fintype.card (GTile a y) := by
  unfold gtransition
  refine ⟨Finset.sum_nonneg fun i _ => (G.price_range _).1, ?_⟩
  calc ∑ v, G.price (gconnect a X Y u v) ≤ ∑ _i : GTile a y, (2 : ℝ) :=
        Finset.sum_le_sum fun i _ => (G.price_range _).2
    _ = 2 * Fintype.card (GTile a y) := by simp [mul_comm]

lemma gweight_eq_exp (β : ℝ) (X Y : GLeaf G a y) (u : GThread G a y) :
    gweight a β X Y u =
      Real.exp (-β * gpotential a X / 2 + -β * gtransition a X Y u + -β * gpotential a Y / 2) := by
  rw [gweight, gevenPart, gevenPart, Real.exp_add, Real.exp_add]

lemma gweight_le_one {β : ℝ} (hβ : 0 ≤ β) (X Y : GLeaf G a y) (u : GThread G a y) : gweight a β X Y u ≤ 1 := by
  rw [gweight_eq_exp, Real.exp_le_one_iff]
  have h1 := mul_nonneg hβ (gpotential_mem a X).1
  have h2 := mul_nonneg hβ (gtransition_mem a X Y u).1
  have h3 := mul_nonneg hβ (gpotential_mem a Y).1
  linarith

lemma gexp_le_weight {β : ℝ} (hβ : 0 ≤ β) (X Y : GLeaf G a y) (u : GThread G a y) :
    Real.exp (-β * gstepEnergy a y) ≤ gweight a β X Y u := by
  rw [gweight_eq_exp, Real.exp_le_exp]
  have h1 := mul_le_mul_of_nonneg_left (gpotential_mem a X).2 hβ
  have h2 := mul_le_mul_of_nonneg_left (gtransition_mem a X Y u).2 hβ
  have h3 := mul_le_mul_of_nonneg_left (gpotential_mem a Y).2 hβ
  unfold gstepEnergy
  linarith

/-- The kernel as a real number. -/
def gheatR (β : ℝ) (X Y : GLeaf G a y) : ℝ := ∫ u, gweight a β X Y u ∂(gthreads G a y)

lemma gheat_eq_heatR (β : ℝ) (X Y : GLeaf G a y) : gheat a β X Y = (gheatR a β X Y : ℂ) := by
  unfold gheat gheatR
  exact integral_ofReal

private lemma gweight_integrable (β : ℝ) (X Y : GLeaf G a y) :
    Integrable (fun u => gweight a β X Y u) (gthreads G a y) := by
  have hc : Continuous fun u : GThread G a y => gweight a β X Y u := by fun_prop
  apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
  exact hc

lemma gheatR_le_one {β : ℝ} (hβ : 0 ≤ β) (X Y : GLeaf G a y) : gheatR a β X Y ≤ 1 := by
  have h := integral_mono (gweight_integrable a β X Y) (integrable_const (1 : ℝ))
    (fun u => gweight_le_one a hβ X Y u)
  simpa [gheatR] using h

lemma gexp_le_heatR {β : ℝ} (hβ : 0 ≤ β) (X Y : GLeaf G a y) :
    Real.exp (-β * gstepEnergy a y) ≤ gheatR a β X Y := by
  have h := integral_mono (integrable_const (Real.exp (-β * gstepEnergy a y))) (gweight_integrable a β X Y)
    (fun u => gexp_le_weight a hβ X Y u)
  simpa [gheatR] using h

/-! ### The cyclic integrals and the line of a cross-section -/

/-- **The partition function with period `N` along `a` over the cross-section `y`**: the cyclic integral of `N`
kernels. -/
def gZ (G : Gauge) (a : Axis) (y : Flat a → Side) (β : ℝ) (N : ℕ) : ℂ :=
  closed (gtrans G a y) (List.replicate N (gheat (G := G) (y := y) a β))

lemma gheat_possible (β : ℝ) : Continuous (uncurry (gheat (G := G) (y := y) a β)) := gheat_cont a β

open scoped Matrix.Norms.Frobenius in
/-- **`e^{−βEN} ≤ Z(N) ≤ 1`** for the cyclic integrals of every cross-section, `N = m + 1`. -/
theorem gZ_bounds (β : ℝ) (hβ : 0 ≤ β) (m : ℕ) :
    Real.exp (-β * gstepEnergy a y) ^ (m + 1) ≤ (gZ G a y β (m + 1)).re ∧ (gZ G a y β (m + 1)).re ≤ 1 := by
  letI : @BorelSpace (GLeaf G a y) (MetricSpace.toPseudoMetricSpace (α := GLeaf G a y)).toUniformSpace.toTopologicalSpace (inferInstance : MeasurableSpace _) := borelGLeaf _
  letI : @SecondCountableTopology (GLeaf G a y) (MetricSpace.toPseudoMetricSpace (α := GLeaf G a y)).toUniformSpace.toTopologicalSpace := secondGLeaf _
  letI : @CompactSpace (GLeaf G a y) (MetricSpace.toPseudoMetricSpace (α := GLeaf G a y)).toUniformSpace.toTopologicalSpace := (inferInstance : CompactSpace (GLeaf G a y))
  have h := closed_replicate_bounds (gtrans G a y) _ (gstep_positive a hβ) (gheat_possible a β)
    (gheatR a β) (gheat_eq_heatR a β) (Real.exp_pos _).le (gexp_le_heatR a hβ) (gheatR_le_one a hβ) m
  rw [one_pow] at h
  exact h

/-- The cyclic integrals are positive. -/
theorem gZ_pos (β : ℝ) (hβ : 0 ≤ β) {N : ℕ} (hN : 0 < N) : 0 < (gZ G a y β N).re := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  exact (pow_pos (Real.exp_pos _) _).trans_le (gZ_bounds a β hβ m).1

/-- **The line of a cross-section**: `log Z(N)` along `a`, and `0` at the period `0`. -/
def gL (G : Gauge) (a : Axis) (y : Flat a → Side) (β : ℝ) (N : ℕ) : ℝ :=
  if N = 0 then 0 else Real.log (gZ G a y β N).re

open scoped Matrix.Norms.Frobenius in
/-- **The defect of doubling the period along `a` is nonnegative**, over every cross-section. -/
theorem gL_nonneg (β : ℝ) (hβ : 0 ≤ β) (N : ℕ) : 0 ≤ 2 * gL G a y β N - gL G a y β (2 * N) := by
  letI : @BorelSpace (GLeaf G a y) (MetricSpace.toPseudoMetricSpace (α := GLeaf G a y)).toUniformSpace.toTopologicalSpace (inferInstance : MeasurableSpace _) := borelGLeaf _
  letI : @SecondCountableTopology (GLeaf G a y) (MetricSpace.toPseudoMetricSpace (α := GLeaf G a y)).toUniformSpace.toTopologicalSpace := secondGLeaf _
  letI : @CompactSpace (GLeaf G a y) (MetricSpace.toPseudoMetricSpace (α := GLeaf G a y)).toUniformSpace.toTopologicalSpace := (inferInstance : CompactSpace (GLeaf G a y))
  exact lineL_nonneg (μ := gtrans G a y) _ (gstep_positive a hβ) (gheat_possible a β)
    (fun M hM => gZ_pos a β hβ hM) N

open scoped Matrix.Norms.Frobenius in
/-- **The defect of doubling the period along `a` squares from `1/4` down**, over every cross-section. -/
theorem gL_sq (β : ℝ) (hβ : 0 ≤ β) (N : ℕ) (hD : 2 * gL G a y β N - gL G a y β (2 * N) ≤ 1 / 4) :
    2 * gL G a y β (2 * N) - gL G a y β (2 * (2 * N)) ≤ 4 * (2 * gL G a y β N - gL G a y β (2 * N)) ^ 2 := by
  letI : @BorelSpace (GLeaf G a y) (MetricSpace.toPseudoMetricSpace (α := GLeaf G a y)).toUniformSpace.toTopologicalSpace (inferInstance : MeasurableSpace _) := borelGLeaf _
  letI : @SecondCountableTopology (GLeaf G a y) (MetricSpace.toPseudoMetricSpace (α := GLeaf G a y)).toUniformSpace.toTopologicalSpace := secondGLeaf _
  letI : @CompactSpace (GLeaf G a y) (MetricSpace.toPseudoMetricSpace (α := GLeaf G a y)).toUniformSpace.toTopologicalSpace := (inferInstance : CompactSpace (GLeaf G a y))
  exact lineL_sq (μ := gtrans G a y) _ (gstep_positive a hβ) (gheat_possible a β)
    (fun M hM => gZ_pos a β hβ hM) N hD

/-! ### At equal periods it is their kernel -/

/-- At equal periods the Haar product on the leaves is theirs. -/
theorem gtrans_const (n : Side) : gtrans G a (fun _ => n) = trans n G a := rfl

/-- At equal periods the kernel is theirs. -/
theorem gheat_const (n : Side) (β : ℝ) : gheat (G := G) (y := fun _ => n) a β = heat (G := G) (n := n) a β := rfl

/-- **At equal periods the cyclic integrals are their partition functions** with period `N` along `a` over the
cubic cross-section of side `n`. -/
theorem gZ_const (n : Side) (β : ℝ) (N : ℕ) :
    gZ G a (fun _ => n) β N = periodZ (G := G) (n := n) a β N := rfl

end YangMills.TorusLeaf
