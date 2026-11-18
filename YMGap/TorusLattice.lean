import YMGap.TorusLeaf

/-!
# The lattice with four periods, and its cyclic identity along each axis (2026-11-18)

Second of three modules for the plan's T6 (Tom, 2026-11-18: "Yes, here"). `TorusLeaf.lean` has the transfer kernel
on a cross-section with any three periods and its cyclic integrals `gZ G a y β N`. This module has the lattice those
cyclic integrals belong to.

## What is here

**1. A circle of layers** (measure theory only). For compact spaces `L` (leaves) and `T` (threads) with finite
measures and a continuous weight `w X Y u`: the integral over a circle of layers of the product of the weights of
consecutive layers is the cyclic integral of the kernel `K X Y = ∫ w X Y u du` (`integral_cycle_threads`: the
threads integrate layer by layer; `closed_replicate_eq`; **`closed_eq_integral_circle`**).

**2. The lattice with four periods.** `XSite x = ∀ i, ZMod (x i)` for `x : Axis → Side`; a gauge field on its
links (`XConfig`); the holonomy round a plaquette (`xface`), the Wilson energy (`xenergy`), the Haar product
(`xprior`), and **`boxZ G x β`**, the partition function of the torus with periods `x`. Their lattice is the case
of equal periods; nothing here is compared with their `YM.Wilson.partition` directly (the comparison goes through
the kernel, in `TorusExtension.lean`).

**3. The layering along any axis `a`** (their `YM/Slice/Levels.lean` and `Hamilton.lean`, with the periods as a
parameter). `xplane`, `xdrop`; `xleaves`, `xchain` and **`xslice`**: the gauge fields are, as a group, the circle
`ZMod (x a)` of layers over the cross-section `rest a x`; it preserves the Haar products (`xleaves_volume`,
`xchain_volume`). `xcalendar`: every plaquette of the torus is a plaquette of one layer or joins two consecutive
layers, once. **`xtotal`**: the energy is the sum over the layers of the potential and the transition.
**`xtotalWeight`**: the Wilson weight is the product of the weights of consecutive layers.

**4. The cyclic identity.** **`boxZ_eq_gZ`**: for every axis `a`,
`boxZ G x β = gZ G a (rest a x) β (x a)`: the partition function of the torus is the cyclic integral of the kernel
of `TorusLeaf.lean` along `a`, with the period `x a`, over the cross-section transverse to `a`. So the four cyclic
integrals, one for each axis, are one number.

## What is not here

The symmetry of `boxZ` under permutations of the periods. It is not needed for the positivity in every direction,
which comes from the identity along each axis (`TorusExtension.torus_positivity`).
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.TorusLattice

open Function Set Filter MeasureTheory
open YM YM.Lattice YM.Wilson YM.Slice YM.Cells YM.TimeKernel YM.Analysis
open YangMills.TorusLeaf
open scoped Topology BigOperators Matrix.Norms.Frobenius ComplexOrder ComplexConjugate

/-! ### A circle of layers -/

section Circle

variable {L T : Type*}
  [TopologicalSpace L] [CompactSpace L] [MeasurableSpace L] [BorelSpace L] [SecondCountableTopology L]
  [TopologicalSpace T] [CompactSpace T] [MeasurableSpace T] [BorelSpace T] [SecondCountableTopology T]
  (μL : Measure L) [IsFiniteMeasure μL] (μT : Measure T) [IsFiniteMeasure μT]

/-- **The threads integrate layer by layer.** For layers indexed by a finite type with a successor map `s`, the
integral of `∏ w (leaf i) (leaf (s i)) (thread i)` over all layers is the integral over the leaves of
`∏ ∫ w (leaf i) (leaf (s i)) u du`. -/
theorem integral_cycle_threads {ι : Type*} [Fintype ι] (s : ι → ι) (w : L → L → T → ℝ)
    (hw : Continuous fun z : L × L × T => w z.1 z.2.1 z.2.2) :
    ∫ F : ι → L × T, ∏ i, w (F i).1 (F (s i)).1 (F i).2 ∂(Measure.pi fun _ => μL.prod μT)
      = ∫ X : ι → L, ∏ i, (∫ u, w (X i) (X (s i)) u ∂μT) ∂(Measure.pi fun _ => μL) := by
  have he := measurePreserving_arrowProdEquivProdArrow L T ι (fun _ => μL) (fun _ => μT)
  have h1 : ∫ F : ι → L × T, ∏ i, w (F i).1 (F (s i)).1 (F i).2 ∂(Measure.pi fun _ => μL.prod μT)
      = ∫ p : (ι → L) × (ι → T), ∏ i, w (p.1 i) (p.1 (s i)) (p.2 i)
          ∂((Measure.pi fun _ => μL).prod (Measure.pi fun _ => μT)) :=
    he.integral_comp' (fun p : (ι → L) × (ι → T) => ∏ i, w (p.1 i) (p.1 (s i)) (p.2 i))
  have hc : Continuous fun p : (ι → L) × (ι → T) => ∏ i, w (p.1 i) (p.1 (s i)) (p.2 i) :=
    continuous_finsetProd _ fun i _ =>
      hw.comp (show Continuous fun p : (ι → L) × (ι → T) => (p.1 i, p.1 (s i), p.2 i) by fun_prop)
  have hint : Integrable (fun p : (ι → L) × (ι → T) => ∏ i, w (p.1 i) (p.1 (s i)) (p.2 i))
      ((Measure.pi fun _ => μL).prod (Measure.pi fun _ => μT)) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [h1, integral_prod _ hint]
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  exact integral_fintype_prod_eq_prod (fun i x => w (X i) (X (s i)) x)

omit [TopologicalSpace L] [CompactSpace L] [BorelSpace L] [SecondCountableTopology L] in
/-- The cyclic integral of `m + 1` copies of a kernel, written on `Fin (m + 1)` with its successor. -/
theorem closed_replicate_eq (μ : Measure L) (m : ℕ) (k : K L) :
    closed μ (List.replicate (m + 1) k)
      = ∫ p : Fin (m + 1) → L, ∏ i, k (p i) (p (i + 1)) ∂(Measure.pi fun _ => μ) := by
  have key : ∀ (l : List (K L)) (n : ℕ) (h : l.length = n) (v : Fin n → K L),
      (∀ i, l.get i = v (Fin.cast h i)) →
        closed μ l = ∫ p, cycle v p ∂(Measure.pi fun _ : Fin n => μ) := by
    intro l n h v hv
    subst h
    unfold closed
    rw [show l.get = v from funext fun i => by simpa using hv i]
  rw [key (List.replicate (m + 1) k) (m + 1) List.length_replicate (fun _ => k) (fun i => by simp)]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  unfold cycle
  exact Finset.prod_congr rfl fun i _ => by rw [finRotate_apply]

/-- **A circle of layers is a cyclic integral.** For a kernel `k` that is the thread integral of a continuous real
weight `w`: the cyclic integral of `N` copies of `k` is the integral over the circle `ZMod N` of layers of the
product of the weights of consecutive layers. -/
theorem closed_eq_integral_circle (N : ℕ) [NeZero N] (w : L → L → T → ℝ)
    (hw : Continuous fun z : L × L × T => w z.1 z.2.1 z.2.2) (k : K L)
    (hk : ∀ X Y, k X Y = ((∫ u, w X Y u ∂μT : ℝ) : ℂ)) :
    closed μL (List.replicate N k)
      = ((∫ F : ZMod N → L × T, ∏ t, w (F t).1 (F (t + 1)).1 (F t).2
          ∂(Measure.pi fun _ => μL.prod μT) : ℝ) : ℂ) := by
  cases N with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m =>
    have h1 := integral_cycle_threads μL μT (ι := Fin (m + 1)) (fun i => i + 1) w hw
    have h2 : closed μL (List.replicate (m + 1) k)
        = ((∫ X : Fin (m + 1) → L, ∏ i, (∫ u, w (X i) (X (i + 1)) u ∂μT)
            ∂(Measure.pi fun _ => μL) : ℝ) : ℂ) := by
      rw [closed_replicate_eq]
      rw [show (fun p : Fin (m + 1) → L => ∏ i, k (p i) (p (i + 1)))
          = fun p => (((∏ i, (∫ u, w (p i) (p (i + 1)) u ∂μT) : ℝ)) : ℂ) from
        funext fun p => by simp only [hk, Complex.ofReal_prod]]
      exact integral_ofReal
    rw [h2, ← h1]
    rfl

end Circle

/-! ### The lattice with four periods -/

/-- The sites of the torus with period `x i` along the axis `i`. -/
abbrev XSite (x : Axis → Side) := ∀ i : Axis, Per (x i)

/-- A gauge field on its links. -/
abbrev XConfig (G : Gauge) (x : Axis → Side) := XSite x × Axis → G.El

/-- A pair of axes `b < c`: the plane of a plaquette. -/
abbrev AxPair := {p : Axis × Axis // p.1 < p.2}

/-- The periods of the cross-section transverse to `a`. -/
abbrev rest (a : Axis) (x : Axis → Side) : Flat a → Side := fun i => x i.val

/-- A layer: the links of the cross-section and the links along `a` leaving it. -/
abbrev XLayer (G : Gauge) (a : Axis) (x : Axis → Side) := GLeaf G a (rest a x) × GThread G a (rest a x)

/-- The circle of layers along `a`. -/
abbrev XCircle (G : Gauge) (a : Axis) (x : Axis → Side) := Per (x a) → XLayer G a x

variable {G : Gauge} {x : Axis → Side}

/-- The unit step along the axis `i`. -/
def xstep (x : Axis → Side) (i : Axis) : XSite x := Pi.single i 1

/-- The holonomy round the plaquette at the site `f.1` in the plane `f.2`. -/
def xface (U : XConfig G x) (f : XSite x × AxPair) : G.El :=
  U (f.1, f.2.val.1) * U (f.1 + xstep x f.2.val.1, f.2.val.2) *
    (U (f.1 + xstep x f.2.val.2, f.2.val.1))⁻¹ * (U (f.1, f.2.val.2))⁻¹

/-- The Wilson energy: the price of every plaquette. -/
def xenergy (U : XConfig G x) : ℝ := ∑ f : XSite x × AxPair, G.price (xface U f)

/-- The Haar product on the gauge fields. -/
def xprior (G : Gauge) (x : Axis → Side) : Measure (XConfig G x) := Measure.pi fun _ => G.probHaar

def xbare (β : ℝ) (U : XConfig G x) : ℝ := Real.exp (-β * xenergy U)

/-- **The partition function of the torus with periods `x`.** -/
def boxZ (G : Gauge) (x : Axis → Side) (β : ℝ) : ℝ := ∫ U, xbare β U ∂(xprior G x)

/-! ### The layering along an axis -/

variable (a : Axis)

/-- The site at the position `t` along `a` over the site `v` of the cross-section. -/
def xplane (t : Per (x a)) (v : GRow a (rest a x)) : XSite x :=
  fun i => if h : i = a then h ▸ t else v ⟨i, h⟩

/-- The site of the cross-section under a site. -/
def xdrop (s : XSite x) : GRow a (rest a x) := fun i => s i.val

@[simp] lemma xplane_pos (t : Per (x a)) (v : GRow a (rest a x)) : xplane a t v a = t := by simp [xplane]

@[simp] lemma xplane_row (t : Per (x a)) (v : GRow a (rest a x)) (i : Flat a) :
    xplane a t v i.val = v i := by simp [xplane, i.property]

@[simp] lemma xdropped (t : Per (x a)) (v : GRow a (rest a x)) : xdrop a (xplane a t v) = v := by
  funext i; simp [xdrop]

@[simp] lemma xplane_from (s : XSite x) : xplane a (s a) (xdrop a s) = s := by
  funext i
  by_cases h : i = a
  · subst h; simp
  · simp [xplane, h, xdrop]

@[simp] lemma xlift_time (t : Per (x a)) (v : GRow a (rest a x)) :
    xplane a t v + xstep x a = xplane a (t + 1) v := by
  funext i
  by_cases h : i = a
  · subst h; simp [xstep]
  · simp [xplane, h, xstep]

@[simp] lemma xshift (t : Per (x a)) (v : GRow a (rest a x)) (p : Flat a) :
    xplane a t v + xstep x p.val = xplane a t (gforward a v p) := by
  obtain ⟨j, hj⟩ := p
  funext i
  by_cases h : i = a
  · subst h
    simp [xstep, Pi.single_eq_of_ne (Ne.symm hj)]
  · have e1 : xplane a t v i = v ⟨i, h⟩ := by simp [xplane, h]
    have e2 : xplane a t (gforward a v ⟨j, hj⟩) i = gforward a v ⟨j, hj⟩ ⟨i, h⟩ := by simp [xplane, h]
    rw [Pi.add_apply, e1, e2]
    unfold gforward xstep
    rw [Pi.add_apply]
    by_cases hp : i = j
    · subst hp
      simp
    · have hne : (⟨i, h⟩ : Flat a) ≠ ⟨j, hj⟩ := fun e => hp (congrArg Subtype.val e)
      rw [Pi.single_eq_of_ne hp, Pi.single_eq_of_ne hne]

/-- A gauge field as a circle of layers. -/
def xleaves (U : XConfig G x) : XCircle G a x := fun t =>
  (fun p => U (xplane a t p.1, p.2.val), fun p => U (xplane a t p, a))

/-- A circle of layers as a gauge field. -/
def xchain (F : XCircle G a x) (e : XSite x × Axis) : G.El :=
  if h : e.2 = a then (F (e.1 a)).2 (xdrop a e.1) else (F (e.1 a)).1 (xdrop a e.1, ⟨e.2, h⟩)

@[simp] lemma xchain_space (F : XCircle G a x) (t : Per (x a)) (v : GRow a (rest a x)) (b : Flat a) :
    xchain a F (xplane a t v, b.val) = (F t).1 (v, b) := by simp [xchain, b.property]

@[simp] lemma xchain_time (F : XCircle G a x) (t : Per (x a)) (v : GRow a (rest a x)) :
    xchain a F (xplane a t v, a) = (F t).2 v := by simp [xchain]

/-- **The layering is an isomorphism of groups.** -/
def xslice : XConfig G x ≃* XCircle G a x where
  toFun := xleaves a
  invFun := xchain a
  left_inv U := by
    funext e
    rcases e with ⟨s, i⟩
    unfold xchain xleaves
    dsimp only
    by_cases h : i = a
    · subst h; simp
    · simp [h]
  right_inv F := by
    funext t
    apply Prod.ext
    · ext1 p; exact xchain_space a F t p.1 p.2
    · exact funext fun v => xchain_time a F t v
  map_mul' _ _ := rfl

@[fun_prop] lemma xleaves_cont : Continuous (xleaves (G := G) (x := x) a) := by
  unfold xleaves; fun_prop

@[fun_prop] lemma xchain_cont : Continuous (xchain (G := G) (x := x) a) := by
  refine continuous_pi fun i => ?_
  unfold xchain; split <;> fun_prop

/-! ### The measures -/

/-- The Haar product on a layer. -/
def xlayerLaw (G : Gauge) (a : Axis) (x : Axis → Side) : Measure (XLayer G a x) :=
  (gtrans G a (rest a x)).prod (gthreads G a (rest a x))

/-- The Haar product on the circle of layers. -/
def xspread (G : Gauge) (a : Axis) (x : Axis → Side) : Measure (XCircle G a x) :=
  Measure.pi fun _ : Per (x a) => xlayerLaw G a x

instance probXPrior : IsProbabilityMeasure (xprior G x) := by unfold xprior; infer_instance
instance probXLayerLaw : IsProbabilityMeasure (xlayerLaw G a x) := by unfold xlayerLaw; infer_instance
instance probXSpread : IsProbabilityMeasure (xspread G a x) := by unfold xspread; infer_instance

section
instance borelXLayer : BorelSpace (XLayer G a x) := by unfold XLayer GLeaf GThread; infer_instance
instance borelXCircle : BorelSpace (XCircle G a x) := by unfold XCircle XLayer GLeaf GThread; infer_instance
instance borelXConfig : BorelSpace (XConfig G x) := by unfold XConfig; infer_instance
open Measure
instance mulGLeaf : MeasurableMul (GLeaf G a (rest a x)) := by unfold GLeaf; infer_instance
instance mulGThread : MeasurableMul (GThread G a (rest a x)) := by unfold GThread; infer_instance
instance mulXLayer : MeasurableMul (XLayer G a x) := by unfold XLayer; infer_instance
instance haarXLayerLaw : IsHaarMeasure (xlayerLaw G a x) := by
  unfold xlayerLaw
  exact Measure.prod.instIsHaarMeasure (G := GLeaf G a (rest a x)) (H := GThread G a (rest a x))
    (gtrans G a (rest a x)) (gthreads G a (rest a x))
instance haarXSpread : IsHaarMeasure (xspread G a x) := by unfold xspread; constructor
instance haarXPrior : IsHaarMeasure (xprior G x) := by unfold xprior; constructor
end

lemma xleaves_volume : MeasurePreserving (xleaves a) (xprior G x) (xspread G a x) :=
  MonoidHom.measurePreserving (f := (xslice (G := G) (x := x) a).toMonoidHom) (xleaves_cont a)
    (xslice (G := G) (x := x) a).surjective (by simp)

lemma xchain_volume : MeasurePreserving (xchain a) (xspread G a x) (xprior G x) :=
  MonoidHom.measurePreserving (f := (xslice (G := G) (x := x) a).symm.toMonoidHom) (xchain_cont a)
    (xslice (G := G) (x := x) a).symm.surjective (by simp)

/-- The layering as a homeomorphism, from the circle of layers to the gauge fields. -/
def xhomeo : XCircle G a x ≃ₜ XConfig G x where
  toEquiv := (xslice (G := G) (x := x) a).symm.toEquiv
  continuous_toFun := xchain_cont a
  continuous_invFun := xleaves_cont a

/-! ### The energy, layer by layer -/

/-- The plaquette of the cross-section at the position `t`, as a plaquette of the torus. -/
def xspatialFace (t : Per (x a)) (f : GSmallFace a (rest a x)) : XSite x × AxPair :=
  (xplane a t f.1, ⟨(f.2.val.1.val, f.2.val.2.val), f.2.property⟩)

/-- The plane of the axis `b ≠ a` and `a`, in order. -/
def xord (b : Flat a) : AxPair :=
  if h : b.val < a then ⟨(b.val, a), h⟩
  else ⟨(a, b.val), lt_of_le_of_ne (not_lt.mp h) (Ne.symm b.property)⟩

/-- The plaquette over the link `v` of the cross-section joining the positions `t` and `t + 1`. -/
def xtimely (t : Per (x a)) (v : GTile a (rest a x)) : XSite x × AxPair := (xplane a t v.1, xord a v.2)

theorem xraw_cost (F : XCircle G a x) (t : Per (x a)) (f : GSmallFace a (rest a x)) :
    xface (xchain a F) (xspatialFace a t f) = gsmallLoop a (F t).1 f := by
  simp [gsmallLoop, xspatialFace, xface]

theorem xrecurring (F : XCircle G a x) (t : Per (x a)) (v : GTile a (rest a x)) :
    G.price (xface (xchain a F) (xtimely a t v)) =
      G.price (gconnect a (F t).1 (F (t + 1)).1 (F t).2 v) := by
  obtain ⟨u, b⟩ := v
  unfold xtimely xord
  by_cases h : b.val < a
  · rw [dif_pos h]
    simp [xface, gconnect]
  · rw [dif_neg h]
    have e : xface (xchain a F) (xplane a t u,
        ⟨(a, b.val), lt_of_le_of_ne (not_lt.mp h) (Ne.symm b.property)⟩)
        = (gconnect a (F t).1 (F (t + 1)).1 (F t).2 (u, b))⁻¹ := by
      simp [xface, gconnect, mul_assoc]
    rw [e, G.price_inv]

lemma xord_has (b : Flat a) : (xord a b).val.1 = a ∨ (xord a b).val.2 = a := by
  unfold xord
  by_cases h : b.val < a
  · rw [dif_pos h]; exact Or.inr rfl
  · rw [dif_neg h]; exact Or.inl rfl

lemma xord_injective : Injective (xord a) := by
  intro b c hbc
  unfold xord at hbc
  by_cases hb : b.val < a <;> by_cases hc : c.val < a
  · rw [dif_pos hb, dif_pos hc] at hbc
    exact Subtype.ext (congrArg (fun q : AxPair => q.val.1) hbc)
  · rw [dif_pos hb, dif_neg hc] at hbc
    exact absurd (congrArg (fun q : AxPair => q.val.1) hbc) b.property
  · rw [dif_neg hb, dif_pos hc] at hbc
    exact absurd (congrArg (fun q : AxPair => q.val.1) hbc).symm c.property
  · rw [dif_neg hb, dif_neg hc] at hbc
    exact Subtype.ext (congrArg (fun q : AxPair => q.val.2) hbc)

/-- **Every plaquette of the torus is a plaquette of one layer or joins two consecutive layers**, once. -/
lemma xcalendar : Bijective (Sum.elim
    (fun p : Per (x a) × GSmallFace a (rest a x) => xspatialFace a p.1 p.2)
    (fun p : Per (x a) × GTile a (rest a x) => xtimely a p.1 p.2)) := by
  have hb (p : Per (x a) × GSmallFace a (rest a x)) (q : Per (x a) × GTile a (rest a x)) :
      xspatialFace a p.1 p.2 ≠ xtimely a q.1 q.2 := by
    intro H
    have h1 : (xspatialFace a p.1 p.2).2.val.1 = (xord a q.2.2).val.1 := congrArg (fun z => z.2.val.1) H
    have h2 : (xspatialFace a p.1 p.2).2.val.2 = (xord a q.2.2).val.2 := congrArg (fun z => z.2.val.2) H
    rcases xord_has a q.2.2 with h | h
    · exact p.2.2.val.1.property (h1.trans h)
    · exact p.2.2.val.2.property (h2.trans h)
  constructor
  · rintro (⟨t, v, i⟩ | ⟨t, v, i⟩) (⟨u, w, j⟩ | ⟨u, w, j⟩) H
    · have hx : xplane a t v = xplane a u w := congrArg (fun q : XSite x × AxPair => q.1) H
      have ht : t = u := by simpa using congrFun hx a
      have hv : v = w := by simpa using congrArg (xdrop a) hx
      have hq : i = j := Subtype.ext (Prod.ext
        (Subtype.ext (congrArg (fun q : XSite x × AxPair => q.2.val.1) H))
        (Subtype.ext (congrArg (fun q : XSite x × AxPair => q.2.val.2) H)))
      rw [ht, hv, hq]
    · exact (hb _ _ H).elim
    · exact (hb _ _ H.symm).elim
    · have hx : xplane a t v = xplane a u w := congrArg (fun q : XSite x × AxPair => q.1) H
      have ht : t = u := by simpa using congrFun hx a
      have hv : v = w := by simpa using congrArg (xdrop a) hx
      have hi : xord a i = xord a j := congrArg (fun q : XSite x × AxPair => q.2) H
      have hh : i = j := xord_injective a hi
      rw [ht, hv, hh]
  · rintro ⟨s, ⟨b, c⟩, h⟩
    change b < c at h
    by_cases e : b = a
    · subst e
      refine ⟨Sum.inr (s b, xdrop b s, ⟨c, h.ne'⟩), ?_⟩
      simp [xtimely, xord, not_lt.mpr h.le]
    · by_cases e' : c = a
      · subst e'
        refine ⟨Sum.inr (s c, xdrop c s, ⟨b, h.ne⟩), ?_⟩
        simp [xtimely, xord, h]
      · refine ⟨Sum.inl (s a, xdrop a s, ⟨(⟨b, e⟩, ⟨c, e'⟩), h⟩), ?_⟩
        simp [xspatialFace]

/-- **The energy is a sum over the layers**: the potential of each layer and the transition to the next. -/
theorem xtotal (F : XCircle G a x) : xenergy (xchain a F) =
    ∑ t : Per (x a), (gpotential a (F t).1 + gtransition a (F t).1 (F (t + 1)).1 (F t).2) := by
  rw [xenergy, ← Equiv.sum_comp (Equiv.ofBijective _ (xcalendar (x := x) a)), Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type, Equiv.ofBijective_apply, Sum.elim_inl, Sum.elim_inr, xraw_cost,
    xrecurring]
  simp [gpotential, gtransition, Fintype.sum_prod_type, Finset.sum_add_distrib]

/-- **The Wilson weight is the product of the weights of consecutive layers.** -/
theorem xtotalWeight (F : XCircle G a x) (β : ℝ) :
    xbare β (xchain a F) = ∏ t, gweight a β (F t).1 (F (t + 1)).1 (F t).2 := by
  unfold xbare gweight gevenPart
  rw [xtotal]
  simp_rw [← Real.exp_add, ← Real.exp_sum]
  congr 1
  have he : ∑ t : Per (x a), gpotential a (F (t + 1)).1 = ∑ t, gpotential a (F t).1 :=
    Equiv.sum_comp (Equiv.addRight (1 : Per (x a))) fun t => gpotential a (F t).1
  simp only [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, he]; ring

/-! ### The cyclic identity -/

/-- **The partition function of the torus is the cyclic integral of the kernel along any axis**: for every axis
`a`, `boxZ G x β` is `gZ` along `a` with the period `x a` over the cross-section `rest a x`. -/
theorem boxZ_eq_gZ (β : ℝ) : (boxZ G x β : ℂ) = gZ G a (rest a x) β (x a).val := by
  have h1 : boxZ G x β = ∫ F, xbare β (xchain a F) ∂(xspread G a x) := by
    unfold boxZ
    exact ((xchain_volume (G := G) (x := x) a).integral_comp
      (xhomeo (G := G) (x := x) a).toMeasurableEquiv.measurableEmbedding (xbare β)).symm
  have h2 : boxZ G x β = ∫ F : XCircle G a x, ∏ t, gweight a β (F t).1 (F (t + 1)).1 (F t).2
      ∂(xspread G a x) := by
    rw [h1]
    exact integral_congr_ae (Eventually.of_forall fun F => xtotalWeight a F β)
  have h3 := closed_eq_integral_circle (gtrans G a (rest a x)) (gthreads G a (rest a x)) (x a).val
    (gweight (G := G) (y := rest a x) a β) (gweight_cont a β) (gheat a β)
    (fun X Y => gheat_eq_heatR a β X Y)
  rw [h2]
  exact h3.symm

end YangMills.TorusLattice
