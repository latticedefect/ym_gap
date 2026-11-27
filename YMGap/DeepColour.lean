import YMGap.StiffnessIteration
import YMGap.MixedObservable
import YMGap.TwoAxis

/-!
# At a deep site the colour of the twist is a gauge freedom: the twists at deep sites do not interact (2026-11-26)

Tom, 2026-11-26: "Yes, the one-loop drop", "okay what else lets make some big moves", "Hold, keep going",
"Compute the contact term".

## Where this comes from

`StiffnessIteration.unitTwist` puts the twist `exp(t w_p C)` at the base corner of every plaquette of the box, with
one colour `C`. A site of the pinned cell all of whose links are free (**deep**: two steps or more from the pins) can
be gauge rotated, and the rotation preserves the pinned law and the Wilson weight. On the plaquettes based there it
turns the colour of the twist into `h⁻¹ C h` (`PinnedStiffness.twistEnergy_gaugeAct`, `CornerTwist.cornerZ_free`).
So the colour of the twist at a deep site is not fixed by anything: it is averaged.

For the one-loop computation this decides the expansion point. At the identity pins the linear current of the unit
twist vanishes on every free link (each free link lies in two plaquettes of each plane, both based in the box, with
opposite signs, and the speeds are equal), so `x = 0` is the relaxed background in the colour frame of the pins. But
the frames of the deep sites are not fixed. Rotating one by `h` with `h⁻¹ C h = −C` (`FlipsColour`; every `C` in
`su(2)` or `so(3)` has one) flips the sign of the current there and leaves the other sites alone.

## What is proved

* **`map_gaugeAct_pinnedLaw`**, **`gibbsMean_gaugeAct`**: a gauge rotation at a deep site preserves the pinned law and
  every Gibbs mean of a continuous function. **`q4_base_gaugeAct`**: it conjugates the colour at the base corner of
  the plaquettes based there.
* **`mean_deep_current`**: if `C` flips, the current of a plaquette based at a deep site has mean zero.
  **`mean_deep_cross`**: the currents of two plaquettes with different bases, one of them deep, are uncorrelated.
* **`cellStiff_eq_Φ`**: for base speeds `w` (as `unitTwist` has), the cell stiffness is
  `Φ(w) = β Σ_p w_p² b_p − β² (Σ_{p,q} w_p w_q c_{pq} − (Σ_p w_p m_p)²)`, with `b`, `m`, `c` the Gibbs means of the
  contact, the current and the product of two currents of single plaquettes.
* **`Φ_split`** (finite algebra): if `m_p = 0` at deep bases and `c_{pq} = 0` for different bases one of which is
  deep, then `Φ(w)` is the sum over deep sites `x` of `Φ` of the part of `w` based at `x`, plus `Φ` of the rest.
* **`cellStiff_deep_split`**: so, if `C` flips, **the cell stiffness of every base twist is the sum of the
  stiffnesses of its parts at the single deep sites, plus the stiffness of its part in the boundary layer**. Every
  coupling, every boundary, every cell. **`cellStiff_deep_additive`**: a twist that lives on deep sites only has
  stiffness exactly the sum of the stiffnesses of its single-site parts.

## What this says about the running (*a computation, not Lean*)

Tom, the same day: "you think of the cell growing but its coupling in the lattice". `cellStiff_deep_split` says the
stiffness of a cell is local: a sum of single-site stiffnesses plus a boundary layer, so **it reads the coupling of the
lattice the cell sits on**. With `w_p = A/m²` on the box, the deep sites carry all but a fraction `O(1/m)` of `Σ w_p²`,
and as the cell grows at a fixed coupling the stiffness tends to `Σ A²` times a single-site function `s(β)` of that
coupling. At weak coupling, for a twist in one plane, the contact gives `β |C|²/N` and the single-site current variance
takes about half of it back (the plaquette's equipartition), so `s(β) ≈ β |C|²/(2N)`. The running is in `β` from level
to level, not in the size of the cell at one `β`: the level form is `LevelsBelow` (below their reference) on
`TrajectoryDoor` (above it).

So the inputs that ask the stiffness of ever larger cells at **one** coupling to fall below a fixed `θ`
(`StiffnessIteration.StiffIterationAt`, `ShellDrop.ShellDropAt`, `RungStiffness.RungReadingAt`) and
`ReferenceStiffness.ReferenceCellStiffnessAt` (cells of the bare lattice, whose coupling grows along the family) ask
the wrong question for this twist, and would be false at weak coupling: `StiffAt g β R θ` fails at every large side
once `θ < s(β) Σ A²`. The lower bound on `s(β)` that would make this a theorem (a weak-coupling bound on the
single-site current variance) is not proved here.

**The contact term itself**, the question asked: at a deep base the mean contact is colour averaged. By Schur's lemma
its mean is `−(tr C²/N) ⟨rtr U_p⟩ w_p²`, so its one-loop part is the tadpole `−(|C|²/N) Σ w_p² · β(1 − ⟨P⟩)`, tending
to `−(|C|²/N) Σ w_p² · (N² − 1)/4` at weak coupling: the familiar tadpole shift of the lattice coupling, local and the
same at every scale. It does not run either. (The Schur step is not written here; `ConjCommutant` has Schur for the
unitary group.)

## The level form, and the alternative not taken

The level form (`LevelsBelow`): a per-level drop of `s`, read as a drop of the level's coupling
(`LevelsBelow.couplingDrop_of_stiffDrop`), extends the flip's proved base level by level to every family's reference
coupling. The alternative, growing the cell at a fixed bare coupling with the twist put on the pins
(`CornerTwist.cornerZ_biTwist` moves a twist of the pins onto the boundary layer, whose frames no gauge rotation can
move; the Schrödinger-functional coupling), was set aside for it.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills

namespace DeepColour

open MeasureTheory
open scoped Classical Matrix.Norms.L2Operator
open TwistCalculus CornerTwist PinnedStiffness CommutatorForm FourthWard CommutatorBound TwoSidedWard MixedWard
open CurrentMoment
open StiffnessIteration

variable {g : GaugeGroup} {l : ℕ+}

/-- A site all of whose links are free. -/
def Deep (Λ : Set (Site l × Axis)) (x : Site l) : Prop :=
  ∀ e : Site l × Axis, e ∉ Λ → e.1 ≠ x ∧ e.1 + Pi.single e.2 1 ≠ x

/-- The gauge transformation by `h` at the site `x` alone. -/
def atSite (x : Site l) (h : g.image) : Site l → g.image := fun y => if y = x then h else 1

lemma atSite_self (x : Site l) (h : g.image) : atSite x h x = h := if_pos rfl

lemma atSite_ne {x y : Site l} (h : g.image) (hy : y ≠ x) : atSite x h y = 1 := if_neg hy

/-- `C` is sent to `−C` by conjugation with an element of the group. Every `C` in `su(2)` or `so(3)` is. -/
def FlipsColour (g : GaugeGroup) (C : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) : Prop :=
  ∃ h : g.image, ((h⁻¹ : g.image).val.val) * C * h.val.val = -C

/-! ## 1. A gauge rotation at a deep site preserves the pinned law and the Gibbs means -/

section Gauge

variable (Λ : Set (Site l × Axis)) (haar : Measure g.image) [IsProbabilityMeasure haar]
  [haar.IsMulLeftInvariant] [haar.IsMulRightInvariant]

lemma map_gaugeAct_pinnedLaw {x : Site l} (hx : Deep Λ x) (h : g.image) (V : Configuration g l) :
    (pinnedLaw Λ haar V).map (gaugeAct (atSite x h)) = pinnedLaw Λ haar V := by
  let γ : Site l × Axis → g.image := fun e => atSite x h e.1
  let δ : Site l × Axis → g.image := fun e => atSite x h (e.1 + Pi.single e.2 1)
  have hγ : ∀ e, e ∉ Λ → γ e = 1 := fun e he => atSite_ne h (hx e he).1
  have hδ : ∀ e, e ∉ Λ → δ e = 1 := fun e he => atSite_ne h (hx e he).2
  have hg : gaugeAct (l := l) (atSite x h) = biTwist γ δ := rfl
  have hT := measurePreserving_biTwist (l := l) haar γ δ
  have hcomm : biTwist γ δ ∘ pin Λ V = pin Λ V ∘ biTwist γ δ := by
    funext U e
    simp only [Function.comp_apply, pin, biTwist]
    by_cases he : e ∈ Λ
    · simp [he]
    · simp [he, hγ e he, hδ e he]
  rw [hg]
  unfold pinnedLaw
  rw [Measure.map_map hT.measurable (measurable_pin Λ V), hcomm,
    ← Measure.map_map (measurable_pin Λ V) hT.measurable, hT.map_eq]

lemma integral_gaugeAct {x : Site l} (hx : Deep Λ x) (h : g.image) (V : Configuration g l)
    (F : Configuration g l → ℝ) (hF : Continuous F) :
    ∫ W, F (gaugeAct (atSite x h) W) ∂(pinnedLaw Λ haar V) = ∫ W, F W ∂(pinnedLaw Λ haar V) := by
  have hm : Measurable (gaugeAct (l := l) (atSite x h)) :=
    (measurePreserving_gaugeAct haar (atSite x h)).measurable
  rw [← integral_map hm.aemeasurable hF.aestronglyMeasurable, map_gaugeAct_pinnedLaw Λ haar hx h V]

lemma wilsonEnergy_gaugeAct (t : Site l → g.image) (W : Configuration g l) :
    wilsonEnergy (gaugeAct t W) = wilsonEnergy W := by
  rw [← twistEnergy_one (gaugeAct t W), twistEnergy_gaugeAct, ← twistEnergy_one W]
  congr 1
  funext p
  simp

/-- **A gauge rotation at a deep site does not change any Gibbs mean of a continuous function.** -/
theorem gibbsMean_gaugeAct {x : Site l} (hx : Deep Λ x) (h : g.image) (V : Configuration g l) (β : ℝ)
    (F : Configuration g l → ℝ) (hF : Continuous F) :
    gibbsMean β (pinnedLaw Λ haar V) (fun W => F (gaugeAct (atSite x h) W))
      = gibbsMean β (pinnedLaw Λ haar V) F := by
  unfold gibbsMean
  congr 1
  have hc : Continuous fun W : Configuration g l => F W * Real.exp (-β * wilsonEnergy W) :=
    hF.mul (Real.continuous_exp.comp (continuous_const.mul CommutatorBound.continuous_wilsonEnergy))
  calc ∫ W, F (gaugeAct (atSite x h) W) * Real.exp (-β * wilsonEnergy W) ∂(pinnedLaw Λ haar V)
      = ∫ W, (fun W => F W * Real.exp (-β * wilsonEnergy W)) (gaugeAct (atSite x h) W)
          ∂(pinnedLaw Λ haar V) := by
        simp only [wilsonEnergy_gaugeAct]
    _ = _ := integral_gaugeAct Λ haar hx h V _ hc

end Gauge

/-! ## 2. The colour at the base corner -/

lemma q4_base_eq (W : Configuration g l) (p : Site l × Directions) (X : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) :
    q4 (matsN W p) X 1 1 1 = tr6 (X * (plaquette W p.1 p.2.val.1 p.2.val.2).val.val) := by
  unfold q4 matsN mats plaquette
  simp [Matrix.mul_assoc]

/-- **A gauge rotation conjugates the colour at the base corner.** -/
lemma q4_base_gaugeAct (t : Site l → g.image) (W : Configuration g l) (p : Site l × Directions)
    (X : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) :
    q4 (matsN (gaugeAct t W) p) X 1 1 1
      = q4 (matsN W p) (((t p.1)⁻¹ : g.image).val.val * X * (t p.1).val.val) 1 1 1 := by
  rw [q4_base_eq, q4_base_eq, plaquette_gaugeAct]
  unfold tr6
  congr 1
  simp only [Subgroup.coe_mul, Submonoid.coe_mul]
  set T := (t p.1).val.val
  set Ti := ((t p.1)⁻¹ : g.image).val.val
  set P := (plaquette W p.1 p.2.val.1 p.2.val.2).val.val
  calc Matrix.trace (X * (T * P * Ti)) = Matrix.trace ((X * T * P) * Ti) := by simp only [Matrix.mul_assoc]
    _ = Matrix.trace (Ti * (X * T * P)) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace (Ti * X * T * P) := by simp only [Matrix.mul_assoc]

lemma q4_neg0 {n : ℕ} (U : Fin 4 → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (M0 M1 M2 M3 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    q4 U (-M0) M1 M2 M3 = -q4 U M0 M1 M2 M3 := by
  have h := q4_smul0 U M0 M1 M2 M3 (-1)
  rw [neg_one_smul] at h
  rw [h]
  ring

lemma continuous_q4_base (p : Site l × Directions) (X : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) :
    Continuous fun W : Configuration g l => q4 (matsN W p) X 1 1 1 := by
  have hm : ∀ k, Continuous fun W : Configuration g l => matsN W p k := fun k =>
    TwoAxis.continuous_mats p.1 p.2.val.1 p.2.val.2 k
  unfold q4 tr6
  exact Complex.continuous_re.comp (((((((((continuous_const.matrix_mul (hm 0)).matrix_mul
    continuous_const).matrix_mul (hm 1)).matrix_mul continuous_const).matrix_mul (hm 2)).matrix_mul
    continuous_const).matrix_mul (hm 3))).matrix_trace)

lemma abs_q4_base_le (W : Configuration g l) (p : Site l × Directions)
    (X : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) :
    |q4 (matsN W p) X 1 1 1| ≤ ((g.n + 1 : ℕ) : ℝ) * (‖X‖ * ‖(1 : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ)‖ *
      ‖(1 : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ)‖ * ‖(1 : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ)‖) :=
  MixedObservable.abs_q4_le _ (fun i => norm_mats_le W p.1 p.2.val.1 p.2.val.2 i) _ _ _ _

/-! ## 3. The currents at deep sites -/

lemma gibbsMean_neg (β : ℝ) (ν : Measure (Configuration g l)) (F : Configuration g l → ℝ) :
    gibbsMean β ν (fun W => -F W) = -gibbsMean β ν F := by
  unfold gibbsMean
  rw [← neg_div]
  congr 1
  rw [← integral_neg]
  congr 1
  funext W
  ring

section Deep

variable (Λ : Set (Site l × Axis)) (haar : Measure g.image) [IsProbabilityMeasure haar]
  [haar.IsMulLeftInvariant] [haar.IsMulRightInvariant]

/-- **The current at a deep site has mean zero**, when the colour flips. -/
theorem mean_deep_current {x : Site l} (hx : Deep Λ x) {C : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ}
    (hC : FlipsColour g C) (V : Configuration g l) (β : ℝ) (p : Site l × Directions) (hp : p.1 = x) :
    gibbsMean β (pinnedLaw Λ haar V) (fun W => q4 (matsN W p) C 1 1 1) = 0 := by
  obtain ⟨h, hh⟩ := hC
  have key := gibbsMean_gaugeAct Λ haar hx h V β (fun W => q4 (matsN W p) C 1 1 1) (continuous_q4_base p C)
  have e : (fun W => q4 (matsN (gaugeAct (atSite x h) W) p) C 1 1 1)
      = fun W => -q4 (matsN W p) C 1 1 1 := by
    funext W
    rw [q4_base_gaugeAct, hp, atSite_self, hh, q4_neg0]
  rw [e, gibbsMean_neg] at key
  linarith

/-- **The currents of two plaquettes with different bases, one of them deep, are uncorrelated**, when the colour
flips. -/
theorem mean_deep_cross {x : Site l} (hx : Deep Λ x) {C : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ}
    (hC : FlipsColour g C) (V : Configuration g l) (β : ℝ) (p q : Site l × Directions) (hp : p.1 = x)
    (hq : q.1 ≠ x) :
    gibbsMean β (pinnedLaw Λ haar V) (fun W => q4 (matsN W p) C 1 1 1 * q4 (matsN W q) C 1 1 1) = 0 := by
  obtain ⟨h, hh⟩ := hC
  have key := gibbsMean_gaugeAct Λ haar hx h V β
    (fun W => q4 (matsN W p) C 1 1 1 * q4 (matsN W q) C 1 1 1)
    ((continuous_q4_base p C).mul (continuous_q4_base q C))
  have e : (fun W => q4 (matsN (gaugeAct (atSite x h) W) p) C 1 1 1 * q4 (matsN (gaugeAct (atSite x h) W) q) C 1 1 1)
      = fun W => -(q4 (matsN W p) C 1 1 1 * q4 (matsN W q) C 1 1 1) := by
    funext W
    rw [q4_base_gaugeAct, q4_base_gaugeAct, hp, atSite_self, atSite_ne h hq, hh, q4_neg0]
    simp only [inv_one, OneMemClass.coe_one, Matrix.one_mul, Matrix.mul_one]
    ring
  rw [e, gibbsMean_neg] at key
  linarith

end Deep

/-! ## 4. The stiffness of a base twist through single plaquettes -/

/-- The current of one plaquette, per unit speed at its base: `−q4(C)/N`. -/
def cur (C : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) (W : Configuration g l) (p : Site l × Directions) : ℝ :=
  (-1 / ((g.n + 1 : ℕ) : ℝ)) * q4 (matsN W p) C 1 1 1

/-- The contact of one plaquette, per unit speed squared at its base: `−q4(C²)/N`. -/
def con (C : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) (W : Configuration g l) (p : Site l × Directions) : ℝ :=
  (-1 / ((g.n + 1 : ℕ) : ℝ)) * q4 (matsN W p) (C * C) 1 1 1

variable (C : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ)

lemma Lg_baseSp (w : Site l × Directions → ℝ) (W : Configuration g l) :
    Lg C W (baseSp w) = ∑ p, w p * cur C W p := by
  unfold Lg cur
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [ln, baseSp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, zero_mul, add_zero]
  ring

lemma Bg_baseSp (w : Site l × Directions → ℝ) (W : Configuration g l) :
    Bg C W (baseSp w) (baseSp w) = ∑ p, w p ^ 2 * con C W p := by
  unfold Bg con
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [bl, baseSp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, zero_mul, mul_zero, add_zero]
  ring

lemma continuous_cur (p : Site l × Directions) : Continuous fun W : Configuration g l => cur C W p :=
  continuous_const.mul (continuous_q4_base p C)

lemma continuous_con (p : Site l × Directions) : Continuous fun W : Configuration g l => con C W p :=
  continuous_const.mul (continuous_q4_base p (C * C))

lemma bdd_mul_q4 (r : ℝ) (p : Site l × Directions) (X : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ) :
    ∃ c : ℝ, ∀ W : Configuration g l, |r * q4 (matsN W p) X 1 1 1| ≤ c :=
  ⟨|r| * (((g.n + 1 : ℕ) : ℝ) * (‖X‖ * ‖(1 : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ)‖ *
      ‖(1 : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ)‖ * ‖(1 : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ)‖)),
    fun W => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_q4_base_le W p X) (abs_nonneg r)⟩

lemma gibbsMean_mul_left (β : ℝ) (ν : Measure (Configuration g l)) (c : ℝ) (F : Configuration g l → ℝ) :
    gibbsMean β ν (fun W => c * F W) = c * gibbsMean β ν F := by
  unfold gibbsMean
  simp only [mul_assoc]
  rw [integral_const_mul, mul_div_assoc]

lemma gibbsMean_sum {ι : Type*} (s : Finset ι) (β : ℝ) (ν : Measure (Configuration g l)) [IsFiniteMeasure ν]
    (f : ι → Configuration g l → ℝ) (hf : ∀ i, Continuous (f i)) (hb : ∀ i, ∃ c, ∀ W, |f i W| ≤ c) :
    gibbsMean β ν (fun W => ∑ i ∈ s, f i W) = ∑ i ∈ s, gibbsMean β ν (f i) := by
  unfold gibbsMean
  rw [← Finset.sum_div]
  congr 1
  simp only [Finset.sum_mul]
  rw [integral_finsetSum]
  intro i _
  obtain ⟨c, hc⟩ := hb i
  exact integrable_cont_bdd β ν (f i) (hf i) hc

/-- The cell stiffness as a quadratic form in the speeds, through the Gibbs means of single plaquettes. -/
def Φ {P : Type*} [Fintype P] (β : ℝ) (b m : P → ℝ) (c : P → P → ℝ) (w : P → ℝ) : ℝ :=
  β * ∑ p, w p ^ 2 * b p - β ^ 2 * (∑ p, ∑ q, w p * w q * c p q - (∑ p, w p * m p) ^ 2)

/-- **The stiffness of a base twist through single plaquettes.** -/
theorem cellStiff_eq_Φ (β : ℝ) (ν : Measure (Configuration g l)) [IsFiniteMeasure ν]
    (w : Site l × Directions → ℝ) :
    cellStiff C β ν (baseSp w) (baseSp w)
      = Φ β (fun p => gibbsMean β ν (fun W => con C W p)) (fun p => gibbsMean β ν (fun W => cur C W p))
          (fun p q => gibbsMean β ν (fun W => cur C W p * cur C W q)) w := by
  have hB : (fun W => Bg C W (baseSp w) (baseSp w)) = fun W => ∑ p, w p ^ 2 * con C W p :=
    funext (Bg_baseSp C w)
  have hL : (fun W => Lg C W (baseSp w)) = fun W => ∑ p, w p * cur C W p := funext (Lg_baseSp C w)
  have hLL : (fun W => Lg C W (baseSp w) * Lg C W (baseSp w))
      = fun W => ∑ pq ∈ (Finset.univ ×ˢ Finset.univ : Finset ((Site l × Directions) × (Site l × Directions))),
          (w pq.1 * w pq.2) * (cur C W pq.1 * cur C W pq.2) := by
    funext W
    rw [Lg_baseSp, Finset.sum_mul_sum, Finset.sum_product]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    ring
  have h1 : gibbsMean β ν (fun W => ∑ p, w p ^ 2 * con C W p) = ∑ p, w p ^ 2 * gibbsMean β ν (fun W => con C W p) := by
    rw [gibbsMean_sum Finset.univ β ν (fun p W => w p ^ 2 * con C W p)
      (fun p => continuous_const.mul (continuous_con C p))
      (fun p => by
        obtain ⟨c, hc⟩ := bdd_mul_q4 (w p ^ 2 * (-1 / ((g.n + 1 : ℕ) : ℝ))) p (C * C)
        refine ⟨c, fun W => ?_⟩
        have h0 := hc W
        rw [mul_assoc] at h0
        exact h0)]
    exact Finset.sum_congr rfl fun p _ => gibbsMean_mul_left β ν _ _
  have h2 : gibbsMean β ν (fun W => ∑ p, w p * cur C W p) = ∑ p, w p * gibbsMean β ν (fun W => cur C W p) := by
    rw [gibbsMean_sum Finset.univ β ν (fun p W => w p * cur C W p)
      (fun p => continuous_const.mul (continuous_cur C p))
      (fun p => by
        obtain ⟨c, hc⟩ := bdd_mul_q4 (w p * (-1 / ((g.n + 1 : ℕ) : ℝ))) p C
        refine ⟨c, fun W => ?_⟩
        have h0 := hc W
        rw [mul_assoc] at h0
        exact h0)]
    exact Finset.sum_congr rfl fun p _ => gibbsMean_mul_left β ν _ _
  have h3 : gibbsMean β ν (fun W => ∑ pq ∈ (Finset.univ ×ˢ Finset.univ :
        Finset ((Site l × Directions) × (Site l × Directions))), (w pq.1 * w pq.2) * (cur C W pq.1 * cur C W pq.2))
      = ∑ p, ∑ q, w p * w q * gibbsMean β ν (fun W => cur C W p * cur C W q) := by
    rw [gibbsMean_sum (Finset.univ ×ˢ Finset.univ) β ν
      (fun (pq : (Site l × Directions) × (Site l × Directions)) W => (w pq.1 * w pq.2) * (cur C W pq.1 * cur C W pq.2))
      (fun pq => continuous_const.mul ((continuous_cur C pq.1).mul (continuous_cur C pq.2)))
      (fun pq => by
        obtain ⟨c₁, hc₁⟩ := bdd_mul_q4 (-1 / ((g.n + 1 : ℕ) : ℝ)) pq.1 C
        obtain ⟨c₂, hc₂⟩ := bdd_mul_q4 (-1 / ((g.n + 1 : ℕ) : ℝ)) pq.2 C
        refine ⟨|w pq.1 * w pq.2| * (c₁ * c₂), fun W => ?_⟩
        rw [abs_mul (w pq.1 * w pq.2), abs_mul (cur C W pq.1)]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (hc₁ W) (hc₂ W) (abs_nonneg _)
          ((abs_nonneg _).trans (hc₁ W))) (abs_nonneg _)),
      Finset.sum_product]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => gibbsMean_mul_left β ν _ _
  unfold cellStiff Φ
  rw [hB, hLL, hL, h1, h2, h3]
  ring

/-! ## 5. The finite algebra: a quadratic form whose deep blocks do not talk -/

section Algebra

variable {P S : Type*} [Fintype P] [Fintype S] (base : P → S) (D : S → Prop)

/-- The part of `w` based at the deep site `x` (zero if `x` is not deep). -/
def part (x : S) (w : P → ℝ) (p : P) : ℝ := if base p = x ∧ D x then w p else 0

/-- The part of `w` in the boundary layer: on the plaquettes whose base is not deep. -/
def rest (w : P → ℝ) (p : P) : ℝ := if D (base p) then 0 else w p

omit [Fintype P] [Fintype S] in
lemma part_of_ne {x : S} {p : P} (w : P → ℝ) (h : base p ≠ x) : part base D x w p = 0 := by
  simp [part, h]

omit [Fintype P] [Fintype S] in
lemma part_of_not {x : S} {p : P} (w : P → ℝ) (h : ¬ D (base p)) : part base D x w p = 0 := by
  unfold part
  split_ifs with h'
  · exact absurd (by rw [h'.1]; exact h'.2) h
  · rfl

omit [Fintype P] in
lemma sum_part_sq_mul (p : P) (w : P → ℝ) (r : ℝ) :
    ∑ x, part base D x w p ^ 2 * r = if D (base p) then w p ^ 2 * r else 0 := by
  rw [Finset.sum_eq_single (base p)]
  · by_cases hD : D (base p) <;> simp [part, hD]
  · intro x _ hx
    rw [part_of_ne base D w (Ne.symm hx)]
    ring
  · intro h
    exact absurd (Finset.mem_univ _) h

omit [Fintype P] in
lemma sum_part_mul_mul (p q : P) (w : P → ℝ) (r : ℝ) :
    ∑ x, part base D x w p * part base D x w q * r
      = if base p = base q ∧ D (base p) then w p * w q * r else 0 := by
  rw [Finset.sum_eq_single (base p)]
  · by_cases hD : D (base p)
    · by_cases hpq : base p = base q
      · have hDq : D (base q) := hpq ▸ hD
        simp [part, hDq, hpq]
      · simp [part, hD, hpq, Ne.symm hpq]
    · simp [part, hD]
  · intro x _ hx
    rw [part_of_ne base D w (Ne.symm hx)]
    ring
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **The deep blocks of the form do not talk**: if the mean current vanishes at deep bases and the currents of
different bases, one deep, are uncorrelated, the form is the sum of its single deep sites plus the layer. -/
theorem Φ_split (β : ℝ) (b m : P → ℝ) (c : P → P → ℝ) (hm : ∀ p, D (base p) → m p = 0)
    (hc : ∀ p q, base p ≠ base q → D (base p) ∨ D (base q) → c p q = 0) (w : P → ℝ) :
    Φ β b m c w = ∑ x, Φ β b m c (part base D x w) + Φ β b m c (rest base D w) := by
  have hM : ∀ x, ∑ p, part base D x w p * m p = 0 := fun x => Finset.sum_eq_zero fun p _ => by
    by_cases hD : D (base p)
    · rw [hm p hD, mul_zero]
    · rw [part_of_not base D w hD, zero_mul]
  have hML : ∑ p, w p * m p = ∑ p, rest base D w p * m p := Finset.sum_congr rfl fun p _ => by
    by_cases hD : D (base p)
    · simp [rest, hD, hm p hD]
    · simp [rest, hD]
  have hA : ∀ p, w p ^ 2 * b p = ∑ x, part base D x w p ^ 2 * b p + rest base D w p ^ 2 * b p := fun p => by
    rw [sum_part_sq_mul]
    by_cases hD : D (base p) <;> simp [rest, hD]
  have hB : ∀ p q, w p * w q * c p q
      = ∑ x, part base D x w p * part base D x w q * c p q + rest base D w p * rest base D w q * c p q :=
    fun p q => by
      rw [sum_part_mul_mul]
      by_cases hc0 : c p q = 0
      · simp [hc0]
      · have hcase : base p = base q ∨ (¬ D (base p) ∧ ¬ D (base q)) := by
          by_contra hn
          rw [not_or, not_and_or, not_not, not_not] at hn
          exact hc0 (hc p q hn.1 hn.2)
        rcases hcase with hpq | ⟨hp, hq⟩
        · by_cases hD : D (base p)
          · have hDq : D (base q) := hpq ▸ hD
            simp [rest, hDq, hpq]
          · have hDq : ¬ D (base q) := hpq ▸ hD
            simp [rest, hDq, hpq]
        · simp [rest, hp, hq]
  have e1 : ∑ p, w p ^ 2 * b p = ∑ x, ∑ p, part base D x w p ^ 2 * b p + ∑ p, rest base D w p ^ 2 * b p := by
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => hA p
  have e2 : ∑ p, ∑ q, w p * w q * c p q
      = ∑ x, ∑ p, ∑ q, part base D x w p * part base D x w q * c p q
        + ∑ p, ∑ q, rest base D w p * rest base D w q * c p q := by
    calc ∑ p, ∑ q, w p * w q * c p q
        = ∑ p, ∑ q, (∑ x, part base D x w p * part base D x w q * c p q
            + rest base D w p * rest base D w q * c p q) :=
          Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => hB p q
      _ = ∑ p, ∑ q, ∑ x, part base D x w p * part base D x w q * c p q
            + ∑ p, ∑ q, rest base D w p * rest base D w q * c p q := by
          simp only [Finset.sum_add_distrib]
      _ = ∑ x, ∑ p, ∑ q, part base D x w p * part base D x w q * c p q
            + ∑ p, ∑ q, rest base D w p * rest base D w q * c p q := by
          congr 1
          rw [Finset.sum_congr rfl fun p _ => Finset.sum_comm, Finset.sum_comm]
  unfold Φ
  simp_rw [hM]
  rw [hML, e1, e2]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

end Algebra

/-! ## 6. The cell stiffness splits over the deep sites -/

section Split

variable (Λ : Set (Site l × Axis)) (haar : Measure g.image) [IsProbabilityMeasure haar]
  [haar.IsMulLeftInvariant] [haar.IsMulRightInvariant]

/-- **The cell stiffness of a base twist splits over the deep sites**: when the colour flips, it is the sum over the
deep sites of the stiffnesses of the parts of the twist based there, plus the stiffness of the part in the boundary
layer. Every coupling, every boundary. -/
theorem cellStiff_deep_split {C : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ} (hC : FlipsColour g C)
    (V : Configuration g l) (β : ℝ) (w : Site l × Directions → ℝ) :
    cellStiff C β (pinnedLaw Λ haar V) (baseSp w) (baseSp w)
      = ∑ x, cellStiff C β (pinnedLaw Λ haar V)
            (baseSp (part (fun p : Site l × Directions => p.1) (Deep Λ) x w))
            (baseSp (part (fun p : Site l × Directions => p.1) (Deep Λ) x w))
        + cellStiff C β (pinnedLaw Λ haar V) (baseSp (rest (fun p : Site l × Directions => p.1) (Deep Λ) w))
            (baseSp (rest (fun p : Site l × Directions => p.1) (Deep Λ) w)) := by
  simp only [cellStiff_eq_Φ]
  refine Φ_split (fun p : Site l × Directions => p.1) (Deep Λ) β _ _ _ (fun p hp => ?_) (fun p q hpq hD => ?_) w
  · show gibbsMean β (pinnedLaw Λ haar V) (fun W => cur C W p) = 0
    unfold cur
    rw [gibbsMean_mul_left, mean_deep_current Λ haar hp hC V β p rfl, mul_zero]
  · show gibbsMean β (pinnedLaw Λ haar V) (fun W => cur C W p * cur C W q) = 0
    have e : (fun W => cur C W p * cur C W q)
        = fun W => (-1 / ((g.n + 1 : ℕ) : ℝ)) ^ 2 * (q4 (matsN W p) C 1 1 1 * q4 (matsN W q) C 1 1 1) := by
      funext W
      unfold cur
      ring
    rw [e, gibbsMean_mul_left]
    rcases hD with hDp | hDq
    · rw [mean_deep_cross Λ haar hDp hC V β p q rfl (Ne.symm hpq), mul_zero]
    · have e' : (fun W => q4 (matsN W p) C 1 1 1 * q4 (matsN W q) C 1 1 1)
          = fun W => q4 (matsN W q) C 1 1 1 * q4 (matsN W p) C 1 1 1 := by
        funext W
        ring
      rw [e', mean_deep_cross Λ haar hDq hC V β q p rfl hpq, mul_zero]

/-- **A twist on deep sites only is the sum of its single-site twists**: the twists at different deep sites do not
interact. -/
theorem cellStiff_deep_additive {C : Matrix (Fin (g.n + 1)) (Fin (g.n + 1)) ℂ} (hC : FlipsColour g C)
    (V : Configuration g l) (β : ℝ) (w : Site l × Directions → ℝ) (hw : ∀ p, ¬ Deep Λ p.1 → w p = 0) :
    cellStiff C β (pinnedLaw Λ haar V) (baseSp w) (baseSp w)
      = ∑ x, cellStiff C β (pinnedLaw Λ haar V)
            (baseSp (part (fun p : Site l × Directions => p.1) (Deep Λ) x w))
            (baseSp (part (fun p : Site l × Directions => p.1) (Deep Λ) x w)) := by
  rw [cellStiff_deep_split Λ haar hC V β w]
  have hr : rest (fun p : Site l × Directions => p.1) (Deep Λ) w = fun _ => 0 := by
    funext p
    unfold rest
    split_ifs with hD
    · rfl
    · exact hw p hD
  rw [hr, cellStiff_eq_Φ]
  simp [Φ]

end Split

end DeepColour

end YangMills
