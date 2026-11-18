import YMGap.PinnedStiffness

/-!
# Twists at the corners of plaquettes: the exact identity behind the mixed Ward identity (2026-11-17)

Tom, 2026-11-17: "Yes, carry it over" (OpenAI's mixed Ward inequality for the O(n) model, to twists of plaquettes).

## What theirs is

`openai-math/lean/OAI/Probability/ClassicalON/` (`FiniteVolume.lean`, `RotationWork.lean`, `MixedWard.lean`,
`RotationInequality.lean`), read for this file. Their partition function carries an operator on every bond,
`S.Z K`, energy `Σ_e b_e ⟨σ_x, K_e σ_y⟩`. One exact identity generates everything:

  `Z_gauge : S.Z (S.gauge K U) = (S.rotatePins U).Z K`,   `gauge K U e = U_x⁻¹ · K_e · U_y`:

a rotation `U` of the sites moves the twist of the bonds and rotates the pins; if it fixes the pins the partition
function does not change (`Z_gauge_of_fixes_pins`). From it:

* along one axis the moved trivial twist is the exponential of a gradient, so every derivative of the partition
  function along it vanishes (`Z_gradient_line`, `fourthResponse_axisGradient`);
* in a plane it is `exp(−P_x) exp(P_y)`, not `exp(P_y − P_x)`: the difference is the commutator, and the fourth
  derivative is a second derivative along the commutator form (`fourthResponse_plane_even`,
  `mixedResponse_diagonal`), polarised to the **mixed Ward identity** `mixedResponse_ward`:
  `4 · mixed(df, dg, dh, dk) = second([f,g], [h,k]) + second([f,k], [h,g])`;
* the inequality bounds the second response of commutator forms (`commutatorForm_bound`,
  `rotation_family_bound`).

## What carries over

Sites become links and bonds become plaquettes. A rotation of the sites becomes a twist of the links, on both
sides: `biTwist γ δ U e = γ e · U e · (δ e)⁻¹`. A twist of a link changes a plaquette by elements that sit between
its links, so the twist of a plaquette that such a move produces is not one group element at the base point: it is
a group element at each of the four corners, `Corners`, with
`cornerPlaquette k U = a · U₁ · b · U₂ · c · U₃⁻¹ · d · U₄⁻¹`. With `a = τ` and the others one it is the twist of
`PinnedStiffness.lean`.

* `Corners.move γ δ`: the corner twist moved by a twist of the links: `γ₄⁻¹ a γ₁`, `δ₁⁻¹ b γ₂`, `δ₂⁻¹ c δ₃`,
  `γ₃⁻¹ d δ₄`. The counterpart of their `gauge K U`.
* **`cornerEnergy_biTwist`**: the energy at the twisted links is the energy with the moved corner twists, at
  every configuration.
* **`cornerZ_biTwist`**: for a measure on the group invariant on both sides, the partition function of a pinned
  cell with the pins twisted by `(γ, δ)` and corner twists `c` is that with the original pins and the moved corner
  twists. The counterpart of `Z_gauge`, for every element of the group.
* **`cornerZ_free`**: if `γ` and `δ` are trivial off the free links, moving the corner twists does not change the
  partition function. The counterpart of `Z_gauge_of_fixes_pins`. **`cornerZ_exact`**: so the corner twist moved
  from the trivial one costs nothing: an exact twist has the partition function of no twist.
* **`cellZ_eq_cornerZ_moved`**: the partition function of a twist of the plaquettes is that of any of its moves by
  twists of free links. For a central twist of the links this is `PinnedStiffness.cellZ_pinned_coboundary`.
* `Corners.move_move`: moves compose: the move by `(γγ', δδ')` is the move by `(γ, δ)` then by `(γ', δ')`.
  **`Corners.exact_mul`**: so the exact twist of a product is the product of the exact twists **after the first is
  conjugated by the second**, at each corner. That conjugation is where the commutator enters.

## What does not carry over here

* **The mixed Ward identity itself.** It is the fourth-order term of `cornerZ_exact` along a two-parameter family
  `γ = exp(s·A)·exp(t·B)` of twists of the links; the commutator form is the second-order term of
  `Corners.exact_mul`. Taking those derivatives needs the calculus of the partition function in the corner twists
  (their `firstWeight`, `fourthWeight`, `fourthResponse`), which is not written for the lattice law.
* **The inequality** (`commutatorForm_bound`, `rotation_family_bound`): the bound on the second response of a
  commutator form by the coupling. Not written.
* So the gain is not derived, and `FamilyBlockStart` is not reduced. No door uses this file.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills

namespace CornerTwist

open MeasureTheory PinnedStiffness
open scoped BigOperators

variable {g : GaugeGroup} {l : ℕ+}

/-! ### Corner twists -/

/-- **A twist at the four corners of a plaquette**: `a` at the base point, then `b`, `c`, `d` after the first,
second and third link. -/
@[ext] structure Corners (g : GaugeGroup) where
  a : g.image
  b : g.image
  c : g.image
  d : g.image

/-- No twist. -/
def Corners.one : Corners g := ⟨1, 1, 1, 1⟩

/-- A twist at the base point only: the twist of a plaquette of `PinnedStiffness.lean`. -/
def Corners.base (τ : g.image) : Corners g := ⟨τ, 1, 1, 1⟩

/-- **The plaquette with a twist at each corner.** -/
def cornerPlaquette (k : Corners g) (U : Configuration g l) (x : Site l) (i j : Axis) : g.image :=
  k.a * U (x, i) * k.b * U (x + Pi.single i 1, j) * k.c * (U (x + Pi.single j 1, i))⁻¹ * k.d * (U (x, j))⁻¹

lemma cornerPlaquette_base (τ : g.image) (U : Configuration g l) (x : Site l) (i j : Axis) :
    cornerPlaquette (Corners.base τ) U x i j = τ * plaquette U x i j := by
  unfold cornerPlaquette Corners.base plaquette
  simp only [mul_one, mul_assoc]

lemma continuous_cornerPlaquette (k : Corners g) (x : Site l) (i j : Axis) :
    Continuous fun U : Configuration g l => cornerPlaquette k U x i j := by
  have h1 : Continuous fun U : Configuration g l => U (x, i) := continuous_apply _
  have h2 : Continuous fun U : Configuration g l => U (x + Pi.single i 1, j) := continuous_apply _
  have h3 : Continuous fun U : Configuration g l => (U (x + Pi.single j 1, i))⁻¹ :=
    (continuous_apply _).inv
  have h4 : Continuous fun U : Configuration g l => (U (x, j))⁻¹ := (continuous_apply _).inv
  have ha : Continuous fun U : Configuration g l => k.a * U (x, i) := continuous_const.mul h1
  have hb : Continuous fun U : Configuration g l => k.a * U (x, i) * k.b := ha.mul continuous_const
  have hc : Continuous fun U : Configuration g l => k.a * U (x, i) * k.b * U (x + Pi.single i 1, j) :=
    hb.mul h2
  have hd : Continuous fun U : Configuration g l =>
      k.a * U (x, i) * k.b * U (x + Pi.single i 1, j) * k.c := hc.mul continuous_const
  have he : Continuous fun U : Configuration g l =>
      k.a * U (x, i) * k.b * U (x + Pi.single i 1, j) * k.c * (U (x + Pi.single j 1, i))⁻¹ := hd.mul h3
  have hf : Continuous fun U : Configuration g l =>
      k.a * U (x, i) * k.b * U (x + Pi.single i 1, j) * k.c * (U (x + Pi.single j 1, i))⁻¹ * k.d :=
    he.mul continuous_const
  exact hf.mul h4

/-- **The energy with corner twists.** -/
def cornerEnergy (c : Site l × Directions → Corners g) (U : Configuration g l) : ℝ :=
  ∑ p : Site l × Directions, (1 - rtr (cornerPlaquette (c p) U p.1 p.2.val.1 p.2.val.2))

lemma cornerEnergy_base (τ : Site l × Directions → g.image) (U : Configuration g l) :
    cornerEnergy (fun p => Corners.base (τ p)) U = twistEnergy τ U := by
  unfold cornerEnergy twistEnergy
  exact Finset.sum_congr rfl fun p _ => by rw [cornerPlaquette_base]

lemma continuous_cornerEnergy (c : Site l × Directions → Corners g) :
    Continuous fun U : Configuration g l => cornerEnergy c U :=
  continuous_finsetSum _ fun _ _ =>
    continuous_const.sub (continuous_rtr.comp (continuous_cornerPlaquette _ _ _ _))

/-! ### Twists of the links, and how they move the corner twists -/

/-- **A twist of the links on both sides**: `γ e` on the left, `(δ e)⁻¹` on the right. -/
def biTwist (γ δ : Site l × Axis → g.image) (U : Configuration g l) : Configuration g l :=
  fun e => γ e * U e * (δ e)⁻¹

/-- **The corner twist moved by a twist of the links.** The counterpart of their `gauge K U`. -/
def Corners.move (γ δ : Site l × Axis → g.image) (x : Site l) (i j : Axis) (k : Corners g) : Corners g :=
  ⟨(γ (x, j))⁻¹ * k.a * γ (x, i),
   (δ (x, i))⁻¹ * k.b * γ (x + Pi.single i 1, j),
   (δ (x + Pi.single i 1, j))⁻¹ * k.c * δ (x + Pi.single j 1, i),
   (γ (x + Pi.single j 1, i))⁻¹ * k.d * δ (x, j)⟩

/-- At the twisted links the corner-twisted plaquette is the conjugate of the plaquette with the moved twist. -/
lemma cornerPlaquette_biTwist (k : Corners g) (γ δ : Site l × Axis → g.image) (U : Configuration g l)
    (x : Site l) (i j : Axis) :
    cornerPlaquette k (biTwist γ δ U) x i j
      = γ (x, j) * cornerPlaquette (k.move γ δ x i j) U x i j * (γ (x, j))⁻¹ := by
  unfold cornerPlaquette biTwist Corners.move
  group

/-- **The energy at the twisted links is the energy with the moved corner twists.** -/
theorem cornerEnergy_biTwist (c : Site l × Directions → Corners g) (γ δ : Site l × Axis → g.image)
    (U : Configuration g l) :
    cornerEnergy c (biTwist γ δ U)
      = cornerEnergy (fun p => (c p).move γ δ p.1 p.2.val.1 p.2.val.2) U := by
  unfold cornerEnergy
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [cornerPlaquette_biTwist, rtr_conj]

/-- **Moves compose.** -/
lemma Corners.move_move (γ δ γ' δ' : Site l × Axis → g.image) (x : Site l) (i j : Axis) (k : Corners g) :
    (k.move γ δ x i j).move γ' δ' x i j = k.move (γ * γ') (δ * δ') x i j := by
  ext <;> simp only [Corners.move, Pi.mul_apply] <;> group

/-- **The exact twist of a product is the product of the exact twists after the first is conjugated by the
second**, at the base corner: `(γγ')₄⁻¹ (γγ')₁ = γ'₄⁻¹ · (γ₄⁻¹ γ₁) · γ'₄ · (γ'₄⁻¹ γ'₁)`. -/
lemma Corners.exact_mul (γ δ γ' δ' : Site l × Axis → g.image) (x : Site l) (i j : Axis) :
    ((Corners.one : Corners g).move (γ * γ') (δ * δ') x i j).a
      = (γ' (x, j))⁻¹ * ((Corners.one : Corners g).move γ δ x i j).a * γ' (x, j)
        * ((Corners.one : Corners g).move γ' δ' x i j).a := by
  simp only [Corners.move, Corners.one, Pi.mul_apply]
  group

/-- A twist of the links on both sides keeps the product of a measure invariant on both sides. -/
theorem measurePreserving_biTwist (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsMulLeftInvariant] [haar.IsMulRightInvariant] (γ δ : Site l × Axis → g.image) :
    MeasurePreserving (biTwist (l := l) γ δ) (Measure.pi fun _ : Site l × Axis => haar)
      (Measure.pi fun _ : Site l × Axis => haar) := by
  have hone : ∀ a b : g.image, MeasurePreserving (fun u : g.image => a * u * b) haar haar := fun a b =>
    (measurePreserving_mul_right haar b).comp (measurePreserving_mul_left haar a)
  have hpi := measurePreserving_pi (fun _ : Site l × Axis => haar) (fun _ : Site l × Axis => haar)
    (f := fun (e : Site l × Axis) (u : g.image) => γ e * u * (δ e)⁻¹)
    (fun e => hone (γ e) ((δ e)⁻¹))
  have hfun : biTwist (l := l) γ δ
      = fun (U : Configuration g l) (e : Site l × Axis) => γ e * U e * (δ e)⁻¹ := rfl
  rw [hfun]
  exact hpi

/-! ### The partition function with corner twists, and the exact identity -/

/-- **The partition function of the corner-twisted energy** against a measure on the configurations. -/
def cornerZ (β : ℝ) (ν : Measure (Configuration g l)) (c : Site l × Directions → Corners g) : ℝ :=
  ∫ U, Real.exp (-β * cornerEnergy c U) ∂ν

/-- With twists at the base points only it is the partition function of `PinnedStiffness.lean`. -/
lemma cornerZ_base (β : ℝ) (ν : Measure (Configuration g l)) (τ : Site l × Directions → g.image) :
    cornerZ β ν (fun p => Corners.base (τ p)) = cellZ β ν τ := by
  unfold cornerZ cellZ
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  show Real.exp (-β * cornerEnergy (fun p => Corners.base (τ p)) U) = Real.exp (-β * twistEnergy τ U)
  rw [cornerEnergy_base]

section pinned

variable (Λ : Set (Site l × Axis)) [DecidablePred (· ∈ Λ)]

lemma cornerZ_pinned (β : ℝ) (haar : Measure g.image) [IsProbabilityMeasure haar] (V : Configuration g l)
    (c : Site l × Directions → Corners g) :
    cornerZ β (pinnedLaw Λ haar V) c
      = ∫ U, Real.exp (-β * cornerEnergy c (pin Λ V U)) ∂(Measure.pi fun _ : Site l × Axis => haar) := by
  unfold cornerZ pinnedLaw
  exact integral_map (measurable_pin Λ V).aemeasurable
    (Real.continuous_exp.comp (continuous_const.mul (continuous_cornerEnergy c))).aestronglyMeasurable

lemma pin_biTwist (γ δ : Site l × Axis → g.image) (V U : Configuration g l) :
    pin Λ (biTwist γ δ V) (biTwist γ δ U) = biTwist γ δ (pin Λ V U) := by
  funext e
  unfold pin biTwist
  by_cases he : e ∈ Λ <;> simp [he]

/-- **The exact identity.** For a measure on the group invariant on both sides: the partition function of a
pinned cell with the pins twisted by `(γ, δ)` and corner twists `c` is that with the original pins and the corner
twists moved by `(γ, δ)`. The counterpart of their `Z_gauge`, for every element of the group. -/
theorem cornerZ_biTwist (β : ℝ) (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsMulLeftInvariant] [haar.IsMulRightInvariant] (γ δ : Site l × Axis → g.image)
    (V : Configuration g l) (c : Site l × Directions → Corners g) :
    cornerZ β (pinnedLaw Λ haar (biTwist γ δ V)) c
      = cornerZ β (pinnedLaw Λ haar V) (fun p => (c p).move γ δ p.1 p.2.val.1 p.2.val.2) := by
  rw [cornerZ_pinned, cornerZ_pinned]
  have hT := measurePreserving_biTwist (l := l) haar γ δ
  have hmeas : Measurable fun W : Configuration g l =>
      Real.exp (-β * cornerEnergy c (pin Λ (biTwist γ δ V) W)) :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_cornerEnergy c))).measurable.comp
      (measurable_pin Λ _)
  have hmap := integral_map (μ := Measure.pi fun _ : Site l × Axis => haar) hT.measurable.aemeasurable
    hmeas.aestronglyMeasurable
  rw [hT.map_eq] at hmap
  rw [hmap]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  show Real.exp (-β * cornerEnergy c (pin Λ (biTwist γ δ V) (biTwist γ δ U)))
    = Real.exp (-β * cornerEnergy (fun p => (c p).move γ δ p.1 p.2.val.1 p.2.val.2) (pin Λ V U))
  rw [pin_biTwist, cornerEnergy_biTwist]

/-- A twist of the free links does not move the pins. -/
lemma pinnedLaw_biTwist (haar : Measure g.image) {γ δ : Site l × Axis → g.image}
    (hγ : ∀ e, e ∉ Λ → γ e = 1) (hδ : ∀ e, e ∉ Λ → δ e = 1) (V : Configuration g l) :
    pinnedLaw Λ haar (biTwist γ δ V) = pinnedLaw Λ haar V := by
  have hpin : pin Λ (biTwist γ δ V) = pin Λ V := by
    funext U e
    unfold pin biTwist
    by_cases he : e ∈ Λ
    · simp [he]
    · simp [he, hγ e he, hδ e he]
  unfold pinnedLaw
  rw [hpin]

/-- **A twist of the free links moves the corner twists and changes no partition function.** The counterpart of
their `Z_gauge_of_fixes_pins`. -/
theorem cornerZ_free (β : ℝ) (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsMulLeftInvariant] [haar.IsMulRightInvariant] {γ δ : Site l × Axis → g.image}
    (hγ : ∀ e, e ∉ Λ → γ e = 1) (hδ : ∀ e, e ∉ Λ → δ e = 1) (V : Configuration g l)
    (c : Site l × Directions → Corners g) :
    cornerZ β (pinnedLaw Λ haar V) (fun p => (c p).move γ δ p.1 p.2.val.1 p.2.val.2)
      = cornerZ β (pinnedLaw Λ haar V) c := by
  rw [← cornerZ_biTwist, pinnedLaw_biTwist Λ haar hγ hδ]

/-- **An exact twist costs nothing**: the corner twist moved from the trivial one by a twist of the free links
has the partition function of no twist, for every element of the group. -/
theorem cornerZ_exact (β : ℝ) (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsMulLeftInvariant] [haar.IsMulRightInvariant] {γ δ : Site l × Axis → g.image}
    (hγ : ∀ e, e ∉ Λ → γ e = 1) (hδ : ∀ e, e ∉ Λ → δ e = 1) (V : Configuration g l) :
    cornerZ β (pinnedLaw Λ haar V)
        (fun p => (Corners.one : Corners g).move γ δ p.1 p.2.val.1 p.2.val.2)
      = cellZ β (pinnedLaw Λ haar V) (fun _ => (1 : g.image)) := by
  rw [cornerZ_free Λ β haar hγ hδ V (fun _ => Corners.one)]
  exact cornerZ_base β _ (fun _ => (1 : g.image))

/-- **The partition function of a twist of the plaquettes is that of any of its moves by twists of free
links.** For a central twist of the links this is `PinnedStiffness.cellZ_pinned_coboundary`. -/
theorem cellZ_eq_cornerZ_moved (β : ℝ) (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsMulLeftInvariant] [haar.IsMulRightInvariant] {γ δ : Site l × Axis → g.image}
    (hγ : ∀ e, e ∉ Λ → γ e = 1) (hδ : ∀ e, e ∉ Λ → δ e = 1) (V : Configuration g l)
    (τ : Site l × Directions → g.image) :
    cellZ β (pinnedLaw Λ haar V) τ
      = cornerZ β (pinnedLaw Λ haar V)
          (fun p => (Corners.base (τ p)).move γ δ p.1 p.2.val.1 p.2.val.2) := by
  rw [cornerZ_free Λ β haar hγ hδ V (fun p => Corners.base (τ p)), cornerZ_base]

end pinned

end CornerTwist

end YangMills
