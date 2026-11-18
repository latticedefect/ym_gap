import YMGap.VortexChain

/-!
# Kanazawa's Theorem 2 (the Tomboulis–Yaffe inequality), assembled around the chain (2026-11-18)

Tom, 2026-11-18: "Assemble Theorem 2". Kanazawa (arXiv:0808.3442), Theorem 2, (27):
`|⟨W(C)⟩| ≤ 2 (1 − ⟨F^{[0]}[V]⟩)^{A_C/(L_μ L_ν)}`. Here it is assembled on the public lattice (time reflection
positivity, their walks and symmetries), for rectangles in a plane (`i`, time), with one open input: the closing at the
filled plane for the deficit `1 − F^{[0]}`. For an abelian gauge group that input is proved, so the inequality holds
outright.

## The proof, and where it differs from Kanazawa's

1. **The split** (29): `W = (1 − F⁰[V]) W + F⁰[V] W`, with `V` the vortex at the corner of the rectangle (inside it).
2. **The first term** by the chain with the deficit carried through: `deficit_doubling_step` (the merge for `1 − F⁰`
   follows from the one for `F⁰`, `integral_deficit_mul_deficit`), `deficit_time_step`, `deficitLoop_symm`,
   `deficit_time_iter`, `deficit_space_iter`, **`deficit_chessboard_rpow`**:
   `|⟨(1 − F⁰[V]) W(R × T)⟩| ≤ |⟨(1 − F⁰[V″]) W(n × n)⟩|^{RT/n²}`. Then the closing, `DeficitClosing` (open).
3. **The second term**: moving `V` across the bottom leg of the rectangle to `V′`, just below the reflection plane, shifts
   the flux by one (**`integral_electric_move`**, Kanazawa's (31)–(33), with `ω = χ(1)`):
   `⟨F⁰[V] W⟩ = ⟨F^{[−1]}[V′] W⟩`.
4. **The unlinked vortex, by one Schwarz step.** Kanazawa: "`⟨F^{[±N(R)]}[V′] W(C)⟩ ≤ ⟨F^{[±N(R)]}[V′]⟩^{A_C/L_μL_ν}` can
   be shown in a similar way". It cannot, in the form of the chain: a vortex that does not link the loop cannot stay in
   the reflected half through the last doubling in each direction (it must stay inside the rectangle in one direction
   and outside it in the other, and the last doubling in the second direction moves it out of the half). Here instead
   `V′` is placed in the other half from the loop, and one Schwarz inequality with the vortex on the reflected side
   (**`doubling_step_sep`**, from `ReflectionSchwarz.schwarz_sum_wilsonLaw` with `B ≠ 1`) separates it:
   `|⟨F^{[−1]}[V′] W(R × T)⟩|² ≤ Re⟨W(R × 2T)⟩ · ⟨F^{[−1]}[V]⟩ ≤ ⟨F^{[−1]}⟩ ≤ 1 − ⟨F⁰⟩`
   (`re_electric_le_deficit`, from `sum_electricObs` and the positivity `re_integral_electric_nonneg`). Since `T ≤ L`,
   `RT/n² ≤ 1/2` and `(1 − ⟨F⁰⟩)^{1/2} ≤ (1 − ⟨F⁰⟩)^{RT/n²}`. No chain is needed for this term.
5. **`kanazawa_theorem2`**: (27) for `n = 2L = 2^p R = 2^{q'} T`, `q' ≥ 1`, given `DeficitClosing`.
6. **`deficitClosing_of_comm`**, **`kanazawa_theorem2_comm`**: for an abelian gauge group the filled-plane loop is
   `(1/d) tr(Q P Q⁻¹ P⁻¹) = 1` (`WilsonDoubling.rect_filled`) and the closing is an equality; the Tomboulis–Yaffe
   inequality holds with no open input.

## What is not here

* `DeficitClosing` for a nonabelian group: `|⟨(1 − F⁰[V]) (1/d) tr(Q P Q⁻¹ P⁻¹)⟩| ≤ 1 − ⟨F⁰[V]⟩`. Kanazawa ((40)) says the
  rectangle "finally vanishes away"; that is true when the commutator is `1`, which is the abelian case. **It is false
  in general** (the attack of 2026-11-18): for `Q8 ⊂ SU(2)` on the 4D torus of side `2` the left side tends to `1.3`
  times the right as `β → ∞` (flat configurations against twist eaters, `r = 96/736`), and in 2D it is `4` times the
  right at every `β` (exact). Both models have every property the chain uses (reflection positivity, the merge, the
  moves), so no argument from those properties alone proves the closing; for `SU(N)` it is a dynamical question.
  `DeficitClosingWith C` and **`kanazawa_theorem2_with`** take a constant: a closing `≤ C (1 − ⟨F⁰⟩)` gives
  `|⟨W⟩| ≤ (C^{RT/n²} + 1)(1 − ⟨F⁰⟩)^{RT/n²}`, still an area law when `C` does not grow with the torus.
* The filled plane itself (`p = q' = 0`), and `q' = 0 < p` (by the symmetry of the bare loop, `loopValue_symm`, it is
  the case `q' ≥ 1` with the legs exchanged; not stated).
* The link to `TomboulisYaffe.TYInequality`, whose `vortexDeficit` is the same quantity on their lattice
  (`LatticeBridge.twistedPartition_sheet_eq_twTrace`); not joined.
* `WordLossContraction`: this is confinement (an area law from the vortex free energy), not the mass gap.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.KanazawaTheorem2

open MeasureTheory YangMills.FluxSectors YangMills.VortexMerge YangMills.WilsonDoubling YangMills.VortexChain
open scoped BigOperators ComplexConjugate

variable {g : GaugeGroup} {l : ℕ+}

/-! ## The deficit `1 − F^{[0]}` -/

/-- **The vortex deficit** `1 − F^{[0]}[n]`, the insertion of the first term of Kanazawa's (29). -/
def deficitObs (β : ℝ) (ω : ℂ) (q : ℕ) [NeZero q] (n : Site l × Directions → ℤ) (U : Configuration g l) : ℂ :=
  1 - electricObs β ω q n 0 U

lemma continuous_deficitObs (β : ℝ) (ω : ℂ) (q : ℕ) [NeZero q] (n : Site l × Directions → ℤ) :
    Continuous (deficitObs (g := g) (l := l) β ω q n) :=
  continuous_const.sub (continuous_electricObs β ω q n 0)

lemma norm_deficitObs_le {ω : ℂ} (hω : ‖ω‖ = 1) (β : ℝ) (q : ℕ) [NeZero q] (n : Site l × Directions → ℤ)
    (U : Configuration g l) : ‖deficitObs β ω q n U‖ ≤ 1 + vortexBound l β := by
  unfold deficitObs
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one]
  linarith [norm_electricObs_le hω β q n 0 U]

lemma halfLocal_deficitObs {L : ℕ} (hL : l.val = 2 * L) (β : ℝ) (ω : ℂ) (q : ℕ) [NeZero q]
    (n : Site l × Directions → ℤ)
    (hn : ∀ p, n p ≠ 0 → IsPosLink L (plaqLink p) ∨ IsFixedLink L (plaqLink p)) :
    HalfLocal L (deficitObs (g := g) β ω q n) := fun U V h => by
  unfold deficitObs
  rw [halfLocal_electricObs hL β ω q n hn 0 U V h]

lemma conj_deficitObs_reflect {ω : ℂ} (hω : ‖ω‖ = 1) (hω0 : ω ≠ 0) {q : ℕ} [NeZero q] (hωq : ω ^ q = 1)
    (β : ℝ) {i : Axis} (hi : i ≠ timeAxis) (s₁ c : ZMod l.val) (U : Configuration g l) :
    conj (deficitObs β ω q (sheet i s₁ c) (reflectConfig U)) = deficitObs β ω q (sheet i s₁ (-c - 1)) U := by
  unfold deficitObs
  rw [map_sub, map_one, conj_electricObs_reflect hω hω0 hωq β hi s₁ c 0 U]

lemma deficitObs_shiftConfig (β : ℝ) (ω : ℂ) (q : ℕ) [NeZero q] (n : Site l × Directions → ℤ) (b : Site l)
    (U : Configuration g l) :
    deficitObs β ω q n (shiftConfig b U) = deficitObs β ω q (shiftTwist b n) U := by
  unfold deficitObs
  rw [electricObs_shiftConfig]

lemma deficitObs_pull_sheet {ω : ℂ} (hω : ‖ω‖ = 1) (hω0 : ω ≠ 0) {q : ℕ} [NeZero q] (hωq : ω ^ q = 1)
    (β : ℝ) (i : Axis) (b a : ZMod l.val) (U : YM.Wilson.Config g.core l) :
    deficitObs β ω q (sheet i b a)
        (YM.Lattice.pull (K := g.core.El) (perm (Equiv.swap i timeAxis)) (0 : Site l) U)
      = deficitObs β ω q (sheet i a b) U := by
  unfold deficitObs
  rw [electricObs_pull_sheet hω hω0 hωq β i, neg_zero]

lemma conj_deficitObs (β : ℝ) (ω : ℂ) (q : ℕ) [NeZero q] (n : Site l × Directions → ℤ) (U : Configuration g l) :
    conj (deficitObs β ω q n U) = deficitObs β ω q n U := by
  unfold deficitObs
  rw [map_sub, map_one, conj_electricObs, neg_zero]

lemma integrable_electric_mul (haar : Measure g.image) [IsProbabilityMeasure haar] (β : ℝ) {ω : ℂ}
    (hω : ‖ω‖ = 1) (q : ℕ) [NeZero q] (n : Site l × Directions → ℤ) (m : ZMod q) {X : Configuration g l → ℂ}
    (hX : Measurable X) {C : ℝ} (hXC : ∀ U, ‖X U‖ ≤ C) :
    Integrable (fun U => electricObs β ω q n m U * X U) (wilsonLaw g l β haar) :=
  integrable_of_bound haar β ((continuous_electricObs β ω q n m).measurable.mul hX) (C := vortexBound l β * |C|)
    fun U => by
      rw [norm_mul]
      exact mul_le_mul (norm_electricObs_le hω β q n m U) ((hXC U).trans (le_abs_self C)) (norm_nonneg _)
        (Real.exp_pos _).le

/-- Moving the deficit past an observable the change of variables leaves alone. -/
theorem integral_deficit_coboundary (β : ℝ) (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsMulLeftInvariant] {z : g.image} {ω : ℂ} (hz : IsScalar z ω) (q : ℕ) [NeZero q]
    (n : Site l × Directions → ℤ) (μ : Site l × Axis → ℤ) (X : Configuration g l → ℂ) (hX : Measurable X)
    {C : ℝ} (hXC : ∀ U, ‖X U‖ ≤ C) (hinv : ∀ (j : ℤ) (U : Configuration g l), X (linkTwist z (j • μ) U) = X U) :
    ∫ U, deficitObs β ω q (n + plaqCoboundary μ) U * X U ∂wilsonLaw g l β haar
      = ∫ U, deficitObs β ω q n U * X U ∂wilsonLaw g l β haar := by
  have hω := hz.norm_eq_one
  have hX1 : Integrable X (wilsonLaw g l β haar) := integrable_of_bound haar β hX hXC
  simp only [deficitObs, sub_mul, one_mul]
  rw [integral_sub hX1 (integrable_electric_mul haar β hω q _ 0 hX hXC),
    integral_sub hX1 (integrable_electric_mul haar β hω q _ 0 hX hXC),
    integral_electric_coboundary β haar hz q n μ X hX hXC hinv 0]

/-- **The merge for the deficit**: `E[(1 − F⁰[n]) (1 − F⁰[n + δμ]) X] = E[(1 − F⁰[n]) X]`. -/
theorem integral_deficit_mul_deficit (β : ℝ) (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsMulLeftInvariant] {z : g.image} {ω : ℂ} (hz : IsScalar z ω) {q : ℕ} [NeZero q] (hωq : ω ^ q = 1)
    (n : Site l × Directions → ℤ) (μ : Site l × Axis → ℤ) (hdisj : ∀ p, n p = 0 ∨ (n + plaqCoboundary μ) p = 0)
    (X : Configuration g l → ℂ) (hX : Measurable X) {C : ℝ} (hXC : ∀ U, ‖X U‖ ≤ C)
    (hinv : ∀ (j : ℤ) (U : Configuration g l), X (linkTwist z (j • μ) U) = X U) :
    ∫ U, deficitObs β ω q n U * deficitObs β ω q (n + plaqCoboundary μ) U * X U ∂wilsonLaw g l β haar
      = ∫ U, deficitObs β ω q n U * X U ∂wilsonLaw g l β haar := by
  have hω := hz.norm_eq_one
  set n' := n + plaqCoboundary μ with hn'
  have hX1 : Integrable X (wilsonLaw g l β haar) := integrable_of_bound haar β hX hXC
  have hF := integrable_electric_mul haar β hω q n 0 hX hXC
  have hF' := integrable_electric_mul haar β hω q n' 0 hX hXC
  have hFF : Integrable (fun U => electricObs β ω q n 0 U * electricObs β ω q n' 0 U * X U)
      (wilsonLaw g l β haar) := by
    have h := integrable_electric_mul haar β hω q n 0
      (X := fun U => electricObs β ω q n' 0 U * X U) ((continuous_electricObs β ω q n' 0).measurable.mul hX)
      (C := vortexBound l β * |C|) fun U => by
        rw [norm_mul]
        exact mul_le_mul (norm_electricObs_le hω β q n' 0 U) ((hXC U).trans (le_abs_self C)) (norm_nonneg _)
          (Real.exp_pos _).le
    simpa only [mul_assoc] using h
  have hmerge := integral_electric_mul_electric β haar hz hωq n μ hdisj X hX hXC hinv 0 0
  rw [if_pos rfl] at hmerge
  have hcob := integral_electric_coboundary β haar hz q n μ X hX hXC hinv 0
  have e : ∀ U, deficitObs β ω q n U * deficitObs β ω q n' U * X U
      = X U - electricObs β ω q n 0 U * X U - electricObs β ω q n' 0 U * X U
        + electricObs β ω q n 0 U * electricObs β ω q n' 0 U * X U := fun U => by
    unfold deficitObs
    ring
  have i1 : Integrable (fun U => X U - electricObs β ω q n 0 U * X U) (wilsonLaw g l β haar) := hX1.sub hF
  have i2 : Integrable (fun U => X U - electricObs β ω q n 0 U * X U - electricObs β ω q n' 0 U * X U)
      (wilsonLaw g l β haar) := i1.sub hF'
  rw [integral_congr_ae (ae_of_all _ e), integral_add i2 hFF, integral_sub i1 hF', integral_sub hX1 hF, hmerge,
    hcob]
  simp only [deficitObs, sub_mul, one_mul]
  rw [integral_sub hX1 hF]
  ring

/-! ## The deficit carried through the doubling and the chain -/

/-- **The doubling step with the deficit carried through**: `|E[(1 − F⁰[V]) W(R × T)]|² ≤ Re E[(1 − F⁰[V]) W(R × 2T)]`
for the vortex at a time `a < T ≤ L`. -/
theorem deficit_doubling_step {L : ℕ} (hL : l.val = 2 * L) (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsInvInvariant] [haar.IsMulLeftInvariant] (β : ℝ) {z : g.image} {ω : ℂ} (hz : IsScalar z ω)
    {q : ℕ} [NeZero q] (hωq : ω ^ q = 1) {i : Axis} (hi : i ≠ timeAxis) {x : Site l} (hx : x timeAxis = 0)
    (R T a : ℕ) (haT : a < T) (hT : T ≤ L) (s₁ : ZMod l.val) :
    ‖∫ U, deficitObs β ω q (sheet i s₁ (a : ZMod l.val)) U * rect U x i timeAxis R T
        ∂wilsonLaw g l β haar‖ ^ 2
      ≤ (∫ U, deficitObs β ω q (sheet i s₁ (a : ZMod l.val)) U
          * rect U (x - T • YM.Lattice.step timeAxis) i timeAxis R (2 * T) ∂wilsonLaw g l β haar).re := by
  have hω := hz.norm_eq_one
  have hω0 := hz.ne_zero
  have haL : a < L := lt_of_lt_of_le haT hT
  set V := sheet (l := l) i s₁ (a : ZMod l.val) with hV
  set V' := sheet (l := l) i s₁ (-(a : ZMod l.val) - 1) with hV'
  set μ := slabs (l := l) i s₁ (-(a : ZMod l.val) - 1) (2 * a + 1) with hμ
  have hmove : V = V' + plaqCoboundary μ := by
    rw [hV, hV', hμ, ← sheet_move hi]
    congr 1
    push_cast
    ring
  have hS := doubling_step hL haar β hi hx R T hT (deficitObs β ω q V)
    (halfLocal_deficitObs hL β ω q V (sheet_half hL i s₁ haL)) (continuous_deficitObs β ω q V).measurable
    (1 + vortexBound l β) (norm_deficitObs_le hω β q V)
  have hconj : ∀ U : Configuration g l,
      conj (deficitObs β ω q V (reflectConfig U)) = deficitObs β ω q V' U := fun U =>
    conj_deficitObs_reflect hω hω0 hωq β hi s₁ (a : ZMod l.val) U
  simp_rw [hconj] at hS
  have hXm : Measurable fun U : Configuration g l =>
      rect U (x - T • YM.Lattice.step timeAxis) i timeAxis R (2 * T) := (continuous_rect _ _ _ _ _).measurable
  have hinv : ∀ (j : ℤ) (U : Configuration g l),
      rect (linkTwist z (j • μ) U) (x - T • YM.Lattice.step timeAxis) i timeAxis R (2 * T)
        = rect U (x - T • YM.Lattice.step timeAxis) i timeAxis R (2 * T) := fun j U =>
    rect_linkTwist z (j • μ) U _ _ _ _ _ fun e he => by
      rw [Pi.smul_apply, hμ, doubled_avoids_slabs hL hi hx R T a haT hT s₁ e he, smul_zero]
  have hdisj : ∀ p, V' p = 0 ∨ (V' + plaqCoboundary μ) p = 0 := by
    rw [← hmove]
    intro p
    refine sheet_disjoint ?_ p
    intro h
    apply zmod_ne_zero_of_lt (l := l) (u := 2 * (a : ℤ) + 1) (by omega) (by omega)
    push_cast
    linear_combination -h
  have hmerge := integral_deficit_mul_deficit β haar hz hωq V' μ hdisj
    (fun U => rect U (x - T • YM.Lattice.step timeAxis) i timeAxis R (2 * T)) hXm
    (fun U => norm_rect_le_one U _ _ _ _ _) hinv
  rw [← hmove] at hmerge
  have hback := integral_deficit_coboundary β haar hz q V' μ
    (fun U => rect U (x - T • YM.Lattice.step timeAxis) i timeAxis R (2 * T)) hXm
    (fun U => norm_rect_le_one U _ _ _ _ _) hinv
  rw [← hmove] at hback
  have hcomm : ∫ U, deficitObs β ω q V U * deficitObs β ω q V' U
        * rect U (x - T • YM.Lattice.step timeAxis) i timeAxis R (2 * T) ∂wilsonLaw g l β haar
      = ∫ U, deficitObs β ω q V' U * deficitObs β ω q V U
        * rect U (x - T • YM.Lattice.step timeAxis) i timeAxis R (2 * T) ∂wilsonLaw g l β haar := by
    congr 1
    funext U
    ring
  calc _ ≤ _ := hS
    _ = _ := by rw [hcomm, hmerge, ← hback]

/-- The size of the expectation of the deficit times the rectangle, corner at the origin, vortex at (`b`, `a`). -/
def deficitLoop (l : ℕ+) (haar : Measure g.image) (β : ℝ) (ω : ℂ) (q : ℕ) [NeZero q] (i : Axis)
    (R T : ℕ) (b a : ZMod l.val) : ℝ :=
  ‖∫ U, deficitObs β ω q (sheet i b a) U * rect U 0 i timeAxis R T ∂wilsonLaw g l β haar‖

lemma deficitLoop_nonneg (l : ℕ+) (haar : Measure g.image) (β : ℝ) (ω : ℂ) (q : ℕ) [NeZero q] (i : Axis)
    (R T : ℕ) (b a : ZMod l.val) : 0 ≤ deficitLoop l haar β ω q i R T b a := norm_nonneg _

theorem deficit_time_step {L : ℕ} (hL : l.val = 2 * L) (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsInvInvariant] [haar.IsMulLeftInvariant] (β : ℝ) {z : g.image} {ω : ℂ} (hz : IsScalar z ω)
    {q : ℕ} [NeZero q] (hωq : ω ^ q = 1) {i : Axis} (hi : i ≠ timeAxis) (R T a : ℕ) (haT : a < T) (hT : T ≤ L)
    (b : ZMod l.val) :
    deficitLoop l haar β ω q i R T b (a : ZMod l.val) ^ 2
      ≤ deficitLoop l haar β ω q i R (2 * T) b ((a + T : ℕ) : ZMod l.val) := by
  have h := deficit_doubling_step hL haar β hz hωq hi (x := 0) rfl R T a haT hT b
  have htr := integral_wilsonLaw_shiftConfig β haar (0 - T • YM.Lattice.step timeAxis)
    (fun U => deficitObs β ω q (sheet i b ((a + T : ℕ) : ZMod l.val)) U * rect U 0 i timeAxis R (2 * T))
    ((continuous_deficitObs β ω q _).mul (continuous_rect _ _ _ _ _)).measurable
  simp only [deficitObs_shiftConfig, shiftTwist_sheet, rect_shiftConfig, zero_add] at htr
  have e1 : b + (0 - T • YM.Lattice.step timeAxis : Site l) i = b := by simp [hi]
  have e2 : ((a + T : ℕ) : ZMod l.val) + (0 - T • YM.Lattice.step timeAxis : Site l) timeAxis
      = (a : ZMod l.val) := by
    simp
  rw [e1, e2] at htr
  unfold deficitLoop
  calc _ ≤ _ := h
    _ ≤ _ := Complex.re_le_norm _
    _ = _ := by rw [htr]

theorem deficitLoop_symm (β : ℝ) {z : g.image} {ω : ℂ} (hz : IsScalar z ω) {q : ℕ} [NeZero q]
    (hωq : ω ^ q = 1) (i : Axis) (R T : ℕ) (b a : ZMod l.val) :
    deficitLoop l (coreHaar g) β ω q i R T b a = deficitLoop l (coreHaar g) β ω q i T R a b := by
  have hω := hz.norm_eq_one
  have hω0 := hz.ne_zero
  unfold deficitLoop
  have hF := YM.Wilson.moment_pull (G := g.core) (n := l) β (perm (Equiv.swap i timeAxis)) 0
    (fun U : YM.Wilson.Config g.core l => deficitObs β ω q (sheet i b a) U * rect U 0 i timeAxis R T)
    (YM.Wilson.continuous_integrable β ((continuous_deficitObs β ω q _).mul (continuous_rect _ _ _ _ _)))
  unfold YM.Wilson.moment at hF
  have hpt : ∀ U : YM.Wilson.Config g.core l,
      ((fun U : YM.Wilson.Config g.core l => deficitObs β ω q (sheet i b a) U * rect U 0 i timeAxis R T)
        ∘ YM.Lattice.pull (K := g.core.El) (perm (Equiv.swap i timeAxis)) (0 : Site l)) U
      = deficitObs β ω q (sheet i a b) U * conj (rect U 0 i timeAxis T R) := fun U => by
    simp only [Function.comp_apply]
    rw [deficitObs_pull_sheet hω hω0 hωq β i, rect_pull, YM.Signed.act_zero, Equiv.swap_apply_left,
      Equiv.swap_apply_right, rect_reverse]
  have hmain : ∫ U, deficitObs β ω q (sheet i b a) U * rect U 0 i timeAxis R T ∂wilsonLaw g l β (coreHaar g)
      = ∫ U, deficitObs β ω q (sheet i a b) U * conj (rect U 0 i timeAxis T R) ∂wilsonLaw g l β (coreHaar g) := by
    rw [law_coreHaar]
    exact hF.symm.trans (integral_congr_ae (ae_of_all _ hpt))
  have hpt2 : ∀ U : Configuration g l, deficitObs β ω q (sheet i a b) U * conj (rect U 0 i timeAxis T R)
      = conj (deficitObs β ω q (sheet i a b) U * rect U 0 i timeAxis T R) := fun U => by
    rw [map_mul, conj_deficitObs]
  rw [hmain, integral_congr_ae (ae_of_all _ hpt2), integral_conj, RCLike.norm_conj]

theorem deficit_time_iter {L : ℕ} (hL : l.val = 2 * L) (β : ℝ) {z : g.image} {ω : ℂ} (hz : IsScalar z ω)
    {q : ℕ} [NeZero q] (hωq : ω ^ q = 1) {i : Axis} (hi : i ≠ timeAxis) (R T a : ℕ) (haT : a < T)
    (b : ZMod l.val) :
    ∀ k : ℕ, 2 ^ k * T ≤ l.val →
      deficitLoop l (coreHaar g) β ω q i R T b (a : ZMod l.val) ^ (2 ^ k)
        ≤ deficitLoop l (coreHaar g) β ω q i R (2 ^ k * T) b ((a + (2 ^ k * T - T) : ℕ) : ZMod l.val)
  | 0, _ => by simp
  | k + 1, hk => by
    obtain ⟨hL', hk'⟩ := two_pow_le hL hk
    have ih := deficit_time_iter hL β hz hωq hi R T a haT b k hk'
    have hTM : T ≤ 2 ^ k * T := Nat.le_mul_of_pos_left T (by positivity)
    have hM2 : 2 ^ (k + 1) * T = 2 * (2 ^ k * T) := by rw [pow_succ]; ring
    have hlt : a + (2 ^ k * T - T) < 2 ^ k * T := by
      generalize 2 ^ k * T = M at hTM ⊢
      omega
    have hstep := deficit_time_step hL (coreHaar g) β hz hωq hi R (2 ^ k * T) _ hlt hL' b
    have harg : a + (2 ^ k * T - T) + 2 ^ k * T = a + (2 ^ (k + 1) * T - T) := by
      rw [hM2]
      generalize 2 ^ k * T = M at hTM ⊢
      omega
    rw [harg, ← hM2] at hstep
    calc deficitLoop l (coreHaar g) β ω q i R T b (a : ZMod l.val) ^ (2 ^ (k + 1))
        = (deficitLoop l (coreHaar g) β ω q i R T b (a : ZMod l.val) ^ (2 ^ k)) ^ 2 := by
          rw [← pow_mul, pow_succ]
      _ ≤ deficitLoop l (coreHaar g) β ω q i R (2 ^ k * T) b ((a + (2 ^ k * T - T) : ℕ) : ZMod l.val) ^ 2 :=
          pow_le_pow_left₀ (pow_nonneg (deficitLoop_nonneg _ _ _ _ _ _ _ _ _ _) _) ih 2
      _ ≤ _ := hstep

theorem deficit_space_iter {L : ℕ} (hL : l.val = 2 * L) (β : ℝ) {z : g.image} {ω : ℂ} (hz : IsScalar z ω)
    {q : ℕ} [NeZero q] (hωq : ω ^ q = 1) {i : Axis} (hi : i ≠ timeAxis) (R T b : ℕ) (hbR : b < R)
    (a : ZMod l.val) (k : ℕ) (hk : 2 ^ k * R ≤ l.val) :
    deficitLoop l (coreHaar g) β ω q i R T (b : ZMod l.val) a ^ (2 ^ k)
      ≤ deficitLoop l (coreHaar g) β ω q i (2 ^ k * R) T ((b + (2 ^ k * R - R) : ℕ) : ZMod l.val) a := by
  rw [deficitLoop_symm β hz hωq i R T, deficitLoop_symm β hz hωq i (2 ^ k * R) T]
  exact deficit_time_iter hL β hz hωq hi T R b hbR a k hk

/-- **The chessboard with the deficit carried through**, as an area law:
`|⟨(1 − F⁰[V]) W(R × T)⟩| ≤ |⟨(1 − F⁰[V′]) W(n × n)⟩|^{RT/n²}`, for the vortex inside the rectangle. -/
theorem deficit_chessboard_rpow {L : ℕ} (hL : l.val = 2 * L) (β : ℝ) {z : g.image} {ω : ℂ} (hz : IsScalar z ω)
    {q : ℕ} [NeZero q] (hωq : ω ^ q = 1) {i : Axis} (hi : i ≠ timeAxis) (p q' R T a b : ℕ)
    (hR : 2 ^ p * R = l.val) (hT : 2 ^ q' * T = l.val) (haT : a < T) (hbR : b < R) :
    deficitLoop l (coreHaar g) β ω q i R T (b : ZMod l.val) (a : ZMod l.val)
      ≤ deficitLoop l (coreHaar g) β ω q i l.val l.val ((b + (l.val - R) : ℕ) : ZMod l.val)
          ((a + (l.val - T) : ℕ) : ZMod l.val) ^ ((R * T : ℝ) / ((l.val : ℝ) * l.val)) := by
  have h1 := deficit_time_iter hL β hz hωq hi R T a haT (b : ZMod l.val) q' hT.le
  rw [hT] at h1
  have h2 := deficit_space_iter hL β hz hωq hi R l.val b hbR ((a + (l.val - T) : ℕ) : ZMod l.val) p hR.le
  rw [hR] at h2
  have h : deficitLoop l (coreHaar g) β ω q i R T (b : ZMod l.val) (a : ZMod l.val) ^ (2 ^ (p + q'))
      ≤ deficitLoop l (coreHaar g) β ω q i l.val l.val ((b + (l.val - R) : ℕ) : ZMod l.val)
          ((a + (l.val - T) : ℕ) : ZMod l.val) :=
    calc deficitLoop l (coreHaar g) β ω q i R T (b : ZMod l.val) (a : ZMod l.val) ^ (2 ^ (p + q'))
        = (deficitLoop l (coreHaar g) β ω q i R T (b : ZMod l.val) (a : ZMod l.val) ^ (2 ^ q')) ^ (2 ^ p) := by
          rw [← pow_mul, pow_add, mul_comm]
      _ ≤ deficitLoop l (coreHaar g) β ω q i R l.val (b : ZMod l.val) ((a + (l.val - T) : ℕ) : ZMod l.val)
            ^ (2 ^ p) := pow_le_pow_left₀ (pow_nonneg (deficitLoop_nonneg _ _ _ _ _ _ _ _ _ _) _) h1 _
      _ ≤ _ := h2
  have hN0 : (2 ^ (p + q') : ℕ) ≠ 0 := by positivity
  have hprod : ((2 ^ (p + q') : ℕ) : ℝ) * (R * T) = (l.val : ℝ) * l.val := by
    have : (2 ^ p * R) * (2 ^ q' * T) = l.val * l.val := by rw [hR, hT]
    have h' : ((2 ^ p * R : ℕ) : ℝ) * ((2 ^ q' * T : ℕ) : ℝ) = (l.val : ℝ) * l.val := by exact_mod_cast this
    push_cast at h' ⊢
    rw [← h', pow_add]
    ring
  have hexp : (R * T : ℝ) / ((l.val : ℝ) * l.val) = (((2 ^ (p + q') : ℕ) : ℝ))⁻¹ := by
    rw [← hprod]
    have : (R : ℝ) * T ≠ 0 := by
      intro h0
      have hl0 : (0 : ℝ) < l.val := by exact_mod_cast l.pos
      rw [h0, mul_zero] at hprod
      nlinarith
    field_simp
    exact div_self this
  rw [hexp]
  calc _ = (deficitLoop l (coreHaar g) β ω q i R T (b : ZMod l.val) (a : ZMod l.val) ^ (2 ^ (p + q')))
        ^ (((2 ^ (p + q') : ℕ) : ℝ))⁻¹ :=
        (Real.pow_rpow_inv_natCast (deficitLoop_nonneg _ _ _ _ _ _ _ _ _ _) hN0).symm
    _ ≤ _ := Real.rpow_le_rpow (pow_nonneg (deficitLoop_nonneg _ _ _ _ _ _ _ _ _ _) _) h (by positivity)

/-! ## A vortex in the other half is separated from the loop by one Schwarz step -/

/-- **The doubling step with a second insertion on the reflected side**:
`|E[O · W(R × T) · conj (B ∘ θ)]|² ≤ Re E[O · conj (O ∘ θ) · W(R × 2T)] · Re E[B · conj (B ∘ θ)]`. -/
theorem doubling_step_sep {L : ℕ} (hL : l.val = 2 * L) (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsInvInvariant] (β : ℝ) {i : Axis} (hi : i ≠ timeAxis) {x : Site l}
    (hx : x timeAxis = 0) (R T : ℕ) (hT : T ≤ L) (O B : Configuration g l → ℂ) (hOl : HalfLocal L O)
    (hBl : HalfLocal L B) (hOm : Measurable O) (hBm : Measurable B) (C : ℝ) (hOC : ∀ U, ‖O U‖ ≤ C)
    (hBC : ∀ U, ‖B U‖ ≤ C) :
    ‖∫ U, O U * rect U x i timeAxis R T * conj (B (reflectConfig U)) ∂wilsonLaw g l β haar‖ ^ 2
      ≤ (∫ U, O U * conj (O (reflectConfig U))
          * rect U (x - T • YM.Lattice.step timeAxis) i timeAxis R (2 * T) ∂wilsonLaw g l β haar).re
        * (∫ U, B U * conj (B (reflectConfig U)) ∂wilsonLaw g l β haar).re := by
  haveI := isProbabilityMeasure_wilsonLaw (l := l) β haar
  have hd0 : (0 : ℝ) < (g.core.repDim : ℝ) := by exact_mod_cast g.core.dimPos
  have hdC : ((g.core.repDim : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hd0.ne'
  set y0 : Site l := x + R • YM.Lattice.step i with hy0
  have hC : 0 ≤ C := (norm_nonneg _).trans (hOC fun _ => 1)
  let c : Fin g.core.repDim × Fin g.core.repDim → Configuration g l → ℂ := fun p U =>
    g.core.mat (YM.Lattice.travel U x (List.replicate R (YM.Lattice.posDir i))) p.1 p.2 / (g.core.repDim : ℂ)
  let A : Fin g.core.repDim × Fin g.core.repDim → Configuration g l → ℂ := fun p U =>
    O U * g.core.mat (YM.Lattice.travel U y0 (restWalk i R T)) p.2 p.1
  have hcl : ∀ p, SharedLocal L (c p) := fun p U V h => by
    simp only [c]
    rw [YangMills.WilsonDoubling.travel_congr (K := g.core.El) (U := U) (V := V) x _
      fun e he => h e (bottom_fixed hi hx R e he)]
  have hAl : ∀ p, HalfLocal L (A p) := fun p U V h => by
    simp only [A]
    rw [hOl U V h, YangMills.WilsonDoubling.travel_congr (K := g.core.El) (U := U) (V := V) y0 _
      fun e he => h e (rest_half hL hi hx R T hT e he)]
  have hcm : ∀ p, Measurable (c p) := fun p =>
    ((continuous_entry _ x p.1 p.2).div_const _).measurable
  have hAm : ∀ p, Measurable (A p) := fun p => hOm.mul (continuous_entry _ y0 p.2 p.1).measurable
  have hK : ∀ U, ∑ p, ‖c p U‖ ^ 2 ≤ 1 / (g.core.repDim : ℝ) := fun U => by
    refine le_of_eq ?_
    simp only [c, norm_div, Complex.norm_natCast, div_pow]
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.sum_div]
    rw [sum_norm_sq]
    field_simp
  have hAC : ∀ p U, ‖A p U‖ ≤ C := fun p U => by
    simp only [A, norm_mul]
    calc ‖O U‖ * ‖g.core.mat (YM.Lattice.travel U y0 (restWalk i R T)) p.2 p.1‖ ≤ C * 1 :=
          mul_le_mul (hOC U) (norm_entry_le_one _ _ _ _) (norm_nonneg _) hC
      _ = C := mul_one _
  have hS := schwarz_sum_wilsonLaw hL haar β c A B hcl hAl hBl hcm hAm hBm (1 / (g.core.repDim : ℝ)) C hK hAC hBC
  have hLHS : ∀ U : Configuration g l, O U * rect U x i timeAxis R T = ∑ p, c p U * A p U := fun U => by
    have hhol : YM.Lattice.travel (K := g.core.El) U x (YangMills.TomboulisYaffe.rectWalk i timeAxis R T)
        = YM.Lattice.travel (K := g.core.El) U x (List.replicate R (YM.Lattice.posDir i))
          * YM.Lattice.travel (K := g.core.El) U y0 (restWalk i R T) := by
      rw [rectWalk_eq, YM.Lattice.travel_append, stop_replicate, YM.Lattice.Step.vec_pos]
    simp only [rect, YangMills.TomboulisYaffe.wilsonRect, c, A]
    rw [hhol, YM.Gauge.mat_mul, Matrix.trace, Fintype.sum_prod_type]
    simp only [Matrix.diag, Matrix.mul_apply]
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    ring
  have hint : ∀ p, Integrable (fun U => A p U * conj (A p (reflectConfig U))) (wilsonLaw g l β haar) :=
    fun p => Integrable.of_bound
      (((hAm p).mul (Complex.continuous_conj.measurable.comp
        ((hAm p).comp measurable_reflectConfig))).aestronglyMeasurable) (C * C)
      (ae_of_all _ fun U => by
        rw [norm_mul, RCLike.norm_conj]
        exact mul_le_mul (hAC p U) (hAC p _) (norm_nonneg _) hC)
  have hpt : ∀ U : Configuration g l,
      (((1 / (g.core.repDim : ℝ) : ℝ)) : ℂ) * ∑ p, A p U * conj (A p (reflectConfig U))
      = O U * conj (O (reflectConfig U)) * rect U (x - T • YM.Lattice.step timeAxis) i timeAxis R (2 * T) := by
    intro U
    have htr := trace_doubled (g := g) hi hx R T U
    simp only [rect, YangMills.TomboulisYaffe.wilsonRect, A]
    rw [← htr, Matrix.trace, Fintype.sum_prod_type]
    simp only [Matrix.diag, Matrix.mul_apply, Matrix.star_apply, Complex.star_def, map_mul]
    rw [Finset.sum_comm]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_div]
    simp_rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ => ?_
    push_cast
    field_simp
    ring
  have hRHS : 1 / (g.core.repDim : ℝ) * ∑ p, (∫ U, A p U * conj (A p (reflectConfig U)) ∂wilsonLaw g l β haar).re
      = (∫ U, O U * conj (O (reflectConfig U))
          * rect U (x - T • YM.Lattice.step timeAxis) i timeAxis R (2 * T) ∂wilsonLaw g l β haar).re := by
    rw [← Complex.re_sum, ← integral_finsetSum _ fun p _ => hint p, ← Complex.re_ofReal_mul,
      ← integral_const_mul]
    congr 1
    exact integral_congr_ae (ae_of_all _ hpt)
  rw [hRHS] at hS
  calc ‖∫ U, O U * rect U x i timeAxis R T * conj (B (reflectConfig U)) ∂wilsonLaw g l β haar‖ ^ 2
      = ‖∫ U, (∑ p, c p U * A p U) * conj (B (reflectConfig U)) ∂wilsonLaw g l β haar‖ ^ 2 := by
        congr 3
        funext U
        rw [hLHS U]
    _ ≤ _ := hS

/-! ## Moving the vortex across the bottom leg -/

lemma travel_cons_central {R K : Type*} [AddCommGroup R] [One R] [Group K] (U V : YM.Lattice.Links R K)
    (x : YM.Four R) (i : Axis) (w : YM.Lattice.Walk) (c : K) (h0 : V (x, i) = c * U (x, i))
    (hrest : YM.Lattice.travel V (x + (YM.Lattice.posDir i).vec) w
      = YM.Lattice.travel U (x + (YM.Lattice.posDir i).vec) w) :
    YM.Lattice.travel V x (YM.Lattice.posDir i :: w) = c * YM.Lattice.travel U x (YM.Lattice.posDir i :: w) := by
  simp only [YM.Lattice.travel, YM.Lattice.Step.pos_read, h0, hrest, mul_assoc]

lemma travel_linkTwist_bottom {z : g.image} (j : ℤ) (i : Axis) (U : Configuration g l)
    (R : ℕ) (hR1 : 1 ≤ R) (hRl : R ≤ l.val) :
    YM.Lattice.travel (K := g.core.El) (linkTwist z (j • slab i 0 0) U) 0 (List.replicate R (YM.Lattice.posDir i))
      = ((show g.core.El from z) ^ j)
        * YM.Lattice.travel (K := g.core.El) U 0 (List.replicate R (YM.Lattice.posDir i)) := by
  obtain ⟨R', rfl⟩ : ∃ R', R = R' + 1 := ⟨R - 1, by omega⟩
  rw [List.replicate_succ]
  refine travel_cons_central (K := g.core.El) U (linkTwist z (j • slab i 0 0) U) 0 i _ _ ?_ ?_
  · show z ^ ((j • slab i 0 0) ((0 : Site l), i)) * U (0, i) = z ^ j * U (0, i)
    simp [slab]
  · refine YangMills.WilsonDoubling.travel_congr _ _ fun e he => ?_
    obtain ⟨k, hk, rfl⟩ := mem_usedLinks_replicate he
    show z ^ ((j • slab i 0 0) _) * U _ = U _
    have hne : ((0 : Site l) + (YM.Lattice.posDir i).vec + k • (YM.Lattice.posDir i).vec : Site l) i ≠ 0 := by
      have hc : ((0 : Site l) + (YM.Lattice.posDir i).vec + k • (YM.Lattice.posDir i).vec : Site l) i
          = (((k + 1 : ℕ) : ℤ) : ZMod l.val) := by
        simp
        ring
      rw [hc]
      exact zmod_ne_zero_of_lt (by omega) (by omega)
    have hs : slab i 0 0 ((YM.Lattice.posDir i).used ((0 : Site l) + (YM.Lattice.posDir i).vec
        + k • (YM.Lattice.posDir i).vec)) = 0 := by
      rw [used_pos]
      unfold slab
      rw [if_neg]
      rintro ⟨-, h, -⟩
      exact hne h
    rw [Pi.smul_apply, hs, smul_zero, zpow_zero, one_mul]

/-- **The phase of the rectangle when the vortex crosses its bottom leg**: twisting the `i`-link at the corner by `z^j`
multiplies the rectangle by `ω^j`. -/
lemma rect_linkTwist_bottom {z : g.image} {ω : ℂ} (hz : IsScalar z ω) (j : ℤ) {i : Axis} (hi : i ≠ timeAxis)
    (U : Configuration g l) (R T : ℕ) (hR1 : 1 ≤ R) (hRl : R ≤ l.val) (hT0 : 0 < T) (hTl : T < l.val) :
    rect (linkTwist z (j • slab i 0 0) U) 0 i timeAxis R T = ω ^ j * rect U 0 i timeAxis R T := by
  have hrest : YM.Lattice.travel (K := g.core.El) (linkTwist z (j • slab i 0 0) U)
      ((0 : Site l) + R • YM.Lattice.step i) (restWalk i R T)
      = YM.Lattice.travel (K := g.core.El) U ((0 : Site l) + R • YM.Lattice.step i) (restWalk i R T) := by
    refine YangMills.WilsonDoubling.travel_congr _ _ fun e he => ?_
    show z ^ ((j • slab i 0 0) e) * U e = U e
    have hs : slab i 0 0 e = 0 := by
      simp only [restWalk, usedLinks_append, List.mem_append, YM.Lattice.stop_append, stop_replicate] at he
      unfold slab
      rw [if_neg]
      rintro ⟨h2, -, h3⟩
      rcases he with (he | he) | he
      · obtain ⟨k, -, rfl⟩ := mem_usedLinks_replicate he
        rw [used_pos] at h2
        exact hi h2.symm
      · obtain ⟨k, -, rfl⟩ := mem_usedLinks_replicate he
        rw [used_neg] at h3
        dsimp only at h3
        have hc : ((0 : Site l) + R • YM.Lattice.step i + T • (YM.Lattice.posDir timeAxis).vec
            + k • (YM.Lattice.negDir i).vec - YM.Lattice.step i : Site l) timeAxis = ((T : ℤ) : ZMod l.val) := by
          simp [Ne.symm hi]
        rw [hc] at h3
        exact zmod_ne_zero_of_lt (by omega) (by omega) h3
      · obtain ⟨k, -, rfl⟩ := mem_usedLinks_replicate he
        rw [used_neg] at h2
        exact hi h2.symm
    rw [Pi.smul_apply, hs, smul_zero, zpow_zero, one_mul]
  have hhol : ∀ V : Configuration g l, YM.Lattice.travel (K := g.core.El) V 0 (YangMills.TomboulisYaffe.rectWalk i timeAxis R T)
      = YM.Lattice.travel (K := g.core.El) V 0 (List.replicate R (YM.Lattice.posDir i))
        * YM.Lattice.travel (K := g.core.El) V ((0 : Site l) + R • YM.Lattice.step i) (restWalk i R T) := fun V => by
    rw [rectWalk_eq, YM.Lattice.travel_append, stop_replicate, YM.Lattice.Step.vec_pos]
  unfold rect YangMills.TomboulisYaffe.wilsonRect
  rw [hhol, hhol, travel_linkTwist_bottom j i U R hR1 hRl, hrest, mul_assoc, YM.Gauge.mat_mul]
  have hm : g.core.mat ((show g.core.El from z) ^ j)
      = (ω ^ j) • (1 : Matrix (Fin g.core.repDim) (Fin g.core.repDim) ℂ) := hz.zpow j
  rw [hm, Matrix.smul_mul, one_mul, Matrix.trace_smul, smul_eq_mul, mul_div_assoc]

/-- **Moving the vortex across the bottom leg shifts the electric flux by one**, when `ω = χ(1)`:
`E[F^{[m]}[V(0, −1)] · W(R × T)] = E[F^{[m+1]}[V(0, 0)] · W(R × T)]`. -/
theorem integral_electric_move (β : ℝ) (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsMulLeftInvariant] {z : g.image} {ω : ℂ} (hz : IsScalar z ω) {q : ℕ} [NeZero q]
    (hωχ : ω = chi q 1) {i : Axis} (hi : i ≠ timeAxis) (R T : ℕ) (hR1 : 1 ≤ R) (hRl : R ≤ l.val) (hT0 : 0 < T)
    (hTl : T < l.val) (m : ZMod q) :
    ∫ U, electricObs β ω q (sheet i 0 (-1)) m U * rect U 0 i timeAxis R T ∂wilsonLaw g l β haar
      = ∫ U, electricObs β ω q (sheet i 0 0) (m + 1) U * rect U 0 i timeAxis R T ∂wilsonLaw g l β haar := by
  have hω := hz.norm_eq_one
  have hXm : Measurable fun U : Configuration g l => rect U 0 i timeAxis R T := (continuous_rect _ _ _ _ _).measurable
  rw [integral_electric_mul β haar hω q _ _ hXm (fun U => norm_rect_le_one U _ _ _ _ _),
    integral_electric_mul β haar hω q _ _ hXm (fun U => norm_rect_le_one U _ _ _ _ _)]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have hs := sheet_succ (l := l) hi (0 : ZMod l.val) (-1)
  rw [neg_add_cancel] at hs
  have hmove : (k.val : ℤ) • sheet (l := l) i 0 0
      = (k.val : ℤ) • sheet i 0 (-1) + plaqCoboundary ((k.val : ℤ) • slab i 0 0) := by
    rw [plaqCoboundary_smul, ← smul_add, hs]
  have hcv := integral_vortexObs_coboundary β haar hz ((k.val : ℤ) • sheet (l := l) i 0 (-1))
    ((k.val : ℤ) • slab i 0 0) (fun U => rect U 0 i timeAxis R T) hXm
  rw [← hmove] at hcv
  simp only [rect_linkTwist_bottom hz _ hi _ R T hR1 hRl hT0 hTl] at hcv
  rw [← hcv]
  have hc : ∫ U, vortexObs β ω ((k.val : ℤ) • sheet i 0 0) U * (ω ^ (k.val : ℤ) * rect U 0 i timeAxis R T)
        ∂wilsonLaw g l β haar
      = ω ^ (k.val : ℤ) * ∫ U, vortexObs β ω ((k.val : ℤ) • sheet i 0 0) U * rect U 0 i timeAxis R T
        ∂wilsonLaw g l β haar := by
    rw [← integral_const_mul]
    congr 1
    funext U
    ring
  rw [hc, ← mul_assoc]
  congr 1
  rw [hωχ, zpow_natCast, ← AddChar.map_nsmul_eq_pow, nsmul_one, ZMod.natCast_zmod_val,
    ← AddChar.map_add_eq_mul]
  congr 1
  ring

/-! ## The fluxes add up to one, and each is nonnegative -/

lemma vortexObs_zero (β : ℝ) (ω : ℂ) (U : Configuration g l) : vortexObs β ω 0 U = 1 := by
  unfold vortexObs twistCost
  rw [twistedEnergy_zero, sub_self, mul_zero, Real.exp_zero, Complex.ofReal_one]

/-- **The electric fluxes add up to one**, pointwise (Kanazawa's (12)). -/
lemma sum_electricObs (β : ℝ) (ω : ℂ) (q : ℕ) [NeZero q] (n : Site l × Directions → ℤ) (U : Configuration g l) :
    ∑ m : ZMod q, electricObs β ω q n m U = 1 := by
  unfold electricObs
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [← Finset.sum_mul]
  have h : ∀ k : ZMod q, ∑ m : ZMod q, chi q (m * k) = if k = 0 then (q : ℂ) else 0 := fun k => by
    rw [← sum_chi_mul k]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mul_comm]
  simp_rw [h, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, ZMod.val_zero, Nat.cast_zero,
    zero_smul, vortexObs_zero]
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  field_simp

lemma reflected_im_zero {L : ℕ} (hL : l.val = 2 * L) (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsInvInvariant] (β : ℝ) (A : Configuration g l → ℂ) (hAl : HalfLocal L A) (hAm : Measurable A)
    (C : ℝ) (hAC : ∀ U, ‖A U‖ ≤ C) :
    (∫ U, A U * conj (A (reflectConfig U)) ∂wilsonLaw g l β haar).im = 0 := by
  obtain ⟨r, -, h⟩ := reflection_positive_wilsonLaw hL haar β (fun z => A (glueHalf (L := L) z))
    (hAm.comp measurable_glueHalf) C (fun z => hAC _)
  have e : ∀ U : Configuration g l, A U * conj (A (reflectConfig U))
      = A (glueHalf (L := L) (fun f => U f.1, fun p => U p.1))
        * conj (A (glueHalf (L := L) (fun f => U f.1, fun p => reflectConfig U p.1))) := fun U => by
    rw [hAl U _ fun e he => (glueHalf_restrict U e he).symm,
      hAl (reflectConfig U) _ fun e he => (glueHalf_restrict_reflect hL U e he).symm]
  simp_rw [e]
  rw [h, Complex.ofReal_im]

/-- The flux through a sheet in the positive half equals its reflected square:
`E[F^{[m]}[V]] = E[F^{[m]}[V] · conj (F^{[m]}[V] ∘ θ)]` (the merge with nothing inserted). -/
lemma integral_electric_eq_reflected {L : ℕ} (hL : l.val = 2 * L) (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsInvInvariant] [haar.IsMulLeftInvariant] (β : ℝ) {z : g.image} {ω : ℂ} (hz : IsScalar z ω)
    {q : ℕ} [NeZero q] (hωq : ω ^ q = 1) {i : Axis} (hi : i ≠ timeAxis) (s₁ : ZMod l.val) {a : ℕ} (haL : a < L)
    (m : ZMod q) :
    ∫ U, electricObs β ω q (sheet i s₁ (a : ZMod l.val)) m U ∂wilsonLaw g l β haar
      = ∫ U, electricObs β ω q (sheet i s₁ (a : ZMod l.val)) m U
          * conj (electricObs β ω q (sheet i s₁ (a : ZMod l.val)) m (reflectConfig U)) ∂wilsonLaw g l β haar := by
  have hω := hz.norm_eq_one
  have hω0 := hz.ne_zero
  set V := sheet (l := l) i s₁ (a : ZMod l.val) with hV
  set V' := sheet (l := l) i s₁ (-(a : ZMod l.val) - 1) with hV'
  set μ := slabs (l := l) i s₁ (-(a : ZMod l.val) - 1) (2 * a + 1) with hμ
  have hmove : V = V' + plaqCoboundary μ := by
    rw [hV, hV', hμ, ← sheet_move hi]
    congr 1
    push_cast
    ring
  have hdisj : ∀ p, V' p = 0 ∨ (V' + plaqCoboundary μ) p = 0 := by
    rw [← hmove]
    intro p
    refine sheet_disjoint ?_ p
    intro h
    apply zmod_ne_zero_of_lt (l := l) (u := 2 * (a : ℤ) + 1) (by omega) (by omega)
    push_cast
    linear_combination -h
  have h1 : ∀ U : Configuration g l, ‖(fun _ : Configuration g l => (1 : ℂ)) U‖ ≤ 1 := fun U => by simp
  have hmerge := integral_electric_mul_electric β haar hz hωq V' μ hdisj (fun _ => 1) measurable_const h1
    (fun _ _ => rfl) m m
  rw [if_pos rfl, ← hmove] at hmerge
  have hback := integral_electric_coboundary β haar hz q V' μ (fun _ => 1) measurable_const h1 (fun _ _ => rfl) m
  rw [← hmove] at hback
  simp only [mul_one] at hmerge hback
  have hconj : ∀ U : Configuration g l,
      conj (electricObs β ω q V m (reflectConfig U)) = electricObs β ω q V' m U := fun U =>
    conj_electricObs_reflect hω hω0 hωq β hi s₁ (a : ZMod l.val) m U
  simp_rw [hconj]
  rw [show (∫ U, electricObs β ω q V m U * electricObs β ω q V' m U ∂wilsonLaw g l β haar)
      = ∫ U, electricObs β ω q V' m U * electricObs β ω q V m U ∂wilsonLaw g l β haar by
    congr 1; funext U; ring, hmerge, hback]

lemma re_integral_electric_nonneg {L : ℕ} (hL : l.val = 2 * L) (haar : Measure g.image)
    [IsProbabilityMeasure haar] [haar.IsInvInvariant] [haar.IsMulLeftInvariant] (β : ℝ) {z : g.image} {ω : ℂ}
    (hz : IsScalar z ω) {q : ℕ} [NeZero q] (hωq : ω ^ q = 1) {i : Axis} (hi : i ≠ timeAxis) (s₁ : ZMod l.val)
    {a : ℕ} (haL : a < L) (m : ZMod q) :
    0 ≤ (∫ U, electricObs β ω q (sheet i s₁ (a : ZMod l.val)) m U ∂wilsonLaw g l β haar).re := by
  rw [integral_electric_eq_reflected hL haar β hz hωq hi s₁ haL m]
  exact re_reflected_nonneg hL haar β _ (halfLocal_electricObs hL β ω q _ (sheet_half hL i s₁ haL) m)
    (continuous_electricObs β ω q _ m).measurable _ (norm_electricObs_le hz.norm_eq_one β q _ m)

lemma im_integral_electric_zero {L : ℕ} (hL : l.val = 2 * L) (haar : Measure g.image)
    [IsProbabilityMeasure haar] [haar.IsInvInvariant] [haar.IsMulLeftInvariant] (β : ℝ) {z : g.image} {ω : ℂ}
    (hz : IsScalar z ω) {q : ℕ} [NeZero q] (hωq : ω ^ q = 1) {i : Axis} (hi : i ≠ timeAxis) (s₁ : ZMod l.val)
    {a : ℕ} (haL : a < L) (m : ZMod q) :
    (∫ U, electricObs β ω q (sheet i s₁ (a : ZMod l.val)) m U ∂wilsonLaw g l β haar).im = 0 := by
  rw [integral_electric_eq_reflected hL haar β hz hωq hi s₁ haL m]
  exact reflected_im_zero hL haar β _ (halfLocal_electricObs hL β ω q _ (sheet_half hL i s₁ haL) m)
    (continuous_electricObs β ω q _ m).measurable _ (norm_electricObs_le hz.norm_eq_one β q _ m)

lemma sum_integral_electric (haar : Measure g.image) [IsProbabilityMeasure haar] (β : ℝ) {ω : ℂ}
    (hω : ‖ω‖ = 1) (q : ℕ) [NeZero q] (n : Site l × Directions → ℤ) :
    ∑ m : ZMod q, ∫ U, electricObs β ω q n m U ∂wilsonLaw g l β haar = 1 := by
  haveI := isProbabilityMeasure_wilsonLaw (l := l) β haar
  rw [← integral_finsetSum _ fun m _ => integrable_of_bound haar β (continuous_electricObs β ω q n m).measurable
    (norm_electricObs_le hω β q n m)]
  simp_rw [sum_electricObs]
  simp

/-- **A nonzero flux is at most the vortex deficit**: `Re ⟨F^{[m]}[V]⟩ ≤ 1 − Re ⟨F^{[0]}[V]⟩` for `m ≠ 0`. -/
lemma re_electric_le_deficit {L : ℕ} (hL : l.val = 2 * L) (haar : Measure g.image) [IsProbabilityMeasure haar]
    [haar.IsInvInvariant] [haar.IsMulLeftInvariant] (β : ℝ) {z : g.image} {ω : ℂ} (hz : IsScalar z ω)
    {q : ℕ} [NeZero q] (hωq : ω ^ q = 1) {i : Axis} (hi : i ≠ timeAxis) (s₁ : ZMod l.val) {a : ℕ} (haL : a < L)
    {m : ZMod q} (hm : m ≠ 0) :
    (∫ U, electricObs β ω q (sheet i s₁ (a : ZMod l.val)) m U ∂wilsonLaw g l β haar).re
      ≤ 1 - (∫ U, electricObs β ω q (sheet i s₁ (a : ZMod l.val)) 0 U ∂wilsonLaw g l β haar).re := by
  have hsum := congrArg Complex.re (sum_integral_electric haar β hz.norm_eq_one q (sheet (l := l) i s₁ (a : ZMod l.val)))
  rw [Complex.re_sum, Complex.one_re] at hsum
  have hsub : ({m, 0} : Finset (ZMod q)) ⊆ Finset.univ := Finset.subset_univ _
  have h := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ =>
    re_integral_electric_nonneg hL haar β hz hωq hi s₁ haL k)
  rw [Finset.sum_pair hm, hsum] at h
  linarith

/-! ## Theorem 2 -/

lemma pow_q_of_chi {q : ℕ} [NeZero q] {ω : ℂ} (hωχ : ω = chi q 1) : ω ^ q = 1 := by
  rw [hωχ, ← AddChar.map_nsmul_eq_pow, nsmul_one, ZMod.natCast_self, AddChar.map_zero_eq_one]

/-- **The flux through a sheet does not depend on where the sheet is** (translation invariance). -/
lemma integral_electric_sheet_shift (haar : Measure g.image) [IsProbabilityMeasure haar] (β : ℝ) (ω : ℂ)
    (q : ℕ) [NeZero q] {i : Axis} (hi : i ≠ timeAxis) (b a b' a' : ZMod l.val) (m : ZMod q) :
    ∫ U, electricObs β ω q (sheet i b' a') m U ∂wilsonLaw g l β haar
      = ∫ U, electricObs β ω q (sheet i b a) m U ∂wilsonLaw g l β haar := by
  have h := integral_wilsonLaw_shiftConfig β haar
    ((Pi.single i (b' - b) + Pi.single timeAxis (a' - a) : Site l))
    (fun U => electricObs β ω q (sheet i b a) m U) (continuous_electricObs β ω q _ m).measurable
  simp only [electricObs_shiftConfig, shiftTwist_sheet] at h
  have e1 : b + ((Pi.single i (b' - b) + Pi.single timeAxis (a' - a) : Site l)) i = b' := by simp [hi]
  have e2 : a + ((Pi.single i (b' - b) + Pi.single timeAxis (a' - a) : Site l)) timeAxis = a' := by
    simp [Ne.symm hi]
  rw [e1, e2] at h
  exact h

/-- **The closing at the filled plane, for the deficit, with a constant `C`**: for every position of the vortex,
`|⟨(1 − F⁰[V]) W(n × n)⟩| ≤ C (1 − Re ⟨F⁰[V]⟩)`, the filled-plane loop being `(1/d) tr(Q P Q⁻¹ P⁻¹)`
(`WilsonDoubling.rect_filled`). -/
def DeficitClosingWith (g : GaugeGroup) (l : ℕ+) (β : ℝ) (ω : ℂ) (q : ℕ) [NeZero q] (i : Axis) (C : ℝ) : Prop :=
  ∀ b a : ZMod l.val,
    ‖∫ U, deficitObs β ω q (sheet i b a) U * rect U 0 i timeAxis l.val l.val ∂wilsonLaw g l β (coreHaar g)‖
      ≤ C * (1 - (∫ U, electricObs β ω q (sheet i b a) 0 U ∂wilsonLaw g l β (coreHaar g)).re)

/-- **The closing at the filled plane, for the deficit**, with the constant `1` (Kanazawa's (40)): for every position
of the vortex, `|⟨(1 − F⁰[V]) W(n × n)⟩| ≤ 1 − Re ⟨F⁰[V]⟩`.

**It does not hold for every nonabelian gauge group.** For the quaternion group `Q8 ⊂ SU(2)` (a closed subgroup with
Lie algebra `0`, centre `±1`) on the torus of side `2`, as `β → ∞` the untwisted law concentrates on the flat
configurations, where the filled loop is `1`, and the twisted one on the configurations whose two winding loops
anticommute ('t Hooft's twist eaters, `i j i⁻¹ j⁻¹ = −1`), where it is `−1`; with `r = N_tw / N_flat = 96/736`,
`E[1 − F⁰] → (1 − r)/2` and `E[(1 − F⁰) W(n × n)] → (1 + r)/2`, so the left side is `1.3` times the right
(`scratch_wilson_doubling/closing_4d_q8_limit.py`). In two dimensions the same statement fails for `Q8` at every `β`,
exactly by the factor `4` (`closing_2d_q8.py`, the character sum `(d_R/d_F) Σ_S N_{RF}^S/d_S = 4`). For an abelian group
it holds (`deficitClosing_of_comm`); for `SU(N)` it is open. -/
def DeficitClosing (g : GaugeGroup) (l : ℕ+) (β : ℝ) (ω : ℂ) (q : ℕ) [NeZero q] (i : Axis) : Prop :=
  ∀ b a : ZMod l.val,
    ‖∫ U, deficitObs β ω q (sheet i b a) U * rect U 0 i timeAxis l.val l.val ∂wilsonLaw g l β (coreHaar g)‖
      ≤ 1 - (∫ U, electricObs β ω q (sheet i b a) 0 U ∂wilsonLaw g l β (coreHaar g)).re

lemma deficitClosingWith_one {β : ℝ} {ω : ℂ} {q : ℕ} [NeZero q] {i : Axis} (h : DeficitClosing g l β ω q i) :
    DeficitClosingWith g l β ω q i 1 := fun b a => by
  rw [one_mul]
  exact h b a

/-- **Kanazawa's Theorem 2 (the Tomboulis–Yaffe inequality), (27), with the filled-plane closing as the input.**
On the cubic torus of side `n = 2L`, with the centre element `z = χ(1) · 1` of order `q ≥ 2` and the vortex of the
plane (`i`, time): for every rectangle `R × T` in that plane with `n = 2^p R = 2^{q'} T`, `q' ≥ 1`,
`|⟨W(R × T)⟩| ≤ 2 (1 − ⟨F^{[0]}[V]⟩)^{RT/n²}`.

The proof: split `W = (1 − F⁰[V]) W + F⁰[V] W` with `V` inside the rectangle (Kanazawa's (29)); the first term by the
chain with the deficit carried through (`deficit_chessboard_rpow`) and the closing; in the second, move `V` across the
bottom leg (`integral_electric_move`: `F⁰[V] ↦ F^{[−1]}[V′]`, (31)–(33)), with `V′` just below the reflection plane, and
bound it by one Schwarz step that separates the vortex from the loop (`doubling_step_sep`):
`|⟨F^{[−1]}[V′] W⟩|² ≤ ⟨F^{[−1]}⟩ ≤ 1 − ⟨F⁰⟩`; since `RT/n² ≤ 1/2`, `(1 − ⟨F⁰⟩)^{1/2} ≤ (1 − ⟨F⁰⟩)^{RT/n²}`. -/
theorem kanazawa_theorem2_with {L : ℕ} (hL : l.val = 2 * L) (β : ℝ) {z : g.image} {ω : ℂ} (hz : IsScalar z ω)
    {q : ℕ} [NeZero q] (hq : 1 < q) (hωχ : ω = chi q 1) {i : Axis} (hi : i ≠ timeAxis) (p q' R T : ℕ)
    (hR : 2 ^ p * R = l.val) (hT : 2 ^ q' * T = l.val) (hq' : 1 ≤ q') {C : ℝ} (hC : 1 ≤ C)
    (hclose : DeficitClosingWith g l β ω q i C) :
    ‖∫ U, rect U 0 i timeAxis R T ∂wilsonLaw g l β (coreHaar g)‖
      ≤ (C ^ ((R * T : ℝ) / ((l.val : ℝ) * l.val)) + 1)
        * (1 - (∫ U, electricObs β ω q (sheet i 0 0) 0 U ∂wilsonLaw g l β (coreHaar g)).re)
          ^ ((R * T : ℝ) / ((l.val : ℝ) * l.val)) := by
  have hω := hz.norm_eq_one
  have hω0 := hz.ne_zero
  have hωq := pow_q_of_chi hωχ
  haveI : Fact (1 < q) := ⟨hq⟩
  haveI := isProbabilityMeasure_wilsonLaw (l := l) β (coreHaar g)
  set δ := 1 - (∫ U, electricObs β ω q (sheet i 0 0) 0 U ∂wilsonLaw g l β (coreHaar g)).re with hδ
  set e : ℝ := (R * T : ℝ) / ((l.val : ℝ) * l.val) with he
  have hl0 : 0 < l.val := l.pos
  have hL0 : 0 < L := L_pos hL
  have hvB : 0 ≤ vortexBound l β := (Real.exp_pos _).le
  have hR1 : 1 ≤ R := by
    rcases Nat.eq_zero_or_pos R with h | h
    · rw [h, mul_zero] at hR; omega
    · exact h
  have hT1 : 1 ≤ T := by
    rcases Nat.eq_zero_or_pos T with h | h
    · rw [h, mul_zero] at hT; omega
    · exact h
  have hRl : R ≤ l.val := hR ▸ Nat.le_mul_of_pos_left R (by positivity)
  have hTL : T ≤ L := by
    have h2 : 2 ≤ 2 ^ q' := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ q' := Nat.pow_le_pow_right (by norm_num) hq'
    have : 2 * T ≤ 2 ^ q' * T := Nat.mul_le_mul_right T h2
    omega
  have hTl : T < l.val := by omega
  have hWm : Measurable fun U : Configuration g l => rect U 0 i timeAxis R T := (continuous_rect _ _ _ _ _).measurable
  have hW1 : ∀ U : Configuration g l, ‖rect U 0 i timeAxis R T‖ ≤ 1 := fun U => norm_rect_le_one U _ _ _ _ _
  -- the split (29)
  have hG : Integrable (fun U => deficitObs β ω q (sheet i 0 0) U * rect U 0 i timeAxis R T)
      (wilsonLaw g l β (coreHaar g)) :=
    integrable_of_bound (coreHaar g) β ((continuous_deficitObs β ω q _).measurable.mul hWm)
      (C := (1 + vortexBound l β) * 1) fun U => by
        rw [norm_mul]
        exact mul_le_mul (norm_deficitObs_le hω β q _ U) (hW1 U) (norm_nonneg _)
          (by linarith [hvB])
  have hF := integrable_electric_mul (coreHaar g) β hω q (sheet (l := l) i 0 0) 0 hWm hW1
  have hsplit : ∫ U, rect U 0 i timeAxis R T ∂wilsonLaw g l β (coreHaar g)
      = ∫ U, deficitObs β ω q (sheet i 0 0) U * rect U 0 i timeAxis R T ∂wilsonLaw g l β (coreHaar g)
        + ∫ U, electricObs β ω q (sheet i 0 0) 0 U * rect U 0 i timeAxis R T ∂wilsonLaw g l β (coreHaar g) := by
    rw [← integral_add hG hF]
    congr 1
    funext U
    unfold deficitObs
    ring
  -- the vortex deficit, its sign, and where the vortex is
  have hF0 : 0 ≤ (∫ U, electricObs β ω q (sheet i 0 0) 0 U ∂wilsonLaw g l β (coreHaar g)).re := by
    have h := re_integral_electric_nonneg hL (coreHaar g) β hz hωq hi (0 : ZMod l.val) (a := 0) hL0 0
    simpa only [Nat.cast_zero] using h
  set b'' : ZMod l.val := ((0 + (l.val - R) : ℕ) : ZMod l.val) with hb''
  set a'' : ZMod l.val := ((0 + (l.val - T) : ℕ) : ZMod l.val) with ha''
  have hcl := hclose b'' a''
  rw [integral_electric_sheet_shift (coreHaar g) β ω q hi 0 0 b'' a'' 0] at hcl
  have hδ0 : 0 ≤ δ := (mul_nonneg_iff_of_pos_left (by linarith : (0 : ℝ) < C)).mp ((norm_nonneg _).trans hcl)
  have hδ1 : δ ≤ 1 := by linarith
  -- the first term, by the chain and the closing
  have hterm1 : ‖∫ U, deficitObs β ω q (sheet i 0 0) U * rect U 0 i timeAxis R T ∂wilsonLaw g l β (coreHaar g)‖
      ≤ C ^ e * δ ^ e := by
    have h := deficit_chessboard_rpow hL β hz hωq hi p q' R T 0 0 hR hT (by omega) (by omega)
    unfold deficitLoop at h
    simp only [Nat.cast_zero] at h
    rw [← Real.mul_rpow (by linarith) hδ0]
    exact h.trans (Real.rpow_le_rpow (norm_nonneg _) hcl (by positivity))
  -- the second term: move the vortex across the bottom leg, then separate it from the loop
  have hmove := integral_electric_move β (coreHaar g) hz hωχ hi R T hR1 hRl (by omega) hTl (-1)
  rw [neg_add_cancel] at hmove
  have hBl := halfLocal_electricObs (g := g) hL β ω q (sheet (l := l) i 0 0) (by
    have h := sheet_half hL i (0 : ZMod l.val) (a := 0) hL0
    simpa only [Nat.cast_zero] using h) (-1)
  have hsep := doubling_step_sep hL (coreHaar g) β hi (x := 0) rfl R T hTL (fun _ => 1)
    (electricObs β ω q (sheet i 0 0) (-1)) (fun _ _ _ => rfl) hBl measurable_const
    (continuous_electricObs β ω q _ _).measurable (1 + vortexBound l β)
    (fun _ => by
      rw [norm_one]
      linarith [hvB])
    (fun U => by linarith [norm_electricObs_le hω β q (sheet (l := l) i 0 0) (-1) U])
  have hrefl := integral_electric_eq_reflected hL (coreHaar g) β hz hωq hi (0 : ZMod l.val) (a := 0) hL0 (-1)
  simp only [Nat.cast_zero] at hrefl
  rw [← hrefl] at hsep
  simp only [one_mul, map_one, mul_one] at hsep
  have hconj : ∀ U : Configuration g l,
      conj (electricObs β ω q (sheet i 0 0) (-1) (reflectConfig U)) = electricObs β ω q (sheet i 0 (-1)) (-1) U :=
    fun U => by
      have h := conj_electricObs_reflect hω hω0 hωq β hi (0 : ZMod l.val) 0 (-1) U
      rwa [neg_zero, zero_sub] at h
  simp_rw [hconj] at hsep
  have hW2 : (∫ U, rect U (0 - T • YM.Lattice.step timeAxis) i timeAxis R (2 * T)
      ∂wilsonLaw g l β (coreHaar g)).re ≤ 1 := by
    refine (Complex.re_le_norm _).trans ?_
    refine (norm_integral_le_of_norm_le_const (ae_of_all _ fun U => norm_rect_le_one U _ _ _ _ _)).trans ?_
    simp
  have hB0 := re_integral_electric_nonneg hL (coreHaar g) β hz hωq hi (0 : ZMod l.val) (a := 0) hL0 (-1)
  simp only [Nat.cast_zero] at hB0
  have hBδ := re_electric_le_deficit hL (coreHaar g) β hz hωq hi (0 : ZMod l.val) (a := 0) hL0
    (m := -1) (neg_ne_zero.mpr one_ne_zero)
  simp only [Nat.cast_zero] at hBδ
  have hsq : ‖∫ U, electricObs β ω q (sheet i 0 0) 0 U * rect U 0 i timeAxis R T ∂wilsonLaw g l β (coreHaar g)‖ ^ 2
      ≤ δ := by
    rw [← hmove]
    have hc : ∫ U, electricObs β ω q (sheet i 0 (-1)) (-1) U * rect U 0 i timeAxis R T ∂wilsonLaw g l β (coreHaar g)
        = ∫ U, rect U 0 i timeAxis R T * electricObs β ω q (sheet i 0 (-1)) (-1) U ∂wilsonLaw g l β (coreHaar g) := by
      congr 1; funext U; ring
    rw [hc]
    refine hsep.trans ?_
    calc _ ≤ 1 * (∫ U, electricObs β ω q (sheet i 0 0) (-1) U ∂wilsonLaw g l β (coreHaar g)).re :=
          mul_le_mul_of_nonneg_right hW2 hB0
      _ ≤ δ := by rw [one_mul]; exact hBδ
  have hterm2 : ‖∫ U, electricObs β ω q (sheet i 0 0) 0 U * rect U 0 i timeAxis R T ∂wilsonLaw g l β (coreHaar g)‖
      ≤ δ ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    have := Real.abs_le_sqrt hsq
    rwa [abs_norm] at this
  -- the exponents
  have he0 : 0 ≤ e := by positivity
  have hehalf : e ≤ 1 / 2 := by
    rw [he, div_le_iff₀ (by positivity)]
    have hR' : (R : ℝ) ≤ l.val := by exact_mod_cast hRl
    have hT' : (T : ℝ) * 2 ≤ l.val := by
      have : T * 2 ≤ l.val := by omega
      exact_mod_cast this
    nlinarith [(Nat.cast_nonneg T : (0 : ℝ) ≤ T), (Nat.cast_nonneg R : (0 : ℝ) ≤ R)]
  have hhalf : δ ^ (1 / 2 : ℝ) ≤ δ ^ e := Real.rpow_le_rpow_of_exponent_ge' hδ0 hδ1 he0 hehalf
  calc ‖∫ U, rect U 0 i timeAxis R T ∂wilsonLaw g l β (coreHaar g)‖
      ≤ ‖∫ U, deficitObs β ω q (sheet i 0 0) U * rect U 0 i timeAxis R T ∂wilsonLaw g l β (coreHaar g)‖
        + ‖∫ U, electricObs β ω q (sheet i 0 0) 0 U * rect U 0 i timeAxis R T ∂wilsonLaw g l β (coreHaar g)‖ := by
        rw [hsplit]; exact norm_add_le _ _
    _ ≤ C ^ e * δ ^ e + δ ^ e := add_le_add hterm1 (hterm2.trans hhalf)
    _ = (C ^ e + 1) * δ ^ e := by ring

/-- **Kanazawa's Theorem 2, (27)**, given the closing with the constant `1`:
`|⟨W(R × T)⟩| ≤ 2 (1 − ⟨F^{[0]}[V]⟩)^{RT/n²}`. -/
theorem kanazawa_theorem2 {L : ℕ} (hL : l.val = 2 * L) (β : ℝ) {z : g.image} {ω : ℂ} (hz : IsScalar z ω)
    {q : ℕ} [NeZero q] (hq : 1 < q) (hωχ : ω = chi q 1) {i : Axis} (hi : i ≠ timeAxis) (p q' R T : ℕ)
    (hR : 2 ^ p * R = l.val) (hT : 2 ^ q' * T = l.val) (hq' : 1 ≤ q') (hclose : DeficitClosing g l β ω q i) :
    ‖∫ U, rect U 0 i timeAxis R T ∂wilsonLaw g l β (coreHaar g)‖
      ≤ 2 * (1 - (∫ U, electricObs β ω q (sheet i 0 0) 0 U ∂wilsonLaw g l β (coreHaar g)).re)
          ^ ((R * T : ℝ) / ((l.val : ℝ) * l.val)) := by
  have h := kanazawa_theorem2_with hL β hz hq hωχ hi p q' R T hR hT hq' le_rfl (deficitClosingWith_one hclose)
  rwa [Real.one_rpow, show (1 : ℝ) + 1 = 2 by norm_num] at h

/-! ## For an abelian gauge group the closing holds -/

/-- **For an abelian gauge group the filled-plane loop is `1`, and the closing holds.** -/
theorem deficitClosing_of_comm {L : ℕ} (hL : l.val = 2 * L) (β : ℝ) {z : g.image} {ω : ℂ} (hz : IsScalar z ω)
    {q : ℕ} [NeZero q] (hωq : ω ^ q = 1) {i : Axis} (hi : i ≠ timeAxis)
    (hcomm : ∀ u v : g.image, u * v = v * u) : DeficitClosing g l β ω q i := by
  have hω := hz.norm_eq_one
  haveI := isProbabilityMeasure_wilsonLaw (l := l) β (coreHaar g)
  have hL0 : 0 < L := L_pos hL
  intro b a
  have hc : ∀ u v : g.core.El, u * v = v * u := fun u v => hcomm u v
  have hW : ∀ U : Configuration g l, rect U 0 i timeAxis l.val l.val = 1 := fun U => by
    rw [rect_filled]
    have h1 : ∀ Q P : g.core.El, Q * P * Q⁻¹ * P⁻¹ = 1 := fun Q P => by rw [hc Q P]; group
    rw [h1, YM.Gauge.mat_one, Matrix.trace_one, Fintype.card_fin]
    have hd : ((g.core.repDim : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (g.core.dimPos).ne'
    exact div_self hd
  simp_rw [hW, mul_one]
  have hsh := integral_electric_sheet_shift (coreHaar g) β ω q hi 0 0 b a 0
  have hre0 : 0 ≤ (∫ U, electricObs β ω q (sheet i 0 0) 0 U ∂wilsonLaw g l β (coreHaar g)).re := by
    have h := re_integral_electric_nonneg hL (coreHaar g) β hz hωq hi (0 : ZMod l.val) (a := 0) hL0 0
    simpa only [Nat.cast_zero] using h
  have him : (∫ U, electricObs β ω q (sheet i 0 0) 0 U ∂wilsonLaw g l β (coreHaar g)).im = 0 := by
    have h := im_integral_electric_zero hL (coreHaar g) β hz hωq hi (0 : ZMod l.val) (a := 0) hL0 0
    simpa only [Nat.cast_zero] using h
  have hre1 : (∫ U, electricObs β ω q (sheet i 0 0) 0 U ∂wilsonLaw g l β (coreHaar g)).re ≤ 1 := by
    have hsum := congrArg Complex.re (sum_integral_electric (coreHaar g) β hω q (sheet (l := l) i 0 0))
    rw [Complex.re_sum, Complex.one_re] at hsum
    rw [← hsum]
    exact Finset.single_le_sum (f := fun m => (∫ U, electricObs β ω q (sheet i 0 0) m U
      ∂wilsonLaw g l β (coreHaar g)).re) (fun m _ => by
        have h := re_integral_electric_nonneg hL (coreHaar g) β hz hωq hi (0 : ZMod l.val) (a := 0) hL0 m
        simpa only [Nat.cast_zero] using h) (Finset.mem_univ 0)
  have hint : Integrable (fun U => electricObs β ω q (sheet i b a) 0 U) (wilsonLaw g l β (coreHaar g)) :=
    integrable_of_bound (coreHaar g) β (continuous_electricObs β ω q _ 0).measurable (norm_electricObs_le hω β q _ 0)
  have hD : ∫ U, deficitObs β ω q (sheet i b a) U ∂wilsonLaw g l β (coreHaar g)
      = 1 - ∫ U, electricObs β ω q (sheet i b a) 0 U ∂wilsonLaw g l β (coreHaar g) := by
    unfold deficitObs
    rw [integral_sub (integrable_const _) hint, integral_const, probReal_univ, one_smul]
  rw [hD, hsh]
  set x := ∫ U, electricObs β ω q (sheet i 0 0) 0 U ∂wilsonLaw g l β (coreHaar g) with hx
  have hxr : x = (x.re : ℂ) := Complex.ext (by simp) (by simp [him])
  rw [hxr, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by linarith), Complex.ofReal_re]

/-- **The Tomboulis–Yaffe inequality for an abelian gauge group, unconditionally**:
`|⟨W(R × T)⟩| ≤ 2 (1 − ⟨F^{[0]}[V]⟩)^{RT/n²}` for `n = 2L = 2^p R = 2^{q'} T`, `q' ≥ 1`. -/
theorem kanazawa_theorem2_comm {L : ℕ} (hL : l.val = 2 * L) (β : ℝ) {z : g.image} {ω : ℂ} (hz : IsScalar z ω)
    {q : ℕ} [NeZero q] (hq : 1 < q) (hωχ : ω = chi q 1) {i : Axis} (hi : i ≠ timeAxis) (p q' R T : ℕ)
    (hR : 2 ^ p * R = l.val) (hT : 2 ^ q' * T = l.val) (hq' : 1 ≤ q')
    (hcomm : ∀ u v : g.image, u * v = v * u) :
    ‖∫ U, rect U 0 i timeAxis R T ∂wilsonLaw g l β (coreHaar g)‖
      ≤ 2 * (1 - (∫ U, electricObs β ω q (sheet i 0 0) 0 U ∂wilsonLaw g l β (coreHaar g)).re)
          ^ ((R * T : ℝ) / ((l.val : ℝ) * l.val)) :=
  kanazawa_theorem2 hL β hz hq hωχ hi p q' R T hR hT hq'
    (deficitClosing_of_comm hL β hz (pow_q_of_chi hωχ) hi hcomm)

end YangMills.KanazawaTheorem2
