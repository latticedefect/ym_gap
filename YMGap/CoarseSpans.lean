import YMGap.RectangleSpans
import YMGap.PlaquetteAngle

/-!
# The coarse plaquette's loop needs seven plaquettes: `Spans` on their torus (2026-11-18)

## Where this comes from

Tom, 2026-11-18: "Yes, strong coupling"; "this should be done already"; "is spans already done?"; "Prove Spans".

`YMGap/WilsonSelection.lean` reduces the order of vanishing of a Wilson loop at strong coupling, on the submission's
lattice, every coupling and every volume, to `Spans ω γ A`: every family of fewer than `A` plaquettes is missed by
the coboundary of some integer function `k` on the links with `ω ^ ⟨k, γ⟩ ≠ 1`
(`norm_integral_wilsonLoop_mul_exp_le`). `YMGap/RectangleSpans.lean` proves `Spans` for the planar rectangle through
the origin only. `YMGap/SpatialClosedSet.lean` finds that the loop of a coarse plaquette of the half-step by
`1 + i + j` needs seven fine plaquettes (in the Haar kinetic law on `ℤ⁴`), and `YMGap/PlaquetteAngle.lean` that seven
is its lattice area (`latticeArea_α₃`). This file proves `Spans` for that loop on their torus.

## The argument

The rectangle's argument, in all six planes. A **strip** `stripP l μ ν a h d` (`μ < ν`) is one on the links in the
direction `μ` at `x_μ = a` with `h < x_ν ≤ d`, every value of the other two coordinates. Its coboundary vanishes on
every plaquette outside the plane `(μ, ν)`, and in that plane outside `x_μ = a`, `x_ν ∈ {h, d}`, when `d + 1 < l`
(**`plaqCoboundary_stripP`**). Its pairing with a loop counts the loop's steps along `μ` through the strip, with
signs. For each of the six coarse loops there are seven strips (`cert`) with pairing `±1` and pairwise disjoint
supports (`cert_pair`, `cert_disj`, by `decide`): one for each plaquette of a smallest surface (`CoarseLoopPairs`),
two in the plane where the projected area is two. Six plaquettes cannot meet seven disjoint supports, so one strip
is missed by all of them (**`spans_coarse`**).

## What is here

* `walkSites`, `loopN k`: the coarse loop of `1 + i + j` (`PlaquetteAngle.coarseWalk`) laid out from the base
  `(2, 2, 2, 2)` in natural coordinates; `loopN_bound`: every coordinate at most six. `coarseSteps l k`: the same as
  a list of steps of their lattice (`Step l`), the sites the casts of those coordinates.
* `stripP`, `InSupp`, **`plaqCoboundary_stripP`**.
* `stripN`, `pairN`, **`linkPairing_coarseSteps`**: on a torus of side at least eight the pairing of a strip with the
  loop is the computation `pairN` on the natural coordinates.
* `cert`, `cert_lt`, `cert_small`, `cert_pair`, `cert_disj`; `inSupp_disjoint`.
* **`spans_coarse`**: `Spans ω (coarseSteps l k) 7` for `ω ≠ 1` and `8 ≤ l`, in each of the six planes;
  `spans_coarse_latticeArea`: the order is the lattice area of the coarse plaquette.
* **`norm_integral_wilsonLoop_coarse_le`**: for a gauge group with a scalar `z = ω · 1`, `ω ≠ 1`, and every real
  `β`: `‖∫ W_coarse e^{−βE}‖ ≤ (2|β|P)^7 e^{2|β|P}`, `P` the number of plaquettes. The unnormalised expectation of
  the coarse plaquette's loop vanishes to the order of its lattice area in `β`, on their lattice.

## What is not here

* **A constant uniform in the volume.** As for the rectangle, the constant contains the number of plaquettes; the
  area law with a uniform constant needs the cluster expansion of the loop, which is not done. So this is not
  `PlaquetteAngle.FamilyCoarseArea` at strong coupling, and nothing here reaches the family's coupling
  (`β > 6.5·10⁵`).
* **The division by the partition function** (as in `RectangleSpans`).
* **One half-step, `1 + i + j`, at the base `(2, 2, 2, 2)`.** Other half-steps, more steps, and other base points
  (the lattice law is invariant under translations, not used here) are not done.
* **The two representations of the loop.** `coarseSteps` is a list of steps of `WilsonLoop`; the walk `coarseWalk`
  of `PlaquetteAngle` is read by `YM.Lattice.travel`. That the Wilson loops of the two agree is not stated here.
* Nothing on `WordLossContraction`.
-/

set_option autoImplicit false

namespace YangMills.CoarseSpans

open scoped BigOperators

variable {g : GaugeGroup} {l : ℕ+}

/-! ### The coarse loop on their torus -/

/-- A step in natural coordinates: the site of its link, the axis, and whether it runs forward. -/
abbrev NStep := (Fin 4 → ℕ) × Fin 4 × Bool

/-- A walk laid out from `x` in natural coordinates: a forward step along `μ` runs on the link at the current site, a
backward one on the link at the site one step back. -/
def walkSites : (Fin 4 → ℕ) → YM.Lattice.Walk → List NStep
  | _, [] => []
  | x, s :: w =>
    if s.neg then
      (Function.update x s.dir (x s.dir - 1), s.dir, false) :: walkSites (Function.update x s.dir (x s.dir - 1)) w
    else (x, s.dir, true) :: walkSites (Function.update x s.dir (x s.dir + 1)) w

/-- The coarse loop of one half-step by `1 + i + j` in the plane `k`, from the base `(2, 2, 2, 2)`. -/
def loopN (k : Fin 6) : List NStep := walkSites (fun _ => 2) (PlaquetteAngle.coarseWalk HalfBlock.α₃ 1 k)

theorem loopN_bound : ∀ k : Fin 6, ∀ s ∈ loopN k, ∀ i, s.1 i ≤ 6 := by decide +kernel

theorem length_loopN : ∀ k : Fin 6, (loopN k).length = 12 := by decide +kernel

/-- The site of their lattice with natural coordinates `w`. -/
def siteN (l : ℕ+) (w : Fin 4 → ℕ) : Site l := fun i => ((w i : ℕ) : ZMod l.val)

/-- A step in natural coordinates as a step of their lattice. -/
def toStep (l : ℕ+) (s : NStep) : Step l := ⟨siteN l s.1, s.2.1, s.2.2⟩

/-- **The coarse plaquette's loop on their torus**: the coarse loop of `1 + i + j` in the plane `k`, as a list of
steps of their lattice. -/
def coarseSteps (l : ℕ+) (k : Fin 6) : List (Step l) := (loopN k).map (toStep l)

/-! ### Strips in every plane -/

/-- **The strip** in the plane `(μ, ν)` of the column `a` between the heights `h` and `d`: one on the links in the
direction `μ` at `x_μ = a` with `h < x_ν ≤ d`. -/
def stripP (l : ℕ+) (μ ν : Axis) (a h d : ℕ) : Site l × Axis → ℤ :=
  fun e => if e.2 = μ ∧ e.1 μ = (a : ZMod l.val) ∧ h < (e.1 ν).val ∧ (e.1 ν).val ≤ d then 1 else 0

/-- The plaquettes on which the strip's coboundary can be nonzero. -/
def InSupp (μ ν : Axis) (a h d : ℕ) (p : Site l × Directions) : Prop :=
  p.2.val = (μ, ν) ∧ p.1 μ = (a : ZMod l.val) ∧ ((p.1 ν).val = h ∨ (p.1 ν).val = d)

lemma add_single_apply_of_ne (y : Site l) {c t : Axis} (h : c ≠ t) :
    (y + (Pi.single t 1 : Site l)) c = y c := by
  simp [h]

/-- **The strip's coboundary vanishes off its two ends**: outside the plane `(μ, ν)`, and in it outside `x_μ = a`,
`x_ν ∈ {h, d}`, when `d + 1 < l`. -/
theorem plaqCoboundary_stripP {μ ν : Axis} (hμν : μ < ν) {a h d : ℕ} (hd : d + 1 < l.val)
    (p : Site l × Directions) (hp : ¬ InSupp μ ν a h d p) : plaqCoboundary (stripP l μ ν a h d) p = 0 := by
  haveI : NeZero l.val := ⟨l.pos.ne'⟩
  obtain ⟨x, ⟨⟨i, j⟩, hij⟩⟩ := p
  simp only at hij
  rw [plaqCoboundary_eq]
  simp only [stripP]
  by_cases hi : i = μ
  · subst hi
    have hji : j ≠ i := (ne_of_lt hij).symm
    have hjμ : ¬ (j = i) := hji
    by_cases hjν : j = ν
    · subst hjν
      have hpl : ¬ (x i = (a : ZMod l.val) ∧ ((x j).val = h ∨ (x j).val = d)) := fun h' => hp ⟨rfl, h'⟩
      simp only [add_single_apply_of_ne x hji.symm]
      have hxj : (x + (Pi.single j 1 : Site l)) j = x j + 1 := by simp
      simp only [hxj]
      have hv := ZMod.val_lt (x j)
      have h1 : (1 : ZMod l.val).val = 1 := ZMod.val_one'' (by omega)
      have hadd : (x j + 1).val = ((x j).val + 1) % l.val := by rw [ZMod.val_add, h1]
      simp only [hadd]
      by_cases hxa : x i = (a : ZMod l.val)
      · have hne : (x j).val ≠ h ∧ (x j).val ≠ d := by
          constructor <;> intro hc <;> exact hpl ⟨hxa, by tauto⟩
        rcases Nat.lt_or_ge ((x j).val + 1) l.val with hlt | hge
        · simp only [Nat.mod_eq_of_lt hlt]
          simp only [hjμ, false_and, if_false, true_and, hxa]
          split_ifs <;> omega
        · have heq : (x j).val + 1 = l.val := by omega
          simp only [heq, Nat.mod_self]
          simp only [hjμ, false_and, if_false, true_and, hxa]
          split_ifs <;> omega
      · simp [hxa, hjμ]
    · simp only [add_single_apply_of_ne x hji.symm, add_single_apply_of_ne x (Ne.symm hjν)]
      simp [hjμ]
  · by_cases hj : j = μ
    · subst hj
      have hiν : i ≠ ν := by intro h'; subst h'; exact absurd (hij.trans hμν) (lt_irrefl _)
      simp only [add_single_apply_of_ne x (Ne.symm hi), add_single_apply_of_ne x (Ne.symm hiν)]
      simp [hi]
    · simp [hi, hj]

/-! ### The pairing as a computation -/

/-- The contribution of a step in natural coordinates to the pairing with the strip. -/
def stripN (μ ν : Axis) (a h d : ℕ) (s : NStep) : ℤ :=
  if s.2.1 = μ ∧ s.1 μ = a ∧ h < s.1 ν ∧ s.1 ν ≤ d then (if s.2.2 then 1 else -1) else 0

def pairN (μ ν : Axis) (a h d : ℕ) (L : List NStep) : ℤ := (L.map (stripN μ ν a h d)).sum

theorem stepPairing_toStep {μ ν : Axis} {a h d : ℕ} (s : NStep) (hs : ∀ i, s.1 i < l.val) (ha : a < l.val) :
    stepPairing (stripP l μ ν a h d) (toStep l s) = stripN μ ν a h d s := by
  obtain ⟨w, i, b⟩ := s
  have hval : ∀ c, ((w c : ℕ) : ZMod l.val).val = w c := fun c => ZMod.val_natCast_of_lt (hs c)
  have heq : ((w μ : ℕ) : ZMod l.val) = (a : ZMod l.val) ↔ w μ = a := by
    constructor
    · intro h'
      have h2 := congrArg ZMod.val h'
      rwa [ZMod.val_natCast_of_lt (hs μ), ZMod.val_natCast_of_lt ha] at h2
    · intro h'
      rw [h']
  simp only [stepPairing, toStep, Step.link, stripP, siteN, stripN, hval, heq]
  cases b <;> split_ifs <;> simp

theorem linkPairing_map_toStep {μ ν : Axis} {a h d : ℕ} (ha : a < l.val) :
    ∀ L : List NStep, (∀ s ∈ L, ∀ i, s.1 i < l.val) →
      linkPairing (stripP l μ ν a h d) (L.map (toStep l)) = pairN μ ν a h d L
  | [], _ => by simp [pairN]
  | s :: L, hL => by
    rw [List.map_cons, linkPairing_cons, stepPairing_toStep s (hL s (List.mem_cons_self ..)) ha,
      linkPairing_map_toStep ha L (fun t ht => hL t (List.mem_cons_of_mem _ ht))]
    simp [pairN]

/-- **On a torus of side at least eight the pairing of a strip with the coarse loop is the computation `pairN`.** -/
theorem linkPairing_coarseSteps (hl : 8 ≤ l.val) {μ ν : Axis} {a h d : ℕ} (ha : a < l.val) (k : Fin 6) :
    linkPairing (stripP l μ ν a h d) (coarseSteps l k) = pairN μ ν a h d (loopN k) :=
  linkPairing_map_toStep ha _ fun s hs i => by have := loopN_bound k s hs i; omega

/-! ### The seven strips -/

/-- **The certificate**: for each of the six coarse loops, seven strips `(μ, ν, a, h, d)`
(`scratch_plaquette_angle/strips.py` found them; the checks below are Lean's). -/
def cert (k : Fin 6) : Fin 7 → Axis × Axis × ℕ × ℕ × ℕ :=
  ![![(0, 1, 1, 0, 2), (0, 1, 2, 0, 2), (0, 2, 2, 0, 2), (0, 3, 1, 0, 1), (1, 2, 3, 0, 2), (1, 3, 3, 0, 1),
      (2, 3, 2, 0, 1)],
    ![(0, 1, 2, 0, 2), (0, 2, 1, 0, 2), (0, 2, 2, 0, 2), (0, 3, 1, 0, 2), (1, 2, 2, 0, 2), (1, 3, 2, 0, 2),
      (2, 3, 3, 0, 2)],
    ![(0, 1, 2, 0, 2), (0, 2, 2, 0, 1), (0, 3, 2, 0, 2), (1, 2, 3, 0, 1), (1, 2, 3, 2, 3), (1, 3, 3, 0, 2),
      (2, 3, 1, 0, 2)],
    ![(0, 1, 0, 0, 2), (0, 2, 0, 0, 2), (0, 3, 0, 0, 1), (0, 3, 0, 2, 3), (1, 2, 2, 0, 2), (1, 3, 2, 0, 2),
      (2, 3, 2, 0, 1)],
    ![(0, 1, 1, 0, 2), (0, 2, 1, 0, 1), (0, 3, 1, 0, 2), (1, 2, 3, 0, 1), (1, 3, 3, 0, 1), (1, 3, 3, 2, 3),
      (2, 3, 1, 0, 1)],
    ![(0, 1, 1, 0, 2), (0, 2, 1, 0, 1), (0, 3, 1, 0, 2), (1, 2, 2, 0, 2), (1, 3, 2, 0, 2), (2, 3, 1, 0, 2),
      (2, 3, 2, 0, 2)]] k

theorem cert_lt : ∀ k j, (cert k j).1 < (cert k j).2.1 := by decide

theorem cert_small : ∀ k j, (cert k j).2.2.1 ≤ 3 ∧ (cert k j).2.2.2.2 ≤ 3 := by decide

/-- **Every strip of the certificate pairs to `±1` with its loop.** -/
theorem cert_pair : ∀ k j, pairN (cert k j).1 (cert k j).2.1 (cert k j).2.2.1 (cert k j).2.2.2.1
    (cert k j).2.2.2.2 (loopN k) = 1 ∨ pairN (cert k j).1 (cert k j).2.1 (cert k j).2.2.1 (cert k j).2.2.2.1
    (cert k j).2.2.2.2 (loopN k) = -1 := by
  decide +kernel

/-- Two strips with disjoint supports: other planes, other columns, or no common end. -/
def DisjN (s t : Axis × Axis × ℕ × ℕ × ℕ) : Prop :=
  (s.1, s.2.1) ≠ (t.1, t.2.1) ∨ s.2.2.1 ≠ t.2.2.1 ∨
    (s.2.2.2.1 ≠ t.2.2.2.1 ∧ s.2.2.2.1 ≠ t.2.2.2.2 ∧ s.2.2.2.2 ≠ t.2.2.2.1 ∧ s.2.2.2.2 ≠ t.2.2.2.2)

instance (s t : Axis × Axis × ℕ × ℕ × ℕ) : Decidable (DisjN s t) := by unfold DisjN; infer_instance

/-- **The seven supports are pairwise disjoint.** -/
theorem cert_disj : ∀ k j j', j ≠ j' → DisjN (cert k j) (cert k j') := by decide

theorem inSupp_disjoint {s t : Axis × Axis × ℕ × ℕ × ℕ} (hst : DisjN s t) (hs : s.2.2.1 < l.val)
    (ht : t.2.2.1 < l.val) (p : Site l × Directions) :
    ¬ (InSupp s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2 p ∧ InSupp t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 p) := by
  rintro ⟨⟨hp1, hp2, hp3⟩, ⟨hq1, hq2, hq3⟩⟩
  have hpl : (s.1, s.2.1) = (t.1, t.2.1) := hp1.symm.trans hq1
  rcases hst with h | h | ⟨h1, h2, h3, h4⟩
  · exact h hpl
  · have hμ : s.1 = t.1 := (Prod.mk.inj hpl).1
    rw [hμ] at hp2
    have h2 := congrArg ZMod.val (hp2.symm.trans hq2)
    rw [ZMod.val_natCast_of_lt hs, ZMod.val_natCast_of_lt ht] at h2
    exact h h2
  · have hν : s.2.1 = t.2.1 := (Prod.mk.inj hpl).2
    rw [hν] at hp3
    omega

/-! ### `Spans` -/

/-- **The coarse plaquette's loop needs seven plaquettes**, on their torus of side at least eight, in each of the
six planes. -/
theorem spans_coarse {ω : ℂ} (hω : ω ≠ 1) (hl : 8 ≤ l.val) (k : Fin 6) : Spans (l := l) ω (coarseSteps l k) 7 := by
  intro n hn f
  -- some strip of the certificate is missed by every plaquette of the family
  have hmiss : ∃ j : Fin 7, ∀ i, ¬ InSupp (cert k j).1 (cert k j).2.1 (cert k j).2.2.1 (cert k j).2.2.2.1
      (cert k j).2.2.2.2 (f i) := by
    by_contra hall
    simp only [not_exists, not_forall, not_not] at hall
    choose sel hsel using hall
    have hinj : Function.Injective sel := by
      intro j j' hjj
      by_contra hne
      have hd := cert_disj k j j' hne
      have hs := (cert_small k j).1
      have ht := (cert_small k j').1
      exact inSupp_disjoint hd (by omega) (by omega) (f (sel j)) ⟨hsel j, hjj ▸ hsel j'⟩
    have := Fintype.card_le_of_injective sel hinj
    simp at this
    omega
  obtain ⟨j, hj⟩ := hmiss
  obtain ⟨ha, hd⟩ := cert_small k j
  refine ⟨stripP l (cert k j).1 (cert k j).2.1 (cert k j).2.2.1 (cert k j).2.2.2.1 (cert k j).2.2.2.2, ?_, ?_⟩
  · rw [linkPairing_coarseSteps hl (by omega) k]
    rcases cert_pair k j with h1 | h1 <;> rw [h1]
    · simpa using hω
    · simpa using hω
  · intro i
    exact plaqCoboundary_stripP (cert_lt k j) (by omega) (f i) (hj i)

/-- The order is the lattice area of the coarse plaquette (`PlaquetteAngle.latticeArea_α₃`). -/
theorem spans_coarse_latticeArea {ω : ℂ} (hω : ω ≠ 1) (hl : 8 ≤ l.val) (k : Fin 6) :
    Spans (l := l) ω (coarseSteps l k) (PlaquetteAngle.latticeArea HalfBlock.α₃ 1 k) := by
  rw [PlaquetteAngle.latticeArea_α₃]
  exact spans_coarse hω hl k

/-- **The coarse plaquette's loop vanishes to the order of its lattice area at strong coupling**, on their lattice:
`‖∫ W_coarse e^{−βE}‖ ≤ (2|β|P)^7 e^{2|β|P}`. -/
theorem norm_integral_wilsonLoop_coarse_le (haar : MeasureTheory.Measure g.image)
    [MeasureTheory.IsProbabilityMeasure haar] [haar.IsMulLeftInvariant] {z : g.image} {ω : ℂ}
    (hz : IsScalar z ω) (hω : ω ≠ 1) (hl : 8 ≤ l.val) (k : Fin 6) (β : ℝ) :
    ‖∫ U : Configuration g l, wilsonLoop U (coarseSteps l k) * Complex.exp (((-β * wilsonEnergy U : ℝ)) : ℂ)
        ∂(MeasureTheory.Measure.pi fun _ : Site l × Axis => haar)‖
      ≤ (2 * |β| * (Fintype.card (Site l × Directions) : ℝ)) ^ 7
        * Real.exp (2 * |β| * (Fintype.card (Site l × Directions) : ℝ)) :=
  norm_integral_wilsonLoop_mul_exp_le haar hz (coarseSteps l k) (spans_coarse hω hl k) β

end YangMills.CoarseSpans
