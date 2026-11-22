import YMGap.StrongConfinement

/-!
# Confinement at strong coupling, part 2, stage one: the connected witness family (2026-11-22)

Tom, 2026-11-22: "Start part 2". Part 1 (`StrongConfinement.wilson_le_witness`) bounds a Wilson loop by any family of
plaquette sets that every set of open plaquettes either contains or is separated from by a centre field. Here the
family is built for every closed loop: the sets that are connected to the loop and carry a chain mod `q` with boundary
the loop.

**What is proved**, for `q` prime.
* `pairF`: the pairing of a field mod `q` on the links with a path, as a linear map; `pairF_intCast`: on integer
  fields it is the reduction of their `linkPairing`.
* `Bounds q γ m`: a chain `m` mod `q` on the plaquettes has boundary `γ`, stated dually: for every integer field `k`,
  `Σ_p m_p (δk)_p ≡ ⟨k, γ⟩ (mod q)`.
* **`separate_of_not_bounds`** (duality): if no chain supported in `S` has boundary `γ`, there is an integer field `k`
  with `q ∣ δk` on `S` and `q ∤ ⟨k, γ⟩`. By `LinearMap.range_dualMap_eq_dualAnnihilator_ker` over `ZMod q`.
* `plaqLinks`, `Touches`, `Reach`: the links of a plaquette, the plaquettes meeting the loop, and reachability inside a
  set through plaquettes sharing a link. `linkPairing_congr`, `plaqCoboundary_congr`: the pairing depends only on the
  field along the path.
* **`bounds_restrict`**: if `m` has boundary `γ`, so does its restriction to the plaquettes of its support reachable
  from the loop.
* **`connectedWitness`** and **`spanWitness_connected`**: the family of the sets in which every plaquette is reachable
  from the loop and which carry a chain with boundary `γ` is a `SpanWitness` family; **`wilson_le_connected`**:
  `|⟨W(γ)⟩| ≤ Σ_{A ∈ connectedWitness} (e^{2β} − 1)^{|A|}`, for every closed loop.

**What is left.** For a rectangle `R × T`: the area of the witnesses (at least `R · min(T, n − T)`) and their number
of each size (a lattice-animal count).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.StrongConfinement

open MeasureTheory
open scoped BigOperators

variable {g : GaugeGroup} {l : ℕ+}

/-! ## 1. Chains and fields mod `q` -/

section ModQ

variable (q : ℕ) [Fact q.Prime]

/-- One step's contribution to the pairing of a field mod `q`. -/
def stepF (v : Site l × Axis → ZMod q) (s : Step l) : ZMod q := if s.forward then v s.link else -v s.link

/-- **The pairing of a field mod `q` with a path**, linear in the field. -/
def pairF (γ : List (Step l)) : (Site l × Axis → ZMod q) →ₗ[ZMod q] ZMod q where
  toFun v := (γ.map (stepF q v)).sum
  map_add' v w := by
    rw [← List.sum_map_add]
    congr 1
    refine List.map_congr_left fun s _ => ?_
    unfold stepF
    split_ifs <;> simp only [Pi.add_apply, neg_add]
  map_smul' c v := by
    simp only [RingHom.id_apply, smul_eq_mul]
    rw [← List.sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun s _ => ?_
    unfold stepF
    split_ifs <;> simp only [Pi.smul_apply, smul_eq_mul, mul_neg]

/-- On integer fields the pairing mod `q` is the reduction of their pairing. -/
theorem pairF_intCast (k : Site l × Axis → ℤ) (γ : List (Step l)) :
    pairF q γ (fun e => (k e : ZMod q)) = ((linkPairing k γ : ℤ) : ZMod q) := by
  induction γ with
  | nil => simp [pairF, linkPairing]
  | cons s γ ih =>
    rw [linkPairing_cons]
    show (stepF q (fun e => (k e : ZMod q)) s) + pairF q γ (fun e => (k e : ZMod q)) = _
    rw [ih]
    unfold stepF stepPairing
    split_ifs <;> push_cast <;> ring

/-- **A chain mod `q` with boundary `γ`**, stated dually: `Σ_p m_p (δk)_p ≡ ⟨k, γ⟩ (mod q)` for every integer field. -/
def Bounds (γ : List (Step l)) (m : Site l × Directions → ZMod q) : Prop :=
  ∀ k : Site l × Axis → ℤ,
    ∑ p, m p * ((plaqCoboundary k p : ℤ) : ZMod q) = ((linkPairing k γ : ℤ) : ZMod q)

/-- The coboundary mod `q` on the plaquettes of `S`, as a linear map. -/
def cobS (S : Finset (Site l × Directions)) :
    (Site l × Axis → ZMod q) →ₗ[ZMod q] (S → ZMod q) :=
  LinearMap.pi fun p => pairF q (square p.val.1 p.val.2.val.1 p.val.2.val.2)

/-- **Duality.** If no chain supported in `S` has boundary `γ`, some integer field has coboundary divisible by `q`
on `S` and pairing with `γ` not divisible by `q`. -/
theorem separate_of_not_bounds (S : Finset (Site l × Directions)) (γ : List (Step l))
    (h : ¬ ∃ m : Site l × Directions → ZMod q, (∀ p, p ∉ S → m p = 0) ∧ Bounds q γ m) :
    ∃ k : Site l × Axis → ℤ, (∀ p ∈ S, (q : ℤ) ∣ plaqCoboundary k p) ∧ ¬ (q : ℤ) ∣ linkPairing k γ := by
  haveI : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
  -- a field mod `q` killed by the coboundary on `S` and not by the pairing with `γ`
  have hex : ∃ v : Site l × Axis → ZMod q, cobS q S v = 0 ∧ pairF q γ v ≠ 0 := by
    by_contra hno
    push Not at hno
    have hmem : pairF q γ ∈ (LinearMap.ker (cobS q S)).dualAnnihilator := by
      rw [Submodule.mem_dualAnnihilator]
      intro v hv
      exact hno v (LinearMap.mem_ker.mp hv)
    rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hmem
    obtain ⟨φ, hφ⟩ := LinearMap.mem_range.mp hmem
    apply h
    refine ⟨fun p => if hp : p ∈ S then φ (fun j => if (⟨p, hp⟩ : S) = j then 1 else 0) else 0,
      fun p hp => by simp [hp], fun k => ?_⟩
    have hk := congrArg (fun f : Module.Dual (ZMod q) (Site l × Axis → ZMod q) => f (fun e => (k e : ZMod q))) hφ
    simp only [LinearMap.dualMap_apply] at hk
    rw [pairF_intCast] at hk
    rw [← hk, LinearMap.pi_apply_eq_sum_univ φ]
    rw [← Finset.sum_subset (Finset.subset_univ S) (fun p _ hp => by simp [hp])]
    rw [← Finset.sum_attach S]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [p.2, dite_true, smul_eq_mul, cobS, LinearMap.pi_apply]
    rw [pairF_intCast, mul_comm]
    rfl
  obtain ⟨v, hv0, hvγ⟩ := hex
  refine ⟨fun e => ((v e).val : ℤ), fun p hp => ?_, fun hdvd => hvγ ?_⟩
  · have h1 : (cobS q S v) ⟨p, hp⟩ = 0 := by rw [hv0]; rfl
    simp only [cobS, LinearMap.pi_apply] at h1
    have h2 := pairF_intCast q (fun e => ((v e).val : ℤ)) (square p.1 p.2.val.1 p.2.val.2)
    have hcast : (fun e => (((v e).val : ℤ) : ZMod q)) = v := funext fun e => by
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [hcast, h1] at h2
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp h2.symm
  · have h2 := pairF_intCast q (fun e => ((v e).val : ℤ)) γ
    have hcast : (fun e => (((v e).val : ℤ) : ZMod q)) = v := funext fun e => by
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [hcast] at h2
    rw [h2]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hdvd

end ModQ

/-! ## 2. Locality: links, touching, reaching -/

/-- The links of a path. -/
def pathLinks (γ : List (Step l)) : Finset (Site l × Axis) := (γ.map Step.link).toFinset

/-- The links of a plaquette. -/
def plaqLinks (p : Site l × Directions) : Finset (Site l × Axis) := pathLinks (square p.1 p.2.val.1 p.2.val.2)

/-- **The pairing depends only on the field along the path.** -/
theorem linkPairing_congr {k k' : Site l × Axis → ℤ} (γ : List (Step l)) (h : ∀ e ∈ pathLinks γ, k e = k' e) :
    linkPairing k γ = linkPairing k' γ := by
  induction γ with
  | nil => rfl
  | cons s γ ih =>
    rw [linkPairing_cons, linkPairing_cons]
    have hs : k s.link = k' s.link := h _ (by simp [pathLinks])
    have hγ : ∀ e ∈ pathLinks γ, k e = k' e := fun e he =>
      h e (by simp only [pathLinks, List.map_cons, List.toFinset_cons, Finset.mem_insert] at he ⊢; exact Or.inr he)
    unfold stepPairing
    rw [hs, ih hγ]

theorem plaqCoboundary_congr {k k' : Site l × Axis → ℤ} (p : Site l × Directions)
    (h : ∀ e ∈ plaqLinks p, k e = k' e) : plaqCoboundary k p = plaqCoboundary k' p :=
  linkPairing_congr _ h

/-- The zero field pairs to zero with every path. -/
theorem linkPairing_zero (γ : List (Step l)) : linkPairing (fun _ : Site l × Axis => (0 : ℤ)) γ = 0 := by
  induction γ with
  | nil => rfl
  | cons s γ ih => rw [linkPairing_cons, ih]; simp [stepPairing]

/-- A field that vanishes along the path pairs to zero with it. -/
theorem linkPairing_eq_zero {k : Site l × Axis → ℤ} (γ : List (Step l)) (h : ∀ e ∈ pathLinks γ, k e = 0) :
    linkPairing k γ = 0 :=
  (linkPairing_congr (k' := fun _ => 0) γ h).trans (linkPairing_zero γ)

/-- A plaquette touches the loop: it shares a link with it. -/
def Touches (γ : List (Step l)) (p : Site l × Directions) : Prop := ∃ e ∈ plaqLinks p, e ∈ pathLinks γ

/-- Two plaquettes share a link. -/
def Shares (p p' : Site l × Directions) : Prop := ∃ e ∈ plaqLinks p, e ∈ plaqLinks p'

/-- **Reachability inside `A`**: `p ∈ A` is reached from a plaquette of `A` touching the loop through plaquettes of `A`
sharing a link. -/
def Reach (γ : List (Step l)) (A : Finset (Site l × Directions)) (p : Site l × Directions) : Prop :=
  ∃ p₀, p₀ ∈ A ∧ Touches γ p₀ ∧ Relation.ReflTransGen (fun a b => a ∈ A ∧ b ∈ A ∧ Shares a b) p₀ p

/-! ## 3. Restricting a chain to the plaquettes reached from the loop -/

section Restrict

variable (q : ℕ) [Fact q.Prime]

open Classical in
/-- **A bounding chain restricts to the plaquettes of its support reached from the loop.** -/
theorem bounds_restrict (γ : List (Step l)) (m : Site l × Directions → ZMod q) (hm : Bounds q γ m) :
    Bounds q γ (fun p => if Reach γ (Finset.univ.filter fun p => m p ≠ 0) p then m p else 0) := by
  classical
  set T := Finset.univ.filter fun p => m p ≠ 0 with hT
  set B := T.filter fun p => ¬ Reach γ T p with hB
  intro k
  -- the field on the links of the unreached part
  set LB := B.biUnion plaqLinks with hLB
  set kB : Site l × Axis → ℤ := fun e => if e ∈ LB then k e else 0 with hkB
  -- an unreached plaquette sees `k` and `kB` alike
  have hB_eq : ∀ p ∈ B, plaqCoboundary kB p = plaqCoboundary k p := fun p hp =>
    plaqCoboundary_congr p fun e he => by
      simp only [hkB]; rw [if_pos (Finset.mem_biUnion.mpr ⟨p, hp, he⟩)]
  -- a reached plaquette of the support sees `kB` as zero
  have hA_zero : ∀ p, Reach γ T p → plaqCoboundary kB p = 0 := by
    intro p hp
    rw [plaqCoboundary_congr (k' := fun _ => 0) p fun e he => ?_]
    · unfold plaqCoboundary; exact linkPairing_zero _
    · simp only [hkB]
      rw [if_neg]
      intro heB
      obtain ⟨p', hp'B, hep'⟩ := Finset.mem_biUnion.mp heB
      have hp'T : p' ∈ T := (Finset.mem_filter.mp hp'B).1
      have hpT : p ∈ T := by
        obtain ⟨p₀, hp₀, -, hr⟩ := hp
        rcases Relation.ReflTransGen.cases_tail hr with h | ⟨b, -, hb⟩
        · exact h ▸ hp₀
        · exact hb.2.1
      have hreach : Reach γ T p' := by
        obtain ⟨p₀, hp₀, ht, hr⟩ := hp
        exact ⟨p₀, hp₀, ht, hr.tail ⟨hpT, hp'T, e, he, hep'⟩⟩
      exact (Finset.mem_filter.mp hp'B).2 hreach
  -- the loop does not see `kB`
  have hγ0 : linkPairing kB γ = 0 := linkPairing_eq_zero γ fun e he => by
    simp only [hkB]
    rw [if_neg]
    intro heB
    obtain ⟨p', hp'B, hep'⟩ := Finset.mem_biUnion.mp heB
    have hp'T : p' ∈ T := (Finset.mem_filter.mp hp'B).1
    exact (Finset.mem_filter.mp hp'B).2 ⟨p', hp'T, ⟨e, hep', he⟩, Relation.ReflTransGen.refl⟩
  -- the unreached part sums to zero
  have hBsum : ∑ p, (if Reach γ T p then (0 : ZMod q) else m p) * ((plaqCoboundary k p : ℤ) : ZMod q) = 0 := by
    have h1 := hm kB
    rw [hγ0, Int.cast_zero] at h1
    have h2 : ∑ p, (if Reach γ T p then (0 : ZMod q) else m p) * ((plaqCoboundary k p : ℤ) : ZMod q)
        = ∑ p, m p * ((plaqCoboundary kB p : ℤ) : ZMod q) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hr : Reach γ T p
      · rw [if_pos hr, zero_mul, hA_zero p hr, Int.cast_zero, mul_zero]
      · rw [if_neg hr]
        by_cases hp0 : m p = 0
        · simp [hp0]
        · have hpB : p ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp0⟩, hr⟩
          rw [hB_eq p hpB]
    rw [h2, h1]
  have hsplit : ∀ p, m p = (if Reach γ T p then m p else 0) + (if Reach γ T p then 0 else m p) := fun p => by
    split_ifs <;> ring
  have htot := hm k
  rw [← htot]
  have e : ∑ p, m p * ((plaqCoboundary k p : ℤ) : ZMod q)
      = ∑ p, (if Reach γ T p then m p else 0) * ((plaqCoboundary k p : ℤ) : ZMod q)
        + ∑ p, (if Reach γ T p then (0 : ZMod q) else m p) * ((plaqCoboundary k p : ℤ) : ZMod q) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← add_mul, ← hsplit p]
  rw [e, hBsum, add_zero]

end Restrict

/-! ## 4. The connected witness family -/

section Witness

variable (q : ℕ) [Fact q.Prime]

open Classical in
/-- **The connected witness family of the loop**: the plaquette sets in which every plaquette is reached from the
loop and which carry a chain mod `q` with boundary the loop. -/
def connectedWitness (γ : List (Step l)) : Finset (Finset (Site l × Directions)) :=
  Finset.univ.filter fun A => (∀ p ∈ A, Reach γ A p) ∧
    ∃ m : Site l × Directions → ZMod q, (∀ p, p ∉ A → m p = 0) ∧ Bounds q γ m

open Classical in
/-- Reaching inside `T` from the loop is reaching inside the set of the reached plaquettes. -/
theorem reach_reachSet (γ : List (Step l)) (T : Finset (Site l × Directions)) (p : Site l × Directions)
    (hp : Reach γ T p) : Reach γ (T.filter fun p => Reach γ T p) p := by
  classical
  obtain ⟨p₀, hp₀, ht, hr⟩ := hp
  have hp₀R : Reach γ T p₀ := ⟨p₀, hp₀, ht, Relation.ReflTransGen.refl⟩
  refine ⟨p₀, Finset.mem_filter.mpr ⟨hp₀, hp₀R⟩, ht, ?_⟩
  -- every plaquette on the path is reached
  have key : ∀ b, Relation.ReflTransGen (fun a b => a ∈ T ∧ b ∈ T ∧ Shares a b) p₀ b →
      Relation.ReflTransGen (fun a b => a ∈ T.filter (fun p => Reach γ T p) ∧
        b ∈ T.filter (fun p => Reach γ T p) ∧ Shares a b) p₀ b := by
    intro b hb
    induction hb with
    | refl => exact Relation.ReflTransGen.refl
    | tail hab hbc ih =>
      rename_i a c
      refine ih.tail ⟨Finset.mem_filter.mpr ⟨hbc.1, ⟨p₀, hp₀, ht, hab⟩⟩,
        Finset.mem_filter.mpr ⟨hbc.2.1, ⟨p₀, hp₀, ht, hab.tail hbc⟩⟩, hbc.2.2⟩
  exact key p hr

/-- **The connected witness family is a witness family** for every closed loop, with `ω` a primitive `q`-th root. -/
theorem spanWitness_connected {ω : ℂ} (hω : ∀ j : ℤ, ω ^ j = 1 → (q : ℤ) ∣ j) (γ : List (Step l)) :
    SpanWitness (l := l) ω q γ (connectedWitness q γ) := by
  classical
  intro S
  by_cases hS : ∃ m : Site l × Directions → ZMod q, (∀ p, p ∉ S → m p = 0) ∧ Bounds q γ m
  · obtain ⟨m, hmS, hm⟩ := hS
    set T := Finset.univ.filter fun p => m p ≠ 0 with hT
    set A := T.filter fun p => Reach γ T p with hA
    left
    refine ⟨A, ?_, ?_⟩
    · rw [connectedWitness, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun p hp => ?_, ⟨fun p => if Reach γ T p then m p else 0, fun p hp => ?_,
        bounds_restrict q γ m hm⟩⟩
      · exact reach_reachSet γ T p (Finset.mem_filter.mp hp).2
      · dsimp only
        rw [if_neg]
        intro hr
        apply hp
        have hpT : p ∈ T := by
          obtain ⟨p₀, hp₀, -, hr'⟩ := hr
          rcases Relation.ReflTransGen.cases_tail hr' with h | ⟨b, -, hb⟩
          · exact h ▸ hp₀
          · exact hb.2.1
        exact Finset.mem_filter.mpr ⟨hpT, hr⟩
    · intro p hp
      have hpT := (Finset.mem_filter.mp hp).1
      have hm0 : m p ≠ 0 := (Finset.mem_filter.mp hpT).2
      by_contra hpS
      exact hm0 (hmS p hpS)
  · right
    obtain ⟨k, hk, hγ⟩ := separate_of_not_bounds q S γ hS
    exact ⟨k, hk, fun h1 => hγ (hω _ h1)⟩

/-- **Every closed loop is bounded by its connected witnesses at strong coupling**:
`|⟨W(γ)⟩| ≤ Σ_{A ∈ connectedWitness} (e^{2β} − 1)^{|A|}`, for every gauge group with a scalar centre element of prime
order `q` whose phase `ω` is a primitive `q`-th root of unity. -/
theorem wilson_le_connected (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsMulLeftInvariant]
    {β : ℝ} (hβ : 0 < β) {z : g.image} {ω : ℂ} (hz : IsScalar z ω) (hzq : z ^ q = 1)
    (hω : ∀ j : ℤ, ω ^ j = 1 → (q : ℤ) ∣ j) (γ : List (Step l)) :
    ‖∫ U, wilsonLoop U γ ∂wilsonLaw g l β haar‖
      ≤ ∑ A ∈ connectedWitness (l := l) q γ, (Real.exp (2 * β) - 1) ^ A.card :=
  wilson_le_witness haar hβ hz hzq γ _ (spanWitness_connected q hω γ)

end Witness

end YangMills.StrongConfinement
