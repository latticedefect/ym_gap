import YMGap.TimeReflection

/-!
# Shared, positive and negative links on a lattice of even side (2026-11-14)

Second piece of the reflection splitting. On a lattice of side `2 L` the time reflection `t ↦ −t` fixes the two
hyperplanes `t = 0` and `t = L`. This file sorts the links accordingly and shows the sorting is a partition.

## What is here

* `reflectLink`: the link the reflection carries a link to; `reflectLink_involutive`; `reflectConfig_apply`.
* `timeVal`: the time coordinate of a site as a natural number below the side, with its values after reflection
  (`timeVal_reflectSite`, `timeVal_reflect_sub`).
* `IsFixedLink L`: spatial links in the hyperplanes `t = 0` and `t = L`. `IsPosLink L`: time links starting at
  `t < L` and spatial links at `0 < t < L`.
* `reflectLink_of_fixed`: the reflection fixes every shared link.
* `link_trichotomy`, `not_fixed_and_pos`, `not_pos_and_reflect_pos`: every link is shared, positive, or the
  reflection of a positive link, and exactly one of the three.
* `linkEquiv`: the resulting bijection `shared ⊕ (positive ⊕ positive) ≃ links`.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills

variable {g : GaugeGroup} {l : ℕ+}

/-! ## The reflection of links -/

/-- The link the time reflection carries a link to. A time link from `x` goes to the time link starting one
step below the reflected site. -/
def reflectLink (e : Site l × Axis) : Site l × Axis :=
  if e.2 = timeAxis then (reflectSite e.1 - timeStep l, timeAxis) else (reflectSite e.1, e.2)

lemma reflectLink_time (x : Site l) :
    reflectLink (x, timeAxis) = (reflectSite x - timeStep l, timeAxis) := by
  simp [reflectLink]

lemma reflectLink_spatial (x : Site l) {i : Axis} (h : i ≠ timeAxis) :
    reflectLink (x, i) = (reflectSite x, i) := by
  simp [reflectLink, h]

lemma reflectLink_snd (e : Site l × Axis) : (reflectLink e).2 = e.2 := by
  unfold reflectLink
  split_ifs with h
  · exact h.symm
  · rfl

lemma reflectLink_involutive : Function.Involutive (reflectLink (l := l)) := by
  rintro ⟨x, i⟩
  by_cases h : i = timeAxis
  · subst h
    rw [reflectLink_time, reflectLink_time, reflectSite_sub_timeStep, reflectSite_involutive x,
      add_sub_cancel_right]
  · rw [reflectLink_spatial x h, reflectLink_spatial _ h, reflectSite_involutive x]

/-- The reflected configuration reads the reflected link, inverted on time links. -/
lemma reflectConfig_apply (U : Configuration g l) (e : Site l × Axis) :
    reflectConfig U e = if e.2 = timeAxis then (U (reflectLink e))⁻¹ else U (reflectLink e) := by
  obtain ⟨x, i⟩ := e
  by_cases h : i = timeAxis
  · subst h
    simp [reflectConfig, reflectLink]
  · simp [reflectConfig, reflectLink, h]

/-! ## The time coordinate as a number -/

/-- The time coordinate of a site, as a natural number below the side of the lattice. -/
def timeVal (x : Site l) : ℕ := (x timeAxis).val

lemma timeVal_lt (x : Site l) : timeVal x < l.val := ZMod.val_lt _

lemma timeVal_reflectSite (x : Site l) :
    timeVal (reflectSite x) = if timeVal x = 0 then 0 else l.val - timeVal x := by
  unfold timeVal
  rw [reflectSite_time, ZMod.neg_val]
  by_cases h : x timeAxis = 0
  · simp [h]
  · have h0 : (x timeAxis).val ≠ 0 := fun h0 => h ((ZMod.val_eq_zero _).mp h0)
    simp [h, h0]

lemma timeVal_reflect_sub (x : Site l) :
    timeVal (reflectSite x - timeStep l) = l.val - 1 - timeVal x := by
  unfold timeVal
  have hlt := ZMod.val_lt (x timeAxis)
  have hpos : 0 < l.val := l.pos
  have hcoord : (reflectSite x - timeStep l) timeAxis = -(x timeAxis) - 1 := by
    simp [reflectSite, timeStep]
  have hcast : (-(x timeAxis) - 1 : ZMod l.val)
      = ((l.val - 1 - (x timeAxis).val : ℕ) : ZMod l.val) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), ZMod.natCast_self, ZMod.natCast_zmod_val,
      Nat.cast_one]
    ring
  rw [hcoord, hcast, ZMod.val_natCast_of_lt (by omega)]

/-! ## The three classes -/

/-- Shared links: spatial links in the two hyperplanes the reflection fixes. -/
def IsFixedLink (L : ℕ) (e : Site l × Axis) : Prop :=
  e.2 ≠ timeAxis ∧ (timeVal e.1 = 0 ∨ timeVal e.1 = L)

/-- Positive links: time links starting below `L`, and spatial links strictly between the two hyperplanes. -/
def IsPosLink (L : ℕ) (e : Site l × Axis) : Prop :=
  if e.2 = timeAxis then timeVal e.1 < L else 0 < timeVal e.1 ∧ timeVal e.1 < L

/-- On a lattice of side `2 L`, a site at time `L` is fixed by the reflection, as is a site at time `0`. -/
lemma reflectSite_eq_self {L : ℕ} (hL : l.val = 2 * L) (x : Site l)
    (h : timeVal x = 0 ∨ timeVal x = L) : reflectSite x = x := by
  funext k
  by_cases hk : k = timeAxis
  · subst hk
    rw [reflectSite_time]
    rcases h with h | h
    · have : x timeAxis = 0 := (ZMod.val_eq_zero _).mp h
      rw [this, neg_zero]
    · have hx : x timeAxis = ((L : ℕ) : ZMod l.val) := by
        have := ZMod.natCast_zmod_val (x timeAxis)
        unfold timeVal at h
        rw [h] at this
        exact this.symm
      rw [hx, neg_eq_iff_add_eq_zero, ← Nat.cast_add, ← two_mul, ← hL, ZMod.natCast_self]
  · rw [reflectSite_of_ne x hk]

/-- The reflection fixes every shared link. -/
lemma reflectLink_of_fixed {L : ℕ} (hL : l.val = 2 * L) {e : Site l × Axis} (h : IsFixedLink L e) :
    reflectLink e = e := by
  obtain ⟨x, i⟩ := e
  obtain ⟨hi, ht⟩ := h
  rw [reflectLink_spatial x hi, reflectSite_eq_self hL x ht]

/-- A shared link is not positive. -/
lemma not_fixed_and_pos {L : ℕ} (e : Site l × Axis) : ¬ (IsFixedLink L e ∧ IsPosLink L e) := by
  rintro ⟨⟨hi, ht⟩, hp⟩
  unfold IsPosLink at hp
  rw [if_neg hi] at hp
  omega

/-- A positive link is not the reflection of a positive link. -/
lemma not_pos_and_reflect_pos {L : ℕ} (hL : l.val = 2 * L) (e : Site l × Axis) :
    ¬ (IsPosLink L e ∧ IsPosLink L (reflectLink e)) := by
  obtain ⟨x, i⟩ := e
  have hlt := timeVal_lt x
  rintro ⟨hp, hq⟩
  by_cases hi : i = timeAxis
  · subst hi
    rw [reflectLink_time] at hq
    unfold IsPosLink at hp hq
    simp only [if_true] at hp hq
    rw [timeVal_reflect_sub] at hq
    omega
  · rw [reflectLink_spatial x hi] at hq
    unfold IsPosLink at hp hq
    rw [if_neg hi] at hp hq
    have hp' : 0 < timeVal x ∧ timeVal x < L := hp
    have hq' : 0 < timeVal (reflectSite x) ∧ timeVal (reflectSite x) < L := hq
    rw [timeVal_reflectSite, hL] at hq'
    have hlt' : timeVal x < 2 * L := hL ▸ hlt
    generalize timeVal x = t at hp' hq' hlt'
    split_ifs at hq' <;> omega

/-- **Every link is shared, positive, or the reflection of a positive link.** -/
lemma link_trichotomy {L : ℕ} (hL : l.val = 2 * L) (e : Site l × Axis) :
    IsFixedLink L e ∨ IsPosLink L e ∨ IsPosLink L (reflectLink e) := by
  obtain ⟨x, i⟩ := e
  have hlt := timeVal_lt x
  by_cases hi : i = timeAxis
  · subst hi
    right
    rw [reflectLink_time]
    unfold IsPosLink
    simp only [if_true]
    rw [timeVal_reflect_sub]
    omega
  · rw [reflectLink_spatial x hi]
    by_cases h0 : timeVal x = 0
    · left; exact ⟨hi, Or.inl h0⟩
    · by_cases hLt : timeVal x = L
      · left; exact ⟨hi, Or.inr hLt⟩
      · right
        have hlt' : timeVal x < 2 * L := hL ▸ hlt
        have hr : timeVal (reflectSite x) = 2 * L - timeVal x := by
          rw [timeVal_reflectSite, if_neg h0, hL]
        by_cases hsmall : timeVal x < L
        · left
          show IsPosLink L (x, i)
          unfold IsPosLink
          rw [if_neg hi]
          exact ⟨Nat.pos_of_ne_zero h0, hsmall⟩
        · right
          show IsPosLink L (reflectSite x, i)
          unfold IsPosLink
          rw [if_neg hi]
          show 0 < timeVal (reflectSite x) ∧ timeVal (reflectSite x) < L
          rw [hr]
          generalize timeVal x = t at h0 hLt hlt' hsmall
          omega

/-! ## The bijection with the links -/

/-- The index type of the splitting: shared links, positive links, and a second copy of the positive links for
their reflections. -/
abbrev SplitIndex (l : ℕ+) (L : ℕ) : Type :=
  {e : Site l × Axis // IsFixedLink L e} ⊕ ({e : Site l × Axis // IsPosLink L e} ⊕
    {e : Site l × Axis // IsPosLink L e})

/-- The link an index stands for. -/
def linkOf {L : ℕ} : SplitIndex l L → Site l × Axis
  | Sum.inl f => f.1
  | Sum.inr (Sum.inl p) => p.1
  | Sum.inr (Sum.inr p) => reflectLink p.1

lemma linkOf_bijective {L : ℕ} (hL : l.val = 2 * L) : Function.Bijective (linkOf (l := l) (L := L)) := by
  constructor
  · rintro (f | p | p) (f' | p' | p') h
    · exact congrArg Sum.inl (Subtype.ext h)
    · have h1 : f.1 = p'.1 := h
      have hp : IsPosLink L f.1 := by rw [h1]; exact p'.2
      exact absurd ⟨f.2, hp⟩ (not_fixed_and_pos _)
    · have h1 : f.1 = reflectLink p'.1 := h
      have h2 : f.1 = p'.1 := by
        have := congrArg reflectLink h1
        rwa [reflectLink_of_fixed hL f.2, reflectLink_involutive] at this
      have hp : IsPosLink L f.1 := by rw [h2]; exact p'.2
      exact absurd ⟨f.2, hp⟩ (not_fixed_and_pos _)
    · have h1 : p.1 = f'.1 := h
      have hp : IsPosLink L f'.1 := by rw [← h1]; exact p.2
      exact absurd ⟨f'.2, hp⟩ (not_fixed_and_pos _)
    · exact congrArg (Sum.inr ∘ Sum.inl) (Subtype.ext h)
    · have h1 : p.1 = reflectLink p'.1 := h
      have hq : IsPosLink L (reflectLink p.1) := by
        rw [h1, reflectLink_involutive]; exact p'.2
      exact absurd ⟨p.2, hq⟩ (not_pos_and_reflect_pos hL _)
    · have h1 : reflectLink p.1 = f'.1 := h
      have h2 : p.1 = f'.1 := by
        have := congrArg reflectLink h1
        rwa [reflectLink_involutive, reflectLink_of_fixed hL f'.2] at this
      have hp : IsPosLink L f'.1 := by rw [← h2]; exact p.2
      exact absurd ⟨f'.2, hp⟩ (not_fixed_and_pos _)
    · have h1 : reflectLink p.1 = p'.1 := h
      have hq : IsPosLink L (reflectLink p.1) := by rw [h1]; exact p'.2
      exact absurd ⟨p.2, hq⟩ (not_pos_and_reflect_pos hL _)
    · have h1 : reflectLink p.1 = reflectLink p'.1 := h
      exact congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext (reflectLink_involutive.injective h1))
  · intro e
    rcases link_trichotomy hL e with h | h | h
    · exact ⟨Sum.inl ⟨e, h⟩, rfl⟩
    · exact ⟨Sum.inr (Sum.inl ⟨e, h⟩), rfl⟩
    · exact ⟨Sum.inr (Sum.inr ⟨reflectLink e, h⟩), reflectLink_involutive e⟩

/-- **Shared, positive and reflected-positive links are exactly the links.** -/
def linkEquiv {L : ℕ} (hL : l.val = 2 * L) : SplitIndex l L ≃ Site l × Axis :=
  Equiv.ofBijective linkOf (linkOf_bijective hL)

lemma linkEquiv_apply {L : ℕ} (hL : l.val = 2 * L) (k : SplitIndex l L) : linkEquiv hL k = linkOf k := rfl

end YangMills
