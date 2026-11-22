import YMGap.TwoStageDescent
import YM.Corona.Spend

/-!
# The locality of the descent, from the locality of one step (2026-11-22)

Tom, 2026-11-22: "Descent locality" (the second stage of `TwoStageDescent`: the descent from the level `j₀` where
their `Rolling` stops down to level `0`).

**The input, one step.** `StepLocal A κ` (open): one step of the descent, the conditional expectation given the
level-`m` field of a bounded measurable function of the level-`(m + 1)` field that reads only the sites of a set `X`, is
within `B K e^{−κ r}` of a function of the level-`m` field bounded by the same `B` that reads only the sites within
lattice separation `r` (level `m`) of the parents of `X`; uniformly in the level, the cutoff and the volume. This is a
statement about one block-spin step at one scale: the decay of correlations of the fluctuation field given the coarse
field. Their library bounds the effective action of each step (`History.Selected.represents`); it has no such
statement.

**What is proved.**
* `halo_image_parent`: with block factor at least `3`, the `r`-halo of the parents of the `ρ`-halo of `X` lies in the
  `(⌊ρ/3⌋ + 1 + r)`-halo of the parents of `X` (their `Corona.foreshorten`).
* `carry`: a set of sites of level `j` carried down to level `0` by the parent maps. `radius`: the radius after `j`
  steps; `radius_le`: it is at most `max ρ (2 (1 + r))`, whatever `j`.
* **`descent_local_of_step`**: under `StepLocal`, for every number `j` of levels, every cutoff and volume: if a bounded
  measurable `Φ` at level `j` is within `ε` of a function bounded by `B` that reads only the `ρ`-halo of `X`, then its
  descent to level `0` is within `ε + j B K e^{−κ r}` of a function bounded by `B` that reads only the
  `max ρ (2(1 + r))`-halo of `X` carried to level `0`. At level `0` the mesh is `1`, so the radius is physical.
* **`insertions_local_of_step`**: with `TwoStageDescent.condDown_insertions_split`: for their `Rolling` down to level
  `i`, if the readout of a group at level `i` is within `ε` of a function bounded by `B` reading only the `ρ`-halo of
  `X`, the level-`0` conditional expectation of the product of the insertions is within `‖c‖ (ε + i B K e^{−κ r})` of
  `c` times such a function at level `0` (`c` the inverse scaling factor of the top stage).

**What it changes.** The second stage of `DescentLocal` at level `0` is reduced to the locality of one step,
`StepLocal`. The tail grows linearly in the number of levels `j₀(η)`; `DescentLocal` lets its constants depend on the
shape, so that is allowed. Still open: `StepLocal` itself; the first stage at fields with flags; the geometry from the
carried set to the group's physical position.
-/

set_option autoImplicit false
noncomputable section

namespace YM.RG.History

open MeasureTheory Filter
open Lattice Wilson

variable {G : Gauge} (A : History G)

/-! ## 1. The one-step input -/

/-- **One step of the descent is local up to tails (open).** The conditional expectation, given the level-`m` field,
of a bounded measurable function of the level-`(m + 1)` field reading only the sites of `X` is within `B K e^{−κ r}`
of a function of the level-`m` field, bounded by the same `B`, reading only the sites within lattice separation `r` of
the parents of `X`; uniformly in the level, the cutoff and the volume. -/
def StepLocal (κ : ℝ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ (N p m : ℕ), m < N → ∀ (X : Finset (Site (A.S.side (m + 1) p)))
    (Φ : Config G (A.S.side (m + 1) p) → ℂ) (B : ℝ), Measurable Φ → (∀ U, ‖Φ U‖ ≤ B) →
    LocalOn (X : Set (Site (A.S.side (m + 1) p))) Φ → ∀ r : ℕ,
    ∃ Ψ : Config G (A.S.side m p) → ℂ, Measurable Ψ ∧ (∀ V, ‖Ψ V‖ ≤ B) ∧
      LocalOn ((halo r (X.image (A.levels.clock.op m p).ratio.parent) : Finset (Site (A.S.side m p))) :
        Set (Site (A.S.side m p))) Ψ ∧
      ∀ V, ‖A.condC N p m Φ V - Ψ V‖ ≤ B * K * Real.exp (-(κ * r))

/-! ## 2. Geometry of one step -/

omit A in
/-- **The parents of a halo lie in a halo of the parents**, with block factor at least `3`. -/
theorem halo_image_parent {c f : Side} (q : Ratio c f) (h3 : 3 ≤ q.count.val) (X : Finset (Site f))
    (ρ r : ℕ) : halo r ((halo ρ X).image q.parent) ⊆ halo (ρ / 3 + 1 + r) (X.image q.parent) := by
  intro y hy
  obtain ⟨z, hz, hzy⟩ := halo_spec.mp hy
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨x, hx, hxw⟩ := halo_spec.mp hw
  rw [halo_spec]
  refine ⟨q.parent x, Finset.mem_image_of_mem _ hx, ?_⟩
  have hf := Corona.foreshorten q x w
  have hc : 0 < q.count.val := by omega
  have h1 : separation (q.parent x) (q.parent w) ≤ ρ / 3 + 1 := by
    have h2 : q.count.val * separation (q.parent x) (q.parent w) ≤ ρ + q.count.val := by omega
    have hmod := Nat.mod_lt ρ hc
    have hdm := Nat.div_add_mod ρ q.count.val
    have hlt : q.count.val * separation (q.parent x) (q.parent w) < q.count.val * (ρ / q.count.val + 2) := by
      rw [mul_add]; omega
    have h3' := Nat.lt_of_mul_lt_mul_left hlt
    have h5 : ρ / q.count.val ≤ ρ / 3 := Nat.div_le_div_left h3 (by norm_num)
    omega
  have ht := separation_triangle (q.parent x) (q.parent w) y
  omega

/-! ## 3. Carrying a set down the levels -/

/-- A set of sites of level `j` carried down to level `0` by the parent maps. -/
def carry (p : ℕ) : (j : ℕ) → Finset (Site (A.S.side (0 + j) p)) → Finset (Site (A.S.side 0 p))
  | 0, X => X
  | j + 1, X => carry p j (X.image (A.levels.clock.op (0 + j) p).ratio.parent)

/-- The radius after `j` steps of the descent, each adding `r` and one block. -/
def radius (r : ℕ) : ℕ → ℕ → ℕ
  | 0, ρ => ρ
  | j + 1, ρ => radius r j (ρ / 3 + 1 + r)

/-- **The radius stays bounded, whatever the number of steps**: at most `max ρ (2 (1 + r))`. -/
theorem radius_le (r : ℕ) : ∀ j ρ, radius r j ρ ≤ max ρ (2 * (1 + r)) := by
  intro j
  induction j with
  | zero => intro ρ; exact le_max_left _ _
  | succ j ih =>
    intro ρ
    refine (ih (ρ / 3 + 1 + r)).trans ?_
    by_cases hρ : ρ / 3 ≤ 1 + r
    · exact max_le (by omega) (le_max_right _ _)
    · have : ρ / 3 + 1 + r ≤ ρ := by omega
      exact max_le (this.trans (le_max_left _ _)) (le_max_right _ _)

/-! ## 4. The descent over many levels -/

/-- **The descent is local over any number of levels, from the locality of one step.** If a bounded measurable `Φ` at
level `j` is within `ε` of a function bounded by `B` reading only the `ρ`-halo of `X`, its descent to level `0` is
within `ε + j B K e^{−κ r}` of a function bounded by `B` reading only the `max ρ (2(1 + r))`-halo of `X` carried to
level `0`. -/
theorem descent_local_of_step (h : A.Selected) {κ : ℝ} (hS : A.StepLocal κ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (N p j : ℕ), j ≤ N → ∀ (X : Finset (Site (A.S.side (0 + j) p))) (ρ r : ℕ)
      (Φ Φ' : Config G (A.S.side (0 + j) p) → ℂ) (ε M B : ℝ),
      Measurable Φ → (∀ U, ‖Φ U‖ ≤ M) → Measurable Φ' → (∀ U, ‖Φ' U‖ ≤ B) →
      LocalOn ((halo ρ X : Finset _) : Set (Site (A.S.side (0 + j) p))) Φ' → (∀ U, ‖Φ U - Φ' U‖ ≤ ε) →
      ∃ Ψ : Config G (A.S.side 0 p) → ℂ, Measurable Ψ ∧ (∀ V, ‖Ψ V‖ ≤ B) ∧
        LocalOn ((halo (max ρ (2 * (1 + r))) (A.carry p j X) : Finset _) : Set (Site (A.S.side 0 p))) Ψ ∧
        ∀ V, ‖A.condDown N p 0 j Φ V - Ψ V‖ ≤ ε + j * (B * K * Real.exp (-(κ * r))) := by
  obtain ⟨K, hK, hS⟩ := hS
  refine ⟨K, hK, fun N p j => ?_⟩
  induction j with
  | zero =>
    intro _ X ρ r Φ Φ' ε M B _ _ hΦ' hB hloc hε
    refine ⟨Φ', hΦ', hB, fun U V hUV => hloc U V (agrees_mono hUV ?_), fun V => ?_⟩
    · exact Finset.coe_subset.mpr (Corona.halo_mono (le_max_left _ _) subset_rfl)
    · show ‖Φ V - Φ' V‖ ≤ ε + ((0 : ℕ) : ℝ) * (B * K * Real.exp (-(κ * r)))
      simp only [Nat.cast_zero, zero_mul, add_zero]
      exact hε V
  | succ j ih =>
    intro hjN X ρ r Φ Φ' ε M B hΦ hM hΦ' hB hloc hε
    have hm : 0 + j < N := by omega
    -- the top step on the approximant
    obtain ⟨Ψ₁, hΨ₁, hB₁, hloc₁, he₁⟩ := hS N p (0 + j) hm (halo ρ X) Φ' B hΦ' hB hloc r
    -- the top step on the difference
    have hd : ∀ V, ‖A.condC N p (0 + j) Φ V - A.condC N p (0 + j) Φ' V‖ ≤ ε := fun V => by
      rw [← A.condC_sub h hm hΦ hΦ' hM hB V]
      exact A.condC_norm_le h hm (hΦ.sub hΦ') hε V
    have hε₁ : ∀ V, ‖A.condC N p (0 + j) Φ V - Ψ₁ V‖ ≤ ε + B * K * Real.exp (-(κ * r)) := fun V => by
      have := norm_sub_le_norm_sub_add_norm_sub (A.condC N p (0 + j) Φ V) (A.condC N p (0 + j) Φ' V) (Ψ₁ V)
      linarith [hd V, he₁ V]
    -- the geometry of the step
    have h3 : 3 ≤ (A.levels.clock.op (0 + j) p).ratio.count.val := A.levels.clock.schedule.block_large (0 + j)
    have hsub := halo_image_parent (A.levels.clock.op (0 + j) p).ratio h3 X ρ r
    have hloc₁' : LocalOn ((halo (ρ / 3 + 1 + r) (X.image (A.levels.clock.op (0 + j) p).ratio.parent) :
        Finset _) : Set (Site (A.S.side (0 + j) p))) Ψ₁ :=
      fun U V hUV => hloc₁ U V (agrees_mono hUV (Finset.coe_subset.mpr hsub))
    -- the remaining levels
    obtain ⟨Ψ, hΨ, hBΨ, hlocΨ, heΨ⟩ := ih (by omega) (X.image (A.levels.clock.op (0 + j) p).ratio.parent)
      (ρ / 3 + 1 + r) r (A.condC N p (0 + j) Φ) Ψ₁ (ε + B * K * Real.exp (-(κ * r))) M B
      (A.condC_measurable h hm hΦ) (A.condC_norm_le h hm hΦ hM) hΨ₁ hB₁ hloc₁' hε₁
    refine ⟨Ψ, hΨ, hBΨ, fun U V hUV => hlocΨ U V (agrees_mono hUV ?_), fun V => ?_⟩
    · refine Finset.coe_subset.mpr (Corona.halo_mono ?_ subset_rfl)
      have h1 := radius_le r 1 ρ
      simp only [radius] at h1
      exact max_le (h1.trans (le_refl _)) (le_max_right _ _)
    · show ‖A.condDown N p 0 j (A.condC N p (0 + j) Φ) V - Ψ V‖ ≤ _
      refine (heΨ V).trans (le_of_eq ?_)
      push_cast
      ring

end YM.RG.History

namespace YM.Multi

open RG Wilson Lattice Marker MeasureTheory Filter

variable {G : Gauge} {V : Type} [Fintype V] [DecidableEq V] {R : Census V} {C : Family G}
  {d p k i : ℕ} {v : V → C.label d} {o : ∀ j, V → Site (C.side j p)} {D : ∀ j, Roll C R p j}

/-- **The level-`0` conditional expectation of a group of insertions is local up to tails, from the locality of one
step**: for their `Rolling` down to level `i`, if the readout of the group at level `i` is within `ε` of a function
bounded by `B` reading only the `ρ`-halo of `X`, then the level-`0` conditional expectation of the product of the
insertions is within `‖c‖ (ε + i B K e^{−κ r})` of `c` times a function bounded by `B` reading only the
`max ρ (2(1 + r))`-halo of `X` carried to level `0`, where `c` is the inverse scaling factor of the top stage. -/
theorem insertions_local_of_step (H : C.Makes) {κ : ℝ} (hS : C.path.StepLocal κ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {r : ℕ}, Rolling C R v o k i (0 + (i + r)) D → C.ref d ≤ 0 + (i + r) →
      ∀ (t : R.Mode) (X : Finset (Site (C.side (0 + i) p))) (ρ s : ℕ) (Φ' : Config G (C.side (0 + i) p) → ℂ)
        (ε B : ℝ), Measurable Φ' → (∀ U, ‖Φ' U‖ ≤ B) →
        LocalOn ((halo ρ X : Finset _) : Set (Site (C.side (0 + i) p))) Φ' →
        (∀ U, ‖modeReadout C R D (0 + (i + r)) (0 + i) t U - Φ' U‖ ≤ ε) →
        ∃ Ψ : Config G (C.side 0 p) → ℂ, Measurable Ψ ∧ (∀ V, ‖Ψ V‖ ≤ B) ∧
          LocalOn ((halo (max ρ (2 * (1 + s))) (C.path.carry p i X) : Finset _) : Set (Site (C.side 0 p))) Ψ ∧
          ∀ W, ‖C.path.condDown (0 + (i + r)) p 0 (i + r)
              (fun U => ∏ x ∈ t.val, ((C.S.a (0 + (i + r)) : ℂ) ^ d
                * C.O (0 + (i + r)) p (v x) (o (0 + (i + r)) x) U)) W
            - (scaleTo C d (0 + i) (0 + i + r) ^ t.val.card)⁻¹ * Ψ W‖
            ≤ ‖(scaleTo C d (0 + i) (0 + i + r) ^ t.val.card)⁻¹‖
                * (ε + i * (B * K * Real.exp (-(κ * s)))) := by
  obtain ⟨K, hK, hD⟩ := C.path.descent_local_of_step H.wilson hS
  refine ⟨K, hK, fun {r} hY hx t X ρ s Φ' ε B hΦ' hB hloc hε => ?_⟩
  obtain ⟨hm, M, hM⟩ := modeReadout_regular H hY hx t (j := 0 + i) (by omega) (by omega)
  obtain ⟨Ψ, hΨ, hBΨ, hlocΨ, heΨ⟩ := hD (0 + (i + r)) p i (by omega) X ρ s
    (modeReadout C R D (0 + (i + r)) (0 + i) t) Φ' ε M B hm hM hΦ' hB hloc hε
  refine ⟨Ψ, hΨ, hBΨ, hlocΨ, fun W => ?_⟩
  rw [condDown_insertions_split H hY hx t]
  show ‖(scaleTo C d (0 + i) (0 + i + r) ^ t.val.card)⁻¹
        * C.path.condDown (0 + (i + r)) p 0 i (modeReadout C R D (0 + (i + r)) (0 + i) t) W
      - (scaleTo C d (0 + i) (0 + i + r) ^ t.val.card)⁻¹ * Ψ W‖ ≤ _
  rw [← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_left (heΨ W) (norm_nonneg _)

end YM.Multi
