import YMGap.WindowGap
import YMGap.ConstructedPhases

/-!
# The class route through the window door: uniform clustering gives the window bounds (2026-11-23)

Tom, 2026-11-23: "and is this all with the Iwasawa towers", "Yes, check it", "Build it".

## Where the class route lands

The tower route (`IcosianTower`, `IcosianEveryLevel`, row B4ᵗ) reaches the terminal through
`ClassTimeInput ⟹ ReferenceGapAbove`, the descent (`ProjectedInputRef`, `ConditionalInput`), and
`ConstructedUniformClustering`: lattice clustering of the constructed family, `ClustersUniformly`. It never passed
through the room's semigroup, so it did not meet the window door (`WindowGap`). This file joins them.

## The argument

On the room of a `Final` (the Osterwalder–Schrader space of the mixed table):
* `ClustersUniformly` gives time clustering of the mixed state (`hierarchy_timeClusters`), and with it, for a word
  vector `p` at strictly increasing positive times, `|⟨p, E(t) p⟩ − |⟨Ω, p⟩|²| ≤ K e^{−Δt}` for large `t`
  (`ConstructedPhases.heat_plant_bound`) and `⟨p, Π p⟩ = |⟨Ω, p⟩|²`, `Π` the ground projection (the limit of the
  same, `tendsto_heat_plant`, against `Semigroup.emerges`).
* For the part `p − Π p` off the ground space, `⟨p − Π p, E(t)(p − Π p)⟩ = ⟨p, E(t) p⟩ − ⟨p, Π p⟩`
  (`inner_offGround`): `E(t)` fixes `Π p` and is symmetric. So the off-ground parts of the word vectors, and their
  complex multiples, have the window bounds (`windows_offGround`), with the constant `|c|² |K|`.
* The word vectors at strictly increasing positive times are total (`YM.EveryPhase.plant_mem_of_ordered` and the
  density of the Gram construction), so their off-ground parts are dense off the ground space (`dense_offGround`).

## What is here

* **`WindowAt F`**: the window bounds on the room of one `Final` (the body of `WindowGap.WindowGapInput`).
* **`windowAt_of_clustersUniformly`**: uniform clustering of the family gives `WindowAt F`, at the same rate.
* **`ConstructedWindows`**: the window bounds at the `Final`s of the constructed family, in the shape of
  `ConstructedUniformClustering`. **`constructedWindows_of_uniform`**: uniform clustering gives it.
  **`jointExistenceWithGap_of_constructedWindows`**: the terminal from it, through `WindowGap.hasMassGap_of_windows`.
  **`constructedWindows_of_windowGap`**: `WindowGapInput` gives it too.

So both routes now pass through the window bounds: `OneScaleGap ⟹ WindowGapInput ⟹ ConstructedWindows` and
`ConstructedUniformClustering ⟹ ConstructedWindows`, then the terminal. Nothing open is supplied: the class route
still asks `ClassTimeInput` and the descent.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.ClusterWindows

open YM YM.Spec YM.OPE YM.OPE.Orbits YM.Boundary
open Function Set MeasureTheory Filter
open scoped Topology NNReal InnerProductSpace ComplexConjugate

/-! ## 1. The off-ground part of a vector -/

section chamber

variable {G : YM.Gauge} {C : YM.Family G} {S : YM.Table C.book} {V : YM.OS.Chamber S YM.timeAxis}

/-- **The Gram value of the off-ground part**: `⟨p − Πp, E(t)(p − Πp)⟩ = ⟨p, E(t) p⟩ − ⟨p, Πp⟩`. -/
lemma inner_offGround (t : ℝ≥0) (p : V.H) :
    inner ℂ (p - V.flow.orth p) (V.flow.E t (p - V.flow.orth p))
      = inner ℂ p (V.flow.E t p) - inner ℂ p (V.flow.orth p) := by
  have hE : V.flow.E t (V.flow.orth p) = V.flow.orth p := E_orth t p
  have h1 : inner ℂ (V.flow.orth p) (V.flow.E t p) = inner ℂ (V.flow.orth p) p := by
    rw [← V.flow.swing, hE]
  have hidem : V.flow.ground.starProjection (V.flow.orth p) = V.flow.orth p := orth_orth p
  have h3 : inner ℂ p (V.flow.orth p) = inner ℂ (V.flow.orth p) (V.flow.orth p) := by
    have h := Submodule.inner_starProjection_left_eq_right (K := V.flow.ground) p (V.flow.orth p)
    rw [hidem] at h
    exact h.symm
  have h2 : inner ℂ (V.flow.orth p) p = inner ℂ (V.flow.orth p) (V.flow.orth p) :=
    (Submodule.inner_starProjection_left_eq_right (K := V.flow.ground) p p).trans h3
  rw [map_sub, hE, inner_sub_left, inner_sub_right, inner_sub_right, h1, h2, h3]
  ring

/-- The off-ground part is off the ground space. -/
lemma orth_offGround (p : V.H) : V.flow.orth (p - V.flow.orth p) = 0 := by
  rw [map_sub, orth_orth, sub_self]

end chamber

/-! ## 2. Uniform clustering gives the window bounds on the room -/

section main

variable {g : GaugeGroup} {C : Family g.core} {p : Extraction.Order} {S : Table C.book}
variable (F : Final C p S) (Q : Reader F.sector.derivatives F.sector.turns F.room.kernel.spin)

/-- **The window bounds on the room of one `Final`** (the body of `WindowGap.WindowGapInput`). -/
def WindowAt : Prop :=
  ∃ (G : Set F.α.room.H) (Δ : ℝ), 0 < Δ ∧
    (∀ v : F.α.room.H, F.α.room.flow.orth v = 0 → v ∈ closure (Submodule.span ℝ G : Set F.α.room.H)) ∧
    ∀ ψ ∈ G, ∀ δ > 0, ∃ K : ℝ, ∀ T₀ : ℝ, ∃ T₁ ≥ T₀, ∀ t ∈ Icc T₁ (2 * T₁),
      (inner ℂ ψ (F.α.room.flow.E (Real.toNNReal t) ψ)).re ≤ K * Real.exp (-((Δ - δ) * t))

/-- `WindowGapInput` is `WindowAt` at every `Final`. -/
theorem windowGapInput_iff : WindowGap.WindowGapInput ↔
    ∀ (g : GaugeGroup), g.IsSimple → ∀ (C : YM.Family g.core) (o : Extraction.Order) (S : Table C.book)
      (F : Final C o S), WindowAt F := Iff.rfl

/-- The off-ground parts of the word vectors at strictly increasing positive times, and their complex multiples. -/
def offGroundWords : Set F.α.room.H :=
  {u | ∃ (c : ℂ) (n : ℕ) (a : Fin n → S.Tag) (x : Fin n → Spacetime) (hx : Hierarchy.FutureOrdered x),
    u = c • (F.α.room.GNS.plant (futureWord a x hx) - F.α.room.flow.orth (F.α.room.GNS.plant (futureWord a x hx)))}

/-- The real span of `offGroundWords` is closed under complex multiples. -/
lemma smul_mem_span (c : ℂ) {u : F.α.room.H} (hu : u ∈ Submodule.span ℝ (offGroundWords F)) :
    c • u ∈ Submodule.span ℝ (offGroundWords F) := by
  induction hu using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨c', n, a, x, hx, rfl⟩ := hv
    exact Submodule.subset_span ⟨c * c', n, a, x, hx, by rw [smul_smul]⟩
  | zero => simp
  | add u v _ _ hu hv => rw [smul_add]; exact add_mem hu hv
  | smul r u _ hu =>
    rw [show c • (r • u) = r • (c • u) from smul_comm c r u]
    exact Submodule.smul_mem _ r hu

/-- **The off-ground parts of the word vectors are dense off the ground space.** -/
theorem dense_offGround (v : F.α.room.H) (hv : F.α.room.flow.orth v = 0) :
    v ∈ closure (Submodule.span ℝ (offGroundWords F) : Set F.α.room.H) := by
  set W : Submodule ℂ F.α.room.H := Submodule.span ℂ {u | ∃ (n : ℕ) (a : Fin n → S.Tag) (x : Fin n → Spacetime)
    (hx : Hierarchy.FutureOrdered x), u = F.α.room.GNS.plant (futureWord a x hx)} with hW
  have hs := F.room.kernel.laws.toSymmetric
  -- every vector of the Gram space is in the closure of `W`
  have hplants : ∀ b : YM.OS.Future C.book YM.timeAxis, F.α.room.GNS.plant b ∈ W.topologicalClosure := by
    intro b
    refine YM.EveryPhase.plant_mem_of_ordered (S := S) hs F.room.kernel.smooth (fun _ => le_rfl)
      W.isClosed_topologicalClosure (fun n a x hx hmono => ?_) b
    have hfo : Hierarchy.FutureOrdered x.ofLp := ⟨fun i => hx.2 i, hmono⟩
    exact W.le_topologicalClosure (Submodule.subset_span ⟨n, a, x.ofLp, hfo, rfl⟩)
  have hall : ∀ w : F.α.room.H, w ∈ W.topologicalClosure := by
    have hle : Submodule.span ℂ (Set.range F.α.room.GNS.plant) ≤ W.topologicalClosure :=
      Submodule.span_le.mpr (by rintro _ ⟨b, rfl⟩; exact hplants b)
    intro w
    have hw : w ∈ closure (Submodule.span ℂ (Set.range F.α.room.GNS.plant) : Set F.α.room.H) := F.α.room.GNS.dense w
    exact closure_minimal (fun z hz => hle hz) W.isClosed_topologicalClosure hw
  -- project off the ground space
  let Pm : F.α.room.H →L[ℂ] F.α.room.H := ContinuousLinearMap.id ℂ F.α.room.H - F.α.room.flow.orth
  have hPm : ∀ w, Pm w = w - F.α.room.flow.orth w := fun w => rfl
  have hPW : ∀ w ∈ W, Pm w ∈ Submodule.span ℝ (offGroundWords F) := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨n, a, x, hx, rfl⟩ := hu
      exact Submodule.subset_span ⟨1, n, a, x, hx, by rw [one_smul, hPm]⟩
    | zero => simp
    | add u w _ _ hu hw => rw [map_add]; exact add_mem hu hw
    | smul c u _ hu => rw [map_smul]; exact smul_mem_span F c hu
  have hvW : v ∈ closure (W : Set F.α.room.H) := by
    rw [← Submodule.topologicalClosure_coe]
    exact hall v
  have hPv : Pm v = v := by rw [hPm, hv, sub_zero]
  rw [← hPv]
  have h1 : Pm v ∈ closure (Pm '' (W : Set F.α.room.H)) := image_closure_subset_closure_image Pm.continuous ⟨v, hvW, rfl⟩
  exact closure_mono (by rintro _ ⟨w, hw, rfl⟩; exact hPW w hw) h1

include Q in
/-- **Uniform clustering gives the window bounds on the off-ground word vectors.** -/
theorem windows_offGround {Δ : ℝ} (hΔ : 0 < Δ) (h : (wilsonFamily C).ClustersUniformly Δ) :
    ∀ ψ ∈ offGroundWords F, ∀ δ > 0, ∃ K : ℝ, ∀ T₀ : ℝ, ∃ T₁ ≥ T₀, ∀ t ∈ Icc T₁ (2 * T₁),
      (inner ℂ ψ (F.α.room.flow.E (Real.toNNReal t) ψ)).re ≤ K * Real.exp (-((Δ - δ) * t)) := by
  have hcl := hierarchy_timeClusters F Q h
  rintro _ ⟨c, n, a, x, hx, rfl⟩ δ hδ
  set P := F.α.room.GNS.plant (futureWord a x hx) with hP
  obtain ⟨K, t₀, hK⟩ := heat_plant_bound F Q hcl a x hx
  -- `⟨P, ΠP⟩ = |⟨Ω, P⟩|²`
  have hip : inner ℂ P (F.α.room.flow.orth P) = conj (inner ℂ F.α.room.omega P) * inner ℂ F.α.room.omega P :=
    tendsto_nhds_unique (tendsto_const_nhds.inner (F.α.room.flow.emerges P)) (tendsto_heat_plant F Q hΔ hcl a x hx)
  refine ⟨‖c‖ ^ 2 * |K|, fun T₀ => ⟨max T₀ (max t₀ 0), le_max_left _ _, fun t ht => ?_⟩⟩
  have ht0 : 0 ≤ t := (le_max_right _ _).trans ((le_max_right _ _).trans ht.1)
  have htt : t₀ ≤ t := (le_max_left _ _).trans ((le_max_right _ _).trans ht.1)
  have hcoe : ((Real.toNNReal t : ℝ≥0) : ℝ) = t := Real.coe_toNNReal t ht0
  have hb := hK (Real.toNNReal t) (by rw [hcoe]; exact htt)
  rw [hcoe] at hb
  have hval : inner ℂ (c • (P - F.α.room.flow.orth P)) (F.α.room.flow.E (Real.toNNReal t) (c • (P - F.α.room.flow.orth P)))
      = conj c * c * (inner ℂ P (F.α.room.flow.E (Real.toNNReal t) P)
          - conj (inner ℂ F.α.room.omega P) * inner ℂ F.α.room.omega P) := by
    rw [map_smul, inner_smul_left, inner_smul_right, inner_offGround, hip]
    ring
  have hnorm : ‖conj c * c‖ = ‖c‖ ^ 2 := by rw [norm_mul, RCLike.norm_conj, sq]
  have hexp : Real.exp (-Δ * t) ≤ Real.exp (-((Δ - δ) * t)) := Real.exp_le_exp.mpr (by nlinarith)
  calc (inner ℂ (c • (P - F.α.room.flow.orth P)) (F.α.room.flow.E (Real.toNNReal t) (c • (P - F.α.room.flow.orth P)))).re
      ≤ ‖inner ℂ (c • (P - F.α.room.flow.orth P)) (F.α.room.flow.E (Real.toNNReal t) (c • (P - F.α.room.flow.orth P)))‖ :=
        Complex.re_le_norm _
    _ = ‖c‖ ^ 2 * ‖inner ℂ P (F.α.room.flow.E (Real.toNNReal t) P) - conj (inner ℂ F.α.room.omega P) * inner ℂ F.α.room.omega P‖ := by
        rw [hval, norm_mul, hnorm]
    _ ≤ ‖c‖ ^ 2 * (|K| * Real.exp (-Δ * t)) := by
        refine mul_le_mul_of_nonneg_left (hb.trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_right (le_abs_self K) (Real.exp_pos _).le
    _ ≤ ‖c‖ ^ 2 * (|K| * Real.exp (-((Δ - δ) * t))) := by
        gcongr
    _ = ‖c‖ ^ 2 * |K| * Real.exp (-((Δ - δ) * t)) := by ring

include Q in
/-- **Uniform clustering of the family gives the window bounds on the room of every `Final` on it**, at the same
rate. -/
theorem windowAt_of_clustersUniformly {Δ : ℝ} (hΔ : 0 < Δ) (h : (wilsonFamily C).ClustersUniformly Δ) :
    WindowAt F :=
  ⟨offGroundWords F, Δ, hΔ, dense_offGround F, windows_offGround F Q hΔ h⟩

end main

/-! ## 3. Both routes through the window bounds -/

/-- **The window bounds at the constructed family** (open), in the shape of `ConstructedUniformClustering`. -/
def ConstructedWindows : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∃ C : Family g.core, WilsonRegularity (wilsonFamily C) ∧
    ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧
      ∃ (o : Extraction.Order) (S : Table C.book) (F : Final C o S)
        (Q : Reader F.sector.derivatives F.sector.turns F.room.kernel.spin),
        (hierarchy F Q).Properties (p ∘ q) ∧ WindowAt F

/-- **Uniform clustering (the class route's end) gives the window bounds.** -/
theorem constructedWindows_of_uniform (h : ConstructedUniformClustering) : ConstructedWindows := by
  intro g hg
  obtain ⟨C, hreg, Δ, hΔ, hcl, horders⟩ := h g hg
  refine ⟨C, hreg, fun p hp => ?_⟩
  obtain ⟨q, hq, o, S, F, Q, hT⟩ := horders p hp
  exact ⟨q, hq, o, S, F, Q, hT, windowAt_of_clustersUniformly F Q hΔ hcl⟩

/-- **The terminal from the window bounds at the constructed family.** -/
theorem jointExistenceWithGap_of_constructedWindows (h : ConstructedWindows) : JointExistenceWithGap := by
  intro g hg
  obtain ⟨C, hreg, horders⟩ := h g hg
  refine ⟨wilsonFamily C, hreg, fun p hp => ?_⟩
  obtain ⟨q, hq, o, S, F, Q, hT, G, Δ, hΔ, hdense, hwin⟩ := horders p hp
  obtain ⟨Δ', hΔ'⟩ := WindowGap.hasMassGap_of_windows F Q hT G hΔ hdense hwin
  exact ⟨q, hq, hierarchy F Q, hT, Δ', hΔ'⟩

/-- **`WindowGapInput` gives the window bounds at the constructed family.** -/
theorem constructedWindows_of_windowGap (h : WindowGap.WindowGapInput) : ConstructedWindows := by
  intro g hg
  obtain ⟨C, -, -, hreg, orders⟩ := YangMills.constructed.{0, 0} g hg 1 zero_lt_one
  refine ⟨C, hreg, fun p hp => ?_⟩
  obtain ⟨q, S, F, L, Q, M, X, core, -⟩ := orders ⟨.full, ⟨p, hp⟩⟩
  exact ⟨q.per, q.per.monotone, _, S, F, Q, core, h g hg C _ S F⟩

end YangMills.ClusterWindows
