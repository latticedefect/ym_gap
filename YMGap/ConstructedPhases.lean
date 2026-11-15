import YMGap.ConstructedTransfer

/-!
# One phase for the submission's construction, from clustering (2026-11-15)

`Hierarchy.PhasesAgree` (`YMGap/Reduction.lean`) says that every phase has the correlations of the mixed state. It
was part of the open clustering statement. This file proves it for every hierarchy `hierarchy F Q` of the
submission's construction, from clustering of the mixed state, so it is no longer an input.

## The argument

The submission's phases are the characters of an abelian algebra of operators on the ground space of the mixed
theory: the space `D` of vectors fixed by the heat semigroup of the Osterwalder–Schrader space of the mixed table
(`YM/Phase/Mixture.lean`). The correlation of a word in the phase `i` is the value of the character `i` on the
compression to `D` of the word's operator (`Selection.Certificate.chosen`), and the mixed correlation is the
vacuum expectation of that compression (`Spread.insertValue`).

If the mixed state clusters in time, `D` is the vacuum line. For a word `b` at strictly increasing positive times
with vector `v`, `⟪v, e^{−tH} v⟫` is the mixed correlation at the reflected configuration followed by the
configuration moved forward by `t` (`gram_travel_eq_useAt`). Clustering makes it tend to `|⟪Ω, v⟫|²`. Their
`Semigroup.emerges` makes it tend to `⟪v, P_D v⟫`. So `P_D v = ⟪Ω, v⟫ Ω` on these vectors, which are total
(`plant_mem_of_ordered`), hence everywhere. Operators on a line are scalars, so every character of the algebra is
the vacuum expectation.

## What is here

* `reflect_realize`, `gram_air_eq_useAt`, `gram_air_left_eq_useAt`: the inner products of a word's vector with the
  vacuum are the correlations at the configuration and at the reflected configuration.
* `orth_eq_smul_omega`: in a chamber, if `⟪v, e^{−tH} v⟫ → |⟪Ω, v⟫|²` then `P_D v = ⟪Ω, v⟫ Ω`.
* `uniqueHeat_of_orth`: if that holds for the words at strictly increasing positive times, the ground space is the
  vacuum line (`Chamber.UniqueHeat`).
* `heat_plant_bound`, `tendsto_heat_plant`: clustering of the mixed state gives the bound and the limit, for the
  mixed chamber of a `Final`.
* **`uniqueHeat_of_timeClusters`**: clustering of the mixed state at a rate `Δ > 0` makes the vacuum of the mixed
  theory unique.
* `character_eq_ground`, `subsingleton_phases`: with a unique vacuum every character is the vacuum expectation, and
  the space of phases is a single point.
* **`phasesAgree_of_uniqueHeat`**, **`hierarchy_phasesAgree`**: `(wilsonFamily C).ClustersUniformly Δ` with
  `Δ > 0` gives `(hierarchy F Q).PhasesAgree`.
* `ConstructedUniformClustering`, **`jointExistenceWithGap_of_uniformClustering`**: the terminal from uniform
  clustering alone.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills

open YM YM.Spec YM.OPE YM.OPE.Orbits YM.Boundary
open Function Set MeasureTheory Filter
open scoped Topology NNReal InnerProductSpace Matrix.Norms.Frobenius ComplexConjugate

/-! ### The inner products of a word's vector with the vacuum -/

section words

variable {G : YM.Gauge} {L : YM.Register G} {S T : YM.Table L}

/-- The reflected word is the word at the reflected configuration: reversed order, reflected tokens. -/
lemma reflect_realize {n : ℕ} (w : Fin n → L.Token) (x : Fin n → Spacetime) :
    YM.Word.reflect (YM.Word.realize w (WithLp.toLp 2 x : YM.Points n)) YM.timeAxis
      = YM.Word.realize (fun i => L.reflectedToken YM.timeAxis (w i.rev))
          (WithLp.toLp 2 (Hierarchy.reflected x) : YM.Points n) := by
  rw [YM.Word.reflectedPoint]
  unfold YM.Word.realize
  rw [reverse_ofFn_rev, List.map_ofFn]
  congr 1
  funext i
  exact Prod.ext (move_reflect_timeAxis _) rfl

/-- The Gram kernel of a word with the empty word is the correlation at the reflected configuration. -/
lemma gram_air_eq_useAt (hs : T.Symmetric) (hr : T.respects S) {n : ℕ} (a : Fin n → S.Tag)
    (x : Fin n → Spacetime) (hx : Hierarchy.FutureOrdered x) :
    T.gram YM.timeAxis (futureWord a x hx).val (YM.OS.air (L := L) YM.timeAxis).val
      = S.useAt T (WithLp.toLp 2 (Hierarchy.reflected x) : YM.Points n) (fun i => starTag (a i.rev)) := by
  have hconf : (WithLp.toLp 2 (Hierarchy.reflected x) : YM.Points n) ∈ YM.conf n :=
    Hierarchy.injective_of_strictMono_time hx.strictMono_reflected
  have htags : (fun i => starTag (a i.rev) : Fin n → S.Tag)
      = S.classTokens ∘ fun i => L.reflectedToken YM.timeAxis (quoteTag (a i.rev)) := rfl
  rw [htags, S.at_project T hs hr hconf, ← YM.Table.readAt,
    ← reflect_realize (L := L) (fun i => quoteTag (a i)) x]
  show T.expect (YM.Word.reflect (futureWord a x hx).val YM.timeAxis ++ []) = _
  rw [List.append_nil]
  rfl

/-- The Gram kernel of the empty word with a word is the correlation at the configuration. -/
lemma gram_air_left_eq_useAt (hs : T.Symmetric) (hr : T.respects S) {n : ℕ} (a : Fin n → S.Tag)
    (x : Fin n → Spacetime) (hx : Hierarchy.FutureOrdered x) :
    T.gram YM.timeAxis (YM.OS.air (L := L) YM.timeAxis).val (futureWord a x hx).val
      = S.useAt T (WithLp.toLp 2 x : YM.Points n) a := by
  have hconf : (WithLp.toLp 2 x : YM.Points n) ∈ YM.conf n := Hierarchy.injective_of_strictMono_time hx.2
  have ha : S.useAt T (WithLp.toLp 2 x : YM.Points n) a
      = S.useAt T (WithLp.toLp 2 x : YM.Points n) (S.classTokens ∘ fun i => quoteTag (a i)) :=
    congrArg _ (funext fun i => (classTokens_quoteTag (a i)).symm)
  rw [ha, S.at_project T hs hr hconf, ← YM.Table.readAt]
  rfl

end words

/-! ### The ground space of a chamber -/

section chamber

variable {G : YM.Gauge} {C : YM.Family G} {S : YM.Table C.book} {V : YM.OS.Chamber S YM.timeAxis}

/-- **If `⟪v, e^{−tH} v⟫` tends to `|⟪Ω, v⟫|²`, the ground projection of `v` is `⟪Ω, v⟫ Ω`.** The heat semigroup
converges strongly to the ground projection (their `Semigroup.emerges`), and the vacuum is a unit vector of the
ground space. -/
lemma orth_eq_smul_omega (hb : S.Basic) (v : V.H)
    (hlim : Tendsto (fun t : ℝ≥0 => inner ℂ v (V.flow.E t v)) atTop
      (𝓝 (conj (inner ℂ V.omega v) * inner ℂ V.omega v))) :
    V.flow.orth v = inner ℂ V.omega v • V.omega := by
  have hnorm : ‖V.omega‖ = 1 := YM.OS.nil_norm V.GNS hb
  have horthω : V.flow.orth V.omega = V.omega :=
    V.flow.ground.starProjection_eq_self_iff.mpr V.omega0.2
  have hip : inner ℂ v (V.flow.orth v) = conj (inner ℂ V.omega v) * inner ℂ V.omega v :=
    tendsto_nhds_unique (tendsto_const_nhds.inner (V.flow.emerges v)) hlim
  have h1 : inner ℂ V.omega (V.flow.orth v) = inner ℂ V.omega v := by
    rw [← Submodule.inner_starProjection_left_eq_right, horthω]
  have h1' : inner ℂ (V.flow.orth v) V.omega = conj (inner ℂ V.omega v) := by
    rw [← inner_conj_symm, h1]
  have h2 : inner ℂ (V.flow.orth v) (V.flow.orth v) = conj (inner ℂ V.omega v) * inner ℂ V.omega v := by
    rw [Submodule.inner_starProjection_left_eq_right,
      V.flow.ground.starProjection_eq_self_iff.mpr (V.flow.ground.starProjection_apply_mem v), hip]
  have h3 : inner ℂ V.omega V.omega = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hnorm]
    simp
  have hzero : inner ℂ (V.flow.orth v - inner ℂ V.omega v • V.omega)
      (V.flow.orth v - inner ℂ V.omega v • V.omega) = 0 := by
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, h1, h1', h2, h3]
    ring
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)

/-- **If the ground projection of every word at strictly increasing positive times is its vacuum component, the
ground space is the vacuum line.** Those words are total (`plant_mem_of_ordered`). -/
lemma uniqueHeat_of_orth (hs : S.Symmetric) (hp : S.Smooth)
    (h : ∀ (n : ℕ) (a : Fin n → S.Tag) (x : Fin n → Spacetime) (hx : Hierarchy.FutureOrdered x),
      V.flow.orth (V.GNS.plant (futureWord a x hx))
        = inner ℂ V.omega (V.GNS.plant (futureWord a x hx)) • V.omega) :
    V.UniqueHeat := by
  let Λ : V.H →L[ℂ] V.H := V.flow.orth - (innerSL ℂ V.omega).smulRight V.omega
  have hΛ : ∀ w, Λ w = V.flow.orth w - inner ℂ V.omega w • V.omega := fun w => rfl
  have hplants : ∀ b : YM.OS.Future C.book YM.timeAxis,
      V.GNS.plant b ∈ LinearMap.ker (Λ : V.H →ₗ[ℂ] V.H) := by
    intro b
    refine YM.EveryPhase.plant_mem_of_ordered (S := S) hs hp (fun _ => le_rfl)
      (ContinuousLinearMap.isClosed_ker Λ) (fun n a x hx hmono => ?_) b
    have hfo : Hierarchy.FutureOrdered x.ofLp := ⟨fun i => hx.2 i, hmono⟩
    exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (h n a x.ofLp hfo))
  have hzero : Λ = 0 := by
    refine ContinuousLinearMap.ext_on V.GNS.dense ?_
    rintro _ ⟨b, rfl⟩
    exact LinearMap.mem_ker.mp (hplants b)
  intro v
  refine ⟨inner ℂ V.omega v.val, Subtype.ext ?_⟩
  have hv : V.flow.orth v.val = v.val := V.flow.ground.starProjection_eq_self_iff.mpr v.2
  have h0 : Λ v.val = 0 := by rw [hzero]; rfl
  rw [hΛ, hv] at h0
  exact (sub_eq_zero.mp h0).symm

/-- **With a unique vacuum every character of the vacuum algebra is the vacuum expectation.** Every operator on
the vacuum line is a scalar. -/
lemma character_eq_ground {P : YM.OS.Spread V} (R : P.Resolution) (hout : R.Out) (hu : V.UniqueHeat)
    (i : R.X) (q : P.algebra) : R.character i q = inner ℂ V.omega0 (q.val V.omega0) := by
  obtain ⟨z, hz⟩ := hu (q.val V.omega0)
  have hq : q = z • (1 : P.algebra) := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro v
    obtain ⟨c, rfl⟩ := hu v
    rw [map_smul, ← hz]
    show c • z • V.omega0 = z • c • V.omega0
    rw [smul_comm]
  have hall : ∀ j, R.character j q = z := by
    intro j
    rw [hq, ← Algebra.algebraMap_eq_smul_one]
    exact (R.character j).toAlgHom.commutes z
  haveI := hout.normalized
  have hg := hout.ground q
  simp only [hall, integral_const, probReal_univ, one_smul] at hg
  rw [hall i, hg]

end chamber

/-! ### The mixed chamber of a `Final` -/

section main

variable {g : GaugeGroup} {C : Family g.core} {p : Extraction.Order} {S : Table C.book}
variable (F : Final C p S) (Q : Reader F.sector.derivatives F.sector.turns F.room.kernel.spin)

/-- **Clustering of the mixed state bounds the heat kernel** of a word at strictly increasing positive times, in
the Osterwalder–Schrader space of the mixed table: `|⟪v, e^{−tH} v⟫ − |⟪Ω, v⟫|²| ≤ K e^{−Δt}` for large `t`. -/
lemma heat_plant_bound {Δ : ℝ} (hcl : (hierarchy F Q).TimeClustersAt none Δ) {n : ℕ}
    (a : Fin n → S.Tag) (x : Fin n → Spacetime) (hx : Hierarchy.FutureOrdered x) :
    ∃ K t₀ : ℝ, ∀ t : ℝ≥0, t₀ ≤ (t : ℝ) →
      ‖inner ℂ (F.α.room.GNS.plant (futureWord a x hx))
          (F.α.room.flow.E t (F.α.room.GNS.plant (futureWord a x hx)))
        - conj (inner ℂ F.α.room.omega (F.α.room.GNS.plant (futureWord a x hx)))
          * inner ℂ F.α.room.omega (F.α.room.GNS.plant (futureWord a x hx))‖
        ≤ K * Real.exp (-Δ * (t : ℝ)) := by
  have hs := F.room.kernel.laws.toSymmetric
  have hr : S.respects S := fun _ => le_rfl
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- the empty word is the vacuum
    have hair : futureWord a x hx = YM.OS.air (L := C.book) YM.timeAxis := by
      apply Subtype.ext
      show YM.Word.realize (fun i => quoteTag (a i)) (WithLp.toLp 2 x : YM.Points 0) = []
      unfold YM.Word.realize
      exact List.ofFn_zero
    have hω : F.α.room.GNS.plant (futureWord a x hx) = F.α.room.omega := by rw [hair]; rfl
    have hnorm : ‖F.α.room.omega‖ = 1 := YM.OS.nil_norm F.α.room.GNS F.room.kernel.laws
    have h3 : inner ℂ F.α.room.omega F.α.room.omega = (1 : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K, hnorm]
      simp
    have hfix : ∀ t : ℝ≥0, F.α.room.flow.E t F.α.room.omega = F.α.room.omega :=
      (F.α.room.flow.fixed _).1 F.α.room.omega0.2
    refine ⟨0, 0, fun t _ => ?_⟩
    simp only [hω, hfix, h3, map_one, mul_one, sub_self, norm_zero, zero_mul, le_refl]
  · obtain ⟨M, η, hM, hη, hsx, hsr⟩ := hx.exists_shape
    obtain ⟨K, hK⟩ := hcl n n hn hn (fun i => starTag (a i.rev)) a M η hM hη
    have hs_eq : S.useAt S (WithLp.toLp 2 x : YM.Points n) a
        = inner ℂ F.α.room.omega (F.α.room.GNS.plant (futureWord a x hx)) :=
      (gram_air_left_eq_useAt hs hr a x hx).symm.trans
        (F.α.room.GNS.measure (YM.OS.air YM.timeAxis) (futureWord a x hx)).symm
    have hc_eq : S.useAt S (WithLp.toLp 2 (Hierarchy.reflected x) : YM.Points n)
        (fun i => starTag (a i.rev))
        = conj (inner ℂ F.α.room.omega (F.α.room.GNS.plant (futureWord a x hx))) := by
      rw [inner_conj_symm]
      exact (gram_air_eq_useAt hs hr a x hx).symm.trans
        (F.α.room.GNS.measure (futureWord a x hx) (YM.OS.air YM.timeAxis)).symm
    refine ⟨K, 2 * M + η, fun t ht => ?_⟩
    have ht0 : (0 : ℝ) ≤ t := t.2
    have hb := hK (Hierarchy.reflected x) x t hsr hsx ht
      ((Hierarchy.mem_separated_iff _).mpr
        (Hierarchy.injective_of_strictMono_time hx.strictMono_reflected))
      ((Hierarchy.mem_separated_iff _).mpr
        (Hierarchy.injective_of_strictMono_time (hx.strictMono_shift t)))
      ((Hierarchy.mem_separated_iff _).mpr (hx.injective_append ht0))
    have hval : inner ℂ (F.α.room.GNS.plant (futureWord a x hx))
        (F.α.room.flow.E t (F.α.room.GNS.plant (futureWord a x hx)))
        = S.useAt S (WithLp.toLp 2 (Fin.append (Hierarchy.reflected x)
            fun j => x j + Hierarchy.timeShift t) : YM.Points (n + n))
          (Fin.append (fun i => starTag (a i.rev)) a) := by
      rw [← F.α.room.atBirth, F.α.room.GNS.measure]
      exact gram_travel_eq_useAt hs hr a x hx t ht0
    have htr : S.useAt S (WithLp.toLp 2 (fun j => x j + Hierarchy.timeShift t) : YM.Points n) a
        = S.useAt S (WithLp.toLp 2 x : YM.Points n) a :=
      useAt_translate hs hr F.room.kernel.translations a x
        (Hierarchy.injective_of_strictMono_time hx.2) (Hierarchy.timeShift t)
    change ‖S.useAt S _ (Fin.append (fun i => starTag (a i.rev)) a)
        - S.useAt S _ (fun i => starTag (a i.rev)) * S.useAt S _ a‖ ≤ _ at hb
    rw [htr, hs_eq, hc_eq] at hb
    rw [hval]
    exact hb

/-- **Clustering of the mixed state gives the limit of the heat kernel** of a word at strictly increasing
positive times, in the Osterwalder–Schrader space of the mixed table: `⟪v, e^{−tH} v⟫ → |⟪Ω, v⟫|²`. -/
lemma tendsto_heat_plant {Δ : ℝ} (hΔ : 0 < Δ) (hcl : (hierarchy F Q).TimeClustersAt none Δ) {n : ℕ}
    (a : Fin n → S.Tag) (x : Fin n → Spacetime) (hx : Hierarchy.FutureOrdered x) :
    Tendsto (fun t : ℝ≥0 => inner ℂ (F.α.room.GNS.plant (futureWord a x hx))
        (F.α.room.flow.E t (F.α.room.GNS.plant (futureWord a x hx)))) atTop
      (𝓝 (conj (inner ℂ F.α.room.omega (F.α.room.GNS.plant (futureWord a x hx)))
        * inner ℂ F.α.room.omega (F.α.room.GNS.plant (futureWord a x hx)))) := by
  obtain ⟨K, t₀, hK⟩ := heat_plant_bound F Q hcl a x hx
  have hcoe : Tendsto (fun t : ℝ≥0 => (t : ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.mpr tendsto_id
  have hzero : Tendsto (fun t : ℝ≥0 => K * Real.exp (-Δ * (t : ℝ))) atTop (𝓝 0) := by
    have h := (Real.tendsto_exp_atBot.comp
      (hcoe.const_mul_atTop_of_neg (neg_neg_of_pos hΔ))).const_mul K
    simpa using h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    ((hcoe.eventually (eventually_ge_atTop t₀)).mono fun t ht => hK t ht) hzero

/-- **Clustering of the mixed state makes the vacuum of the mixed theory unique**: the vectors of the
Osterwalder–Schrader space of the mixed table fixed by the heat semigroup are the multiples of the vacuum. -/
theorem uniqueHeat_of_timeClusters {Δ : ℝ} (hΔ : 0 < Δ) (hcl : (hierarchy F Q).TimeClustersAt none Δ) :
    F.α.room.UniqueHeat :=
  uniqueHeat_of_orth F.room.kernel.laws.toSymmetric F.room.kernel.smooth fun _ a x hx =>
    orth_eq_smul_omega F.room.kernel.laws _ (tendsto_heat_plant F Q hΔ hcl a x hx)

/-- **With a unique vacuum of the mixed theory there is one phase**: the space of characters is a point. -/
theorem subsingleton_phases (hu : F.α.room.UniqueHeat) : Subsingleton F.α.space.X := by
  refine ⟨fun i j => F.phase.phase.decomposition.onto.1 (DFunLike.ext _ _ fun q => ?_)⟩
  rw [character_eq_ground F.α.space F.phase.phase.decomposition hu i,
    character_eq_ground F.α.space F.phase.phase.decomposition hu j]

/-- **With a unique vacuum of the mixed theory every phase has the correlations of the mixed state.** -/
theorem phasesAgree_of_uniqueHeat (hu : F.α.room.UniqueHeat) : (hierarchy F Q).PhasesAgree := by
  intro ξ n a x hx
  let w := Word.realize (fun i => quoteTag (a i)) x
  have hd : Word.distinct w := (Word.realized ..).mpr hx
  obtain ⟨z, d, hs⟩ := OS.Spread.Resolution.place_exists hd
  have he : (hierarchy F Q).correlation (some ξ) a x = (F.α.ensemble ξ).expect w := by
    rw [show w = Word.realize (fun i => quoteTag (a i)) x from rfl, Table.readAt]
    rfl
  have h0 : (hierarchy F Q).correlation none a x = S.expect w := by
    rw [show w = Word.realize (fun i => quoteTag (a i)) x from rfl, Table.readAt]
    rfl
  rw [he, h0, F.phase.phase.chosen ξ w hd z d hs,
    character_eq_ground F.α.space F.phase.phase.decomposition hu, F.α.unselected.insertValue]
  exact YM.OS.invariance F.room.kernel.translations hd z

/-- **One phase for the submission's construction, from uniform clustering of the lattice family.** -/
theorem hierarchy_phasesAgree {Δ : ℝ} (hΔ : 0 < Δ) (h : (wilsonFamily C).ClustersUniformly Δ) :
    (hierarchy F Q).PhasesAgree :=
  phasesAgree_of_uniqueHeat F Q (uniqueHeat_of_timeClusters F Q hΔ (hierarchy_timeClusters F Q h))

end main

/-! ### The terminal from uniform clustering alone -/

/-- **Uniform clustering for the submission's construction (physics; open).** The submission's existence theorem,
in the form its construction gives it (a family with the data `Final` and the hierarchy built from it), for a
family that clusters uniformly in physical units at some rate `Δ > 0`. This is `ConstructedClusteringInput`
without the coincidence of the phases. -/
def ConstructedUniformClustering : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∃ C : Family g.core, WilsonRegularity (wilsonFamily C) ∧
    ∃ Δ : ℝ, 0 < Δ ∧ (wilsonFamily C).ClustersUniformly Δ ∧
      ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧
        ∃ (o : Extraction.Order) (S : Table C.book) (F : Final C o S)
          (Q : Reader F.sector.derivatives F.sector.turns F.room.kernel.spin),
          (hierarchy F Q).Properties (p ∘ q)

/-- Uniform clustering carries the coincidence of the phases. -/
theorem constructedClusteringInput_of_uniform (h : ConstructedUniformClustering) :
    ConstructedClusteringInput := by
  intro g hg
  obtain ⟨C, hreg, Δ, hΔ, hcl, horders⟩ := h g hg
  refine ⟨C, hreg, Δ, hΔ, hcl, fun p hp => ?_⟩
  obtain ⟨q, hq, o, S, F, Q, hT⟩ := horders p hp
  exact ⟨q, hq, o, S, F, Q, hT, hierarchy_phasesAgree F Q hΔ hcl⟩

/-- **The terminal from uniform clustering alone.** For the submission's construction the Euclidean vectors, the
transfer step and the coincidence of the phases are proved, so the mass gap follows from uniform clustering of the
lattice family. -/
theorem jointExistenceWithGap_of_uniformClustering (h : ConstructedUniformClustering) :
    JointExistenceWithGap :=
  jointExistenceWithGap_of_constructedClustering (constructedClusteringInput_of_uniform h)

end YangMills
