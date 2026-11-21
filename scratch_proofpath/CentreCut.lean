import YMGap.QuarterTwist
import YMGap.VortexDecay
import YMGap.FluxCost
import YMGap.SectorCycles
import YMGap.StiffnessPair

/-! Scratch test of ProofPath Part IV, the centre cut (2026-11-21). -/

set_option autoImplicit false

namespace YangMills.ProofPathCentreTest

open Filter YM YM.Lattice YM.Wilson YM.Slice FluxSectors VortexDecay ConnectedStart StiffnessPair

noncomputable section

/-- The sectors' time defects at one group. -/
def SectorDefectsAt (g : GaugeGroup) : Prop :=
  ∃ (q : ℕ) (_ : NeZero q) (z : g.core.El) (_ : ∀ h, z * h = h * z) (hzq : z ^ q = 1) (i j l : Flat YM.timeAxis),
    ∀ C : YM.Family g.core, C.Makes → C.path.levels.clock.kernel.penalty = 1 → ∀ (o : YM.Extraction.Order)
      (S : YM.Table C.book), YM.Spec.Final C o S → QuarterTwist.SectorDefectGap q z hzq i j l C o

theorem jointExistenceWithGapAt_of_sectorDefects (g : GaugeGroup) (hg : g.IsSimple) (h : SectorDefectsAt g) :
    JointExistenceWithGapAt g := by
  obtain ⟨q, hq, z, hz, hzq, i, j, l, hC⟩ := h
  exact SectorSum.jointExistenceWithGapAt_of_sumGapAt g hg fun C hm hp o S F =>
    SectorBrick.sumGapFamily_of_brickSectorGap C o
      (QuarterTwist.brickSectorGap_of_sectorDefect hg C hm o S F q z hz hzq i j l (hC C hm hp o S F))

theorem deficit_le_stiff {q : ℕ} [NeZero q] {S : ℝ} (hS : 0 < S) {w : ZMod q → ℝ} (hw : ∀ k, 0 < w k) :
    FluxSplit.deficit S w ≤ (2 * (q : ℝ))⁻¹ * ∑ k, (2 * Real.log S - Real.log (w k) - Real.log (w (-k))) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hneg : ∑ k, Real.log (w (-k)) = ∑ k, Real.log (w k) :=
    Fintype.sum_equiv (Equiv.neg _) _ _ (fun k => rfl)
  have hterm : ∀ k, 1 - w k / S ≤ Real.log S - Real.log (w k) := by
    intro k
    have h := Real.log_le_sub_one_of_pos (div_pos (hw k) hS)
    rw [Real.log_div (hw k).ne' hS.ne'] at h
    linarith
  have hsum : ∑ k, (1 - w k / S) ≤ ∑ k, (Real.log S - Real.log (w k)) :=
    Finset.sum_le_sum fun k _ => hterm k
  have hcs : ∑ k, (2 * Real.log S - Real.log (w k) - Real.log (w (-k)))
      = 2 * ∑ k, (Real.log S - Real.log (w k)) := by
    simp only [Finset.sum_sub_distrib, hneg, ← Finset.mul_sum]
    ring
  unfold FluxSplit.deficit
  rw [hcs, ← mul_assoc, mul_inv_rev, mul_assoc (q : ℝ)⁻¹, inv_mul_cancel₀ two_ne_zero, mul_one]
  exact mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hq.le)

def centreStiff {g : GaugeGroup} (D : CentreData g) (n : Side) (β : ℝ) (s : Per n) (k : ZMod (D.q + 1)) : ℝ :=
  2 * Real.log (partition g.core n β) - Real.log (FluxSplit.twisted D.a β D.z D.i s k)
    - Real.log (FluxSplit.twisted D.a β D.z D.i s (-k))

lemma partition_pos' {G : Gauge} (n : Side) (β : ℝ) : 0 < partition G n β := by
  have h := FluxCost.twistZ_pos (G := G) (n := n) (fun _ => 1) β
  rwa [twistZ_one] at h

theorem phiAt_le_centreStiff {g : GaugeGroup} (D : CentreData g) (n : Side) (β : ℝ) (s : Per n) :
    phiAt D n β s ≤ (2 * ((D.q + 1 : ℕ) : ℝ))⁻¹ * ∑ k, centreStiff D n β s k :=
  deficit_le_stiff (partition_pos' n β) fun _ => FluxCost.twistZ_pos _ β

def CentreStiffArea {g : GaugeGroup} (C : YM.Family g.core) (o : YM.Extraction.Order) (D : CentreData g) : Prop :=
  ∃ ρ K : ℝ, 0 < ρ ∧ 0 < K ∧ ∀ᶠ x in o.fuse,
    ∀ (s₁ : Per (C.side x.1 x.2)) (s₂ : Per (2 * C.side x.1 x.2)) (k : ZMod (D.q + 1)),
      centreStiff D (C.side x.1 x.2) (C.beta x.1 x.2) s₁ k ≤ K * Real.exp (-(ρ * physSide C x ^ 2)) ∧
      centreStiff D (2 * C.side x.1 x.2) (C.beta x.1 x.2) s₂ k ≤ K * Real.exp (-(ρ * physSide C x ^ 2))

theorem phiAt_le_of_centreStiff {g : GaugeGroup} (D : CentreData g) (n : Side) (β : ℝ) (s : Per n) {B : ℝ}
    (hB : 0 ≤ B) (hk : ∀ k, centreStiff D n β s k ≤ B) : phiAt D n β s ≤ B := by
  refine (phiAt_le_centreStiff D n β s).trans ?_
  have hq : (0 : ℝ) < ((D.q + 1 : ℕ) : ℝ) := by positivity
  calc (2 * ((D.q + 1 : ℕ) : ℝ))⁻¹ * ∑ k, centreStiff D n β s k
      ≤ (2 * ((D.q + 1 : ℕ) : ℝ))⁻¹ * ∑ _k : ZMod (D.q + 1), B :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hk k) (by positivity)
    _ = B / 2 := by
        rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
        field_simp
    _ ≤ B := by linarith

theorem vortexArea_of_centreStiff {g : GaugeGroup} {C : YM.Family g.core} {o : YM.Extraction.Order}
    {D : CentreData g} (h : CentreStiffArea C o D) : VortexArea C o D := by
  obtain ⟨ρ, K, hρ, hK, hev⟩ := h
  refine ⟨ρ, K, hρ, hK, ?_⟩
  filter_upwards [hev] with x hx
  intro s₁ s₂
  have hB : 0 ≤ K * Real.exp (-(ρ * physSide C x ^ 2)) := by positivity
  exact ⟨phiAt_le_of_centreStiff D _ _ s₁ hB fun k => (hx s₁ s₂ k).1,
    phiAt_le_of_centreStiff D _ _ s₂ hB fun k => (hx s₁ s₂ k).2⟩

def FamilyCentreStiffHalves : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∀ C : YM.Family g.core, C.Makes →
    ∀ (o : YM.Extraction.Order) (S : YM.Table C.book), YM.Spec.Final C o S →
      ∃ D : CentreData g, CentreStiffArea C o D ∧ NoFluxDecay C o D

theorem centreHalves_of_centreStiff (h : FamilyCentreStiffHalves) : FamilyCentreHalves := by
  intro g hg C hm o S F
  obtain ⟨D, h1, h2⟩ := h g hg C hm o S F
  exact ⟨D, vortexArea_of_centreStiff h1, h2⟩

theorem jointExistenceWithGap_of_centreStiff (h : FamilyCentreStiffHalves) : JointExistenceWithGap :=
  jointExistenceWithGap_of_halves (centreHalves_of_centreStiff h)

/-! ### The ℤ/2 centre: the core pair is the pair of flux sectors -/

theorem centre_pair_two {F₀ F₁ : ℝ} (h : F₁ ≤ F₀) :
    pairX (F₀ + F₁) (F₀ - F₁) (F₀ - F₁) = F₀ ∧ pairY (F₀ + F₁) (F₀ - F₁) (F₀ - F₁) = F₁ := by
  have hs : Real.sqrt ((F₀ - F₁) * (F₀ - F₁)) = F₀ - F₁ := Real.sqrt_mul_self (by linarith)
  unfold pairX pairY
  rw [hs]
  constructor <;> ring

theorem twisted_two {G : Gauge} {n : Side} (a : Axis) {z : G.El} {β : ℝ} (hβ : 0 ≤ β)
    (hz : ∀ h, z * h = h * z) (hzq : z ^ 2 = 1) (i : Flat a) (s : Per n) {m : ℕ} (hn : (n : ℕ) = 2 * m + 1 + 1) :
    FluxSplit.twisted (q := 2) a β z i s 1 = FluxSplit.sector a β hzq i s 0 - FluxSplit.sector a β hzq i s 1 := by
  have h := FluxSplit.twisted_eq_sum a hβ hz hzq i s hn 1
  rw [SectorCycles.univ_zmod2] at h
  rw [Finset.sum_pair (by decide), mul_zero, one_mul, AddChar.map_zero_eq_one, SectorCycles.chi_two_one] at h
  have h2 := congrArg Complex.re h
  simp only [Complex.ofReal_re, Complex.add_re, Complex.neg_re, one_mul, neg_mul] at h2
  linarith

theorem centreStiff_two {G : Gauge} {n : Side} (a : Axis) {z : G.El} {β : ℝ} (hβ : 0 ≤ β)
    (hz : ∀ h, z * h = h * z) (hzq : z ^ 2 = 1) (i : Flat a) (s : Per n) {m : ℕ} (hn : (n : ℕ) = 2 * m + 1 + 1) :
    2 * Real.log (partition G n β) - Real.log (FluxSplit.twisted (q := 2) a β z i s 1)
        - Real.log (FluxSplit.twisted (q := 2) a β z i s (-1))
      = doorStiff (FluxSplit.sector a β hzq i s 0) (FluxSplit.sector a β hzq i s 1) := by
  have hneg : (-1 : ZMod 2) = 1 := rfl
  have ht := twisted_two a hβ hz hzq i s hn
  have hsum := FluxSplit.sum_sector (G := G) (n := n) a β hzq i s
  rw [SectorCycles.univ_zmod2, Finset.sum_pair (by decide)] at hsum
  have hpos : 0 < FluxSplit.twisted (q := 2) a β z i s 1 := FluxCost.twistZ_pos _ β
  have hP : 0 < partition G n β := partition_pos' n β
  rw [hneg, ← hsum, ht]
  rw [ht] at hpos
  rw [← hsum] at hP
  unfold doorStiff SurfaceGravity.velocity
  rw [Real.log_div hpos.ne' hP.ne']
  ring

end

end YangMills.ProofPathCentreTest
