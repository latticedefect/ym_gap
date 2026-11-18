import YMGap.FluxCost
import YMGap.VortexDecay

/-!
# The start is one statement: with their blocks, on the family's own torus, and split by the centre (2026-11-18)

Tom, 2026-11-18: "we should have all this stuff you are not closing and stiching adn seeing what we have"; "it obvious
what to do".

Four open statements of line A were written today in different sessions:

* `BoxDoor.FamilyOwnStart`: at all large lattices, a start cube `n₀` that reaches the family's side through their
  first `k` blocks, with `log Z(n₀) − log Z(2n₀)/16 ≤ c e^{−Δ a n₀}`; the door `jointExistenceWithGap_of_ownStart`;
* `SplitDoor.FamilySplitStart`: on the family's own torus, for some centre datum, the vortex deficit `Φ` and the
  no-flux defect `D₀` both small; the door `ownStart_of_split`;
* `FluxCost.familyVortexStart_of_ownStart`: the start forces `Φ` small at the start cubes;
* `VortexDecay`, `WilsonAreaLaw`: the halves from the area law.

They are the same statement. This file stitches them.

## What is here

* **`own_doubling_le`**: the box recursion along their blocks (`TorusFactor.block_chain`) followed by the change of
  factor back to the doubling (`torus_change_of_factor`, `TorusWinding.nd_cube`) bounds the doubling defect of the
  family's own torus, not only its time defect (which is `TorusFactor.torus_block_defect`): at the side
  `n = n₀ b₀ ⋯ b_{k−1}`, `log Z(n) − log Z(2n)/16 ≤ ρ^{b₀ ⋯ b_{k−1}}/32`.
* `FamilyOwnTorusStart`: the start with `k = 0`, on the family's own torus.
  **`ownTorusStart_of_ownStart`** (the chain, then `Δ/2` to absorb the prefactor, the periods growing along the order)
  and `ownStart_of_ownTorusStart` (`k = 0`): **`ownStart_iff_ownTorusStart`**.
* `FamilySplitStartEvery`: the split start for **every** centre datum in the time axis (every central `z` with
  `z^{q+1} = 1`, every direction, every pair of sheets). **`splitStartEvery_of_ownTorusStart`**: the own-torus start
  gives it, through `FluxCost.vortexDeficit_le` (`Φ(n) ≤ 2D(n)`, `Φ(2n) ≤ 2D(2n)`), the box recursion
  (`TraceDoublingFour.delta_double` on `TorusExtension.torus_positivity`: `D(2n) ≤ 16384 D(n)²` below `4⁻⁷/16`), and
  `FluxSplit.doublingDefect_split` (`D₀(n) ≤ D(n) + Φ(2n)/(16(1 − Φ(2n)))`).
  `splitStart_of_every`: the trivial datum (`z = 1`) gives `SplitDoor.FamilySplitStart`.
* **`ownStart_iff_splitStart`**, **`ownStart_iff_splitStartEvery`**: with `SplitDoor.ownStart_of_split`, the four
  forms are equivalent.

## What it means

The split of the start along the centre is exact: nothing is lost in passing from the start to its two halves, for
any centre datum, and nothing is gained by choosing one. A proof of the start is a proof of both halves on the
family's own torus, at the linear rate `c e^{−ΔL}`. The start may always be taken on the family's own torus: their
blocks, the budget and the start cube are bookkeeping.

## What is not here

* Neither half is proved; this joins open statements, it adds no input.
* One flux direction at a time, in the time axis (`FluxCost` is stated there).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills

open Filter
open YM YM.Spec YM.Lattice YM.Wilson YM.Slice
open MeasureTheory
open TimeDefectRoute ChessRoute BlockRoute TorusFactor
open YangMills.BoxWinding YangMills.FactorChange YangMills.TorusWinding
open scoped Topology

namespace StartExact

/-- **The doubling defect of the family's own torus from the start along their blocks.** The recursion along the
blocks gives the box defect per copy for the last factor at the torus of side `n = n₀ b₀ ⋯ b_{k−1}`; the change of
factor carries it back to the doubling. -/
theorem own_doubling_le (G : YM.Gauge) (β : ℝ) (hβ : 0 ≤ β) {b : ℕ → ℕ} {τ : ℕ → ℝ}
    (hB : ReserveBudget 4 b τ) {n₀ : Side} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (h0 : nd (b 0) (TorusExtension.torusL G β) (fun _ => (n₀ : ℕ)) ≤ theta 4 (b 0) * (ρ * Real.exp (-τ 0)))
    (k : ℕ) {n n' : Side} (hn : (n : ℕ) = BlockRoute.W b k * n₀) (hn' : (n' : ℕ) = 2 * n) :
    Real.log (YM.Wilson.partition G n β) - Real.log (YM.Wilson.partition G n' β) / 16
      ≤ ρ ^ (BlockRoute.W b k) / 32 := by
  have hcard : Fintype.card (Fin 4) = 4 := Fintype.card_fin 4
  have hS := torus_subadd G β hβ
  have hlow := torus_lower G β hβ
  have hW : ∀ c, 2 ≤ c → WindPositivity c (TorusExtension.torusL G β) := fun c hc => torus_windPositivity G β hβ hc
  have hB' : ReserveBudget (Fintype.card (Fin 4)) b τ := by rw [hcard]; exact hB
  have hstart : nd (b 0) (TorusExtension.torusL G β) (fun _ => (n₀ : ℕ))
      ≤ theta (Fintype.card (Fin 4)) (b 0) * (ρ * Real.exp (-τ 0)) := by rw [hcard]; exact h0
  have hx₀ : FactorChange.Pos (fun _ : Fin 4 => (n₀ : ℕ)) := fun _ => n₀.pos
  have hchain := block_chain hS (by positivity : (0 : ℝ) ≤ 12 * β) hlow hW hB' hx₀ hρ0 hρ1 hstart k
  have ebox : scal (BlockRoute.W b k) (fun _ : Fin 4 => (n₀ : ℕ)) = fun _ => (n : ℕ) := by
    funext j; unfold scal; rw [hn]
  rw [ebox, hcard] at hchain
  set w := BlockRoute.W b k with hw
  have hbk := (hB k).1
  have hτk := (hB k).2.1
  have hθ0 := theta_pos 4 hbk
  have hθ64 := theta_le 4 hbk
  have hpw0 : (0 : ℝ) ≤ ρ ^ w := pow_nonneg hρ0 w
  have hpw1 : ρ ^ w ≤ 1 := pow_le_one₀ hρ0 hρ1
  have hE0 : 0 < Real.exp (-((w : ℝ) * τ k)) := Real.exp_pos _
  have hE1 : Real.exp (-((w : ℝ) * τ k)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by have := mul_nonneg (Nat.cast_nonneg w) hτk; linarith)
  have hchain' : nd (b k) (TorusExtension.torusL G β) (fun _ => (n : ℕ)) ≤ theta 4 (b k) * ρ ^ w := by
    have h1 : ρ ^ w * Real.exp (-((w : ℝ) * τ k)) ≤ ρ ^ w := by nlinarith
    exact hchain.trans (mul_le_mul_of_nonneg_left h1 hθ0.le)
  have hy : FactorChange.Pos (fun _ : Fin 4 => (n : ℕ)) := fun _ => n.pos
  have hthr : nd (b k) (TorusExtension.torusL G β) (fun _ => (n : ℕ)) ≤ theta (Fintype.card (Fin 4)) (b k) := by
    rw [hcard]
    have : theta 4 (b k) * ρ ^ w ≤ theta 4 (b k) := by nlinarith
    exact hchain'.trans this
  have hcf := torus_change_of_factor G β hβ hbk (c := 2) (by norm_num) hy hthr
  rw [TorusWinding.nd_cube G β (by norm_num : 0 < 2) hn'] at hcf
  have e16 : (((2 : ℕ) : ℝ)) ^ 4 = 16 := by norm_num
  rw [e16] at hcf
  have h64 : theta 4 (b k) * ρ ^ w ≤ 1 / 64 * ρ ^ w := mul_le_mul_of_nonneg_right hθ64 hpw0
  linarith

/-- On the cube of side `n`, the box defect of the four-period extension is sixteen times the doubling defect. -/
lemma delta_cube (g : GaugeGroup) (β : ℝ) (n : Side) :
    TraceDoublingFour.Δ (TorusExtension.torusL g.core β) (fun _ => (n : ℕ))
      = 16 * StiffnessDoor.doublingDefect g n β := by
  rw [TraceDoublingFour.delta_eq, Fintype.card_fin]
  have h2 : (fun j : Fin 4 => 2 * (fun _ : Fin 4 => (n : ℕ)) j) = fun _ => ((2 * n : Side) : ℕ) := by
    funext j
    simp [PNat.mul_coe]
  rw [h2, TorusWinding.torusL_cube, TorusWinding.torusL_cube]
  unfold StiffnessDoor.doublingDefect
  norm_num
  ring

/-- The doubling defect of a cube is nonnegative. -/
lemma doublingDefect_nonneg (g : GaugeGroup) (n : Side) {β : ℝ} (hβ : 0 ≤ β) :
    0 ≤ StiffnessDoor.doublingDefect g n β := by
  have h := TraceDoublingFour.delta_nonneg (TorusExtension.torus_positivity g.core β hβ) (fun _ : Fin 4 => (n : ℕ))
  rw [delta_cube] at h
  linarith

/-- **The doubling defect squares when the cube is doubled**, below `4⁻⁷/16`: `D(2n) ≤ 16384 D(n)²`. -/
lemma doublingDefect_double_le (g : GaugeGroup) (n : Side) {β : ℝ} (hβ : 0 ≤ β)
    (hD : StiffnessDoor.doublingDefect g n β ≤ 1 / 262144) :
    StiffnessDoor.doublingDefect g (2 * n) β ≤ 16384 * StiffnessDoor.doublingDefect g n β ^ 2 := by
  have hthr : TraceDoublingFour.Δ (TorusExtension.torusL g.core β) (fun _ : Fin 4 => (n : ℕ))
      ≤ (1 / 4 : ℝ) ^ (Fintype.card (Fin 4) + 3) := by
    rw [delta_cube, Fintype.card_fin]
    norm_num
    linarith
  have hdd := TraceDoublingFour.delta_double (TorusExtension.torus_positivity g.core β hβ) _ hthr
  have e2 : (fun j : Fin 4 => 2 * (fun _ : Fin 4 => (n : ℕ)) j) = fun _ => ((2 * n : Side) : ℕ) := by
    funext j
    simp [PNat.mul_coe]
  rw [e2, delta_cube, delta_cube, Fintype.card_fin] at hdd
  norm_num at hdd
  nlinarith

end StartExact

open StartExact

/-! ### The start on the family's own torus -/

/-- **The start on the family's own torus (open; equivalent to `FamilyOwnStart`).** -/
def FamilyOwnTorusStart : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∀ C : YM.Family g.core, C.Makes →
    ∀ (o : YM.Extraction.Order) (S : YM.Table C.book), YM.Spec.Final C o S →
      ∀ c : ℝ, 0 < c → ∃ Δ : ℝ, 0 < Δ ∧ ∀ᶠ x in o.fuse,
        StiffnessDoor.doublingDefect g (C.side x.1 x.2) (C.beta x.1 x.2)
          ≤ c * Real.exp (-(Δ * (C.S.a x.1 * (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ))))

/-- The own torus is a start cube with no blocks. -/
theorem ownStart_of_ownTorusStart (h : FamilyOwnTorusStart) : FamilyOwnStart := by
  intro g hg C hm o S F c hc
  obtain ⟨Δ, hΔ, hev⟩ := h g hg C hm o S F c hc
  refine ⟨Δ, hΔ, hev.mono fun x hx => ⟨0, C.side x.1 x.2, 2 * C.side x.1 x.2, ?_, ?_, hx⟩⟩
  · rw [BlockRoute.W_zero, one_mul]
  · rw [PNat.mul_coe]
    rfl

/-- **The start along their blocks gives the start on the family's own torus.** -/
theorem ownTorusStart_of_ownStart (h : FamilyOwnStart) : FamilyOwnTorusStart := by
  intro g hg C hm o S F c hc
  obtain ⟨B₀, -, hRB⟩ := family_reserveBudget 4 C.path.levels
  generalize TorusFactor.reserve (Real.log (16 * 3 ^ (4 - 1))) (((2 * (4 - 1) : ℕ)) : ℝ) B₀
      (fun j => ((C.path.levels.clock.schedule.block j : ℕ+) : ℕ)) = τ at hRB
  have hb0 : 2 ≤ ((C.S.block 0 : ℕ+) : ℕ) := (hRB 0).1
  have hτ0 : 0 ≤ τ 0 := (hRB 0).2.1
  have hθ := BoxWinding.theta_pos 4 hb0
  have hE0 : 0 < Real.exp (-τ 0) := Real.exp_pos _
  have hE1 : Real.exp (-τ 0) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hc0 : 0 < BoxWinding.theta 4 ((C.S.block 0 : ℕ+) : ℕ) * Real.exp (-τ 0) / 2 := by positivity
  obtain ⟨Δ, hΔ, hev⟩ := h g hg C hm o S F _ hc0
  obtain ⟨P₀, hP₀⟩ := exists_nat_gt (-(2 / Δ) * Real.log (32 * c))
  refine ⟨Δ / 2, by positivity, ?_⟩
  filter_upwards [hev, eventually_period_ge C o P₀] with x hx hp
  obtain ⟨k, n₀, n₁, hn, h1, h0⟩ := hx
  have hβ := beta_nonneg hm x.1 x.2
  have ha := C.S.a_pos x.1
  have ht0 : 0 ≤ Δ * (C.S.a x.1 * ((n₀ : ℕ) : ℝ)) :=
    mul_nonneg hΔ.le (mul_nonneg ha.le (Nat.cast_nonneg _))
  have hρ0 : 0 < Real.exp (-(Δ * (C.S.a x.1 * ((n₀ : ℕ) : ℝ)))) := Real.exp_pos _
  have hρ1 : Real.exp (-(Δ * (C.S.a x.1 * ((n₀ : ℕ) : ℝ)))) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  -- the start, for the doubling
  have hnd2 : BoxWinding.nd 2 (TorusExtension.torusL g.core (C.beta x.1 x.2)) (fun _ => (n₀ : ℕ))
      ≤ BoxWinding.theta 4 ((C.S.block 0 : ℕ+) : ℕ) * Real.exp (-τ 0) / 2
        * Real.exp (-(Δ * (C.S.a x.1 * ((n₀ : ℕ) : ℝ)))) := by
    rw [TorusWinding.nd_cube g.core _ (by norm_num : 0 < 2) h1]
    have e16 : (((2 : ℕ) : ℝ)) ^ 4 = 16 := by norm_num
    rw [e16]
    exact h0
  have h2 : Real.exp (-τ 0) * Real.exp (-(Δ * (C.S.a x.1 * ((n₀ : ℕ) : ℝ)))) ≤ 1 := by nlinarith
  have h3 : BoxWinding.theta 4 ((C.S.block 0 : ℕ+) : ℕ) * Real.exp (-τ 0) / 2
        * Real.exp (-(Δ * (C.S.a x.1 * ((n₀ : ℕ) : ℝ))))
      ≤ BoxWinding.theta 4 ((C.S.block 0 : ℕ+) : ℕ) := by
    nlinarith [mul_le_mul_of_nonneg_left h2 hθ.le]
  have hθ2 : BoxWinding.theta 4 ((C.S.block 0 : ℕ+) : ℕ) ≤ BoxWinding.theta 4 2 :=
    theta_anti 4 (by norm_num) hb0
  have hthr : BoxWinding.nd 2 (TorusExtension.torusL g.core (C.beta x.1 x.2)) (fun _ => (n₀ : ℕ))
      ≤ BoxWinding.theta (Fintype.card (Fin 4)) 2 := by
    rw [Fintype.card_fin]
    linarith
  -- the change of factor to their first block
  have hy : FactorChange.Pos (fun _ : Fin 4 => (n₀ : ℕ)) := fun _ => n₀.pos
  have hcf := torus_change_of_factor g.core (C.beta x.1 x.2) hβ (b := 2) le_rfl
    (c := ((C.S.block 0 : ℕ+) : ℕ)) (by omega) hy hthr
  have hstart : BoxWinding.nd ((C.S.block 0 : ℕ+) : ℕ) (TorusExtension.torusL g.core (C.beta x.1 x.2))
        (fun _ => (n₀ : ℕ))
      ≤ BoxWinding.theta 4 ((C.S.block 0 : ℕ+) : ℕ)
        * (Real.exp (-(Δ * (C.S.a x.1 * ((n₀ : ℕ) : ℝ)))) * Real.exp (-τ 0)) := by
    have e : 2 * (BoxWinding.theta 4 ((C.S.block 0 : ℕ+) : ℕ) * Real.exp (-τ 0) / 2
          * Real.exp (-(Δ * (C.S.a x.1 * ((n₀ : ℕ) : ℝ)))))
        = BoxWinding.theta 4 ((C.S.block 0 : ℕ+) : ℕ)
          * (Real.exp (-(Δ * (C.S.a x.1 * ((n₀ : ℕ) : ℝ)))) * Real.exp (-τ 0)) := by ring
    linarith
  -- the chain through their first `k` blocks, back to the doubling
  have hd := own_doubling_le g.core (C.beta x.1 x.2) hβ hRB hρ0.le hρ1 hstart k hn
    (n' := 2 * C.side x.1 x.2) (by rw [PNat.mul_coe]; rfl)
  set L : ℝ := C.S.a x.1 * (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ) with hL
  have eside : (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ)
      = (BlockRoute.W (fun j => ((C.S.block j : ℕ+) : ℕ)) k : ℝ) * ((n₀ : ℕ) : ℝ) := by
    rw [hn]; push_cast; ring
  have e : Real.exp (-(Δ * (C.S.a x.1 * ((n₀ : ℕ) : ℝ))))
        ^ (BlockRoute.W (fun j => ((C.S.block j : ℕ+) : ℕ)) k) = Real.exp (-(Δ * L)) := by
    rw [← Real.exp_nat_mul, hL, eside]
    congr 1
    ring
  rw [e] at hd
  -- the prefactor: `e^{−ΔL}/32 ≤ c e^{−(Δ/2)L}` once the period is large
  have hper : L = (((C.S.period x.2 : ℕ+) : ℕ) : ℝ) := C.S.span_side x.1 x.2
  have hpR : (P₀ : ℝ) ≤ L := by rw [hper]; exact_mod_cast hp
  have hk : Δ / 2 * (-(2 / Δ) * Real.log (32 * c)) = -Real.log (32 * c) := by field_simp
  have hlt : -(Δ / 2 * L) ≤ Real.log (32 * c) := by
    have := mul_le_mul_of_nonneg_left (hP₀.le.trans hpR) (by positivity : (0 : ℝ) ≤ Δ / 2)
    linarith
  have hexp : Real.exp (-(Δ / 2 * L)) ≤ 32 * c := by
    calc Real.exp (-(Δ / 2 * L)) ≤ Real.exp (Real.log (32 * c)) := Real.exp_le_exp.mpr hlt
      _ = 32 * c := Real.exp_log (by positivity)
  have hsplit : Real.exp (-(Δ * L)) = Real.exp (-(Δ / 2 * L)) * Real.exp (-(Δ / 2 * L)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hpos := Real.exp_pos (-(Δ / 2 * L))
  unfold StiffnessDoor.doublingDefect
  calc Real.log (YM.Wilson.partition g.core (C.side x.1 x.2) (C.beta x.1 x.2))
        - Real.log (YM.Wilson.partition g.core (2 * C.side x.1 x.2) (C.beta x.1 x.2)) / 16
      ≤ Real.exp (-(Δ * L)) / 32 := hd
    _ = Real.exp (-(Δ / 2 * L)) * Real.exp (-(Δ / 2 * L)) / 32 := by rw [hsplit]
    _ ≤ (32 * c) * Real.exp (-(Δ / 2 * L)) / 32 := by
        gcongr
    _ = c * Real.exp (-(Δ / 2 * L)) := by ring

/-- **The start may be taken on the family's own torus.** -/
theorem ownStart_iff_ownTorusStart : FamilyOwnStart ↔ FamilyOwnTorusStart :=
  ⟨ownTorusStart_of_ownStart, ownStart_of_ownTorusStart⟩

/-! ### The split, for every centre datum -/

open FluxSplit in
/-- **The split start for every centre datum (open; equivalent to `FamilyOwnStart`).** `SplitDoor.FamilySplitStart`
with the centre datum in the time axis universal instead of existential. -/
def FamilySplitStartEvery : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∀ C : YM.Family g.core, C.Makes →
    ∀ (o : YM.Extraction.Order) (S : YM.Table C.book), YM.Spec.Final C o S →
      ∀ c : ℝ, 0 < c → ∃ Δ : ℝ, 0 < Δ ∧
        ∀ᶠ x in o.fuse, ∀ (q : ℕ) (z : g.core.El) (_ : ∀ h, z * h = h * z) (hzq : z ^ (q + 1) = 1)
          (i : Flat YM.timeAxis) (s₁ : Per (C.side x.1 x.2)) (s₂ : Per (2 * C.side x.1 x.2)),
          deficit (partition g.core (C.side x.1 x.2) (C.beta x.1 x.2))
              (twisted (q := q + 1) YM.timeAxis (C.beta x.1 x.2) z i s₁)
            ≤ min (1 / 2) (c / 4 * Real.exp (-(Δ * (C.S.a x.1 * (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ))))) ∧
          deficit (partition g.core (2 * C.side x.1 x.2) (C.beta x.1 x.2))
              (twisted (n := 2 * C.side x.1 x.2) (q := q + 1) YM.timeAxis (C.beta x.1 x.2) z i s₂) < 1 ∧
          Real.log (noFlux YM.timeAxis (C.beta x.1 x.2) hzq i s₁)
              - Real.log (noFlux (n := 2 * C.side x.1 x.2) YM.timeAxis (C.beta x.1 x.2) hzq i s₂) / 16
            ≤ c / 2 * Real.exp (-(Δ * (C.S.a x.1 * (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ))))

open FluxSplit in
/-- **The start on the family's own torus gives both halves, for every centre datum.** -/
theorem splitStartEvery_of_ownTorusStart (h : FamilyOwnTorusStart) : FamilySplitStartEvery := by
  intro g hg C hm o S F c hc
  set c' : ℝ := min (c / 8) (1 / 262144) with hc'
  have hc'0 : 0 < c' := lt_min (by positivity) (by norm_num)
  have hc'1 : c' ≤ c / 8 := min_le_left _ _
  have hc'2 : c' ≤ 1 / 262144 := min_le_right _ _
  obtain ⟨Δ, hΔ, hev⟩ := h g hg C hm o S F c' hc'0
  refine ⟨Δ, hΔ, hev.mono fun x hx => ?_⟩
  intro q z hz hzq i s₁ s₂
  have hβ := beta_nonneg hm x.1 x.2
  obtain ⟨m, hm'⟩ := VortexDecay.side_even C x
  set E := Real.exp (-(Δ * (C.S.a x.1 * (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ)))) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hE1 : E ≤ 1 := Real.exp_le_one_iff.mpr (by
    have := mul_nonneg hΔ.le (mul_nonneg (C.S.a_pos x.1).le (Nat.cast_nonneg (((C.side x.1 x.2 : ℕ+) : ℕ))))
    linarith)
  set D := StiffnessDoor.doublingDefect g (C.side x.1 x.2) (C.beta x.1 x.2) with hDdef
  have hD : D ≤ c' * E := hx
  have hD0 : 0 ≤ D := doublingDefect_nonneg g _ hβ
  have hc'E : c' * E ≤ c' := by nlinarith
  have hDs : D ≤ 1 / 262144 := by linarith
  -- the doubled cube
  have hD2 := doublingDefect_double_le g (C.side x.1 x.2) hβ hDs
  have hDsq : D ^ 2 ≤ (c' * E) ^ 2 := pow_le_pow_left₀ hD0 hD 2
  -- the vortex deficits
  have hΦ₁ : deficit (partition g.core (C.side x.1 x.2) (C.beta x.1 x.2))
      (twisted (q := q + 1) YM.timeAxis (C.beta x.1 x.2) z i s₁) ≤ 2 * D := by
    rw [VortexDecay.deficit_eq_vortexDeficit]
    exact FluxCost.vortexDeficit_le g _ hβ hz hzq i s₁
  have hΦ₂ : deficit (partition g.core (2 * C.side x.1 x.2) (C.beta x.1 x.2))
      (twisted (n := 2 * C.side x.1 x.2) (q := q + 1) YM.timeAxis (C.beta x.1 x.2) z i s₂)
        ≤ 2 * StiffnessDoor.doublingDefect g (2 * C.side x.1 x.2) (C.beta x.1 x.2) := by
    rw [VortexDecay.deficit_eq_vortexDeficit]
    exact FluxCost.vortexDeficit_le g _ hβ hz hzq i s₂
  set t₂ : ℝ := 32768 * (c' * E) ^ 2 with ht₂
  have ht₂0 : 0 ≤ t₂ := by positivity
  have hΦ₂t : deficit (partition g.core (2 * C.side x.1 x.2) (C.beta x.1 x.2))
      (twisted (n := 2 * C.side x.1 x.2) (q := q + 1) YM.timeAxis (C.beta x.1 x.2) z i s₂) ≤ t₂ := by
    nlinarith
  have hc'sq : (c' * E) ^ 2 ≤ c' * (1 / 262144) := by
    have h1 : (c' * E) ^ 2 ≤ c' * E * (1 / 262144) := by
      rw [sq]; exact mul_le_mul_of_nonneg_left (hc'E.trans hc'2) (by positivity)
    nlinarith
  have ht₂half : t₂ ≤ 1 / 2 := by
    have : c' * (1 / 262144) ≤ 1 / 262144 * (1 / 262144) := by nlinarith
    nlinarith
  have hΦ₂min : deficit (partition g.core (2 * C.side x.1 x.2) (C.beta x.1 x.2))
      (twisted (n := 2 * C.side x.1 x.2) (q := q + 1) YM.timeAxis (C.beta x.1 x.2) z i s₂)
        ≤ min (1 / 2) t₂ := le_min (hΦ₂t.trans ht₂half) hΦ₂t
  have hΦ₂1 : deficit (partition g.core (2 * C.side x.1 x.2) (C.beta x.1 x.2))
      (twisted (n := 2 * C.side x.1 x.2) (q := q + 1) YM.timeAxis (C.beta x.1 x.2) z i s₂) < 1 := by
    linarith
  have hΦ₁1 : deficit (partition g.core (C.side x.1 x.2) (C.beta x.1 x.2))
      (twisted (q := q + 1) YM.timeAxis (C.beta x.1 x.2) z i s₁) < 1 := by
    have : 2 * D ≤ 2 / 262144 := by linarith
    linarith
  refine ⟨?_, hΦ₂1, ?_⟩
  · -- the vortex deficit at the own torus
    refine le_min ?_ ?_
    · have : 2 * D ≤ 2 / 262144 := by linarith
      linarith
    · have : 2 * (c' * E) ≤ c / 4 * E := by nlinarith
      linarith
  · -- the no-flux defect
    have hs := (doublingDefect_split YM.timeAxis hβ hz hzq i s₁ s₂ hm' hΦ₁1 hΦ₂1).1
    have hr := SplitDoor.ratio_le ht₂0 hΦ₂min
    have hDD : Real.log (partition g.core (C.side x.1 x.2) (C.beta x.1 x.2))
        - Real.log (partition g.core (2 * C.side x.1 x.2) (C.beta x.1 x.2)) / 16 = D := rfl
    rw [hDD] at hs
    have h4096 : t₂ / 8 ≤ c' * E := by
      have : (c' * E) ^ 2 ≤ c' * E * (1 / 262144) := by
        rw [sq]; exact mul_le_mul_of_nonneg_left (hc'E.trans hc'2) (by positivity)
      nlinarith
    have hfin : 2 * (c' * E) ≤ c / 2 * E := by nlinarith
    linarith

/-- The trivial centre datum (`z = 1`) gives `SplitDoor.FamilySplitStart`. -/
theorem splitStart_of_every (h : FamilySplitStartEvery) : SplitDoor.FamilySplitStart := by
  intro g hg C hm o S F c hc
  obtain ⟨Δ, hΔ, hev⟩ := h g hg C hm o S F c hc
  refine ⟨Δ, hΔ, hev.mono fun x hx => ?_⟩
  obtain ⟨m, hm'⟩ := VortexDecay.side_even C x
  have hz : ∀ h : g.core.El, (1 : g.core.El) * h = h * 1 := fun h => by rw [one_mul, mul_one]
  have hzq : (1 : g.core.El) ^ (0 + 1) = 1 := one_pow _
  have i0 : Flat YM.timeAxis := ⟨0, by decide⟩
  obtain ⟨H1, H2, H3⟩ := hx 0 1 hz hzq i0 0 0
  exact ⟨YM.timeAxis, i0, 0, 1, hz, hzq, 0, 0, m, hm', H1, H2, H3⟩

/-- **The start is the split start**: `FamilyOwnStart ↔ SplitDoor.FamilySplitStart`. -/
theorem ownStart_iff_splitStart : FamilyOwnStart ↔ SplitDoor.FamilySplitStart :=
  ⟨fun h => splitStart_of_every (splitStartEvery_of_ownTorusStart (ownTorusStart_of_ownStart h)),
    SplitDoor.ownStart_of_split⟩

/-- **The start is the split start for every centre datum.** -/
theorem ownStart_iff_splitStartEvery : FamilyOwnStart ↔ FamilySplitStartEvery :=
  ⟨fun h => splitStartEvery_of_ownTorusStart (ownTorusStart_of_ownStart h),
    fun h => SplitDoor.ownStart_of_split (splitStart_of_every h)⟩

/-- **The terminal from the start on the family's own torus.** -/
theorem jointExistenceWithGap_of_ownTorusStart (h : FamilyOwnTorusStart) : JointExistenceWithGap :=
  jointExistenceWithGap_of_ownStart (ownStart_of_ownTorusStart h)

end YangMills
