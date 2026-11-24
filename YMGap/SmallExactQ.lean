import YMGap.SignedTail
import YMGap.QGas

/-!
# A closed `ℤ_q` field with few faces is a coboundary, and the tail (2026-11-24)

## Where this comes from

Tom, 2026-11-24: "The ℤ_q gas (#1)", steps (D1) and (D2) of `scratch_zqsectors/PLAN.md`. `QGas` wrote `G(τ)` as the
gas of connected supports with the activities `A_τ(γ)`, and `act_eq_of_exact`: a polymer all of whose closed fields are
coboundaries has `A_τ = A_0` for every cycle. For `ℤ/2` the record proved that a closed field with fewer faces than the
periods is a coboundary (`SmallExact`) and bounded the difference of the two cluster sums (`SignedTail`). Here the same
with signs, for every `q`.

## How

The standard homotopy on the torus with an empty level on each of the axes `0`, `1`, `2` (`t₀`, `u₀`, `v₀`):

* `s_b`, `b ≠ 0`, is the primitive of `ω_{0b}` along the axis `0` from `t₀` (`lineP`). On a face of a plane `(b, c)`
  away from `0` the signed cube equation `∂_b ω_{0c} − ∂_c ω_{0b} = ∂_0 ω_{bc}` (`plane_pt12`, `plane_pt13`,
  `plane_pt23`, from `cube3`, `cube2`, `cube1`) telescopes to `ω_{bc}` (`face_bc`).
* Across `t₀` the primitive jumps by the line sum `S_b` (`lineS`); the line sums are a closed 1-form of the transverse
  axes (`lineS_closed`). `s_0 = −[x₀ + 1 = t₀] h`, `h` the primitive of `S_1` along the axis `1` from `u₀` (`hP`, `S0`),
  has `∂_b h = S_b` (`hP_step1`, `hP_step_ne`) once the plane sum of `ω_{01}` vanishes, which it does: it is constant
  along the axis `2` and zero at `v₀` (`planeS_zero`). So `∂_0 s_b − ∂_b s_0 = ω_{0b}` (`face_0b`).

In `ℤ/2` the sign of `s_0` is invisible; here it is the only change in the construction.

## What is here

* `sum_diff`, `prim_four`, `prim_sub` (on the circle `ZMod L`, with the record's `SmallExact.prim`).
* **`exact_of_levels`**, `exists_level`, **`exact_of_card_lt`**: a closed `ℤ_q` field with fewer nonzero faces than each
  of the periods `x 0`, `x 1`, `x 2` is `d₁ s`.
* **`act_eq_of_small`**, **`act_eq_of_small_slab`**: on `(M; n, n, n)` a polymer with fewer than `n` faces has
  `A_τ(γ) = A_0(γ)` for every `ℤ_q` 2-cycle `τ`, whatever `M`.
* **`log_xGq_sub_le`** (the tail): for every `t ≥ y_q(β)` at which `QGas.log_xGq`'s readiness holds,
  `|log G(τ) − log G(0)| ≤ 2 (y_q/t)^n · n⁴ γ_t (1 − 4γ_t)⁻¹` (`SignedTail.epsTail`), uniformly in the 2-cycle `τ`. The
  comparison gas is `t^{|γ|}`, ready by `QGas.ready_of_le`; the generic `SignedTail.abs_logSum_sub_le` does the rest.

## Not here, and the route

The time covering of fibre two for `G(0)` (step (D3)), the cycle count and the door (step (E)). On no route yet, for the
same reason as `QGas`: it is the `ℤ_q` half of `SectorProductQ.BlockHalvesQ`, which reaches the door
`jointExistenceWithGap_of_blockZq` with step (E).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.SmallExactQ

open Function Finset Matrix
open YM YM.Lattice YM.Wilson YM.Slice
open YangMills.TorusLattice YangMills.TorusTwist YangMills.SectorTorus YangMills.Z2Poisson YangMills.Z2Torus
open YangMills.SectorCycles YangMills.SectorCyclesQ YangMills.SmallExact

variable {q : ℕ} [NeZero q]

/-- Round the whole circle the differences cancel. -/
lemma sum_diff {L : ℕ} [NeZero L] {A : Type*} [AddCommGroup A] (G : ZMod L → A) :
    ∑ w, (G (w + 1) - G w) = 0 := by
  have h := Equiv.sum_comp (Equiv.addRight (1 : ZMod L)) G
  simp only [Equiv.coe_addRight] at h
  rw [sum_sub_distrib, h, sub_self]

lemma prim_four {L : ℕ} [NeZero L] {A : Type*} [AddCommGroup A] (t : ZMod L) (g₁ g₂ g₃ g₄ : ZMod L → A)
    (z : ZMod L) : prim t (fun w => g₁ w + g₂ w - g₃ w - g₄ w) z = prim t g₁ z + prim t g₂ z - prim t g₃ z - prim t g₄ z := by
  simp only [prim, sum_add_distrib, sum_sub_distrib]

lemma prim_sub {L : ℕ} [NeZero L] {A : Type*} [AddCommGroup A] (t : ZMod L) (g₁ g₂ : ZMod L → A) (z : ZMod L) :
    prim t (fun w => g₁ w - g₂ w) z = prim t g₁ z - prim t g₂ z := by
  simp only [prim, sum_sub_distrib]

section Torus

variable {x : Axis → Side} (ω : XFace x → ZMod q)

/-! ## The signed cube equations -/

lemma cube3 (hω : xd2q q x *ᵥ ω = 0) (P : XSite x) :
    (ω (P + xstep x 2, q01) - ω (P, q01)) - (ω (P + xstep x 1, q02) - ω (P, q02))
      + (ω (P + xstep x 0, q12) - ω (P, q12)) = 0 := by
  have h : (xd2q q x *ᵥ ω) (P, 3) = 0 := by rw [hω]; rfl
  rw [xd2q_mulVec, sum_plaqAxes] at h
  simp [InQ, thirdAx, cubeSign, q01, q02, q03, q12, q13, q23] at h
  simp only [q01, q02, q03, q12, q13, q23]
  linear_combination h

lemma cube2 (hω : xd2q q x *ᵥ ω = 0) (P : XSite x) :
    (ω (P + xstep x 3, q01) - ω (P, q01)) - (ω (P + xstep x 1, q03) - ω (P, q03))
      + (ω (P + xstep x 0, q13) - ω (P, q13)) = 0 := by
  have h : (xd2q q x *ᵥ ω) (P, 2) = 0 := by rw [hω]; rfl
  rw [xd2q_mulVec, sum_plaqAxes] at h
  simp [InQ, thirdAx, cubeSign, q01, q02, q03, q12, q13, q23] at h
  simp only [q01, q02, q03, q12, q13, q23]
  linear_combination h

lemma cube1 (hω : xd2q q x *ᵥ ω = 0) (P : XSite x) :
    (ω (P + xstep x 3, q02) - ω (P, q02)) - (ω (P + xstep x 2, q03) - ω (P, q03))
      + (ω (P + xstep x 0, q23) - ω (P, q23)) = 0 := by
  have h : (xd2q q x *ᵥ ω) (P, 1) = 0 := by rw [hω]; rfl
  rw [xd2q_mulVec, sum_plaqAxes] at h
  simp [InQ, thirdAx, cubeSign, q01, q02, q03, q12, q13, q23] at h
  simp only [q01, q02, q03, q12, q13, q23]
  linear_combination h

/-- The cube with the axes `0, b, c` along the line through `p` in the direction `0`:
`∂_b ω_{0c} − ∂_c ω_{0b} = ∂_0 ω_{bc}`. -/
abbrev PlanePt (b c : Axis) (qb qc qbc : AxPair) : Prop := ∀ (p : XSite x) (z : Per (x 0)),
  ω (update p 0 z + xstep x b, qc) - ω (update p 0 z, qc) - ω (update p 0 z + xstep x c, qb) + ω (update p 0 z, qb)
    = ω (update p 0 (z + 1), qbc) - ω (update p 0 z, qbc)

lemma plane_pt12 (hω : xd2q q x *ᵥ ω = 0) : PlanePt ω 1 2 q01 q02 q12 := by
  intro p z
  have h := cube3 ω hω (update p 0 z)
  rw [upd_add_step p 0 z] at h
  linear_combination -h

lemma plane_pt13 (hω : xd2q q x *ᵥ ω = 0) : PlanePt ω 1 3 q01 q03 q13 := by
  intro p z
  have h := cube2 ω hω (update p 0 z)
  rw [upd_add_step p 0 z] at h
  linear_combination -h

lemma plane_pt23 (hω : xd2q q x *ᵥ ω = 0) : PlanePt ω 2 3 q02 q03 q23 := by
  intro p z
  have h := cube1 ω hω (update p 0 z)
  rw [upd_add_step p 0 z] at h
  linear_combination -h

/-! ## The primitive along the axis `0` -/

variable (t₀ : Per (x 0)) (u₀ : Per (x 1))

/-- The faces of the plane `pr` down the line along the axis `0`, from the level `t₀` to the site. -/
def lineP (pr : AxPair) (p : XSite x) : ZMod q :=
  prim t₀ (fun z : Per (x 0) => ω (update p 0 z, pr)) (p 0)

/-- The faces of the plane `pr` over the whole line along the axis `0`. -/
def lineS (pr : AxPair) (p : XSite x) : ZMod q := ∑ z : Per (x 0), ω (update p 0 z, pr)

lemma lineP_step0 (pr : AxPair) (p : XSite x) :
    lineP ω t₀ pr (p + xstep x 0) + (if p 0 + 1 = t₀ then lineS ω pr p else 0)
      = lineP ω t₀ pr p + ω (p, pr) := by
  have h := prim_succ t₀ (fun z : Per (x 0) => ω (update p 0 z, pr)) (p 0)
  simp only [update_eq_self] at h
  unfold lineP lineS
  simp only [upd_step_self, step_apply_self]
  exact h

lemma lineP_step_ne (pr : AxPair) (p : XSite x) {c : Axis} (hc : (0 : Axis) ≠ c) :
    lineP ω t₀ pr (p + xstep x c)
      = prim t₀ (fun z : Per (x 0) => ω (update p 0 z + xstep x c, pr)) (p 0) := by
  unfold lineP
  simp only [upd_step_ne p hc, step_apply_ne p hc]

/-- **A face of a plane `(b, c)` away from the axis `0`**: `∂_b s_c − ∂_c s_b = ω_{bc}`. -/
lemma face_bc (qb qc qbc : AxPair) {b c : Axis} (hb : (0 : Axis) ≠ b) (hc : (0 : Axis) ≠ c)
    (hpt : PlanePt ω b c qb qc qbc) (H0 : ∀ p pr, p 0 = t₀ → ω (p, pr) = 0) (p : XSite x) :
    lineP ω t₀ qb p + lineP ω t₀ qc (p + xstep x b) - lineP ω t₀ qb (p + xstep x c) - lineP ω t₀ qc p
      = ω (p, qbc) := by
  rw [lineP_step_ne ω t₀ qc p hb, lineP_step_ne ω t₀ qb p hc]
  unfold lineP
  rw [← prim_four]
  have e : (fun z : Per (x 0) => ω (update p 0 z, qb) + ω (update p 0 z + xstep x b, qc)
      - ω (update p 0 z + xstep x c, qb) - ω (update p 0 z, qc))
      = fun z : Per (x 0) => ω (update p 0 (z + 1), qbc) - ω (update p 0 z, qbc) := by
    funext z; rw [← hpt p z]; ring
  rw [e]
  have h := prim_diff t₀ (fun z : Per (x 0) => ω (update p 0 z, qbc)) (p 0)
  simp only [update_eq_self] at h
  rw [h, H0 (update p 0 t₀) qbc (by simp), sub_zero]

/-! ## The sums over whole lines, and their primitive along the axis `1` -/

lemma lineS_step_ne (pr : AxPair) (p : XSite x) {c : Axis} (hc : (0 : Axis) ≠ c) :
    lineS ω pr (p + xstep x c) = ∑ z : Per (x 0), ω (update p 0 z + xstep x c, pr) := by
  unfold lineS
  simp only [upd_step_ne p hc]

/-- **The sums over whole lines are a closed field of the transverse axes**: `∂_b S_c − ∂_c S_b = 0`. -/
lemma lineS_closed (qb qc qbc : AxPair) {b c : Axis} (hb : (0 : Axis) ≠ b) (hc : (0 : Axis) ≠ c)
    (hpt : PlanePt ω b c qb qc qbc) (P : XSite x) :
    lineS ω qc (P + xstep x b) - lineS ω qc P - lineS ω qb (P + xstep x c) + lineS ω qb P = 0 := by
  rw [lineS_step_ne ω qc P hb, lineS_step_ne ω qb P hc]
  unfold lineS
  rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  refine (sum_congr rfl fun z _ => hpt P z).trans ?_
  exact sum_diff (fun z : Per (x 0) => ω (update P 0 z, qbc))

/-- The primitive along the axis `1`, from the level `u₀`, of the line sums of the plane `(0, 1)`. -/
def hP (p : XSite x) : ZMod q :=
  prim u₀ (fun w : Per (x 1) => lineS ω q01 (update p 1 w)) (p 1)

/-- The sum of the faces of the plane `(0, 1)` over the whole coordinate plane through the site. -/
def planeS (p : XSite x) : ZMod q := ∑ w : Per (x 1), lineS ω q01 (update p 1 w)

lemma hP_step1 (hF : ∀ p : XSite x, planeS ω p = 0) (p : XSite x) :
    hP ω u₀ (p + xstep x 1) - hP ω u₀ p = lineS ω q01 p := by
  have h := prim_succ u₀ (fun w : Per (x 1) => lineS ω q01 (update p 1 w)) (p 1)
  have hF' : (∑ w : Per (x 1), lineS ω q01 (update p 1 w)) = 0 := hF p
  simp only [update_eq_self, hF', ite_self, add_zero] at h
  have e : hP ω u₀ (p + xstep x 1)
      = prim u₀ (fun w : Per (x 1) => lineS ω q01 (update p 1 w)) (p 1 + 1) := by
    unfold hP
    simp only [upd_step_self, step_apply_self]
  rw [e, h]
  unfold hP
  ring

lemma hP_step_ne (qb : AxPair) {b : Axis} (hb : (1 : Axis) ≠ b)
    (hcl : ∀ P : XSite x,
      lineS ω qb (P + xstep x 1) - lineS ω qb P - lineS ω q01 (P + xstep x b) + lineS ω q01 P = 0)
    (hbase : ∀ P : XSite x, P 1 = u₀ → lineS ω qb P = 0) (p : XSite x) :
    hP ω u₀ (p + xstep x b) - hP ω u₀ p = lineS ω qb p := by
  have e : hP ω u₀ (p + xstep x b)
      = prim u₀ (fun w : Per (x 1) => lineS ω q01 (update p 1 w + xstep x b)) (p 1) := by
    unfold hP
    simp only [upd_step_ne p hb, step_apply_ne p hb]
  rw [e]
  unfold hP
  rw [← prim_sub]
  have e2 : (fun w : Per (x 1) => lineS ω q01 (update p 1 w + xstep x b) - lineS ω q01 (update p 1 w))
      = fun w : Per (x 1) => lineS ω qb (update p 1 (w + 1)) - lineS ω qb (update p 1 w) := by
    funext w
    have h := hcl (update p 1 w)
    rw [upd_add_step p 1 w] at h
    linear_combination -h
  rw [e2]
  have h := prim_diff u₀ (fun w : Per (x 1) => lineS ω qb (update p 1 w)) (p 1)
  simp only [update_eq_self] at h
  rw [h, hbase (update p 1 u₀) (by simp), sub_zero]

/-- The sum over the plane `(0, 1)` does not change along the axis `2`. -/
lemma planeS_step
    (hcl : ∀ P : XSite x,
      lineS ω q02 (P + xstep x 1) - lineS ω q02 P - lineS ω q01 (P + xstep x 2) + lineS ω q01 P = 0)
    (p : XSite x) : planeS ω (p + xstep x 2) = planeS ω p := by
  have h12 : (1 : Axis) ≠ 2 := by decide
  have h : ∑ w : Per (x 1), (lineS ω q01 (update p 1 w + xstep x 2) - lineS ω q01 (update p 1 w)) = 0 := by
    refine (sum_congr rfl fun w _ => ?_).trans (sum_diff (fun w : Per (x 1) => lineS ω q02 (update p 1 w)))
    have h := hcl (update p 1 w)
    rw [upd_add_step p 1 w] at h
    linear_combination -h
  rw [sum_sub_distrib, sub_eq_zero] at h
  unfold planeS
  simp only [upd_step_ne p h12]
  exact h

/-- **The sum over the plane `(0, 1)` vanishes** when a level of the axis `2` has no face. -/
lemma planeS_zero
    (hcl : ∀ P : XSite x,
      lineS ω q02 (P + xstep x 1) - lineS ω q02 P - lineS ω q01 (P + xstep x 2) + lineS ω q01 P = 0)
    (v₀ : Per (x 2)) (H2 : ∀ p pr, p 2 = v₀ → ω (p, pr) = 0) (p : XSite x) : planeS ω p = 0 := by
  have hstep : ∀ v : Per (x 2), planeS ω (update p 2 (v + 1)) = planeS ω (update p 2 v) := by
    intro v
    rw [← upd_add_step p 2 v]
    exact planeS_step ω hcl _
  have hc := const_of_step (fun v : Per (x 2) => planeS ω (update p 2 v)) hstep (p 2) v₀
  simp only [update_eq_self] at hc
  rw [hc]
  unfold planeS lineS
  refine sum_eq_zero fun w _ => sum_eq_zero fun z _ => H2 _ _ ?_
  rw [update_of_ne (by decide : (2 : Axis) ≠ 0), update_of_ne (by decide : (2 : Axis) ≠ 1), update_self]

/-! ## The field on the links -/

/-- On the links along the axis `0`: zero, except across the level `t₀`, where it is `−hP`. -/
def S0 (p : XSite x) : ZMod q := if p 0 + 1 = t₀ then -hP ω u₀ p else 0

/-- **The field on the links whose signed coboundary is `ω`.** -/
def edge (l : XEdge x) : ZMod q :=
  ![S0 ω t₀ u₀ l.1, lineP ω t₀ q01 l.1, lineP ω t₀ q02 l.1, lineP ω t₀ q03 l.1] l.2

/-- **A face of a plane `(0, b)`**: `∂_0 s_b − ∂_b s_0 = ω_{0b}`, the primitive's step and the correction across the
level `t₀`. -/
lemma face_0b (qb : AxPair) {b : Axis} (hb : (0 : Axis) ≠ b)
    (hh : ∀ p : XSite x, hP ω u₀ (p + xstep x b) - hP ω u₀ p = lineS ω qb p) (p : XSite x) :
    S0 ω t₀ u₀ p + lineP ω t₀ qb (p + xstep x 0) - S0 ω t₀ u₀ (p + xstep x b) - lineP ω t₀ qb p
      = ω (p, qb) := by
  have h1 := lineP_step0 ω t₀ qb p
  have h2 : S0 ω t₀ u₀ p - S0 ω t₀ u₀ (p + xstep x b)
      = if p 0 + 1 = t₀ then lineS ω qb p else 0 := by
    unfold S0
    rw [step_apply_ne p hb]
    split_ifs with hw
    · rw [← hh p]; ring
    · exact sub_zero 0
  linear_combination h1 + h2

/-! ## The theorem -/

variable {ω}

/-- **A closed `ℤ_q` field with an empty level on each of the axes `0`, `1`, `2` is a coboundary.** -/
theorem exact_of_levels (hω : xd2q q x *ᵥ ω = 0) (t₀ : Per (x 0)) (u₀ : Per (x 1)) (v₀ : Per (x 2))
    (H0 : ∀ p pr, p 0 = t₀ → ω (p, pr) = 0) (H1 : ∀ p pr, p 1 = u₀ → ω (p, pr) = 0)
    (H2 : ∀ p pr, p 2 = v₀ → ω (p, pr) = 0) : ∃ s : XEdge x → ZMod q, xd1q q x *ᵥ s = ω := by
  have pt12 := plane_pt12 ω hω
  have pt13 := plane_pt13 ω hω
  have pt23 := plane_pt23 ω hω
  have cl12 : ∀ P : XSite x,
      lineS ω q02 (P + xstep x 1) - lineS ω q02 P - lineS ω q01 (P + xstep x 2) + lineS ω q01 P = 0 :=
    lineS_closed ω q01 q02 q12 (by decide) (by decide) pt12
  have cl13 : ∀ P : XSite x,
      lineS ω q03 (P + xstep x 1) - lineS ω q03 P - lineS ω q01 (P + xstep x 3) + lineS ω q01 P = 0 :=
    lineS_closed ω q01 q03 q13 (by decide) (by decide) pt13
  have hF : ∀ p : XSite x, planeS ω p = 0 := planeS_zero ω cl12 v₀ H2
  have base : ∀ (pr : AxPair) (P : XSite x), P 1 = u₀ → lineS ω pr P = 0 := by
    intro pr P hP1
    unfold lineS
    refine sum_eq_zero fun z _ => H1 _ _ ?_
    rw [update_of_ne (by decide : (1 : Axis) ≠ 0)]
    exact hP1
  have hh1 := hP_step1 ω u₀ hF
  have hh2 := hP_step_ne ω u₀ q02 (b := 2) (by decide) cl12 (base q02)
  have hh3 := hP_step_ne ω u₀ q03 (b := 3) (by decide) cl13 (base q03)
  refine ⟨edge ω t₀ u₀, ?_⟩
  funext f
  obtain ⟨p, pr⟩ := f
  rw [xd1q_mulVec]
  have hq : pr ∈ ({q01, q02, q03, q12, q13, q23} : Finset AxPair) := by
    rw [← univ_plaqAxes]; exact mem_univ pr
  simp only [mem_insert, mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact face_0b ω t₀ u₀ q01 (b := 1) (by decide) hh1 p
  · exact face_0b ω t₀ u₀ q02 (b := 2) (by decide) hh2 p
  · exact face_0b ω t₀ u₀ q03 (b := 3) (by decide) hh3 p
  · exact face_bc ω t₀ q01 q02 q12 (b := 1) (c := 2) (by decide) (by decide) pt12 H0 p
  · exact face_bc ω t₀ q01 q03 q13 (b := 1) (c := 3) (by decide) (by decide) pt13 H0 p
  · exact face_bc ω t₀ q02 q03 q23 (b := 2) (c := 3) (by decide) (by decide) pt23 H0 p

variable (ω)

/-- Fewer nonzero faces than the period along `m` leaves a level of `m` with no face. -/
lemma exists_level (m : Axis) (h : (QGas.supp ω).card < (x m : ℕ)) :
    ∃ t : Per (x m), ∀ p pr, p m = t → ω (p, pr) = 0 := by
  by_contra hcon
  push Not at hcon
  have hle : Fintype.card (Per (x m)) ≤ (QGas.supp ω).card := by
    calc Fintype.card (Per (x m)) = (univ : Finset (Per (x m))).card := card_univ.symm
      _ ≤ ((QGas.supp ω).image fun k => k.1 m).card := by
          refine card_le_card fun t _ => ?_
          obtain ⟨p, pr, hp, hne⟩ := hcon t
          exact mem_image.2 ⟨(p, pr), (QGas.mem_supp ω _).2 hne, hp⟩
      _ ≤ _ := card_image_le
  rw [ZMod.card] at hle
  omega

variable {ω}

/-- **A closed `ℤ_q` field with fewer nonzero faces than each of the periods `x 0`, `x 1`, `x 2` is a
coboundary.** -/
theorem exact_of_card_lt (hω : xd2q q x *ᵥ ω = 0) (h0 : (QGas.supp ω).card < (x 0 : ℕ))
    (h1 : (QGas.supp ω).card < (x 1 : ℕ)) (h2 : (QGas.supp ω).card < (x 2 : ℕ)) :
    ∃ s : XEdge x → ZMod q, xd1q q x *ᵥ s = ω := by
  obtain ⟨t₀, H0⟩ := exists_level ω 0 h0
  obtain ⟨u₀, H1⟩ := exists_level ω 1 h1
  obtain ⟨v₀, H2⟩ := exists_level ω 2 h2
  exact exact_of_levels hω t₀ u₀ v₀ H0 H1 H2

/-- **A polymer with fewer faces than the periods `x 0`, `x 1`, `x 2` has the activity of `τ = 0` for every
`ℤ_q` 2-cycle.** -/
theorem act_eq_of_small (β : ℝ) {τ : XFace x → ZMod q} (hτ : τ ∈ cyclesQ q x) (γ : QGas.Poly (xd2q q x))
    (h0 : γ.1.card < (x 0 : ℕ)) (h1 : γ.1.card < (x 1 : ℕ)) (h2 : γ.1.card < (x 2 : ℕ)) :
    QGas.act (xd2q q x) (wq q β) τ γ = QGas.act (xd2q q x) (wq q β) 0 γ := by
  refine QGas.xact_eq_of_exact x β hτ fun ω hω => ?_
  simp only [QGas.lab, mem_filter, mem_univ, true_and] at hω
  obtain ⟨hs, hc⟩ := hω
  obtain ⟨s, hs'⟩ := exact_of_card_lt hc (by rwa [hs]) (by rwa [hs]) (by rwa [hs])
  exact ⟨s, hs'.symm⟩

end Torus

/-- **On the torus `(M; n, n, n)` a polymer with fewer than `n` faces has the activity of `τ = 0` for every
`ℤ_q` 2-cycle**, whatever the time period `M`. -/
theorem act_eq_of_small_slab {n M : Side} (β : ℝ) {τ : XFace (slabX n M) → ZMod q}
    (hτ : τ ∈ cyclesQ q (slabX n M)) (γ : QGas.Poly (xd2q q (slabX n M))) (h : γ.1.card < (n : ℕ)) :
    QGas.act (xd2q q (slabX n M)) (wq q β) τ γ = QGas.act (xd2q q (slabX n M)) (wq q β) 0 γ := by
  have e0 : slabX n M 0 = n := if_neg (by decide)
  have e1 : slabX n M 1 = n := if_neg (by decide)
  have e2 : slabX n M 2 = n := if_neg (by decide)
  exact act_eq_of_small β hτ γ (by rw [e0]; exact h) (by rw [e1]; exact h) (by rw [e2]; exact h)

/-! ## The tail: the gases of a `ℤ_q` 2-cycle and of `0` -/

open YM.Push.AbsoluteSums YangMills.SignedGasReady in
/-- **The `ℤ_q` gases of a 2-cycle and of `0` on `(M; n, n, n)` differ by an exponentially small amount, uniformly in
the cycle**: for every `t ≥ y_q(β)` at which `QGas.log_xGq`'s readiness holds,
`|log G(τ) − log G(0)| ≤ 2 (y_q/t)^n · n⁴ γ_t (1 − 4γ_t)⁻¹` (`SignedTail.epsTail`). -/
theorem log_xGq_sub_le [Fact (1 < q)] {n M : Side} (h : (n : ℕ) ∣ (M : ℕ)) {β t a : ℝ} (hy : 0 < QGas.yq q β)
    (hyt : QGas.yq q β ≤ t) (ha : 0 ≤ a)
    (hsmall : (486 : ℝ) ^ 2 * fib (dvd_slabX h) * (t * Real.exp (81 * (a + 1))) ≤ 1 / 2)
    {τ : XFace (slabX n M) → ZMod q} (hτ : τ ∈ cyclesQ q (slabX n M)) :
    |Real.log (xGq q (slabX n M) β τ).re - Real.log (xGq q (slabX n M) β 0).re|
      ≤ SignedTail.epsTail (fib (dvd_slabX h)) n (QGas.yq q β) t a := by
  have hN := dvd_slabX h
  have ht : 0 < t := hy.trans_le hyt
  have hsy : (486 : ℝ) ^ 2 * fib hN * (QGas.yq q β * Real.exp (81 * (a + 1))) ≤ 1 / 2 :=
    le_trans (by gcongr) hsmall
  rw [(QGas.log_xGq hN hy ha hsy τ).2, (QGas.log_xGq hN hy ha hsy 0).2]
  have hs : ∀ σ : XFace (slabX n M) → ZMod q,
      Summable (Gas.term (QGas.Clash (xd2q q (slabX n M))) (QGas.act _ (wq q β) σ)) :=
    fun σ => (Gas.absolute _ _ (QGas.polySupp hN) 0 (QGas.tests hN) (QGas.supp_nonempty hN) ha
      (QGas.ready hN hy ha hsy σ)).2.1.of_norm
  have hB := Gas.absolute (QGas.Clash (xd2q q (slabX n M))) (fun γ => t ^ γ.1.card) (QGas.polySupp hN) 0
    (QGas.tests hN) (QGas.supp_nonempty hN) ha
    (QGas.ready_of_le hN ht ha hsmall _ fun γ => by rw [Real.norm_of_nonneg (by positivity)])
  unfold SignedTail.epsTail
  refine SignedTail.abs_logSum_sub_le (QGas.Clash (xd2q q (slabX n M))) (QGas.act _ (wq q β) τ)
    (QGas.act _ (wq q β) 0) (fun γ => QGas.yq q β ^ γ.1.card) (fun γ => t ^ γ.1.card)
    (fun γ => (n : ℕ) ≤ γ.1.card) (c := (QGas.yq q β / t) ^ (n : ℕ)) (by positivity) ?_ ?_ ?_ ?_ ?_
    (hs τ) (hs 0) hB
  · intro γ hγ; exact act_eq_of_small_slab β hτ γ (not_le.mp hγ)
  · exact QGas.norm_xact_le β τ
  · exact QGas.norm_xact_le β 0
  · intro γ; rw [Real.norm_of_nonneg (by positivity)]; exact pow_le_pow_left₀ hy.le hyt _
  · intro γ hγ; rw [Real.norm_of_nonneg (by positivity)]; exact SignedTail.pow_le_ratio hy hyt hγ

end YangMills.SmallExactQ
