import YMGap.HierarchicalDoor

/-!
# Stage two: the descent count of the heat-kernel Migdal–Kadanoff flow, from a one-step gain (2026-11-23)

Tom, 2026-11-23: "Yes, push and go".

## Where it stood

`HierarchicalMK` gives the model's `SOTimeMixing` from two inputs, `DescentCount` and `SBounded`. `HierarchicalDoor`
wires that to the terminal at `SO(3) × ℤ/2`. The laboratory `scratch_so3/heat_gain.py` runs one Migdal–Kadanoff step on
`TorusTwoD`'s heat-kernel weights `a_n = e^{−(c/4) n(n+2)}`: bond moving `w ↦ w⁴`, projected back to the family by
matching `a_1` (`a_2` for `SO(3) ⊕ 1₄`), then the exact decimation `c ↦ 4c`. One step is `c ↦ R(c)`, with
`R(c) = c + c²/8 + …` at weak coupling (`(R − c)/c²` is 0.1254 at `c = 0.02`, and at least 0.125 up to `c = 6`). At
leading order the heat-kernel step is marginal in four dimensions (`c/4`, then `4c`). The gain `c²/8` is the subleading
correction, and it carries the flow to strong coupling.

## What is here

1. **The descent of a gaining map.** **`descent_reach`**: if `R c ≥ c + κc²` for `0 < c ≤ c_s` and `R c ≥ c` for
   `c > 0`, then from any `c₀ > 0`, after `k ≥ (1 + κc_s)/(κc₀)` steps, `Rᵏ c₀ ≥ c_s`. The proof follows `1/c`, which
   falls by at least `κ/(1 + κc_s)` at each step below `c_s`. With `c₀ ≈ 2/β` this is about `(1 + κc_s)β/(2κ)` steps,
   linear in `β`. At `κ = 1/8`, `c_s ≈ 1` it is `≈ 4.5 β`, the laboratory's count.
2. **The heat-kernel flow.** `cOf W = −(4/3) log W.q`, the heat parameter of a weight. `heatFlow R`: bond moving to the
   heat weight of parameter `R(cOf W)/4`, then the exact decimation. `HeatShaped W`: `a_n = e^{−(cOf W/4) n(n+2)}`.
   `heat_shaped`, `cOf_heat`; **`step_heatShaped`**, **`cOf_step`**: a step keeps the shape and sends the parameter to
   `R`. **`cOf_iter`**: along the flow the parameter is `Rᵏ c₀`.
3. **The descent count and the bound on `s₁`, from the gain.** **`descentCount_heat`**: `DescentCount (heatFlow R) w q_b c d`
   with `q_b = e^{−3c_s/4}`, whenever `(1 + κc_s)/(κ c₀(β)) ≤ cβ + d`. **`sBounded_heat`**:
   `SBounded (heatFlow R) w (s₁(heat c_s)) c d` under the same condition. `s_le_of_shaped`: `s₁` falls as the parameter
   grows.
4. **The terminal at `SO(3) × ℤ/2` from the gain.** **`jointExistenceWithGapAt₂_of_heatGain`**: the gain of `R`, their
   defect bounded by the heat-kernel model's (`HierarchicalDoor.ModelBound`), and the mixing length give the terminal
   through `HierarchicalDoor` and `CycleDoor`.

## The open inputs, named

* `R`'s gain, `R c ≥ c + κc²` on `(0, c_s]` and `R c ≥ c`, for the concrete heat-kernel step: the laboratory's `κ = 1/8`.
  It is a statement about one real function, the Fourier coefficient of a fourth power of the three-sphere's heat kernel.
  It is not proved here.
* `ModelBound` and `MixingLengthAt`, as in `HierarchicalDoor`.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.HeatDescent

open Filter
open YM YM.Lattice
open YangMills.TwoComponent YangMills.MixingExponent
open YangMills.HierarchicalMK YangMills.TorusTwoD

/-! ## 1. The descent of a gaining map -/

lemma iterate_ge {R : ℝ → ℝ} (hmono : ∀ c, 0 < c → c ≤ R c) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∀ k : ℕ, c₀ ≤ R^[k] c₀ := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (hmono _ (lt_of_lt_of_le hc₀ ih))

/-- **A map with a one-step gain reaches `c_s` after `(1 + κc_s)/(κc₀)` steps.** -/
theorem descent_reach {R : ℝ → ℝ} {κ cs c₀ : ℝ} (hκ : 0 < κ) (hcs : 0 < cs)
    (hgain : ∀ c, 0 < c → c ≤ cs → c + κ * c ^ 2 ≤ R c) (hmono : ∀ c, 0 < c → c ≤ R c) (hc₀ : 0 < c₀)
    {k : ℕ} (hk : (1 + κ * cs) / (κ * c₀) ≤ k) : cs ≤ R^[k] c₀ := by
  set ε := κ / (1 + κ * cs) with hε
  have hε0 : 0 < ε := by positivity
  have hpos : ∀ j : ℕ, 0 < R^[j] c₀ := fun j => lt_of_lt_of_le hc₀ (iterate_ge hmono hc₀ j)
  have inv : ∀ j : ℕ, cs ≤ R^[j] c₀ ∨ 1 / R^[j] c₀ ≤ 1 / c₀ - j * ε := by
    intro j
    induction j with
    | zero => right; simp
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      set x := R^[j] c₀
      have hx := hpos j
      by_cases hxs : cs ≤ x
      · left
        exact hxs.trans (hmono x hx)
      · right
        rcases ih with h | h
        · exact absurd h hxs
        have hxs' : x ≤ cs := (lt_of_not_ge hxs).le
        have hg := hgain x hx hxs'
        have hRpos : 0 < x + κ * x ^ 2 := by positivity
        have h1 : 1 / R x ≤ 1 / (x + κ * x ^ 2) := one_div_le_one_div_of_le hRpos hg
        have h2 : 1 / (x + κ * x ^ 2) ≤ 1 / x - ε := by
          rw [hε]
          have h1κ : 0 < 1 + κ * x := by positivity
          have h1κs : 0 < 1 + κ * cs := by positivity
          have hx' : 0 < x := hx
          have e : 1 / (x + κ * x ^ 2) = 1 / x - κ / (1 + κ * x) := by
            rw [eq_sub_iff_add_eq, div_add_div _ _ hRpos.ne' h1κ.ne', div_eq_div_iff (by positivity) hx'.ne']
            ring
          rw [e]
          have : κ / (1 + κ * cs) ≤ κ / (1 + κ * x) :=
            div_le_div_of_nonneg_left hκ.le h1κ (by nlinarith)
          linarith
        push_cast
        linarith
  rcases inv k with h | h
  · exact h
  · exfalso
    have hkε : 1 / c₀ ≤ k * ε := by
      have : (1 + κ * cs) / (κ * c₀) = 1 / c₀ / ε := by
        rw [hε]
        field_simp
      rw [this, div_le_iff₀ hε0] at hk
      linarith
    have := one_div_pos.mpr (hpos k)
    linarith

/-! ## 2. The heat-kernel flow -/

/-- The heat parameter of a weight: `−(4/3) log q`. -/
def cOf (W : Weights) : ℝ := -(4 / 3) * Real.log W.q

/-- **The heat-kernel flow**: bond moving to the heat weight of parameter `R(cOf W)/4`, then the exact decimation. -/
def heatFlow (R : ℝ → ℝ) : Flow where
  bm W := if h : 0 < R (cOf W) then heat (R (cOf W) / 4) (by positivity) else W

/-- **Heat-shaped**: `a_n = e^{−(cOf W/4) n(n+2)}`. -/
def HeatShaped (W : Weights) : Prop :=
  ∀ n : ℕ, W.a n = Real.exp (-(cOf W / 4 * ((n : ℝ) * ((n : ℝ) + 2))))

lemma cOf_heat (c : ℝ) (hc : 0 < c) : cOf (heat c hc) = c := by
  unfold cOf
  show -(4 / 3) * Real.log (Real.exp (-(c / 4 * 3))) = c
  rw [Real.log_exp]
  ring

lemma heat_shaped (c : ℝ) (hc : 0 < c) : HeatShaped (heat c hc) := by
  intro n
  rw [cOf_heat]
  rfl

lemma step_bm {R : ℝ → ℝ} (W : Weights) (h : 0 < R (cOf W)) :
    (heatFlow R).bm W = heat (R (cOf W) / 4) (by positivity) := by
  show (if h : 0 < R (cOf W) then heat (R (cOf W) / 4) (by positivity) else W) = _
  rw [dif_pos h]

/-- **A step sends the heat parameter to `R`.** -/
theorem cOf_step {R : ℝ → ℝ} (W : Weights) (h : 0 < R (cOf W)) : cOf ((heatFlow R).step W) = R (cOf W) := by
  unfold Flow.step
  rw [step_bm W h]
  unfold cOf
  show -(4 / 3) * Real.log (Real.exp (-(R (cOf W) / 4 / 4 * 3)) ^ 4) = R (cOf W)
  rw [← Real.exp_nat_mul, Real.log_exp]
  push_cast
  ring

/-- **A step keeps the heat shape.** -/
theorem step_heatShaped {R : ℝ → ℝ} (W : Weights) (h : 0 < R (cOf W)) : HeatShaped ((heatFlow R).step W) := by
  intro n
  rw [cOf_step W h]
  unfold Flow.step
  rw [step_bm W h]
  show Real.exp (-(R (cOf W) / 4 / 4 * ((n : ℝ) * ((n : ℝ) + 2)))) ^ 4 = _
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- **Along the flow the parameter is `Rᵏ c₀`**, and the weights stay heat-shaped. -/
theorem cOf_iter {R : ℝ → ℝ} (hRpos : ∀ c, 0 < c → 0 < R c) (W : Weights) (hW : 0 < cOf W) (hs : HeatShaped W) :
    ∀ k : ℕ, cOf ((heatFlow R).iter W k) = R^[k] (cOf W) ∧ HeatShaped ((heatFlow R).iter W k) ∧
      0 < cOf ((heatFlow R).iter W k) := by
  intro k
  induction k with
  | zero => exact ⟨rfl, hs, hW⟩
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have hR : 0 < R (cOf ((heatFlow R).iter W k)) := hRpos _ h3
    rw [Flow.iter_succ, cOf_step _ hR, Function.iterate_succ_apply', h1]
    refine ⟨rfl, step_heatShaped _ hR, ?_⟩
    rw [← h1]
    exact hR

/-! ## 3. The descent count and the bound on `s₁`, from the gain -/

lemma q_eq_of_shaped (W : Weights) (hs : HeatShaped W) : W.q = Real.exp (-(cOf W / 4 * 3)) := by
  have hq : 0 < W.q := by
    have h1 := hs 1
    have : 0 < W.a 1 := by rw [h1]; exact Real.exp_pos _
    exact lt_of_lt_of_le this (W.le_q 0)
  unfold cOf
  rw [show -(-(4 / 3) * Real.log W.q / 4 * 3) = Real.log W.q by ring, Real.exp_log hq]

/-- **The descent count of the heat-kernel flow, from the gain.** -/
theorem descentCount_heat {R : ℝ → ℝ} {κ cs c d : ℝ} (hκ : 0 < κ) (hcs : 0 < cs)
    (hgain : ∀ c, 0 < c → c ≤ cs → c + κ * c ^ 2 ≤ R c) (hmono : ∀ c, 0 < c → c ≤ R c)
    (hRpos : ∀ c, 0 < c → 0 < R c) {w : ℝ → Weights}
    (hw : ∀ β, 0 ≤ β → 0 < cOf (w β) ∧ HeatShaped (w β))
    (hcd : ∀ β, 0 ≤ β → (1 + κ * cs) / (κ * cOf (w β)) ≤ c * β + d) :
    (heatFlow R).DescentCount w (Real.exp (-(cs / 4 * 3))) c d := by
  intro β hβ
  obtain ⟨hw0, hws⟩ := hw β hβ
  obtain ⟨h1, h2, _⟩ := cOf_iter hRpos (w β) hw0 hws (Flow.steps c d β)
  have hk : (1 + κ * cs) / (κ * cOf (w β)) ≤ (Flow.steps c d β : ℝ) :=
    (hcd β hβ).trans (Nat.le_ceil _)
  have hreach := descent_reach hκ hcs hgain hmono hw0 hk
  rw [q_eq_of_shaped _ h2, h1]
  apply Real.exp_le_exp.mpr
  linarith

/-- **`s₁` falls as the heat parameter grows.** -/
theorem s_le_of_shaped (W : Weights) (hs : HeatShaped W) {cs : ℝ} (hcs : 0 < cs) (hle : cs ≤ cOf W) :
    W.s 1 ≤ (heat cs hcs).s 1 := by
  unfold Weights.s
  refine Summable.tsum_le_tsum (fun j => ?_) (W.summable_succ_pow le_rfl) ((heat cs hcs).summable_succ_pow le_rfl)
  rw [pow_one, pow_one, hs (j + 1)]
  show Real.exp (-(cOf W / 4 * (((j + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) + 2))))
    ≤ Real.exp (-(cs / 4 * (((j + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) + 2))))
  apply Real.exp_le_exp.mpr
  have hn : (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) + 2) := by positivity
  nlinarith

/-- **The bound on `s₁` at the descent step, from the gain.** -/
theorem sBounded_heat {R : ℝ → ℝ} {κ cs c d : ℝ} (hκ : 0 < κ) (hcs : 0 < cs)
    (hgain : ∀ c, 0 < c → c ≤ cs → c + κ * c ^ 2 ≤ R c) (hmono : ∀ c, 0 < c → c ≤ R c)
    (hRpos : ∀ c, 0 < c → 0 < R c) {w : ℝ → Weights}
    (hw : ∀ β, 0 ≤ β → 0 < cOf (w β) ∧ HeatShaped (w β))
    (hcd : ∀ β, 0 ≤ β → (1 + κ * cs) / (κ * cOf (w β)) ≤ c * β + d) :
    (heatFlow R).SBounded w ((heat cs hcs).s 1) c d := by
  intro β hβ
  obtain ⟨hw0, hws⟩ := hw β hβ
  obtain ⟨h1, h2, _⟩ := cOf_iter hRpos (w β) hw0 hws (Flow.steps c d β)
  have hk : (1 + κ * cs) / (κ * cOf (w β)) ≤ (Flow.steps c d β : ℝ) :=
    (hcd β hβ).trans (Nat.le_ceil _)
  have hreach := descent_reach hκ hcs hgain hmono hw0 hk
  exact s_le_of_shaped _ h2 hcs (by rw [h1]; exact hreach)

/-! ## 4. The terminal at `SO(3) × ℤ/2` from the gain -/

/-- **The terminal at `SO(3) × ℤ/2` from the heat-kernel gain**, their defect bounded by the heat-kernel model's, and
the mixing length. -/
theorem jointExistenceWithGapAt₂_of_heatGain {R : ℝ → ℝ} {κ cs c d C₁ : ℝ} (hκ : 0 < κ) (hcs : 0 < cs)
    (hgain : ∀ c, 0 < c → c ≤ cs → c + κ * c ^ 2 ≤ R c) (hmono : ∀ c, 0 < c → c ≤ R c)
    (hRpos : ∀ c, 0 < c → 0 < R c) {w : ℝ → Weights}
    (hw : ∀ β, 0 ≤ β → 0 < cOf (w β) ∧ HeatShaped (w β))
    (hcd : ∀ β, 0 ≤ β → (1 + κ * cs) / (κ * cOf (w β)) ≤ c * β + d) (hC₁ : 0 ≤ C₁)
    (hB : HierarchicalDoor.ModelBound (heatFlow R) w c d C₁)
    (hL : MixingLengthAt gauge₂ (HierarchicalDoor.mixScale c d (Real.exp (-(cs / 4 * 3))))) :
    ConnectedStart.JointExistenceWithGapAt gauge₂ := by
  have hq0 : 0 < Real.exp (-(cs / 4 * 3)) := Real.exp_pos _
  have hq1 : Real.exp (-(cs / 4 * 3)) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith)
  exact HierarchicalDoor.jointExistenceWithGapAt₂_of_model
    (descentCount_heat hκ hcs hgain hmono hRpos hw hcd) (sBounded_heat hκ hcs hgain hmono hRpos hw hcd) hB
    hq0 hq1 ((heat cs hcs).s_nonneg 1) hC₁ hL

end YangMills.HeatDescent
