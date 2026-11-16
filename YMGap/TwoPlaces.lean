import YMGap.LatticeClasses

/-!
# Letters at two places: the constant mode goes soft first (2026-11-16)

## Where this comes from

In the holonomy model of the thesis (Chapter 5 §5.5.5) a letter on the half-steps of norm `q` gives the
quadratic form `1 − z B_q` on the lattice classes: the constants (the photon) have `B_q 𝟙 = (q + 1) 𝟙`, so
they go soft at the hopping `z = 1/(q + 1)`, the Hagedorn point, and by the bound of Ramanujan and Deligne every
other mode is still stiff there (item (x) of that section). Item (xxix), written against *The Hawking–Page
transition at weak coupling* (hexagon:2611.00175v1), asks what happens with letters at two places at once. With
the same statistics the form is `1 − z (B_q + B_{q'})`; the bound holds at each place separately, so it protects
the sum: the constants vanish first, at `z = 1/(q + q' + 2)`, and off the constants the form is still at least
`((√q − 1)² + (√q' − 1)²)/(q + q' + 2)`. With opposite statistics the form is a difference and the bound gives
nothing (at level 167, norms 2 and 3, a mode off the constants vanishes first; computed in the thesis, not here).

## What is here

* `Walk.ip_step_le`: a step that contracts the square norm by `r²` off the constants has
  `⟪u, P u⟫ ≤ r ⟪u, u⟫` there.
* `HalfStepFamily.hecke_form_le`: with the bound, `⟪u, B_q u⟫ ≤ 2√q ⟪u, u⟫` off the constants.
* `HalfStepFamily.hecke_form_const`: on the constants `⟪𝟙, B_q 𝟙⟫ = (q + 1) ⟪𝟙, 𝟙⟫`.
* **`two_place_form_ge`**: for two families on the same classes with the same masses, both with the bound, and
  `z ≥ 0`: off the constants `⟪u, (1 − z (B_q + B_{q'})) u⟫ ≥ (1 − z (2√q + 2√q')) ⟪u, u⟫`.
* **`two_place_hagedorn`**: at `z = 1/(q + q' + 2)`, where the form vanishes on the constants
  (`two_place_form_const`), it is at least `((√q − 1)² + (√q' − 1)²)/(q + q' + 2) · ⟪u, u⟫` off them.
* `level167_two_three_hagedorn`: at level 167 for the norms 2 and 3, with no hypothesis: the constant vanishes at
  `z = 1/7` and every other mode keeps at least `((√2 − 1)² + (√3 − 1)²)/7`.

## What is not here

A gauge field, a transfer step in time, and the model with opposite statistics. Nothing here is a step on
`WordLossContraction`.
-/

set_option autoImplicit false

namespace YangMills

open Finset

namespace Walk

variable {ι : Type*} [Fintype ι] (w : Walk ι)

/-- A step that contracts the square norm by `r²` off the constants has `⟪u, P u⟫ ≤ r ⟪u, u⟫` there. -/
theorem ip_step_le {r : ℝ} (hr0 : 0 ≤ r) (hc : w.Contracts (r ^ 2)) (v : ι → ℝ) (hv : w.wsum v = 0) :
    w.ip v (w.step v) ≤ r * w.ip v v := by
  have h1 := hc v hv
  have hcs := w.ip_sq_le v (w.step v)
  have hsq : w.ip v (w.step v) ^ 2 ≤ (r * w.ip v v) ^ 2 := by
    calc w.ip v (w.step v) ^ 2 ≤ w.ip v v * w.ip (w.step v) (w.step v) := hcs
      _ ≤ w.ip v v * (r ^ 2 * w.ip v v) := mul_le_mul_of_nonneg_left h1 (w.ip_self_nonneg v)
      _ = (r * w.ip v v) ^ 2 := by ring
  exact (le_abs_self _).trans (abs_le_of_sq_le_sq hsq (mul_nonneg hr0 (w.ip_self_nonneg v)))

/-- One step fixes the constants (Ward). -/
lemma step_const (a : ℝ) (i : ι) : w.step (fun _ => a) i = a := by
  unfold step
  rw [← Finset.sum_mul, w.ward i, one_mul]

end Walk

namespace HalfStepFamily

variable {ι : Type*} [Fintype ι] (F : HalfStepFamily ι)

/-- **Off the constants the Hecke form is at most `2√q`**: `(q + 1) ⟪u, P u⟫ ≤ 2√q ⟪u, u⟫`. -/
theorem hecke_form_le (h : F.Ramanujan) (u : ι → ℝ) (hu : F.walk.wsum u = 0) :
    ((F.q : ℝ) + 1) * F.walk.ip u (F.walk.step u) ≤ 2 * Real.sqrt F.q * F.walk.ip u u := by
  have h1 := F.walk.ip_step_le F.r_nonneg (by rw [F.r_sq]; exact F.contracts h) u hu
  have hq : (0 : ℝ) < (F.q : ℝ) + 1 := by positivity
  calc ((F.q : ℝ) + 1) * F.walk.ip u (F.walk.step u)
      ≤ ((F.q : ℝ) + 1) * (F.r * F.walk.ip u u) := mul_le_mul_of_nonneg_left h1 hq.le
    _ = 2 * Real.sqrt F.q * F.walk.ip u u := by
        unfold HalfStepFamily.r
        field_simp

/-- **On the constants the Hecke form is `q + 1`.** -/
theorem hecke_form_const (a : ℝ) :
    ((F.q : ℝ) + 1) * F.walk.ip (fun _ => a) (F.walk.step (fun _ => a))
      = ((F.q : ℝ) + 1) * F.walk.ip (fun _ => a) (fun _ => a) := by
  have e : F.walk.step (fun _ => a) = fun _ => a := funext fun i => F.walk.step_const a i
  rw [e]

end HalfStepFamily

variable {ι : Type*} [Fintype ι]

/-- **Letters at two places with the same statistics: the form off the constants.** For two families on the same
classes with the same masses, both with the bound of Ramanujan and Deligne, and `z ≥ 0`:
`⟪u, (1 − z (B_q + B_{q'})) u⟫ ≥ (1 − z (2√q + 2√q')) ⟪u, u⟫` for `u` with weighted sum zero. -/
theorem two_place_form_ge (F G : HalfStepFamily ι) (hm : ∀ i, F.mass i = G.mass i) (hF : F.Ramanujan)
    (hG : G.Ramanujan) (u : ι → ℝ) (hu : F.walk.wsum u = 0) {z : ℝ} (hz : 0 ≤ z) :
    (1 - z * (2 * Real.sqrt F.q + 2 * Real.sqrt G.q)) * F.walk.ip u u
      ≤ F.walk.ip u u - z * (((F.q : ℝ) + 1) * F.walk.ip u (F.walk.step u)
          + ((G.q : ℝ) + 1) * F.walk.ip u (G.walk.step u)) := by
  have hip : ∀ a b : ι → ℝ, G.walk.ip a b = F.walk.ip a b := fun a b => by
    simp only [Walk.ip, HalfStepFamily.walk, Walk.ofRowSum, ← hm]
  have hws : G.walk.wsum u = 0 := by
    have e : G.walk.wsum u = F.walk.wsum u := by
      simp only [Walk.wsum, HalfStepFamily.walk, Walk.ofRowSum, ← hm]
    rw [e, hu]
  have h1 := F.hecke_form_le hF u hu
  have h2 := G.hecke_form_le hG u hws
  rw [hip, hip] at h2
  nlinarith [mul_le_mul_of_nonneg_left h1 hz, mul_le_mul_of_nonneg_left h2 hz]

/-- On the constants the two-place form is `1 − z (q + q' + 2)`. -/
theorem two_place_form_const (F G : HalfStepFamily ι) (a z : ℝ) :
    F.walk.ip (fun _ => a) (fun _ => a)
        - z * (((F.q : ℝ) + 1) * F.walk.ip (fun _ => a) (F.walk.step (fun _ => a))
          + ((G.q : ℝ) + 1) * F.walk.ip (fun _ => a) (G.walk.step (fun _ => a)))
      = (1 - z * ((F.q : ℝ) + (G.q : ℝ) + 2)) * F.walk.ip (fun _ => a) (fun _ => a) := by
  have e1 : F.walk.step (fun _ => a) = fun _ => a := funext fun i => F.walk.step_const a i
  have e2 : G.walk.step (fun _ => a) = fun _ => a := funext fun i => G.walk.step_const a i
  rw [e1, e2]
  ring

/-- **At the Hagedorn point of the two places every other mode is stiff.** At `z = 1/(q + q' + 2)`, where the
form vanishes on the constants, off the constants it is at least
`((√q − 1)² + (√q' − 1)²)/(q + q' + 2) · ⟪u, u⟫`. -/
theorem two_place_hagedorn (F G : HalfStepFamily ι) (hm : ∀ i, F.mass i = G.mass i) (hF : F.Ramanujan)
    (hG : G.Ramanujan) (u : ι → ℝ) (hu : F.walk.wsum u = 0) :
    ((Real.sqrt F.q - 1) ^ 2 + (Real.sqrt G.q - 1) ^ 2) / ((F.q : ℝ) + (G.q : ℝ) + 2) * F.walk.ip u u
      ≤ F.walk.ip u u - 1 / ((F.q : ℝ) + (G.q : ℝ) + 2) * (((F.q : ℝ) + 1) * F.walk.ip u (F.walk.step u)
          + ((G.q : ℝ) + 1) * F.walk.ip u (G.walk.step u)) := by
  have hd : (0 : ℝ) < (F.q : ℝ) + (G.q : ℝ) + 2 := by positivity
  have h := two_place_form_ge F G hm hF hG u hu (z := 1 / ((F.q : ℝ) + (G.q : ℝ) + 2)) (by positivity)
  have hsF : Real.sqrt F.q ^ 2 = (F.q : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hsG : Real.sqrt G.q ^ 2 = (G.q : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have e : ((Real.sqrt F.q - 1) ^ 2 + (Real.sqrt G.q - 1) ^ 2) / ((F.q : ℝ) + (G.q : ℝ) + 2)
      = 1 - 1 / ((F.q : ℝ) + (G.q : ℝ) + 2) * (2 * Real.sqrt F.q + 2 * Real.sqrt G.q) := by
    field_simp
    nlinarith [hsF, hsG]
  rw [e]
  exact h

/-- **Level 167, norms 2 and 3, no hypothesis.** With letters of the same statistics on the 2-isogenies and the
3-isogenies the constant mode vanishes at `z = 1/7`, and there every mode off the constants keeps at least
`((√2 − 1)² + (√3 − 1)²)/7` of its square norm. -/
theorem level167_two_three_hagedorn (u : Fin 15 → ℝ) (hu : level167_two.walk.wsum u = 0) :
    ((Real.sqrt level167_two.q - 1) ^ 2 + (Real.sqrt level167_three.q - 1) ^ 2)
          / ((level167_two.q : ℝ) + (level167_three.q : ℝ) + 2) * level167_two.walk.ip u u
      ≤ level167_two.walk.ip u u - 1 / ((level167_two.q : ℝ) + (level167_three.q : ℝ) + 2)
          * (((level167_two.q : ℝ) + 1) * level167_two.walk.ip u (level167_two.walk.step u)
            + ((level167_three.q : ℝ) + 1) * level167_two.walk.ip u (level167_three.walk.step u)) :=
  two_place_hagedorn level167_two level167_three (fun _ => rfl) level167_two_ramanujan
    level167_three_ramanujan u hu

end YangMills
