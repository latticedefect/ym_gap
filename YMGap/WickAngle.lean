import YMGap.LadderGap

/-!
# The Wick angle of a step: the dilation as a turn (2026-11-23)

Tom, 2026-11-23: "what does the thesis say about angles and weak coupling"; "glueballs and angles weinberg weak
dilation"; to the reading below, "Yes, state it".

## Where it stood

* **The thesis's step.** A Hecke step at `q` sends a four-dimensional lattice to `αΛ` with `α` of norm `q`: a rotation
  and a dilation by `√q` (mechanisms note §3.25; `HalfBlock`: two half-steps `α`, `ᾱ` make their scalar block
  at `L = q`). In the thesis "weak" is the weak force at `q = 5`, a coarser step with a larger gap. The fine-lattice
  limit is a separate thing, and it is the hard one.
* **The thesis's angles** (Ch4 §4.5.2c, §4.3.2 addendum). The magic angle `arctan √2` (`tan² = q = 2`), the Wick angle
  `arctan φ` of the golden fold, their difference `1/φ` in `tan²`. Both are points of the jitterbug `v = (±1, ±t, 0)`,
  whose vertex makes the angle `arctan t` with its axis.
* **The record.** The contraction off the vacuum is `2√q/(q+1) = 1/cosh(½ log q)`, and the vacuum sits at the Wick
  distance `½ log q` (`LadderGap.contraction_eq_sech`, `wickEnergy_photon`).

## What is here

A dilation by `√q` is the hyperbolic angle `u = ½ log q`. The Wick rotation turns a hyperbolic angle into a circular
one by the Gudermannian. This file names that circular angle and shows that it is the thesis's two angles, and that
its cosine is the contraction.

1. **The Gudermannian.** `gd u = arctan (sinh u)`. `tan_gd`: `tan (gd u) = sinh u`; **`cos_gd`: `cos (gd u) = 1/cosh u`**;
   `sin_gd`: `sin (gd u) = tanh u`; `gd_mem`: it lies in `(−π/2, π/2)`; `gd_strictMono`, `gd_zero`;
   `tan_half_gd`: `tan (gd u / 2) = tanh (u/2)`.
2. **The Wick angle of a step.** `wickAngle q = gd (½ log q)`. For `q > 0`:
   * **`cos_wickAngle`: `cos (wickAngle q) = 2√q/(q+1)`**, the contraction off the vacuum. `cos_wickAngle_eq_sech` is
     the same as `LadderGap.contraction_eq_sech`.
   * `sin_wickAngle`: `(q − 1)/(q + 1)`; `tan_wickAngle`: `(q − 1)/(2√q)`; `wickAngle_eq_arcsin`.
   * **`wickAngle_eq_arctan`: `wickAngle q = 2·arctan √q − π/2`.** The vertex angle of the jitterbug at `t = √q`, doubled,
     less a right angle.
   * **`gap_eq`: `(√q − 1)² = (q + 1)(1 − cos (wickAngle q))`**, and `rotEnergy_zero_eq`: this is
     `LadderGap.rotEnergy q 0`. The gap is the step's degree times one minus the cosine of its turn.
   * `wickAngle_one`: no dilation, no turn. `wickAngle_strictMonoOn`: a larger dilation turns more.
3. **The rungs.**
   * `q = 2`: **`wickAngle_two`: `2·magicAngle − π/2`**, with `magicAngle = arctan √2`. `cos_magicAngle_sq`: `cos² = 1/3`;
     `cos_two_magicAngle`: `cos (2·magicAngle) = −1/3`, so twice the magic angle is the tetrahedral angle;
     `sin_wickAngle_two`: `1/3`. The turn is `19.47°`.
   * `q = 3`: **`wickAngle_three`: `π/6`**. The strong step turns by 30°.
   * `q = φ²`: **`wickAngle_goldenSq`: `2·arctan φ − π/2`**. So the thesis's Wick angle `arctan φ` is the vertex angle at
     the stretch `φ`, and the turn is `26.57°`. `sin_wickAngle_goldenSq`: `1/√5`.
4. **The half-step and the block.** **`sin_wickAngle_eq_tan_half`: `sin (wickAngle q) = tan (wickAngle (q²)/2)`.** The
   half-step stretches by `√q` and the block by `q`. The sine of the half-step's turn is the tangent of half the block's
   turn.
5. **The floor and the span.**
   * `cos_wickAngle_le_of_two_le`: for `q ≥ 2`, `cos (wickAngle q) ≤ 2√2/3`. A Hecke step turns by at least `19.47°`.
   * `heckeSpan q m = −log cos (wickAngle q) / m` is the number of lattice steps one step at `q` must span if
     correlations fall by `e^{−m}` per lattice step. `exp_heckeSpan`: `e^{−m·heckeSpan q m} = cos (wickAngle q)`.
     `heckeSpan_ge`: for `q ≥ 2` it is at least `log(3/(2√2))/m`. **`one_lt_heckeSpan`: when `m < log(3/(2√2)) ≈ 0.0589`,
     one Hecke step spans more than one lattice step.** `tendsto_heckeSpan`: as `m → 0⁺` the span tends to infinity,
     for every `q ≠ 1`.
6. **The Weinberg angle is not a rung.** `sin_sq_wickAngle_three`: `1/4`; `sin_sq_wickAngle_goldenSq`: `1/5`.
   **`no_integer_rung`**: no integer `q` has `sin² (wickAngle q)` strictly between `1/9` and `1/4`. Every measured value
   of `sin²θ_W` lies there: on-shell 0.2229, MS-bar at `M_Z` 0.23122, low-energy 0.2386. The thesis's
   `34/147 = 0.23129` (Ch7 §7.6.2) is a ratio of walk counts, not this angle.

## What it says

* **The turn is fixed by the arithmetic; how many lattice steps it takes is set by the coupling.** A step at `q` turns
  by `wickAngle q`, at least `19.47°`, and contracts by its cosine. At weak coupling the mass per lattice step `m = am`
  goes to zero, so one Hecke step per lattice step is far too fast (`one_lt_heckeSpan`). This is `ClassDefect`'s
  finding (`scratch_classdefect`) in terms of the angle. At `q = 3` the span is `0.144/(am)`: 0.20 at `β = 2.5`
  (`am = 0.707`), 0.42 at `β = 2.74` (`am = 0.344`), and `0.144·e^{1.75·10⁶}` at their reference coupling (two-loop).
  That span is `ScaledPullback`'s scale `c = ε₀/h₀`, which their running places (`ProofPath.planck_gap_eq`).
* **The thesis's two angles are two rungs of one ladder.** The magic angle is the `q = 2` step and `arctan φ` the
  `q = φ²` step, each read at the jitterbug's vertex. Their difference `1/φ` in `tan²` is the difference of the two
  dilations, `φ² − 2`.

## What it does not give

* That a Hecke step acts on their gauge fields, or the value of `am`. The span is a translation between the two, not a
  construction of either.
* The Weinberg angle. On this ladder it falls between the rungs `q = 2` and `q = 3` (`no_integer_rung`), at `q ≈ 2.85`.
  A real stretch would need a reason to be there, and none is given.
* Glueballs. Nothing here assigns `J^PC` (`scratch_glueball`: no rule beat chance).
-/

set_option autoImplicit false

noncomputable section

namespace WickAngle

open Real Set Filter Topology

/-! ## 1. The Gudermannian -/

/-- **The Gudermannian**: the circular angle of the hyperbolic angle `u`. -/
def gd (u : ℝ) : ℝ := arctan (sinh u)

theorem tan_gd (u : ℝ) : tan (gd u) = sinh u := tan_arctan _

theorem cos_gd (u : ℝ) : cos (gd u) = 1 / cosh u := by
  unfold gd
  rw [cos_arctan, show 1 + sinh u ^ 2 = cosh u ^ 2 by rw [cosh_sq]; ring, sqrt_sq (cosh_pos u).le]

theorem sin_gd (u : ℝ) : sin (gd u) = tanh u := by
  unfold gd
  rw [sin_arctan, show 1 + sinh u ^ 2 = cosh u ^ 2 by rw [cosh_sq]; ring, sqrt_sq (cosh_pos u).le,
    tanh_eq_sinh_div_cosh]

theorem gd_mem (u : ℝ) : gd u ∈ Ioo (-(π / 2)) (π / 2) :=
  ⟨neg_pi_div_two_lt_arctan _, arctan_lt_pi_div_two _⟩

theorem gd_strictMono : StrictMono gd := arctan_strictMono.comp sinh_strictMono

theorem gd_zero : gd 0 = 0 := by simp [gd]

theorem tan_half (x : ℝ) (h : cos (x / 2) ≠ 0) : tan (x / 2) = sin x / (1 + cos x) := by
  have hx : x = 2 * (x / 2) := by ring
  have hc2 : 0 < cos (x / 2) ^ 2 := by positivity
  rw [tan_eq_sin_div_cos, hx, sin_two_mul, cos_two_mul, show 2 * (x / 2) / 2 = x / 2 by ring]
  rw [div_eq_div_iff h (by nlinarith)]
  ring

theorem tanh_half (u : ℝ) : tanh (u / 2) = sinh u / (1 + cosh u) := by
  have hu : u = 2 * (u / 2) := by ring
  have hc := cosh_pos (u / 2)
  have hs := cosh_sq (u / 2)
  rw [tanh_eq_sinh_div_cosh, hu, sinh_two_mul, cosh_two_mul, show 2 * (u / 2) / 2 = u / 2 by ring]
  rw [div_eq_div_iff hc.ne' (by nlinarith)]
  linear_combination (-sinh (u / 2)) * hs

/-- The tangent of half the circular angle is the hyperbolic tangent of half the hyperbolic angle. -/
theorem tan_half_gd (u : ℝ) : tan (gd u / 2) = tanh (u / 2) := by
  have hm := gd_mem u
  have hcos : 0 < cos (gd u / 2) :=
    cos_pos_of_mem_Ioo ⟨by linarith [hm.1, pi_pos], by linarith [hm.2, pi_pos]⟩
  rw [tan_half _ hcos.ne', sin_gd, cos_gd, tanh_half, tanh_eq_sinh_div_cosh]
  have hc := cosh_pos u
  field_simp
  ring

/-! ## 2. The Wick angle of a step -/

/-- **The Wick angle of a step at `q`**: the Gudermannian of the dilation `½ log q` by `√q`. -/
def wickAngle (q : ℝ) : ℝ := gd (log q / 2)

theorem cosh_half_log {q : ℝ} (hq : 0 < q) : cosh (log q / 2) = (q + 1) / (2 * √q) := by
  have hs : 0 < √q := sqrt_pos.mpr hq
  rw [show log q / 2 = log √q by rw [log_sqrt hq.le], cosh_log hs]
  field_simp
  rw [sq_sqrt hq.le]

theorem sinh_half_log {q : ℝ} (hq : 0 < q) : sinh (log q / 2) = (q - 1) / (2 * √q) := by
  have hs : 0 < √q := sqrt_pos.mpr hq
  rw [show log q / 2 = log √q by rw [log_sqrt hq.le], sinh_log hs]
  field_simp
  rw [sq_sqrt hq.le]

/-- **The cosine of the turn is the contraction off the vacuum.** -/
theorem cos_wickAngle {q : ℝ} (hq : 0 < q) : cos (wickAngle q) = 2 * √q / (q + 1) := by
  have hs : 0 < √q := sqrt_pos.mpr hq
  unfold wickAngle
  rw [cos_gd, cosh_half_log hq]
  field_simp

/-- The same, in `LadderGap`'s form. -/
theorem cos_wickAngle_eq_sech {q : ℝ} (hq : 0 < q) :
    cos (wickAngle q) = 1 / cosh (log q / 2) := by
  rw [cos_wickAngle hq, LadderGap.contraction_eq_sech hq]

theorem sin_wickAngle {q : ℝ} (hq : 0 < q) : sin (wickAngle q) = (q - 1) / (q + 1) := by
  have hs : 0 < √q := sqrt_pos.mpr hq
  have hq1 : 0 < q + 1 := by linarith
  unfold wickAngle
  rw [sin_gd, tanh_eq_sinh_div_cosh, cosh_half_log hq, sinh_half_log hq]
  field_simp

theorem tan_wickAngle {q : ℝ} (hq : 0 < q) : tan (wickAngle q) = (q - 1) / (2 * √q) := by
  unfold wickAngle
  rw [tan_gd, sinh_half_log hq]

theorem wickAngle_mem (q : ℝ) : wickAngle q ∈ Ioo (-(π / 2)) (π / 2) := gd_mem _

theorem wickAngle_eq_arcsin {q : ℝ} (hq : 0 < q) : wickAngle q = arcsin ((q - 1) / (q + 1)) := by
  rw [← sin_wickAngle hq, arcsin_sin (wickAngle_mem q).1.le (wickAngle_mem q).2.le]

/-- **The turn is the jitterbug's vertex angle at `t = √q`, doubled, less a right angle.** -/
theorem wickAngle_eq_arctan {q : ℝ} (hq : 0 < q) : wickAngle q = 2 * arctan √q - π / 2 := by
  have h0 : 0 ≤ arctan √q := arctan_nonneg.mpr (sqrt_nonneg q)
  have h1 := arctan_lt_pi_div_two √q
  apply injOn_sin ⟨(wickAngle_mem q).1.le, (wickAngle_mem q).2.le⟩ ⟨by linarith, by linarith⟩
  rw [sin_wickAngle hq, sin_sub_pi_div_two, cos_two_mul, cos_arctan, div_pow, one_pow,
    sq_sqrt (by positivity), sq_sqrt hq.le]
  have hq1 : 0 < 1 + q := by linarith
  field_simp
  ring

/-- **The gap is the degree times one minus the cosine of the turn.** -/
theorem gap_eq {q : ℝ} (hq : 0 < q) : (√q - 1) ^ 2 = (q + 1) * (1 - cos (wickAngle q)) := by
  rw [cos_wickAngle hq]
  have hq1 : 0 < q + 1 := by linarith
  field_simp
  nlinarith [sq_sqrt hq.le]

theorem rotEnergy_zero_eq {q : ℝ} (hq : 0 < q) :
    LadderGap.rotEnergy q 0 = (q + 1) * (1 - cos (wickAngle q)) := by
  rw [LadderGap.rotEnergy_zero hq.le, gap_eq hq]

theorem wickAngle_one : wickAngle 1 = 0 := by simp [wickAngle, gd_zero]

theorem wickAngle_strictMonoOn : StrictMonoOn wickAngle (Ioi 0) := by
  intro a ha b hb hab
  exact gd_strictMono (by have := log_lt_log ha hab; linarith)

/-! ## 3. The rungs -/

/-- The magic angle, `tan² = 2`. -/
def magicAngle : ℝ := arctan √2

theorem cos_magicAngle_sq : cos magicAngle ^ 2 = 1 / 3 := by
  rw [magicAngle, cos_arctan, div_pow, one_pow, sq_sqrt (by positivity), sq_sqrt (by norm_num)]
  norm_num

/-- Twice the magic angle is the tetrahedral angle. -/
theorem cos_two_magicAngle : cos (2 * magicAngle) = -1 / 3 := by
  rw [cos_two_mul, cos_magicAngle_sq]
  norm_num

/-- **`q = 2`: the turn is twice the magic angle less a right angle.** -/
theorem wickAngle_two : wickAngle 2 = 2 * magicAngle - π / 2 := wickAngle_eq_arctan (by norm_num)

theorem sin_wickAngle_two : sin (wickAngle 2) = 1 / 3 := by
  rw [sin_wickAngle (by norm_num)]
  norm_num

/-- **`q = 3`: the strong step turns by 30°.** -/
theorem wickAngle_three : wickAngle 3 = π / 6 := by
  rw [wickAngle_eq_arcsin (by norm_num), show ((3 : ℝ) - 1) / (3 + 1) = 1 / 2 by norm_num, ← sin_pi_div_six,
    arcsin_sin (by linarith [pi_pos]) (by linarith [pi_pos])]

/-- **`q = φ²`: the thesis's Wick angle `arctan φ` is the vertex angle at the stretch `φ`.** -/
theorem wickAngle_goldenSq : wickAngle (goldenRatio ^ 2) = 2 * arctan goldenRatio - π / 2 := by
  rw [wickAngle_eq_arctan (by positivity), sqrt_sq goldenRatio_pos.le]

theorem sin_wickAngle_goldenSq : sin (wickAngle (goldenRatio ^ 2)) = 1 / √5 := by
  rw [sin_wickAngle (by positivity), goldenRatio_sq]
  have h5 : 0 < √5 := by positivity
  have hs : √5 ^ 2 = 5 := sq_sqrt (by norm_num)
  rw [goldenRatio, div_eq_div_iff (by positivity) h5.ne']
  nlinarith

/-! ## 4. The half-step and the block -/

/-- **The sine of the half-step's turn is the tangent of half the block's turn.** The half-step stretches by `√q`,
the block by `q`. -/
theorem sin_wickAngle_eq_tan_half (q : ℝ) : sin (wickAngle q) = tan (wickAngle (q ^ 2) / 2) := by
  unfold wickAngle
  rw [log_pow, show ((2 : ℕ) : ℝ) * log q / 2 = log q by push_cast; ring, tan_half_gd, sin_gd]

/-! ## 5. The floor and the span -/

theorem cos_wickAngle_pos {q : ℝ} (hq : 0 < q) : 0 < cos (wickAngle q) := by
  rw [cos_wickAngle hq]
  have : 0 < √q := sqrt_pos.mpr hq
  positivity

theorem cos_wickAngle_lt_one {q : ℝ} (hq : 0 < q) (h1 : q ≠ 1) : cos (wickAngle q) < 1 := by
  rw [cos_wickAngle hq, div_lt_one (by linarith)]
  have hs : √q ≠ 1 := by
    intro h
    apply h1
    rw [← sq_sqrt hq.le, h]
    norm_num
  nlinarith [sq_sqrt hq.le, sq_pos_of_ne_zero (sub_ne_zero.mpr hs)]

/-- **A Hecke step turns by at least the `q = 2` turn.** -/
theorem cos_wickAngle_le_of_two_le {q : ℝ} (hq : 2 ≤ q) : cos (wickAngle q) ≤ 2 * √2 / 3 := by
  have hq0 : 0 < q := by linarith
  rw [cos_wickAngle hq0, div_le_div_iff₀ (by linarith) (by norm_num)]
  have h9 : √(9 * q) ≤ √(2 * (q + 1) ^ 2) := sqrt_le_sqrt (by nlinarith)
  rw [sqrt_mul (by norm_num), sqrt_mul (by norm_num), sqrt_sq (by linarith),
    show (9 : ℝ) = 3 ^ 2 by norm_num, sqrt_sq (by norm_num)] at h9
  nlinarith

/-- **The span**: the number of lattice steps one step at `q` spans if correlations fall by `e^{−m}` per lattice
step. -/
def heckeSpan (q m : ℝ) : ℝ := -log (cos (wickAngle q)) / m

theorem exp_heckeSpan {q m : ℝ} (hq : 0 < q) (hm : 0 < m) :
    exp (-(m * heckeSpan q m)) = cos (wickAngle q) := by
  unfold heckeSpan
  rw [mul_div_cancel₀ _ hm.ne', neg_neg, exp_log (cos_wickAngle_pos hq)]

theorem log_floor_pos : 0 < log (3 / (2 * √2)) := by
  apply log_pos
  rw [one_lt_div (by positivity)]
  have : √2 < 3 / 2 := by
    rw [sqrt_lt' (by norm_num)]
    norm_num
  linarith

theorem heckeSpan_ge {q m : ℝ} (hq : 2 ≤ q) (hm : 0 < m) :
    log (3 / (2 * √2)) / m ≤ heckeSpan q m := by
  unfold heckeSpan
  apply div_le_div_of_nonneg_right _ hm.le
  have : log (cos (wickAngle q)) ≤ log (2 * √2 / 3) :=
    log_le_log (cos_wickAngle_pos (by linarith)) (cos_wickAngle_le_of_two_le hq)
  have e : log (3 / (2 * √2)) = -log (2 * √2 / 3) := by rw [← log_inv, inv_div]
  rw [e]
  linarith

/-- **At weak coupling one Hecke step spans more than one lattice step.** -/
theorem one_lt_heckeSpan {q m : ℝ} (hq : 2 ≤ q) (hm : 0 < m) (hsmall : m < log (3 / (2 * √2))) :
    1 < heckeSpan q m :=
  lt_of_lt_of_le ((one_lt_div hm).mpr hsmall) (heckeSpan_ge hq hm)

/-- **As the mass per lattice step goes to zero, the span goes to infinity.** -/
theorem tendsto_heckeSpan {q : ℝ} (hq : 0 < q) (h1 : q ≠ 1) :
    Tendsto (heckeSpan q) (𝓝[>] 0) atTop := by
  have hc : 0 < -log (cos (wickAngle q)) := by
    have := log_neg (cos_wickAngle_pos hq) (cos_wickAngle_lt_one hq h1)
    linarith
  refine (tendsto_inv_nhdsGT_zero.const_mul_atTop hc).congr (fun m => ?_)
  simp [heckeSpan, div_eq_mul_inv]

/-! ## 6. The Weinberg angle is not a rung -/

theorem sin_sq_wickAngle_three : sin (wickAngle 3) ^ 2 = 1 / 4 := by
  rw [sin_wickAngle (by norm_num)]
  norm_num

theorem sin_sq_wickAngle_goldenSq : sin (wickAngle (goldenRatio ^ 2)) ^ 2 = 1 / 5 := by
  rw [sin_wickAngle_goldenSq, div_pow, one_pow, sq_sqrt (by norm_num)]

/-- **No integer step has `sin²` of its turn strictly between `1/9` and `1/4`**, where every measured value of
`sin²θ_W` lies. -/
theorem no_integer_rung (n : ℕ) :
    ¬ (1 / 9 < sin (wickAngle n) ^ 2 ∧ sin (wickAngle n) ^ 2 < 1 / 4) := by
  rintro ⟨h1, h2⟩
  rcases Nat.lt_or_ge n 3 with hn | hn
  · interval_cases n
    · simp [wickAngle, gd_zero] at h1
      norm_num at h1
    · simp [wickAngle, gd_zero] at h1
      norm_num at h1
    · rw [sin_wickAngle (by norm_num)] at h1
      norm_num at h1
  · have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
    rw [sin_wickAngle (by linarith)] at h2
    have hh : 1 / 2 ≤ ((n : ℝ) - 1) / (n + 1) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]
      linarith
    nlinarith

end WickAngle
