import Mathlib
open Complex Complex.HadamardThreeLines Set

lemma cosh_one_lt_two : Real.cosh 1 < 2 := by
  rw [Real.cosh_eq]
  have h1 := Real.exp_one_lt_d9
  have h2 : Real.exp (-1) < 1 := by
    have := Real.exp_lt_exp.mpr (show (-1 : ℝ) < 0 by norm_num); rwa [Real.exp_zero] at this
  linarith

lemma sinh_one_lt_two : Real.sinh 1 < 2 := (Real.sinh_lt_cosh 1).trans cosh_one_lt_two

lemma cosh_re_im (s : ℂ) : (Complex.cosh s).re = Real.cosh s.re * Real.cos s.im ∧
    (Complex.cosh s).im = Real.sinh s.re * Real.sin s.im := by
  obtain ⟨x, y, rfl⟩ : ∃ x y : ℝ, s = x + y * I := ⟨s.re, s.im, (re_add_im s).symm⟩
  rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]
  constructor <;> simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.sinh_ofReal_re,
    Complex.cosh_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_im, Complex.sinh_ofReal_im,
    Complex.cosh_ofReal_im]

def strip (B h : ℝ) : Set ℂ := {z | -h < z.re ∧ z.re < B + h ∧ |z.im| < h}

lemma isOpen_strip (B h : ℝ) : IsOpen (strip B h) := by
  have h1 : IsOpen {z : ℂ | -h < z.re} := isOpen_lt continuous_const continuous_re
  have h2 : IsOpen {z : ℂ | z.re < B + h} := isOpen_lt continuous_re continuous_const
  have h3 : IsOpen {z : ℂ | |z.im| < h} := isOpen_lt (continuous_abs.comp continuous_im) continuous_const
  exact h1.inter (h2.inter h3)

lemma ellipse_mem_strip {B h β₀ b : ℝ} (hβ₀ : 0 < β₀) (hh : 0 < h) (hb0 : β₀ ≤ b) (hbB : b ≤ B)
    (s : ℂ) (hs0 : 0 ≤ s.re) (hs1 : s.re ≤ 1) :
    ((b - min (β₀ / 4) (h / 2) : ℝ) : ℂ) + (min (β₀ / 4) (h / 2) : ℝ) * Complex.cosh s ∈ strip B h := by
  set r := min (β₀ / 4) (h / 2) with hr
  have hr0 : 0 < r := lt_min (by positivity) (by positivity)
  have hr1 : r ≤ β₀ / 4 := min_le_left _ _
  have hr2 : r ≤ h / 2 := min_le_right _ _
  obtain ⟨hre, him⟩ := cosh_re_im s
  have hc1 : Real.cosh s.re ≤ Real.cosh 1 := by
    rw [Real.cosh_le_cosh]; rw [abs_of_nonneg hs0, abs_one]; exact hs1
  have hc0 : 0 < Real.cosh s.re := Real.cosh_pos _
  have hsh0 : 0 ≤ Real.sinh s.re := Real.sinh_nonneg_iff.mpr hs0
  have hsh1 : Real.sinh s.re ≤ Real.sinh 1 := Real.sinh_le_sinh.mpr hs1
  have hcos := Real.abs_cos_le_one s.im
  have hsin := Real.abs_sin_le_one s.im
  have hRe : |(Complex.cosh s).re| < 2 := by
    rw [hre, abs_mul, abs_of_pos hc0]
    calc Real.cosh s.re * |Real.cos s.im| ≤ Real.cosh 1 * 1 :=
          mul_le_mul hc1 hcos (abs_nonneg _) (Real.cosh_pos _).le
      _ < 2 := by linarith [cosh_one_lt_two]
  have hIm : |(Complex.cosh s).im| < 2 := by
    rw [him, abs_mul, abs_of_nonneg hsh0]
    calc Real.sinh s.re * |Real.sin s.im| ≤ Real.sinh 1 * 1 :=
          mul_le_mul hsh1 hsin (abs_nonneg _) ((Real.sinh_nonneg_iff.mpr zero_le_one))
      _ < 2 := by linarith [sinh_one_lt_two]
  have e1 : (((b - r : ℝ) : ℂ) + (r : ℝ) * Complex.cosh s).re = b - r + r * (Complex.cosh s).re := by simp
  have e2 : (((b - r : ℝ) : ℂ) + (r : ℝ) * Complex.cosh s).im = r * (Complex.cosh s).im := by simp
  have hR := abs_lt.mp hRe
  refine ⟨?_, ?_, ?_⟩
  · rw [e1]; nlinarith
  · rw [e1]; nlinarith
  · rw [e2, abs_mul, abs_of_pos hr0]; nlinarith

theorem ellipse_step {Ω : Set ℂ} (hΩ : IsOpen Ω) {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G Ω)
    {c r a M : ℝ}
    (hsub : ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 1 → (c : ℂ) + r * Complex.cosh s ∈ Ω)
    (hM : ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 1 → ‖G ((c : ℂ) + r * Complex.cosh s)‖ ≤ M)
    (ha : ∀ t : ℝ, c - r ≤ t → t ≤ c + r → ‖G (t : ℂ)‖ ≤ a) (hr : 0 ≤ r)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ‖G ((c + r * Real.cosh x : ℝ) : ℂ)‖ ≤ a ^ (1 - x) * M ^ x := by
  set f : ℂ → ℂ := fun s => G ((c : ℂ) + r * Complex.cosh s) with hf
  have hdiff : DifferentiableOn ℂ f (verticalClosedStrip 0 1) := by
    intro s hs
    have hs' : 0 ≤ s.re ∧ s.re ≤ 1 := hs
    have h1 : DifferentiableAt ℂ G ((c : ℂ) + r * Complex.cosh s) :=
      hG.differentiableAt (hΩ.mem_nhds (hsub s hs'.1 hs'.2))
    have h2 : DifferentiableAt ℂ (fun s : ℂ => (c : ℂ) + r * Complex.cosh s) s := by fun_prop
    exact (h1.comp s h2).differentiableWithinAt
  have hcl : closure (verticalStrip 0 1) = verticalClosedStrip 0 1 := by
    rw [verticalStrip, verticalClosedStrip, ← closure_Ioo zero_ne_one, ← closure_preimage_re]
  have hd : DiffContOnCl ℂ f (verticalStrip 0 1) := by
    rw [← hcl] at hdiff
    exact hdiff.diffContOnCl
  have hB : BddAbove ((norm ∘ f) '' verticalClosedStrip 0 1) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact hM s hs.1 hs.2
  have hza : ∀ z ∈ re ⁻¹' {(0 : ℝ)}, ‖f z‖ ≤ a := by
    intro z hz
    have hz0 : z.re = 0 := hz
    have hcos : (c : ℂ) + r * Complex.cosh z = ((c + r * Real.cos z.im : ℝ) : ℂ) := by
      set y := z.im with hy
      have hzI : z = (y : ℂ) * I := by
        apply Complex.ext <;> simp [hz0, hy]
      rw [hzI, Complex.cosh_mul_I, ← Complex.ofReal_cos]; push_cast; ring
    show ‖G ((c : ℂ) + r * Complex.cosh z)‖ ≤ a
    rw [hcos]
    apply ha
    · nlinarith [Real.cos_le_one z.im, Real.neg_one_le_cos z.im]
    · nlinarith [Real.cos_le_one z.im, Real.neg_one_le_cos z.im]
  have hzb : ∀ z ∈ re ⁻¹' {(1 : ℝ)}, ‖f z‖ ≤ M := by
    intro z hz
    have hz1 : z.re = 1 := hz
    exact hM z (by rw [hz1]; norm_num) (by rw [hz1])
  have hxz : (x : ℂ) ∈ verticalClosedStrip 0 1 := by
    show 0 ≤ (x : ℂ).re ∧ (x : ℂ).re ≤ 1
    simp [hx0, hx1]
  have key := norm_le_interp_of_mem_verticalClosedStrip₀₁' f hxz hd hB hza hzb
  have hfx : f (x : ℂ) = G ((c + r * Real.cosh x : ℝ) : ℂ) := by
    simp only [hf]; congr 1; push_cast; rw [← Complex.ofReal_cosh]
  rw [hfx] at key
  simpa using key

lemma interp_le_half {a M x : ℝ} (ha : 0 ≤ a) (haM : a ≤ M) (hM : 0 < M) (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    a ^ (1 - x) * M ^ x ≤ a ^ (1 / 2 : ℝ) * M ^ (1 / 2 : ℝ) := by
  rcases ha.eq_or_lt with h0 | hpos
  · subst h0
    rw [Real.zero_rpow (by linarith), Real.zero_rpow (by norm_num)]
    simp
  · have e1 : a ^ (1 - x) = a ^ (1 / 2 : ℝ) * a ^ (1 / 2 - x) := by
      rw [← Real.rpow_add hpos]; congr 1; ring
    have e2 : M ^ (1 / 2 : ℝ) = M ^ (1 / 2 - x) * M ^ x := by
      rw [← Real.rpow_add hM]; congr 1; ring
    rw [e1, e2]
    have h3 : a ^ (1 / 2 - x) ≤ M ^ (1 / 2 - x) := Real.rpow_le_rpow ha haM (by linarith)
    have h4 : 0 ≤ a ^ (1 / 2 : ℝ) := Real.rpow_nonneg ha _
    have h5 : 0 ≤ M ^ x := Real.rpow_nonneg hM.le _
    calc a ^ (1 / 2 : ℝ) * a ^ (1 / 2 - x) * M ^ x ≤ a ^ (1 / 2 : ℝ) * M ^ (1 / 2 - x) * M ^ x := by
          gcongr
      _ = a ^ (1 / 2 : ℝ) * (M ^ (1 / 2 - x) * M ^ x) := by ring

lemma half_closed {M ε θ : ℝ} (hM : 0 < M) (hε : 0 ≤ ε) :
    (M ^ (1 - θ) * ε ^ θ) ^ (1 / 2 : ℝ) * M ^ (1 / 2 : ℝ) = M ^ (1 - θ / 2) * ε ^ (θ / 2) := by
  rw [Real.mul_rpow (Real.rpow_nonneg hM.le _) (Real.rpow_nonneg hε _), ← Real.rpow_mul hM.le,
    ← Real.rpow_mul hε]
  have : M ^ ((1 - θ) * (1 / 2)) * M ^ (1 / 2 : ℝ) = M ^ (1 - θ / 2) := by
    rw [← Real.rpow_add hM]; congr 1; ring
  rw [show θ * (1 / 2) = θ / 2 by ring, ← this]
  ring

lemma interp_le_self {M ε θ : ℝ} (hM : 0 < M) (hε : 0 ≤ ε) (hεM : ε ≤ M) (hθ : 0 ≤ θ) :
    M ^ (1 - θ) * ε ^ θ ≤ M := by
  calc M ^ (1 - θ) * ε ^ θ ≤ M ^ (1 - θ) * M ^ θ :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hε hεM hθ) (Real.rpow_nonneg hM.le _)
    _ = M := by rw [← Real.rpow_add hM]; simp

lemma interp_mono {M ε θ : ℝ} (hM : 0 < M) (hε : 0 ≤ ε) (hεM : ε ≤ M) (hθ : 0 < θ) :
    M ^ (1 - θ) * ε ^ θ ≤ M ^ (1 - θ / 2) * ε ^ (θ / 2) := by
  have e1 : ε ^ θ = ε ^ (θ / 2) * ε ^ (θ / 2) := by
    rw [← Real.rpow_add' hε (by linarith)]; congr 1; ring
  have e2 : M ^ (1 - θ / 2) = M ^ (1 - θ) * M ^ (θ / 2) := by
    rw [← Real.rpow_add hM]; congr 1; ring
  rw [e1, e2]
  have h3 : ε ^ (θ / 2) ≤ M ^ (θ / 2) := Real.rpow_le_rpow hε hεM (by linarith)
  have h4 : 0 ≤ ε ^ (θ / 2) := Real.rpow_nonneg hε _
  have h5 : 0 ≤ M ^ (1 - θ) := Real.rpow_nonneg hM.le _
  calc M ^ (1 - θ) * (ε ^ (θ / 2) * ε ^ (θ / 2)) ≤ M ^ (1 - θ) * (M ^ (θ / 2) * ε ^ (θ / 2)) := by
        gcongr
    _ = M ^ (1 - θ) * M ^ (θ / 2) * ε ^ (θ / 2) := by ring

/-- **The bound carried along the real axis.** A function holomorphic and bounded by `M` on the strip of
half-width `h` round `[0, B]`, and at most `ε ≤ M` on the real segment `[0, β₀]`, is at most
`M^{1−θ} ε^θ` on the whole real segment `[0, B]`, with one exponent `θ = 2^{−k} > 0` that depends only on `B`,
`β₀` and `h`. -/
theorem rate_continuation {B β₀ h M : ℝ} (hβ₀ : 0 < β₀) (hh : 0 < h) (hM : 0 < M) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ ∀ (G : ℂ → ℂ) (ε : ℝ), 0 ≤ ε → ε ≤ M →
      DifferentiableOn ℂ G (strip B h) → (∀ z ∈ strip B h, ‖G z‖ ≤ M) →
      (∀ t : ℝ, 0 ≤ t → t ≤ β₀ → ‖G (t : ℂ)‖ ≤ ε) →
      ∀ t : ℝ, 0 ≤ t → t ≤ B → ‖G (t : ℂ)‖ ≤ M ^ (1 - θ) * ε ^ θ := by
  set r := min (β₀ / 4) (h / 2) with hr
  have hr0 : 0 < r := lt_min (by positivity) (by positivity)
  have hr1 : r ≤ β₀ / 4 := min_le_left _ _
  set d := r * (Real.cosh (1 / 2) - 1) with hd
  have hd0 : 0 < d := mul_pos hr0 (by linarith [Real.one_lt_cosh.mpr (show (1 / 2 : ℝ) ≠ 0 by norm_num)])
  set k := ⌈(B - β₀) / d⌉₊ with hk
  refine ⟨(1 / 2) ^ k, by positivity, pow_le_one₀ (by norm_num) (by norm_num), ?_⟩
  intro G ε hε hεM hG hGM hbase
  -- the induction on the number of ellipses
  have step : ∀ j : ℕ, ∀ t : ℝ, 0 ≤ t → t ≤ β₀ + j * d → t ≤ B →
      ‖G (t : ℂ)‖ ≤ M ^ (1 - (1 / 2 : ℝ) ^ j) * ε ^ ((1 / 2 : ℝ) ^ j) := by
    intro j
    induction j with
    | zero =>
      intro t ht0 ht1 _
      simp only [pow_zero, sub_self, Real.rpow_zero, Real.rpow_one, one_mul]
      exact hbase t ht0 (by simpa using ht1)
    | succ j ih =>
      intro t ht0 ht1 htB
      set θ := (1 / 2 : ℝ) ^ j with hθ
      have hθ0 : 0 < θ := by positivity
      have hθ' : (1 / 2 : ℝ) ^ (j + 1) = θ / 2 := by rw [pow_succ]; ring
      rw [hθ']
      set b := β₀ + j * d with hb
      have hbβ : β₀ ≤ b := by have : (0 : ℝ) ≤ j * d := by positivity
                              linarith
      by_cases htb : t ≤ b
      · exact (ih t ht0 htb htB).trans (interp_mono hM hε hεM hθ0)
      · push_neg at htb
        have hbB : b ≤ B := by linarith
        set a := M ^ (1 - θ) * ε ^ θ with ha
        have ha0 : 0 ≤ a := mul_nonneg (Real.rpow_nonneg hM.le _) (Real.rpow_nonneg hε _)
        have haM : a ≤ M := interp_le_self hM hε hεM hθ0.le
        -- the point `t` on the ellipse's axis
        have hcosh : Real.cosh 0 ≤ (t - (b - r)) / r ∧ (t - (b - r)) / r ≤ Real.cosh (1 / 2) := by
          rw [Real.cosh_zero]
          constructor
          · rw [le_div_iff₀ hr0]; linarith
          · rw [div_le_iff₀ hr0]
            have : t ≤ b + d := by push_cast at ht1; linarith
            rw [hd] at this; linarith
        obtain ⟨x, ⟨hx0, hx1⟩, hxt⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2)
          Real.continuous_cosh.continuousOn hcosh
        have htx : t = (b - r) + r * Real.cosh x := by
          rw [hxt]; field_simp; ring
        have hstep := ellipse_step (isOpen_strip B h) hG (c := b - r) (r := r) (a := a) (M := M)
          (fun s hs0 hs1 => ellipse_mem_strip hβ₀ hh hbβ hbB s hs0 hs1)
          (fun s hs0 hs1 => hGM _ (ellipse_mem_strip hβ₀ hh hbβ hbB s hs0 hs1))
          (fun t' ht'0 ht'1 => ih t' (by linarith) (by linarith) (by linarith)) hr0.le hx0
          (by linarith)
        rw [← htx] at hstep
        calc ‖G (t : ℂ)‖ ≤ a ^ (1 - x) * M ^ x := hstep
          _ ≤ a ^ (1 / 2 : ℝ) * M ^ (1 / 2 : ℝ) := interp_le_half ha0 haM hM hx0 hx1
          _ = M ^ (1 - θ / 2) * ε ^ (θ / 2) := half_closed hM hε
  intro t ht0 htB
  refine step k t ht0 ?_ htB
  have h1 : (B - β₀) / d ≤ k := Nat.le_ceil _
  have h2 : B - β₀ ≤ k * d := by rwa [div_le_iff₀ hd0] at h1
  linarith
