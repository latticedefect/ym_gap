import Mathlib
import YMGap.KineticSlice

/-!
# The first eigenvalue of the submission's kernel from below, the second from above (2026-11-17)

`YMGap/KineticSlice.lean` bounds the form of the transfer kernel `heat = D · kin · D` on the functions orthogonal to
the half weight `D = e^{−βV/2}`, in units of the kinetic vacuum `linkZ^{#links}`. This file adds the other side: a
lower bound on the form at the constant function, in the same units, and the two together as a statement about the
first two eigenvalues in variational form.

## What is here

* `kinR_nonneg`, `continuous_kinR`, `integral_kinR` (`∫ kin(X, Y) dY = linkZ^{#links}`),
  `integral_integral_kinR_mul` (`∬ kin(X, Y) g(Y) = linkZ^{#links} ∫ g`): the kinetic kernel is nonnegative, with the
  same mass in each variable.
* **`heat_vacuum_ge`** (Jensen, by the tangent line of the exponential at the mean): for every `β`,
  `linkZ^{#links} · exp(−β ∫ V) ≤ Re ∬ heat`. The right side is the form of the kernel at the constant function `1`,
  which has norm one, so it is a lower bound on the first eigenvalue.
* `heat_form_le_norm`: for `β ≥ 0` and continuous `f` orthogonal to `D`,
  `Re ∬ f heat f ≤ linkZ^{#links} (1 − e^{−2β}/linkZ) ∫ f²`.
* **`heat_second_le`** (min–max): any two continuous functions have a combination, with coefficients not both zero,
  on which the form is at most `linkZ^{#links} (1 − e^{−2β}/linkZ)` times the square norm. This is the statement
  "the second eigenvalue is at most `linkZ^{#links} (1 − e^{−2β}/linkZ)`" with no spectral theory.
* **`heat_gap_window`**: if `1 − e^{−2β}/linkZ < exp(−β ∫ V)` the two bounds are separated;
  `potential_le`, `heat_gap_of_small`: it suffices that `1 − e^{−2β}/linkZ < exp(−2β · #plaquettes)`.

## What is not here

A gap uniform in the volume. `∫ V` is proportional to the number of plaquettes of the slice, so the window
`1 − e^{−2β}/linkZ < exp(−β ∫ V)` closes as the volume grows at fixed `β`. This is a limit of the units, not of the
proof: the first eigenvalue itself is smaller than `linkZ^{#links}` by a factor exponential in the volume, while the
bound on the second is `linkZ^{#links}` times a constant. A volume-uniform statement has to measure the second
eigenvalue against the first directly.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.FirstEigenvalue

open MeasureTheory YM YM.Lattice YM.Slice Function
open YangMills.LatticeLetter YangMills.PlaquetteLetter YangMills.PlaquetteDecay YangMills.LetterFlip
open YangMills.SliceTensor YangMills.SliceGaussLaw YangMills.KineticSlice

variable (G : Gauge) {n : Side} (a : Axis)

/-! ## The kinetic kernel: nonnegative, with the same mass in each variable -/

lemma kinR_nonneg (β : ℝ) (X Y : Leaf G a n) : 0 ≤ kinR G a β X Y :=
  integral_nonneg fun _ => (Real.exp_pos _).le

lemma continuous_kinR (β : ℝ) :
    Continuous fun p : Leaf G a n × Leaf G a n => kinR G a β p.1 p.2 := by
  unfold kinR
  exact continuous_integral_param (threads n G a)
    (Φ := fun q : (Leaf G a n × Leaf G a n) × Thread G a n =>
      Real.exp (-β * transition a q.1.1 q.1.2 q.2))
    (Real.continuous_exp.comp (continuous_const.mul (continuous_transition G a)))

/-- The mass of the kinetic kernel in the later slice: `linkZ^{#links}`. -/
lemma integral_kinR (β : ℝ) (X : Leaf G a n) :
    ∫ Y, kinR G a β X Y ∂(trans n G a) = linkZ G β ^ Fintype.card (Tile a n) := by
  have h := kin_vacuum G a β X
  have e : ∫ Y, kin G a β X Y ∂(trans n G a) = ((∫ Y, kinR G a β X Y ∂(trans n G a) : ℝ) : ℂ) := by
    simp_rw [kin_eq_ofReal]
    exact integral_ofReal
  rw [e] at h
  unfold vacuumWeight at h
  exact_mod_cast h

/-- The mass of the kinetic kernel in the earlier slice, against a function of the later one. -/
lemma integral_integral_kinR_mul (β : ℝ) {g : Leaf G a n → ℝ} (hg : Continuous g) :
    ∫ X, ∫ Y, kinR G a β X Y * g Y ∂(trans n G a) ∂(trans n G a) =
      linkZ G β ^ Fintype.card (Tile a n) * ∫ X, g X ∂(trans n G a) := by
  have e1 : ∀ X : Leaf G a n, ∫ Y, kinR G a β X Y * g Y ∂(trans n G a) =
      ∫ u, prodOp G β (Fn.mk G g hg) (repaint a X u⁻¹) ∂(threads n G a) := fun X =>
    integral_kinR_mul G a β (Fn.mk G g hg) X
  simp_rw [e1]
  have hc : Continuous fun p : Leaf G a n × Thread G a n =>
      prodOp G β (Fn.mk G g hg) (repaint a p.1 p.2⁻¹) :=
    (Fn.continuous G _).comp (continuous_repaint_inv G a)
  have hi : Integrable (Function.uncurry fun (X : Leaf G a n) (u : Thread G a n) =>
      prodOp G β (Fn.mk G g hg) (repaint a X u⁻¹)) ((trans n G a).prod (threads n G a)) :=
    integrable_compact _ hc
  rw [integral_integral_swap hi]
  have hu : ∀ u : Thread G a n, ∫ X, prodOp G β (Fn.mk G g hg) (repaint a X u⁻¹) ∂(trans n G a) =
      ∫ X, prodOp G β (Fn.mk G g hg) X ∂(trans n G a) := by
    intro u
    have mp := measurePreserving_repaint (G := G) a u⁻¹
    calc ∫ X, prodOp G β (Fn.mk G g hg) (repaint a X u⁻¹) ∂(trans n G a)
        = ∫ Z, prodOp G β (Fn.mk G g hg) Z
            ∂(Measure.map (fun X : Leaf G a n => repaint a X u⁻¹) (trans n G a)) :=
          (integral_map mp.aemeasurable
            (by rw [mp.map_eq]; exact (Fn.continuous G _).aestronglyMeasurable)).symm
      _ = ∫ X, prodOp G β (Fn.mk G g hg) X ∂(trans n G a) := by rw [mp.map_eq]
  simp_rw [hu]
  rw [integral_const]
  simp only [probReal_univ, one_smul]
  exact integral_prodOp G β (Fn.mk G g hg)

lemma integral_prod_kinR_left (β : ℝ) {k : Leaf G a n → ℝ} (hk : Continuous k) :
    ∫ p, kinR G a β p.1 p.2 * k p.1 ∂((trans n G a).prod (trans n G a)) =
      linkZ G β ^ Fintype.card (Tile a n) * ∫ X, k X ∂(trans n G a) := by
  have hc : Continuous fun p : Leaf G a n × Leaf G a n => kinR G a β p.1 p.2 * k p.1 :=
    (continuous_kinR G a β).mul (hk.comp continuous_fst)
  rw [integral_prod _ (integrable_compact _ hc), ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun X => ?_)
  show ∫ Y, kinR G a β X Y * k X ∂(trans n G a) = linkZ G β ^ Fintype.card (Tile a n) * k X
  rw [integral_mul_const, integral_kinR]

lemma integral_prod_kinR_right (β : ℝ) {g : Leaf G a n → ℝ} (hg : Continuous g) :
    ∫ p, kinR G a β p.1 p.2 * g p.2 ∂((trans n G a).prod (trans n G a)) =
      linkZ G β ^ Fintype.card (Tile a n) * ∫ X, g X ∂(trans n G a) := by
  have hc : Continuous fun p : Leaf G a n × Leaf G a n => kinR G a β p.1 p.2 * g p.2 :=
    (continuous_kinR G a β).mul (hg.comp continuous_snd)
  rw [integral_prod _ (integrable_compact _ hc)]
  exact integral_integral_kinR_mul G a β hg

lemma continuous_potential : Continuous fun X : Leaf G a n => potential a X := by
  unfold potential
  fun_prop

/-! ## The form at the constant function -/

/-- The form of the kernel at the constant function, as a real integral over pairs of slices. -/
lemma re_integral_heat (β : ℝ) :
    (∫ X, ∫ Y, heat a β X Y ∂(trans n G a) ∂(trans n G a)).re =
      ∫ p, evenPart a β p.1 * kinR G a β p.1 p.2 * evenPart a β p.2
        ∂((trans n G a).prod (trans n G a)) := by
  have e : ∀ X Y : Leaf G a n, heat a β X Y =
      ((evenPart a β X * kinR G a β X Y * evenPart a β Y : ℝ) : ℂ) := by
    intro X Y
    rw [heat_eq_evenPart_mul_kin, kin_eq_ofReal]
    push_cast
    ring
  have e3 : ∀ X : Leaf G a n, ∫ Y, heat a β X Y ∂(trans n G a) =
      ((∫ Y, evenPart a β X * kinR G a β X Y * evenPart a β Y ∂(trans n G a) : ℝ) : ℂ) := by
    intro X
    simp_rw [e]
    exact integral_ofReal
  simp_rw [e3]
  have e4 : ∫ X, ((∫ Y, evenPart a β X * kinR G a β X Y * evenPart a β Y ∂(trans n G a) : ℝ) : ℂ)
      ∂(trans n G a) =
      ((∫ X, ∫ Y, evenPart a β X * kinR G a β X Y * evenPart a β Y ∂(trans n G a) ∂(trans n G a) : ℝ) : ℂ) :=
    integral_ofReal
  rw [e4, Complex.ofReal_re]
  have hc : Continuous fun p : Leaf G a n × Leaf G a n =>
      evenPart a β p.1 * kinR G a β p.1 p.2 * evenPart a β p.2 :=
    (((continuous_evenPart G a β).comp continuous_fst).mul (continuous_kinR G a β)).mul
      ((continuous_evenPart G a β).comp continuous_snd)
  exact (integral_prod _ (integrable_compact _ hc)).symm

/-- The integral of the kinetic kernel against a function affine in the two potentials. -/
lemma integral_prod_lower (β c0 c1 : ℝ) :
    ∫ p, (kinR G a β p.1 p.2 * (c0 + c1 * potential a p.1) +
        kinR G a β p.1 p.2 * (c1 * potential a p.2)) ∂((trans n G a).prod (trans n G a)) =
      linkZ G β ^ Fintype.card (Tile a n) * (c0 + 2 * c1 * ∫ X, potential a X ∂(trans n G a)) := by
  have hV := continuous_potential G (n := n) a
  have hk : Continuous fun X : Leaf G a n => c0 + c1 * potential a X :=
    continuous_const.add (continuous_const.mul hV)
  have hg : Continuous fun X : Leaf G a n => c1 * potential a X := continuous_const.mul hV
  have c1' : Continuous fun p : Leaf G a n × Leaf G a n =>
      kinR G a β p.1 p.2 * (c0 + c1 * potential a p.1) :=
    (continuous_kinR G a β).mul (hk.comp continuous_fst)
  have c2' : Continuous fun p : Leaf G a n × Leaf G a n =>
      kinR G a β p.1 p.2 * (c1 * potential a p.2) :=
    (continuous_kinR G a β).mul (hg.comp continuous_snd)
  have iV : Integrable (fun X : Leaf G a n => potential a X) (trans n G a) := integrable_compact _ hV
  have ik : ∫ X, (c0 + c1 * potential a X) ∂(trans n G a) =
      c0 + c1 * ∫ X, potential a X ∂(trans n G a) := by
    rw [integral_add (integrable_const _) (iV.const_mul c1), integral_const, integral_const_mul]
    simp only [probReal_univ, one_smul]
  rw [integral_add (integrable_compact _ c1') (integrable_compact _ c2'),
    integral_prod_kinR_left G a β hk, integral_prod_kinR_right G a β hg, ik, integral_const_mul]
  ring

/-- **The first eigenvalue from below** (Jensen). The form of the kernel at the constant function `1` is at least
the kinetic vacuum's weight times `exp(−β ∫ V)`. -/
theorem heat_vacuum_ge (β : ℝ) :
    linkZ G β ^ Fintype.card (Tile a n) * Real.exp (-(β * ∫ X, potential a X ∂(trans n G a))) ≤
      (∫ X, ∫ Y, heat a β X Y ∂(trans n G a) ∂(trans n G a)).re := by
  rw [re_integral_heat]
  set m : ℝ := β * ∫ X, potential a X ∂(trans n G a) with hm
  have hV := continuous_potential G (n := n) a
  have hD := continuous_evenPart G (n := n) a β
  -- the tangent line of the exponential at the mean
  have hpt : ∀ p : Leaf G a n × Leaf G a n,
      kinR G a β p.1 p.2 * (Real.exp (-m) * (1 + m) + -(Real.exp (-m) * β / 2) * potential a p.1) +
        kinR G a β p.1 p.2 * (-(Real.exp (-m) * β / 2) * potential a p.2) ≤
      evenPart a β p.1 * kinR G a β p.1 p.2 * evenPart a β p.2 := by
    intro p
    have ht := Real.add_one_le_exp (m - β * potential a p.1 / 2 - β * potential a p.2 / 2)
    have hDD : evenPart a β p.1 * evenPart a β p.2 =
        Real.exp (-m) * Real.exp (m - β * potential a p.1 / 2 - β * potential a p.2 / 2) := by
      unfold evenPart
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    have h1 := mul_le_mul_of_nonneg_left ht (Real.exp_pos (-m)).le
    have h2 := mul_le_mul_of_nonneg_left h1 (kinR_nonneg G a β p.1 p.2)
    have e2 : evenPart a β p.1 * kinR G a β p.1 p.2 * evenPart a β p.2 =
        kinR G a β p.1 p.2 * (evenPart a β p.1 * evenPart a β p.2) := by ring
    rw [e2, hDD]
    linarith
  have cl1 : Continuous fun p : Leaf G a n × Leaf G a n =>
      kinR G a β p.1 p.2 * (Real.exp (-m) * (1 + m) + -(Real.exp (-m) * β / 2) * potential a p.1) :=
    (continuous_kinR G a β).mul
      ((continuous_const.add (continuous_const.mul hV)).comp continuous_fst)
  have cl2 : Continuous fun p : Leaf G a n × Leaf G a n =>
      kinR G a β p.1 p.2 * (-(Real.exp (-m) * β / 2) * potential a p.2) :=
    (continuous_kinR G a β).mul ((continuous_const.mul hV).comp continuous_snd)
  have cu : Continuous fun p : Leaf G a n × Leaf G a n =>
      evenPart a β p.1 * kinR G a β p.1 p.2 * evenPart a β p.2 :=
    ((hD.comp continuous_fst).mul (continuous_kinR G a β)).mul (hD.comp continuous_snd)
  have hmono := integral_mono (μ := (trans n G a).prod (trans n G a))
    (integrable_compact _ (cl1.add cl2)) (integrable_compact _ cu) hpt
  have hval := integral_prod_lower G (n := n) a β (Real.exp (-m) * (1 + m)) (-(Real.exp (-m) * β / 2))
  have hfin : linkZ G β ^ Fintype.card (Tile a n) * (Real.exp (-m) * (1 + m) +
      2 * -(Real.exp (-m) * β / 2) * ∫ X, potential a X ∂(trans n G a)) =
      linkZ G β ^ Fintype.card (Tile a n) * Real.exp (-m) := by
    rw [hm]
    ring
  rw [hfin] at hval
  rw [← hval]
  exact hmono

/-! ## The second eigenvalue from above -/

/-- On the functions orthogonal to the half weight the form is at most the Doeblin constant times the kinetic
vacuum's weight times the square norm. -/
theorem heat_form_le_norm {β : ℝ} (hβ : 0 ≤ β) (f : Leaf G a n → ℝ) (hf : Continuous f)
    (h0 : ∫ X, evenPart a β X * f X ∂(trans n G a) = 0) :
    (∫ X, ∫ Y, (f X : ℂ) * heat a β X Y * (f Y : ℂ) ∂(trans n G a) ∂(trans n G a)).re ≤
      linkZ G β ^ Fintype.card (Tile a n) * (1 - Real.exp (-(2 * β)) / linkZ G β) *
        ∫ X, f X ^ 2 ∂(trans n G a) := by
  have h1 := heat_form_le G a hβ f hf h0
  have hD := continuous_evenPart G (n := n) a β
  have c1 : Continuous fun X : Leaf G a n => (evenPart a β X * f X) ^ 2 := (hD.mul hf).pow 2
  have c2 : Continuous fun X : Leaf G a n => f X ^ 2 := hf.pow 2
  have h2 : ∫ X, (evenPart a β X * f X) ^ 2 ∂(trans n G a) ≤ ∫ X, f X ^ 2 ∂(trans n G a) := by
    refine integral_mono (integrable_compact _ c1) (integrable_compact _ c2) fun X => ?_
    show (evenPart a β X * f X) ^ 2 ≤ f X ^ 2
    have hd0 := (evenPart_pos G a β X).le
    have hd1 := evenPart_le_one G a hβ X
    have hd2 : evenPart a β X ^ 2 ≤ 1 := pow_le_one₀ hd0 hd1
    rw [mul_pow]
    nlinarith [sq_nonneg (f X)]
  have hℓ : 0 ≤ 1 - Real.exp (-(2 * β)) / linkZ G β := by
    rw [sub_nonneg, div_le_one (linkZ_pos G hβ)]
    exact exp_le_linkZ G hβ
  have hc : 0 ≤ linkZ G β ^ Fintype.card (Tile a n) * (1 - Real.exp (-(2 * β)) / linkZ G β) :=
    mul_nonneg (pow_nonneg (linkZ_nonneg G β) _) hℓ
  exact h1.trans (mul_le_mul_of_nonneg_left h2 hc)

/-- **The second eigenvalue from above** (min–max). Any two continuous functions have a combination, with
coefficients not both zero, on which the form of the kernel is at most `linkZ^{#links} (1 − e^{−2β}/linkZ)` times
the square norm. -/
theorem heat_second_le {β : ℝ} (hβ : 0 ≤ β) (f₁ f₂ : Leaf G a n → ℝ) (h₁ : Continuous f₁)
    (h₂ : Continuous f₂) :
    ∃ c₁ c₂ : ℝ, (c₁ ≠ 0 ∨ c₂ ≠ 0) ∧
      (∫ X, ∫ Y, ((c₁ * f₁ X + c₂ * f₂ X : ℝ) : ℂ) * heat a β X Y * ((c₁ * f₁ Y + c₂ * f₂ Y : ℝ) : ℂ)
          ∂(trans n G a) ∂(trans n G a)).re ≤
        linkZ G β ^ Fintype.card (Tile a n) * (1 - Real.exp (-(2 * β)) / linkZ G β) *
          ∫ X, (c₁ * f₁ X + c₂ * f₂ X) ^ 2 ∂(trans n G a) := by
  have hD := continuous_evenPart G (n := n) a β
  have i1 : Integrable (fun X : Leaf G a n => evenPart a β X * f₁ X) (trans n G a) :=
    integrable_compact _ (hD.mul h₁)
  have i2 : Integrable (fun X : Leaf G a n => evenPart a β X * f₂ X) (trans n G a) :=
    integrable_compact _ (hD.mul h₂)
  have key : ∀ c₁ c₂ : ℝ, ∫ X, evenPart a β X * (c₁ * f₁ X + c₂ * f₂ X) ∂(trans n G a) =
      c₁ * ∫ X, evenPart a β X * f₁ X ∂(trans n G a) +
        c₂ * ∫ X, evenPart a β X * f₂ X ∂(trans n G a) := by
    intro c₁ c₂
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (i1.const_mul c₁) (i2.const_mul c₂)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun X => ?_)
    show evenPart a β X * (c₁ * f₁ X + c₂ * f₂ X) =
      c₁ * (evenPart a β X * f₁ X) + c₂ * (evenPart a β X * f₂ X)
    ring
  have hcont : ∀ c₁ c₂ : ℝ, Continuous fun X : Leaf G a n => c₁ * f₁ X + c₂ * f₂ X := fun c₁ c₂ =>
    (continuous_const.mul h₁).add (continuous_const.mul h₂)
  by_cases h : ∫ X, evenPart a β X * f₁ X ∂(trans n G a) = 0 ∧
      ∫ X, evenPart a β X * f₂ X ∂(trans n G a) = 0
  · refine ⟨1, 0, Or.inl one_ne_zero,
      heat_form_le_norm G a hβ (fun X => 1 * f₁ X + 0 * f₂ X) (hcont 1 0) ?_⟩
    rw [key, h.1, h.2]
    ring
  · refine ⟨∫ X, evenPart a β X * f₂ X ∂(trans n G a), -∫ X, evenPart a β X * f₁ X ∂(trans n G a), ?_,
      heat_form_le_norm G a hβ _ (hcont _ _) ?_⟩
    · by_contra hh
      push Not at hh
      exact h ⟨neg_eq_zero.mp hh.2, hh.1⟩
    · rw [key]
      ring

/-! ## The window in which the two bounds are separated -/

/-- **The finite-volume window.** If the Doeblin constant is below `exp(−β ∫ V)`, the form at the constant function
is strictly above the bound that holds on the functions orthogonal to the half weight. -/
theorem heat_gap_window {β : ℝ} (hβ : 0 ≤ β)
    (hwin : 1 - Real.exp (-(2 * β)) / linkZ G β <
      Real.exp (-(β * ∫ X, potential a X ∂(trans n G a)))) :
    linkZ G β ^ Fintype.card (Tile a n) * (1 - Real.exp (-(2 * β)) / linkZ G β) <
      (∫ X, ∫ Y, heat a β X Y ∂(trans n G a) ∂(trans n G a)).re :=
  lt_of_lt_of_le (mul_lt_mul_of_pos_left hwin (pow_pos (linkZ_pos G hβ) _)) (heat_vacuum_ge G a β)

/-- The potential of a slice is at most twice the number of its plaquettes. -/
theorem potential_le (X : Leaf G a n) : potential a X ≤ 2 * Fintype.card (SmallFace a n) := by
  unfold potential
  have h := Finset.sum_le_card_nsmul (Finset.univ : Finset (SmallFace a n))
    (fun i => G.price (smallLoop a X i)) 2 fun i _ => (G.price_range _).2
  rw [Finset.card_univ, nsmul_eq_mul] at h
  linarith

/-- **The window in terms of the number of plaquettes**: it suffices that
`1 − e^{−2β}/linkZ < exp(−2β · #plaquettes)`. -/
theorem heat_gap_of_small {β : ℝ} (hβ : 0 ≤ β)
    (hwin : 1 - Real.exp (-(2 * β)) / linkZ G β <
      Real.exp (-(β * (2 * Fintype.card (SmallFace a n))))) :
    linkZ G β ^ Fintype.card (Tile a n) * (1 - Real.exp (-(2 * β)) / linkZ G β) <
      (∫ X, ∫ Y, heat a β X Y ∂(trans n G a) ∂(trans n G a)).re := by
  refine heat_gap_window G a hβ (lt_of_lt_of_le hwin ?_)
  rw [Real.exp_le_exp, neg_le_neg_iff]
  refine mul_le_mul_of_nonneg_left ?_ hβ
  have hV := continuous_potential G (n := n) a
  have h1 := integral_mono (μ := trans n G a) (integrable_compact _ hV) (integrable_const _)
    (fun X => potential_le G a X)
  rw [integral_const] at h1
  simpa [probReal_univ] using h1

end YangMills.FirstEigenvalue
