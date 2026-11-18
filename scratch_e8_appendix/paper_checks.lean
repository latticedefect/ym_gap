import YMGap.H4Fold

/-! Drafts of the statements of Moxness's paper against the Lean (2026-11-18), checked here against the compiled
`H4Fold` before they go into `YMGap/H4Fold.lean`. -/

open Matrix
open scoped goldenRatio

namespace YangMills.H4Fold

open YangMills.E8Block YangMills.E8Names

theorem foldInv_bottom (i : Fin 4) (j : Fin 8) : foldInv (Fin.natAdd 4 i) j = twin i j / 4 := by
  fin_cases i <;> fin_cases j <;> simp [foldInv, twin] <;> ring

theorem foldInv_mulVec_bottom (v : Fin 8 → ℝ) (i : Fin 4) :
    (foldInv *ᵥ v) (Fin.natAdd 4 i) = (twin *ᵥ v) i / 4 := by
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, foldInv, twin] <;> ring

theorem vanOss_twin (a b c d : ℝ) (v : Fin 8 → ℝ) :
    (foldInv *ᵥ ![0, 0, 0, 0, a, b, c, d]) ⬝ᵥ v =
      (a * (twin *ᵥ v) 0 + b * (twin *ᵥ v) 1 + c * (twin *ᵥ v) 2 + d * (twin *ᵥ v) 3) / 4 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, Fin.sum_univ_four, foldInv, twin]
  ring

noncomputable def vanOssX : Fin 8 → ℝ := ![0, 0, 0, 0, -(2 * φ * Real.sin (2 * Real.pi / 60)), 0, 1, 0]

noncomputable def vanOssY : Fin 8 → ℝ :=
  ![0, 0, 0, 0, 0, 2 * φ * Real.sin (2 * Real.pi / 30), 0, 2 * Real.sin (2 * Real.pi / 15)]

noncomputable def vanOssZ : Fin 8 → ℝ := ![0, 0, 0, 0, 1, 0, 2 * φ * Real.sin (2 * Real.pi / 60), 0]

theorem s5_four : (√5 : ℝ) ^ 4 = 25 := by rw [show (√5 : ℝ) ^ 4 = ((√5) ^ 2) ^ 2 by ring, s5_sq]; norm_num

theorem s5_five : (√5 : ℝ) ^ 5 = 25 * √5 := by rw [pow_succ, s5_four]

theorem foldInv_x (s : ℝ) : foldInv *ᵥ ![0, 0, 0, 0, -(2 * φ * s), 0, 1, 0] =
    ![s / 2, 1 / 4, 0, -(φ / 4), -(φ ^ 3 * s / 2), 1 / 4, 0, φ / 4] := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, foldInv, Real.goldenRatio] <;>
    ring_nf <;> (try simp only [s5_sq, s5_cube]) <;> (try ring_nf)

theorem foldInv_y (t u : ℝ) : foldInv *ᵥ ![0, 0, 0, 0, 0, 2 * φ * t, 0, 2 * u] =
    ![0, -(φ ^ 2 * t / 2), φ * (t - u) / 2, u / 2, 0, φ ^ 2 * t / 2, φ * (t + u) / 2, u / 2] := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, foldInv, Real.goldenRatio] <;>
    ring_nf <;> (try simp only [s5_sq, s5_cube]) <;> (try ring_nf)

theorem foldInv_z (s : ℝ) : foldInv *ᵥ ![0, 0, 0, 0, 1, 0, 2 * φ * s, 0] =
    ![(1 - φ) / 4, φ * s / 2, 0, -(φ ^ 2 * s / 2), φ ^ 2 / 4, φ * s / 2, 0, φ ^ 2 * s / 2] := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_eight, foldInv, Real.goldenRatio] <;>
    ring_nf <;> (try simp only [s5_sq, s5_cube]) <;> (try ring_nf)

theorem eq3_X : foldInv *ᵥ vanOssX = ![Real.sin (2 * Real.pi / 60) / 2, 1 / 4, 0, -(φ / 4),
    -(φ ^ 3 * Real.sin (2 * Real.pi / 60) / 2), 1 / 4, 0, φ / 4] := foldInv_x _

theorem eq3_Y : foldInv *ᵥ vanOssY = ![0, -(φ ^ 2 * Real.sin (2 * Real.pi / 30) / 2),
    φ * (Real.sin (2 * Real.pi / 30) - Real.sin (2 * Real.pi / 15)) / 2, Real.sin (2 * Real.pi / 15) / 2, 0,
    φ ^ 2 * Real.sin (2 * Real.pi / 30) / 2, φ * (Real.sin (2 * Real.pi / 30) + Real.sin (2 * Real.pi / 15)) / 2,
    Real.sin (2 * Real.pi / 15) / 2] := foldInv_y _ _

theorem eq3_Z : foldInv *ᵥ vanOssZ = ![(1 - φ) / 4, φ * Real.sin (2 * Real.pi / 60) / 2, 0,
    -(φ ^ 2 * Real.sin (2 * Real.pi / 60) / 2), φ ^ 2 / 4, φ * Real.sin (2 * Real.pi / 60) / 2, 0,
    φ ^ 2 * Real.sin (2 * Real.pi / 60) / 2] := foldInv_z _

theorem eq3_Y_fifth : (foldInv *ᵥ vanOssY) 4 = 0 := by rw [eq3_Y]; simp

theorem eq3_orth :
    (foldInv *ᵥ vanOssX) ⬝ᵥ (foldInv *ᵥ vanOssY) = 0 ∧ (foldInv *ᵥ vanOssX) ⬝ᵥ (foldInv *ᵥ vanOssZ) = 0 ∧
      (foldInv *ᵥ vanOssY) ⬝ᵥ (foldInv *ᵥ vanOssZ) = 0 := by
  rw [eq3_X, eq3_Y, eq3_Z]
  refine ⟨?_, ?_, ?_⟩ <;> simp [dotProduct, Fin.sum_univ_eight, Real.goldenRatio] <;> ring_nf <;>
    (try simp only [s5_sq, s5_cube, s5_four, s5_five]) <;> (try ring_nf)

theorem sin_sixty_pos : 0 < Real.sin (2 * Real.pi / 60) :=
  Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])

theorem eq3_printed_not_orth :
    (foldInv *ᵥ vanOssX) ⬝ᵥ Function.update (foldInv *ᵥ vanOssY) 4 (1 / 4) ≠ 0 := by
  have key : (foldInv *ᵥ vanOssX) ⬝ᵥ Function.update (foldInv *ᵥ vanOssY) 4 (1 / 4) =
      -(φ ^ 3 * Real.sin (2 * Real.pi / 60) / 8) := by
    have h := eq3_orth.1
    rw [eq3_X, eq3_Y] at h ⊢
    simp [dotProduct, Fin.sum_univ_eight, Function.update_apply] at h ⊢
    linarith
  rw [key]
  have := sin_sixty_pos
  have := Real.goldenRatio_pos
  exact neg_ne_zero.mpr (by positivity)

private theorem big_AB' : ∀ s ∈ big, Ico.A (image s) = 16 ∧ Ico.B (image s) = 0 := by decide +kernel

private theorem small_AB' : ∀ r ∈ small, Ico.A (image r) = 32 ∧ Ico.B (image r) = -16 := by decide +kernel

theorem perp_big : ∀ s ∈ big, Ico.perp (image s) = 16 := by
  intro s hs
  obtain ⟨hA, hB⟩ := big_AB' s hs
  simp [Ico.perp, hA, hB]

theorem perp_small : ∀ r ∈ small, Ico.perp (image r) = 16 * φ ^ 2 := by
  intro r hr
  obtain ⟨hA, hB⟩ := small_AB' r hr
  rw [Ico.perp, hA, hB]
  push_cast
  simp only [Real.goldenRatio, Real.goldenConj]
  ring_nf
  simp only [s5_sq]
  ring

theorem twin_small :
    (∀ r ∈ small, ∃ s ∈ big, ∀ i, (twin *ᵥ fun j => (toV r.v j : ℝ)) i = -φ * (twin *ᵥ fun j => (toV s.v j : ℝ)) i) ∧
      ∀ s ∈ big, ∃ r ∈ small, ∀ i,
        (twin *ᵥ fun j => (toV r.v j : ℝ)) i = -φ * (twin *ᵥ fun j => (toV s.v j : ℝ)) i := by
  have step : ∀ r s : Row, icoList (image r) = icoList (Ico.down (image s)) →
      ∀ i, (twin *ᵥ fun j => (toV r.v j : ℝ)) i = -φ * (twin *ᵥ fun j => (toV s.v j : ℝ)) i := by
    intro r s e i
    have h : foldIco (toV r.v) = Ico.down (foldIco (toV s.v)) := icoList_inj e
    rw [twin_coord, twin_coord, h]
    fin_cases i <;> simp [Ico.down, Real.goldenRatio, Real.goldenConj] <;> ring_nf <;>
      (try simp only [s5_sq]) <;> (try ring_nf)
  refine ⟨fun r hr => ?_, fun s hs => ?_⟩
  · obtain ⟨s, hs, e⟩ := small_eq_down_big.1 r hr
    exact ⟨s, hs, step r s e⟩
  · obtain ⟨r, hr, e⟩ := small_eq_down_big.2 s hs
    exact ⟨r, hr, step r s e⟩

theorem vanOss_small :
    ∀ r ∈ small, ∃ s ∈ big, ∀ a b c d : ℝ,
      (foldInv *ᵥ ![0, 0, 0, 0, a, b, c, d]) ⬝ᵥ (fun j => (toV r.v j : ℝ)) =
        -φ * ((foldInv *ᵥ ![0, 0, 0, 0, a, b, c, d]) ⬝ᵥ (fun j => (toV s.v j : ℝ))) := by
  intro r hr
  obtain ⟨s, hs, h⟩ := twin_small.1 r hr
  refine ⟨s, hs, fun a b c d => ?_⟩
  rw [vanOss_twin, vanOss_twin, h 0, h 1, h 2, h 3]
  ring

end YangMills.H4Fold

namespace YangMills.E8Names

theorem kind_of_weight :
    ∀ r ∈ rows, (isHalf r.v = (popcount r.bits % 2 == 0)) ∧
      (isD8 r.v = (popcount r.bits == 3 || popcount r.bits == 5)) ∧
        (has r .ortho8 = (popcount r.bits == 1 || popcount r.bits == 7)) := by decide +kernel

theorem pascal_columns :
    (List.range 9).map (fun k => (rows.filter fun r => isHalf r.v && popcount r.bits == k).length) =
        [1, 0, 28, 0, 70, 0, 28, 0, 1] ∧
      (List.range 9).map (fun k => (rows.filter fun r => isD8 r.v && popcount r.bits == k).length) =
        [0, 0, 0, 56, 0, 56, 0, 0, 0] := by decide +kernel

end YangMills.E8Names
