import YMGap.H4Fold
import YMGap.GoldenTree
import YMGap.GoldenCurve

/-! Drafts of the joins (a) and (b) (2026-11-18), checked against the compiled modules before they go into
`YMGap/H4Fold.lean`. -/

open Matrix
open scoped goldenRatio

namespace YangMills.H4Fold

open YangMills.E8Block YangMills.E8Names

/-- The conjugate coordinates of a point of `ℤ[φ]⁴`, `aᵢ + bᵢψ` (those of `twin_coord`). -/
noncomputable def icoConj (x : Ico) : Fin 4 → ℝ :=
  ![x.a0 + x.b0 * ψ, x.a1 + x.b1 * ψ, x.a2 + x.b2 * ψ, x.a3 + x.b3 * ψ]

theorem golden_unit_roots (t : ℝ) : t ^ 2 + t = 1 ↔ t = ϕ ∨ t = -φ := by
  constructor
  · intro h
    have h0 : (t - ϕ) * (t + φ) = 0 := by rw [ϕ]; linear_combination h - Real.goldenRatio_sq
    rcases mul_eq_zero.mp h0 with h2 | h2
    · left; linarith
    · right; linarith
  · rintro (rfl | rfl)
    · rw [ϕ]; linear_combination Real.goldenRatio_sq
    · linear_combination Real.goldenRatio_sq

theorem icoCoord_down (x : Ico) (i : Fin 4) : icoCoord (Ico.down x) i = ϕ * icoCoord x i := by
  fin_cases i <;> simp [icoCoord, Ico.down, ϕ, Real.goldenRatio] <;> ring_nf <;> (try simp only [s5_sq]) <;>
    (try ring_nf)

theorem icoConj_down (x : Ico) (i : Fin 4) : icoConj (Ico.down x) i = -φ * icoConj x i := by
  fin_cases i <;> simp [icoConj, Ico.down, Real.goldenRatio, Real.goldenConj] <;> ring_nf <;>
    (try simp only [s5_sq]) <;> (try ring_nf)

theorem down_golden (x : Ico) (i : Fin 4) :
    icoCoord (Ico.down (Ico.down x)) i + icoCoord (Ico.down x) i = icoCoord x i ∧
      icoConj (Ico.down (Ico.down x)) i + icoConj (Ico.down x) i = icoConj x i := by
  rw [icoCoord_down, icoCoord_down, icoConj_down, icoConj_down]
  have h1 := (golden_unit_roots ϕ).2 (Or.inl rfl)
  have h2 := (golden_unit_roots (-φ)).2 (Or.inr rfl)
  exact ⟨by linear_combination (icoCoord x i) * h1, by linear_combination (icoConj x i) * h2⟩

theorem down_golden_int (x : Ico) :
    List.zipWith (· + ·) (icoList (Ico.down (Ico.down x))) (icoList (Ico.down x)) = icoList x := by
  simp [icoList, Ico.down]

theorem hecke167_golden {u : Fin 15 → ℝ} (hu : Flip167.FlipOdd u) (i : Fin 15) :
    9 * level167_two.walk.step (level167_two.walk.step u) i + 3 * level167_two.walk.step u i = u i ∧
      16 * level167_three.walk.step (level167_three.walk.step u) i + 4 * level167_three.walk.step u i = u i := by
  rw [Flip167.golden_two hu i, Flip167.golden_three hu i]
  constructor <;> ring

theorem frobenius167_golden (t : ℝ) :
    t ^ 2 - (GoldenCurve.sumTwo : ℝ) * t + (GoldenCurve.prodTwo : ℝ) = 0 ↔ t = ϕ ∨ t = -φ := by
  rw [GoldenCurve.sumTwo_eq, GoldenCurve.prodTwo_eq, ← golden_unit_roots]
  push_cast
  constructor <;> intro h <;> linarith

theorem goldenWeight_eq_ϕ_sq : GoldenTree.goldenWeight = ϕ ^ 2 := by
  rw [GoldenTree.goldenWeight]
  exact (eq_inv_of_mul_eq_one_left (by rw [← mul_pow, ϕ_mul_φ, one_pow])).symm

theorem par_down (x : Ico) : (Ico.down x).par = GoldenTree.goldenWeight * x.par := by
  have h := Ico.par_up (Ico.down x)
  rw [Ico.up_down] at h
  have hφ : (φ ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 Real.goldenRatio_ne_zero
  rw [GoldenTree.goldenWeight, h, ← mul_assoc, inv_mul_cancel₀ hφ, one_mul]

theorem perp_down (x : Ico) : (Ico.down x).perp = GoldenTree.goldenWeight⁻¹ * x.perp := by
  have h := Ico.perp_up (Ico.down x)
  rw [Ico.up_down] at h
  have hψ : (φ ^ 2 * ψ ^ 2 : ℝ) = 1 := by rw [← mul_pow, Real.goldenRatio_mul_goldenConj]; norm_num
  rw [GoldenTree.goldenWeight, inv_inv, h, ← mul_assoc, hψ, one_mul]

theorem par_down_iter (n : ℕ) (x : Ico) : (Ico.down^[n] x).par = GoldenTree.goldenWeight ^ n * x.par := by
  induction n generalizing x with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', par_down, ih]; ring

theorem shell_goldenWeight :
    (∀ r ∈ small, ∃ s ∈ big, Ico.par (image r) = GoldenTree.goldenWeight * Ico.par (image s)) ∧
      ∀ r ∈ small, ∀ s ∈ big, Ico.par (image r) / Ico.par (image s) = GoldenTree.goldenWeight := by
  refine ⟨fun r hr => ?_, fun r hr s hs => ?_⟩
  · obtain ⟨s, hs, e⟩ := small_eq_down_big.1 r hr
    exact ⟨s, hs, by rw [icoList_inj e, par_down]⟩
  · rw [par_small r hr, par_big s hs, goldenWeight_eq_ϕ_sq]
    ring

theorem tree_three_term (n : ℕ) :
    GoldenTree.goldenWeight ^ (n + 2) + GoldenTree.goldenWeight ^ n = 3 * GoldenTree.goldenWeight ^ (n + 1) := by
  have h := GoldenTree.golden_trace
  have hu : GoldenTree.goldenWeight ≠ 0 := by
    rw [GoldenTree.goldenWeight]; exact inv_ne_zero (pow_ne_zero 2 Real.goldenRatio_ne_zero)
  have h2 : GoldenTree.goldenWeight ^ 2 + 1 = 3 * GoldenTree.goldenWeight := by
    field_simp at h; linear_combination h
  calc GoldenTree.goldenWeight ^ (n + 2) + GoldenTree.goldenWeight ^ n
      = GoldenTree.goldenWeight ^ n * (GoldenTree.goldenWeight ^ 2 + 1) := by ring
    _ = 3 * GoldenTree.goldenWeight ^ (n + 1) := by rw [h2]; ring

end YangMills.H4Fold

#print axioms YangMills.H4Fold.shell_goldenWeight
#print axioms YangMills.H4Fold.down_golden
#print axioms YangMills.H4Fold.hecke167_golden
#print axioms YangMills.H4Fold.frobenius167_golden
#print axioms YangMills.H4Fold.tree_three_term
