import YMGap.TraceConcentration

set_option autoImplicit false

noncomputable section

open YangMills.TraceConcentration Finset

namespace YangMills.LevelCountTest

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Spectrum ι)

/-- The excited levels above `e^{−t}` times the top. -/
def count (t : ℝ) : ℕ := ((univ.erase S.top).filter fun i => Real.exp (-t) * S.lam S.top < S.lam i).card

/-- The excited weight at the period `n`. -/
def excited (n : ℕ) : ℝ := ∑ i ∈ univ.erase S.top, (S.lam i / S.lam S.top) ^ n

theorem excited_le_of_count {t₀ δ A b : ℝ} (hδ : 0 < δ)
    (hgap : ∀ i, i ≠ S.top → S.lam i ≤ Real.exp (-t₀) * S.lam S.top)
    (hcount : ∀ k : ℕ, (count S (t₀ + ((k : ℝ) + 1) * δ) : ℝ) ≤ A * Real.exp (b * (((k : ℝ) + 1) * δ)))
    {n : ℕ} (hn : 0 < n) (hnb : b < n) :
    excited S n ≤ A * Real.exp (b * δ) * Real.exp (-(n * t₀)) / (1 - Real.exp (-((n - b) * δ))) := by
  classical
  set L := S.lam S.top with hLdef
  have hL : 0 < L := S.top_pos
  have hx0 : ∀ i, 0 ≤ S.lam i / L := fun i => div_nonneg (S.nonneg i) hL.le
  have hxg : ∀ i, i ≠ S.top → S.lam i / L ≤ Real.exp (-t₀) := fun i hi => (div_le_iff₀ hL).mpr (hgap i hi)
  have hA : 0 ≤ A := by
    have h := hcount 0
    have h0 : (0 : ℝ) ≤ (count S (t₀ + ((0 : ℕ) + 1) * δ) : ℝ) := Nat.cast_nonneg _
    have hpos := Real.exp_pos (b * (((0 : ℕ) : ℝ) + 1) * δ)
    by_contra hneg
    push Not at hneg
    have : A * Real.exp (b * ((((0 : ℕ) : ℝ) + 1) * δ)) < 0 := mul_neg_of_neg_of_pos hneg (Real.exp_pos _)
    push_cast at h this
    linarith
  set E := univ.erase S.top with hE
  set Ep := E.filter fun i => 0 < S.lam i / L with hEp
  set kf : ι → ℕ := fun i => ⌊(-Real.log (S.lam i / L) - t₀) / δ⌋₊ with hkf
  set w : ℕ → ℝ := fun k => Real.exp (-(n * (t₀ + k * δ))) with hw
  set q : ℝ := Real.exp (-((n - b) * δ)) with hq
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [sub_pos.mpr hnb])
  -- the levels at zero do not count
  have hsplit : excited S n = ∑ i ∈ Ep, (S.lam i / L) ^ n := by
    unfold excited
    rw [← Finset.sum_filter_add_sum_filter_not E (fun i => 0 < S.lam i / L)]
    have h0 : ∑ i ∈ E.filter (fun i => ¬ 0 < S.lam i / L), (S.lam i / L) ^ n = 0 :=
      Finset.sum_eq_zero fun i hi => by
        have h := (Finset.mem_filter.mp hi).2
        have hz : S.lam i / L = 0 := le_antisymm (not_lt.mp h) (hx0 i)
        rw [hz, zero_pow hn.ne']
    rw [h0, add_zero]
  -- each level lies in its layer
  have hlayer : ∀ i ∈ Ep, t₀ + kf i * δ ≤ -Real.log (S.lam i / L) ∧
      -Real.log (S.lam i / L) < t₀ + ((kf i : ℝ) + 1) * δ := by
    intro i hi
    have hi' := Finset.mem_filter.mp hi
    have hpos : 0 < S.lam i / L := hi'.2
    have hne : i ≠ S.top := Finset.ne_of_mem_erase hi'.1
    have hlog : Real.log (S.lam i / L) ≤ -t₀ := by
      have := Real.log_le_log hpos (hxg i hne)
      rwa [Real.log_exp] at this
    have harg : 0 ≤ (-Real.log (S.lam i / L) - t₀) / δ := div_nonneg (by linarith) hδ.le
    have h1 := Nat.floor_le harg
    have h2 := Nat.lt_floor_add_one ((-Real.log (S.lam i / L) - t₀) / δ)
    refine ⟨?_, ?_⟩
    · have := (le_div_iff₀ hδ).mp h1
      simp only [hkf]; linarith
    · have := (div_lt_iff₀ hδ).mp h2
      simp only [hkf]; linarith
  have hterm : ∀ i ∈ Ep, (S.lam i / L) ^ n ≤ w (kf i) := by
    intro i hi
    have hpos : 0 < S.lam i / L := (Finset.mem_filter.mp hi).2
    have hle : S.lam i / L ≤ Real.exp (-(t₀ + kf i * δ)) := by
      rw [← Real.exp_log hpos]
      exact Real.exp_le_exp.mpr (by linarith [(hlayer i hi).1])
    have := pow_le_pow_left₀ (hx0 i) hle n
    rwa [← Real.exp_nat_mul, show (n : ℝ) * -(t₀ + kf i * δ) = -(n * (t₀ + kf i * δ)) by ring] at this
  have hfib : ∀ k, ((Ep.filter fun i => kf i = k).card : ℝ) ≤ (count S (t₀ + ((k : ℝ) + 1) * δ) : ℝ) := by
    intro k
    refine Nat.cast_le.mpr (Finset.card_le_card fun i hi => ?_)
    have hi' := Finset.mem_filter.mp hi
    have hiE := (Finset.mem_filter.mp hi'.1).1
    have hpos : 0 < S.lam i / L := (Finset.mem_filter.mp hi'.1).2
    refine Finset.mem_filter.mpr ⟨hiE, ?_⟩
    have h2 := (hlayer i hi'.1).2
    rw [hi'.2] at h2
    have h3 : Real.exp (-(t₀ + ((k : ℝ) + 1) * δ)) < S.lam i / L := by
      rw [← Real.exp_log hpos]
      exact Real.exp_lt_exp.mpr (by linarith)
    exact (lt_div_iff₀ hL).mp h3
  have hw0 : ∀ k, 0 ≤ w k := fun k => (Real.exp_pos _).le
  have hwq : ∀ k : ℕ, A * Real.exp (b * (((k : ℝ) + 1) * δ)) * w k =
      A * Real.exp (b * δ) * Real.exp (-(n * t₀)) * q ^ k := by
    intro k
    simp only [hw, hq]
    rw [← Real.exp_nat_mul, mul_assoc A, mul_assoc A, mul_assoc A, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 2
    ring
  set K := Ep.image kf with hK
  have hsub : K ⊆ range (K.sup id).succ := Finset.subset_range_sup_succ K
  calc excited S n = ∑ i ∈ Ep, (S.lam i / L) ^ n := hsplit
    _ ≤ ∑ i ∈ Ep, w (kf i) := Finset.sum_le_sum hterm
    _ = ∑ k ∈ K, ∑ i ∈ Ep.filter (fun i => kf i = k), w k := by
        rw [Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem kf hi)]
    _ = ∑ k ∈ K, ((Ep.filter fun i => kf i = k).card : ℝ) * w k := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ k ∈ K, A * Real.exp (b * (((k : ℝ) + 1) * δ)) * w k :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ((hfib k).trans (hcount k)) (hw0 k)
    _ ≤ ∑ k ∈ range (K.sup id).succ, A * Real.exp (b * (((k : ℝ) + 1) * δ)) * w k :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ =>
          mul_nonneg (mul_nonneg hA (Real.exp_pos _).le) (hw0 k)
    _ = A * Real.exp (b * δ) * Real.exp (-(n * t₀)) * ∑ k ∈ range (K.sup id).succ, q ^ k := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => hwq k
    _ ≤ A * Real.exp (b * δ) * Real.exp (-(n * t₀)) * (1 / (1 - q)) := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (mul_nonneg hA (Real.exp_pos _).le) (Real.exp_pos _).le)
        have := geom_sum_Ico_le_of_lt_one (m := 0) (n := (K.sup id).succ) hq0 hq1
        rw [Finset.range_eq_Ico]
        simpa using this
    _ = A * Real.exp (b * δ) * Real.exp (-(n * t₀)) / (1 - q) := by ring

end YangMills.LevelCountTest
