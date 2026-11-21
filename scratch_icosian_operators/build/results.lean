/-! ## The operators over `ℂ` -/

/-- **The sum over the 120 units of the matrices of the `n`-th symmetric power.** -/
noncomputable def unitSum (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := (units.map (rep n)).sum

/-- The spin-6 matrix `P12`, over `ℂ`. -/
noncomputable def P : Matrix (Fin (12 + 1)) (Fin (12 + 1)) ℂ := toMat 12 P12

/-- The sum over the representatives at spin 6. -/
noncomputable def hecke (reps : List Ico) : Matrix (Fin (12 + 1)) (Fin (12 + 1)) ℂ := (reps.map (rep 12)).sum

/-- **Odd degree**: the units are closed under `u ↦ −u`, which acts by `−1`. -/
theorem unitSum_odd {n : ℕ} (hn : Odd n) : unitSum n = 0 := sum_odd_zero units units_nodup.2 units_neg n hn

theorem unitSum_of_opSum {n : ℕ} (h : opSum n units = mzero n) : unitSum n = 0 := by
  rw [unitSum, ← (toMat_opSum n units).2, h, toMat_mzero]

theorem unitSum_eight : unitSum 8 = 0 := by
  rw [unitSum, sum_chunks (rep 8) 60 2 units (by simp [units_length])]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, zero_mul, one_mul, List.drop_zero]
  rw [← (toMat_opSum 8 _).2, ← (toMat_opSum 8 _).2, chunk_eight_0, chunk_eight_1, toMat_mzero, add_zero]

theorem unitSum_ten : unitSum 10 = 0 := by
  rw [unitSum, sum_chunks (rep 10) 30 4 units (by simp [units_length])]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, zero_mul, one_mul, Nat.reduceMul,
    List.drop_zero]
  rw [← (toMat_opSum 10 _).2, ← (toMat_opSum 10 _).2, ← (toMat_opSum 10 _).2, ← (toMat_opSum 10 _).2,
    chunk_ten_0, chunk_ten_1, chunk_ten_2, chunk_ten_3]
  have h := toMat_foldr_madd 10 _ chunks_ten_length
  rw [chunks_ten, toMat_mzero] at h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
  rw [h]; abel

/-- **Up to spin `11/2` the average over the units is the zero operator.** -/
theorem unitSum_zero : ∀ n ∈ [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], unitSum n = 0 := by
  intro n hn
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact unitSum_odd ⟨0, rfl⟩
  · exact unitSum_of_opSum chunk_two
  · exact unitSum_odd ⟨1, rfl⟩
  · exact unitSum_of_opSum chunk_four
  · exact unitSum_odd ⟨2, rfl⟩
  · exact unitSum_of_opSum chunk_six
  · exact unitSum_odd ⟨3, rfl⟩
  · exact unitSum_eight
  · exact unitSum_odd ⟨4, rfl⟩
  · exact unitSum_ten
  · exact unitSum_odd ⟨5, rfl⟩

/-- **Spin 6: the average over the units is `P`.** -/
theorem unitSum_twelve : unitSum 12 = P := by
  rw [unitSum, sum_chunks (rep 12) 20 6 units (by simp [units_length])]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, zero_mul, one_mul, Nat.reduceMul,
    List.drop_zero]
  rw [← (toMat_opSum 12 _).2, ← (toMat_opSum 12 _).2, ← (toMat_opSum 12 _).2, ← (toMat_opSum 12 _).2,
    ← (toMat_opSum 12 _).2, ← (toMat_opSum 12 _).2, chunk_twelve_0, chunk_twelve_1, chunk_twelve_2,
    chunk_twelve_3, chunk_twelve_4, chunk_twelve_5]
  have h := toMat_foldr_madd 12 _ chunks_twelve_length
  rw [chunks_twelve] at h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
  rw [P, h]; abel

/-- **`P² = 2¹²·120·P`.** -/
theorem P_sq : P * P = ((2 : ℂ) ^ 12 * 120) • P := by
  have h := congrArg (toMat 12) units_projection
  rw [toMat_mmul 12 _ _ P12_length P12_length, toMat_mscale, toC_ofInt] at h
  rw [P, h]; norm_num

/-- **`tr P = 2¹²·120`**: `P / (2¹²·120)` is a projection of rank one. -/
theorem P_trace : P.trace = 2 ^ 12 * 120 := by
  rw [P, ← toC_mtrace, units_rank_one, toC_ofInt]; norm_num

theorem P_hecke {reps : List Ico} {t : Zφi}
    (h : mmul 12 P12 (opSum 12 reps) = mscale (Zφi.mul (Zφi.ofInt (2 ^ 12)) t) P12) :
    P * hecke reps = ((2 : ℂ) ^ 12 * toC t) • P := by
  have e := congrArg (toMat 12) h
  rw [toMat_mmul 12 _ _ P12_length (toMat_opSum 12 reps).1, toMat_mscale, toC_mul, toC_ofInt,
    (toMat_opSum 12 reps).2] at e
  rw [P, hecke, e]; norm_num

/-- **The Hecke operator at `π = 2` acts on the fixed line by `2¹²·(−100)`.** -/
theorem P_hecke_two : P * hecke repsTwo = ((2 : ℂ) ^ 12 * toC tTwo) • P := P_hecke hecke_two

/-- At `π = φ√5`, by `2¹²·(−450 − 720φ)`. -/
theorem P_hecke_sqrt5 : P * hecke repsSqrt5 = ((2 : ℂ) ^ 12 * toC tSqrt5) • P := P_hecke hecke_sqrt5

/-- At `π = 3 + φ`, by `2¹²·(11916 + 19152φ)`. -/
theorem P_hecke_eleven : P * hecke repsEleven = ((2 : ℂ) ^ 12 * toC tEleven) • P := P_hecke hecke_eleven

theorem halfSteps_sum_zero_of {reps : List Ico}
    (heven : ∀ u ∈ units, ∀ a ∈ reps, Ico.mul u a = Ico.gsmul 2 0 (halfIco (Ico.mul u a))) {n : ℕ}
    (hn : unitSum n = 0) : ((cosetList units reps).map (rep n)).sum = 0 := by
  have h := cosetSum units reps heven n
  rw [show (units.map (rep n)).sum = unitSum n from rfl, hn, zero_mul] at h
  exact (smul_eq_zero.1 h).resolve_left (pow_ne_zero _ two_ne_zero)

/-- **The half-step averages are the zero operator up to spin `11/2`**, for the three norms. -/
theorem halfSteps_sum_zero : ∀ n ∈ [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
    (halfStepsTwo.map (rep n)).sum = 0 ∧ (halfStepsSqrt5.map (rep n)).sum = 0 ∧
      (halfStepsEleven.map (rep n)).sum = 0 := fun n hn =>
  ⟨halfSteps_sum_zero_of even_two (unitSum_zero n hn), halfSteps_sum_zero_of even_sqrt5 (unitSum_zero n hn),
    halfSteps_sum_zero_of even_eleven (unitSum_zero n hn)⟩

theorem halfSteps_sum_twelve_of {reps : List Ico} {t : Zφi}
    (heven : ∀ u ∈ units, ∀ a ∈ reps, Ico.mul u a = Ico.gsmul 2 0 (halfIco (Ico.mul u a)))
    (h : P * hecke reps = ((2 : ℂ) ^ 12 * toC t) • P) : ((cosetList units reps).map (rep 12)).sum = toC t • P := by
  have e := cosetSum units reps heven 12
  rw [show (units.map (rep 12)).sum = unitSum 12 from rfl, unitSum_twelve,
    show (reps.map (rep 12)).sum = hecke reps from rfl, h, mul_smul] at e
  exact smul_right_injective _ (pow_ne_zero 12 two_ne_zero) e

/-- **At spin 6 the half-step average of norm `π` is `t_π · P`**: the Hecke eigenvalue, on all the half-steps. -/
theorem halfSteps_sum_twelve :
    (halfStepsTwo.map (rep 12)).sum = toC tTwo • P ∧ (halfStepsSqrt5.map (rep 12)).sum = toC tSqrt5 • P ∧
      (halfStepsEleven.map (rep 12)).sum = toC tEleven • P :=
  ⟨halfSteps_sum_twelve_of even_two P_hecke_two, halfSteps_sum_twelve_of even_sqrt5 P_hecke_sqrt5,
    halfSteps_sum_twelve_of even_eleven P_hecke_eleven⟩
