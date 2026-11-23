import YMGap.E8SquaresKernel3

/-!
# Seven squares on every diagonal of `E₈` (2026-11-23)

Tom, 2026-11-23: "don't we want to prove that?" (the 12 common neighbours of every orthogonal pair of roots, checked
numerically in `scratch_glueball/rungs.out`).

## What is here

* `nbr r`, `cn r s` (in `E8SquaresKernel1`): the neighbours of a root (inner product 1; doubled 4) and the common neighbours of two.
* `pairOK r s`: 12 common neighbours, closed under `t ↦ r + s − t`, each partner orthogonal to `t`. `rootOK r`:
  `pairOK r s` for each of the 126 roots `s ⊥ r`.
* `rootOK_0`, …, `rootOK_239` (`E8SquaresKernel1`–`3`, 80 roots each): one theorem per root, by the kernel
  (`decide +kernel`), about three seconds each. One declaration for all 30240 ordered pairs exceeds the kernel's
  memory, and one module of all 240 peaked at 26 GB, so they are split. **`e8_rootOK`**: every root.
* **`e8_square_starts`**: for an orthogonal pair `r, s` of roots and a root `r'`, there is a root `s' ⊥ r'` with
  `r' + s' = r + s` exactly when `r' = r`, `r' = s` or `r'` is a common neighbour. The forward direction is the gap
  (`LatticePlaquettes.e8_gap'`: distinct roots have inner product at most 1); the reverse pairs `t` with `r + s − t`.
* **`e8_cn_card`**: 12 common neighbours. So the squares on every diagonal start at `2 + 12 = 14` roots: seven
  squares on every diagonal, the seven imaginary units of the octonions. With `LatticePlaquettes.e8_squares`
  (15120 squares at a vertex), the diagonals are `15120 / 7 = 2160 = 240 σ₃(2)`.
-/

set_option autoImplicit false

namespace YangMills.LatticePlaquettes

/-- **Every root**: its 126 orthogonal partners each leave 12 common neighbours, paired by `t ↦ r + s − t`. -/
theorem e8_rootOK {r : List ℤ} (hr : r ∈ E8) : rootOK r = true := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
  have e : E8.getD i [] = E8[i] := List.getD_eq_getElem _ _ hi
  rw [← e]
  have hl : i < 240 := by rw [e8_card] at hi; exact hi
  interval_cases i <;> simp only [rootOK_0, rootOK_1, rootOK_2, rootOK_3, rootOK_4, rootOK_5, rootOK_6, rootOK_7, rootOK_8, rootOK_9, rootOK_10, rootOK_11, rootOK_12, rootOK_13, rootOK_14, rootOK_15, rootOK_16, rootOK_17, rootOK_18, rootOK_19, rootOK_20, rootOK_21, rootOK_22, rootOK_23, rootOK_24, rootOK_25, rootOK_26, rootOK_27, rootOK_28, rootOK_29, rootOK_30, rootOK_31, rootOK_32, rootOK_33, rootOK_34, rootOK_35, rootOK_36, rootOK_37, rootOK_38, rootOK_39, rootOK_40, rootOK_41, rootOK_42, rootOK_43, rootOK_44, rootOK_45, rootOK_46, rootOK_47, rootOK_48, rootOK_49, rootOK_50, rootOK_51, rootOK_52, rootOK_53, rootOK_54, rootOK_55, rootOK_56, rootOK_57, rootOK_58, rootOK_59, rootOK_60, rootOK_61, rootOK_62, rootOK_63, rootOK_64, rootOK_65, rootOK_66, rootOK_67, rootOK_68, rootOK_69, rootOK_70, rootOK_71, rootOK_72, rootOK_73, rootOK_74, rootOK_75, rootOK_76, rootOK_77, rootOK_78, rootOK_79, rootOK_80, rootOK_81, rootOK_82, rootOK_83, rootOK_84, rootOK_85, rootOK_86, rootOK_87, rootOK_88, rootOK_89, rootOK_90, rootOK_91, rootOK_92, rootOK_93, rootOK_94, rootOK_95, rootOK_96, rootOK_97, rootOK_98, rootOK_99, rootOK_100, rootOK_101, rootOK_102, rootOK_103, rootOK_104, rootOK_105, rootOK_106, rootOK_107, rootOK_108, rootOK_109, rootOK_110, rootOK_111, rootOK_112, rootOK_113, rootOK_114, rootOK_115, rootOK_116, rootOK_117, rootOK_118, rootOK_119, rootOK_120, rootOK_121, rootOK_122, rootOK_123, rootOK_124, rootOK_125, rootOK_126, rootOK_127, rootOK_128, rootOK_129, rootOK_130, rootOK_131, rootOK_132, rootOK_133, rootOK_134, rootOK_135, rootOK_136, rootOK_137, rootOK_138, rootOK_139, rootOK_140, rootOK_141, rootOK_142, rootOK_143, rootOK_144, rootOK_145, rootOK_146, rootOK_147, rootOK_148, rootOK_149, rootOK_150, rootOK_151, rootOK_152, rootOK_153, rootOK_154, rootOK_155, rootOK_156, rootOK_157, rootOK_158, rootOK_159, rootOK_160, rootOK_161, rootOK_162, rootOK_163, rootOK_164, rootOK_165, rootOK_166, rootOK_167, rootOK_168, rootOK_169, rootOK_170, rootOK_171, rootOK_172, rootOK_173, rootOK_174, rootOK_175, rootOK_176, rootOK_177, rootOK_178, rootOK_179, rootOK_180, rootOK_181, rootOK_182, rootOK_183, rootOK_184, rootOK_185, rootOK_186, rootOK_187, rootOK_188, rootOK_189, rootOK_190, rootOK_191, rootOK_192, rootOK_193, rootOK_194, rootOK_195, rootOK_196, rootOK_197, rootOK_198, rootOK_199, rootOK_200, rootOK_201, rootOK_202, rootOK_203, rootOK_204, rootOK_205, rootOK_206, rootOK_207, rootOK_208, rootOK_209, rootOK_210, rootOK_211, rootOK_212, rootOK_213, rootOK_214, rootOK_215, rootOK_216, rootOK_217, rootOK_218, rootOK_219, rootOK_220, rootOK_221, rootOK_222, rootOK_223, rootOK_224, rootOK_225, rootOK_226, rootOK_227, rootOK_228, rootOK_229, rootOK_230, rootOK_231, rootOK_232, rootOK_233, rootOK_234, rootOK_235, rootOK_236, rootOK_237, rootOK_238, rootOK_239]

lemma e8_pair {r s : List ℤ} (hr : r ∈ E8) (hs : s ∈ E8) (h0 : dt r s = 0) : pairOK r s = true := by
  have h1 := e8_rootOK hr
  unfold rootOK at h1
  exact List.all_eq_true.mp h1 s (List.mem_filter.mpr ⟨hs, by simpa using h0⟩)

lemma cn_sub {r s t : List ℤ} (ht : t ∈ cn r s) : t ∈ E8 ∧ dt t r = 4 ∧ dt t s = 4 := by
  unfold cn nbr at ht
  simp only [List.mem_filter, beq_iff_eq] at ht
  exact ⟨ht.1.1, ht.1.2, ht.2⟩

/-- **The squares on the diagonal of a square of `E₈` start at its two edges or at a common neighbour, and at every
one of them**: for an orthogonal pair `r, s` of roots and a root `r'`, there is a root `s' ⊥ r'` with
`r' + s' = r + s` exactly when `r' = r`, `r' = s` or `r'` is one of the 12 common neighbours. -/
theorem e8_square_starts {r s r' : List ℤ} (hr : r ∈ E8) (hs : s ∈ E8) (h0 : dt r s = 0) (hr' : r' ∈ E8) :
    (∃ s' ∈ E8, dt r' s' = 0 ∧ addv r' s' = addv r s) ↔ (r' = r ∨ r' = s ∨ r' ∈ cn r s) := by
  constructor
  · rintro ⟨s', hs', h1, heq⟩
    have key : dt r' r + dt r' s = 8 := by
      have e1 : dt r' (addv r' s') = dt r' r' + dt r' s' :=
        dt_addv r' r' s' (by rw [e8_len hr', e8_len hs'])
      have e2 : dt r' (addv r s) = dt r' r + dt r' s := dt_addv r' r s (by rw [e8_len hr, e8_len hs])
      rw [heq, e8_norm hr', h1] at e1
      linarith
    by_cases a : r' = r
    · exact Or.inl a
    · by_cases b : r' = s
      · exact Or.inr (Or.inl b)
      · have h3 := e8_gap' hr' hr a
        have h4 := e8_gap' hr' hs b
        right; right
        unfold cn nbr
        simp only [List.mem_filter, beq_iff_eq]
        exact ⟨⟨hr', by linarith⟩, by linarith⟩
  · rintro (a | b | c)
    · exact ⟨s, hs, by rw [a]; exact h0, by rw [a]⟩
    · exact ⟨r, hr, by rw [b, dt_comm]; exact h0, by rw [b, addv_comm]⟩
    · have hp := e8_pair hr hs h0
      unfold pairOK at hp
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hp
      have ht := hp.2 r' c
      simp only [List.contains_iff_mem] at ht
      refine ⟨subv (addv r s) r', (cn_sub ht.1).1, ht.2, ?_⟩
      apply addv_subv
      rw [length_addv r s (by rw [e8_len hr, e8_len hs]), e8_len hr', e8_len hr]

/-- **Seven squares on every diagonal**: the 12 common neighbours of an orthogonal pair, with the pair itself, are
the 14 starts of the squares on its diagonal. -/
theorem e8_cn_card {r s : List ℤ} (hr : r ∈ E8) (hs : s ∈ E8) (h0 : dt r s = 0) : (cn r s).length = 12 := by
  have hp := e8_pair hr hs h0
  unfold pairOK at hp
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  exact hp.1

end YangMills.LatticePlaquettes
