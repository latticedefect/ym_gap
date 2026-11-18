import YMGap.TriangleHodge

/-! Draft (2026-11-18): the converse of the star door: the index gives an isometry into a large star. -/

open Finset Matrix

noncomputable section

namespace YangMills.TriangleHodge

open YangMills.TraceConcentration YangMills.TimeDefectRoute YangMills.HodgeIndex
open RH.Plans.E8Hodge YangMills.TriangleLattice

/-- The unit vector at the vertex `v` of the long arm (counted from its free end). -/
def eArm (v : ℕ) : Arms := (0, 0, fun k => if k = v then 1 else 0, 0)

theorem pathBil_zero_right (m : ℕ) (z : ℕ → ℝ) : pathBil m z 0 = 0 := by simp [pathBil]

theorem arm_zero (m : ℕ) : arm m (0 : ℕ → ℝ) 0 = 0 := by
  funext i
  simp [arm]

theorem arm_single {m v : ℕ} (hv : v < m) :
    arm m (fun k => if k = v then (1 : ℝ) else 0) 0 = fun k => if k = v then 1 else 0 := by
  funext i
  simp only [arm]
  split_ifs with h1 h2 <;> first | rfl | omega

theorem sum_single_left (M v : ℕ) (hv : v < M) (g : ℕ → ℝ) :
    ∑ i ∈ range M, (if i = v then (1 : ℝ) else 0) * g i = g v := by
  simp [ite_mul, Finset.sum_ite_eq', mem_range, hv]

theorem sum_single_succ (M v : ℕ) (hv : v < M) (g : ℕ → ℝ) :
    ∑ i ∈ range M, g i * (if i + 1 = v then (1 : ℝ) else 0) = if v = 0 then 0 else g (v - 1) := by
  rcases v with _ | w
  · simp
  · have hw : w < M := by omega
    simp [mul_ite, Finset.sum_ite_eq', mem_range, hw]

/-- The arm vertices pair as the Cartan matrix of a path. -/
theorem starBilN_eArm {m v w : ℕ} (hv : v < m - 1) (hw : w < m - 1) :
    starBilN m (eArm v) (eArm w) =
      2 * (if v = w then 1 else 0) - (if v + 1 = w then 1 else 0) - (if w + 1 = v then 1 else 0) := by
  rw [starBilN_apply, starFun]
  simp only [eArm, arm_zero, pathBil_zero_right, arm_single hv, arm_single hw, mul_zero, zero_add, add_zero]
  simp only [pathBil, Finset.sum_sub_distrib]
  have e1 : ∑ i ∈ range (m - 1), 2 * (if i = v then (1 : ℝ) else 0) * (if i = w then 1 else 0) =
      2 * (if v = w then 1 else 0) := by
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [sum_single_left _ _ hv]
  have e2 : ∑ i ∈ range (m - 1), (if i = v then (1 : ℝ) else 0) * (if i + 1 = w then 1 else 0) =
      if v + 1 = w then 1 else 0 := by
    rw [sum_single_left _ _ hv]
  have e3 : ∑ i ∈ range (m - 1), (if i = w then (1 : ℝ) else 0) * (if i + 1 = v then 1 else 0) =
      if w + 1 = v then 1 else 0 := by
    rw [sum_single_left _ _ hw]
  rw [e1, e2, e3]

theorem armMarks_val {m : ℕ} (hm : 0 < m) {i : ℕ} (hi : i ≤ m - 1) :
    arm (m - 1) (marks (m - 1) 1) 1 i = (i + 1 : ℝ) / m := by
  have hc : ((m - 1 : ℕ) : ℝ) + 1 = m := by rw [Nat.cast_sub hm]; simp
  have hm' : (m : ℝ) ≠ 0 := by positivity
  simp only [arm, marks]
  split_ifs with h
  · rw [hc, mul_one]
  · have : i = m - 1 := by omega
    subst this
    rw [Nat.cast_sub hm]
    field_simp
    ring

/-- **The marks are harmonic along the long arm**: they pair to zero with every vertex of it. -/
theorem starBilN_marks_eArm {m v : ℕ} (hm : 0 < m) (hv : v < m - 1) : starBilN m (marksN m) (eArm v) = 0 := by
  rw [starBilN_apply, starFun]
  simp only [eArm, marksN, arm_zero, pathBil_zero_right, arm_single hv, mul_zero, zero_add, add_zero]
  simp only [pathBil, Finset.sum_sub_distrib]
  have e1 : ∑ i ∈ range (m - 1), 2 * arm (m - 1) (marks (m - 1) 1) 1 i * (if i = v then (1 : ℝ) else 0) =
      2 * arm (m - 1) (marks (m - 1) 1) 1 v := by
    have := sum_single_left (m - 1) v hv (fun i => 2 * arm (m - 1) (marks (m - 1) 1) 1 i)
    rw [← this]
    exact sum_congr rfl fun i _ => by ring
  have e2 := sum_single_succ (m - 1) v hv (fun i => arm (m - 1) (marks (m - 1) 1) 1 i)
  have e3 : ∑ i ∈ range (m - 1), (if i = v then (1 : ℝ) else 0) * arm (m - 1) (marks (m - 1) 1) 1 (i + 1) =
      arm (m - 1) (marks (m - 1) 1) 1 (v + 1) := sum_single_left (m - 1) v hv _
  rw [e1, e2, e3, armMarks_val hm (by omega : v ≤ m - 1), armMarks_val hm (by omega : v + 1 ≤ m - 1)]
  have hm' : (m : ℝ) ≠ 0 := by positivity
  split_ifs with h0
  · subst h0; field_simp; ring
  · rw [armMarks_val hm (by omega : v - 1 ≤ m - 1), Nat.cast_sub (by omega : 1 ≤ v)]
    field_simp
    push_cast
    ring

section converse

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem mu_top (S : Spectrum ι) : mu S S.top = 1 := div_self S.top_pos.ne'

/-- **The converse: the index gives an isometry into a large star.** The top state goes to a multiple of the marks, the
other states to multiples of the vertices `0, 2, 4, …` of the long arm of the star of `(2, 3, 2N + 7)`, `N` the number of
states: the marks pair to zero with the arm, the even vertices with each other. -/
theorem starIsometry_of_hasIndex (S : Spectrum ι) {κ : ℝ} (hκ : κ < 1) (h : HasIndex S κ) :
    ∃ (m : ℕ) (H : Arms) (f : (ι → ℝ) →ₗ[ℝ] Arms), 6 < m ∧ starBilN m H H < 0 ∧
      (∀ u v, -starBilN m (f u) (f v) = shiftForm S κ u v) ∧ f (vac S) = H := by
  have hgap := (hasIndex_iff_gap S hκ).1 h
  let e := Fintype.equivFin ι
  let m := 2 * Fintype.card ι + 7
  have hm6 : 6 < m := by omega
  have hm0 : 0 < m := by omega
  let vI : ι → ℕ := fun i => 2 * (e i).val
  have hvI : ∀ i, vI i < m - 1 := fun i => by
    have := (e i).isLt
    simp only [vI, m]
    omega
  have hinj : ∀ i j, vI i = vI j → i = j := fun i j hij =>
    e.injective (Fin.ext (by simp only [vI] at hij; omega))
  have hadj : ∀ i j, vI i + 1 ≠ vI j := fun i j hij => by simp only [vI] at hij; omega
  have hexneg : LadderGap.excess m / Real.pi < 0 :=
    div_neg_of_neg_of_pos ((LadderGap.excess_neg_iff hm0).2 hm6) Real.pi_pos
  let t := Real.sqrt ((1 - κ) / (-(LadderGap.excess m / Real.pi)))
  have ht2 : t * t = (1 - κ) / (-(LadderGap.excess m / Real.pi)) :=
    Real.mul_self_sqrt (div_nonneg (by linarith) (by linarith))
  let s : ι → ℝ := fun i => Real.sqrt ((κ - mu S i) / 2)
  have hs2 : ∀ i, i ≠ S.top → s i * s i = (κ - mu S i) / 2 := fun i hi =>
    Real.mul_self_sqrt (div_nonneg (by linarith [hgap i hi]) (by norm_num))
  have hex0 : LadderGap.excess m / Real.pi ≠ 0 := hexneg.ne
  have htop : t * (t * (LadderGap.excess m / Real.pi)) = κ - 1 := by
    rw [← mul_assoc, ht2, div_mul_eq_mul_div, div_eq_iff (neg_ne_zero.mpr hex0)]
    ring
  let w : ι → Arms := fun i => if i = S.top then t • marksN m else s i • eArm (vI i)
  have hw : ∀ i j, starBilN m (w i) (w j) = if i = j then κ - mu S i else 0 := by
    intro i j
    by_cases hi : i = S.top <;> by_cases hj : j = S.top
    · subst hi
      subst hj
      simp only [w, if_true, map_smul, LinearMap.smul_apply, smul_eq_mul, starBilN_marks hm0, mu_top]
      exact htop
    · subst hi
      have hne : (S.top = j) = False := by simp [Ne.symm hj]
      simp only [w, if_true, if_neg hj, map_smul, LinearMap.smul_apply, smul_eq_mul,
        starBilN_marks_eArm hm0 (hvI j), mul_zero, hne, if_false]
    · subst hj
      have hne : (i = S.top) = False := by simp [hi]
      simp only [w, if_neg hi, if_true, map_smul, LinearMap.smul_apply, smul_eq_mul, hne, if_false]
      rw [starBilN_symm, starBilN_marks_eArm hm0 (hvI i), mul_zero, mul_zero]
    · simp only [w, if_neg hi, if_neg hj, map_smul, LinearMap.smul_apply, smul_eq_mul,
        starBilN_eArm (hvI i) (hvI j), if_neg (hadj i j), if_neg (hadj j i)]
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl, if_pos rfl, ← mul_assoc, hs2 i hi]
        ring
      · rw [if_neg (fun h => hij (hinj i j h)), if_neg hij]
        ring
  let f : (ι → ℝ) →ₗ[ℝ] Arms :=
    { toFun := fun u => ∑ i, u i • w i
      map_add' := fun u u' => by simp only [Pi.add_apply, add_smul, sum_add_distrib]
      map_smul' := fun c u => by simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  refine ⟨m, t • marksN m, f, hm6, ?_, ?_, ?_⟩
  · simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, starBilN_marks hm0]
    rw [htop]
    linarith
  · intro u v
    show -starBilN m (∑ i, u i • w i) (∑ j, v j • w j) = shiftForm S κ u v
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hw, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp only [shiftForm, ← Finset.sum_neg_distrib]
    exact sum_congr rfl fun i _ => by ring
  · show ∑ i, vac S i • w i = t • marksN m
    simp only [vac, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true, w]

/-- **The star door is the index**: an isometry into a hyperbolic star, the top state on a class of negative square,
exists exactly when the transfer form has its Hodge index. -/
theorem hasIndex_iff_starIsometry (S : Spectrum ι) {κ : ℝ} (hκ : κ < 1) :
    HasIndex S κ ↔ ∃ (m : ℕ) (H : Arms) (f : (ι → ℝ) →ₗ[ℝ] Arms), 6 < m ∧ starBilN m H H < 0 ∧
      (∀ u v, -starBilN m (f u) (f v) = shiftForm S κ u v) ∧ f (vac S) = H :=
  ⟨starIsometry_of_hasIndex S hκ, fun ⟨_, H, f, hm, hH, hf, hv⟩ => hasIndex_of_starN S hκ hm f H hH hf hv⟩

end converse

end YangMills.TriangleHodge

namespace YangMills

open YM YM.Spec
open MeasureTheory Filter
open YangMills.SliceGaussLaw YangMills.TraceConcentration
open BlockRoute TimeDefectRoute BlockPeriod ChessRoute HodgeIndex
open scoped Topology
open TriangleHodge

theorem sliceStarIsometry_iff_sliceHodge {G : YM.Gauge} {β : ℝ} {n : YM.Lattice.Side} {r : ℝ} (hr : r < 1) :
    SliceStarIsometry G β n r ↔ SliceHodge G β n r :=
  ⟨sliceHodge_of_sliceStarIsometry hr, fun h d S hS =>
    (h d S hS).mono fun j hj => starIsometry_of_hasIndex (S j) hr hj⟩

theorem familyStarIsometry_iff_familyHodge : FamilyStarIsometry ↔ FamilyHodge := by
  have hlt : ∀ {G : YM.Gauge} (C : YM.Family G) (Δ : ℝ), 0 < Δ → ∀ N : ℕ,
      Real.exp (-(Δ * C.S.a N)) < 1 := fun C Δ hΔ N =>
    Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hΔ (C.S.a_pos N)))
  refine ⟨familyHodge_of_familyStarIsometry, fun h g hg C hm o S F => ?_⟩
  obtain ⟨Δ, hΔ, hev⟩ := h g hg C hm o S F
  exact ⟨Δ, hΔ, hev.mono fun x hx => (sliceStarIsometry_iff_sliceHodge (hlt C Δ hΔ x.1)).mpr hx⟩

end YangMills
