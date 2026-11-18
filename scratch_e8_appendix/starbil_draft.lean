import YMGap.TriangleHodge

/-! Draft (2026-11-18): the bilinear form of the star of `(2, 3, n)` for every `n`, and its Hodge index. -/

open Finset Matrix

noncomputable section

namespace YangMills.TriangleHodge

open YangMills.TraceConcentration YangMills.TimeDefectRoute YangMills.HodgeIndex
open RH.Plans.E8Hodge YangMills.TriangleLattice

/-- A point of a star: the three arms (each read from its free end) and the centre. -/
abbrev Arms := (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) × ℝ

/-- The bilinear form of a path joined at its end to `z m`. -/
def pathBil (m : ℕ) (z w : ℕ → ℝ) : ℝ := ∑ i ∈ range m, (2 * z i * w i - z i * w (i + 1) - w i * z (i + 1))

theorem pathBil_self (m : ℕ) (z : ℕ → ℝ) : pathBil m z z = pathForm m z := by
  simp only [pathBil, pathForm]
  exact sum_congr rfl fun i _ => by ring

theorem pathBil_symm (m : ℕ) (z w : ℕ → ℝ) : pathBil m z w = pathBil m w z := by
  simp only [pathBil]
  exact sum_congr rfl fun i _ => by ring

theorem pathBil_add_left (m : ℕ) (z z' w : ℕ → ℝ) : pathBil m (z + z') w = pathBil m z w + pathBil m z' w := by
  simp only [pathBil, Pi.add_apply, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem pathBil_smul_left (m : ℕ) (t : ℝ) (z w : ℕ → ℝ) : pathBil m (t • z) w = t * pathBil m z w := by
  simp only [pathBil, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun i _ => by ring

theorem arm_add (m : ℕ) (z z' : ℕ → ℝ) (c c' : ℝ) : arm m (z + z') (c + c') = arm m z c + arm m z' c' := by
  funext i
  simp only [arm, Pi.add_apply]
  split_ifs <;> rfl

theorem arm_smul (m : ℕ) (t : ℝ) (z : ℕ → ℝ) (c : ℝ) : arm m (t • z) (t * c) = t • arm m z c := by
  funext i
  simp only [arm, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> rfl

/-- The bilinear form of the star of `(2, 3, n)` on `Arms`. -/
def starFun (n : ℕ) (x y : Arms) : ℝ :=
  2 * x.2.2.2 * y.2.2.2 + pathBil (2 - 1) (arm (2 - 1) x.1 x.2.2.2) (arm (2 - 1) y.1 y.2.2.2) +
    pathBil (3 - 1) (arm (3 - 1) x.2.1 x.2.2.2) (arm (3 - 1) y.2.1 y.2.2.2) +
    pathBil (n - 1) (arm (n - 1) x.2.2.1 x.2.2.2) (arm (n - 1) y.2.2.1 y.2.2.2)

theorem starFun_symm (n : ℕ) (x y : Arms) : starFun n x y = starFun n y x := by
  simp only [starFun, pathBil_symm (2 - 1) (arm _ x.1 _), pathBil_symm (3 - 1) (arm _ x.2.1 _),
    pathBil_symm (n - 1) (arm _ x.2.2.1 _)]
  ring

theorem starFun_add_left (n : ℕ) (x x' y : Arms) : starFun n (x + x') y = starFun n x y + starFun n x' y := by
  simp only [starFun, Prod.fst_add, Prod.snd_add, arm_add, pathBil_add_left]
  ring

theorem starFun_smul_left (n : ℕ) (t : ℝ) (x y : Arms) : starFun n (t • x) y = t * starFun n x y := by
  simp only [starFun, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, arm_smul, pathBil_smul_left]
  ring

theorem starFun_add_right (n : ℕ) (x y y' : Arms) : starFun n x (y + y') = starFun n x y + starFun n x y' := by
  rw [starFun_symm, starFun_add_left, starFun_symm n y, starFun_symm n y']

theorem starFun_smul_right (n : ℕ) (t : ℝ) (x y : Arms) : starFun n x (t • y) = t * starFun n x y := by
  rw [starFun_symm, starFun_smul_left, starFun_symm n y]

def starBilN (n : ℕ) : LinearMap.BilinForm ℝ Arms :=
  LinearMap.mk₂ ℝ (starFun n) (starFun_add_left n) (fun t x y => by rw [starFun_smul_left, smul_eq_mul])
    (starFun_add_right n) (fun t x y => by rw [starFun_smul_right, smul_eq_mul])

theorem starBilN_apply (n : ℕ) (x y : Arms) : starBilN n x y = starFun n x y := rfl

theorem starBilN_self (n : ℕ) (x : Arms) : starBilN n x x = starForm 2 3 n x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  rw [starBilN_apply, starFun, starForm, pathBil_self, pathBil_self, pathBil_self]
  ring

theorem starBilN_symm (n : ℕ) (x y : Arms) : starBilN n x y = starBilN n y x := starFun_symm n x y

/-- With the centre at zero the star's form is the squares: nonnegative, for every `n`. -/
theorem starBilN_nonneg_of_centre {n : ℕ} (hn : 0 < n) (x : Arms) (hx : x.2.2.2 = 0) : 0 ≤ starBilN n x x := by
  rw [starBilN_self, star_23n hn, hx]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero, starSquares]
  have := pathSquares_nonneg (2 - 1) (arm (2 - 1) x.1 0)
  have := pathSquares_nonneg (3 - 1) (arm (3 - 1) x.2.1 0)
  have := pathSquares_nonneg (n - 1) (arm (n - 1) x.2.2.1 0)
  positivity

/-- **One negative direction gives the Hodge hypothesis.** A symmetric form nonnegative on the kernel of a linear
functional `γ`, and negative on `H`: minus it has the Hodge hypothesis with `H`. -/
theorem hodgeHyp_of_oneNeg {V : Type*} [AddCommGroup V] [Module ℝ V] (B : LinearMap.BilinForm ℝ V)
    (hsym : ∀ x y, B x y = B y x) (γ : V →ₗ[ℝ] ℝ) (hker : ∀ P, γ P = 0 → 0 ≤ B P P) (H : V) (hH : B H H < 0) :
    HodgeHyp (-B) H := by
  have hγH : γ H ≠ 0 := fun h0 => absurd (hker H h0) (not_le.mpr hH)
  intro D hD
  simp only [LinearMap.neg_apply, neg_eq_zero] at hD
  simp only [LinearMap.neg_apply, neg_nonpos]
  set t := γ D / γ H with ht
  set P := D - t • H with hP
  have hγP : γ P = 0 := by
    rw [hP, map_sub, map_smul, smul_eq_mul, ht, div_mul_cancel₀ _ hγH, sub_self]
  have hPP := hker P hγP
  have hPH : B P H = -(t * B H H) := by
    rw [hP, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hD]
    ring
  have hDdec : D = P + t • H := by rw [hP]; abel
  have expand : B D D = B P P + 2 * t * B P H + t ^ 2 * B H H := by
    rw [hDdec]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [hsym H P]
    ring
  rw [expand, hPH]
  nlinarith [sq_nonneg t]

/-- The centre of a point of a star, as a linear functional. -/
def centreL : Arms →ₗ[ℝ] ℝ where
  toFun x := x.2.2.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **Every class of negative square of a hyperbolic star is an ample class**: for `n > 6`, minus the star's form has
the Hodge hypothesis with any `H` of negative square. -/
theorem starN_hodgeHyp {n : ℕ} (hn : 6 < n) (H : Arms) (hH : starBilN n H H < 0) : HodgeHyp (-starBilN n) H :=
  hodgeHyp_of_oneNeg (starBilN n) (starBilN_symm n) centreL
    (fun P hP => starBilN_nonneg_of_centre (by omega) P hP) H hH

/-- The marks with centre `1`. -/
def marksN (n : ℕ) : Arms := (marks 1 1, marks 2 1, marks (n - 1) 1, 1)

theorem starBilN_marks {n : ℕ} (hn : 0 < n) : starBilN n (marksN n) (marksN n) = LadderGap.excess n / Real.pi := by
  rw [starBilN_self]
  have h := star_23n_marks hn 1
  rw [one_pow, mul_one] at h
  exact h

/-- **A star has a class of negative square exactly when its triangle is hyperbolic.** -/
theorem starN_neg_iff {n : ℕ} (hn : 0 < n) : (∃ H : Arms, starBilN n H H < 0) ↔ 6 < n := by
  constructor
  · rintro ⟨H, hH⟩
    by_contra h6
    have he : 0 ≤ LadderGap.excess n := by
      rcases Nat.lt_or_ge n 6 with h | h
      · exact ((LadderGap.excess_pos_iff hn).2 h).le
      · exact ((LadderGap.excess_eq_zero_iff hn).2 (by omega)).ge
    have hc : 0 ≤ LadderGap.excess n / Real.pi := div_nonneg he Real.pi_pos.le
    rw [starBilN_self, star_23n hn, starSquares] at hH
    have := pathSquares_nonneg (2 - 1) (arm (2 - 1) H.1 H.2.2.2)
    have := pathSquares_nonneg (3 - 1) (arm (3 - 1) H.2.1 H.2.2.2)
    have := pathSquares_nonneg (n - 1) (arm (n - 1) H.2.2.1 H.2.2.2)
    nlinarith [sq_nonneg H.2.2.2, mul_nonneg hc (sq_nonneg H.2.2.2)]
  · intro h
    refine ⟨marksN n, ?_⟩
    rw [starBilN_marks hn]
    exact div_neg_of_neg_of_pos ((LadderGap.excess_neg_iff hn).2 h) Real.pi_pos

/-- **The transfer form maps into a hyperbolic star with the photon on a class of negative square: the index.** -/
theorem hasIndex_of_starN {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Spectrum ι) {κ : ℝ} (hκ : κ < 1)
    {n : ℕ} (hn : 6 < n) (f : (ι → ℝ) →ₗ[ℝ] Arms) (H : Arms) (hH : starBilN n H H < 0)
    (hf : ∀ u v, -starBilN n (f u) (f v) = shiftForm S κ u v) (hv : f (vac S) = H) : HasIndex S κ :=
  hasIndex_of_isometry S hκ (-starBilN n) H (starN_hodgeHyp hn H hH) f
    (fun u v => by rw [LinearMap.neg_apply]; exact hf u v) hv

end YangMills.TriangleHodge

namespace YangMills

open YM YM.Spec
open MeasureTheory Filter
open YangMills.SliceGaussLaw YangMills.TraceConcentration
open BlockRoute TimeDefectRoute BlockPeriod ChessRoute HodgeIndex
open scoped Topology
open TriangleHodge

def SliceStarIsometry (G : YM.Gauge) (β : ℝ) (n : YM.Lattice.Side) (r : ℝ) : Prop :=
  ∀ (d : ℕ → ℕ) (S : ∀ j, Spectrum (Fin (d j))),
    (∀ N, 0 < N → Tendsto (fun j => (S j).Z N) atTop
      (𝓝 (periodZ (G := G) (n := n) YM.timeAxis β N).re)) →
    ∀ᶠ j in atTop, ∃ (m : ℕ) (H : Arms) (f : (Fin (d j) → ℝ) →ₗ[ℝ] Arms),
      6 < m ∧ starBilN m H H < 0 ∧ (∀ u v, -starBilN m (f u) (f v) = shiftForm (S j) r u v) ∧ f (vac (S j)) = H

theorem sliceHodge_of_sliceStarIsometry {G : YM.Gauge} {β : ℝ} {n : YM.Lattice.Side} {r : ℝ} (hr : r < 1)
    (h : SliceStarIsometry G β n r) : SliceHodge G β n r := by
  intro d S hS
  exact (h d S hS).mono fun j ⟨m, H, f, hm, hH, hf, hv⟩ => hasIndex_of_starN (S j) hr hm f H hH hf hv

def FamilyStarIsometry : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∀ C : YM.Family g.core, C.Makes →
    ∀ (o : YM.Extraction.Order) (S : YM.Table C.book), Final C o S → ∃ Δ : ℝ, 0 < Δ ∧
      ∀ᶠ x in o.fuse, SliceStarIsometry g.core (C.beta x.1 x.2) (C.side x.1 x.2) (Real.exp (-(Δ * C.S.a x.1)))

theorem familyHodge_of_familyStarIsometry (h : FamilyStarIsometry) : FamilyHodge := by
  have hlt : ∀ {G : YM.Gauge} (C : YM.Family G) (Δ : ℝ), 0 < Δ → ∀ N : ℕ,
      Real.exp (-(Δ * C.S.a N)) < 1 := fun C Δ hΔ N =>
    Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hΔ (C.S.a_pos N)))
  intro g hg C hm o S F
  obtain ⟨Δ, hΔ, hev⟩ := h g hg C hm o S F
  exact ⟨Δ, hΔ, hev.mono fun x hx => sliceHodge_of_sliceStarIsometry (hlt C Δ hΔ x.1) hx⟩

theorem jointExistenceWithGap_of_starIsometry (h : FamilyStarIsometry) (hD : FamilyPeriodDefect) :
    JointExistenceWithGap :=
  jointExistenceWithGap_of_hodge (familyHodge_of_familyStarIsometry h) hD

end YangMills
