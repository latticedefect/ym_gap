import YMGap.Z2Gauge
import YMGap.PenaltyOne
import YMGap.MixingExponent
import YMGap.ReferenceCoupling
import Construction

/-!
# Line A's start is false for `SO(3) × ℤ/2` (2026-11-19)

## Where this comes from

Tom, 2026-11-19: "Yes, prove it" — the two-component counterexample to line A's start; "ultimately the mass gap is
about alignment to the 111"; "if its degenerate doesn't noether theory with the momentum give positivty?". Line A's
open input `PenaltyOne.FamilyTorusStartConstOne` asks, of every simple `GaugeGroup` and the family their construction
returns at kernel penalty one, that the doubling defect of the family's own torus fall like `K e^{−ΔL}`. Their
`GaugeGroup` asks simplicity of the Lie algebra only, so it admits groups with two components. The `ℤ/2` component
of `SO(3) × ℤ/2` is deconfined at their couplings: on each slice of the torus it has eight degenerate vacua, the
doubling defect keeps the constant `(15/16) log 8`, and the start fails.

## What is here

* `image₂`, `G₂`, **`gauge₂`**: `SO(3) × ℤ/2` inside `U(7)`, the real unitary matrices `M` with `M E = ±E` and
  `det M = 1`, i.e. `diag(R, ±1₄)`, `R ∈ SO(3)`. **`lie₂_eq`**: its Lie algebra is that of `SO(3) ⊕ 1₄` (a curve
  `exp(tX)` starts at `+E` and cannot jump to `−E`). **`isSimple₂`**.
* **`partition_eq₂`**: `Z_{G₂}(m, β) = Z_{SO(3)⊕1₄}(m, β) · Z_{ℤ/2}(m, 4β/7)` (the Haar measure of `G₂` is the image of
  the product of the two, `haarMeasure_unique`).
* **`doublingDefect₂_ge`**: for `β ≥ 30` and every side `m`, the doubling defect of `gauge₂` is at least
  `(29/16) log 2 > 1` (`doublingDefect_nonneg` for `SO(3) ⊕ 1₄`, `z2_defect_ge` for `ℤ/2`).
* **`not_torusStartConstOne`**: `¬ PenaltyOne.FamilyTorusStartConstOne`. Their family at penalty one exists for
  `gauge₂` (`YangMills.constructed`), its coupling is above `bar/2 > 3.25·10⁵` on every lattice (their band
  `[hatBeta/2, 2 hatBeta]`, `final_bar_gt`), and its physical side grows without bound.
  **`not_torusStartConst`**, **`not_ownStart`**: the same for `FamilyTorusStartConst` and `FamilyOwnStart`.

## What it means

Line A's start is false as stated: it is asked of every simple `GaugeGroup`, and the vacua of the discrete part are
degenerate. The defect's constant term counts the aligned vacua; the start needs one ("alignment to one 111"). It
says nothing about the sorry: `wordLossContraction` is about local words in infinite volume, which do not see the
torus vacua. Line A has to be asked of connected groups, or with the constant `(15/16) log |vacua|` removed.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.TwoComponent

open YM YM.Lattice YM.Wilson MeasureTheory Matrix NormedSpace YangMills.Centreless YangMills.Z2Gauge
open scoped Matrix.Norms.Frobenius

/-! ## The group -/

lemma E_mul_E : E * E = E := by
  simp only [E, diagonal_mul_diagonal]
  congr 1; funext k; split_ifs <;> simp

lemma E_ne_neg : E ≠ -E := by
  intro h
  have := congrFun (congrFun h 3) 3
  simp [E] at this
  norm_num at this

/-- `SO(3) × ℤ/2` in `U(7)`: real unitary, `M E = ±E`, determinant one. -/
def image₂ : Subgroup (Matrix.unitaryGroup (Fin (6 + 1)) ℂ) where
  carrier := {u | IsReal (u : M7) ∧ ((u : M7) * E = E ∨ (u : M7) * E = -E) ∧ (u : M7).det = 1}
  one_mem' := ⟨isReal_one, Or.inl (by simp), by simp⟩
  mul_mem' := by
    rintro u v ⟨hu, hu', hu''⟩ ⟨hv, hv', hv''⟩
    refine ⟨hu.mul hv, ?_, ?_⟩
    · show (u : M7) * (v : M7) * E = E ∨ (u : M7) * (v : M7) * E = -E
      rw [mul_assoc]
      rcases hv' with h | h <;> rw [h] <;> rcases hu' with h' | h'
      · exact Or.inl h'
      · exact Or.inr h'
      · rw [mul_neg, h']; exact Or.inr rfl
      · rw [mul_neg, h', neg_neg]; exact Or.inl rfl
    · show ((u : M7) * (v : M7)).det = 1
      rw [Matrix.det_mul, hu'', hv'', one_mul]
  inv_mem' := by
    rintro u ⟨hu, hu', hu''⟩
    have h1 : star (u : M7) * (u : M7) = 1 := Matrix.mem_unitaryGroup_iff'.mp u.2
    refine ⟨hu.star, ?_, ?_⟩
    · show star (u : M7) * E = E ∨ star (u : M7) * E = -E
      rcases hu' with h | h
      · left
        calc star (u : M7) * E = star (u : M7) * ((u : M7) * E) := by rw [h]
          _ = E := by rw [← mul_assoc, h1, one_mul]
      · right
        calc star (u : M7) * E = -(star (u : M7) * ((u : M7) * E)) := by rw [h, mul_neg, neg_neg]
          _ = -E := by rw [← mul_assoc, h1, one_mul]
    · show (star (u : M7)).det = 1
      rw [Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose, hu'', star_one]

lemma isClosed_image₂ : IsClosed (image₂ : Set (Matrix.unitaryGroup (Fin (6 + 1)) ℂ)) := by
  have h1 : IsClosed {u : Matrix.unitaryGroup (Fin (6 + 1)) ℂ | IsReal (u : M7)} := by
    simp only [IsReal, Set.setOf_forall]
    refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_eq ?_ ?_
    · exact (continuous_star.comp ((continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)))
    · exact ((continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val))
  have h2 : IsClosed {u : Matrix.unitaryGroup (Fin (6 + 1)) ℂ | (u : M7) * E = E ∨ (u : M7) * E = -E} :=
    (isClosed_eq ((continuous_subtype_val).matrix_mul continuous_const) continuous_const).union
      (isClosed_eq ((continuous_subtype_val).matrix_mul continuous_const) continuous_const)
  have h3 : IsClosed {u : Matrix.unitaryGroup (Fin (6 + 1)) ℂ | (u : M7).det = 1} :=
    isClosed_eq (continuous_subtype_val.matrix_det) continuous_const
  have : (image₂ : Set (Matrix.unitaryGroup (Fin (6 + 1)) ℂ)) =
      {u : Matrix.unitaryGroup (Fin (6 + 1)) ℂ | IsReal (u : M7)} ∩
      ({u : Matrix.unitaryGroup (Fin (6 + 1)) ℂ | (u : M7) * E = E ∨ (u : M7) * E = -E} ∩
        {u : Matrix.unitaryGroup (Fin (6 + 1)) ℂ | (u : M7).det = 1}) := by
    ext u; simp [image₂]
  rw [this]
  exact h1.inter (h2.inter h3)

/-- The gauge structure of `SO(3) × ℤ/2`. -/
def G₂ : YM.Gauge := ⟨6, image₂, isClosed_image₂⟩

/-- **`SO(3) × ℤ/2` as a `GaugeGroup`.** -/
def gauge₂ : GaugeGroup where
  n := 6
  image := image₂
  imageClosed := isClosed_image₂
  lieAlgebra := G₂.lie
  generates _ := Iff.rfl

lemma imageSO_le : ∀ u ∈ imageSO, u ∈ image₂ := by
  rintro u ⟨⟨hr, hE⟩, hd⟩
  exact ⟨hr, Or.inl hE, hd⟩

/-- The matrix of an element of `G₂`, as a `7 × 7` matrix. -/
def mat₂ (u : G₂.El) : M7 := G₂.mat u

/-- A matrix of `G₂.Mat` as a `7 × 7` matrix. -/
def toM7 (X : G₂.Mat) : M7 := X

lemma mem₂ (u : G₂.El) : IsReal (mat₂ u) ∧ (mat₂ u * E = E ∨ mat₂ u * E = -E) ∧ (mat₂ u).det = 1 := u.2

/-- **The Lie algebra of `SO(3) × ℤ/2` is that of `SO(3) ⊕ 1₄`.** -/
theorem lie₂_eq : G₂.lie = GSO.lie := by
  apply le_antisymm
  · intro X hX t
    have hX' : ∀ s : ℝ, ∃ u : G₂.El, mat₂ u = exp (s • toM7 X) := fun s =>
      (YM.Gauge.mem_lie G₂).mp hX s
    -- the curve `exp(sX) E` is `±E` for every `s`, continuous, and `+E` at `0`
    have hpm : ∀ s : ℝ, exp (s • toM7 X) * E = E ∨ exp (s • toM7 X) * E = -E := by
      intro s
      obtain ⟨u, hu⟩ := hX' s
      have := (mem₂ u).2.1
      rwa [hu] at this
    have hcont : Continuous fun s : ℝ => exp (s • toM7 X) * E :=
      ((NormedSpace.exp_continuous).comp (continuous_id.smul continuous_const)).mul continuous_const
    set S := {s : ℝ | exp (s • toM7 X) * E = E} with hS
    have hclosed : IsClosed S := isClosed_eq hcont continuous_const
    have hopen : IsOpen S := by
      have : S = {s : ℝ | exp (s • toM7 X) * E = -E}ᶜ := by
        ext s
        simp only [hS, Set.mem_setOf_eq, Set.mem_compl_iff]
        constructor
        · intro h h'; exact E_ne_neg (h.symm.trans h')
        · intro h; rcases hpm s with h1 | h1
          · exact h1
          · exact absurd h1 h
      rw [this]
      exact (isClosed_eq hcont continuous_const).isOpen_compl
    have h0 : (0 : ℝ) ∈ S := by simp [hS]
    have huniv : S = Set.univ := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨0, h0⟩
    have htE : exp (t • toM7 X) * E = E := by
      have : t ∈ S := by rw [huniv]; trivial
      exact this
    obtain ⟨u, hu⟩ := hX' t
    obtain ⟨hr, -, hd⟩ := mem₂ u
    refine ⟨⟨u.1, ⟨⟨hr, ?_⟩, hd⟩⟩, hu⟩
    show mat₂ u * E = E
    rw [hu]; exact htE
  · intro X hX t
    obtain ⟨u, hu⟩ := (YM.Gauge.mem_lie GSO).mp hX t
    exact ⟨⟨u.1, imageSO_le u.1 u.2⟩, hu⟩

/-- **`SO(3) × ℤ/2` is simple.** -/
theorem isSimple₂ : gauge₂.IsSimple := by
  have h := isSimpleSO
  unfold gaugeSO GaugeGroup.IsSimple at h
  dsimp only at h
  obtain ⟨⟨X, hX, Y, hY, hXY⟩, h2⟩ := h
  unfold gauge₂ GaugeGroup.IsSimple
  dsimp only
  have e : ∀ Z : M7, Z ∈ G₂.lie ↔ Z ∈ GSO.lie := fun Z => by rw [lie₂_eq]; exact Iff.rfl
  refine ⟨⟨X, (e X).mpr hX, Y, (e Y).mpr hY, hXY⟩, fun I hI hb => ?_⟩
  have hI' : I ≤ GSO.lie := fun Z hZ => (e Z).mp (hI hZ)
  have hb' : ∀ X ∈ GSO.lie, ∀ Y ∈ I, X * Y - Y * X ∈ I := fun X hX Y hY => hb X ((e X).mpr hX) Y hY
  rcases h2 I hI' hb' with h | h
  · exact Or.inl h
  · right
    rw [h]
    exact lie₂_eq.symm

/-! ## The sign block and the isomorphism `SO(3) × ℤ/2 ≅ G₂` -/

/-- `SO(3) ⊕ 1₄` as their `Gauge` (through `GaugeGroup.core`, so that its instances are found). -/
abbrev SO : YM.Gauge := gaugeSO.core

def unSO (A : SO.El) : Matrix.unitaryGroup (Fin (6 + 1)) ℂ := A.1
def un₂ (M : G₂.El) : Matrix.unitaryGroup (Fin (6 + 1)) ℂ := M.1

lemma memSO (A : SO.El) : unSO A ∈ imageSO := A.2

/-- The sign of an element of `ℤ/2`, as a complex number. -/
def chi (s : Z2G.El) : ℂ := Z2G.mat s 0 0

lemma chi_one : chi 1 = 1 := by simp [chi]

lemma chi_neg : chi negEl = -1 := by
  show ((-1 : GaugeU 0) : Matrix (Fin (0 + 1)) (Fin (0 + 1)) ℂ) 0 0 = -1
  rw [coe_neg_one]; simp

lemma chi_cases (s : Z2G.El) : (s = 1 ∧ chi s = 1) ∨ (s = negEl ∧ chi s = -1) := by
  rcases el_cases s with rfl | rfl
  · exact Or.inl ⟨rfl, chi_one⟩
  · exact Or.inr ⟨rfl, chi_neg⟩

lemma chi_mul (s s' : Z2G.El) : chi (s * s') = chi s * chi s' := by
  rcases el_cases s with rfl | rfl <;> rcases el_cases s' with rfl | rfl
  · simp [chi_one]
  · simp [chi_one]
  · simp [chi_one]
  · rw [negEl_mul_self, chi_one, chi_neg]; ring

lemma chi_sq (s : Z2G.El) : chi s * chi s = 1 := by
  rcases chi_cases s with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> norm_num

lemma star_chi (s : Z2G.El) : star (chi s) = chi s := by
  rcases chi_cases s with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> simp

lemma continuous_chi : Continuous chi :=
  (continuous_apply 0).comp ((continuous_apply 0).comp Z2G.continuous_mat)

/-- The sign block `1 + (χ − 1) E = diag(1, 1, 1, χ, χ, χ, χ)`. -/
def Dm (s : Z2G.El) : M7 := 1 + (chi s - 1) • E

lemma Dm_E (s : Z2G.El) : Dm s * E = chi s • E := by
  simp only [Dm, add_mul, one_mul, smul_mul_assoc, E_mul_E]; module

lemma Dm_mul (s s' : Z2G.El) : Dm s * Dm s' = Dm (s * s') := by
  simp only [Dm, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, E_mul_E, chi_mul]
  module

lemma Dm_one : Dm 1 = 1 := by simp [Dm, chi_one]

lemma Dm_sq (s : Z2G.El) : Dm s * Dm s = 1 := by
  rw [Dm_mul]
  rcases el_cases s with rfl | rfl
  · rw [mul_one, Dm_one]
  · rw [negEl_mul_self, Dm_one]

lemma E_star : star E = E := by
  simp only [E, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
  congr 1; funext k
  by_cases h : 3 ≤ k.val <;> simp [h]

lemma star_Dm (s : Z2G.El) : star (Dm s) = Dm s := by
  simp only [Dm, star_add, star_one, star_smul, E_star, star_sub, star_chi]

lemma isReal_E : IsReal E := by
  intro i j
  simp only [E, Matrix.diagonal_apply]
  split_ifs <;> simp

lemma isReal_Dm (s : Z2G.El) : IsReal (Dm s) := by
  intro i j
  simp only [Dm, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, star_add, star_mul', star_sub, star_one,
    star_chi, isReal_one i j, isReal_E i j]

lemma det_Dm (s : Z2G.El) : (Dm s).det = 1 := by
  have hD : Dm s = Matrix.diagonal fun k : Fin (6 + 1) => if 3 ≤ k.val then chi s else 1 := by
    ext i j
    simp only [Dm, E, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; split_ifs <;> ring
    · simp [hij]
  rw [hD, Matrix.det_diagonal, Fin.prod_univ_seven]
  norm_num
  have h2 := chi_sq s
  calc chi s * chi s * chi s * chi s = (chi s * chi s) * (chi s * chi s) := by ring
    _ = 1 := by rw [h2, mul_one]

lemma Dm_unitary (s : Z2G.El) : Dm s ∈ Matrix.unitaryGroup (Fin (6 + 1)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_Dm, Dm_sq]

/-- The sign block as a unitary. -/
def Dun (s : Z2G.El) : Matrix.unitaryGroup (Fin (6 + 1)) ℂ := ⟨Dm s, Dm_unitary s⟩

lemma imageSO_E {A : Matrix.unitaryGroup (Fin (6 + 1)) ℂ} (hA : A ∈ imageSO) : (A : M7) * E = E := hA.1.2

lemma imageSO_E' {A : Matrix.unitaryGroup (Fin (6 + 1)) ℂ} (hA : A ∈ imageSO) : E * (A : M7) = E := by
  have h1 : (A⁻¹ : Matrix.unitaryGroup (Fin (6 + 1)) ℂ) ∈ imageSO := imageSO.inv_mem hA
  have h2 : star (A : M7) * E = E := imageSO_E h1
  have := congrArg star h2
  rwa [star_mul, star_star, E_star] at this

lemma comm_Dm {A : Matrix.unitaryGroup (Fin (6 + 1)) ℂ} (hA : A ∈ imageSO) (s : Z2G.El) :
    (A : M7) * Dm s = Dm s * (A : M7) := by
  simp only [Dm, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, imageSO_E hA, imageSO_E' hA]

lemma mem_image₂_of (A : SO.El) (s : Z2G.El) : (unSO A * Dun s) ∈ image₂ := by
  obtain ⟨⟨hr, hE⟩, hd⟩ := memSO A
  refine ⟨hr.mul (isReal_Dm s), ?_, ?_⟩
  · show (unSO A : M7) * Dm s * E = E ∨ (unSO A : M7) * Dm s * E = -E
    rw [mul_assoc, Dm_E, mul_smul_comm, hE]
    rcases chi_cases s with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h]
    · left; simp
    · right; simp
  · show ((unSO A : M7) * Dm s).det = 1
    rw [Matrix.det_mul, hd, det_Dm, one_mul]

/-- **The isomorphism** `SO(3) ⊕ 1₄ × ℤ/2 → G₂`, `(A, s) ↦ A · diag(1₃, χ(s) 1₄)`. -/
def Phi : SO.El × Z2G.El →* G₂.El where
  toFun x := ⟨unSO x.1 * Dun x.2, mem_image₂_of x.1 x.2⟩
  map_one' := by
    apply Subtype.ext; apply Subtype.ext
    show ((1 : M7) * Dm 1) = 1
    rw [Dm_one, one_mul]
  map_mul' x y := by
    apply Subtype.ext; apply Subtype.ext
    show (unSO x.1 : M7) * (unSO y.1 : M7) * Dm (x.2 * y.2)
      = (unSO x.1 : M7) * Dm x.2 * ((unSO y.1 : M7) * Dm y.2)
    rw [← Dm_mul, mul_assoc, mul_assoc, ← mul_assoc (Dm x.2), ← comm_Dm (memSO y.1), mul_assoc]

lemma Phi_mat (x : SO.El × Z2G.El) : mat₂ (Phi x) = (unSO x.1 : M7) * Dm x.2 := rfl

lemma continuous_Phi : Continuous Phi := by
  have hD : Continuous fun s : Z2G.El => Dm s :=
    continuous_const.add ((continuous_chi.sub continuous_const).smul continuous_const)
  have hA : Continuous fun A : SO.El => (unSO A : M7) := SO.continuous_mat
  refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
  exact (hA.comp continuous_fst).mul (hD.comp continuous_snd)

lemma Phi_surjective : Function.Surjective Phi := by
  intro M
  obtain ⟨hr, hE, hd⟩ := mem₂ M
  have key : ∀ s : Z2G.El, mat₂ M * E = chi s • E → ∃ x, Phi x = M := by
    intro s hs
    have hA : (un₂ M * Dun s) ∈ imageSO := by
      refine ⟨⟨hr.mul (isReal_Dm s), ?_⟩, ?_⟩
      · show mat₂ M * Dm s * E = E
        rw [mul_assoc, Dm_E, mul_smul_comm, hs, smul_smul, chi_sq, one_smul]
      · show (mat₂ M * Dm s).det = 1
        rw [Matrix.det_mul, hd, det_Dm, one_mul]
    refine ⟨(⟨un₂ M * Dun s, hA⟩, s), ?_⟩
    apply Subtype.ext; apply Subtype.ext
    show mat₂ M * Dm s * Dm s = mat₂ M
    rw [mul_assoc, Dm_sq, mul_one]
  rcases hE with h | h
  · exact key 1 (by rw [chi_one, one_smul]; exact h)
  · exact key negEl (by rw [chi_neg, neg_one_smul]; exact h)

/-! ## The Haar measure of `G₂` is the image of the product -/

theorem probHaar₂ : Measure.map Phi (SO.probHaar.prod Z2G.probHaar) = G₂.probHaar := by
  haveI : Measure.IsHaarMeasure (Measure.map Phi (SO.probHaar.prod Z2G.probHaar)) :=
    Measure.isHaarMeasure_map_of_isFiniteMeasure _ Phi continuous_Phi Phi_surjective
  have h := Measure.haarMeasure_unique (Measure.map Phi (SO.probHaar.prod Z2G.probHaar)) G₂.allElements
  have huniv : ((G₂.allElements : TopologicalSpace.PositiveCompacts G₂.El) : Set G₂.El) = Set.univ := rfl
  rw [huniv, Measure.map_apply continuous_Phi.measurable MeasurableSet.univ, Set.preimage_univ,
    measure_univ, one_smul] at h
  exact h

theorem measurePreserving_Phi : MeasurePreserving Phi (SO.probHaar.prod Z2G.probHaar) G₂.probHaar :=
  ⟨continuous_Phi.measurable, probHaar₂⟩

/-! ## The partition function factors -/

section Hom

variable {R K K' : Type*} [AddCommGroup R] [One R] [Group K] [Group K'] (f : K →* K')

lemma read_hom (d : YM.Lattice.Step) (U : Links R K) (x : Four R) :
    d.read (fun e => f (U e)) x = f (d.read U x) := by
  unfold YM.Lattice.Step.read
  split_ifs <;> simp

lemma travel_hom (U : Links R K) (x : Four R) (w : YM.Lattice.Walk) :
    YM.Lattice.travel (fun e => f (U e)) x w = f (YM.Lattice.travel U x w) := by
  induction w generalizing x with
  | nil => simp [YM.Lattice.travel]
  | cons d w ih => simp [YM.Lattice.travel, read_hom, ih]

lemma faceValue_hom (U : Links R K) (p : Face R) :
    faceValue (fun e => f (U e)) p = f (faceValue U p) :=
  travel_hom f U _ _

end Hom

lemma faceValue_pair (m : Side) (U : Config SO m) (V : Config Z2G m) (p : Face (Per m)) :
    faceValue (fun e => (U e, V e)) p = (faceValue U p, faceValue V p) := by
  have h1 := faceValue_hom (MonoidHom.fst SO.El Z2G.El) (fun e => (U e, V e)) p
  have h2 := faceValue_hom (MonoidHom.snd SO.El Z2G.El) (fun e => (U e, V e)) p
  simp only [MonoidHom.coe_fst, MonoidHom.coe_snd] at h1 h2
  exact Prod.ext h1.symm h2.symm

lemma trace_E : E.trace = 4 := by
  simp only [E, Matrix.trace_diagonal]
  rw [Fin.sum_univ_seven]
  norm_num

lemma chi_re (s : Z2G.El) : ((chi s - 1) * 4).re = (chi s).re * 4 - 4 := by
  rcases chi_cases s with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> norm_num

lemma price_Phi (A : SO.El) (s : Z2G.El) :
    G₂.price (Phi (A, s)) = SO.price A + 4 / 7 * Z2G.price s := by
  have htr : (mat₂ (Phi (A, s))).trace = (unSO A : M7).trace + (chi s - 1) * 4 := by
    rw [Phi_mat, Dm, mul_add, mul_one, mul_smul_comm, imageSO_E (memSO A), Matrix.trace_add,
      Matrix.trace_smul, trace_E, smul_eq_mul]
  have h1 : G₂.price (Phi (A, s)) = 1 - ((unSO A : M7).trace + (chi s - 1) * 4).re / 7 := by
    show 1 - (Matrix.trace (mat₂ (Phi (A, s)))).re / ((6 + 1 : ℕ) : ℝ) = _
    rw [htr]; norm_num
  have h2 : SO.price A = 1 - ((unSO A : M7).trace).re / 7 := by
    show 1 - (Matrix.trace (unSO A : M7)).re / ((6 + 1 : ℕ) : ℝ) = _
    norm_num
  have h3 : Z2G.price s = 1 - (chi s).re := by
    rcases el_cases s with rfl | rfl
    · have := price_sig 0
      simp only [sig, if_true] at this
      rw [this, chi_one]; norm_num
    · have := price_sig 1
      simp only [sig, one_ne_zero, if_false] at this
      rw [this, chi_neg]; norm_num
  rw [h1, h2, h3, Complex.add_re, chi_re]
  ring

lemma energy_Psi (m : Side) (U : Config SO m) (V : Config Z2G m) :
    energy (G := G₂) (fun e => Phi (U e, V e)) = energy U + 4 / 7 * energy V := by
  simp only [energy]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [faceValue_hom Phi (fun e => (U e, V e)) p, faceValue_pair, price_Phi]

/-- The product of two link fields. -/
def Psi (m : Side) (x : Config SO m × Config Z2G m) : Config G₂ m := fun e => Phi (x.1 e, x.2 e)

lemma bare_Psi (m : Side) (β : ℝ) (x : Config SO m × Config Z2G m) :
    bare β (Psi m x) = bare β x.1 * bare (4 / 7 * β) x.2 := by
  simp only [bare, ← Real.exp_add]
  rw [show energy (Psi m x) = energy x.1 + 4 / 7 * energy x.2 from energy_Psi m x.1 x.2]
  congr 1; ring

theorem measurePreserving_Psi (m : Side) :
    MeasurePreserving (Psi m) ((prior SO m).prod (prior Z2G m)) (prior G₂ m) := by
  have h1 := measurePreserving_arrowProdEquivProdArrow SO.El Z2G.El (Edge (Site m))
    (fun _ => SO.probHaar) (fun _ => Z2G.probHaar)
  have h2 := h1.symm (MeasurableEquiv.arrowProdEquivProdArrow SO.El Z2G.El (Edge (Site m)))
  have h3 := measurePreserving_pi (fun _ : Edge (Site m) => SO.probHaar.prod Z2G.probHaar)
    (fun _ => G₂.probHaar) (fun _ => measurePreserving_Phi)
  exact h3.comp h2

/-- **The partition function of `SO(3) × ℤ/2` factors.** -/
theorem partition_eq₂ (m : Side) (β : ℝ) :
    partition G₂ m β = partition SO m β * partition Z2G m (4 / 7 * β) := by
  have hΨ := measurePreserving_Psi m
  unfold partition
  rw [← hΨ.map_eq, integral_map hΨ.measurable.aemeasurable (bare_cont β).aestronglyMeasurable]
  simp only [bare_Psi]
  exact integral_prod_mul (fun U => bare β U) (fun V => bare (4 / 7 * β) V)

lemma core₂ : gauge₂.core = G₂ := rfl

/-- **The doubling defect of `SO(3) × ℤ/2` stays above `(29/16) log 2`** for `β ≥ 30`, on every torus. -/
theorem doublingDefect₂_ge (m : Side) {β : ℝ} (hβ : 30 ≤ β) :
    (29 / 16) * Real.log 2 ≤ StiffnessDoor.doublingDefect gauge₂ m β := by
  unfold StiffnessDoor.doublingDefect
  rw [core₂, partition_eq₂, partition_eq₂]
  have hSO := Z2Gauge.defect_nonneg SO m (by linarith : (0 : ℝ) ≤ β)
  have hsmall : 24 * ((486 : ℝ) ^ 2 * Real.exp (-2 * (4 / 7 * β))) ≤ 1 / 2 := by
    have h1 : Real.exp (-2 * (4 / 7 * β)) ≤ Real.exp (-34) := Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-34) ≤ 1 / 20000000 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num), one_div, inv_inv]
      have h3 : (2.7 : ℝ) ^ 34 ≤ Real.exp 1 ^ 34 :=
        pow_le_pow_left₀ (by norm_num) (Real.exp_one_gt_d9.le.trans' (by norm_num)) _
      rw [← Real.exp_nat_mul] at h3
      norm_num at h3
      linarith
    nlinarith [Real.exp_pos (-2 * (4 / 7 * β))]
  have hZ := z2_defect_ge m (by linarith : (0 : ℝ) < 4 / 7 * β) hsmall
  have hp1 := partition_pos (G := SO) (n := m) β
  have hp2 := partition_pos (G := SO) (n := 2 * m) β
  have hp3 := partition_pos (G := Z2G) (n := m) (4 / 7 * β)
  have hp4 := partition_pos (G := Z2G) (n := 2 * m) (4 / 7 * β)
  rw [Real.log_mul hp1.ne' hp3.ne', Real.log_mul hp2.ne' hp4.ne']
  linarith

/-! ## Line A's start is false -/

/-- **Line A's start at penalty one is false**: `SO(3) × ℤ/2` is a simple `GaugeGroup`, their construction returns a
family at penalty one, its coupling is above `bar/2 > 3.25·10⁵`, and its doubling defect stays above
`(29/16) log 2` while `K e^{−ΔL}` falls. -/
theorem not_torusStartConstOne : ¬ PenaltyOne.FamilyTorusStartConstOne := by
  intro h
  obtain ⟨C, hpen, hm, -, hord⟩ := YangMills.constructed.{0, 0} gauge₂ isSimple₂ 1 one_pos
  obtain ⟨q, S, F, -⟩ := hord YM.Extraction.Order.full
  obtain ⟨K, Δ, hΔ, hev⟩ := h gauge₂ isSimple₂ C hm hpen _ S F
  have hbar := ReferenceCoupling.final_bar_gt F
  have hslope := YM.Gauge.slopeConstant_pos (GaugeGroup.coreSimple isSimple₂)
  have hβ : ∀ N p, 30 ≤ C.beta N p := by
    intro N p
    have hb := (hm.wilson.represents N p N le_rfl).band.1
    have hs := MixingExponent.scale_nonneg C N
    have hhat := MixingExponent.hatBeta_eq C N
    show 30 ≤ C.path.β N p N
    rw [hhat] at hb
    nlinarith
  set K' := max K 1 with hK'
  have hK'0 : 0 < K' := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨P₀, hP₀⟩ := exists_nat_gt (Real.log K' / Δ)
  have hfin : ∀ᶠ x in (YM.Extraction.Order.full.refine q).fuse, False := by
    filter_upwards [hev, YangMills.eventually_period_ge C _ P₀] with x hx hp
    have hD := doublingDefect₂_ge (C.side x.1 x.2) (hβ x.1 x.2)
    have hL : (P₀ : ℝ) ≤ C.S.a x.1 * (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ) := by
      rw [C.S.span_side x.1 x.2]; exact_mod_cast hp
    have hexp : K * Real.exp (-(Δ * (C.S.a x.1 * (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ)))) < 1 := by
      have e1 : Real.exp (-(Δ * (C.S.a x.1 * (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ)))) ≤ Real.exp (-(Δ * P₀)) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have e2 : Real.exp (-(Δ * P₀)) < 1 / K' := by
        rw [one_div, ← Real.exp_log hK'0, ← Real.exp_neg, Real.exp_lt_exp]
        have : Real.log K' < Δ * P₀ := by
          have := (div_lt_iff₀ hΔ).mp hP₀; linarith
        linarith
      calc K * Real.exp (-(Δ * (C.S.a x.1 * (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ))))
          ≤ K' * Real.exp (-(Δ * (C.S.a x.1 * (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ)))) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
        _ ≤ K' * Real.exp (-(Δ * P₀)) := mul_le_mul_of_nonneg_left e1 hK'0.le
        _ < K' * (1 / K') := mul_lt_mul_of_pos_left e2 hK'0
        _ = 1 := by field_simp
    have hlog : (1 : ℝ) < 29 / 16 * Real.log 2 := by
      have := Real.log_two_gt_d9; nlinarith
    linarith
  obtain ⟨x, hx⟩ := hfin.exists
  exact hx

/-- **`FamilyTorusStartConst` is false.** -/
theorem not_torusStartConst : ¬ CentrelessDoors.FamilyTorusStartConst :=
  fun h => not_torusStartConstOne (PenaltyOne.torusStartConstOne_of_const h)

/-- **`FamilyOwnStart` (line A's start) is false.** -/
theorem not_ownStart : ¬ FamilyOwnStart :=
  fun h => not_torusStartConst (CentrelessDoors.ownStart_iff_torusStartConst.mp h)

end YangMills.TwoComponent
