import YMGap.StartExact
import YMGap.FluxTelescope
import YMGap.SheetDoor
import YMGap.CentrelessGroup

/-!
# The vortex doors at a group with no centre: line A's start (2026-11-19)

## Where this comes from

Tom, 2026-11-19, to "Prove next that the trivial-centre vortex doors reduce to line A's start?": "Yes, prove it".
`CentrelessGroup` showed that the terminal asks the gap of simple groups with no nontrivial scalar centre, and left as
a reading (`PLAN.md`, fact F7) that the vortex doors allowing the trivial twist then ask line A's start. This file
proves it, and gives a simple group with no centre at all, so that the statement is not empty.

## What is here

* The trivial twist (`act_one`, `sector_one_eq_zero`, **`noFlux_one`**, `twisted_one`, **`deficit_one`**): with the
  twist `1` every twisted trace is the trace, the excited flux sectors vanish, the no-flux sector is the whole
  partition function, and the mean vortex deficit is zero.
* `TorusStartAt C o`: line A's start at one family, the doubling defect of the family's own torus below
  `c e^{−Δ a n}` (`ownTorusStart_iff`: `FamilyOwnTorusStart`, equivalent to `FamilyOwnStart`, is this along every
  family). For centre data with element `1`: `phiAt_eq_zero`, `noFluxDefect_eq` (the no-flux defect is
  `StiffnessDoor.doublingDefect`), `vortexArea_of_one`, **`noFluxDecay_iff`** (`NoFluxDecay ↔ TorusStartAt`).
* `trivialData`, `centreHalves_of_torusStart`, **`familyCentreHalves_of_ownStart`**: line A's start gives
  `VortexDecay.FamilyCentreHalves` for every group, with the trivial centre data. So that door is never harder than
  line A.
* `NoCentre g`: the only central element is the identity. **`torusStart_of_noFluxDecay`**,
  `centreHalves_iff_torusStart`: at such a group the no-flux half of any centre data is line A's start, and the halves
  are exactly line A's start, family by family. `torusStart_of_familyCentreHalves`, `torusStart_of_areaStartHalves`,
  `torusStart_of_vortexTwistHalves`, `torusStart_of_sheetPurityHalves`: each of the four vortex inputs that carries a
  `NoFluxDecay` (`FamilyCentreHalves`, `FluxTelescope.FamilyAreaStartHalves`, `SheetDoor.FamilyVortexTwistHalves`,
  `SheetDoor.FamilySheetPurityHalves`) asks line A's start at every family of such a group.
* `Centreless.gaugeSO`, `SO(3) ⊕ 1₄ ⊂ U(7)`: the elements of `O(3) ⊕ 1₄` of determinant one. The rotation curves are a
  one-parameter group (`rot_add`), so `rot J t = rot J (t/2)²` has determinant one (`det_rot`, with
  `det_mul_self_of_real`); the two groups have the same Lie algebra (`lieSO_eq`), and **`isSimpleSO`**.
  **`noCentreSO`**: a central element commutes with the rotations by `π` about two axes (`rot_A_pi`, `rot_C_pi`), so
  it is diagonal (`sep` names which rotation separates two coordinates); with the rotations by `π/2` its first three
  entries are one `λ`; real and orthogonal, `λ² = 1`; of determinant one, `λ³ = 1`; so `λ = 1`.
* `centreHalves_iff_torusStartSO` and **`torusStartSO_of_familyCentreHalves`**, `torusStartSO_of_areaStartHalves`,
  `torusStartSO_of_vortexTwistHalves`, `torusStartSO_of_sheetPurityHalves`: each of the four inputs gives line A's
  start along a family of `SO(3) ⊕ 1₄` made by their construction (`YangMills.constructed`).

## What it means for the routes

The vortex line (route R7) reaches the terminal through doors whose input carries `NoFluxDecay`. At every simple group
with no centre that half is line A's start itself, so no proof through these doors avoids proving line A's start
there; and line A's start gives `FamilyCentreHalves` outright. The vortex half can help only for groups with a centre,
and the terminal also asks the groups without one. Together with `CentrelessGroup` (`FamilyScalarCentreHalves` is
false), each of the five vortex-line inputs named here is either false or asks line A's start at `SO(3) ⊕ 1₄`.

## Not here

* `G₂`. `SO(3) ⊕ 1₄` is `SO(3)` Yang–Mills with four spectator coordinates.
* The groups with a centre: there the flux half is a real input and nothing here says it is easier or harder.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.CentrelessDoors

open Filter
open YM YM.Lattice YM.Wilson YM.Slice YangMills.FluxSectors YangMills.FluxSplit YangMills.VortexDecay

/-! ## The trivial twist -/

section Twist

variable {G : Gauge} {n : Side} (a : Axis) {q : ℕ} [NeZero q]

/-- With the trivial twist every twist acts as the identity on the slices. -/
lemma act_one (hzq : (1 : G.El) ^ q = 1) (i : Flat a) (s : Per n) (k : ZMod q) :
    (centreTwists a hzq i s).act k = (centreTwists a hzq i s).act 0 := by
  funext X
  rw [centreTwists_act, centreTwists_act, one_pow, one_pow, sheetField_one, one_mul]

/-- With the trivial twist the excited sectors are empty. -/
lemma sector_one_eq_zero (β : ℝ) (hzq : (1 : G.El) ^ q = 1) (i : Flat a) (s : Per n) {e : ZMod q}
    (he : e ≠ 0) : sector a β hzq i s e = 0 := by
  unfold sector flux
  simp_rw [act_one a hzq i s]
  rw [← Finset.sum_mul]
  have h : ∑ k : ZMod q, chi q (-(k * e)) = 0 := by
    rw [show (fun k : ZMod q => chi q (-(k * e))) = fun k => chi q (-(e * k)) from
      funext fun k => by rw [mul_comm]]
    rw [sum_chi_neg e, if_neg he]
  rw [h, zero_mul, mul_zero, Complex.zero_re]

/-- **With the trivial twist the no-flux sector is the whole partition function.** -/
theorem noFlux_one (β : ℝ) (hzq : (1 : G.El) ^ q = 1) (i : Flat a) (s : Per n) :
    noFlux a β hzq i s = partition G n β := by
  rw [← sum_sector a β hzq i s, Finset.sum_eq_single (0 : ZMod q)]
  · rfl
  · intro e _ he
    exact sector_one_eq_zero a β hzq i s he
  · intro h
    exact absurd (Finset.mem_univ _) h

omit [NeZero q] in
/-- With the trivial twist every twisted partition function is the partition function. -/
lemma twisted_one (β : ℝ) (i : Flat a) (s : Per n) (k : ZMod q) :
    FluxSplit.twisted (q := q) a β (1 : G.El) i s k = partition G n β := by
  unfold FluxSplit.twisted
  rw [one_pow, sheetTwist_one, twistZ_one]

/-- **With the trivial twist the mean vortex deficit is zero.** -/
theorem deficit_one (β : ℝ) (i : Flat a) (s : Per n) :
    deficit (q := q) (partition G n β) (FluxSplit.twisted (q := q) a β (1 : G.El) i s) = 0 := by
  unfold deficit
  have hZ := (partition_pos (G := G) (n := n) β).ne'
  simp_rw [twisted_one, div_self hZ, sub_self, Finset.sum_const_zero, mul_zero]

end Twist

/-! ## Centre data with the trivial element -/

variable {g : GaugeGroup}

/-- **Line A's start at one family**: the doubling defect of the family's own torus falls with its physical side.
`FamilyOwnTorusStart` is this for every family, and is `FamilyOwnStart` (`ownStart_iff_ownTorusStart`). -/
def TorusStartAt (C : YM.Family g.core) (o : YM.Extraction.Order) : Prop :=
  ∀ c : ℝ, 0 < c → ∃ Δ : ℝ, 0 < Δ ∧ ∀ᶠ x in o.fuse,
    StiffnessDoor.doublingDefect g (C.side x.1 x.2) (C.beta x.1 x.2)
      ≤ c * Real.exp (-(Δ * (C.S.a x.1 * (((C.side x.1 x.2 : ℕ+) : ℕ) : ℝ))))

/-- `FamilyOwnTorusStart` is `TorusStartAt` along every family. -/
theorem ownTorusStart_iff :
    FamilyOwnTorusStart ↔ ∀ g : GaugeGroup, g.IsSimple → ∀ C : YM.Family g.core, C.Makes →
      ∀ (o : YM.Extraction.Order) (S : YM.Table C.book), YM.Spec.Final C o S → TorusStartAt C o :=
  Iff.rfl

/-- With centre element `1`, the vortex deficit of every torus is zero. -/
theorem phiAt_eq_zero (D : CentreData g) (hz : D.z = 1) (n : Side) (β : ℝ) (s : Per n) :
    phiAt D n β s = 0 := by
  obtain ⟨a, i, q, z, hc, ho⟩ := D
  subst hz
  exact deficit_one a β i s

/-- With centre element `1`, the no-flux defect is the doubling defect. -/
theorem noFluxDefect_eq (D : CentreData g) (hz : D.z = 1) (n : Side) (β : ℝ) (s₁ : Per n) (s₂ : Per (2 * n)) :
    noFluxDefect D n β s₁ s₂ = StiffnessDoor.doublingDefect g n β := by
  obtain ⟨a, i, q, z, hc, ho⟩ := D
  subst hz
  unfold noFluxDefect StiffnessDoor.doublingDefect
  rw [noFlux_one, noFlux_one]

/-- With centre element `1`, `VortexArea` holds: there is no vortex. -/
theorem vortexArea_of_one (C : YM.Family g.core) (o : YM.Extraction.Order) (D : CentreData g) (hz : D.z = 1) :
    VortexArea C o D := by
  refine ⟨1, 1, one_pos, one_pos, Eventually.of_forall fun x s₁ s₂ => ?_⟩
  rw [phiAt_eq_zero D hz, phiAt_eq_zero D hz]
  exact ⟨by positivity, by positivity⟩

/-- **With centre element `1`, the no-flux half is line A's start at that family.** -/
theorem noFluxDecay_iff (C : YM.Family g.core) (o : YM.Extraction.Order) (D : CentreData g) (hz : D.z = 1) :
    NoFluxDecay C o D ↔ TorusStartAt C o := by
  constructor
  · intro h c hc
    obtain ⟨Δ, hΔ, hev⟩ := h c hc
    refine ⟨Δ, hΔ, hev.mono fun x hx => ?_⟩
    have := hx 0 0
    rwa [noFluxDefect_eq D hz] at this
  · intro h c hc
    obtain ⟨Δ, hΔ, hev⟩ := h c hc
    refine ⟨Δ, hΔ, hev.mono fun x hx s₁ s₂ => ?_⟩
    rw [noFluxDefect_eq D hz]
    exact hx

/-- The trivial centre data: the time axis, its first flat direction, `q = 0`, the element `1`. -/
def trivialData (g : GaugeGroup) : CentreData g where
  a := timeAxis
  i := ⟨0, by decide⟩
  q := 0
  z := 1
  central h := by rw [one_mul, mul_one]
  order := by rw [pow_one]

/-! ## Line A's start gives every centre door its halves -/

/-- At every family, line A's start gives the two halves with the trivial centre data. -/
theorem centreHalves_of_torusStart (C : YM.Family g.core) (o : YM.Extraction.Order) (h : TorusStartAt C o) :
    ∃ D : CentreData g, VortexArea C o D ∧ NoFluxDecay C o D :=
  ⟨trivialData g, vortexArea_of_one C o _ rfl, (noFluxDecay_iff C o _ rfl).mpr h⟩

/-- **Line A's start gives `FamilyCentreHalves`**, for every group, with the trivial centre data. -/
theorem familyCentreHalves_of_ownStart (h : FamilyOwnStart) : FamilyCentreHalves :=
  fun _ hg C hm o S F => centreHalves_of_torusStart C o (ownTorusStart_of_ownStart h _ hg C hm o S F)

/-! ## At a group with no centre, every centre door asks line A's start -/

/-- A gauge group whose only central element is the identity. -/
def NoCentre (g : GaugeGroup) : Prop := ∀ z : g.core.El, (∀ h, z * h = h * z) → z = 1

/-- **At a group with no centre, the no-flux half of any centre data is line A's start.** -/
theorem torusStart_of_noFluxDecay (hnc : NoCentre g) (C : YM.Family g.core) (o : YM.Extraction.Order)
    (D : CentreData g) (h : NoFluxDecay C o D) : TorusStartAt C o :=
  (noFluxDecay_iff C o D (hnc D.z D.central)).mp h

/-- **At a group with no centre, the halves of `VortexDecay` are line A's start**, family by family. -/
theorem centreHalves_iff_torusStart (hnc : NoCentre g) (C : YM.Family g.core) (o : YM.Extraction.Order) :
    (∃ D : CentreData g, VortexArea C o D ∧ NoFluxDecay C o D) ↔ TorusStartAt C o :=
  ⟨fun ⟨D, _, hN⟩ => torusStart_of_noFluxDecay hnc C o D hN, centreHalves_of_torusStart C o⟩

/-- `FamilyCentreHalves` asks line A's start at every family of a simple group with no centre. -/
theorem torusStart_of_familyCentreHalves (h : FamilyCentreHalves) (hg : g.IsSimple) (hnc : NoCentre g)
    (C : YM.Family g.core) (hm : C.Makes) (o : YM.Extraction.Order) (S : YM.Table C.book)
    (F : YM.Spec.Final C o S) : TorusStartAt C o :=
  (centreHalves_iff_torusStart hnc C o).mp (h g hg C hm o S F)

/-- `FluxTelescope.FamilyAreaStartHalves` asks line A's start at every family of a simple group with no centre. -/
theorem torusStart_of_areaStartHalves (h : FluxTelescope.FamilyAreaStartHalves) (hg : g.IsSimple)
    (hnc : NoCentre g) (C : YM.Family g.core) (hm : C.Makes) (o : YM.Extraction.Order) (S : YM.Table C.book)
    (F : YM.Spec.Final C o S) : TorusStartAt C o := by
  obtain ⟨D, -, -, -, -, -, hN⟩ := h g hg C hm o S F
  exact torusStart_of_noFluxDecay hnc C o D hN

/-- `SheetDoor.FamilyVortexTwistHalves` asks line A's start at every family of a simple group with no centre. -/
theorem torusStart_of_vortexTwistHalves (h : SheetDoor.FamilyVortexTwistHalves) (hg : g.IsSimple)
    (hnc : NoCentre g) (C : YM.Family g.core) (hm : C.Makes) (o : YM.Extraction.Order) (S : YM.Table C.book)
    (F : YM.Spec.Final C o S) : TorusStartAt C o := by
  obtain ⟨D, -, -, -, -, -, hN⟩ := h g hg C hm o S F
  exact torusStart_of_noFluxDecay hnc C o D hN

/-- `SheetDoor.FamilySheetPurityHalves` asks line A's start at every family of a simple group with no centre. -/
theorem torusStart_of_sheetPurityHalves (h : SheetDoor.FamilySheetPurityHalves) (hg : g.IsSimple)
    (hnc : NoCentre g) (C : YM.Family g.core) (hm : C.Makes) (o : YM.Extraction.Order) (S : YM.Table C.book)
    (F : YM.Spec.Final C o S) : TorusStartAt C o := by
  obtain ⟨D, -, -, -, -, -, hN⟩ := h g hg C hm o S F
  exact torusStart_of_noFluxDecay hnc C o D hN

end YangMills.CentrelessDoors

/-! ## `SO(3) ⊕ 1₄`: a simple group with no centre -/

namespace YangMills.Centreless

open Matrix NormedSpace
open scoped Matrix.Norms.Frobenius

/-- `SO(3) ⊕ 1₄`: the elements of `image` of determinant one. -/
def imageSO : Subgroup (Matrix.unitaryGroup (Fin (6 + 1)) ℂ) where
  carrier := {u | u ∈ image ∧ (u : M7).det = 1}
  one_mem' := ⟨image.one_mem, by simp⟩
  mul_mem' := by
    rintro u v ⟨hu, hu'⟩ ⟨hv, hv'⟩
    refine ⟨image.mul_mem hu hv, ?_⟩
    show ((u : M7) * (v : M7)).det = 1
    rw [Matrix.det_mul, hu', hv', one_mul]
  inv_mem' := by
    rintro u ⟨hu, hu'⟩
    refine ⟨image.inv_mem hu, ?_⟩
    show (star (u : M7)).det = 1
    rw [Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose, hu', star_one]

lemma isClosed_imageSO : IsClosed (imageSO : Set (Matrix.unitaryGroup (Fin (6 + 1)) ℂ)) := by
  have h2 : IsClosed {u : Matrix.unitaryGroup (Fin (6 + 1)) ℂ | (u : M7).det = 1} :=
    isClosed_eq (continuous_subtype_val.matrix_det) continuous_const
  exact isClosed_image.inter h2

/-- The gauge structure of `SO(3) ⊕ 1₄`. -/
abbrev GSO : YM.Gauge := ⟨6, imageSO, isClosed_imageSO⟩

/-- **`SO(3) ⊕ 1₄` as a `GaugeGroup`**, with their `YM.Gauge.lie` as its Lie algebra. -/
def gaugeSO : GaugeGroup where
  n := 6
  image := imageSO
  imageClosed := isClosed_imageSO
  lieAlgebra := GSO.lie
  generates _ := Iff.rfl

/-- The rotation curves form a one-parameter group. -/
lemma rot_add (J : M7) (h3 : J * J * J = -J) (s t : ℝ) : rot J (s + t) = rot J s * rot J t := by
  have h3' : J * (J * J) = -J := by rw [← mul_assoc, h3]
  have h4 : J * J * (J * J) = -(J * J) := by rw [← mul_assoc, h3, neg_mul]
  simp only [rot, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, h3, h3', h4, smul_neg,
    Real.sin_add, Real.cos_add]
  module

/-- A real unitary matrix has determinant `±1`: its square is one. -/
lemma det_mul_self_of_real {M : M7} (hu : M * star M = 1) (hr : IsReal M) : M.det * M.det = 1 := by
  have hT : star M = M.transpose := by
    ext i j; simp [Matrix.star_apply, hr j i]
  have h := congrArg Matrix.det hu
  rwa [Matrix.det_mul, hT, Matrix.det_transpose, Matrix.det_one] at h

lemma rot_real (J : M7) (hr : IsReal J) (t : ℝ) : IsReal (rot J t) :=
  (isReal_one.add (hr.smul _)).add ((hr.mul hr).smul _)

/-- **The rotation curves have determinant one**: `rot J t = rot J (t/2)²` and a real unitary determinant
squares to one. -/
lemma det_rot (J : M7) (hs : star J = -J) (h3 : J * J * J = -J) (hr : IsReal J) (t : ℝ) :
    (rot J t).det = 1 := by
  have e : rot J t = rot J (t / 2) * rot J (t / 2) := by rw [← rot_add J h3]; congr 1; ring
  rw [e, Matrix.det_mul]
  exact det_mul_self_of_real (rot_mul_star J hs h3 _) (rot_real J hr _)

lemma rot_memSO (J : M7) (hs : star J = -J) (h3 : J * J * J = -J) (hr : IsReal J) (hE : J * E = 0) (t : ℝ) :
    rot J t ∈ Set.range GSO.mat := by
  obtain ⟨u, hu⟩ := rot_mem J hs h3 hr hE t
  refine ⟨⟨u.1, u.2, ?_⟩, hu⟩
  show (G.mat u).det = 1
  rw [hu]
  exact det_rot J hs h3 hr t

lemma mem_lieSO_of_rot (J : M7) (hs : star J = -J) (h3 : J * J * J = -J) (hr : IsReal J)
    (hE : J * E = 0) : J ∈ GSO.lie :=
  GSO.tangent_generates (hasDerivAt_rot J) (by simp [rot]) (rot_memSO J hs h3 hr hE)

/-- **`SO(3) ⊕ 1₄` and `O(3) ⊕ 1₄` have the same Lie algebra.** -/
theorem lieSO_eq : GSO.lie = G.lie := by
  apply le_antisymm
  · intro X h t
    obtain ⟨u, hu⟩ := (YM.Gauge.mem_lie GSO).mp h t
    exact ⟨⟨u.1, u.2.1⟩, hu⟩
  · intro X h
    rw [lie_eq h]
    exact GSO.lie.add_mem (GSO.lie.add_mem
      (GSO.lie.smul_mem _ (mem_lieSO_of_rot A star_A cube_A real_A A_E))
      (GSO.lie.smul_mem _ (mem_lieSO_of_rot B star_B cube_B real_B B_E)))
      (GSO.lie.smul_mem _ (mem_lieSO_of_rot C star_C cube_C real_C C_E))

/-- **`SO(3) ⊕ 1₄` is simple.** -/
theorem isSimpleSO : gaugeSO.IsSimple := by
  have h := isSimple
  unfold gauge GaugeGroup.IsSimple at h
  dsimp only at h
  obtain ⟨⟨X, hX, Y, hY, hXY⟩, h2⟩ := h
  unfold gaugeSO GaugeGroup.IsSimple
  dsimp only
  have e : ∀ Z : M7, Z ∈ GSO.lie ↔ Z ∈ G.lie := fun Z => by rw [lieSO_eq]
  refine ⟨⟨X, (e X).mpr hX, Y, (e Y).mpr hY, hXY⟩, fun I hI hb => ?_⟩
  have hI' : I ≤ G.lie := fun Z hZ => (e Z).mp (hI hZ)
  have hb' : ∀ X ∈ G.lie, ∀ Y ∈ I, X * Y - Y * X ∈ I := fun X hX Y hY => hb X ((e X).mpr hX) Y hY
  rcases h2 I hI' hb' with h | h
  · exact Or.inl h
  · exact Or.inr (h.trans lieSO_eq.symm)

/-! ### No centre -/

lemma sq_A : A * A = -Matrix.single 0 0 1 - Matrix.single 1 1 1 := by simp [A, sub_mul, mul_sub]; abel
lemma sq_C : C * C = -Matrix.single 1 1 1 - Matrix.single 2 2 1 := by simp [C, sub_mul, mul_sub]; abel

lemma rot_A_pi : rot A Real.pi = Matrix.diagonal (fun k : Fin (6 + 1) => if k.val < 2 then -1 else 1) := by
  rw [rot, sq_A, Real.sin_pi, Real.cos_pi]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.single_apply, Matrix.one_apply, Matrix.diagonal_apply]

lemma rot_C_pi : rot C Real.pi =
    Matrix.diagonal (fun k : Fin (6 + 1) => if k.val = 1 ∨ k.val = 2 then -1 else 1) := by
  rw [rot, sq_C, Real.sin_pi, Real.cos_pi]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp (config := { decide := true })

lemma rot_A_half_01 : rot A (Real.pi / 2) 0 1 = 1 := by
  rw [rot, sq_A, Real.sin_pi_div_two, Real.cos_pi_div_two]
  norm_num [A, Matrix.single_apply, Matrix.one_apply]

lemma rot_C_half_12 : rot C (Real.pi / 2) 1 2 = 1 := by
  rw [rot, sq_C, Real.sin_pi_div_two, Real.cos_pi_div_two]
  simp (config := { decide := true }) [C]

/-- A central element commutes, as a matrix, with every element of the group. -/
lemma comm_mat (z : GSO.El) (hz : ∀ h : GSO.El, z * h = h * z) (u : GSO.El) :
    GSO.mat z * GSO.mat u = GSO.mat u * GSO.mat z := by
  simpa only [YM.Gauge.mat_mul] using congrArg GSO.mat (hz u)

lemma ite_neg_one_ne {P Q : Prop} [Decidable P] [Decidable Q] (h : ¬(P ↔ Q)) :
    (if P then (-1 : ℂ) else 1) ≠ (if Q then -1 else 1) := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp_all <;> norm_num

/-- Two of the three first coordinates that `diag(−1, −1, 1, …)` does not separate, `diag(1, −1, −1, …)` does. -/
lemma sep (i j : Fin (6 + 1)) (hij : i ≠ j) (hj : ¬3 ≤ j.val) (h1 : j.val < 2 ↔ i.val < 2) :
    ¬((j.val = 1 ∨ j.val = 2) ↔ (i.val = 1 ∨ i.val = 2)) := by
  revert i j
  decide

lemma zero_of_comm {x a b : ℂ} (h : x * a = b * x) (hab : a ≠ b) : x = 0 := by
  have h1 : (a - b) * x = 0 := by linear_combination h
  rcases mul_eq_zero.mp h1 with h2 | h2
  · exact absurd (sub_eq_zero.mp h2) hab
  · exact h2

/-- **`SO(3) ⊕ 1₄` has no centre**: an element commuting with the rotations by `π` about two axes is diagonal, with
the rotations by `π/2` its first three entries are equal, and a real `λ` with `λ² = λ³ = 1` is one. -/
theorem noCentreSO : CentrelessDoors.NoCentre gaugeSO := by
  intro z hz
  let w : GSO.El := z
  have hw : ∀ h : GSO.El, w * h = h * w := hz
  obtain ⟨u1, hu1⟩ := rot_memSO A star_A cube_A real_A A_E Real.pi
  obtain ⟨u2, hu2⟩ := rot_memSO C star_C cube_C real_C C_E Real.pi
  obtain ⟨u3, hu3⟩ := rot_memSO A star_A cube_A real_A A_E (Real.pi / 2)
  obtain ⟨u4, hu4⟩ := rot_memSO C star_C cube_C real_C C_E (Real.pi / 2)
  have c1 := comm_mat w hw u1
  have c2 := comm_mat w hw u2
  have c3 := comm_mat w hw u3
  have c4 := comm_mat w hw u4
  have hE : GSO.mat w * E = E := w.2.1.2
  have hr : IsReal (GSO.mat w) := w.2.1.1
  have hdet : (GSO.mat w).det = 1 := w.2.2
  have hu : GSO.mat w * star (GSO.mat w) = 1 := GSO.mat_mul_star w
  generalize hZ : GSO.mat w = Z at c1 c2 c3 c4 hE hr hdet hu
  rw [hu1, rot_A_pi] at c1
  rw [hu2, rot_C_pi] at c2
  rw [hu3] at c3
  rw [hu4] at c4
  have e1 : ∀ i j, Z i j * (if j.val < 2 then -1 else 1) = (if i.val < 2 then -1 else 1) * Z i j := by
    intro i j
    have := congrFun (congrFun c1 i) j
    simpa only [Matrix.mul_diagonal, Matrix.diagonal_mul] using this
  have e2 : ∀ i j, Z i j * (if j.val = 1 ∨ j.val = 2 then -1 else 1) =
      (if i.val = 1 ∨ i.val = 2 then -1 else 1) * Z i j := by
    intro i j
    have := congrFun (congrFun c2 i) j
    simpa only [Matrix.mul_diagonal, Matrix.diagonal_mul] using this
  have ecol : ∀ i j : Fin (6 + 1), 3 ≤ j.val → Z i j = if i = j then 1 else 0 := by
    intro i j hj
    have := congrFun (congrFun hE i) j
    simp only [E, Matrix.mul_diagonal, Matrix.diagonal_apply, hj, if_true, mul_one] at this
    rw [this]
    by_cases h : i = j
    · subst h; simp [hj]
    · simp [h]
  have hoff : ∀ i j : Fin (6 + 1), i ≠ j → Z i j = 0 := by
    intro i j hij
    by_cases hj : 3 ≤ j.val
    · rw [ecol i j hj, if_neg hij]
    · by_cases h1 : (j.val < 2 ↔ i.val < 2)
      · exact zero_of_comm (e2 i j) (ite_neg_one_ne (sep i j hij hj h1))
      · exact zero_of_comm (e1 i j) (ite_neg_one_ne h1)
  have hdiag : Z = Matrix.diagonal fun k => Z k k := by
    ext i j
    by_cases h : i = j
    · subst h; simp
    · rw [hoff i j h, Matrix.diagonal_apply_ne _ h]
  have hlast : ∀ k : Fin (6 + 1), 3 ≤ k.val → Z k k = 1 := fun k hk => by rw [ecol k k hk, if_pos rfl]
  have d01 : Z 0 0 = Z 1 1 := by
    have := congrFun (congrFun c3 0) 1
    rw [hdiag, Matrix.diagonal_mul, Matrix.mul_diagonal, rot_A_half_01] at this
    simpa using this
  have d12 : Z 1 1 = Z 2 2 := by
    have := congrFun (congrFun c4 1) 2
    rw [hdiag, Matrix.diagonal_mul, Matrix.mul_diagonal, rot_C_half_12] at this
    simpa using this
  have hzd : (fun k => Z k k) = fun k : Fin (6 + 1) => if k.val < 3 then Z 0 0 else 1 := by
    funext k
    fin_cases k <;> simp <;> first
      | exact d01.symm
      | exact (d01.trans d12).symm
      | exact hlast _ (by decide)
  have hsq : Z 0 0 * Z 0 0 = 1 := by
    have h1 := congrFun (congrFun hu 0) 0
    rw [hdiag] at h1
    simp only [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Pi.star_apply] at h1
    rwa [hr 0 0] at h1
  have hcube : Z 0 0 * (Z 0 0 * Z 0 0) = 1 := by
    rw [hdiag, hzd, Matrix.det_diagonal] at hdet
    simp [Fin.prod_univ_succ] at hdet
    linear_combination hdet
  have hone : Z 0 0 = 1 := by
    have : Z 0 0 * (Z 0 0 * Z 0 0) = Z 0 0 := by rw [hsq, mul_one]
    rw [← this, hcube]
  have hZ1 : Z = 1 := by
    rw [hdiag, hzd, hone]
    simp only [ite_self]
    exact Matrix.diagonal_one
  exact GSO.mat_injective (hZ.trans (hZ1.trans GSO.mat_one.symm))

end YangMills.Centreless

/-! ## The vortex doors at `SO(3) ⊕ 1₄` -/

namespace YangMills.CentrelessDoors

open YangMills.Centreless YangMills.VortexDecay

/-- **At every family of `SO(3) ⊕ 1₄`, the halves of `VortexDecay` are line A's start.** -/
theorem centreHalves_iff_torusStartSO (C : YM.Family gaugeSO.core) (o : YM.Extraction.Order) :
    (∃ D : CentreData gaugeSO, VortexArea C o D ∧ NoFluxDecay C o D) ↔ TorusStartAt C o :=
  centreHalves_iff_torusStart noCentreSO C o

/-- **`FamilyCentreHalves` gives line A's start along a family of `SO(3) ⊕ 1₄`** that their construction makes
(`YangMills.constructed`), so the door `VortexDecay.jointExistenceWithGap_of_halves` asks line A's start of that
family. -/
theorem torusStartSO_of_familyCentreHalves (h : FamilyCentreHalves) :
    ∃ (C : YM.Family gaugeSO.core) (o : YM.Extraction.Order), C.Makes ∧ TorusStartAt C o := by
  obtain ⟨C, -, hm, -, horders⟩ := YangMills.constructed.{0, 0} gaugeSO isSimpleSO 1 one_pos
  obtain ⟨q, S, F, -⟩ := horders fullOrder
  exact ⟨C, _, hm, torusStart_of_familyCentreHalves h isSimpleSO noCentreSO C hm _ S F⟩

/-- The same for `FluxTelescope.FamilyAreaStartHalves`. -/
theorem torusStartSO_of_areaStartHalves (h : FluxTelescope.FamilyAreaStartHalves) :
    ∃ (C : YM.Family gaugeSO.core) (o : YM.Extraction.Order), C.Makes ∧ TorusStartAt C o := by
  obtain ⟨C, -, hm, -, horders⟩ := YangMills.constructed.{0, 0} gaugeSO isSimpleSO 1 one_pos
  obtain ⟨q, S, F, -⟩ := horders fullOrder
  exact ⟨C, _, hm, torusStart_of_areaStartHalves h isSimpleSO noCentreSO C hm _ S F⟩

/-- The same for `SheetDoor.FamilyVortexTwistHalves`. -/
theorem torusStartSO_of_vortexTwistHalves (h : SheetDoor.FamilyVortexTwistHalves) :
    ∃ (C : YM.Family gaugeSO.core) (o : YM.Extraction.Order), C.Makes ∧ TorusStartAt C o := by
  obtain ⟨C, -, hm, -, horders⟩ := YangMills.constructed.{0, 0} gaugeSO isSimpleSO 1 one_pos
  obtain ⟨q, S, F, -⟩ := horders fullOrder
  exact ⟨C, _, hm, torusStart_of_vortexTwistHalves h isSimpleSO noCentreSO C hm _ S F⟩

/-- The same for `SheetDoor.FamilySheetPurityHalves`. -/
theorem torusStartSO_of_sheetPurityHalves (h : SheetDoor.FamilySheetPurityHalves) :
    ∃ (C : YM.Family gaugeSO.core) (o : YM.Extraction.Order), C.Makes ∧ TorusStartAt C o := by
  obtain ⟨C, -, hm, -, horders⟩ := YangMills.constructed.{0, 0} gaugeSO isSimpleSO 1 one_pos
  obtain ⟨q, S, F, -⟩ := horders fullOrder
  exact ⟨C, _, hm, torusStart_of_sheetPurityHalves h isSimpleSO noCentreSO C hm _ S F⟩

end YangMills.CentrelessDoors
