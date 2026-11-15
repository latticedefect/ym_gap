import YMGap.KreinPencil
import YMGap.SmearedVectors

/-!
# The area statement on two copies of Wilson's law (2026-11-15)

`YMGap/KreinPencil.lean` proves that the one-scale inequality of the limit, `ContractsAt V ℓ w`, is contraction of
the Gram determinant of every pair of vectors: positivity of the pencil of two copies on their antisymmetric part,
where there is no vacuum. This file puts that statement on the Wilson lattice measures.

Take two finite combinations `F = Σ c_i W_i` and `G = Σ d_j W'_j` of smeared words in the future half-space, and
write `⟨A; B⟩_s` for the reflected pair `⟨(θA)^* B_s⟩` under the Wilson law, `B_s` being `B` moved forward in time
by `s`. The quantity

  `Re⟨F; F⟩_s · Re⟨G; G⟩_s − |⟨F; G⟩_s|²`

is the reflected pair, on two independent copies of the Wilson law, of the antisymmetrised observable
`(F ⊗ G − G ⊗ F)/√2` with its translate (the two copies are independent, so the expectation of a product of one
observable of each copy is the product of the expectations; that identity is the reason for the definition and is
not formalised here, the definition is the product form). The **lattice area statement**
`LatticeAreaContraction C f s κ` says: this quantity at separation `s` is at most `κ` times its value at separation
zero, up to any `ε > 0`, on all large volumes and all fine lattices of the family. No expectation value is
subtracted and `F`, `G` are arbitrary.

* `latticeAreaContraction_of_contractsAt`: the one-scale inequality of the limit gives the lattice area statement
  at `s = 2ℓ`, `κ = w²`.
* **`contractsAt_of_latticeArea`**: the lattice area statement gives the one-scale inequality of the limit. The
  proof takes the constant observable (the empty word, whose vector is the vacuum) for `G`.
* `ConstructedLatticeArea`, **`jointExistenceWithGap_of_latticeArea`**: the terminal from the area statement on
  the lattice family.

In the thesis's words this is the pencil's positivity on the swap-odd sector of the double copy
(rh-lean's `RH.LocalWeil.pen_frickeOdd_nonneg` is the single-copy statement), and the 2×2 minors of the transfer
kernel (the Plücker relations of `OAI/Bridge/Corner.lean`, `collective_plucker`, which hold exactly when the
kernel has rank one). Nothing here proves the statement.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills

open YM YM.Spec YM.OPE YM.OPE.Orbits YM.Boundary
open Function Set MeasureTheory Filter
open scoped Topology NNReal InnerProductSpace Matrix.Norms.Frobenius ComplexConjugate

/-! ### The area of three pairings -/

/-- `Re a · Re b − |x|²`: with `a = ⟪u, u⟫`, `b = ⟪v, v⟫`, `x = ⟪u, v⟫` it is the Gram determinant of `u`, `v`. -/
def areaOf (a b x : ℂ) : ℝ := a.re * b.re - ‖x‖ ^ 2

lemma tendsto_areaOf {α : Type*} {l : Filter α} {a b x : α → ℂ} {a₀ b₀ x₀ : ℂ} (ha : Tendsto a l (𝓝 a₀))
    (hb : Tendsto b l (𝓝 b₀)) (hx : Tendsto x l (𝓝 x₀)) :
    Tendsto (fun k => areaOf (a k) (b k) (x k)) l (𝓝 (areaOf a₀ b₀ x₀)) := by
  unfold areaOf
  exact (((Complex.continuous_re.tendsto _).comp ha).mul ((Complex.continuous_re.tendsto _).comp hb)).sub
    (hx.norm.pow 2)

section gram

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

lemma gramDet_eq_areaOf (u v : E) : gramDet u v = areaOf (inner ℂ u u) (inner ℂ v v) (inner ℂ u v) := by
  unfold gramDet areaOf
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
  norm_cast

lemma inner_sum_smul_sum_smul₂ {ι κ : Type*} [Fintype ι] [Fintype κ] (c : ι → ℂ) (d : κ → ℂ) (x : ι → E)
    (y : κ → E) :
    inner ℂ (∑ i, c i • x i) (∑ j, d j • y j) = ∑ i, ∑ j, star (c i) * d j * inner ℂ (x i) (y j) := by
  rw [sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_smul_left, inner_smul_right, starRingEnd_apply]
  ring

end gram

/-! ### The statement on the lattice and on the limit table -/

section lattice

variable {G : YM.Gauge} {C : YM.Family G} {S : YM.Table C.book} {f : YM.Extraction.Order}

/-- The reflected pair of two finite combinations of smeared words on the lattice `(N, p)`. -/
def latticeForm (C : YM.Family G) (N p : ℕ) {m n : ℕ} (W : Fin m → YM.Table.PastTest C.book YM.timeAxis)
    (V : Fin n → YM.Table.PastTest C.book YM.timeAxis) (c : Fin m → ℂ) (d : Fin n → ℂ) : ℂ :=
  ∑ i, ∑ j, star (c i) * d j * latticePair C N p (W i) (V j)

/-- The smeared reflected pair of two finite combinations, for the limit table. -/
def smearedForm (S : YM.Table C.book) {m n : ℕ} (W : Fin m → YM.Table.PastTest C.book YM.timeAxis)
    (V : Fin n → YM.Table.PastTest C.book YM.timeAxis) (c : Fin m → ℂ) (d : Fin n → ℂ) : ℂ :=
  ∑ i, ∑ j, star (c i) * d j * smearedPair S (W i) (V j)

/-- **The area statement on the lattice family.** For two finite combinations `F = Σ c_i W_i`, `G = Σ d_j W'_j`
of smeared words in the future half-space: the reflected pair, on two independent copies of the Wilson law, of the
antisymmetrised product of `F` and `G` with its translate forward by the physical time `s` is at most `κ` times
the pair at separation zero, up to any `ε > 0`, on all large volumes and, in each, all fine lattices. Only
reflected two-point pairs of one copy enter, as products; no expectation value. -/
def LatticeAreaContraction (C : YM.Family G) (f : YM.Extraction.Order) (s : ℝ≥0) (κ : ℝ) : Prop :=
  ∀ (m n : ℕ) (W : Fin m → YM.Table.PastTest C.book YM.timeAxis)
    (W' : Fin n → YM.Table.PastTest C.book YM.timeAxis) (c : Fin m → ℂ) (d : Fin n → ℂ) (ε : ℝ), 0 < ε →
    ∀ᶠ x in f.fuse,
      areaOf (latticeForm C x.1 x.2 W (fun j => shiftTest s (W j)) c c)
          (latticeForm C x.1 x.2 W' (fun j => shiftTest s (W' j)) d d)
          (latticeForm C x.1 x.2 W (fun j => shiftTest s (W' j)) c d)
        ≤ κ * areaOf (latticeForm C x.1 x.2 W W c c) (latticeForm C x.1 x.2 W' W' d d)
          (latticeForm C x.1 x.2 W W' c d) + ε

/-- The area statement for the smeared correlations of a table. -/
def SmearedAreaContraction (S : YM.Table C.book) (s : ℝ≥0) (κ : ℝ) : Prop :=
  ∀ (m n : ℕ) (W : Fin m → YM.Table.PastTest C.book YM.timeAxis)
    (W' : Fin n → YM.Table.PastTest C.book YM.timeAxis) (c : Fin m → ℂ) (d : Fin n → ℂ),
    areaOf (smearedForm S W (fun j => shiftTest s (W j)) c c)
        (smearedForm S W' (fun j => shiftTest s (W' j)) d d)
        (smearedForm S W (fun j => shiftTest s (W' j)) c d)
      ≤ κ * areaOf (smearedForm S W W c c) (smearedForm S W' W' d d) (smearedForm S W W' c d)

lemma tendsto_latticeForm (H : f.Ordered C S) (hs : S.Symmetric) (hsm : S.Smooth) {m n : ℕ}
    (W : Fin m → YM.Table.PastTest C.book YM.timeAxis) (V : Fin n → YM.Table.PastTest C.book YM.timeAxis)
    (c : Fin m → ℂ) (d : Fin n → ℂ) :
    Tendsto (fun x : ℕ × ℕ => latticeForm C x.1 x.2 W V c d) f.fuse (𝓝 (smearedForm S W V c d)) := by
  unfold latticeForm smearedForm
  exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
    (tendsto_latticePair H hs hsm _ _).const_mul _

/-- **The lattice area statement passes to the smeared correlations of the limit table.** -/
theorem smearedArea_of_lattice (H : f.Ordered C S) (hs : S.Symmetric) (hsm : S.Smooth) {s : ℝ≥0} {κ : ℝ}
    (h : LatticeAreaContraction C f s κ) : SmearedAreaContraction S s κ := by
  intro m n W W' c d
  have hL := tendsto_areaOf (tendsto_latticeForm H hs hsm W (fun j => shiftTest s (W j)) c c)
    (tendsto_latticeForm H hs hsm W' (fun j => shiftTest s (W' j)) d d)
    (tendsto_latticeForm H hs hsm W (fun j => shiftTest s (W' j)) c d)
  have hR := (tendsto_areaOf (tendsto_latticeForm H hs hsm W W c c) (tendsto_latticeForm H hs hsm W' W' d d)
    (tendsto_latticeForm H hs hsm W W' c d)).const_mul κ
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h1 := le_of_tendsto (hL.sub hR) (b := ε) (by
    filter_upwards [h m n W W' c d ε hε] with x hx
    linarith)
  linarith

/-- **The smeared area statement of the limit table gives the lattice area statement.** -/
theorem latticeArea_of_smeared (H : f.Ordered C S) (hs : S.Symmetric) (hsm : S.Smooth) {s : ℝ≥0} {κ : ℝ}
    (h : SmearedAreaContraction S s κ) : LatticeAreaContraction C f s κ := by
  intro m n W W' c d ε hε
  have hL := tendsto_areaOf (tendsto_latticeForm H hs hsm W (fun j => shiftTest s (W j)) c c)
    (tendsto_latticeForm H hs hsm W' (fun j => shiftTest s (W' j)) d d)
    (tendsto_latticeForm H hs hsm W (fun j => shiftTest s (W' j)) c d)
  have hR := (tendsto_areaOf (tendsto_latticeForm H hs hsm W W c c) (tendsto_latticeForm H hs hsm W' W' d d)
    (tendsto_latticeForm H hs hsm W W' c d)).const_mul κ
  have hlt : areaOf (smearedForm S W (fun j => shiftTest s (W j)) c c)
        (smearedForm S W' (fun j => shiftTest s (W' j)) d d)
        (smearedForm S W (fun j => shiftTest s (W' j)) c d)
      - κ * areaOf (smearedForm S W W c c) (smearedForm S W' W' d d) (smearedForm S W W' c d) < ε :=
    lt_of_le_of_lt (sub_nonpos.mpr (h m n W W' c d)) hε
  filter_upwards [(hL.sub hR).eventually (gt_mem_nhds hlt)] with x hx
  linarith

end lattice

/-! ### From the chamber to the smeared correlations -/

section vectors

open YM.Table YM.Table.Pairing YM.Word

variable {G : YM.Gauge} {C : YM.Family G} {S : YM.Table C.book} {V : YM.OS.Chamber S YM.timeAxis}

/-- The vector of a finite combination of smeared words. -/
def comboVec (V : YM.OS.Chamber S YM.timeAxis) {m : ℕ} (W : Fin m → PastTest C.book YM.timeAxis)
    (c : Fin m → ℂ) : V.H :=
  ∑ i, c i • smearedVec V (W i)

lemma inner_comboVec (hs : S.Symmetric) (hsm : S.Smooth) {m n : ℕ} (W : Fin m → PastTest C.book YM.timeAxis)
    (W' : Fin n → PastTest C.book YM.timeAxis) (c : Fin m → ℂ) (d : Fin n → ℂ) :
    inner ℂ (comboVec V W c) (comboVec V W' d) = smearedForm S W W' c d := by
  unfold comboVec smearedForm
  rw [inner_sum_smul_sum_smul₂]
  simp only [inner_smearedVec hs hsm]

lemma inner_comboVec_E (hs : S.Symmetric) (hsm : S.Smooth) (t : ℝ≥0) {m n : ℕ}
    (W : Fin m → PastTest C.book YM.timeAxis) (W' : Fin n → PastTest C.book YM.timeAxis) (c : Fin m → ℂ)
    (d : Fin n → ℂ) :
    inner ℂ (comboVec V W c) (V.flow.E t (comboVec V W' d))
      = smearedForm S W (fun j => shiftTest t (W' j)) c d := by
  have hE : V.flow.E t (comboVec V W' d) = comboVec V (fun j => shiftTest t (W' j)) d := by
    unfold comboVec
    simp only [map_sum, map_smul, E_smearedVec hs hsm]
  rw [hE, inner_comboVec hs hsm]

/-- The Gram determinant after one transfer step, in pairings at time `2ℓ`. -/
lemma gramDet_E_eq (ℓ : ℝ≥0) (u v : V.H) :
    gramDet (V.flow.E ℓ u) (V.flow.E ℓ v)
      = areaOf (inner ℂ u (V.flow.E (ℓ + ℓ) u)) (inner ℂ v (V.flow.E (ℓ + ℓ) v))
          (inner ℂ u (V.flow.E (ℓ + ℓ) v)) := by
  have h : ∀ a b : V.H, inner ℂ (V.flow.E ℓ a) (V.flow.E ℓ b) = inner ℂ a (V.flow.E (ℓ + ℓ) b) := by
    intro a b
    rw [V.flow.swing, V.flow.time]
    rfl
  rw [gramDet_eq_areaOf, h, h, h]

/-- **The one-scale inequality of a chamber gives the smeared area statement of its table**, at the time `2ℓ`. -/
theorem smearedArea_of_contractsAt (hb : S.Basic) (hsm : S.Smooth) {ℓ : ℝ≥0} {w : ℝ}
    (hc : ContractsAt V ℓ w) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) : SmearedAreaContraction S (ℓ + ℓ) (w ^ 2) := by
  have hs := hb.toSymmetric
  intro m n W W' c d
  have h := gramDet_E_le hb hc hw0 hw1 (comboVec V W c) (comboVec V W' d)
  rw [gramDet_E_eq, gramDet_eq_areaOf, inner_comboVec_E hs hsm, inner_comboVec_E hs hsm,
    inner_comboVec_E hs hsm, inner_comboVec hs hsm, inner_comboVec hs hsm, inner_comboVec hs hsm] at h
  exact h

/-- The area of a vector with the vacuum is the squared norm of its component off the vacuum. -/
lemma gramDet_omega_right (hb : S.Basic) (z : V.H) : gramDet z V.omega = ‖offVacuum V z‖ ^ 2 := by
  have hnorm : ‖V.omega‖ = 1 := YM.OS.nil_norm V.GNS hb
  have h := norm_sq_omega_add hb (inner ℂ V.omega z) (offVacuum V z) (inner_omega_offVacuum hb z)
  rw [omega_smul_add_offVacuum] at h
  unfold gramDet
  rw [hnorm, norm_inner_symm, h]
  ring

/-! ### From smeared correlations to words -/

/-- The reflected pair of two finite combinations of words, the second moved forward in time by `t`. -/
def wordForm (S : YM.Table C.book) {m n : ℕ} (u : Fin m → C.book.Word) (u' : Fin n → C.book.Word) (t : ℝ≥0)
    (c : Fin m → ℂ) (d : Fin n → ℂ) : ℂ :=
  ∑ i, ∑ j, star (c i) * d j * S.gram YM.timeAxis (u i) (carry (u' j) ((t : ℝ) • YM.basis YM.timeAxis))

/-- The reflected pair of two finite combinations of words. -/
def wordForm₀ (S : YM.Table C.book) {m n : ℕ} (u : Fin m → C.book.Word) (u' : Fin n → C.book.Word)
    (c : Fin m → ℂ) (d : Fin n → ℂ) : ℂ :=
  ∑ i, ∑ j, star (c i) * d j * S.gram YM.timeAxis (u i) (u' j)

/-- **The smeared area statement gives the area statement for finite combinations of words**, by peaking the
tests at the configurations of the words. -/
theorem pointwise_area_of_smeared (hs : S.Symmetric) (hsm : S.Smooth) {s : ℝ≥0} {κ : ℝ}
    (h : SmearedAreaContraction S s κ) {m n : ℕ} (u : Fin m → C.book.Word) (u' : Fin n → C.book.Word)
    (hu : ∀ i, Positive (u i) YM.timeAxis) (hu' : ∀ i, Positive (u' i) YM.timeAxis) (c : Fin m → ℂ)
    (d : Fin n → ℂ) :
    areaOf (wordForm S u u s c c) (wordForm S u' u' s d d) (wordForm S u u' s c d)
      ≤ κ * areaOf (wordForm₀ S u u c c) (wordForm₀ S u' u' d d) (wordForm₀ S u u' c d) := by
  choose B hB using fun i => Bulb.available (u i) (hu i)
  choose B' hB' using fun i => Bulb.available (u' i) (hu' i)
  have hsing : ∀ i, single (positions (u i)) YM.timeAxis :=
    fun i => ⟨(hu i).1, fun k => (hu i).2 _ (List.get_mem ..)⟩
  have hsing' : ∀ i, single (positions (u' i)) YM.timeAxis :=
    fun i => ⟨(hu' i).1, fun k => (hu' i).2 _ (List.get_mem ..)⟩
  let W (k : ℕ) (i : Fin m) : PastTest C.book YM.timeAxis := (B i k).tests (tokens (u i))
  let W' (k : ℕ) (i : Fin n) : PastTest C.book YM.timeAxis := (B' i k).tests (tokens (u' i))
  -- unshifted pairs
  have p00 : ∀ i j, Tendsto (fun k => smearedPair S (W k i) (W k j)) atTop
      (𝓝 (S.gram YM.timeAxis (u i) (u j))) := by
    intro i j
    have h0 := tendsto_smeared_bulbs hs hsm (tokens (u i)) (tokens (u j)) (hsing i) (hsing j) (hB i) (hB j)
    rwa [rebuilt, rebuilt] at h0
  have p11 : ∀ i j, Tendsto (fun k => smearedPair S (W' k i) (W' k j)) atTop
      (𝓝 (S.gram YM.timeAxis (u' i) (u' j))) := by
    intro i j
    have h0 := tendsto_smeared_bulbs hs hsm (tokens (u' i)) (tokens (u' j)) (hsing' i) (hsing' j) (hB' i)
      (hB' j)
    rwa [rebuilt, rebuilt] at h0
  have p01 : ∀ i j, Tendsto (fun k => smearedPair S (W k i) (W' k j)) atTop
      (𝓝 (S.gram YM.timeAxis (u i) (u' j))) := by
    intro i j
    have h0 := tendsto_smeared_bulbs hs hsm (tokens (u i)) (tokens (u' j)) (hsing i) (hsing' j) (hB i) (hB' j)
    rwa [rebuilt, rebuilt] at h0
  -- shifted pairs
  have q00 : ∀ i j, Tendsto (fun k => smearedPair S (W k i) (shiftTest s (W k j))) atTop
      (𝓝 (S.gram YM.timeAxis (u i) (carry (u j) ((s : ℝ) • YM.basis YM.timeAxis)))) := by
    intro i j
    have hsh : single (positions (u j) + timeVec (u j).length s) YM.timeAxis :=
      (bulbShift (B j 0) s).active _ (by
        rw [ContDiffBump.tsupport_eq]
        exact Metric.mem_closedBall_self (bulbShift (B j 0) s).bump.rOut_pos.le)
    have h0 := tendsto_smeared_bulbs hs hsm (tokens (u i)) (tokens (u j)) (hsing i) hsh
      (B := fun k => B i k) (J := fun k => bulbShift (B j k) s) (hB i) (hB j)
    rw [rebuilt, ← carry_eq_realize] at h0
    refine h0.congr fun k => ?_
    exact integral_congr_ae (Eventually.of_forall fun z => (smeared_shift_bulb _ _ _ _ z).symm)
  have q11 : ∀ i j, Tendsto (fun k => smearedPair S (W' k i) (shiftTest s (W' k j))) atTop
      (𝓝 (S.gram YM.timeAxis (u' i) (carry (u' j) ((s : ℝ) • YM.basis YM.timeAxis)))) := by
    intro i j
    have hsh : single (positions (u' j) + timeVec (u' j).length s) YM.timeAxis :=
      (bulbShift (B' j 0) s).active _ (by
        rw [ContDiffBump.tsupport_eq]
        exact Metric.mem_closedBall_self (bulbShift (B' j 0) s).bump.rOut_pos.le)
    have h0 := tendsto_smeared_bulbs hs hsm (tokens (u' i)) (tokens (u' j)) (hsing' i) hsh
      (B := fun k => B' i k) (J := fun k => bulbShift (B' j k) s) (hB' i) (hB' j)
    rw [rebuilt, ← carry_eq_realize] at h0
    refine h0.congr fun k => ?_
    exact integral_congr_ae (Eventually.of_forall fun z => (smeared_shift_bulb _ _ _ _ z).symm)
  have q01 : ∀ i j, Tendsto (fun k => smearedPair S (W k i) (shiftTest s (W' k j))) atTop
      (𝓝 (S.gram YM.timeAxis (u i) (carry (u' j) ((s : ℝ) • YM.basis YM.timeAxis)))) := by
    intro i j
    have hsh : single (positions (u' j) + timeVec (u' j).length s) YM.timeAxis :=
      (bulbShift (B' j 0) s).active _ (by
        rw [ContDiffBump.tsupport_eq]
        exact Metric.mem_closedBall_self (bulbShift (B' j 0) s).bump.rOut_pos.le)
    have h0 := tendsto_smeared_bulbs hs hsm (tokens (u i)) (tokens (u' j)) (hsing i) hsh
      (B := fun k => B i k) (J := fun k => bulbShift (B' j k) s) (hB i) (hB' j)
    rw [rebuilt, ← carry_eq_realize] at h0
    refine h0.congr fun k => ?_
    exact integral_congr_ae (Eventually.of_forall fun z => (smeared_shift_bulb _ _ _ _ z).symm)
  -- the forms
  have F00 : ∀ a b : Fin m → ℂ, Tendsto (fun k => smearedForm S (W k) (W k) a b) atTop
      (𝓝 (wordForm₀ S u u a b)) := fun a b => by
    unfold smearedForm wordForm₀
    exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => (p00 i j).const_mul _
  have F11 : ∀ a b : Fin n → ℂ, Tendsto (fun k => smearedForm S (W' k) (W' k) a b) atTop
      (𝓝 (wordForm₀ S u' u' a b)) := fun a b => by
    unfold smearedForm wordForm₀
    exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => (p11 i j).const_mul _
  have F01 : ∀ (a : Fin m → ℂ) (b : Fin n → ℂ), Tendsto (fun k => smearedForm S (W k) (W' k) a b) atTop
      (𝓝 (wordForm₀ S u u' a b)) := fun a b => by
    unfold smearedForm wordForm₀
    exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => (p01 i j).const_mul _
  have G00 : ∀ a b : Fin m → ℂ,
      Tendsto (fun k => smearedForm S (W k) (fun j => shiftTest s (W k j)) a b) atTop
        (𝓝 (wordForm S u u s a b)) := fun a b => by
    unfold smearedForm wordForm
    exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => (q00 i j).const_mul _
  have G11 : ∀ a b : Fin n → ℂ,
      Tendsto (fun k => smearedForm S (W' k) (fun j => shiftTest s (W' k j)) a b) atTop
        (𝓝 (wordForm S u' u' s a b)) := fun a b => by
    unfold smearedForm wordForm
    exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => (q11 i j).const_mul _
  have G01 : ∀ (a : Fin m → ℂ) (b : Fin n → ℂ),
      Tendsto (fun k => smearedForm S (W k) (fun j => shiftTest s (W' k j)) a b) atTop
        (𝓝 (wordForm S u u' s a b)) := fun a b => by
    unfold smearedForm wordForm
    exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => (q01 i j).const_mul _
  exact le_of_tendsto_of_tendsto' (tendsto_areaOf (G00 c c) (G11 d d) (G01 c d))
    ((tendsto_areaOf (F00 c c) (F11 d d) (F01 c d)).const_mul κ) fun k => h m n (W k) (W' k) c d

end vectors

/-! ### The equivalence for the submission's construction -/

section final

variable {g : GaugeGroup} {C : Family g.core} {p : Extraction.Order} {S : Table C.book}
variable (F : Final C p S)

/-- **The one-scale inequality of the limit gives the area statement on the lattice family.** -/
theorem latticeAreaContraction_of_contractsAt {ℓ : ℝ≥0} {w : ℝ} (hc : ContractsAt F.α.room ℓ w)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) : LatticeAreaContraction C p (ℓ + ℓ) (w ^ 2) :=
  latticeArea_of_smeared F.room.ordered F.room.kernel.laws.toSymmetric F.room.kernel.smooth
    (smearedArea_of_contractsAt F.room.kernel.laws F.room.kernel.smooth hc hw0 hw1)

/-- **The area statement on the lattice family gives the one-scale inequality of the limit.** Apply it to a
finite combination of words and the empty word, whose vector is the vacuum. -/
theorem contractsAt_of_latticeArea {ℓ : ℝ≥0} {κ : ℝ} (hκ : 0 ≤ κ)
    (h : LatticeAreaContraction C p (ℓ + ℓ) κ) : ContractsAt F.α.room ℓ (Real.sqrt κ) := by
  have hb := F.room.kernel.laws
  have hs := hb.toSymmetric
  have hsm := F.room.kernel.smooth
  have hpt := fun (m n : ℕ) => pointwise_area_of_smeared (m := m) (n := n) hs hsm
    (smearedArea_of_lattice F.room.ordered hs hsm h)
  have hpair : ∀ (t : ℝ≥0) (x y : YM.OS.Future C.book YM.timeAxis),
      inner ℂ (F.α.room.GNS.plant x) (F.α.room.flow.E t (F.α.room.GNS.plant y))
        = S.gram YM.timeAxis x.val (YM.Word.carry y.val ((t : ℝ) • YM.basis YM.timeAxis)) := by
    intro t x y
    rw [← F.α.room.atBirth, F.α.room.GNS.measure]
    rfl
  have hpair0 : ∀ (x y : YM.OS.Future C.book YM.timeAxis),
      inner ℂ (F.α.room.GNS.plant x) (F.α.room.GNS.plant y) = S.gram YM.timeAxis x.val y.val :=
    fun x y => F.α.room.GNS.measure x y
  -- pairings of two finite combinations of plants
  have key : ∀ {m n : ℕ} (x : Fin m → YM.OS.Future C.book YM.timeAxis)
      (y : Fin n → YM.OS.Future C.book YM.timeAxis) (a : Fin m → ℂ) (b : Fin n → ℂ) (t : ℝ≥0),
      inner ℂ (∑ i, a i • F.α.room.GNS.plant (x i))
          (F.α.room.flow.E t (∑ j, b j • F.α.room.GNS.plant (y j)))
        = wordForm S (fun i => (x i).val) (fun j => (y j).val) t a b := by
    intro m n x y a b t
    unfold wordForm
    simp only [map_sum, map_smul]
    rw [inner_sum_smul_sum_smul₂]
    simp only [hpair]
  have key0 : ∀ {m n : ℕ} (x : Fin m → YM.OS.Future C.book YM.timeAxis)
      (y : Fin n → YM.OS.Future C.book YM.timeAxis) (a : Fin m → ℂ) (b : Fin n → ℂ),
      inner ℂ (∑ i, a i • F.α.room.GNS.plant (x i)) (∑ j, b j • F.α.room.GNS.plant (y j))
        = wordForm₀ S (fun i => (x i).val) (fun j => (y j).val) a b := by
    intro m n x y a b
    unfold wordForm₀
    rw [inner_sum_smul_sum_smul₂]
    simp only [hpair0]
  refine contractsAt_of_stems fun c => ?_
  let e := c.support.equivFin
  let b : Fin c.support.card → YM.OS.Future C.book YM.timeAxis := fun i => (e.symm i).val
  let d : Fin c.support.card → ℂ := fun i => c (b i)
  have hv : F.α.room.GNS.stems c = ∑ i, d i • F.α.room.GNS.plant (b i) := by
    have h1 : F.α.room.GNS.stems c = ∑ a ∈ c.support, c a • F.α.room.GNS.plant a := by
      unfold YM.Kernel.Gram.stems
      rw [Finsupp.linearCombination_apply, Finsupp.sum]
    rw [h1, ← Finset.sum_coe_sort c.support (fun a => c a • F.α.room.GNS.plant a)]
    exact (Equiv.sum_comp e.symm (fun a : c.support => c a • F.α.room.GNS.plant a)).symm
  -- the vacuum as the combination of the empty word
  let a : Fin 1 → YM.OS.Future C.book YM.timeAxis := fun _ => YM.OS.air YM.timeAxis
  let o : Fin 1 → ℂ := fun _ => 1
  have hΩ : F.α.room.omega = ∑ j, o j • F.α.room.GNS.plant (a j) := by
    simp only [Finset.univ_unique, Finset.sum_singleton, o, a, one_smul]
    rfl
  have hineq := hpt _ _ (fun i => (b i).val) (fun j => (a j).val) (fun i => (b i).property)
    (fun j => (a j).property) d o
  rw [← key b b d d, ← key a a o o, ← key b a d o, ← key0 b b d d, ← key0 a a o o, ← key0 b a d o, ← hv, ← hΩ,
    ← gramDet_E_eq, ← gramDet_eq_areaOf, E_omega, gramDet_omega_right hb, gramDet_omega_right hb,
    ← E_offVacuum] at hineq
  have h2 : ‖F.α.room.flow.E ℓ (offVacuum F.α.room (F.α.room.GNS.stems c))‖ ^ 2
      ≤ (Real.sqrt κ * ‖offVacuum F.α.room (F.α.room.GNS.stems c)‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hκ]
    exact hineq
  exact (abs_le_of_sq_le_sq' h2 (mul_nonneg (Real.sqrt_nonneg κ) (norm_nonneg _))).2

end final

/-! ### The terminal -/

/-- **The area statement on the lattice family, for the submission's construction (physics; open).** The
submission's existence theorem, in the form its construction gives it, with one addition: on two independent
copies of the Wilson lattice measures of the family, the antisymmetrised reflected pair at some physical time
`2ℓ > 0` is at most `κ < 1` times the pair at separation zero (`LatticeAreaContraction`). -/
def ConstructedLatticeArea : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∃ C : Family g.core, WilsonRegularity (wilsonFamily C) ∧
    ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧
      ∃ (o : Extraction.Order) (S : Table C.book) (F : Final C o S)
        (Q : Reader F.sector.derivatives F.sector.turns F.room.kernel.spin),
        (hierarchy F Q).Properties (p ∘ q) ∧
          ∃ (ℓ : ℝ≥0) (κ : ℝ), 0 < ℓ ∧ 0 ≤ κ ∧ κ < 1 ∧ LatticeAreaContraction C o (ℓ + ℓ) κ

/-- The lattice area statement gives the one-scale statement on the limit. -/
theorem constructedBlockContraction_of_latticeArea (h : ConstructedLatticeArea) :
    ConstructedBlockContraction := by
  intro g hg
  obtain ⟨C, hreg, horders⟩ := h g hg
  refine ⟨C, hreg, fun p hp => ?_⟩
  obtain ⟨q, hq, o, S, F, Q, hT, ℓ, κ, hℓ, hκ0, hκ1, hc⟩ := horders p hp
  refine ⟨q, hq, o, S, F, Q, hT, ℓ, Real.sqrt κ, hℓ, ?_, contractsAt_of_latticeArea F hκ0 hc⟩
  calc Real.sqrt κ < Real.sqrt 1 := Real.sqrt_lt_sqrt hκ0 hκ1
    _ = 1 := Real.sqrt_one

/-- The one-scale statement on the limit gives the lattice area statement. -/
theorem constructedLatticeArea_of_block (h : ConstructedBlockContraction) : ConstructedLatticeArea := by
  intro g hg
  obtain ⟨C, hreg, horders⟩ := h g hg
  refine ⟨C, hreg, fun p hp => ?_⟩
  obtain ⟨q, hq, o, S, F, Q, hT, ℓ, w, hℓ, hw1, hc⟩ := horders p hp
  have hc' : ContractsAt F.α.room ℓ (max w 0) := hc.mono (le_max_left _ _)
  have hlt : max w 0 < 1 := max_lt hw1 one_pos
  refine ⟨q, hq, o, S, F, Q, hT, ℓ, max w 0 ^ 2, hℓ, sq_nonneg _, ?_,
    latticeAreaContraction_of_contractsAt F hc' (le_max_right _ _) hlt.le⟩
  calc max w 0 ^ 2 = max w 0 * max w 0 := sq _
    _ ≤ max w 0 * 1 := mul_le_mul_of_nonneg_left hlt.le (le_max_right _ _)
    _ < 1 := by rw [mul_one]; exact hlt

/-- The area statement on the lattice family is the one-scale statement. -/
theorem constructedLatticeArea_iff_block : ConstructedLatticeArea ↔ ConstructedBlockContraction :=
  ⟨constructedBlockContraction_of_latticeArea, constructedLatticeArea_of_block⟩

/-- **The terminal from the area statement on two copies of Wilson's law.** -/
theorem jointExistenceWithGap_of_latticeArea (h : ConstructedLatticeArea) : JointExistenceWithGap :=
  jointExistenceWithGap_of_blockContraction (constructedBlockContraction_of_latticeArea h)

end YangMills
