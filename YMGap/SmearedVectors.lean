import YMGap.LatticeContraction

/-!
# The vectors of smeared words, and the converse (2026-11-15)

`YMGap/LatticeContraction.lean` proves that the one-scale inequality on the lattice family gives the one-scale
inequality of the limit. This file proves the converse, so the two statements are equivalent for the submission's
construction, and the lattice statement follows from uniform clustering.

## The vectors

For a past test `W` (tokens `W.v`, a test function `W.f` supported at distinct points of positive time), the
vector of the smeared word in the Osterwalder–Schrader space of a chamber is the integral

  `smearedVec V W = ∫ W.f x • (vector of the word W.v at x) dx`.

The vector of a word is continuous in the positions (their `Work.B14.plant_cont`), so the integrand is continuous
with compact support. Then

* `inner_smearedVec`: `⟪smearedVec Q, smearedVec W⟫` is the smeared reflected pair of the table (`smearedPair`);
* `inner_omega_smearedVec`: `⟪Ω, smearedVec W⟫` is the smeared expectation (`smearedMean`);
* `E_smearedVec`: `e^{−sH} (smearedVec W) = smearedVec (shiftTest s W)`.

## The converse

* **`smeared_contraction_of_contractsAt`**: `ContractsAt V ℓ w` gives the smeared inequality at the time `2ℓ` with
  the factor `w²`.
* `latticeBlockContraction_of_smeared`: the smeared inequality gives the lattice inequality (the lattice
  quantities converge to the smeared ones, and the lattice statement allows any `ε > 0`).
* **`latticeBlockContraction_of_contractsAt`**, **`constructedLatticeContraction_of_block`**,
  **`constructedLatticeContraction_iff_block`**, **`constructedLatticeContraction_of_uniform`**.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills

open YM YM.Spec YM.OPE YM.OPE.Orbits YM.Boundary
open Function Set MeasureTheory Filter
open scoped Topology NNReal InnerProductSpace Matrix.Norms.Frobenius ComplexConjugate

/-! ### Inner products with integrals -/

section integrals

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E]

lemma inner_integral_right {f : α → E} (hf : Integrable f μ) (c : E) :
    inner ℂ c (∫ x, f x ∂μ) = ∫ x, inner ℂ c (f x) ∂μ :=
  ((innerSL ℂ c).integral_comp_comm hf).symm

lemma inner_integral_left {f : α → E} (hf : Integrable f μ) (c : E) :
    inner ℂ (∫ x, f x ∂μ) c = ∫ x, inner ℂ (f x) c ∂μ := by
  rw [← inner_conj_symm, inner_integral_right hf c, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  exact inner_conj_symm _ _

omit [CompleteSpace E] in
lemma inner_sum_smul_sum_smul {ι : Type*} [Fintype ι] (c : ι → ℂ) (x y : ι → E) :
    inner ℂ (∑ i, c i • x i) (∑ j, c j • y j) = ∑ i, ∑ j, star (c i) * c j * inner ℂ (x i) (y j) := by
  rw [sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_smul_left, inner_smul_right, starRingEnd_apply]
  ring

end integrals

/-! ### The vectors of smeared words -/

section vectors

open YM.Table YM.Table.Pairing YM.Word

variable {G : YM.Gauge} {C : YM.Family G} {S : YM.Table C.book} {V : YM.OS.Chamber S YM.timeAxis} {n : ℕ}

lemma isOpen_single (n : ℕ) : IsOpen {x : YM.Points n | single x YM.timeAxis} := by
  have h1 : IsOpen {x : YM.Points n | x ∈ YM.conf n} := YM.conf_open n
  have h2 : IsOpen {x : YM.Points n | YM.Points.allAbove YM.timeAxis 0 x} := by
    have he : {x : YM.Points n | YM.Points.allAbove YM.timeAxis 0 x}
        = ⋂ i : Fin n, {x : YM.Points n | 0 < x i YM.timeAxis} := by
      ext x
      simp [YM.Points.allAbove]
    rw [he]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (by fun_prop)
  exact h1.inter h2

lemma add_timeVec_apply (x : YM.Points n) (s : ℝ) (k : Fin n) :
    (x + timeVec n s) k = x k + s • YM.basis YM.timeAxis := rfl

lemma single_add_timeVec {x : YM.Points n} (h : single x YM.timeAxis) (s : ℝ≥0) :
    single (x + timeVec n s) YM.timeAxis := by
  refine ⟨fun i j hij => h.1 ?_, fun i => ?_⟩
  · have e : x i + (s : ℝ) • YM.basis YM.timeAxis = x j + (s : ℝ) • YM.basis YM.timeAxis := hij
    exact add_right_cancel e
  · have h2 : 0 < x i YM.timeAxis := h.2 i
    have e : (x + timeVec n s) i YM.timeAxis = x i YM.timeAxis + s := by
      rw [add_timeVec_apply]
      simp
    show 0 < (x + timeVec n s) i YM.timeAxis
    rw [e]
    have hs : (0 : ℝ) ≤ s := s.2
    linarith

lemma carry_realize (v : Fin n → C.book.Token) (x : YM.Points n) (s : ℝ) :
    carry (realize v x) (s • YM.basis YM.timeAxis) = realize v (x + timeVec n s) := by
  unfold carry realize
  rw [List.map_ofFn]
  rfl

open Classical in
/-- The vector of the word of tokens `v` at the configuration `x`; zero unless the points of `x` are distinct and
of positive time. -/
def wordVec (V : YM.OS.Chamber S YM.timeAxis) (v : Fin n → C.book.Token) (x : YM.Points n) : V.H :=
  if h : single x YM.timeAxis then V.GNS.plant ⟨realize v x, living v h⟩ else 0

lemma wordVec_of_single (v : Fin n → C.book.Token) {x : YM.Points n} (h : single x YM.timeAxis) :
    wordVec V v x = V.GNS.plant ⟨realize v x, living v h⟩ := dif_pos h

/-- The vector of a word is continuous in the positions (their `Work.B14.plant_cont`). -/
lemma continuousOn_wordVec (hs : S.Symmetric) (hsm : S.Smooth) (v : Fin n → C.book.Token) :
    ContinuousOn (wordVec V v) {x : YM.Points n | single x YM.timeAxis} := by
  rw [continuousOn_iff_continuous_restrict]
  have hc : Continuous fun x : {x : YM.Points n // single x YM.timeAxis} =>
      V.GNS.plant (YM.Work.B14.mkFuture (fun i => (v i).1) (x, fun i => (v i).2)) :=
    (YM.Work.B14.plant_cont V.GNS hs hsm (fun i => (v i).1)).comp (continuous_id.prodMk continuous_const)
  refine hc.congr fun x => ?_
  exact (wordVec_of_single v x.2).symm

/-- The integrand of the vector of a smeared word is continuous. -/
lemma continuous_smearedIntegrand (hs : S.Symmetric) (hsm : S.Smooth)
    (W : PastTest C.book YM.timeAxis) : Continuous fun x => W.f x • wordVec V W.v x := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  by_cases h : single x YM.timeAxis
  · exact W.f.continuous.continuousAt.smul
      ((continuousOn_wordVec hs hsm W.v x h).continuousAt ((isOpen_single W.n).mem_nhds h))
  · have he : ∀ᶠ y in 𝓝 x, y ∉ tsupport W.f :=
      (isClosed_tsupport _).isOpen_compl.mem_nhds (fun hx => h (stays W hx))
    refine continuousAt_const.congr (?_ : (fun _ => (0 : V.H)) =ᶠ[𝓝 x] fun y => W.f y • wordVec V W.v y)
    filter_upwards [he] with y hy
    rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]

lemma integrable_smearedIntegrand (hs : S.Symmetric) (hsm : S.Smooth)
    (W : PastTest C.book YM.timeAxis) : Integrable fun x => W.f x • wordVec V W.v x :=
  (continuous_smearedIntegrand hs hsm W).integrable_of_hasCompactSupport
    (W.f.hasCompactSupport.smul_right (f' := wordVec V W.v))

/-- **The vector of a smeared word.** -/
def smearedVec (V : YM.OS.Chamber S YM.timeAxis) (W : PastTest C.book YM.timeAxis) : V.H :=
  ∫ x, W.f x • wordVec V W.v x

/-- The vacuum component of the vector of a smeared word is the smeared expectation. -/
lemma inner_omega_smearedVec (hs : S.Symmetric) (hsm : S.Smooth) (W : PastTest C.book YM.timeAxis) :
    inner ℂ V.omega (smearedVec V W) = smearedMean S W := by
  unfold smearedVec smearedMean YM.Test.applyTo
  rw [inner_integral_right (integrable_smearedIntegrand hs hsm W)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  show inner ℂ V.omega (W.f x • wordVec V W.v x) = W.f x * S.read x W.v
  rw [inner_smul_right]
  by_cases h : single x YM.timeAxis
  · rw [wordVec_of_single _ h]
    congr 1
    exact (V.GNS.measure (YM.OS.air YM.timeAxis) ⟨realize W.v x, living W.v h⟩).trans (S.readAt W.v x)
  · have hz : W.f x = 0 := image_eq_zero_of_notMem_tsupport (fun hx => h (stays W hx))
    rw [hz, zero_mul, zero_mul]

/-- **The inner product of the vectors of two smeared words is the smeared reflected pair.** -/
lemma inner_smearedVec (hs : S.Symmetric) (hsm : S.Smooth) (Q W : PastTest C.book YM.timeAxis) :
    inner ℂ (smearedVec V Q) (smearedVec V W) = smearedPair S Q W := by
  have hQ := integrable_smearedIntegrand (V := V) hs hsm Q
  have hW := integrable_smearedIntegrand (V := V) hs hsm W
  have hp : ∫ z, S.smeared YM.timeAxis Q W z = ∫ y, ∫ x, S.smeared YM.timeAxis Q W (x, y) :=
    integral_prod_symm _ (pairedIntegrable S hs hsm Q W)
  unfold smearedPair
  rw [hp]
  unfold smearedVec
  rw [inner_integral_right hW]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  show inner ℂ (∫ x, Q.f x • wordVec V Q.v x) (W.f y • wordVec V W.v y)
    = ∫ x, S.smeared YM.timeAxis Q W (x, y)
  rw [inner_integral_left hQ]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  show inner ℂ (Q.f x • wordVec V Q.v x) (W.f y • wordVec V W.v y)
    = star (Q.f x) * W.f y * S.gram YM.timeAxis (realize Q.v x) (realize W.v y)
  rw [inner_smul_left, inner_smul_right, starRingEnd_apply]
  by_cases hx : single x YM.timeAxis
  · by_cases hy : single y YM.timeAxis
    · rw [wordVec_of_single _ hx, wordVec_of_single _ hy, V.GNS.measure]
      ring
    · have hz : W.f y = 0 := image_eq_zero_of_notMem_tsupport (fun h => hy (stays W h))
      rw [hz]
      ring
  · have hz : Q.f x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (stays Q h))
    rw [hz]
    simp

/-- **The heat semigroup moves the vector of a smeared word forward in time.** -/
lemma E_smearedVec (hs : S.Symmetric) (hsm : S.Smooth) (s : ℝ≥0) (W : PastTest C.book YM.timeAxis) :
    V.flow.E s (smearedVec V W) = smearedVec V (shiftTest s W) := by
  have hW := integrable_smearedIntegrand (V := V) hs hsm W
  unfold smearedVec
  rw [← (V.flow.E s).integral_comp_comm hW,
    ← integral_add_right_eq_self (fun z => (shiftTest s W).f z • wordVec V (shiftTest s W).v z)
      (timeVec W.n s)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  show V.flow.E s (W.f x • wordVec V W.v x)
    = (shiftTest s W).f (x + timeVec W.n s) • wordVec V W.v (x + timeVec W.n s)
  rw [shiftTest_f, add_sub_cancel_right, map_smul]
  by_cases hx : single x YM.timeAxis
  · congr 1
    rw [wordVec_of_single _ hx, wordVec_of_single _ (single_add_timeVec hx s), ← V.atBirth]
    congr 1
    exact Subtype.ext (carry_realize W.v x s)
  · have hz : W.f x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (stays W h))
    rw [hz, zero_smul, zero_smul]

/-! ### The norms of the component orthogonal to the vacuum -/

lemma norm_E_offVacuum_sq (hb : S.Basic) (ℓ : ℝ≥0) (v : V.H) :
    ‖V.flow.E ℓ (offVacuum V v)‖ ^ 2
      = (inner ℂ v (V.flow.E (ℓ + ℓ) v)).re - ‖inner ℂ V.omega v‖ ^ 2 := by
  have h1 : inner ℂ (V.flow.E ℓ (offVacuum V v)) (V.flow.E ℓ (offVacuum V v))
      = inner ℂ (offVacuum V v) (V.flow.E (ℓ + ℓ) (offVacuum V v)) := by
    rw [V.flow.swing, V.flow.time]
    rfl
  rw [inner_offVacuum_E hb, inner_self_eq_norm_sq_to_K] at h1
  have h2 := congrArg Complex.re h1
  simp only [Complex.sub_re] at h2
  rw [Complex.conj_mul'] at h2
  norm_cast at h2

lemma norm_offVacuum_sq (hb : S.Basic) (v : V.H) :
    ‖offVacuum V v‖ ^ 2 = (inner ℂ v v).re - ‖inner ℂ V.omega v‖ ^ 2 := by
  have h1 : inner ℂ (offVacuum V v) (offVacuum V v)
      = inner ℂ (offVacuum V v) (V.flow.E 0 (offVacuum V v)) := by
    rw [V.flow.eZero]
    rfl
  rw [inner_offVacuum_E hb, inner_self_eq_norm_sq_to_K, V.flow.eZero] at h1
  have h2 := congrArg Complex.re h1
  simp only [Complex.sub_re, ContinuousLinearMap.id_apply] at h2
  rw [Complex.conj_mul'] at h2
  norm_cast at h2

/-! ### The converse: the inequality of the limit gives the smeared inequality -/

/-- **The one-scale inequality of the limit gives the smeared inequality.** Apply it to the finite combination
of the vectors of the smeared words. -/
theorem smeared_contraction_of_contractsAt (hb : S.Basic) (hsm : S.Smooth) {ℓ : ℝ≥0} {w : ℝ}
    (hc : ContractsAt V ℓ w) {m : ℕ} (W : Fin m → PastTest C.book YM.timeAxis) (c : Fin m → ℂ) :
    (∑ i, ∑ j, star (c i) * c j * smearedPair S (W i) (shiftTest (ℓ + ℓ) (W j))).re
        - ‖∑ j, c j * smearedMean S (W j)‖ ^ 2
      ≤ w ^ 2 * ((∑ i, ∑ j, star (c i) * c j * smearedPair S (W i) (W j)).re
        - ‖∑ j, c j * smearedMean S (W j)‖ ^ 2) := by
  have hs := hb.toSymmetric
  obtain ⟨v, hv⟩ : ∃ v : V.H, v = ∑ i, c i • smearedVec V (W i) := ⟨_, rfl⟩
  have hEv : V.flow.E (ℓ + ℓ) v = ∑ j, c j • smearedVec V (shiftTest (ℓ + ℓ) (W j)) := by
    rw [hv]
    simp only [map_sum, map_smul, E_smearedVec hs hsm]
  have hA : inner ℂ v (V.flow.E (ℓ + ℓ) v)
      = ∑ i, ∑ j, star (c i) * c j * smearedPair S (W i) (shiftTest (ℓ + ℓ) (W j)) := by
    rw [hEv, hv, inner_sum_smul_sum_smul]
    simp only [inner_smearedVec hs hsm]
  have hB : inner ℂ v v = ∑ i, ∑ j, star (c i) * c j * smearedPair S (W i) (W j) := by
    rw [hv, inner_sum_smul_sum_smul]
    simp only [inner_smearedVec hs hsm]
  have hM : inner ℂ V.omega v = ∑ j, c j * smearedMean S (W j) := by
    rw [hv]
    simp only [inner_sum, inner_smul_right, inner_omega_smearedVec hs hsm]
  have h1 := hc (offVacuum V v) (inner_omega_offVacuum hb v)
  have h2 : ‖V.flow.E ℓ (offVacuum V v)‖ ^ 2 ≤ w ^ 2 * ‖offVacuum V v‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  rw [norm_E_offVacuum_sq hb, norm_offVacuum_sq hb, hA, hB, hM] at h2
  exact h2

end vectors

/-! ### The smeared inequality gives the lattice inequality -/

section lattice

variable {G : YM.Gauge} {C : YM.Family G} {S : YM.Table C.book} {f : YM.Extraction.Order}

/-- **The smeared inequality of the limit table gives the lattice inequality.** The lattice quantities converge
to the smeared ones, and the lattice statement allows any `ε > 0`. -/
theorem latticeBlockContraction_of_smeared (H : f.Ordered C S) (hs : S.Symmetric) (hsm : S.Smooth) {s : ℝ≥0}
    {κ : ℝ}
    (h : ∀ (m : ℕ) (W : Fin m → YM.Table.PastTest C.book YM.timeAxis) (c : Fin m → ℂ),
      (∑ i, ∑ j, star (c i) * c j * smearedPair S (W i) (shiftTest s (W j))).re
          - ‖∑ j, c j * smearedMean S (W j)‖ ^ 2
        ≤ κ * ((∑ i, ∑ j, star (c i) * c j * smearedPair S (W i) (W j)).re
          - ‖∑ j, c j * smearedMean S (W j)‖ ^ 2)) :
    LatticeBlockContraction C f s κ := by
  intro m W c ε hε
  have hA : Tendsto (fun x : ℕ × ℕ =>
      ∑ i, ∑ j, star (c i) * c j * latticePair C x.1 x.2 (W i) (shiftTest s (W j))) f.fuse
      (𝓝 (∑ i, ∑ j, star (c i) * c j * smearedPair S (W i) (shiftTest s (W j)))) :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      (tendsto_latticePair H hs hsm _ _).const_mul _
  have hB : Tendsto (fun x : ℕ × ℕ => ∑ i, ∑ j, star (c i) * c j * latticePair C x.1 x.2 (W i) (W j))
      f.fuse (𝓝 (∑ i, ∑ j, star (c i) * c j * smearedPair S (W i) (W j))) :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      (tendsto_latticePair H hs hsm _ _).const_mul _
  have hM : Tendsto (fun x : ℕ × ℕ => ∑ j, c j * latticeMean C x.1 x.2 (W j)) f.fuse
      (𝓝 (∑ j, c j * smearedMean S (W j))) :=
    tendsto_finsetSum _ fun j _ => (tendsto_latticeMean H _).const_mul _
  have hL := ((Complex.continuous_re.tendsto _).comp hA).sub (hM.norm.pow 2)
  have hR := (((Complex.continuous_re.tendsto _).comp hB).sub (hM.norm.pow 2)).const_mul κ
  have hlt : (∑ i, ∑ j, star (c i) * c j * smearedPair S (W i) (shiftTest s (W j))).re
        - ‖∑ j, c j * smearedMean S (W j)‖ ^ 2
      - κ * ((∑ i, ∑ j, star (c i) * c j * smearedPair S (W i) (W j)).re
        - ‖∑ j, c j * smearedMean S (W j)‖ ^ 2) < ε :=
    lt_of_le_of_lt (sub_nonpos.mpr (h m W c)) hε
  filter_upwards [(hL.sub hR).eventually (gt_mem_nhds hlt)] with x hx
  simp only [Function.comp_apply] at hx
  linarith

end lattice

/-! ### The equivalence for the submission's construction -/

section final

variable {g : GaugeGroup} {C : Family g.core} {p : Extraction.Order} {S : Table C.book}
variable (F : Final C p S)

/-- **The one-scale inequality of the limit gives the one-scale inequality on the lattice family.** -/
theorem latticeBlockContraction_of_contractsAt {ℓ : ℝ≥0} {w : ℝ}
    (hc : ContractsAt F.α.room ℓ w) : LatticeBlockContraction C p (ℓ + ℓ) (w ^ 2) :=
  latticeBlockContraction_of_smeared F.room.ordered F.room.kernel.laws.toSymmetric F.room.kernel.smooth
    fun _ W c => smeared_contraction_of_contractsAt F.room.kernel.laws F.room.kernel.smooth hc W c

end final

/-- The statement on the limit gives the statement on the lattice family. -/
theorem constructedLatticeContraction_of_block (h : ConstructedBlockContraction) :
    ConstructedLatticeContraction := by
  intro g hg
  obtain ⟨C, hreg, horders⟩ := h g hg
  refine ⟨C, hreg, fun p hp => ?_⟩
  obtain ⟨q, hq, o, S, F, Q, hT, ℓ, w, hℓ, hw1, hc⟩ := horders p hp
  have hc' : ContractsAt F.α.room ℓ (max w 0) := hc.mono (le_max_left _ _)
  have h0 : 0 ≤ max w 0 := le_max_right _ _
  have h1 : max w 0 < 1 := max_lt hw1 one_pos
  refine ⟨q, hq, o, S, F, Q, hT, ℓ, max w 0 ^ 2, hℓ, sq_nonneg _, by nlinarith,
    latticeBlockContraction_of_contractsAt F hc'⟩

/-- **The lattice statement and the statement on the limit are equivalent.** -/
theorem constructedLatticeContraction_iff_block :
    ConstructedLatticeContraction ↔ ConstructedBlockContraction :=
  ⟨constructedBlockContraction_of_lattice, constructedLatticeContraction_of_block⟩

/-- **Uniform clustering gives the one-scale inequality on the lattice family.** -/
theorem constructedLatticeContraction_of_uniform (h : ConstructedUniformClustering) :
    ConstructedLatticeContraction :=
  constructedLatticeContraction_of_block (constructedBlockContraction_of_uniform h)

end YangMills
