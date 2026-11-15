import YMGap.BlockContraction
import YM.Extraction.Harvest

/-!
# The one-scale inequality on the lattice family (2026-11-15)

`ContractsAt` (`YMGap/BlockContraction.lean`) is a statement about the limit: the heat semigroup of the
Osterwalder–Schrader space of the mixed table. This file states the same inequality on the Wilson lattice measures
of the family and proves that the lattice statement gives the limit statement, for the submission's construction.

## The lattice statement

A past test `W` (their `Table.PastTest`) is a word of tokens with a smooth compactly supported function of the
positions, supported at distinct points of positive Euclidean time. On the lattice `(N, p)` it gives the smeared
observable `F_W = a^{4n} Σ_r W.f(r) ∏ insertions at r` (their `stem`). For two past tests their library has

  `smears C N p (tied Q.v V.v) (withOther Q V) = ⟨ (θ F_Q)^* · F_V ⟩` under the Wilson law of the lattice `(N, p)`

(`YM.Extraction.Banks.at_cut`: the reflection form `form β (plane) (stem V) (stem Q)`), and `smears C N p W.v W.f`
is `⟨F_W⟩`. Here these are `latticePair C N p Q V` and `latticeMean C N p W`.

`LatticeBlockContraction C f s κ`: for every finite family of past tests `W i` and coefficients `c i`, with
`F = Σ c i · F_{W i}` and `F_s` the same with every test moved forward in time by `s`,

  `Re ⟨(θF)^* · F_s⟩ − |⟨F⟩|² ≤ κ · (Re ⟨(θF)^* · F⟩ − |⟨F⟩|²) + ε`

for every `ε > 0`, on all large volumes and, in each, all fine lattices (the order `f` of the construction). In the
reflection-positivity inner product of the lattice this says that moving forward by the physical time `s`
contracts the connected part by `κ`. When `s` is a multiple of the lattice spacing `a`, moving a smeared
observable forward by `s` is a translation by `s / a` lattice steps, the block size; that identification is not
proved here, and the statement is made with the moved test.

## What is here

* `shiftTest`: a past test moved forward in time.
* `latticePair`, `latticeMean`, `LatticeBlockContraction`.
* `tendsto_latticePair`, `tendsto_latticeMean`, **`smeared_contraction_of_lattice`**: the lattice inequality passes
  to the smeared correlations of the limit table (their `Ordered.reads`, `along`, `at_integral`).
* `Bulb.shift`, `tendsto_smeared_bulbs`, `tendsto_mean_bulb`: peaking the tests at a configuration (the argument
  of their `YM/Euclid/RPPeak.lean`, with the time shift).
* **`pointwise_contraction_of_smeared`**: the inequality for finite combinations of words.
* **`contractsAt_of_lattice`**: `LatticeBlockContraction C f s κ` gives `ContractsAt F.α.room (s/2) √κ`.
* `ConstructedLatticeContraction`, **`jointExistenceWithGap_of_latticeContraction`**: the terminal.

The converse, that the one-scale inequality of the limit (and so uniform clustering) gives the lattice statement,
is in `YMGap/SmearedVectors.lean`, with the vectors of smeared words in the Osterwalder–Schrader space.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills

open YM YM.Spec YM.OPE YM.OPE.Orbits YM.Boundary
open Function Set MeasureTheory Filter
open scoped Topology NNReal InnerProductSpace Matrix.Norms.Frobenius ComplexConjugate

/-! ### A past test moved forward in time -/

section tests

variable {G : YM.Gauge} {L : YM.Register G}

/-- The displacement of every point of a configuration by `s` in Euclidean time. -/
def timeVec (n : ℕ) (s : ℝ) : YM.Points n := YM.points fun _ => s • YM.basis YM.timeAxis

lemma timeVec_apply (n : ℕ) (s : ℝ) (i : Fin n) : timeVec n s i = s • YM.basis YM.timeAxis := rfl

lemma sub_timeVec_time {n : ℕ} (y : YM.Points n) (s : ℝ) (i : Fin n) :
    (y - timeVec n s) i YM.timeAxis = y i YM.timeAxis - s := by
  simp [timeVec]

/-- **A past test moved forward in time by `s ≥ 0`**: the same tokens, the function `y ↦ W.f (y − s e₀)`. -/
def shiftTest (s : ℝ≥0) (W : YM.Table.PastTest L YM.timeAxis) : YM.Table.PastTest L YM.timeAxis where
  n := W.n
  v := W.v
  f := ⟨fun y => W.f (y - timeVec W.n s), W.f.contDiff.comp (contDiff_id.sub contDiff_const),
    W.f.hasCompactSupport.comp_homeomorph (Homeomorph.subRight (timeVec W.n s)),
    fun y hy => by
      have h : y - timeVec W.n s ∈ tsupport W.f := tsupport_comp_subset_preimage W.f
        (continuous_id.sub (continuous_const (y := timeVec W.n (s : ℝ)))) hy
      have hc : y - timeVec W.n s ∈ YM.conf W.n := W.f.tsupport_subset h
      intro i j hij
      refine hc ?_
      show (y - timeVec W.n s) i = (y - timeVec W.n s) j
      rw [PiLp.sub_apply, PiLp.sub_apply, timeVec_apply, timeVec_apply]
      exact congrArg (· - (s : ℝ) • YM.basis YM.timeAxis) hij⟩
  past := fun y hy i => by
    have h : y - timeVec W.n s ∈ tsupport W.f := tsupport_comp_subset_preimage W.f
      (continuous_id.sub (continuous_const (y := timeVec W.n (s : ℝ)))) hy
    have hp : 0 < (y - timeVec W.n s) i YM.timeAxis := W.past _ h i
    rw [sub_timeVec_time] at hp
    have hs : (0 : ℝ) ≤ s := s.2
    linarith

@[simp] lemma shiftTest_n (s : ℝ≥0) (W : YM.Table.PastTest L YM.timeAxis) : (shiftTest s W).n = W.n := rfl
@[simp] lemma shiftTest_v (s : ℝ≥0) (W : YM.Table.PastTest L YM.timeAxis) : (shiftTest s W).v = W.v := rfl
lemma shiftTest_f (s : ℝ≥0) (W : YM.Table.PastTest L YM.timeAxis) (y : YM.Points W.n) :
    (shiftTest s W).f y = W.f (y - timeVec W.n s) := rfl

end tests

/-! ### The lattice inequality and its limit -/

section lattice

variable {G : YM.Gauge} {C : YM.Family G} {S : YM.Table C.book} {f : YM.Extraction.Order}

/-- The smeared reflected pair on the lattice `(N, p)`: `⟨(θ F_Q)^* · F_V⟩` under the Wilson law (their
`Banks.at_cut`). -/
def latticePair (C : YM.Family G) (N p : ℕ) (Q V : YM.Table.PastTest C.book YM.timeAxis) : ℂ :=
  YM.Extraction.Order.smears C N p (YM.Table.Pairing.tied Q.v V.v YM.timeAxis)
    (YM.Table.Pairing.withOther Q V)

/-- The smeared expectation on the lattice `(N, p)`: `⟨F_W⟩` under the Wilson law. -/
def latticeMean (C : YM.Family G) (N p : ℕ) (W : YM.Table.PastTest C.book YM.timeAxis) : ℂ :=
  YM.Extraction.Order.smears C N p W.v W.f

/-- **The one-scale inequality on the lattice family.** For every finite combination `F` of smeared words in the
future half-space, the connected reflection form of `F` with its translate forward by the physical time `s` is at
most `κ` times the connected reflection form of `F` with itself, up to any `ε > 0`, on all large volumes and, in
each, all fine lattices. -/
def LatticeBlockContraction (C : YM.Family G) (f : YM.Extraction.Order) (s : ℝ≥0) (κ : ℝ) : Prop :=
  ∀ (m : ℕ) (W : Fin m → YM.Table.PastTest C.book YM.timeAxis) (c : Fin m → ℂ) (ε : ℝ), 0 < ε →
    ∀ᶠ x in f.fuse,
      (∑ i, ∑ j, star (c i) * c j * latticePair C x.1 x.2 (W i) (shiftTest s (W j))).re
          - ‖∑ j, c j * latticeMean C x.1 x.2 (W j)‖ ^ 2
        ≤ κ * ((∑ i, ∑ j, star (c i) * c j * latticePair C x.1 x.2 (W i) (W j)).re
          - ‖∑ j, c j * latticeMean C x.1 x.2 (W j)‖ ^ 2) + ε

/-- The smeared reflected pair of the limit table. -/
def smearedPair (S : YM.Table C.book) (Q V : YM.Table.PastTest C.book YM.timeAxis) : ℂ :=
  ∫ z, S.smeared YM.timeAxis Q V z

/-- The smeared expectation of the limit table. -/
def smearedMean (S : YM.Table C.book) (W : YM.Table.PastTest C.book YM.timeAxis) : ℂ :=
  W.f.applyTo fun x => S.read x W.v

lemma tendsto_latticePair (H : f.Ordered C S) (hs : S.Symmetric) (hsm : S.Smooth)
    (Q V : YM.Table.PastTest C.book YM.timeAxis) :
    Tendsto (fun x : ℕ × ℕ => latticePair C x.1 x.2 Q V) f.fuse (𝓝 (smearedPair S Q V)) := by
  have h := YM.Extraction.Order.along
    (H.reads _ (YM.Table.Pairing.tied Q.v V.v YM.timeAxis) (YM.Table.Pairing.withOther Q V))
  rw [YM.Table.Pairing.at_integral S hs hsm] at h
  exact h

lemma tendsto_latticeMean (H : f.Ordered C S) (W : YM.Table.PastTest C.book YM.timeAxis) :
    Tendsto (fun x : ℕ × ℕ => latticeMean C x.1 x.2 W) f.fuse (𝓝 (smearedMean S W)) := by
  have h := YM.Extraction.Order.along (H.reads _ W.v W.f)
  exact h

/-- **The lattice inequality passes to the smeared correlations of the limit table.** -/
theorem smeared_contraction_of_lattice (H : f.Ordered C S) (hs : S.Symmetric) (hsm : S.Smooth) {s : ℝ≥0}
    {κ : ℝ} (h : LatticeBlockContraction C f s κ) {m : ℕ}
    (W : Fin m → YM.Table.PastTest C.book YM.timeAxis) (c : Fin m → ℂ) :
    (∑ i, ∑ j, star (c i) * c j * smearedPair S (W i) (shiftTest s (W j))).re
        - ‖∑ j, c j * smearedMean S (W j)‖ ^ 2
      ≤ κ * ((∑ i, ∑ j, star (c i) * c j * smearedPair S (W i) (W j)).re
        - ‖∑ j, c j * smearedMean S (W j)‖ ^ 2) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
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
  have hR := ((((Complex.continuous_re.tendsto _).comp hB).sub (hM.norm.pow 2)).const_mul κ).add_const ε
  exact le_of_tendsto_of_tendsto hL hR (h m W c ε hε)

end lattice

/-! ### Peaking the tests at a configuration -/

section peaking

open YM.Table YM.Table.Pairing YM.Word

variable {G : YM.Gauge} {L : YM.Register G} {n m : ℕ} {S : YM.Table L}

/-- The Gram kernel is continuous in the two configurations. This is `nearGram` of `YM/Euclid/RPPeak.lean` for
tokens and configurations given separately; the proof is theirs. -/
lemma continuousAt_gram (H : S.Symmetric) (hv : S.Smooth) (v : Fin n → L.Token) (v' : Fin m → L.Token)
    {x₀ : YM.Points n} {y₀ : YM.Points m} (hx : single x₀ YM.timeAxis) (hy : single y₀ YM.timeAxis) :
    ContinuousAt (fun z : YM.Points n × YM.Points m =>
      S.gram YM.timeAxis (realize v z.1) (realize v' z.2)) (x₀, y₀) := by
  let t : YM.Points n × YM.Points m := (x₀, y₀)
  let Cc := (pairIso YM.timeAxis (n := n) (m := m)).symm
  let V := tied v v' YM.timeAxis
  have he : ContinuousAt (fun z => S.read (Cc z) V) t :=
    ((S.smooth_read hv V).continuousOn (Cc t) (spans hx hy)).continuousAt
      ((YM.conf_open _).mem_nhds (spans hx hy)) |>.comp Cc.continuous.continuousAt
  refine he.congr ?_
  have hA {k : ℕ} (q : YM.Points k) (h : single q YM.timeAxis) :
      {x : YM.Points k | single x YM.timeAxis} ∈ 𝓝 q := by
    refine Eventually.and ((YM.conf_open k).mem_nhds h.1) ?_
    exact eventually_all.mpr (fun i => (show Continuous (fun q : YM.Points k => q i YM.timeAxis) from
      by fun_prop).continuousAt.preimage_mem_nhds (lt_mem_nhds (h.2 i)))
  filter_upwards [show {x : YM.Points n × YM.Points m | single x.1 YM.timeAxis ∧ single x.2 YM.timeAxis}
    ∈ 𝓝 t from mem_nhds_prod_iff.mpr ⟨_, hA _ hx, _, hA _ hy, fun _ hh => hh⟩] with z hz
  exact (displacement S H _ _ hz.1 hz.2).symm

/-- **Smeared pairs of peaked tests converge to the Gram kernel at the peaks.** This is `kernel` of
`YM/Euclid/RPPeak.lean` (private there) for tokens and configurations given separately; the proof is theirs. -/
theorem tendsto_smeared_bulbs (H : S.Symmetric) (hv : S.Smooth) (v : Fin n → L.Token) (v' : Fin m → L.Token)
    {x₀ : YM.Points n} {y₀ : YM.Points m} (hx : single x₀ YM.timeAxis) (hy : single y₀ YM.timeAxis)
    {B : ℕ → Bulb x₀ YM.timeAxis} {J : ℕ → Bulb y₀ YM.timeAxis}
    (he : Tendsto (fun i => (B i).bump.rOut) atTop (𝓝 0))
    (hd : Tendsto (fun i => (J i).bump.rOut) atTop (𝓝 0)) :
    Tendsto (fun i => ∫ z, S.smeared YM.timeAxis ((B i).tests v) ((J i).tests v') z) atTop
      (𝓝 (S.gram YM.timeAxis (realize v x₀) (realize v' y₀))) := by
  let X := YM.Points n × YM.Points m
  let w (i : ℕ) (q : X) := (B i).r q.1 * (J i).r q.2
  let F (r : X) := S.gram YM.timeAxis (realize v r.1) (realize v' r.2)
  let R := F (x₀, y₀)
  have hs i : ∀ z, S.smeared YM.timeAxis ((B i).tests v) ((J i).tests v') z = w i z • F z := by
    intro z
    change star (↑((B i).r z.1) : ℂ) * ↑((J i).r z.2) * _ = _
    simp [w, F, Bulb.tests, Complex.real_smul]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨r, hr, ht⟩ := Metric.continuousAt_iff.mp (continuousAt_gram H hv v v' hx hy) (ε / 2) (by linarith)
  filter_upwards [he.eventually (gt_mem_nhds hr), hd.eventually (gt_mem_nhds hr)] with i h h'
  let T := (B i).tests v
  let V := (J i).tests v'
  change dist (∫ z, S.smeared YM.timeAxis T V z) R < ε
  have hS (z : X) : S.smeared YM.timeAxis T V z = w i z • F z := hs i z
  have hB : Integrable (w i : X → ℝ) volume :=
    (B i).bump.integrable_normed.mul_prod (J i).bump.integrable_normed
  have ht' : ∫ z, w i z = 1 := by
    change (∫ z, w i z ∂(_ : Measure (YM.Points n × YM.Points m))) = _
    calc
      _ = (∫ z, (B i).r z) * (∫ z, (J i).r z) := integral_prod_mul ..
      _ = _ := by unfold Bulb.r; rw [(B i).bump.integral_normed, (J i).bump.integral_normed, mul_one]
  have hz (q : X) : 0 ≤ w i q := mul_nonneg ((B i).bump.nonneg_normed _) ((J i).bump.nonneg_normed _)
  rw [dist_eq_norm]
  let P := fun z : X => S.smeared YM.timeAxis T V z
  change ‖(∫ z, P z) - R‖ < ε
  have hh : Integrable P := pairedIntegrable S H hv T V
  calc
    _ = ‖∫ z, (P z - w i z • R)‖ := by
      rw [integral_sub hh (hB.smul_const _), integral_smul_const, ht', one_smul]
    _ ≤ ∫ z, ‖P z - w i z • R‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ z : X, w i z * (ε / 2) := by
      apply integral_mono (hh.sub (hB.smul_const R)).norm (hB.mul_const _)
      intro z
      change ‖P z - w i z • R‖ ≤ w i z * (ε / 2)
      rw [show P z = _ from hS z, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hz z)]
      by_cases he : w i z = 0
      · rw [he, zero_mul, zero_mul]
      have hp := (mul_ne_zero_iff.mp he).1
      have hq := (mul_ne_zero_iff.mp he).2
      have ha : dist z (x₀, y₀) < r := by
        rw [Prod.dist_eq]
        apply max_lt
        · apply lt_of_lt_of_le _ (le_of_lt h)
          exact Metric.mem_ball.mp ((B i).bump.support_normed_eq (μ := volume) ▸ hp)
        apply lt_of_lt_of_le _ (le_of_lt h')
        exact Metric.mem_ball.mp ((J i).bump.support_normed_eq (μ := volume) ▸ hq)
      exact mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact (ht ha).le) (hz z)
    _ < ε := by rw [integral_mul_const, ht', one_mul]; linarith

/-- **The smeared expectation of a peaked test converges to the value at the peak.** -/
theorem tendsto_mean_bulb {K : YM.Points n → ℂ} (hK : ContinuousOn K (YM.conf n)) (v : Fin n → L.Token)
    {x₀ : YM.Points n} (hx : single x₀ YM.timeAxis) {B : ℕ → Bulb x₀ YM.timeAxis}
    (he : Tendsto (fun i => (B i).bump.rOut) atTop (𝓝 0)) :
    Tendsto (fun i => ((B i).tests (L := L) v).f.applyTo K) atTop (𝓝 (K x₀)) := by
  have hcont : ContinuousAt K x₀ := (hK x₀ hx.1).continuousAt ((YM.conf_open n).mem_nhds hx.1)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨r, hr, ht⟩ := Metric.continuousAt_iff.mp hcont (ε / 2) (by linarith)
  filter_upwards [he.eventually (gt_mem_nhds hr)] with i h
  have hB : Integrable ((B i).r) volume := (B i).bump.integrable_normed
  have ht' : ∫ z, (B i).r z = 1 := (B i).bump.integral_normed
  have hz (z : YM.Points n) : 0 ≤ (B i).r z := (B i).bump.nonneg_normed _
  let P := fun z : YM.Points n => ((B i).tests (L := L) v).f z * K z
  have hP : Integrable P := YM.Test.smearing _ hK
  have hPz : ∀ z, P z = (B i).r z • K z := fun z => by
    change (↑((B i).r z) : ℂ) * K z = _
    rw [Complex.real_smul]
  rw [dist_eq_norm]
  change ‖(∫ z, P z) - K x₀‖ < ε
  calc ‖(∫ z, P z) - K x₀‖ = ‖∫ z, (P z - (B i).r z • K x₀)‖ := by
        rw [integral_sub hP (hB.smul_const _), integral_smul_const, ht', one_smul]
    _ ≤ ∫ z, ‖P z - (B i).r z • K x₀‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ z, (B i).r z * (ε / 2) := by
      apply integral_mono (hP.sub (hB.smul_const _)).norm (hB.mul_const _)
      intro z
      change ‖P z - (B i).r z • K x₀‖ ≤ (B i).r z * (ε / 2)
      rw [hPz, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hz z)]
      by_cases hzero : (B i).r z = 0
      · rw [hzero, zero_mul, zero_mul]
      have ha : dist z x₀ < r :=
        lt_of_lt_of_le (Metric.mem_ball.mp ((B i).bump.support_normed_eq (μ := volume) ▸ hzero)) h.le
      exact mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact (ht ha).le) (hz z)
    _ < ε := by rw [integral_mul_const, ht', one_mul]; linarith

/-- A bulb moved forward in time by `s`: the same radii about the moved centre. -/
def bulbShift {y₀ : YM.Points m} (J : Bulb y₀ YM.timeAxis) (s : ℝ≥0) :
    Bulb (y₀ + timeVec m s) YM.timeAxis where
  bump := ⟨J.bump.rIn, J.bump.rOut, J.bump.rIn_pos, J.bump.rIn_lt_rOut⟩
  active := by
    intro y hy
    rw [ContDiffBump.tsupport_eq, Metric.mem_closedBall, dist_eq_norm] at hy
    have hy' : y - timeVec m s ∈ tsupport J.bump := by
      rw [J.bump.tsupport_eq, Metric.mem_closedBall, dist_eq_norm]
      rwa [show y - timeVec m s - y₀ = y - (y₀ + timeVec m s) by abel]
    have hsing := J.active _ hy'
    refine ⟨fun i j hij => hsing.1 ?_, fun i => ?_⟩
    · show (y - timeVec m s) i = (y - timeVec m s) j
      rw [PiLp.sub_apply, PiLp.sub_apply, timeVec_apply, timeVec_apply]
      exact congrArg (· - (s : ℝ) • YM.basis YM.timeAxis) hij
    · have h2 : 0 < (y - timeVec m s) i YM.timeAxis := hsing.2 i
      rw [sub_timeVec_time] at h2
      have hs : (0 : ℝ) ≤ s := s.2
      show 0 < y i YM.timeAxis
      linarith

lemma bulbShift_bump {y₀ : YM.Points m} (J : Bulb y₀ YM.timeAxis) (s : ℝ≥0) (y : YM.Points m) :
    (bulbShift J s).bump y = J.bump (y - timeVec m s) := by
  rw [ContDiffBump.apply, ContDiffBump.apply]
  show (someContDiffBumpBase _).toFun (J.bump.rOut / J.bump.rIn)
      (J.bump.rIn⁻¹ • (y - (y₀ + timeVec m s)))
    = (someContDiffBumpBase _).toFun (J.bump.rOut / J.bump.rIn) (J.bump.rIn⁻¹ • (y - timeVec m s - y₀))
  rw [show y - (y₀ + timeVec m s) = y - timeVec m s - y₀ by abel]

lemma bulbShift_r {y₀ : YM.Points m} (J : Bulb y₀ YM.timeAxis) (s : ℝ≥0) (y : YM.Points m) :
    (bulbShift J s).r y = J.r (y - timeVec m s) := by
  have hint : ∫ x, (bulbShift J s).bump x = ∫ x, J.bump x := by
    simp_rw [bulbShift_bump]
    exact integral_sub_right_eq_self (fun x => J.bump x) (timeVec m s)
  unfold Bulb.r
  rw [ContDiffBump.normed_def, ContDiffBump.normed_def, bulbShift_bump, hint]

/-- The smeared pair with a shifted peaked test is the smeared pair with the test peaked at the shifted
configuration. -/
lemma smeared_shift_bulb (T : PastTest L YM.timeAxis) (v' : Fin m → L.Token) {y₀ : YM.Points m}
    (J : Bulb y₀ YM.timeAxis) (s : ℝ≥0) (z : YM.Points T.n × YM.Points m) :
    S.smeared YM.timeAxis T (shiftTest s (J.tests v')) z
      = S.smeared YM.timeAxis T ((bulbShift J s).tests v') z := by
  change star (T.f z.1) * (↑(J.r (z.2 - timeVec m s)) : ℂ) * _
    = star (T.f z.1) * (↑((bulbShift J s).r z.2) : ℂ) * _
  rw [bulbShift_r]
  rfl

end peaking

/-! ### From smeared correlations to words -/

section pointwise

open YM.Table YM.Table.Pairing YM.Word

variable {G : YM.Gauge} {C : YM.Family G} {S : YM.Table C.book}

/-- A word moved forward in time is the word of its tokens at the moved configuration. -/
lemma carry_eq_realize (u : C.book.Word) (s : ℝ) :
    carry u (s • YM.basis YM.timeAxis) = realize (tokens u) (positions u + timeVec u.length s) := by
  unfold carry realize
  have he : (List.ofFn u.get).map (fun q : C.book.Plant => (q.1 + s • YM.basis YM.timeAxis, q.2))
      = List.ofFn ((fun q : C.book.Plant => (q.1 + s • YM.basis YM.timeAxis, q.2)) ∘ u.get) :=
    List.map_ofFn
  rw [List.ofFn_get] at he
  exact he

/-- **The smeared inequality gives the inequality for finite combinations of words**, by peaking the tests at
the configurations of the words (the argument of their `at_point`, with the time shift). -/
theorem pointwise_contraction_of_smeared (hs : S.Symmetric) (hsm : S.Smooth) {s : ℝ≥0} {κ : ℝ}
    (h : ∀ (m : ℕ) (W : Fin m → PastTest C.book YM.timeAxis) (c : Fin m → ℂ),
      (∑ i, ∑ j, star (c i) * c j * smearedPair S (W i) (shiftTest s (W j))).re
          - ‖∑ j, c j * smearedMean S (W j)‖ ^ 2
        ≤ κ * ((∑ i, ∑ j, star (c i) * c j * smearedPair S (W i) (W j)).re
          - ‖∑ j, c j * smearedMean S (W j)‖ ^ 2))
    {m : ℕ} (u : Fin m → C.book.Word) (hu : ∀ i, Positive (u i) YM.timeAxis) (c : Fin m → ℂ) :
    (∑ i, ∑ j, star (c i) * c j
          * S.gram YM.timeAxis (u i) (carry (u j) ((s : ℝ) • YM.basis YM.timeAxis))).re
        - ‖∑ j, c j * S.expect (u j)‖ ^ 2
      ≤ κ * ((∑ i, ∑ j, star (c i) * c j * S.gram YM.timeAxis (u i) (u j)).re
        - ‖∑ j, c j * S.expect (u j)‖ ^ 2) := by
  choose B hB using fun i => Bulb.available (u i) (hu i)
  have hsing : ∀ i, single (positions (u i)) YM.timeAxis :=
    fun i => ⟨(hu i).1, fun k => (hu i).2 _ (List.get_mem ..)⟩
  let W (k : ℕ) (i : Fin m) : PastTest C.book YM.timeAxis := (B i k).tests (tokens (u i))
  have h1 : ∀ i j, Tendsto (fun k => smearedPair S (W k i) (W k j)) atTop
      (𝓝 (S.gram YM.timeAxis (u i) (u j))) := by
    intro i j
    have h0 := tendsto_smeared_bulbs hs hsm (tokens (u i)) (tokens (u j)) (hsing i) (hsing j) (hB i) (hB j)
    rwa [rebuilt, rebuilt] at h0
  have h2 : ∀ i j, Tendsto (fun k => smearedPair S (W k i) (shiftTest s (W k j))) atTop
      (𝓝 (S.gram YM.timeAxis (u i) (carry (u j) ((s : ℝ) • YM.basis YM.timeAxis)))) := by
    intro i j
    have hsing' : single (positions (u j) + timeVec (u j).length s) YM.timeAxis :=
      (bulbShift (B j 0) s).active _ (by
        rw [ContDiffBump.tsupport_eq]
        exact Metric.mem_closedBall_self (bulbShift (B j 0) s).bump.rOut_pos.le)
    have h0 := tendsto_smeared_bulbs hs hsm (tokens (u i)) (tokens (u j)) (hsing i) hsing'
      (B := fun k => B i k) (J := fun k => bulbShift (B j k) s) (hB i) (hB j)
    rw [rebuilt, ← carry_eq_realize] at h0
    refine h0.congr fun k => ?_
    exact integral_congr_ae (Eventually.of_forall fun z => (smeared_shift_bulb _ _ _ _ z).symm)
  have h3 : ∀ j, Tendsto (fun k => smearedMean S (W k j)) atTop (𝓝 (S.expect (u j))) := fun j =>
    tendsto_mean_bulb (S.smooth_read hsm (tokens (u j))).continuousOn (tokens (u j)) (hsing j) (hB j)
  have hA : Tendsto (fun k => ∑ i, ∑ j, star (c i) * c j * smearedPair S (W k i) (shiftTest s (W k j)))
      atTop (𝓝 (∑ i, ∑ j, star (c i) * c j
        * S.gram YM.timeAxis (u i) (carry (u j) ((s : ℝ) • YM.basis YM.timeAxis)))) :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => (h2 i j).const_mul _
  have hBt : Tendsto (fun k => ∑ i, ∑ j, star (c i) * c j * smearedPair S (W k i) (W k j)) atTop
      (𝓝 (∑ i, ∑ j, star (c i) * c j * S.gram YM.timeAxis (u i) (u j))) :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => (h1 i j).const_mul _
  have hM : Tendsto (fun k => ∑ j, c j * smearedMean S (W k j)) atTop (𝓝 (∑ j, c j * S.expect (u j))) :=
    tendsto_finsetSum _ fun j _ => (h3 j).const_mul _
  have hL := ((Complex.continuous_re.tendsto _).comp hA).sub (hM.norm.pow 2)
  have hR := (((Complex.continuous_re.tendsto _).comp hBt).sub (hM.norm.pow 2)).const_mul κ
  exact le_of_tendsto_of_tendsto' hL hR fun k => h m (W k) c

end pointwise

/-! ### The lattice inequality gives the one-scale inequality of the limit -/

section final

variable {g : GaugeGroup} {C : Family g.core} {p : Extraction.Order} {S : Table C.book}
variable (F : Final C p S)

/-- **The lattice inequality gives the one-scale inequality of the limit.** If the family satisfies the lattice
inequality at the physical time `2ℓ` with the factor `κ`, then in the Osterwalder–Schrader space of the mixed
table one step `e^{−ℓH}` contracts everything orthogonal to the vacuum by `√κ`. -/
theorem contractsAt_of_lattice {ℓ : ℝ≥0} {κ : ℝ} (hκ : 0 ≤ κ)
    (h : LatticeBlockContraction C p (ℓ + ℓ) κ) : ContractsAt F.α.room ℓ (Real.sqrt κ) := by
  have hb := F.room.kernel.laws
  have hs := hb.toSymmetric
  have hsm := F.room.kernel.smooth
  have hpt := fun (m : ℕ) => pointwise_contraction_of_smeared (m := m) hs hsm
    (fun m W c => smeared_contraction_of_lattice F.room.ordered hs hsm h W c)
  refine contractsAt_of_stems fun c => ?_
  -- the finite combination, indexed by `Fin m`
  let e := c.support.equivFin
  let b : Fin c.support.card → YM.OS.Future C.book YM.timeAxis := fun i => (e.symm i).val
  let d : Fin c.support.card → ℂ := fun i => c (b i)
  have hv : F.α.room.GNS.stems c = ∑ i, d i • F.α.room.GNS.plant (b i) := by
    have h1 : F.α.room.GNS.stems c = ∑ a ∈ c.support, c a • F.α.room.GNS.plant a := by
      unfold YM.Kernel.Gram.stems
      rw [Finsupp.linearCombination_apply, Finsupp.sum]
    rw [h1, ← Finset.sum_coe_sort c.support (fun a => c a • F.α.room.GNS.plant a)]
    exact (Equiv.sum_comp e.symm (fun a : c.support => c a • F.α.room.GNS.plant a)).symm
  -- the three sums
  have hpair : ∀ (t : ℝ≥0) i j, inner ℂ (F.α.room.GNS.plant (b i))
      (F.α.room.flow.E t (F.α.room.GNS.plant (b j)))
      = S.gram YM.timeAxis (b i).val (YM.Word.carry (b j).val ((t : ℝ) • YM.basis YM.timeAxis)) := by
    intro t i j
    rw [← F.α.room.atBirth, F.α.room.GNS.measure]
    rfl
  have hA : ∀ t : ℝ≥0, inner ℂ (F.α.room.GNS.stems c) (F.α.room.flow.E t (F.α.room.GNS.stems c))
      = ∑ i, ∑ j, star (d i) * d j
          * S.gram YM.timeAxis (b i).val (YM.Word.carry (b j).val ((t : ℝ) • YM.basis YM.timeAxis)) := by
    intro t
    rw [hv]
    simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right, hpair,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [starRingEnd_apply]
    ring
  have hM : inner ℂ F.α.room.omega (F.α.room.GNS.stems c) = ∑ j, d j * S.expect (b j).val := by
    rw [hv]
    simp only [inner_sum, inner_smul_right]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    exact F.α.room.GNS.measure (YM.OS.air YM.timeAxis) (b j)
  have hcarry0 : ∀ j, YM.Word.carry (b j).val (((0 : ℝ≥0) : ℝ) • YM.basis YM.timeAxis) = (b j).val := by
    intro j
    simp
  have hineq := hpt _ (fun i => (b i).val) (fun i => (b i).property) d
  -- the norms of the component orthogonal to the vacuum
  have hnormE : ‖F.α.room.flow.E ℓ (offVacuum F.α.room (F.α.room.GNS.stems c))‖ ^ 2
      = (inner ℂ (F.α.room.GNS.stems c) (F.α.room.flow.E (ℓ + ℓ) (F.α.room.GNS.stems c))).re
        - ‖inner ℂ F.α.room.omega (F.α.room.GNS.stems c)‖ ^ 2 := by
    have h1 : inner ℂ (F.α.room.flow.E ℓ (offVacuum F.α.room (F.α.room.GNS.stems c)))
        (F.α.room.flow.E ℓ (offVacuum F.α.room (F.α.room.GNS.stems c)))
        = inner ℂ (offVacuum F.α.room (F.α.room.GNS.stems c))
          (F.α.room.flow.E (ℓ + ℓ) (offVacuum F.α.room (F.α.room.GNS.stems c))) := by
      rw [F.α.room.flow.swing, F.α.room.flow.time]
      rfl
    rw [inner_offVacuum_E hb, inner_self_eq_norm_sq_to_K] at h1
    have h2 := congrArg Complex.re h1
    simp only [Complex.sub_re] at h2
    rw [Complex.conj_mul'] at h2
    norm_cast at h2
  have hnorm0 : ‖offVacuum F.α.room (F.α.room.GNS.stems c)‖ ^ 2
      = (inner ℂ (F.α.room.GNS.stems c) (F.α.room.flow.E 0 (F.α.room.GNS.stems c))).re
        - ‖inner ℂ F.α.room.omega (F.α.room.GNS.stems c)‖ ^ 2 := by
    have h1 : inner ℂ (offVacuum F.α.room (F.α.room.GNS.stems c))
        (offVacuum F.α.room (F.α.room.GNS.stems c))
        = inner ℂ (offVacuum F.α.room (F.α.room.GNS.stems c))
          (F.α.room.flow.E 0 (offVacuum F.α.room (F.α.room.GNS.stems c))) := by
      rw [F.α.room.flow.eZero]
      rfl
    rw [inner_offVacuum_E hb, inner_self_eq_norm_sq_to_K] at h1
    have h2 := congrArg Complex.re h1
    simp only [Complex.sub_re] at h2
    rw [Complex.conj_mul'] at h2
    norm_cast at h2
  have hsq : ‖F.α.room.flow.E ℓ (offVacuum F.α.room (F.α.room.GNS.stems c))‖ ^ 2
      ≤ κ * ‖offVacuum F.α.room (F.α.room.GNS.stems c)‖ ^ 2 := by
    rw [hnormE, hnorm0, hA, hA, hM]
    simp only [hcarry0]
    exact hineq
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg κ) (norm_nonneg _))).1 ?_
  rw [mul_pow, Real.sq_sqrt hκ]
  exact hsq

end final

/-! ### The terminal from the lattice inequality -/

/-- **The one-scale inequality on the lattice family, for the submission's construction (physics; open).** The
submission's existence theorem, in the form its construction gives it, with one addition: the Wilson lattice
measures of the family satisfy the one-scale inequality `LatticeBlockContraction` at some physical time `s > 0`
with some factor `κ < 1`. -/
def ConstructedLatticeContraction : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∃ C : Family g.core, WilsonRegularity (wilsonFamily C) ∧
    ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧
      ∃ (o : Extraction.Order) (S : Table C.book) (F : Final C o S)
        (Q : Reader F.sector.derivatives F.sector.turns F.room.kernel.spin),
        (hierarchy F Q).Properties (p ∘ q) ∧
          ∃ (ℓ : ℝ≥0) (κ : ℝ), 0 < ℓ ∧ 0 ≤ κ ∧ κ < 1 ∧ LatticeBlockContraction C o (ℓ + ℓ) κ

/-- The lattice statement gives the statement on the limit. -/
theorem constructedBlockContraction_of_lattice (h : ConstructedLatticeContraction) :
    ConstructedBlockContraction := by
  intro g hg
  obtain ⟨C, hreg, horders⟩ := h g hg
  refine ⟨C, hreg, fun p hp => ?_⟩
  obtain ⟨q, hq, o, S, F, Q, hT, ℓ, κ, hℓ, hκ0, hκ1, hc⟩ := horders p hp
  refine ⟨q, hq, o, S, F, Q, hT, ℓ, Real.sqrt κ, hℓ, ?_, contractsAt_of_lattice F hκ0 hc⟩
  calc Real.sqrt κ < Real.sqrt 1 := Real.sqrt_lt_sqrt hκ0 hκ1
    _ = 1 := Real.sqrt_one

/-- **The terminal from the one-scale inequality on the lattice family.** -/
theorem jointExistenceWithGap_of_latticeContraction (h : ConstructedLatticeContraction) :
    JointExistenceWithGap :=
  jointExistenceWithGap_of_blockContraction (constructedBlockContraction_of_lattice h)

end YangMills
