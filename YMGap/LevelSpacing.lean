import YMGap.ReferenceLevel

/-!
# Where their multi-insertion descent can stop: the spacing of a group across the levels

(2026-11-22, Tom: "The spacing first", the third open piece of `DescentLocal` after `QuietReadout`.)

**The question.** `ProjectedLocality.DescentLocal` asks the conditional expectations of a group of insertions at the
reference level `0`, for groups of every physical shape `(M, η)`, `η > 0`. For their insertions the descent is exact
through their `Rolling` (`condDown_modeReadout`), and their `rolling` builds a `Rolling` from the cutoff `N` down to a
level `i` only if, among other things, the points of the group are `Spaced` at every level `m` from `i` to `N`: two
distinct points at lattice separation (sup norm on the torus of level `m`) at least `coverSize m ²`, where
`coverSize m = ⌈(log β̂ m)²⌉` and `β̂ m = bar + slope · log (den m)` (their `Calendar`). Their own `sectioning` gives
`Locale`, the other per-level hypothesis, only for all levels from some level on.

**What is proved.**
* `separation_embed`: their embedding of a coarse site in the next finer lattice multiplies separations exactly by the
  block factor (`lift_embed`; their `Corona.below` is the inequality one way).
* `separation_chain`: along a chain of sites embedded level by level, `sep_N · den m = sep_m · den N`.
* `norm_place_le`: the physical distance is at most `2 · mesh · (lattice separation)` (four axes, `ℓ²` against sup).
* **`coverSize_sq_le`**: for every `c > 0`, `coverSize m ² ≤ c · den m` for all large `m`. `coverSize m ²` is of order
  `(log log den m)⁴` (their `delayed`: `1 < β̂ m`; Mathlib's `isLittleO_pow_log_id_atTop`).
* **`spaced_of_separated`**: for every `η > 0` there is a level `j₀` such that, for every `j ≥ j₀`, every cutoff
  `j + k` and every group of points carried from the level-`j` lattice to the finest one by their embeddings (the
  form `OnLevel` and their `rolling` ask), with distinct points at physical distance at least `η` at the finest level,
  the group is `Spaced` at every level from `j` to `j + k`. This is the hypothesis `hh` of their `rolling`.
* **`rolling_of_separated`**: so their `Rolling` exists from the cutoff down to every such `j`, given the remaining
  hypotheses of their `rolling` (`C.ref d ≤ j`, `Locale` at the levels, `Mint` at the cutoff).
* `not_spaced_of_lt`: two distinct points at lattice separation below `coverSize m ²` at level `m` are not spaced.

**What it says about `DescentLocal`.** At level `0` the mesh is `1` (`den 0 = 1`) and `coverSize 0 = ⌈(log bar)²⌉`:
their descent reaches the reference level only for groups whose points are at sup-distance at least `⌈(log bar)²⌉²`
there, a large physical distance at weak coupling, while `DescentLocal` asks every `η > 0`. For a group of physical
separation `η` the descent stops at a level `j₀(η)`, finer as `η` shrinks (`spaced_of_separated` gives one such level;
its insertions of degree `d` also need `C.ref d ≤ j`). So the readouts can serve `DescentLocal` only restated at the
levels `j ≥ j₀(shape)`, which is the form `ProjectedDecay` (one level per shape) and `ProjectedDecayOn` (every level
from some `j₀` on) already have. With the level moved, the slab gap `ReferenceSlabClusters` is needed at level `j₀(η)`
instead of `0`, at arbitrarily fine levels as `η → 0` with one rate: that is the record's `LevelTransfer` (clustering
at level `0` gives clustering at every level), open. Not done here: the level-`j` form of `projectedDecay_of_slab`.

**Corrected the same day** (`LevelLocality`, `TwoStageDescent`). Level `0` is out of reach of their `Rolling` alone,
not of the descent: `DescentLocal` at level `0` splits into their `Rolling` from the cutoff to `j₀(η)` and the descent
of the readout from `j₀` to `0` (`TwoStageDescent.condDown_insertions_split`). That keeps the level-`0` door and asks
less than moving the slab gap to level `j₀`: by `covariance_descent`, `LevelTransfer` asks both the locality of the
descent and the conditional decay between the levels, for every local observable.
-/

set_option autoImplicit false
noncomputable section

namespace YangMills.LevelSpacing
open YM YM.Lattice YM.RG Filter

/-! ## 1. Separations under their embedding -/

/-- **Their embedding multiplies separations by the block factor**, exactly. -/
theorem separation_embed {c f : Side} (q : Ratio c f) (x y : Site c) :
    separation (q.embed x) (q.embed y) = q.count.val * separation x y := by
  unfold separation
  rw [← q.root_embed, ← q.root_embed, ← map_sub, q.root_embed]
  unfold pdist
  rw [q.lift_embed]
  simp only [Pi.smul_apply, nsmul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast]
  exact (Finset.apply_sup_eq_sup_comp_of_linearOrder (fun t : ℕ => q.count.val * t)
    (fun a b h => Nat.mul_le_mul_left _ h) (by simp)).symm

variable {G : Gauge}

/-- **Along a chain of embedded sites the separations scale with the denominators**: from level `m` to level `N`,
`sep_N · den m = sep_m · den N`. -/
theorem separation_chain (C : YM.Family G) {p j k : ℕ} {V : Type} (o : ∀ m, V → Site (C.side m p))
    (hz : ∀ m, j ≤ m → m < j + k → ∀ x, (C.path.levels.clock.op m p).ratio.embed (o m x) = o (m + 1) x)
    (x y : V) {m : ℕ} (hjm : j ≤ m) :
    ∀ N, m ≤ N → N ≤ j + k →
      separation (o N x) (o N y) * (C.S.denominator m).val
        = separation (o m x) (o m y) * (C.S.denominator N).val := by
  intro N hmN
  induction N, hmN using Nat.le_induction with
  | base => intro _; rfl
  | succ N hmN ih =>
    intro hN
    have h1 := ih (by omega)
    have hc : (C.path.levels.clock.op N p).ratio.count = C.S.block N := rfl
    have hd : C.S.denominator (N + 1) = C.S.denominator N * C.S.block N := rfl
    rw [← hz N (by omega) (by omega) x, ← hz N (by omega) (by omega) y, separation_embed, hc, hd,
      PNat.mul_coe]
    calc (C.S.block N).val * separation (o N x) (o N y) * (C.S.denominator m).val
        = (C.S.block N).val * (separation (o N x) (o N y) * (C.S.denominator m).val) := by ring
      _ = (C.S.block N).val * (separation (o m x) (o m y) * (C.S.denominator N).val) := by rw [h1]
      _ = separation (o m x) (o m y) * ((C.S.denominator N).val * (C.S.block N).val) := by ring

/-! ## 2. The cover size grows slower than the denominator -/

/-- **The square of the cover size is eventually below any multiple of the denominator.** `coverSize m` is
`⌈(log β̂ m)²⌉` with `β̂ m = bar + slope · log (den m)`, so its square is of order `(log log den m)⁴`. -/
theorem coverSize_sq_le (S : Calendar G) (hd : ∀ m, 1 < S.hatBeta m) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ m in atTop, ((S.coverSize m : ℕ) : ℝ) ^ 2 ≤ c * ((S.schedule.denominator m).val : ℝ) := by
  set A := S.bar + |G.slopeConstant| with hA
  have hA0 : 0 < A := add_pos_of_pos_of_nonneg S.bar_pos (abs_nonneg _)
  set ε := c / (16 * (A ^ 2 + 1) ^ 2) with hε
  have hε0 : 0 < ε := by positivity
  have hD : Tendsto (fun m => ((S.schedule.denominator m).val : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp S.schedule.den_strict.tendsto_atTop
  have hlo := (Real.isLittleO_pow_log_id_atTop (n := 4)).def hε0
  filter_upwards [hD.eventually hlo, hD.eventually_ge_atTop (Real.exp 1)] with m hm he
  set D := ((S.schedule.denominator m).val : ℝ) with hD_def
  have hD0 : 0 < D := (Real.exp_pos 1).trans_le he
  have hL1 : 1 ≤ Real.log D := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) he
  have hL0 : 0 ≤ Real.log D := zero_le_one.trans hL1
  -- the coupling is at most `A log D`
  have hβ : S.hatBeta m ≤ A * Real.log D := by
    have hs : S.schedule.scale m = Real.log D := by
      unfold Schedule.scale Schedule.a
      rw [inv_inv]
    unfold Calendar.hatBeta
    rw [hs, hA, add_mul]
    have h1 : S.bar ≤ S.bar * Real.log D := le_mul_of_one_le_right S.bar_pos.le hL1
    have h2 : G.slopeConstant * Real.log D ≤ |G.slopeConstant| * Real.log D :=
      mul_le_mul_of_nonneg_right (le_abs_self _) hL0
    linarith
  have hb1 := hd m
  have hlog0 : 0 < Real.log (S.hatBeta m) := Real.log_pos hb1
  have hlogle : Real.log (S.hatBeta m) ≤ S.hatBeta m := by
    have := Real.log_le_sub_one_of_pos (zero_lt_one.trans hb1)
    linarith
  -- the cover size is at most `(A² + 1) (log D)²`
  have hcs : ((S.coverSize m : ℕ) : ℝ) ≤ (A ^ 2 + 1) * Real.log D ^ 2 := by
    have h1 : ((S.coverSize m : ℕ) : ℝ) ≤ Real.log (S.hatBeta m) ^ 2 + 1 :=
      (Nat.ceil_lt_add_one (sq_nonneg _)).le
    have h2 : Real.log (S.hatBeta m) ^ 2 ≤ (A * Real.log D) ^ 2 :=
      pow_le_pow_left₀ hlog0.le (hlogle.trans hβ) 2
    have h3 : (1 : ℝ) ≤ Real.log D ^ 2 := by nlinarith
    nlinarith
  have hcs0 : (0 : ℝ) ≤ ((S.coverSize m : ℕ) : ℝ) := Nat.cast_nonneg _
  -- the little-o bound at `D`
  have hm' : Real.log D ^ 4 ≤ ε * D := by
    have h := hm
    simp only [id] at h
    rwa [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hD0.le] at h
  have hsq : ((S.coverSize m : ℕ) : ℝ) ^ 2 ≤ (A ^ 2 + 1) ^ 2 * Real.log D ^ 4 := by
    have := pow_le_pow_left₀ hcs0 hcs 2
    calc ((S.coverSize m : ℕ) : ℝ) ^ 2 ≤ ((A ^ 2 + 1) * Real.log D ^ 2) ^ 2 := this
      _ = (A ^ 2 + 1) ^ 2 * Real.log D ^ 4 := by ring
  have hA1 : 0 < (A ^ 2 + 1) ^ 2 := by positivity
  calc ((S.coverSize m : ℕ) : ℝ) ^ 2 ≤ (A ^ 2 + 1) ^ 2 * Real.log D ^ 4 := hsq
    _ ≤ (A ^ 2 + 1) ^ 2 * (ε * D) := mul_le_mul_of_nonneg_left hm' hA1.le
    _ = c * D / 16 := by rw [hε]; field_simp
    _ ≤ c * D := by nlinarith [mul_pos hc hD0]

/-! ## 3. Physical distance against lattice separation -/

variable {g : GaugeGroup}

/-- **The physical distance is at most twice the mesh times the lattice separation** (four axes). -/
theorem norm_place_le (C : YM.Family g.core) (N p : ℕ) (y : Site (C.side N p)) :
    ‖(wilsonFamily C).place N p y‖ ≤ 2 * (wilsonFamily C).mesh N * (pdist y : ℝ) := by
  have hm : 0 ≤ (wilsonFamily C).mesh N := by
    unfold WilsonFamily.mesh
    exact (inv_pos.mpr (by exact_mod_cast ((wilsonFamily C).denominator N).pos)).le
  have hc : ∀ i : Axis, ‖(wilsonFamily C).mesh N * (ZMod.valMinAbs (y i) : ℝ)‖
      ≤ (wilsonFamily C).mesh N * (pdist y : ℝ) := by
    intro i
    rw [norm_mul, Real.norm_of_nonneg hm, Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ hm
    have h := component_le y i
    have e : ((lift y i).natAbs : ℝ) = |((ZMod.valMinAbs (y i) : ℤ) : ℝ)| := by
      rw [Nat.cast_natAbs, Int.cast_abs]; rfl
    rw [← e]
    exact_mod_cast h
  have hsum : ∑ i : Axis, ‖(wilsonFamily C).mesh N * (ZMod.valMinAbs (y i) : ℝ)‖ ^ 2
      ≤ (2 * (wilsonFamily C).mesh N * (pdist y : ℝ)) ^ 2 := by
    calc ∑ i : Axis, ‖(wilsonFamily C).mesh N * (ZMod.valMinAbs (y i) : ℝ)‖ ^ 2
        ≤ ∑ _i : Axis, ((wilsonFamily C).mesh N * (pdist y : ℝ)) ^ 2 :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hc i) 2
      _ = (2 * (wilsonFamily C).mesh N * (pdist y : ℝ)) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ]
          simp only [nsmul_eq_mul]
          have : (Fintype.card Axis : ℝ) = 4 := by simp [Axis]
          rw [this]
          ring
  unfold WilsonFamily.place
  rw [EuclideanSpace.norm_eq]
  calc Real.sqrt (∑ i, ‖(WithLp.toLp 2 fun i => (wilsonFamily C).mesh N * (ZMod.valMinAbs (y i) : ℝ)) i‖ ^ 2)
      = Real.sqrt (∑ i : Axis, ‖(wilsonFamily C).mesh N * (ZMod.valMinAbs (y i) : ℝ)‖ ^ 2) := rfl
    _ ≤ Real.sqrt ((2 * (wilsonFamily C).mesh N * (pdist y : ℝ)) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = 2 * (wilsonFamily C).mesh N * (pdist y : ℝ) := Real.sqrt_sq (by positivity)

/-! ## 4. A separated group is spaced at every level from some level on -/

/-- **A group of physical separation `η` is spaced at every level from some level on.** For every `η > 0` there is
a level `j₀` such that for every `j ≥ j₀`, every cutoff `j + k` and every group of points carried from the level-`j`
lattice to the finest one by their embeddings, with distinct points at physical distance at least `η` at the finest
level, the group is `Spaced` (their spacing, with their `coverSize`) at every level from `j` to `j + k`. -/
theorem spaced_of_separated (C : YM.Family g.core) {η : ℝ} (hη : 0 < η) :
    ∃ j₀ : ℕ, ∀ j k p : ℕ, j₀ ≤ j → ∀ {V : Type} (o : ∀ m, V → Site (C.side m p)),
      (∀ m, j ≤ m → m < j + k → ∀ x, (C.path.levels.clock.op m p).ratio.embed (o m x) = o (m + 1) x) →
      (∀ x y, x ≠ y → η ≤ ‖(wilsonFamily C).place (j + k) p (o (j + k) x - o (j + k) y)‖) →
      ∀ m, j ≤ m → m ≤ j + k → YM.Multi.Spaced (o m) (C.path.levels.clock.coverSize m) := by
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.mp
    (coverSize_sq_le C.path.levels.clock C.path.levels.fits.delayed (half_pos hη))
  refine ⟨j₀, fun j k p hj V o hz hsep m hjm hmk x y hxy => ?_⟩
  set N := j + k
  have hdN : (0 : ℝ) < ((C.S.denominator N).val : ℝ) := by exact_mod_cast (C.S.denominator N).pos
  have hdm : (0 : ℝ) < ((C.S.denominator m).val : ℝ) := by exact_mod_cast (C.S.denominator m).pos
  -- the lattice separation at the finest level
  have hfine : η * ((C.S.denominator N).val : ℝ) ≤ 2 * (separation (o N x) (o N y) : ℝ) := by
    have h1 := (hsep x y hxy).trans (norm_place_le C N p (o N x - o N y))
    have hmesh : (wilsonFamily C).mesh N = ((C.S.denominator N).val : ℝ)⁻¹ := rfl
    rw [hmesh] at h1
    have h2 : (pdist (o N x - o N y) : ℝ) = (separation (o N x) (o N y) : ℝ) := rfl
    rw [h2] at h1
    calc η * ((C.S.denominator N).val : ℝ)
        ≤ 2 * ((C.S.denominator N).val : ℝ)⁻¹ * (separation (o N x) (o N y) : ℝ)
          * ((C.S.denominator N).val : ℝ) := mul_le_mul_of_nonneg_right h1 hdN.le
      _ = 2 * (separation (o N x) (o N y) : ℝ) := by field_simp
  -- down the chain to level `m`
  have hch := separation_chain C o hz x y hjm N hmk le_rfl
  have hch' : (separation (o N x) (o N y) : ℝ) * ((C.S.denominator m).val : ℝ)
      = (separation (o m x) (o m y) : ℝ) * ((C.S.denominator N).val : ℝ) := by exact_mod_cast hch
  have hlev : η * ((C.S.denominator m).val : ℝ) ≤ 2 * (separation (o m x) (o m y) : ℝ) := by
    have h3 : η * ((C.S.denominator N).val : ℝ) * ((C.S.denominator m).val : ℝ)
        ≤ 2 * (separation (o N x) (o N y) : ℝ) * ((C.S.denominator m).val : ℝ) :=
      mul_le_mul_of_nonneg_right hfine hdm.le
    have h4 : η * ((C.S.denominator m).val : ℝ) * ((C.S.denominator N).val : ℝ)
        ≤ 2 * (separation (o m x) (o m y) : ℝ) * ((C.S.denominator N).val : ℝ) := by
      calc η * ((C.S.denominator m).val : ℝ) * ((C.S.denominator N).val : ℝ)
          = η * ((C.S.denominator N).val : ℝ) * ((C.S.denominator m).val : ℝ) := by ring
        _ ≤ 2 * (separation (o N x) (o N y) : ℝ) * ((C.S.denominator m).val : ℝ) := h3
        _ = 2 * ((separation (o N x) (o N y) : ℝ) * ((C.S.denominator m).val : ℝ)) := by ring
        _ = 2 * ((separation (o m x) (o m y) : ℝ) * ((C.S.denominator N).val : ℝ)) := by rw [hch']
        _ = 2 * (separation (o m x) (o m y) : ℝ) * ((C.S.denominator N).val : ℝ) := by ring
    exact le_of_mul_le_mul_right h4 hdN
  -- the cover size at level `m`
  have hcov := hj₀ m (hj.trans hjm)
  have hreal : ((C.path.levels.clock.coverSize m : ℕ) : ℝ) ^ 2 ≤ (separation (o m x) (o m y) : ℝ) := by
    have : η / 2 * ((C.path.levels.clock.schedule.denominator m).val : ℝ)
        = η * ((C.S.denominator m).val : ℝ) / 2 := by ring
    rw [this] at hcov
    linarith
  exact_mod_cast hreal

/-- Two distinct points closer than the square of the cover size are not spaced. -/
theorem not_spaced_of_lt {n : Side} {V : Type} {o : V → Site n} {B : ℕ} {x y : V} (hxy : x ≠ y)
    (h : separation (o x) (o y) < B ^ 2) : ¬ YM.Multi.Spaced o B :=
  fun hs => absurd (hs x y hxy) (not_le.mpr h)

/-- **Their descent exists down to every level from some level on, for a group of physical separation `η`**: their
`rolling`, with its spacing hypothesis discharged by `spaced_of_separated`. -/
theorem rolling_of_separated (C : YM.Family g.core) (H : C.Makes) {η : ℝ} (hη : 0 < η) :
    ∃ j₀ : ℕ, ∀ j k p : ℕ, j₀ ≤ j → ∀ {V : Type} [Fintype V] [DecidableEq V] (R : YM.Marker.Census V)
      {d kk : ℕ} {b : ℝ} (v : V → C.label d), (∀ x, (C.labels.level d).coeffSize (v x) ≤ b) →
      ∀ o : ∀ m, V → Site (C.side m p),
      (∀ m, j ≤ m → m < j + k → ∀ x, (C.path.levels.clock.op m p).ratio.embed (o m x) = o (m + 1) x) →
      (∀ x y, x ≠ y → η ≤ ‖(wilsonFamily C).place (j + k) p (o (j + k) x - o (j + k) y)‖) →
      C.ref d ≤ j → (∀ m, j ≤ m → m ≤ j + k → YM.Multi.Locale C d kk b m) →
      YM.Multi.Mint (C.path.rep (j + k) p (j + k)) 2 (YM.Multi.money C.path.levels (j + k)) →
      ∃ D, YM.Multi.Rolling C R v o kk j (j + k) D := by
  obtain ⟨j₀, hj₀⟩ := spaced_of_separated C hη
  refine ⟨j₀, fun j k p hj V _ _ R d kk b v hT o hz hsep hF he ht => ?_⟩
  exact YM.Multi.rolling R H o v hT hF (Nat.le_add_right j k) he ht
    (fun m hm hm' => hj₀ j k p hj o hz hsep m hm hm') hz

end YangMills.LevelSpacing
