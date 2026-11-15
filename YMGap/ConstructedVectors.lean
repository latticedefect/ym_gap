import YMGap.EuclideanGap
import HierarchyBridge
import YM.EveryPhase.Projection

/-!
# The hierarchies of the submission's construction have Euclidean vectors (2026-11-15)

`Hierarchy.EuclideanVectors` (`YMGap/EuclideanGap.lean`) is stated on the public objects and was proved there for
no hierarchy. This file proves it for every hierarchy `hierarchy F Q` that the submission's construction produces
(`F : YM.Spec.Final C p S`), from lemmas of the submission's own library. The library is copied into this project
unchanged (see `lakefile.toml`, `SPEC.sha256`).

## What is used from their library

* `YM.Next.BOUNDARY.onFinal`, `Compatible.attachments` (`YM/EveryPhase/Compatibility.lean`,
  `YM/Next/BOUNDARY/Stage.lean`): for a `Final`, an isometry `U` of the Wightman Hilbert space into the
  Osterwalder–Schrader space of the selected phase, intertwining the translations (`Attachment`), with
  `Attachment.measures : F.momentum.diagonal x = V.flow.ℚmeasure.diagonal (U x)`.
* `YM.EveryPhase.onto` (`YM/EveryPhase/Surjective.lean`): `U` is surjective.
* `YM.EveryPhase.boltzmann` (`YM/EveryPhase/Projection.lean`): `⟪x, E s x⟫ = ∫ exp(−s · p₀) d(ℚmeasure.diagonal x)`.
* `Chamber.atBirth`, `Kernel.Gram.measure`, `Kernel.Gram.dense`, `Table.gram`, `Table.at_project`, `Table.readAt`,
  `Work.B14.addresses`, `Work.B14.plant_cont`, `Table.order`, `Table.Homogeneous`.

## What is here

* `YM.EveryPhase.plant_ext_of_gram`, `plant_congr_class`: two lemmas that are private in
  `YM/EveryPhase/Surjective.lean` (`plant_ext`, `same_plant`), restated with their proofs.
* `YM.EveryPhase.plant_mem_of_ordered`: a closed subspace of the Euclidean space containing the plants of class
  representatives at strictly increasing positive times contains every plant. The argument is the one inside their
  `onto`.
* `YangMills.exists_attachment`: the surjective attachment of a `Final`.
* `YangMills.euclideanVector`: the vector `U⁻¹ (plant (word of representatives of a at x))`.
* `YangMills.gram_travel_eq_useAt`: the Gram kernel of a word with its forward translate is the correlation at the
  reflected configuration followed by the translated one, in the conventions of `EuclideanVectors`.
* **`YangMills.hierarchy_euclideanVectors`**: `(hierarchy F Q).EuclideanVectors`.
* `ConstructedClusteringInput`, `clusteringInputWithVectors_of_constructed`,
  **`jointExistenceWithGap_of_constructed`**: the terminal from the transfer input and the clustering input stated
  for the submission's construction.

Nothing here bears on clustering. `ConstructedClusteringInput` is the open problem.
-/

set_option autoImplicit false

noncomputable section

/-! ## Plants at strictly increasing times are total -/

namespace YM.EveryPhase

open Function Set Filter MeasureTheory Spec Boundary OS Org Word Table.Pairing Next.BOUNDARY
open scoped Topology NNReal ContDiff InnerProductSpace

variable {G : Gauge} {C : Family G} {S T : Table C.book} {V : Chamber T timeAxis} {n : ℕ}

/-- Two plants with the same Gram kernel against every plant are equal. This is `plant_ext` of
`YM/EveryPhase/Surjective.lean`, where it is private; the proof is theirs. -/
lemma plant_ext_of_gram {b c : Future C.book timeAxis} (he : ∀ v : Future C.book timeAxis,
    T.gram timeAxis v.val b.val=T.gram timeAxis v.val c.val) : V.GNS.plant b=V.GNS.plant c := by
  apply V.GNS.whole.eq_of_inner_right ℂ
  intro x
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add,inner_add_left,hf,hg]
  | single i c => simp only [Kernel.Gram.stems,Finsupp.linearCombination_single,inner_smul_left,
      V.GNS.measure, he]

/-- The plant of a word depends only on the classes of its tokens. This is `same_plant` of
`YM/EveryPhase/Surjective.lean`, where it is private; the proof is theirs. -/
lemma plant_congr_class (ht : T.Symmetric) (hr : T.respects S) (x : Points n) (h : single x timeAxis)
    (v w : Fin n → C.book.Token) (hv : S.classTokens ∘ v=S.classTokens ∘ w) :
    V.GNS.plant ⟨Word.realize v x,living v h⟩=V.GNS.plant ⟨Word.realize w x,living w h⟩ := by
  apply plant_ext_of_gram; intro u
  obtain ⟨m,d,⟨p,f⟩,rfl⟩ := Work.B14.addresses u
  simp only [Work.B14.mkFuture, Table.Pairing.displacement T ht _ _ p.property h,
    ← S.at_project T ht hr (spans p.property h)]
  apply congrArg (S.useAt T _)
  funext i; refine Fin.addCases ?_ ?_ i
  · intro i; simp [tied]
  intro i; simpa [tied] using congrFun hv i

/-- **Plants at strictly increasing times are total.** A closed subspace of the Euclidean space that contains the
plants of class representatives at strictly increasing positive times contains every plant. The argument is the
one inside `onto` in `YM/EveryPhase/Surjective.lean`: sort the points by time (the kernel is symmetric), then move
them apart in time (the plant is continuous in the points). -/
lemma plant_mem_of_ordered (hs : T.Symmetric) (hp : T.Smooth) (hr : T.respects S)
    {N : Submodule ℂ V.H} (hN : IsClosed (N : Set V.H))
    (h : ∀ (n : ℕ) (a : Fin n → S.Tag) (x : Points n) (hx : single x timeAxis),
      StrictMono (fun i => YM.time (x i)) →
        V.GNS.plant ⟨Word.realize (fun i => OPE.Orbits.quoteTag (a i)) x, living _ hx⟩ ∈ N)
    (b : Future C.book timeAxis) : V.GNS.plant b ∈ N := by
  obtain ⟨n,d,⟨p,f⟩,rfl⟩ := Work.B14.addresses b
  let y (i : Fin n) := YM.time (p.val i)
  let l : Equiv.Perm (Fin n) := Tuple.sort y
  let k := Points.rearrange l p.val
  let t : Work.B14.Address C.book timeAxis (d ∘ l) :=
    (⟨k,Points.rearrange_in l p.property.1,fun i => p.property.2 _⟩,fun i => f (l i))
  have he : List.Perm (Work.B14.mkFuture _ t).val (Work.B14.mkFuture d (p,f)).val :=
    l.ofFn_comp_perm fun i => ((p.val i), (⟨d i,f i⟩ : C.book.Token))
  have hh : V.GNS.plant (Work.B14.mkFuture d (p,f))=V.GNS.plant (Work.B14.mkFuture _ t) :=
    plant_ext_of_gram fun q => Table.order T hs (twoSides q.property (Work.B14.mkFuture _ t).property)
      (he.append_left _)
  rw [hh]
  let r i := YM.time (k i)
  have hK : Monotone r := Tuple.monotone_sort y
  let g (e : ℝ≥0) := place (trace k) (r+(e:ℝ) • rate n)
  have hm u i : YM.time (g u i)=(r+(u:ℝ) • rate n) i := by simp only [g,place,points_apply,time_position]
  have hG (u : ℝ≥0) (hx : 0<u) : StrictMono (fun i => YM.time (g u i)) := by
    simp_rw [hm]; exact dawns (show r∈sunrise n from hK) (show 0<(u:ℝ) from hx)
  have hg : g 0=k := by ext1; simp [g,place,trace,r]
  have hl (u : ℝ≥0) : single (g u) timeAxis := by
    rcases u.coe_nonneg.eq_or_lt with hu|hu
    · have he : u=0 := Subtype.ext hu.symm
      rw [he,hg]; exact t.1.2
    refine ⟨fun i j hq => (hG u hu).injective (congrArg YM.time hq), fun i => ?_⟩
    change 0 < YM.time (g u i)
    rw [hm]
    change 0 < r i+(u:ℝ)*(i.val:ℝ)
    exact add_pos_of_pos_of_nonneg (p.property.2 _) (by positivity)
  let F (u : ℝ≥0) : Work.B14.Address C.book timeAxis (d ∘ l) := (⟨g u, hl u⟩,t.2)
  have hx : Continuous F := by
    have he : Continuous g := by unfold g place points position; fun_prop
    exact (he.subtype_mk _).prodMk continuous_const
  have hf : F 0=t := Prod.ext (Subtype.ext hg) rfl
  rw [← hf]
  apply hN.mem_of_tendsto ((((Work.B14.plant_cont V.GNS hs hp (d ∘ l)).comp hx).tendsto (0:ℝ≥0)).mono_left
    (nhdsWithin_le_nhds (s:=Ioi 0)))
  filter_upwards [self_mem_nhdsWithin] with i hI
  -- at strictly increasing times: pass to class representatives
  let v : Fin n → C.book.Token := fun j => ⟨(d ∘ l) j,t.2 j⟩
  let w (j : Fin n) := S.classTokens (v j)
  let u (j : Fin n) : C.book.Token := ⟨(w j).1,S.representative _ (w j).2⟩
  have hA : S.classTokens ∘ v=S.classTokens ∘ u := by
    funext j; change w j=⟨(w j).1,S.project _ (S.representative _ _)⟩; rw [S.rep]
  have hcls := plant_congr_class (V:=V) hs hr (g i) (hl i) v u hA
  have hmem := h n w (g i) (hl i) (hG i hI)
  change V.GNS.plant ⟨Word.realize v (g i), living v (hl i)⟩ ∈ (N : Set V.H)
  rw [hcls]
  exact hmem

end YM.EveryPhase

/-! ## The public side -/

namespace YangMills

open YM YM.Spec YM.OPE YM.OPE.Orbits YM.Boundary YM.Next.BOUNDARY
open Function Set MeasureTheory Filter
open scoped Topology NNReal InnerProductSpace Matrix.Norms.Frobenius

/-! ### Conventions: reflection, time shift, words -/

lemma reverse_ofFn_rev {α : Type*} {n : ℕ} (f : Fin n → α) :
    (List.ofFn f).reverse = List.ofFn fun i => f i.rev := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_reverse, List.getElem_ofFn, List.length_ofFn]
    congr 1
    apply Fin.ext
    simp only [Fin.val_rev]
    omega

/-- Their reflection in the time axis is `timeFlip`. -/
lemma move_reflect_timeAxis (v : Spacetime) :
    YM.Ortho.move (YM.Signed.reflect YM.timeAxis) v = timeFlip v := by
  apply PiLp.ext
  intro i
  rw [YM.Signed.mirrored, timeFlip_apply]
  by_cases h : i = YM.timeAxis
  · subst h
    simp [time, timeUnit]
    ring
  · simp [timeUnit, h]

/-- Their translation in time is `timeShift`. -/
lemma smul_basis_timeAxis (t : ℝ) : t • YM.basis YM.timeAxis = Hierarchy.timeShift t := by
  apply PiLp.ext
  intro i
  simp [YM.basis, Hierarchy.timeShift, PiLp.single_apply]

section words

variable {G : YM.Gauge} {L : YM.Register G} {S T : YM.Table L}

/-- The class of the representative of a class is the class. -/
lemma classTokens_quoteTag (a : S.Tag) : S.classTokens (quoteTag a) = a := by
  change (⟨a.1, S.project _ (S.representative _ a.2)⟩ : S.Tag) = a
  rw [S.rep]

/-- **The conjugation of tags**: the class of the time-reflected representative. -/
def starTag (a : S.Tag) : S.Tag := S.classTokens (L.reflectedToken YM.timeAxis (quoteTag a))

/-- A configuration at strictly increasing positive times lies in the future half-space, at distinct points. -/
lemma single_toLp {n : ℕ} {x : Fin n → Spacetime} (hx : Hierarchy.FutureOrdered x) :
    YM.Table.Pairing.single (WithLp.toLp 2 x : YM.Points n) YM.timeAxis :=
  ⟨Hierarchy.injective_of_strictMono_time hx.2, fun i => hx.1 i⟩

/-- The future word of the class representatives of `a` at the points `x`. -/
def futureWord {n : ℕ} (a : Fin n → S.Tag) (x : Fin n → Spacetime) (hx : Hierarchy.FutureOrdered x) :
    YM.OS.Future L YM.timeAxis :=
  ⟨YM.Word.realize (fun i => quoteTag (a i)) (WithLp.toLp 2 x : YM.Points n),
    YM.Table.Pairing.living _ (single_toLp hx)⟩

/-- The reflected word followed by the word moved forward by `t` is the word at the reflected configuration
(reversed order, reflected tokens) followed by the configuration moved forward by `t`. -/
lemma reflect_append_carry {n : ℕ} (w : Fin n → L.Token) (x : Fin n → Spacetime) (t : ℝ) :
    YM.Word.reflect (YM.Word.realize w (WithLp.toLp 2 x : YM.Points n)) YM.timeAxis
        ++ YM.Word.carry (YM.Word.realize w (WithLp.toLp 2 x : YM.Points n)) (t • YM.basis YM.timeAxis)
      = YM.Word.realize (Fin.append (fun i => L.reflectedToken YM.timeAxis (w i.rev)) w)
          (WithLp.toLp 2 (Fin.append (Hierarchy.reflected x) fun j => x j + Hierarchy.timeShift t)
            : YM.Points (n + n)) := by
  rw [YM.Word.reflectedPoint]
  unfold YM.Word.realize YM.Word.carry
  rw [reverse_ofFn_rev, List.map_ofFn, List.map_ofFn, ← List.ofFn_fin_append]
  congr 1
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp only [Fin.append_left, Function.comp_apply]
    exact Prod.ext (move_reflect_timeAxis _) rfl
  · simp only [Fin.append_right, Function.comp_apply]
    refine Prod.ext ?_ rfl
    show x i + t • YM.basis YM.timeAxis = x i + Hierarchy.timeShift t
    rw [smul_basis_timeAxis]

/-- **The Gram kernel of a word with its forward translate is a correlation**, in the conventions of
`Hierarchy.EuclideanVectors`: the reflected configuration (reversed order, conjugate tags) followed by the
configuration moved forward by `t`. -/
lemma gram_travel_eq_useAt (hs : T.Symmetric) (hr : T.respects S) {n : ℕ} (a : Fin n → S.Tag)
    (x : Fin n → Spacetime) (hx : Hierarchy.FutureOrdered x) (t : ℝ) (ht : 0 ≤ t) :
    T.gram YM.timeAxis (futureWord a x hx).val (YM.OS.travel (futureWord a x hx) ⟨t, ht⟩).val
      = S.useAt T (WithLp.toLp 2 (Fin.append (Hierarchy.reflected x) fun j => x j + Hierarchy.timeShift t)
            : YM.Points (n + n))
          (Fin.append (fun i => starTag (a i.rev)) a) := by
  have hconf : (WithLp.toLp 2 (Fin.append (Hierarchy.reflected x) fun j => x j + Hierarchy.timeShift t)
      : YM.Points (n + n)) ∈ YM.conf (n + n) := hx.injective_append ht
  have hword := reflect_append_carry (L := L) (fun i => quoteTag (a i)) x t
  have htags : (Fin.append (fun i => starTag (a i.rev)) a : Fin (n + n) → S.Tag)
      = S.classTokens ∘ Fin.append (fun i => L.reflectedToken YM.timeAxis (quoteTag (a i.rev)))
          (fun i => quoteTag (a i)) := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [Fin.append_left, Function.comp_apply]
      rfl
    · simp only [Fin.append_right, Function.comp_apply]
      exact (classTokens_quoteTag (a i)).symm
  rw [htags, S.at_project T hs hr hconf, ← YM.Table.readAt, ← hword]
  rfl

/-- The correlations of a translation-invariant table do not change when the configuration is translated. -/
lemma useAt_translate (hs : T.Symmetric) (hr : T.respects S) (hh : T.Homogeneous) {n : ℕ} (a : Fin n → S.Tag)
    (x : Fin n → Spacetime) (hinj : Function.Injective x) (v : Spacetime) :
    S.useAt T (WithLp.toLp 2 (fun j => x j + v) : YM.Points n) a
      = S.useAt T (WithLp.toLp 2 x : YM.Points n) a := by
  have hx : (WithLp.toLp 2 x : YM.Points n) ∈ YM.conf n := hinj
  have hx' : (WithLp.toLp 2 (fun j => x j + v) : YM.Points n) ∈ YM.conf n := YM.Points.across_in v hx
  have ha : a = S.classTokens ∘ fun i => quoteTag (a i) :=
    funext fun i => (classTokens_quoteTag (a i)).symm
  rw [ha, S.at_project T hs hr hx', S.at_project T hs hr hx]
  exact hh n _ hx v _

/-- **The Laplace transform of the energy–momentum measure of a plant is a Gram kernel.** From their
`boltzmann`, `atBirth` and `measure`. -/
lemma laplace_plant (V : YM.OS.Chamber T YM.timeAxis) (b : YM.OS.Future L YM.timeAxis) (s : ℝ≥0) :
    ((∫ q, Real.exp (-(s : ℝ) * q YM.timeAxis) ∂V.flow.ℚmeasure.diagonal (V.GNS.plant b) : ℝ) : ℂ)
      = T.gram YM.timeAxis b.val (YM.OS.travel b s).val := by
  have h := YM.EveryPhase.boltzmann V.flow (V.GNS.plant b) s
  rw [← V.atBirth, V.GNS.measure] at h
  exact h.symm

end words

/-! ### The attachment of a `Final` -/

section final

variable {g : GaugeGroup} {C : Family g.core} {p : Extraction.Order} {S : Table C.book}
variable (F : Final C p S)

/-- **The surjective attachment.** For the data of the submission's construction there is an isometry of the
Wightman Hilbert space onto the Osterwalder–Schrader space of the selected phase, intertwining the translations.
From their `onFinal`, `Compatible.attachments` and `onto`. -/
theorem exists_attachment :
    ∃ U : F.action.operators.H →L[ℂ] F.α.leaps.H,
      Attachment F.action F.α.leaps U ∧ Function.Surjective U := by
  have hc := (onFinal F).2
  have core : FieldCore F.A.world F.sector.turns F.room.kernel.spin F.action :=
    FieldCore.of_realizes F.realization.qt
  obtain ⟨-, U, hU, -⟩ := hc.attachments F.action core
  obtain ⟨Y, hY, h⟩ := hc.reveals
  obtain ⟨hv, hx⟩ := h _ core.induced
  have hst := F.phase.phase.states F.α.atPoint
  exact ⟨U, hU, YM.EveryPhase.onto hU hv hst.laws.toSymmetric hst.smooth
    (fun d => (F.phase.phase.retains F.α.atPoint d).symm.le) hx (hY.symm ▸ hc.corner)⟩

open Classical in
/-- **The Euclidean vector** of a word of tags at a configuration of strictly increasing positive times: the
preimage under the attachment of the plant of the word of representatives. Zero at other configurations. -/
def euclideanVector (U : F.action.operators.H →L[ℂ] F.α.leaps.H) (n : ℕ) (a : Fin n → S.Tag)
    (x : Fin n → Spacetime) : F.action.operators.H :=
  if hx : Hierarchy.FutureOrdered x then U.adjoint (F.α.leaps.GNS.plant (futureWord a x hx)) else 0

lemma euclideanVector_of_ordered (U : F.action.operators.H →L[ℂ] F.α.leaps.H) {n : ℕ} (a : Fin n → S.Tag)
    {x : Fin n → Spacetime} (hx : Hierarchy.FutureOrdered x) :
    euclideanVector F U n a x = U.adjoint (F.α.leaps.GNS.plant (futureWord a x hx)) := by
  unfold euclideanVector
  exact dif_pos hx

/-- The Euclidean vectors span a dense subspace of the Wightman Hilbert space. -/
theorem dense_euclideanVector {U : F.action.operators.H →L[ℂ] F.α.leaps.H} (hiso : ∀ z, ‖U z‖ = ‖z‖) :
    Dense (Submodule.span ℂ {v : F.action.operators.H | ∃ (n : ℕ) (a : Fin n → S.Tag)
      (x : Fin n → Spacetime), Hierarchy.FutureOrdered x ∧ v = euclideanVector F U n a x}
        : Set F.action.operators.H) := by
  have hst := F.phase.phase.states F.α.atPoint
  let P : Set F.α.leaps.H := {w | ∃ (n : ℕ) (a : Fin n → S.Tag) (x : Fin n → Spacetime)
    (hx : Hierarchy.FutureOrdered x), w = F.α.leaps.GNS.plant (futureWord a x hx)}
  -- the plants at strictly increasing times span a dense subspace of the Euclidean space
  have hP : Dense ((Submodule.span ℂ P : Submodule ℂ F.α.leaps.H) : Set F.α.leaps.H) := by
    have hle : Submodule.span ℂ (Set.range F.α.leaps.GNS.plant)
        ≤ (Submodule.span ℂ P).topologicalClosure := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨b, rfl⟩
      refine YM.EveryPhase.plant_mem_of_ordered hst.laws.toSymmetric hst.smooth
        (fun d => (F.phase.phase.retains F.α.atPoint d).symm.le)
        (Submodule.isClosed_topologicalClosure _) (fun n a x hx hmono => ?_) b
      refine Submodule.le_topologicalClosure _ (Submodule.subset_span ?_)
      exact ⟨n, a, x.ofLp, ⟨fun i => hx.2 i, hmono⟩, rfl⟩
    have hd : Dense ((Submodule.span ℂ P).topologicalClosure : Set F.α.leaps.H) :=
      F.α.leaps.GNS.dense.mono hle
    intro z
    have hz := hd z
    rwa [Submodule.topologicalClosure_coe, closure_closure] at hz
  -- the adjoint of the attachment is onto and carries them to the Euclidean vectors
  have hsurj : Function.Surjective U.adjoint :=
    fun z => ⟨U z, DFunLike.congr_fun (U.norm_map_iff_adjoint_comp_self.mp hiso) z⟩
  have himage : Dense (U.adjoint '' ((Submodule.span ℂ P : Submodule ℂ F.α.leaps.H) : Set F.α.leaps.H)) :=
    hsurj.denseRange.dense_image U.adjoint.continuous hP
  refine himage.mono ?_
  rintro _ ⟨w, hw, rfl⟩
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨n, a, x, hx, rfl⟩ := hw
    exact Submodule.subset_span ⟨n, a, x, hx, (euclideanVector_of_ordered F U a hx).symm⟩
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    rw [map_smul]
    exact Submodule.smul_mem _ c hx

end final

/-! ### The hierarchies of the construction have Euclidean vectors -/

section main

variable {g : GaugeGroup} {C : Family g.core} {p : Extraction.Order} {S : Table C.book}
variable (F : Final C p S) (Q : Reader F.sector.derivatives F.sector.turns F.room.kernel.spin)

/-- **The hierarchies of the submission's construction have Euclidean vectors.** The vector of a word at a
configuration of strictly increasing positive Euclidean times is the preimage, under the attachment of the
Wightman space to the Osterwalder–Schrader space of the selected phase, of the plant of the word. -/
theorem hierarchy_euclideanVectorsWith : (hierarchy F Q).EuclideanVectorsWith starTag := by
  obtain ⟨U, hU, hsurj⟩ := exists_attachment F
  have core : FieldCore F.A.world F.sector.turns F.room.kernel.spin F.action :=
    FieldCore.of_realizes F.realization.qt
  have hst := F.phase.phase.states F.α.atPoint
  have hs := hst.laws.toSymmetric
  have hr : (F.α.ensemble F.α.atPoint).respects S :=
    fun d => (F.phase.phase.retains F.α.atPoint d).symm.le
  have hUU : ∀ w, U (U.adjoint w) = w := by
    intro w
    obtain ⟨z, rfl⟩ := hsurj w
    rw [show U.adjoint (U z) = z from
      DFunLike.congr_fun (U.norm_map_iff_adjoint_comp_self.mp hU.acts.scale) z]
  refine ⟨euclideanVector F U, ?_, ?_, ?_⟩
  · exact dense_euclideanVector F hU.acts.scale
  · intro n a x hx t ht
    have h1 : U (euclideanVector F U n a x) = F.α.leaps.GNS.plant (futureWord a x hx) := by
      rw [euclideanVector_of_ordered F U a hx]
      exact hUU _
    have h2 : F.action.momentum.diagonal (euclideanVector F U n a x)
        = F.α.leaps.flow.ℚmeasure.diagonal (F.α.leaps.GNS.plant (futureWord a x hx)) := by
      rw [hU.measures core, h1]
    have h3 := laplace_plant F.α.leaps (futureWord a x hx) ⟨t, ht⟩
    rw [← h2] at h3
    exact h3.trans (gram_travel_eq_useAt hs hr a x hx t ht)
  · intro n a x hx t ht
    exact useAt_translate hs hr hst.translations a x (Hierarchy.injective_of_strictMono_time hx.2)
      (Hierarchy.timeShift t)

/-- The hierarchies of the submission's construction have Euclidean vectors, with the conjugation `starTag`. -/
theorem hierarchy_euclideanVectors : (hierarchy F Q).EuclideanVectors :=
  ⟨starTag, hierarchy_euclideanVectorsWith F Q⟩

end main

/-! ### The terminal from the construction -/

/-- **The clustering input for the submission's construction (physics; open).** The submission's existence
theorem, in the form its construction gives it (a family with the data `Final` and the hierarchy built from it),
for a family that clusters uniformly in physical units at some rate `Δ > 0` and whose phases coincide. Without
the two additions it has the shape of the submission's `YangMills.constructed` (`Construction.lean`, which is not
copied into this project, so that comparison is by reading). -/
def ConstructedClusteringInput : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∃ C : Family g.core, WilsonRegularity (wilsonFamily C) ∧
    ∃ Δ : ℝ, 0 < Δ ∧ (wilsonFamily C).ClustersUniformly Δ ∧
      ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧
        ∃ (o : Extraction.Order) (S : Table C.book) (F : Final C o S)
          (Q : Reader F.sector.derivatives F.sector.turns F.room.kernel.spin),
          (hierarchy F Q).Properties (p ∘ q) ∧ (hierarchy F Q).PhasesAgree

/-- The clustering input for the construction carries the Euclidean vectors. -/
theorem clusteringInputWithVectors_of_constructed (h : ConstructedClusteringInput) :
    ClusteringInputWithVectors := by
  intro g hg
  obtain ⟨C, hreg, Δ, hΔ, hcl, horders⟩ := h g hg
  refine ⟨wilsonFamily C, hreg, Δ, hΔ, hcl, fun p hp => ?_⟩
  obtain ⟨q, hq, o, S, F, Q, hT, hph⟩ := horders p hp
  exact ⟨q, hq, hierarchy F Q, hT, hph, hierarchy_euclideanVectors F Q⟩

/-- **The terminal from two inputs**: the transfer input and the clustering input for the submission's
construction. The Euclidean vectors are no longer an input. -/
theorem jointExistenceWithGap_of_constructed (hL : TransferInput) (hP : ConstructedClusteringInput) :
    JointExistenceWithGap :=
  jointExistenceWithGap_of_vectors hL (clusteringInputWithVectors_of_constructed hP)

end YangMills
