import YMGap.CubeCluster

/-!
# The gap of the cube-invariant sector gives the terminal (2026-11-19)

## Where this comes from

Tom, 2026-11-19, "Yes, go on" to the 48-copy clustering and the door. The chessboard (`CubeSchwarz`) and the
clustering (`CubeCluster`) together bound every word of the selected phase from a gap on one sector only. That
sector is the vectors fixed by all 48 symmetries of the spatial cube: the trivial representation `A₁g` of `O_h`.

## The mechanism

Take a word `w` placed near `a·(3, 2, 1)`, and let `v_a` be the vector of its 48 copies. `corr_chessboard` gives
`⟪w, e^{−τH} w⟫⁴⁸ ≤ ⟪v_a, e^{−τH} v_a⟫`. Call a word **real** when every token is its own conjugate. The copy of a
real word in an odd chamber is moved, reversed and conjugated, which is the moved word up to order. So a cube move
permutes the copies (`act_confP_perm`), and `v_a` is cube-invariant (`cubeFixed_confP`). The gap then gives
`‖e^{−NℓH} v_a‖² ≤ |⟪Ω, v_a⟫|² + κ^{2N}‖v_a‖²` (`ThreeMirrors.sector_bound`). As `a → ∞`, `cube_cluster` gives two
limits. First, `⟪Ω, v_a⟫ → ⟨w⟩⁴⁸`, since each copy of a real word has the word's expectation (`expect_copy_real`).
Second, `‖v_a‖² → M`, through the copies' time pairs (`pair_config_perm`). Write `X = ‖e^{−NℓH} w‖²` and
`c₀ = |⟪Ω, w⟫|² ≤ X`. Then `X⁴⁸ ≤ c₀⁴⁸ + κ^{2N} M`. With `(X − c₀)⁴⁸ ≤ X⁴⁸ − c₀⁴⁸` this gives
`X − c₀ ≤ (κ^{1/24})^N M^{1/48}` (`root48`, `rpow_split`, **`real_bound`**).

Every word is a sum of real words at the same points. Their table is complex multilinear in the token values
(`Table.injectFront`), and each value splits as `A = ½(A + A*) + i·(−i/2)(A − A*)`. The GNS vector is additive and
homogeneous in each token (`plantW_cons_add`, `plantW_cons_smul`, through `eq_of_inner_plant`, with the slot moved to
the front by their permutation invariance). `split_real` writes every word's vector as such a sum. The off-vacuum
part of a sum is bounded by the parts (`bound_of_split`, `bound_all`). So every future word of the selected phase
has the bound (`selected_word_bound`), and `OddFromEven.diagonalDecay_of_placed` gives the mass gap.

## What is here

* Words: `RealTok`, `RealWord`, `conjugate_real`, `real_carry`, `real_reverse`, `distinct_reverse`,
  `copy_perm_act`, `cubeMul`, `cubeInv`, `allC_map_mul`, **`act_confP_perm`**, `copy_carry`, `confP_config`,
  `refl_spatial`, `ptE_time`, `pair_config_perm`, `positive_copy`, `expect_copy_real`.
* The split: `reTok`, `imTok`, `real_reTok`, `real_imTok`, `split_ref`, `expect_cons`, `expect_cons_add`,
  `expect_cons_smul`, `positive_congr_fst`, `positive_perm`, `plantW_not`, `plantW_perm`, `eq_of_inner_plant`,
  `expect_middle`, **`plantW_cons_add`**, `plantW_cons_smul`, **`split_real`**.
* The sector: `CubeFixed`, `cubeFixed_E`, `cubeFixed_off`, **`CubeGap`**, `cubeFixed_confP`, `inner_E_double`,
  `pyth`, `offVacuum_add`, `offVacuum_smul`, `offVacuum_zero`, `bound_of_split`, **`bound_all`**; `root48`,
  `rpow_split`; `ptE_time0`, `eventually_near`.
* **`real_bound`**, in any chamber with the chessboard's data, a spread of slab operators, a unique vacuum and
  homogeneity. Then the selected phase: `selected_word_bound`, `diagonalDecay_of_cubeGap` (rate `−log κ / (48ℓ)`),
  `hasMassGap_of_cubeGap`, **`SelectedCubeGap`** (open), and the door **`jointExistenceWithGap_of_selectedCubeGap`**.
  Last, **`selectedCubeGap_of_selectedFullEvenGap`**: the new input is weaker than the input of `ThreeMirrors`.

## What it does not do

`SelectedCubeGap` is open. It asks the gap on the `A₁g` sector, the sector that holds the lightest scalar glueball.
The other nine representations of the cube group come free, at the rate divided by 24. That rate is not sharp. The
input is not compared with the `sorry` `WordLossContraction`. The mixed state is not treated, since the clustering
uses the unique vacuum. Nothing here is on the lattice.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.dupNamespace false

noncomputable section

namespace YangMills.CubeGap

open YM YM.OS YM.Word YangMills.ParitySwap YangMills.OddFromEven YangMills.ThreeMirrors
  YangMills.DiagonalPositivity YangMills.CubeChessboard YangMills.CubeSchwarz YangMills.CubeCluster Filter Topology
open scoped NNReal InnerProductSpace

/-! ## Real words and their copies -/

section words

variable {G : Gauge} {L : Register G}

/-- A real token: its value is its own conjugate. -/
def RealTok (t : L.Token) : Prop := star t.2 = t.2

/-- A real word: every token is real. -/
def RealWord (w : L.Word) : Prop := ∀ p ∈ w, RealTok p.2

lemma conjugate_real {w : L.Word} (h : RealWord w) : conjugate w = w := by
  unfold conjugate
  conv_rhs => rw [← List.map_id w]
  apply List.map_congr_left
  intro p hp
  show (p.1, (⟨p.2.1, star p.2.2⟩ : L.Token)) = p
  rw [show star p.2.2 = p.2.2 from h p hp]

lemma real_carry {w : L.Word} (h : RealWord w) {v : E4} : RealWord (carry w v) := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact h q hq

lemma real_reverse {w : L.Word} (h : RealWord w) : RealWord w.reverse := fun p hp => h p (List.mem_reverse.mp hp)

lemma distinct_reverse {w : L.Word} (h : distinct w) : distinct w.reverse := by
  rw [locations, List.map_reverse]
  exact List.nodup_reverse.mpr (locations.mp h)

/-- The copy of a real word is its move, up to order. -/
lemma copy_perm_act (k : Cube) {X : L.Word} (h : RealWord X) : (copy k X).Perm (act k.val X) := by
  unfold copy
  split_ifs
  · rw [conjugate_real (real_reverse h)]
    exact (List.reverse_perm X).map _
  · exact List.Perm.refl _

/-- The product in the cube group. -/
def cubeMul (g h : Cube) : Cube :=
  ⟨g.val * h.val, by
    obtain ⟨h1, h2⟩ := g.2
    obtain ⟨h3, h4⟩ := h.2
    refine ⟨?_, ?_⟩
    · simp [h3, h1]
    · simp [h3, h2, h4]⟩

/-- The inverse in the cube group. -/
def cubeInv (g : Cube) : Cube := ⟨g.val⁻¹, (cube_spatial g).inv.perm, (cube_spatial g).inv.flip⟩

lemma allC_map_mul (g : Cube) : (allC.map (cubeMul g)).Perm allC := by
  have hinj : Function.Injective (cubeMul g) := fun a b hab =>
    Subtype.ext (mul_left_cancel (congrArg Subtype.val hab))
  refine (List.perm_ext_iff_of_nodup (nodup_allC.map hinj) nodup_allC).mpr fun k => ?_
  simp only [List.mem_map, mem_allC, iff_true, true_and]
  exact ⟨cubeMul (cubeInv g) k, Subtype.ext (show g.val * (g.val⁻¹ * k.val) = k.val from mul_inv_cancel_left _ _)⟩

/-- **A cube move permutes the 48 copies of a real word.** -/
lemma act_confP_perm (g : Cube) {X : L.Word} (h : RealWord X) :
    (act g.val (confP X fun _ => true)).Perm (confP X fun _ => true) := by
  unfold confP
  rw [List.filter_true]
  have e1 : act g.val (allC.flatMap fun k => copy k X) = allC.flatMap fun k => act g.val (copy k X) := by
    simp [act, List.map_flatMap]
  rw [e1]
  have p1 : (allC.flatMap fun k => act g.val (copy k X)).Perm (allC.flatMap fun k => act (cubeMul g k).val X) :=
    List.Perm.flatMap_left _ fun k _ => by
      rw [show (cubeMul g k).val = g.val * k.val from rfl, act_mul']
      exact (copy_perm_act k h).map _
  have p2 : (allC.flatMap fun k => act (cubeMul g k).val X).Perm (allC.flatMap fun k => act k.val X) := by
    rw [← List.flatMap_map (cubeMul g) (fun k => act k.val X)]
    exact (allC_map_mul g).flatMap_right _
  have p3 : (allC.flatMap fun k => act k.val X).Perm (allC.flatMap fun k => copy k X) :=
    List.Perm.flatMap_left _ fun k _ => (copy_perm_act k h).symm
  exact p1.trans (p2.trans p3)

lemma copy_carry (k : Cube) (X : L.Word) (v : E4) :
    copy k (carry X v) = carry (copy k X) (Ortho.move k.val.ortho v) := by
  unfold copy
  split_ifs
  · have e : conjugate (carry X v).reverse = carry (conjugate X.reverse) v := by
      simp [conjugate, carry, List.map_reverse, List.map_map, Function.comp_def]
    rw [e, act_carry]
  · exact act_carry _ _ _

lemma positive_copy (k : Cube) {X : L.Word} (h : Positive X timeAxis) : Positive (copy k X) timeAxis := by
  refine ⟨distinct_copy k h.1, fun p hp => ?_⟩
  obtain ⟨q, hq, he⟩ := mem_copy hp
  rw [he, move_time]
  exact h.2 q hq

variable {T : Table L}

/-- **A copy of a real word has the word's expectation.** -/
lemma expect_copy_real (HT : T.RealSpin) (hs : T.Symmetric) (k : Cube) {X : L.Word} (hX : distinct X)
    (h : RealWord X) : T.expect (copy k X) = T.expect X := by
  unfold copy
  split_ifs
  · rw [conjugate_real (real_reverse h), acts_read _ HT (distinct_reverse hX)]
    exact T.order hs hX (List.reverse_perm X).symm
  · exact acts_read _ HT hX

end words

section bookwords

variable {G : YM.Gauge} {C : YM.Family G}

/-- The 48 copies of a word moved to `a·(3, 2, 1)` are the configuration of the copies. -/
lemma confP_config (w : C.book.Word) (a : ℝ) :
    confP (carry w (a • ptE)) (fun _ => true) = config (fun k => copy k w) a := by
  unfold confP config
  rw [List.filter_true]
  congr 1
  funext k
  rw [copy_carry, ortho_move_smul]

lemma refl_spatial (v : E4) (hv : v timeAxis = 0) : Ortho.move (Signed.reflect timeAxis) v = v := by
  ext i
  by_cases h : i = timeAxis
  · subst h; simp [Signed.mirrored, hv]
  · simp [Signed.mirrored, h]

lemma ptE_time (k : Cube) (a : ℝ) : (a • Ortho.move k.val.ortho ptE) timeAxis = 0 := by
  rw [PiLp.smul_apply, move_time]
  simp [ptE, p0, timeAxis]

/-- The time pair of the 48 copies is the configuration of the copies' time pairs, up to order. -/
lemma pair_config_perm (w : C.book.Word) (a : ℝ) :
    (config (fun k => reflect (copy k w) timeAxis ++ copy k w) a).Perm
      (reflect (config (fun k => copy k w) a) timeAxis ++ config (fun k => copy k w) a) := by
  unfold config
  simp only [distribute]
  refine (perm_flatMap_append _ _ _).trans ?_
  refine List.Perm.append_right _ ?_
  refine List.Perm.trans (List.Perm.of_eq ?_) (reflect_flatMap allC _)
  congr 1
  funext k
  rw [refl_over, refl_spatial _ (ptE_time k a)]

end bookwords

/-! ## Every word is a sum of real words -/

section split

variable {G : YM.Gauge} {C : YM.Family G} {T : YM.Table C.book} (V : YM.OS.Chamber T YM.timeAxis)

/-- The real part of a token. -/
def reTok (t : C.book.Token) : C.book.Token := ⟨t.1, (1 / 2 : ℂ) • (t.2 + star t.2)⟩

/-- The imaginary part of a token. -/
def imTok (t : C.book.Token) : C.book.Token := ⟨t.1, (-Complex.I / 2) • (t.2 - star t.2)⟩

lemma real_reTok (t : C.book.Token) : RealTok (reTok t) := by
  show star ((1 / 2 : ℂ) • (t.2 + star t.2)) = (1 / 2 : ℂ) • (t.2 + star t.2)
  rw [star_smul, star_add, star_star, add_comm]
  congr 1
  simp

lemma real_imTok (t : C.book.Token) : RealTok (imTok t) := by
  show star ((-Complex.I / 2) • (t.2 - star t.2)) = (-Complex.I / 2) • (t.2 - star t.2)
  rw [star_smul, star_sub, star_star]
  have : star (-Complex.I / 2) = -(-Complex.I / 2) := by
    simp [Complex.ext_iff]
    norm_num
  rw [this, neg_smul, ← smul_neg, neg_sub]

lemma split_ref (d : ℕ) (A : C.book.Ref d) :
    A = (1 / 2 : ℂ) • (A + star A) + Complex.I • ((-Complex.I / 2) • (A - star A)) := by
  have h1 : Complex.I * (-Complex.I / 2) = 1 / 2 := by
    rw [mul_div_assoc', mul_neg, Complex.I_mul_I]
    norm_num
  rw [smul_smul, h1]
  module

/-- A word with a head token is read with the head in front. -/
lemma expect_cons (p : E4) (t : C.book.Token) (u : C.book.Word) :
    T.expect ((p, t) :: u) = T.read (positions ((p, (⟨0, 0⟩ : C.book.Token)) :: u)) (Fin.cons t (tokens u)) :=
  T.readCast rfl (((p, t) :: u).get) _ _ (fun _ => rfl) fun i => Fin.cases rfl (fun _ => rfl) i

lemma expect_cons_add (p : E4) (d : ℕ) (A B : C.book.Ref d) (u : C.book.Word) :
    T.expect ((p, ⟨d, A + B⟩) :: u) = T.expect ((p, ⟨d, A⟩) :: u) + T.expect ((p, ⟨d, B⟩) :: u) := by
  rw [expect_cons, expect_cons, expect_cons]
  exact (T.injectFront (tokens u) _ d).map_add A B

lemma expect_cons_smul (p : E4) (d : ℕ) (c : ℂ) (A : C.book.Ref d) (u : C.book.Word) :
    T.expect ((p, ⟨d, c • A⟩) :: u) = c * T.expect ((p, ⟨d, A⟩) :: u) := by
  rw [expect_cons, expect_cons]
  exact (T.injectFront (tokens u) _ d).map_smul c A

lemma positive_congr_fst {X Y : C.book.Word} (h : X.map Prod.fst = Y.map Prod.fst) (hX : Positive X timeAxis) :
    Positive Y timeAxis := by
  refine ⟨locations.mpr (h ▸ locations.mp hX.1), fun p hp => ?_⟩
  have hm : p.1 ∈ X.map Prod.fst := h ▸ List.mem_map_of_mem hp
  obtain ⟨q, hq, hq'⟩ := List.mem_map.mp hm
  rw [← hq']
  exact hX.2 q hq

lemma positive_perm {X Y : C.book.Word} (h : X.Perm Y) (hX : Positive X timeAxis) : Positive Y timeAxis :=
  ⟨locations.mpr ((h.map Prod.fst).nodup_iff.mp (locations.mp hX.1)), fun p hp => hX.2 p (h.mem_iff.mpr hp)⟩

lemma plantW_not {X : C.book.Word} (h : ¬ Positive X timeAxis) : plantW V X = 0 := by
  unfold plantW
  rw [dif_neg h]

lemma plantW_perm (hb : T.Basic) {X Y : C.book.Word} (h : X.Perm Y) : plantW V X = plantW V Y := by
  by_cases hX : Positive X timeAxis
  · rw [plantW_eq V hX, plantW_eq V (positive_perm h hX)]
    exact plant_perm V hb h hX _
  · rw [plantW_not V hX, plantW_not V fun hY => hX (positive_perm h.symm hY)]

/-- Vectors with the same inner products with every planted vector are equal. -/
lemma eq_of_inner_plant {x z : V.H}
    (h : ∀ y : Future C.book timeAxis, inner ℂ (V.GNS.plant y) x = inner ℂ (V.GNS.plant y) z) : x = z := by
  have h1 : innerSL ℂ (x - z) = 0 := V.GNS.by_bud fun y => by
    change inner ℂ (x - z) (V.GNS.plant y) = 0
    rw [inner_sub_left, ← inner_conj_symm x, ← inner_conj_symm z, h y, sub_self]
  have h2 : inner ℂ (x - z) (x - z) = 0 := by
    change innerSL ℂ (x - z) (x - z) = 0
    rw [h1]
    rfl
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h2)

lemma expect_middle (hs : T.Symmetric) {l₁ l₂ : C.book.Word} {q : C.book.Plant} (hd : distinct (l₁ ++ q :: l₂)) :
    T.expect (l₁ ++ q :: l₂) = T.expect (q :: (l₁ ++ l₂)) :=
  (T.order hs hd List.perm_middle).symm

/-- **The vector of a word is additive in its head token.** -/
lemma plantW_cons_add (hb : T.Basic) (p : E4) (d : ℕ) (A B : C.book.Ref d) (u : C.book.Word) :
    plantW V ((p, ⟨d, A + B⟩) :: u) = plantW V ((p, ⟨d, A⟩) :: u) + plantW V ((p, ⟨d, B⟩) :: u) := by
  have hf : ∀ t t' : C.book.Token, ((p, t) :: u).map Prod.fst = ((p, t') :: u).map Prod.fst := fun _ _ => rfl
  by_cases h : Positive ((p, ⟨d, A + B⟩) :: u) timeAxis
  · have hA := positive_congr_fst (hf _ ⟨d, A⟩) h
    have hB := positive_congr_fst (hf _ ⟨d, B⟩) h
    rw [plantW_eq V h, plantW_eq V hA, plantW_eq V hB]
    apply eq_of_inner_plant V
    intro y
    rw [inner_add_right, V.GNS.measure, V.GNS.measure, V.GNS.measure]
    show T.expect (reflect y.val timeAxis ++ (p, ⟨d, A + B⟩) :: u)
      = T.expect (reflect y.val timeAxis ++ (p, ⟨d, A⟩) :: u) + T.expect (reflect y.val timeAxis ++ (p, ⟨d, B⟩) :: u)
    rw [expect_middle hb.toSymmetric (twoSides y.property h), expect_middle hb.toSymmetric (twoSides y.property hA),
      expect_middle hb.toSymmetric (twoSides y.property hB), expect_cons_add]
  · have hA : ¬ Positive ((p, ⟨d, A⟩) :: u) timeAxis := fun hA => h (positive_congr_fst (hf _ _) hA)
    have hB : ¬ Positive ((p, ⟨d, B⟩) :: u) timeAxis := fun hB => h (positive_congr_fst (hf _ _) hB)
    rw [plantW_not V h, plantW_not V hA, plantW_not V hB, add_zero]

/-- **The vector of a word is homogeneous in its head token.** -/
lemma plantW_cons_smul (hb : T.Basic) (p : E4) (d : ℕ) (c : ℂ) (A : C.book.Ref d) (u : C.book.Word) :
    plantW V ((p, ⟨d, c • A⟩) :: u) = c • plantW V ((p, ⟨d, A⟩) :: u) := by
  have hf : ∀ t t' : C.book.Token, ((p, t) :: u).map Prod.fst = ((p, t') :: u).map Prod.fst := fun _ _ => rfl
  by_cases h : Positive ((p, ⟨d, c • A⟩) :: u) timeAxis
  · have hA := positive_congr_fst (hf _ ⟨d, A⟩) h
    rw [plantW_eq V h, plantW_eq V hA]
    apply eq_of_inner_plant V
    intro y
    rw [inner_smul_right, V.GNS.measure, V.GNS.measure]
    show T.expect (reflect y.val timeAxis ++ (p, ⟨d, c • A⟩) :: u)
      = c * T.expect (reflect y.val timeAxis ++ (p, ⟨d, A⟩) :: u)
    rw [expect_middle hb.toSymmetric (twoSides y.property h), expect_middle hb.toSymmetric (twoSides y.property hA),
      expect_cons_smul]
  · have hA : ¬ Positive ((p, ⟨d, A⟩) :: u) timeAxis := fun hA => h (positive_congr_fst (hf _ _) hA)
    rw [plantW_not V h, plantW_not V hA, smul_zero]

/-- **Every word is a sum of real words at the same points.** Written with a prefix `h` that is carried along. -/
theorem split_real (hb : T.Basic) : ∀ (u h : C.book.Word), ∃ l : List (ℂ × C.book.Word),
    (∀ q ∈ l, RealWord q.2 ∧ q.2.map Prod.fst = u.map Prod.fst) ∧
      plantW V (h ++ u) = (l.map fun q => q.1 • plantW V (h ++ q.2)).sum
  | [], h => ⟨[(1, [])], by simp [RealWord], by simp⟩
  | (p, ⟨d, A⟩) :: u, h => by
    obtain ⟨l₁, hl₁, he₁⟩ := split_real hb u (h ++ [(p, reTok ⟨d, A⟩)])
    obtain ⟨l₂, hl₂, he₂⟩ := split_real hb u (h ++ [(p, imTok ⟨d, A⟩)])
    refine ⟨l₁.map (fun q => (q.1, (p, reTok ⟨d, A⟩) :: q.2))
      ++ l₂.map (fun q => (Complex.I * q.1, (p, imTok ⟨d, A⟩) :: q.2)), ?_, ?_⟩
    · intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
        refine ⟨fun r hr => ?_, by simp [(hl₁ q' hq').2]⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact real_reTok _
        · exact (hl₁ q' hq').1 r hr
      · obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
        refine ⟨fun r hr => ?_, by simp [(hl₂ q' hq').2]⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact real_imTok _
        · exact (hl₂ q' hq').1 r hr
    · have e1 : plantW V (h ++ (p, ⟨d, A⟩) :: u) = plantW V ((p, ⟨d, A⟩) :: (h ++ u)) :=
        plantW_perm V hb List.perm_middle
      have e2 : ∀ t' : C.book.Token, plantW V ((p, t') :: (h ++ u)) = plantW V ((h ++ [(p, t')]) ++ u) :=
        fun t' => plantW_perm V hb (by simpa using List.perm_middle.symm)
      have hsplit : plantW V ((p, ⟨d, A⟩) :: (h ++ u))
          = plantW V ((p, reTok ⟨d, A⟩) :: (h ++ u)) + Complex.I • plantW V ((p, imTok ⟨d, A⟩) :: (h ++ u)) := by
        have := plantW_cons_add V hb p d ((1 / 2 : ℂ) • (A + star A))
          (Complex.I • ((-Complex.I / 2) • (A - star A))) (h ++ u)
        rw [← split_ref d A] at this
        rw [this, plantW_cons_smul V hb p d Complex.I ((-Complex.I / 2) • (A - star A)) (h ++ u)]
        rfl
      rw [e1, hsplit, e2, e2, he₁, he₂]
      simp only [List.map_append, List.sum_append, List.map_map, Function.comp_def, List.append_assoc,
        List.singleton_append, mul_smul, List.smul_sum]

end split

/-! ## The cube-invariant sector -/

section chamber

variable {G : YM.Gauge} {C : YM.Family G} {T : YM.Table C.book} (V : YM.OS.Chamber T YM.timeAxis)
  (H : T.RealSpin)

/-- **The cube-invariant sector**: the vectors fixed by all 48 spatial signed permutations of the cube. -/
def CubeFixed (y : V.H) : Prop := ∀ g : Cube, rep V H g.val (cube_spatial g) y = y

lemma cubeFixed_E (t : ℝ≥0) {y : V.H} (hy : CubeFixed V H y) : CubeFixed V H (V.flow.E t y) :=
  fun g => by rw [rep_E, hy g]

lemma cubeFixed_off {y : V.H} (hy : CubeFixed V H y) : CubeFixed V H (offVacuum V y) := fun g => by
  simp only [offVacuum, map_sub, map_smul, rep_omega, hy g]

/-- **The gap of the cube-invariant sector**: one step contracts every cube-invariant vector off the vacuum. -/
def CubeGap (ℓ : ℝ≥0) (κ : ℝ) : Prop :=
  ∀ y : V.H, CubeFixed V H y → inner ℂ V.omega y = 0 → ‖V.flow.E ℓ y‖ ≤ κ * ‖y‖

/-- **The 48 copies of a real word give a cube-invariant vector.** -/
lemma cubeFixed_confP (hb : T.Basic) {X : C.book.Word} (hX : RealWord X)
    (hp : Positive (confP X fun _ => true) timeAxis) : CubeFixed V H (V.GNS.plant ⟨_, hp⟩) := fun g => by
  rw [rep_plant]
  exact plant_perm V hb (act_confP_perm g hX) _ _

omit H in
lemma inner_E_double (t : ℝ≥0) (u : V.H) : inner ℂ u (V.flow.E (t + t) u) = (‖V.flow.E t u‖ : ℂ) ^ 2 := by
  rw [V.flow.time, ContinuousLinearMap.comp_apply, ← V.flow.swing, inner_self_eq_norm_sq_to_K]
  rfl

omit H in
lemma pyth (hb : T.Basic) (t : ℝ≥0) (z : V.H) :
    ‖V.flow.E t z‖ ^ 2 = ‖inner ℂ V.omega z‖ ^ 2 + ‖V.flow.E t (offVacuum V z)‖ ^ 2 := by
  have hd := omega_smul_add_offVacuum (V := V) z
  have hy'0 : inner ℂ V.omega (offVacuum V z) = 0 := inner_omega_offVacuum hb z
  have hE : V.flow.E t z = inner ℂ V.omega z • V.omega + V.flow.E t (offVacuum V z) := by
    conv_lhs => rw [← hd]
    rw [map_add, map_smul, E_omega]
  have hE0 : inner ℂ V.omega (V.flow.E t (offVacuum V z)) = 0 := by rw [inner_omega_E, hy'0]
  rw [hE, norm_sq_omega_add hb _ _ hE0]

omit H in
lemma offVacuum_add (x y : V.H) : offVacuum V (x + y) = offVacuum V x + offVacuum V y := by
  simp only [offVacuum, inner_add_right, add_smul]
  abel

omit H in
lemma offVacuum_smul (c : ℂ) (x : V.H) : offVacuum V (c • x) = c • offVacuum V x := by
  simp only [offVacuum, inner_smul_right, mul_smul, smul_sub]

omit H in
lemma offVacuum_zero : offVacuum V 0 = 0 := by
  simp [offVacuum]

omit H in
/-- A bound on the off-vacuum parts of the summands bounds the off-vacuum part of the sum. -/
theorem bound_of_split {ℓ : ℝ≥0} {κ : ℝ} (hκ : 0 ≤ κ) : ∀ (l : List (ℂ × V.H)),
    (∀ q ∈ l, ∃ K, 0 ≤ K ∧ ∀ N : ℕ, ‖V.flow.E (N • ℓ) (offVacuum V q.2)‖ ^ 2 ≤ κ ^ N * K) →
    ∃ B, 0 ≤ B ∧ ∀ N : ℕ,
      ‖V.flow.E (N • ℓ) (offVacuum V (l.map fun q => q.1 • q.2).sum)‖ ≤ Real.sqrt κ ^ N * B
  | [], _ => ⟨0, le_rfl, fun N => by simp [offVacuum_zero]⟩
  | (c, z) :: l, hl => by
    obtain ⟨B, hB0, hB⟩ := bound_of_split hκ l (fun q hq => hl q (List.mem_cons_of_mem _ hq))
    obtain ⟨K, hK0, hK⟩ := hl (c, z) (List.mem_cons_self ..)
    refine ⟨‖c‖ * Real.sqrt K + B, by positivity, fun N => ?_⟩
    simp only [List.map_cons, List.sum_cons, offVacuum_add, offVacuum_smul, map_add, map_smul]
    have h1 := le_sqrt_pow (norm_nonneg _) hκ hK0 N (hK N)
    calc _ ≤ ‖c • V.flow.E (N • ℓ) (offVacuum V z)‖
          + ‖V.flow.E (N • ℓ) (offVacuum V (l.map fun q => q.1 • q.2).sum)‖ := norm_add_le _ _
      _ ≤ ‖c‖ * (Real.sqrt κ ^ N * Real.sqrt K) + Real.sqrt κ ^ N * B := by
          rw [norm_smul]
          exact add_le_add (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)) (hB N)
      _ = Real.sqrt κ ^ N * (‖c‖ * Real.sqrt K + B) := by ring

omit H in
/-- **From real words to all words**: a bound on every real future word bounds every future word. -/
theorem bound_all (hb : T.Basic) {ℓ : ℝ≥0} {κ : ℝ} (hκ : 0 ≤ κ)
    (hreal : ∀ w : C.book.Word, RealWord w → Positive w timeAxis →
      ∃ K, 0 ≤ K ∧ ∀ N : ℕ, ‖V.flow.E (N • ℓ) (offVacuum V (plantW V w))‖ ^ 2 ≤ κ ^ N * K)
    (w : C.book.Word) :
    ∃ K, 0 ≤ K ∧ ∀ N : ℕ, ‖V.flow.E (N • ℓ) (offVacuum V (plantW V w))‖ ^ 2 ≤ κ ^ N * K := by
  by_cases hw : Positive w timeAxis
  · obtain ⟨l, hl, he⟩ := split_real V hb w []
    simp only [List.nil_append] at he
    obtain ⟨B, hB0, hB⟩ := bound_of_split V hκ (l.map fun q => (q.1, plantW V q.2)) (by
      intro q hq
      obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
      exact hreal q'.2 (hl q' hq').1 (positive_congr_fst (hl q' hq').2.symm hw))
    refine ⟨B ^ 2, sq_nonneg _, fun N => ?_⟩
    have hBN := hB N
    rw [List.map_map] at hBN
    rw [he]
    calc _ ≤ (Real.sqrt κ ^ N * B) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hBN 2
      _ = κ ^ N * B ^ 2 := by rw [mul_pow, ← pow_mul, mul_comm N 2, pow_mul, Real.sq_sqrt hκ]
  · refine ⟨0, le_rfl, fun N => ?_⟩
    rw [plantW_not V hw, offVacuum_zero, map_zero, norm_zero]
    simp

end chamber

/-! ## Two real inequalities -/

lemma root48 {X c₀ B : ℝ} (hc : 0 ≤ c₀) (hX : c₀ ≤ X) (h : X ^ 48 ≤ c₀ ^ 48 + B) :
    X - c₀ ≤ B ^ (1 / 48 : ℝ) := by
  have h1 : (X - c₀) ^ 48 + c₀ ^ 48 ≤ X ^ 48 := by
    have := pow_add_pow_le (sub_nonneg.mpr hX) hc (by norm_num : (48 : ℕ) ≠ 0)
    rwa [sub_add_cancel] at this
  have h2 : (X - c₀) ^ 48 ≤ B := by linarith
  calc X - c₀ = ((X - c₀) ^ 48) ^ (1 / 48 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (sub_nonneg.mpr hX)]
        norm_num
    _ ≤ B ^ (1 / 48 : ℝ) := Real.rpow_le_rpow (by positivity) h2 (by norm_num)

lemma rpow_split {κ M : ℝ} (hκ : 0 ≤ κ) (hM : 0 ≤ M) (N : ℕ) :
    ((κ ^ N) ^ 2 * M) ^ (1 / 48 : ℝ) = (κ ^ (1 / 24 : ℝ)) ^ N * M ^ (1 / 48 : ℝ) := by
  rw [Real.mul_rpow (by positivity) hM, ← pow_mul, ← Real.rpow_natCast κ (N * 2), ← Real.rpow_mul hκ,
    ← Real.rpow_natCast (κ ^ (1 / 24 : ℝ)) N, ← Real.rpow_mul hκ]
  congr 2
  push_cast
  ring

/-! ## The selected phase -/

section near

variable {G : Gauge} {L : Register G}

lemma ptE_time0 (a : ℝ) : (a • ptE) timeAxis = 0 := by
  simp [ptE, p0, timeAxis]

lemma eventually_near (w : L.Word) : ∀ᶠ a in atTop, 0 < a ∧ Near a (carry w (a • ptE)) := by
  have h1 : ∀ p ∈ w, ∀ᶠ a : ℝ in atTop, 2 * (|p.1 0| + |p.1 1| + |p.1 2|) < a := fun p _ => eventually_gt_atTop _
  filter_upwards [eventually_list w h1, eventually_gt_atTop 0] with a ha ha0
  refine ⟨ha0, fun p hp => ?_⟩
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  have hqa := ha q hq
  have e0 : (q.1 + a • ptE) 0 - 3 * a = q.1 0 := by simp [ptE, p0]; ring
  have e1 : (q.1 + a • ptE) 1 - 2 * a = q.1 1 := by simp [ptE, p0]; ring
  have e2 : (q.1 + a • ptE) 2 - a = q.1 2 := by simp [ptE, p0]
  refine ⟨?_, ?_, ?_⟩
  · show |(q.1 + a • ptE) 0 - 3 * a| < a / 2
    rw [e0]
    linarith [abs_nonneg (q.1 1), abs_nonneg (q.1 2)]
  · show |(q.1 + a • ptE) 1 - 2 * a| < a / 2
    rw [e1]
    linarith [abs_nonneg (q.1 0), abs_nonneg (q.1 2)]
  · show |(q.1 + a • ptE) 2 - a| < a / 2
    rw [e2]
    linarith [abs_nonneg (q.1 0), abs_nonneg (q.1 1)]

end near

/-! ## The bound for a real word, in a chamber -/

section real

variable {G : YM.Gauge} {C : YM.Family G} {S T : YM.Table C.book} (R : S.Rotation)
  (V : YM.OS.Chamber T YM.timeAxis) (Pd : Spread V)
variable (H : S.RealSpin) (P : DiffPlan S) (hL : R.Laws P H) (hb : T.Basic) (hr : T.respects S)
  (hO : R.Oriented T) (HT : T.RealSpin) (hu : V.UniqueHeat) (hhom : T.Homogeneous)

include R V Pd H P hL hb hr hO HT hu hhom in
/-- **The bound for a real word, from the gap of the cube-invariant sector.** The chessboard bounds the 48th power
of the word's correlation by the correlation of its 48 copies at `a·g(3, 2, 1)` (`CubeSchwarz.corr_chessboard`);
for a real word the copies' vector is cube-invariant, so the gap bounds its part off the vacuum by `κ^{2N}‖v‖²`; as
`a → ∞` the copies cluster (`CubeCluster.cube_cluster`): the vacuum part tends to the 48th power of the word's, and
`‖v‖²` to a limit `M`. The root of `(X − c₀)⁴⁸ ≤ X⁴⁸ − c₀⁴⁸ ≤ κ^{2N} M` gives the rate `κ^{1/24}`. -/
theorem real_bound {ℓ : ℝ≥0} {κ : ℝ} (hκ0 : 0 ≤ κ) (hg : CubeGap V HT ℓ κ)
    {w : C.book.Word} (hreal : RealWord w) (hw : Positive w timeAxis) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, ‖V.flow.E (N • ℓ) (V.GNS.plant ⟨w, hw⟩)‖ ^ 2
      ≤ ‖inner ℂ V.omega (V.GNS.plant ⟨w, hw⟩)‖ ^ 2 + (κ ^ (1 / 24 : ℝ)) ^ N * K := by
  have hs := hb.toSymmetric
  -- the two clustering limits
  have hlimΩ := cube_cluster R V Pd hb hu hhom hr hO (fun k => copy k w) (fun k => distinct_copy k hw.1)
  have hlimN := cube_cluster R V Pd hb hu hhom hr hO
    (fun k => reflect (copy k w) timeAxis ++ copy k w) (fun k => twoSides (positive_copy k hw) (positive_copy k hw))
  obtain ⟨M, hM⟩ : ∃ M, M = ∏ k, T.expect (reflect (copy k w) timeAxis ++ copy k w) := ⟨_, rfl⟩
  rw [← hM] at hlimN
  have hSz : inner ℂ V.omega (V.GNS.plant ⟨w, hw⟩) = T.expect w := by
    rw [← plantW_eq V hw]
    exact inner_omega_plantW V hw
  have hprod : ∏ k, T.expect (copy k w) = T.expect w ^ 48 := by
    rw [Finset.prod_congr rfl fun k _ => expect_copy_real HT hs k hw.1 hreal, Finset.prod_const,
      Finset.card_univ, card_cube]
  rw [hprod] at hlimΩ
  -- the copies' vector, for large `a`
  have hstep : ∀ᶠ a in atTop, ∃ (hp : Positive (confP (carry w (a • ptE)) fun _ => true) timeAxis),
      (∀ N : ℕ, (‖V.flow.E (N • ℓ) (V.GNS.plant ⟨w, hw⟩)‖ ^ 2) ^ 48
        ≤ ‖V.flow.E (N • ℓ) (V.GNS.plant ⟨_, hp⟩)‖ ^ 2) ∧
      inner ℂ V.omega (V.GNS.plant ⟨_, hp⟩) = T.expect (config (fun k => copy k w) a) ∧
      ‖V.GNS.plant ⟨_, hp⟩‖ ^ 2 = (T.expect (config (fun k => reflect (copy k w) timeAxis ++ copy k w) a)).re := by
    filter_upwards [eventually_near w] with a ⟨ha, hN⟩
    let u : Cross timeAxis := ⟨a • ptE, ptE_time0 a⟩
    have hwa : Positive (carry w (a • ptE)) timeAxis := (YM.OS.over ⟨w, hw⟩ u).property
    have hp := positive_confP ha hwa hN
    refine ⟨hp, fun N => ?_, ?_, ?_⟩
    · have hc := corr_chessboard R V H P hL hb hr hO HT ha hwa hN (N • ℓ + N • ℓ)
      rw [inner_E_double, inner_E_double, norm_pow, norm_pow, Complex.norm_real, Complex.norm_real, norm_norm,
        norm_norm] at hc
      have e : ‖V.flow.E (N • ℓ) (V.GNS.plant ⟨carry w (a • ptE), hwa⟩)‖
          = ‖V.flow.E (N • ℓ) (V.GNS.plant ⟨w, hw⟩)‖ := norm_E_over V (N • ℓ) ⟨w, hw⟩ u
      rw [e] at hc
      exact hc
    · rw [← plantW_eq V hp, inner_omega_plantW V hp, confP_config]
    · have hd : distinct (reflect (confP (carry w (a • ptE)) fun _ => true) timeAxis
          ++ confP (carry w (a • ptE)) fun _ => true) := twoSides hp hp
      have hpe := pair_config_perm w a
      rw [← confP_config] at hpe
      rw [T.order hs hd hpe.symm]
      have := inner_self_eq_norm_sq (𝕜 := ℂ) (V.GNS.plant ⟨_, hp⟩)
      rw [V.GNS.measure] at this
      exact this.symm
  have hre : Tendsto (fun a => (T.expect (config (fun k => reflect (copy k w) timeAxis ++ copy k w) a)).re) atTop
      (𝓝 M.re) := (Complex.continuous_re.tendsto _).comp hlimN
  have hM0 : 0 ≤ M.re := ge_of_tendsto hre (hstep.mono fun a ⟨_, _, _, h3⟩ => h3 ▸ sq_nonneg _)
  refine ⟨M.re ^ (1 / 48 : ℝ), Real.rpow_nonneg hM0 _, fun N => ?_⟩
  have hev : ∀ᶠ a in atTop, (‖V.flow.E (N • ℓ) (V.GNS.plant ⟨w, hw⟩)‖ ^ 2) ^ 48
      ≤ ‖T.expect (config (fun k => copy k w) a)‖ ^ 2
        + (κ ^ N) ^ 2 * (T.expect (config (fun k => reflect (copy k w) timeAxis ++ copy k w) a)).re := by
    filter_upwards [hstep] with a ⟨hp, h1, h2, h3⟩
    have hsb := sector_bound V hb (P := CubeFixed V HT) (fun t y hy => cubeFixed_E V HT t hy)
      (fun y hy => cubeFixed_off V HT hy) hg hκ0 N (cubeFixed_confP V HT hb (real_carry hreal) hp)
    rw [h2, h3] at hsb
    exact (h1 N).trans hsb
  have hlimR : Tendsto (fun a => ‖T.expect (config (fun k => copy k w) a)‖ ^ 2
      + (κ ^ N) ^ 2 * (T.expect (config (fun k => reflect (copy k w) timeAxis ++ copy k w) a)).re) atTop
      (𝓝 (‖T.expect w ^ 48‖ ^ 2 + (κ ^ N) ^ 2 * M.re)) :=
    ((hlimΩ.norm).pow 2).add (tendsto_const_nhds.mul hre)
  have hlim := ge_of_tendsto hlimR hev
  have hc48 : ‖T.expect w ^ 48‖ ^ 2 = (‖inner ℂ V.omega (V.GNS.plant ⟨w, hw⟩)‖ ^ 2) ^ 48 := by
    rw [hSz, norm_pow, ← pow_mul, ← pow_mul, mul_comm]
  rw [hc48] at hlim
  have hcX : ‖inner ℂ V.omega (V.GNS.plant ⟨w, hw⟩)‖ ^ 2 ≤ ‖V.flow.E (N • ℓ) (V.GNS.plant ⟨w, hw⟩)‖ ^ 2 := by
    rw [pyth V hb]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have h := root48 (sq_nonneg _) hcX hlim
  rw [rpow_split hκ0 hM0] at h
  linarith

end real

/-! ## The door through the selected phase -/

section door

open YM.Spec YM.OPE YM.OPE.Orbits YM.Boundary

variable {g : GaugeGroup} {C : Family g.core} {o : Extraction.Order} {S : Table C.book} (F : Final C o S)
  (Q : Reader F.sector.derivatives F.sector.turns F.room.kernel.spin)

/-- **The selected phase: the bound for every future word**, from the gap of its cube-invariant sector. Real words
by `real_bound`; every word is a sum of real words at the same points (`split_real`, `bound_all`). -/
theorem selected_word_bound {ℓ : ℝ≥0} {κ : ℝ} (hκ0 : 0 ≤ κ)
    (hg : CubeGap F.α.leaps (F.phase.phase.states F.α.atPoint).spin ℓ κ) {w : C.book.Word}
    (hw : Positive w timeAxis) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, ‖F.α.leaps.flow.E (N • ℓ) (F.α.leaps.GNS.plant ⟨w, hw⟩)‖ ^ 2
      ≤ ‖inner ℂ F.α.leaps.omega (F.α.leaps.GNS.plant ⟨w, hw⟩)‖ ^ 2 + (κ ^ (1 / 24 : ℝ)) ^ N * K := by
  have hb := (F.phase.phase.states F.α.atPoint).laws
  have hκ' : 0 ≤ κ ^ (1 / 24 : ℝ) := Real.rpow_nonneg hκ0 _
  obtain ⟨K, hK0, hK⟩ := bound_all F.α.leaps hb hκ' (fun w' hr' hw' => by
      obtain ⟨K, hK0, hK⟩ := real_bound F.sector.turns F.α.leaps F.α.slabs F.room.kernel.spin
        F.sector.derivatives F.phase.transport.spots hb (fun d => (F.phase.phase.retains F.α.atPoint d).symm.le)
        (F.phase.phase.sym F.α.atPoint) (F.phase.phase.states F.α.atPoint).spin F.phase.phase.heat
        (F.phase.phase.states F.α.atPoint).translations hκ0 hg hr' hw'
      refine ⟨K, hK0, fun N => ?_⟩
      have h1 := hK N
      rw [pyth F.α.leaps hb] at h1
      rw [plantW_eq F.α.leaps hw']
      linarith) w
  refine ⟨K, hK0, fun N => ?_⟩
  rw [pyth F.α.leaps hb]
  have h1 := hK N
  rw [plantW_eq F.α.leaps hw] at h1
  linarith

/-- **The gap of the cube-invariant sector of the selected phase gives decay of every word of the selected phase**,
at the rate `−log κ / (48ℓ)`. -/
theorem diagonalDecay_of_cubeGap {ℓ : ℝ≥0} {κ : ℝ} (hℓ : 0 < ℓ) (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (hg : CubeGap F.α.leaps (F.phase.phase.states F.α.atPoint).spin ℓ κ) :
    (hierarchy F Q).DiagonalDecay starTag (-Real.log (κ ^ (1 / 24 : ℝ)) / (2 * ℓ)) :=
  diagonalDecay_of_placed F Q hℓ (Real.rpow_pos_of_pos hκ0 _) (Real.rpow_lt_one hκ0.le hκ1 (by norm_num))
    fun _ h' => selected_word_bound F hκ0.le hg h'.1

theorem hasMassGap_of_cubeGap {order : ℕ → ℕ} (hT : (hierarchy F Q).Properties order) {ℓ : ℝ≥0} {κ : ℝ}
    (hℓ : 0 < ℓ) (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (hg : CubeGap F.α.leaps (F.phase.phase.states F.α.atPoint).spin ℓ κ) :
    ∃ Δ : ℝ, (hierarchy F Q).theory.HasMassGap Δ :=
  ⟨_, Hierarchy.hasMassGap_of_diagonalDecay hT (hierarchy_euclideanVectorsWith F Q)
    (div_pos (neg_pos.mpr (Real.log_neg (Real.rpow_pos_of_pos hκ0 _) (Real.rpow_lt_one hκ0.le hκ1 (by norm_num))))
      (mul_pos two_pos (by exact_mod_cast hℓ)))
    (diagonalDecay_of_cubeGap F Q hℓ hκ0 hκ1 hg)⟩

end door

/-- **The gap of the cube-invariant sector of the selected phase (open).** For every family with the data of the
construction, one step of the selected phase's transfer contracts, by some `κ < 1`, every vector fixed by the 48
signed permutations of the spatial cube and orthogonal to the vacuum. Nothing is asked of the other nine
representations of the cube group. -/
def SelectedCubeGap : Prop :=
  ∀ (g : GaugeGroup), g.IsSimple → ∀ (C : YM.Family g.core) (o : YM.Extraction.Order) (S : YM.Table C.book)
    (F : YM.Spec.Final C o S), ∃ (ℓ : ℝ≥0) (κ : ℝ), 0 < ℓ ∧ 0 < κ ∧ κ < 1 ∧
      CubeGap F.α.leaps (F.phase.phase.states F.α.atPoint).spin ℓ κ

/-- **The door**: the gap of the cube-invariant sector of the selected phase gives the terminal. -/
theorem jointExistenceWithGap_of_selectedCubeGap (h : SelectedCubeGap) : JointExistenceWithGap := by
  intro g hg
  obtain ⟨C, -, -, hreg, orders⟩ := YangMills.constructed.{0, 0} g hg 1 zero_lt_one
  refine ⟨wilsonFamily C, hreg, fun p hp => ?_⟩
  obtain ⟨q, S, F, L, Q, M, X, core, -⟩ := orders ⟨.full, ⟨p, hp⟩⟩
  obtain ⟨ℓ, κ, hℓ, hκ0, hκ1, hc⟩ := h g hg C _ S F
  obtain ⟨Δ, hΔ⟩ := hasMassGap_of_cubeGap F Q core hℓ hκ0 hκ1 hc
  exact ⟨q.per, q.per.monotone, hierarchy F Q, core, Δ, hΔ⟩

/-- **The cube-invariant gap is weaker than the fully even gap** (`ThreeMirrors.SelectedFullEvenGap`): the mirrors
of the three axes are among the 48. -/
theorem selectedCubeGap_of_selectedFullEvenGap (h : SelectedFullEvenGap) : SelectedCubeGap := by
  intro g hg C o S F
  obtain ⟨ℓ, κ, hℓ, hκ0, hκ1, hc⟩ := h g hg C o S F
  refine ⟨ℓ, κ, hℓ, hκ0, hκ1, fun y hy hy0 => hc y ?_ hy0⟩
  exact ⟨hy ⟨Signed.mirror 0, (spatial_mirror axis0_ne).1, (spatial_mirror axis0_ne).2⟩,
    hy ⟨Signed.mirror 1, (spatial_mirror axis1_ne).1, (spatial_mirror axis1_ne).2⟩,
    hy ⟨Signed.mirror 2, (spatial_mirror axis2_ne).1, (spatial_mirror axis2_ne).2⟩⟩

end YangMills.CubeGap
