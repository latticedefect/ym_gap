import YMGap.CycleDoorQ
import YMGap.TwoComponent

/-!
# `SO(3) × ℤ_q` is simple: the Lie algebra of a block product with a finite factor (2026-11-24)

## Where this comes from

Tom, 2026-11-24: "okay prove simplicity and wire it up". The block door (`SectorProductQ`, `CycleDoorQ`) works at every
simple `G₀ × ℤ_q`, the block product `gaugeProd G₀ (ZqG q)`; whether `SO(3) × ℤ_q` is simple as their `GaugeGroup`
was left open. Here it is proved for every `q`, for any finite second factor in place of `ℤ_q`.

## How

Their `GaugeGroup.IsSimple` is a statement about the Lie algebra, the matrices whose exponentials stay in the group.
For the block product:

* `exp(diag(A, B)) = diag(exp A, exp B)` (`exp_blk`, `NormedSpace.map_exp` of the block ring map `blkRing`), so a
  generator of each factor gives one of the product (`blk_mem_lie`).
* Conversely the exponentials of a generator `X` of the product are block-diagonal, so every off-diagonal entry of
  `t ↦ exp(tX)` is constantly `0` and its derivative at `0`, the entry of `X`, is `0` (`entry_zero`, as the record's
  `Centreless.lie_mul_E`); hence `X = diag(A, B)` with `A`, `B` generators of the factors (`lie_blk`).
* A finite gauge group has no generator but `0`: `t ↦ exp(tB)` is a continuous curve into a finite, hence discrete,
  set, so it is constant `1` and its derivative `B` is `0` (`lie_zero_of_finite`).

So for a finite `G₂` the Lie algebra of `G₁ × G₂` is `{diag(A, 0) : A ∈ lie G₁}`, and `A ↦ diag(A, 0)` (`iota`) is an
injective linear map keeping commutators (`iota_br`): ideals correspond, and **`isSimple_prod_iff`**: `G₁ × G₂` is
simple exactly when `G₁` is.

## What is here

* `blk₁`, `blk₂`, `blkP`, `blkP_ext`, `blk_zero`, `blk_add`, `blk_sub`, `blk_smul`, `blkRing`, **`exp_blk`**,
  `eq_blk_of_off`.
* `mat_prod`, **`blk_mem_lie`**, `entry_zero`, **`lie_blk`**, **`lie_zero_of_finite`**.
* `iota`, `iota_br`, `lie_eq_iota`, **`isSimple_prod`**, **`simple_of_prod`**, **`isSimple_prod_iff`**.
* `finite_ZqG`, `lie_zero_ZqG`, **`isSimple_SOZq`**: `SO(3) × ℤ_q` is simple for every `q`; `isBlockZq_SOZq`;
  `exists_family_SOZq`: their construction returns a penalty-one family there, so the block door's input at it is not
  vacuous; **`jointExistenceWithGapAt_SOZq`**: the terminal at `SO(3) × ℤ_q` from the time defect of `SO(3) ⊕ 1₄` at
  `w₁ β` alone.
* `BlockTimeInputSimple` (the block input by the simple factor `G₀`), **`blockTimeInput_iff`** (the same as
  `CycleDoorQ.BlockTimeInput`, by `isSimple_prod_iff`), and the door **`jointExistenceWithGap_of_blockTimeSimple`**:
  the terminal from the connected terminal, `SOInput₂`, `BlockTimeInputSimple` and `ComponentsOffBlock`.

## What is open

The time half itself (`CycleDoorQ.TimeHalfQ`): the time defect of `G₀` at `w₁ β` along every family of `G₀ × ℤ_q`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.BlockSimple

open Matrix NormedSpace
open scoped Matrix.Norms.Frobenius
open YM YangMills.BlockProduct

/-! ## 1. Blocks -/

section Blocks

variable (G₁ G₂ : Gauge)

/-- The upper-left block. -/
def blk₁ (M : (prodGauge G₁ G₂).Mat) : G₁.Mat := fun a b =>
  M (blockEquiv G₁ G₂ (Sum.inl a)) (blockEquiv G₁ G₂ (Sum.inl b))

/-- The lower-right block. -/
def blk₂ (M : (prodGauge G₁ G₂).Mat) : G₂.Mat := fun a b =>
  M (blockEquiv G₁ G₂ (Sum.inr a)) (blockEquiv G₁ G₂ (Sum.inr b))

variable {G₁ G₂}

lemma blk_apply (A : G₁.Mat) (B : G₂.Mat) (x y : Fin (G₁.n + 1) ⊕ Fin (G₂.n + 1)) :
    blk G₁ G₂ A B (blockEquiv G₁ G₂ x) (blockEquiv G₁ G₂ y) = Matrix.fromBlocks A 0 0 B x y := by
  simp [blk, Matrix.reindex_apply]

lemma blk₁_blk (A : G₁.Mat) (B : G₂.Mat) : blk₁ G₁ G₂ (blk G₁ G₂ A B) = A := by
  funext a b; simp [blk₁, blk_apply]

lemma blk₂_blk (A : G₁.Mat) (B : G₂.Mat) : blk₂ G₁ G₂ (blk G₁ G₂ A B) = B := by
  funext a b; simp [blk₂, blk_apply]

/-- The block matrix, typed as a matrix of the product. -/
def blkP (A : G₁.Mat) (B : G₂.Mat) : (prodGauge G₁ G₂).Mat := blk G₁ G₂ A B

lemma blkP_apply (A : G₁.Mat) (B : G₂.Mat) (x y : Fin (G₁.n + 1) ⊕ Fin (G₂.n + 1)) :
    blkP A B (blockEquiv G₁ G₂ x) (blockEquiv G₁ G₂ y) = Matrix.fromBlocks A 0 0 B x y := blk_apply A B x y

lemma blkP_ext {M N : (prodGauge G₁ G₂).Mat}
    (h : ∀ x y, M (blockEquiv G₁ G₂ x) (blockEquiv G₁ G₂ y) = N (blockEquiv G₁ G₂ x) (blockEquiv G₁ G₂ y)) :
    M = N := by
  funext i j
  obtain ⟨x, rfl⟩ := (blockEquiv G₁ G₂).surjective i
  obtain ⟨y, rfl⟩ := (blockEquiv G₁ G₂).surjective j
  exact h x y

lemma blk₁_blkP (A : G₁.Mat) (B : G₂.Mat) : blk₁ G₁ G₂ (blkP A B) = A := blk₁_blk A B
lemma blk₂_blkP (A : G₁.Mat) (B : G₂.Mat) : blk₂ G₁ G₂ (blkP A B) = B := blk₂_blk A B

lemma blk_zero : blkP (0 : G₁.Mat) (0 : G₂.Mat) = 0 := by
  refine blkP_ext fun x y => ?_
  rw [blkP_apply]; rcases x with a | a <;> rcases y with b | b <;> simp <;> rfl

lemma blk_add (A A' : G₁.Mat) (B B' : G₂.Mat) : blkP (A + A') (B + B') = blkP A B + blkP A' B' := by
  refine blkP_ext fun x y => ?_
  rw [Matrix.add_apply, blkP_apply, blkP_apply, blkP_apply]
  rcases x with a | a <;> rcases y with b | b <;> simp

lemma blk_sub (A A' : G₁.Mat) (B B' : G₂.Mat) : blkP (A - A') (B - B') = blkP A B - blkP A' B' := by
  refine blkP_ext fun x y => ?_
  rw [Matrix.sub_apply, blkP_apply, blkP_apply, blkP_apply]
  rcases x with a | a <;> rcases y with b | b <;> simp

lemma blk_smul (r : ℝ) (A : G₁.Mat) (B : G₂.Mat) : r • blkP A B = blkP (r • A) (r • B) := by
  refine blkP_ext fun x y => ?_
  rw [Matrix.smul_apply, blkP_apply, blkP_apply]
  rcases x with a | a <;> rcases y with b | b <;> simp

lemma blkP_mul (A A' : G₁.Mat) (B B' : G₂.Mat) : blkP (A * A') (B * B') = blkP A B * blkP A' B' :=
  blk_mul G₁ G₂ A A' B B'

lemma continuous_blk : Continuous fun p : G₁.Mat × G₂.Mat => blk G₁ G₂ p.1 p.2 :=
  (Continuous.matrix_fromBlocks continuous_fst continuous_const continuous_const continuous_snd).matrix_reindex _ _

/-- The block matrix as a ring homomorphism. -/
def blkRing : G₁.Mat × G₂.Mat →+* (prodGauge G₁ G₂).Mat where
  toFun p := blkP p.1 p.2
  map_one' := blk_one G₁ G₂
  map_mul' p p' := blkP_mul p.1 p'.1 p.2 p'.2
  map_zero' := blk_zero
  map_add' p p' := blk_add p.1 p'.1 p.2 p'.2

/-- **The exponential of a block-diagonal matrix is block-diagonal.** -/
lemma exp_blk (A : G₁.Mat) (B : G₂.Mat) : exp (blkP A B) = blkP (exp A) (exp B) := by
  have h := NormedSpace.map_exp (blkRing (G₁ := G₁) (G₂ := G₂)) continuous_blk (A, B)
  calc exp (blkP A B) = exp (blkRing (A, B)) := rfl
    _ = blkRing (exp (A, B)) := h.symm
    _ = blkRing (exp A, exp B) := by congr 1; exact Prod.ext (Prod.fst_exp _) (Prod.snd_exp _)

/-- A matrix with vanishing off-diagonal blocks is the block matrix of its diagonal blocks. -/
lemma eq_blk_of_off (M : (prodGauge G₁ G₂).Mat)
    (h₁₂ : ∀ a b, M (blockEquiv G₁ G₂ (Sum.inl a)) (blockEquiv G₁ G₂ (Sum.inr b)) = 0)
    (h₂₁ : ∀ a b, M (blockEquiv G₁ G₂ (Sum.inr a)) (blockEquiv G₁ G₂ (Sum.inl b)) = 0) :
    M = blkP (blk₁ G₁ G₂ M) (blk₂ G₁ G₂ M) := by
  refine blkP_ext fun x y => ?_
  rw [blkP_apply]
  rcases x with a | a <;> rcases y with b | b <;> simp [blk₁, blk₂, h₁₂, h₂₁]

end Blocks

/-! ## 2. The Lie algebra of a block product -/

section Lie

variable (G₁ G₂ : Gauge)

lemma exp_curve {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) : HasDerivAt (fun t : ℝ => exp (t • X)) X 0 := by
  simpa using! (hasDerivAt_exp_smul_const X (0 : ℝ))

/-- The matrix of an element of the product is the block matrix of two elements. -/
lemma mat_prod (u : (prodGauge G₁ G₂).El) : ∃ (a : G₁.El) (b : G₂.El), (prodGauge G₁ G₂).mat u = blkP (G₁.mat a) (G₂.mat b) := by
  obtain ⟨⟨a, b⟩, rfl⟩ := Phi_surjective G₁ G₂ u
  exact ⟨a, b, mat_Phi G₁ G₂ (a, b)⟩

variable {G₁ G₂}

/-- **Two generators give a generator of the product.** -/
theorem blk_mem_lie {A : G₁.Mat} {B : G₂.Mat} (hA : A ∈ G₁.lie) (hB : B ∈ G₂.lie) :
    blkP A B ∈ (prodGauge G₁ G₂).lie := by
  rw [YM.Gauge.mem_lie]
  intro t
  obtain ⟨a, ha⟩ := (YM.Gauge.mem_lie G₁).mp hA t
  obtain ⟨b, hb⟩ := (YM.Gauge.mem_lie G₂).mp hB t
  refine ⟨Phi G₁ G₂ (a, b), ?_⟩
  show blkP (G₁.mat a) (G₂.mat b) = _
  rw [ha, hb, blk_smul, exp_blk]

lemma entry_zero {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) (h : ∀ t : ℝ, exp (t • X) i j = 0) :
    X i j = 0 := by
  let L : Matrix (Fin N) (Fin N) ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun M => M i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let Lc := LinearMap.toContinuousLinearMap L
  have d := Lc.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (exp_curve X)
  have e : (Lc ∘ fun t : ℝ => exp (t • X)) = fun _ => (0 : ℂ) := funext fun t => h t
  rw [e] at d
  exact d.unique (hasDerivAt_const _ _)

/-- **Every generator of the product is the block matrix of a generator of each factor.** -/
theorem lie_blk {X : (prodGauge G₁ G₂).Mat} (hX : X ∈ (prodGauge G₁ G₂).lie) :
    X = blkP (blk₁ G₁ G₂ X) (blk₂ G₁ G₂ X) ∧ blk₁ G₁ G₂ X ∈ G₁.lie ∧ blk₂ G₁ G₂ X ∈ G₂.lie := by
  have hexp : ∀ t : ℝ, ∃ (a : G₁.El) (b : G₂.El), exp (t • X) = blkP (G₁.mat a) (G₂.mat b) := by
    intro t
    obtain ⟨u, hu⟩ := (YM.Gauge.mem_lie _).mp hX t
    obtain ⟨a, b, hab⟩ := mat_prod G₁ G₂ u
    exact ⟨a, b, by rw [← hu, hab]⟩
  have hX' : X = blkP (blk₁ G₁ G₂ X) (blk₂ G₁ G₂ X) := by
    refine eq_blk_of_off X (fun a b => entry_zero X _ _ fun t => ?_) (fun a b => entry_zero X _ _ fun t => ?_)
    · obtain ⟨u, v, h⟩ := hexp t; rw [h, blkP_apply]; rfl
    · obtain ⟨u, v, h⟩ := hexp t; rw [h, blkP_apply]; rfl
  refine ⟨hX', ?_, ?_⟩
  · rw [YM.Gauge.mem_lie]
    intro t
    obtain ⟨a, b, h⟩ := hexp t
    refine ⟨a, ?_⟩
    have := congrArg (blk₁ G₁ G₂) h
    rw [hX', blk_smul, exp_blk, blk₁_blkP, blk₁_blkP] at this
    exact this.symm
  · rw [YM.Gauge.mem_lie]
    intro t
    obtain ⟨a, b, h⟩ := hexp t
    refine ⟨b, ?_⟩
    have := congrArg (blk₂ G₁ G₂) h
    rw [hX', blk_smul, exp_blk, blk₂_blkP, blk₂_blkP] at this
    exact this.symm

/-- **A finite gauge group has no generators but `0`**: a continuous curve into a finite set is constant. -/
theorem lie_zero_of_finite {G : Gauge} (hfin : (Set.range G.mat).Finite) {B : G.Mat} (hB : B ∈ G.lie) : B = 0 := by
  have hcont : Continuous fun s : ℝ => exp (s • B) :=
    NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
  haveI : Finite ↥(Set.range G.mat) := hfin.to_subtype
  have hconst : ∀ t : ℝ, exp (t • B) = 1 := by
    intro t
    have := IsPreconnected.constant_of_mapsTo isPreconnected_univ hfin.isDiscrete hcont.continuousOn (fun s _ => (YM.Gauge.mem_lie G).mp hB s) (Set.mem_univ t) (Set.mem_univ 0)
    simpa using this
  have d := exp_curve B
  rw [show (fun t : ℝ => exp (t • B)) = fun _ => 1 from funext hconst] at d
  exact d.unique (hasDerivAt_const _ _)

end Lie

/-! ## 3. Simplicity of a block product with a finite factor -/

section Simple

variable (G₁ G₂ : Gauge)

/-- `A ↦ diag(A, 0)`. -/
def iota : G₁.Mat →ₗ[ℝ] (prodGauge G₁ G₂).Mat where
  toFun A := blkP A 0
  map_add' A A' := by rw [← blk_add, add_zero]
  map_smul' r A := by rw [RingHom.id_apply, blk_smul, smul_zero]

variable {G₁ G₂}

lemma iota_apply (A : G₁.Mat) : iota G₁ G₂ A = blkP A 0 := rfl

lemma iota_br (A A' : G₁.Mat) :
    iota G₁ G₂ A * iota G₁ G₂ A' - iota G₁ G₂ A' * iota G₁ G₂ A = iota G₁ G₂ (A * A' - A' * A) := by
  simp only [iota_apply, ← blkP_mul, ← blk_sub, mul_zero, sub_zero]

lemma blk₁_iota (A : G₁.Mat) : blk₁ G₁ G₂ (iota G₁ G₂ A) = A := blk₁_blkP A 0

lemma iota_eq_zero {A : G₁.Mat} (h : iota G₁ G₂ A = 0) : A = 0 := by
  have := congrArg (blk₁ G₁ G₂) h
  rw [blk₁_iota, ← blk_zero, blk₁_blkP] at this
  exact this

variable (h₂ : ∀ B ∈ G₂.lie, B = 0)
include h₂

lemma lie_eq_iota {X : (prodGauge G₁ G₂).Mat} (hX : X ∈ (prodGauge G₁ G₂).lie) :
    X = iota G₁ G₂ (blk₁ G₁ G₂ X) ∧ blk₁ G₁ G₂ X ∈ G₁.lie := by
  obtain ⟨e, h1, h2⟩ := lie_blk hX
  refine ⟨?_, h1⟩
  rw [iota_apply, ← h₂ _ h2]
  exact e

omit h₂ in
lemma iota_mem {A : G₁.Mat} (hA : A ∈ G₁.lie) : iota G₁ G₂ A ∈ (prodGauge G₁ G₂).lie :=
  blk_mem_lie hA (zero_mem _)

/-- **A block product with a factor whose Lie algebra is zero is simple when the other factor is.** -/
theorem isSimple_prod (h₁ : G₁.Simple) : (SectorProductQ.gaugeProd G₁ G₂).IsSimple := by
  obtain ⟨⟨X, hX, Y, hY, hXY⟩, hI⟩ := h₁
  show (∃ X ∈ (prodGauge G₁ G₂).lie, ∃ Y ∈ (prodGauge G₁ G₂).lie, X * Y - Y * X ≠ 0) ∧
    ∀ ideal : Submodule ℝ (prodGauge G₁ G₂).Mat, ideal ≤ (prodGauge G₁ G₂).lie →
      (∀ X ∈ (prodGauge G₁ G₂).lie, ∀ Y ∈ ideal, X * Y - Y * X ∈ ideal) →
      ideal = ⊥ ∨ ideal = (prodGauge G₁ G₂).lie
  refine ⟨⟨iota G₁ G₂ X, iota_mem hX, iota G₁ G₂ Y, iota_mem hY, ?_⟩, fun I hIle hIid => ?_⟩
  · rw [iota_br]; exact fun h0 => hXY (iota_eq_zero h0)
  · set J := I.comap (iota G₁ G₂) with hJ
    have hJle : J ≤ G₁.lie := fun A hA => by
      have := (lie_eq_iota h₂ (hIle hA)).2
      rwa [blk₁_iota] at this
    have hJid : ∀ X ∈ G₁.lie, ∀ Y ∈ J, X * Y - Y * X ∈ J := fun X hX Y hY => by
      show iota G₁ G₂ (X * Y - Y * X) ∈ I
      rw [← iota_br]
      exact hIid _ (iota_mem hX) _ hY
    rcases hI J hJle hJid with h | h
    · left
      refine (Submodule.eq_bot_iff I).mpr fun Z hZ => ?_
      obtain ⟨e, -⟩ := lie_eq_iota h₂ (hIle hZ)
      have hm : blk₁ G₁ G₂ Z ∈ J := by
        show iota G₁ G₂ (blk₁ G₁ G₂ Z) ∈ I
        rw [← e]; exact hZ
      rw [h, Submodule.mem_bot] at hm
      rw [e, hm, map_zero]
    · right
      refine le_antisymm hIle fun Z hZ => ?_
      obtain ⟨e, hl⟩ := lie_eq_iota h₂ hZ
      have hm : blk₁ G₁ G₂ Z ∈ J := by rw [h]; exact hl
      rw [e]
      exact hm

/-- **Conversely, the simple factor is simple when the product is.** -/
theorem simple_of_prod (h : (SectorProductQ.gaugeProd G₁ G₂).IsSimple) : G₁.Simple := by
  change (∃ X ∈ (prodGauge G₁ G₂).lie, ∃ Y ∈ (prodGauge G₁ G₂).lie, X * Y - Y * X ≠ 0) ∧
    ∀ ideal : Submodule ℝ (prodGauge G₁ G₂).Mat, ideal ≤ (prodGauge G₁ G₂).lie →
      (∀ X ∈ (prodGauge G₁ G₂).lie, ∀ Y ∈ ideal, X * Y - Y * X ∈ ideal) →
      ideal = ⊥ ∨ ideal = (prodGauge G₁ G₂).lie at h
  obtain ⟨⟨X, hX, Y, hY, hXY⟩, hI⟩ := h
  obtain ⟨eX, hX1⟩ := lie_eq_iota h₂ hX
  obtain ⟨eY, hY1⟩ := lie_eq_iota h₂ hY
  refine ⟨⟨blk₁ G₁ G₂ X, hX1, blk₁ G₁ G₂ Y, hY1, fun h0 => hXY ?_⟩, fun J hJle hJid => ?_⟩
  · rw [eX, eY, iota_br, h0, map_zero]
  · set I := J.map (iota G₁ G₂) with hIdef
    have hIle : I ≤ (prodGauge G₁ G₂).lie := by
      rintro Z ⟨A, hA, rfl⟩
      exact iota_mem (hJle hA)
    have hIid : ∀ X ∈ (prodGauge G₁ G₂).lie, ∀ Y ∈ I, X * Y - Y * X ∈ I := by
      rintro X hX Y ⟨B, hB, rfl⟩
      obtain ⟨eX, hX1⟩ := lie_eq_iota h₂ hX
      rw [eX, iota_br]
      exact ⟨_, hJid _ hX1 _ hB, rfl⟩
    rcases hI I hIle hIid with h | h
    · left
      refine (Submodule.eq_bot_iff J).mpr fun A hA => ?_
      have : iota G₁ G₂ A ∈ I := ⟨A, hA, rfl⟩
      rw [h, Submodule.mem_bot] at this
      exact iota_eq_zero this
    · right
      refine le_antisymm hJle fun A hA => ?_
      have : iota G₁ G₂ A ∈ I := by rw [h]; exact iota_mem hA
      obtain ⟨B, hB, he⟩ := this
      have := congrArg (blk₁ G₁ G₂) he
      rw [blk₁_iota, blk₁_iota] at this
      rwa [← this]

omit h₂ in
/-- **Simplicity of a block product with a finite factor**: `G₁ × G₂` is simple exactly when `G₁` is. -/
theorem isSimple_prod_iff (hfin : (Set.range G₂.mat).Finite) :
    (SectorProductQ.gaugeProd G₁ G₂).IsSimple ↔ G₁.Simple :=
  ⟨simple_of_prod (fun _ hB => lie_zero_of_finite hfin hB),
    isSimple_prod (fun _ hB => lie_zero_of_finite hfin hB)⟩

end Simple

/-! ## 4. `SO(3) × ℤ_q` -/

open YangMills.SectorCyclesQ

/-- `ℤ_q` is finite. -/
lemma finite_ZqG (q : ℕ) [NeZero q] : (Set.range (ZqG q).mat).Finite := by
  refine (Set.finite_range fun k : ZMod q => (ezU q k).val).subset ?_
  rintro _ ⟨u, rfl⟩
  obtain ⟨k, hk⟩ := u.2
  exact ⟨Multiplicative.toAdd k, by
    show (ezU q (Multiplicative.toAdd k)).val = u.val.val
    rw [← hk]; rfl⟩

/-- **`SO(3) × ℤ_q` is simple**, for every `q`: the block product of `SO(3) ⊕ 1₄` with the `q`-th roots of unity. -/
theorem isSimple_SOZq (q : ℕ) [NeZero q] : (SectorProductQ.gaugeProd TwoComponent.SO (ZqG q)).IsSimple :=
  (isSimple_prod_iff (finite_ZqG q)).mpr (GaugeGroup.coreSimple Centreless.isSimpleSO)

lemma lie_zero_ZqG (q : ℕ) [NeZero q] : ∀ B ∈ (ZqG q).lie, B = 0 := fun _ hB => lie_zero_of_finite (finite_ZqG q) hB

/-- `SO(3) × ℤ_q` is a block product. -/
lemma isBlockZq_SOZq (q : ℕ) [NeZero q] : SectorProductQ.IsBlockZq (SectorProductQ.gaugeProd TwoComponent.SO (ZqG q)) :=
  ⟨TwoComponent.SO, q, inferInstance, rfl⟩

/-- **Their construction returns a family at `SO(3) × ℤ_q`**, at penalty one, so the time half there asks something. -/
theorem exists_family_SOZq (q : ℕ) [NeZero q] :
    ∃ C : YM.Family (SectorProductQ.gaugeProd TwoComponent.SO (ZqG q)).core,
      C.path.levels.clock.kernel.penalty = 1 ∧ C.Makes := by
  obtain ⟨C, hp, hm, -⟩ := YangMills.constructed.{0, 0} _ (isSimple_SOZq q) 1 one_pos
  exact ⟨C, hp, hm⟩

/-- **The terminal at `SO(3) × ℤ_q` from the time defect of `SO(3) ⊕ 1₄` alone**, simplicity now proved. -/
theorem jointExistenceWithGapAt_SOZq (q : ℕ) [NeZero q] (h : CycleDoorQ.TimeHalfQ TwoComponent.SO q) :
    ConnectedStart.JointExistenceWithGapAt (SectorProductQ.gaugeProd TwoComponent.SO (ZqG q)) :=
  CycleDoorQ.jointExistenceWithGapAt_of_time TwoComponent.SO q (isSimple_SOZq q) h

/-! ## 5. The block input over the simple factors -/

/-- **The block input, by the simple factor** (open): for every simple `G₀` and every `q`, the time half at
`G₀ × ℤ_q`. -/
def BlockTimeInputSimple : Prop :=
  ∀ G₀ : Gauge, G₀.Simple → ∀ (q : ℕ) [NeZero q], CycleDoorQ.TimeHalfQ G₀ q

/-- **The two forms of the block input are the same**: `G₀ × ℤ_q` is simple exactly when `G₀` is
(`isSimple_prod_iff`). -/
theorem blockTimeInput_iff : BlockTimeInputSimple ↔ CycleDoorQ.BlockTimeInput :=
  ⟨fun h G₀ q _ hg => h G₀ ((isSimple_prod_iff (finite_ZqG q)).mp hg) q,
    fun h G₀ hG q _ => h G₀ q ((isSimple_prod_iff (finite_ZqG q)).mpr hG)⟩

/-- **The door, by the simple factor**: the terminal from the connected terminal, the input at `SO(3) × ℤ/2`, the time
half at `G₀ × ℤ_q` for every simple `G₀` and every `q`, and P4 off these groups. -/
theorem jointExistenceWithGap_of_blockTimeSimple (hc : ConnectedStart.JointExistenceWithGapConnected)
    (hs : SectorProductQ.SOInput₂) (hb : BlockTimeInputSimple) (ho : SectorProductQ.ComponentsOffBlock) :
    JointExistenceWithGap :=
  CycleDoorQ.jointExistenceWithGap_of_blockTime hc hs (blockTimeInput_iff.mp hb) ho

end YangMills.BlockSimple
