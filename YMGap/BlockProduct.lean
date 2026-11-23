import YMGap.TorusSymmetry
import YMGap.VortexBlock

/-!
# The block-diagonal product of two gauge groups: the partition function factors, the time defects add (2026-11-23)

Tom, 2026-11-23: "Yes, restate P4"; "okay keep going attack". P4b (`ProofPath.componentsNonCentral`) is the terminal
at a group whose component group is not central, such as `SO(3) × S₃`. Its first ingredient is that a block-diagonal
product is two independent gauge theories. `TwoComponent.partition_eq₂` proved this for `SO(3) × ℤ/2` on their cubic
tori. This module proves it for any two gauge groups, on the torus with four periods.

**The product** (`prodGauge G₁ G₂`). Its elements are the block-diagonal matrices `diag(a, b)`, `a ∈ G₁`, `b ∈ G₂`, in
dimension `(n₁ + 1) + (n₂ + 1)`.
* `blk`, `blk_mul`, `blk_one`, `blk_star`, `blk_mem`: the block matrix is a homomorphism into the unitary group.
* `isClosed_image`: its image of `G₁ × G₂` is compact, so closed.
* `Phi : G₁ × G₂ →* prodGauge`: continuous and onto (`continuous_Phi`, `Phi_surjective`).

**What is proved.**
* **`probHaar_prod`**: the Haar probability of the product is the image of the product of the two Haar
  probabilities (uniqueness of Haar measure, as in `TwoComponent.probHaar₂`).
* **`price_Phi`**: `price(diag(a, b)) = w₁ price(a) + w₂ price(b)`, with `w_i = (n_i + 1)/(n₁ + n₂ + 2)` and
  `w₁ + w₂ = 1` (`w_add`).
* **`boxZ_prod`**: on every box with four periods, `Z_{G₁×G₂}(x, β) = Z_{G₁}(x, w₁β) · Z_{G₂}(x, w₂β)`.
* **`torusL_prod`**, **`D_prod`**, **`timeDefect_prod`** (for `β ≥ 0`): the logarithms add, so every doubling defect
  adds, and in particular every time defect, `D_{G₁×G₂}(β) = D_{G₁}(w₁β) + D_{G₂}(w₂β)`.

**What it gives P4b.** At `SO(3) × S₃` (block-diagonal, `S₃` by permutation matrices) every time defect is that of
`SO(3)` at `w₁β` plus that of the `S₃` theory at `w₂β`. The record's reading puts the `S₃` part near
`log(|Hom(ℤ⁴, S₃)|/|S₃|) = log 21` at weak coupling (`ProofPath.componentsNonCentral`). So, for a direct product, P4b
splits into the connected factor's input and the finite factor's own theory: a Peierls bound for the finite gauge
group at weak coupling, and a door that measures the finite factor's sectors each against its own top. Both are open.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.BlockProduct

open MeasureTheory Matrix
open YM YM.Lattice YangMills.TorusLattice YangMills.TorusExtension YangMills.TraceDoublingFour

variable (G₁ G₂ : Gauge)

/-- The index of the block-diagonal representation: `(n₁ + 1) + (n₂ + 1) = (n₁ + n₂ + 1) + 1`. -/
abbrev nb : ℕ := G₁.n + G₂.n + 1

/-- The two blocks, side by side. -/
def blockEquiv : Fin (G₁.n + 1) ⊕ Fin (G₂.n + 1) ≃ Fin (nb G₁ G₂ + 1) :=
  finSumFinEquiv.trans (finCongr (by unfold nb; omega))

/-- **The block-diagonal matrix** `diag(A, B)`. -/
def blk (A : Matrix (Fin (G₁.n + 1)) (Fin (G₁.n + 1)) ℂ) (B : Matrix (Fin (G₂.n + 1)) (Fin (G₂.n + 1)) ℂ) :
    Matrix (Fin (nb G₁ G₂ + 1)) (Fin (nb G₁ G₂ + 1)) ℂ :=
  Matrix.reindex (blockEquiv G₁ G₂) (blockEquiv G₁ G₂) (Matrix.fromBlocks A 0 0 B)

lemma blk_mul (A A' : Matrix (Fin (G₁.n + 1)) (Fin (G₁.n + 1)) ℂ)
    (B B' : Matrix (Fin (G₂.n + 1)) (Fin (G₂.n + 1)) ℂ) :
    blk G₁ G₂ (A * A') (B * B') = blk G₁ G₂ A B * blk G₁ G₂ A' B' := by
  simp only [blk, Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply,
    Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]

lemma blk_one : blk G₁ G₂ 1 1 = 1 := by
  simp only [blk, Matrix.reindex_apply, Matrix.fromBlocks_one, Matrix.submatrix_one_equiv]

lemma blk_star (A : Matrix (Fin (G₁.n + 1)) (Fin (G₁.n + 1)) ℂ)
    (B : Matrix (Fin (G₂.n + 1)) (Fin (G₂.n + 1)) ℂ) :
    star (blk G₁ G₂ A B) = blk G₁ G₂ (star A) (star B) := by
  simp only [blk, Matrix.reindex_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix,
    Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero]

lemma trace_blk (A : Matrix (Fin (G₁.n + 1)) (Fin (G₁.n + 1)) ℂ)
    (B : Matrix (Fin (G₂.n + 1)) (Fin (G₂.n + 1)) ℂ) :
    (blk G₁ G₂ A B).trace = A.trace + B.trace := by
  unfold blk Matrix.trace
  simp only [Matrix.reindex_apply, Matrix.diag_apply, Matrix.submatrix_apply]
  rw [Equiv.sum_comp (blockEquiv G₁ G₂).symm (fun s => Matrix.fromBlocks A 0 0 B s s), Fintype.sum_sum_type]
  simp [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂]

lemma blk_mem (A : GaugeU G₁.n) (B : GaugeU G₂.n) : blk G₁ G₂ A.val B.val ∈ GaugeU (nb G₁ G₂) := by
  rw [Matrix.mem_unitaryGroup_iff, blk_star, ← blk_mul, Matrix.mem_unitaryGroup_iff.mp A.2,
    Matrix.mem_unitaryGroup_iff.mp B.2, blk_one]

/-- The block matrix as a homomorphism of unitary groups. -/
def blkHom : GaugeU G₁.n × GaugeU G₂.n →* GaugeU (nb G₁ G₂) where
  toFun p := ⟨blk G₁ G₂ p.1.val p.2.val, blk_mem G₁ G₂ p.1 p.2⟩
  map_one' := Subtype.ext (blk_one G₁ G₂)
  map_mul' p q := Subtype.ext (blk_mul G₁ G₂ p.1.val q.1.val p.2.val q.2.val)

lemma continuous_blkHom : Continuous (blkHom G₁ G₂) := by
  refine Continuous.subtype_mk ?_ _
  exact (Continuous.matrix_fromBlocks (continuous_subtype_val.comp continuous_fst) continuous_const
    continuous_const (continuous_subtype_val.comp continuous_snd)).matrix_reindex _ _

/-- The image of `G₁ × G₂`. -/
def image : Subgroup (GaugeU (nb G₁ G₂)) := (G₁.imageGroup.prod G₂.imageGroup).map (blkHom G₁ G₂)

lemma isClosed_image : IsClosed (image G₁ G₂ : Set (GaugeU (nb G₁ G₂))) := by
  letI := YM.Gauge.compactGaugeU G₁.n
  letI := YM.Gauge.compactGaugeU G₂.n
  have h1 : IsCompact (G₁.imageGroup : Set (GaugeU G₁.n)) := G₁.closed_imageGroup.isCompact
  have h2 : IsCompact (G₂.imageGroup : Set (GaugeU G₂.n)) := G₂.closed_imageGroup.isCompact
  have h := (h1.prod h2).image (continuous_blkHom G₁ G₂)
  unfold image
  rw [Subgroup.coe_map, Subgroup.coe_prod]
  exact h.isClosed

/-- **The block-diagonal product of two gauge groups.** -/
def prodGauge : Gauge := ⟨nb G₁ G₂, image G₁ G₂, isClosed_image G₁ G₂⟩

/-- **The two blocks**, as a homomorphism onto the product. -/
def Phi : G₁.El × G₂.El →* (prodGauge G₁ G₂).El where
  toFun p := ⟨blkHom G₁ G₂ (p.1.val, p.2.val), Subgroup.mem_map_of_mem _ ⟨p.1.2, p.2.2⟩⟩
  map_one' := Subtype.ext (map_one (blkHom G₁ G₂))
  map_mul' p q := Subtype.ext (map_mul (blkHom G₁ G₂) (p.1.val, p.2.val) (q.1.val, q.2.val))

lemma mat_Phi (p : G₁.El × G₂.El) : (prodGauge G₁ G₂).mat (Phi G₁ G₂ p) = blk G₁ G₂ (G₁.mat p.1) (G₂.mat p.2) :=
  rfl

lemma continuous_Phi : Continuous (Phi G₁ G₂) := by
  refine Continuous.subtype_mk ((continuous_blkHom G₁ G₂).comp ?_) _
  exact (continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)

lemma Phi_surjective : Function.Surjective (Phi G₁ G₂) := by
  rintro ⟨M, hM⟩
  obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩ := Subgroup.mem_map.mp hM
  exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩

/-- **The Haar probability of the product is the image of the product of the two.** -/
theorem probHaar_prod : Measure.map (Phi G₁ G₂) (G₁.probHaar.prod G₂.probHaar) = (prodGauge G₁ G₂).probHaar := by
  haveI : Measure.IsHaarMeasure (Measure.map (Phi G₁ G₂) (G₁.probHaar.prod G₂.probHaar)) :=
    Measure.isHaarMeasure_map_of_isFiniteMeasure _ (Phi G₁ G₂) (continuous_Phi G₁ G₂) (Phi_surjective G₁ G₂)
  have h := Measure.haarMeasure_unique (Measure.map (Phi G₁ G₂) (G₁.probHaar.prod G₂.probHaar))
    (prodGauge G₁ G₂).allElements
  have huniv : (((prodGauge G₁ G₂).allElements : TopologicalSpace.PositiveCompacts (prodGauge G₁ G₂).El) :
      Set (prodGauge G₁ G₂).El) = Set.univ := rfl
  rw [huniv, Measure.map_apply (continuous_Phi G₁ G₂).measurable MeasurableSet.univ, Set.preimage_univ,
    measure_univ, one_smul] at h
  exact h

lemma measurePreserving_Phi :
    MeasurePreserving (Phi G₁ G₂) (G₁.probHaar.prod G₂.probHaar) (prodGauge G₁ G₂).probHaar :=
  ⟨(continuous_Phi G₁ G₂).measurable, probHaar_prod G₁ G₂⟩

/-! ## The price splits -/

lemma trace_mat_Phi (p : G₁.El × G₂.El) :
    ((prodGauge G₁ G₂).mat (Phi G₁ G₂ p)).trace = (G₁.mat p.1).trace + (G₂.mat p.2).trace :=
  trace_blk G₁ G₂ _ _

/-- The weight of the first block, `(n₁ + 1)/(n₁ + n₂ + 2)`. -/
def w₁ : ℝ := (G₁.repDim : ℝ) / (prodGauge G₁ G₂).repDim

/-- The weight of the second block, `(n₂ + 1)/(n₁ + n₂ + 2)`. -/
def w₂ : ℝ := (G₂.repDim : ℝ) / (prodGauge G₁ G₂).repDim

lemma repDim_prod : ((prodGauge G₁ G₂).repDim : ℝ) = G₁.repDim + G₂.repDim := by
  show ((G₁.n + G₂.n + 1 + 1 : ℕ) : ℝ) = ((G₁.n + 1 : ℕ) : ℝ) + ((G₂.n + 1 : ℕ) : ℝ)
  push_cast; ring

lemma w_nonneg₁ : 0 ≤ w₁ G₁ G₂ := by unfold w₁; positivity
lemma w_nonneg₂ : 0 ≤ w₂ G₁ G₂ := by unfold w₂; positivity

lemma w_add : w₁ G₁ G₂ + w₂ G₁ G₂ = 1 := by
  unfold w₁ w₂
  have h : (0 : ℝ) < (prodGauge G₁ G₂).repDim := by exact_mod_cast (prodGauge G₁ G₂).dimPos
  rw [← add_div, ← repDim_prod, div_self h.ne']

/-- **The price of `diag(a, b)` is the weighted sum of the two prices.** -/
theorem price_Phi (p : G₁.El × G₂.El) :
    (prodGauge G₁ G₂).price (Phi G₁ G₂ p) = w₁ G₁ G₂ * G₁.price p.1 + w₂ G₁ G₂ * G₂.price p.2 := by
  have h0 : (0 : ℝ) < (prodGauge G₁ G₂).repDim := by exact_mod_cast (prodGauge G₁ G₂).dimPos
  have h1 : (0 : ℝ) < G₁.repDim := by exact_mod_cast G₁.dimPos
  have h2 : (0 : ℝ) < G₂.repDim := by exact_mod_cast G₂.dimPos
  have hr := repDim_prod G₁ G₂
  unfold Gauge.price w₁ w₂
  rw [trace_mat_Phi, Complex.add_re]
  field_simp
  rw [hr]
  ring

/-! ## The partition function factors -/

variable {x : Axis → Side}

lemma continuous_xbare (G : Gauge) (x : Axis → Side) (β : ℝ) : Continuous (xbare (G := G) (x := x) β) := by
  unfold xbare xenergy
  refine Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun f _ => ?_))
  refine G.continuous_price.comp ?_
  unfold xface
  fun_prop

/-- The pair of link fields as one field of the product. -/
def Psi (x : Axis → Side) (UV : XConfig G₁ x × XConfig G₂ x) : XConfig (prodGauge G₁ G₂) x :=
  fun e => Phi G₁ G₂ (UV.1 e, UV.2 e)

lemma xface_Psi (UV : XConfig G₁ x × XConfig G₂ x) (fc : XSite x × AxPair) :
    xface (Psi G₁ G₂ x UV) fc = Phi G₁ G₂ (xface UV.1 fc, xface UV.2 fc) := by
  unfold Psi xface
  rw [← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul]
  rfl

lemma xenergy_Psi (UV : XConfig G₁ x × XConfig G₂ x) :
    xenergy (Psi G₁ G₂ x UV) = w₁ G₁ G₂ * xenergy UV.1 + w₂ G₁ G₂ * xenergy UV.2 := by
  unfold xenergy
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun fc _ => ?_
  rw [xface_Psi, price_Phi]

lemma xbare_Psi (β : ℝ) (UV : XConfig G₁ x × XConfig G₂ x) :
    xbare β (Psi G₁ G₂ x UV) = xbare (w₁ G₁ G₂ * β) UV.1 * xbare (w₂ G₁ G₂ * β) UV.2 := by
  unfold xbare
  rw [← Real.exp_add, xenergy_Psi]
  congr 1
  ring

lemma measurePreserving_Psi (x : Axis → Side) :
    MeasurePreserving (Psi G₁ G₂ x) ((xprior G₁ x).prod (xprior G₂ x)) (xprior (prodGauge G₁ G₂) x) := by
  have h1 := measurePreserving_arrowProdEquivProdArrow G₁.El G₂.El (XSite x × Axis)
    (fun _ => G₁.probHaar) (fun _ => G₂.probHaar)
  have h2 := h1.symm (MeasurableEquiv.arrowProdEquivProdArrow G₁.El G₂.El (XSite x × Axis))
  have h3 := measurePreserving_pi (fun _ : XSite x × Axis => G₁.probHaar.prod G₂.probHaar)
    (fun _ => (prodGauge G₁ G₂).probHaar) (fun _ => measurePreserving_Phi G₁ G₂)
  exact h3.comp h2

/-- **The partition function of a block-diagonal product factors**, on every box with four periods. -/
theorem boxZ_prod (x : Axis → Side) (β : ℝ) :
    boxZ (prodGauge G₁ G₂) x β = boxZ G₁ x (w₁ G₁ G₂ * β) * boxZ G₂ x (w₂ G₁ G₂ * β) := by
  have hΨ := measurePreserving_Psi G₁ G₂ x
  unfold boxZ
  rw [← hΨ.map_eq, integral_map hΨ.measurable.aemeasurable
    (continuous_xbare (prodGauge G₁ G₂) x β).aestronglyMeasurable]
  simp only [xbare_Psi]
  exact integral_prod_mul (fun U => xbare (w₁ G₁ G₂ * β) U) (fun V => xbare (w₂ G₁ G₂ * β) V)

/-! ## The time defects add -/

/-- **The extension of a product is the sum of the extensions.** -/
theorem torusL_prod {β : ℝ} (hβ : 0 ≤ β) (y : Fin 4 → ℕ) :
    torusL (prodGauge G₁ G₂) β y = torusL G₁ (w₁ G₁ G₂ * β) y + torusL G₂ (w₂ G₁ G₂ * β) y := by
  by_cases hy : ∀ i, 0 < y i
  · unfold torusL
    rw [dif_pos hy, dif_pos hy, dif_pos hy, boxZ_prod]
    have hb1 : 0 ≤ w₁ G₁ G₂ * β := mul_nonneg (w_nonneg₁ G₁ G₂) hβ
    have hb2 : 0 ≤ w₂ G₁ G₂ * β := mul_nonneg (w_nonneg₂ G₁ G₂) hβ
    rw [Real.log_mul (VortexBlock.boxZ_pos (G := G₁) 0 hb1 _).ne' (VortexBlock.boxZ_pos (G := G₂) 0 hb2 _).ne']
  · rw [torusL_of_not_pos _ _ hy, torusL_of_not_pos _ _ hy, torusL_of_not_pos _ _ hy, add_zero]

/-- **Every doubling defect of a product is the sum of the two.** -/
theorem D_prod {β : ℝ} (hβ : 0 ≤ β) (i : Fin 4) (y : Fin 4 → ℕ) :
    D (torusL (prodGauge G₁ G₂) β) i y
      = D (torusL G₁ (w₁ G₁ G₂ * β)) i y + D (torusL G₂ (w₂ G₁ G₂ * β)) i y := by
  unfold D
  rw [torusL_prod G₁ G₂ hβ, torusL_prod G₁ G₂ hβ]
  ring

/-- **The time defects add**: `D_{G₁×G₂}(β) = D_{G₁}(w₁β) + D_{G₂}(w₂β)` over every spatial box at every period. -/
theorem timeDefect_prod {β : ℝ} (hβ : 0 ≤ β) (y : Fin 4 → ℕ) :
    TorusSymmetry.timeDefect (prodGauge G₁ G₂) β y
      = TorusSymmetry.timeDefect G₁ (w₁ G₁ G₂ * β) y + TorusSymmetry.timeDefect G₂ (w₂ G₁ G₂ * β) y :=
  D_prod G₁ G₂ hβ 0 y

end YangMills.BlockProduct
