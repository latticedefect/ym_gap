import Mathlib

/-!
# A certificate engine for quadratic forms (2026-11-22)

Tom, 2026-11-22: "what else form naviar stokes to pull I know you barely looked"; to "Port the certificate engine as
a YMGap module next?": "Yes, port it".

## Where it comes from

The quadratic-form certificate layer of Alpöge and Buckmaster's formalization of finite-time blow-up for the
Navier–Stokes equations, `github.com/tristanbuckmaster/navier-stokes` at commit `ad53419` (2026-11-20), the files
`lean/Breakdown/CertCell/CertificateStatements.lean`, `CertTerminalTest`, `CertTreeLowerBound`, `CertPivotCount`,
`CertSlackBound`, `CertComplexSlackBound`, `CertRealRestriction`, `CertCoordinateSlack`, `Certificate`, with the finite
definitions they use from `CertCell/StatementDefs.lean` (lines 1239–1448), `FracCell/StatementDefs.lean` (lines
119–193) and `FracCell/FiniteDefs.lean`. Their proofs, unchanged; the only change is the namespaces
(`Breakdown.CellCert.Finite` ↦ `YangMills.FormCertificate.Finite`, `Breakdown.CertCell.Certificate` ↦
`YangMills.FormCertificate`), recorded in `FormCertificate.pin.diff`; it compiles at this pin as it stands
(`scratch_ns_mine/certificate.out`). In their proof this layer turns the a priori estimate of a certificate into a
finite computation checked with interval arithmetic; the reduction from their infinite-dimensional form to the finite
one is theirs and is not here. Their repository carries no license; this copy is for this private repository.

## What is here

* `quadValue M x = x ⬝ᵥ M x`, `IsPositiveOn`. **`IsState Q v₀ z₀ L Ψ`**: a finite form `Ψ` on (coordinates, free
  parameters) bounds a functional `Q : V → ℝ` from below along the affine states `z₀ x + L u`, with `z₀ v₀ = 0`.
* **`stateCertificateNonneg`**: a signed state certificate for `Q` (a base point `v₀` with `Q v₀ ≤ 0`, slaved and
  free coordinates, a signed tree of cell forms with pivots, slacks and columns, each node passing a real or a complex
  node condition) gives `Q ≥ 0` everywhere.
* Its parts: `stateTerminalTest` (enough positive directions and `Q v₀ ≤ 0` give `Q ≥ 0`); `signedTreeLowerBound`
  (the root form of a signed tree is below its total form); **`pivotCountPositive`** (a tree passing its pivot count
  is positive on a subspace of the stated dimension: a lower bound on the inertia); **`signedSlackBound`**,
  `complexSignedSlackBound` (a weighted Schur–Gershgorin bound: an approximate factorisation and row sums of the
  remainder give an exact lower bound with slack); `realRestrictionValue`, `coordinateSlack`,
  `complexNodeRealBound` (Hermitian forms read as real forms); the state steps `StateLowerStep`, `StateChangeStep`,
  `StateRestrictStep`, `StateEliminateStep`, `StateNullFormStep`, `StateIdentityStep`, `StateUnshareStep`,
  **`StateGaugeStep`** and `GaugeFromNullVectors` (the directions along which a form is invariant are removed),
  `StateFreeCopyStep`; `SignedInvolution`, `ConjugateOnRealSubspace` (an antilinear signed permutation: on its fixed
  real subspace a complex form is its real restriction).

## How it is used here

`PencilCertificate` states it for the pole-paid pencil of `KreinPencil`: a certificate for
`pencil u + (1 − w²) |⟪Ω, u⟫|²` is the one-scale inequality. At a fixed lattice and coupling the non-crossing of
`ResonanceDoor` is a statement about finitely many matrices, and this layer is the tool for proving it by computation
(exactly for finite gauge groups, where the slice is finite).
-/

set_option autoImplicit false


-- ===== FracCell/StatementDefs.lean lines 119-193
section

open Matrix

noncomputable section

namespace YangMills.FormCertificate.Finite

def quadValue {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ := x ⬝ᵥ (M *ᵥ x)

def IsPositiveOn {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (P : Submodule ℝ (ι → ℝ)) : Prop :=
  ∀ y ∈ P, y ≠ 0 → 0 < quadValue M y

structure TreeCertificate (a b : ℕ) where
  Cell : Type
  cellFintype : Fintype Cell
  Node : Type
  nodeFintype : Fintype Node
  cellForm : Cell → Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) ℝ
  cellNode : Cell → Node
  parent : Node → Option Node
  rank : Node → ℕ
  eliminated : Node → Finset (Fin a)
  front : Node → Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) ℝ
  root : Node
  globalForm : Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) ℝ

namespace TreeCertificate

variable {a b : ℕ} (T : TreeCertificate a b)

open Classical in
def nodeInput (ν : T.Node) : Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) ℝ :=
  haveI := T.cellFintype; haveI := T.nodeFintype
  (∑ c ∈ Finset.univ.filter (fun c => T.cellNode c = ν), T.cellForm c)
    + ∑ μ ∈ Finset.univ.filter (fun μ => T.parent μ = some ν), T.front μ

def IsEliminatedSomewhere (i : Fin a) : Prop := ∃ ν, i ∈ T.eliminated ν

def rootSpace : Submodule ℝ (Fin a ⊕ Fin b → ℝ) where
  carrier := {x | ∀ i, T.IsEliminatedSomewhere i → x (Sum.inl i) = 0}
  add_mem' := by
    intro x y hx hy i hi
    simp [hx i hi, hy i hi]
  zero_mem' := by
    intro i _
    rfl
  smul_mem' := by
    intro c x hx i hi
    simp [hx i hi]

end TreeCertificate

structure IsTreeCertificate {a b : ℕ} (T : TreeCertificate a b) : Prop where
  cell_symm : ∀ c, (T.cellForm c)ᵀ = T.cellForm c
  front_symm : ∀ ν, (T.front ν)ᵀ = T.front ν
  parent_rank : ∀ ν μ, T.parent ν = some μ → T.rank ν < T.rank μ
  root_parent : T.parent T.root = none
  only_root : ∀ ν, T.parent ν = none → ν = T.root
  eliminated_disjoint : ∀ ν μ, ν ≠ μ → Disjoint (T.eliminated ν) (T.eliminated μ)
  front_support : ∀ ν (x y : Fin a ⊕ Fin b → ℝ),
    (∀ i, i ∉ T.eliminated ν → x (Sum.inl i) = y (Sum.inl i)) → (∀ j, x (Sum.inr j) = y (Sum.inr j)) →
    quadValue (T.front ν) x = quadValue (T.front ν) y
  node_bound : ∀ ν (x : Fin a ⊕ Fin b → ℝ), quadValue (T.front ν) x ≤ quadValue (T.nodeInput ν) x
  root_independent : ∀ (x y : Fin a ⊕ Fin b → ℝ),
    (∀ i, ¬ T.IsEliminatedSomewhere i → x (Sum.inl i) = y (Sum.inl i)) → (∀ j, x (Sum.inr j) = y (Sum.inr j)) →
    quadValue (T.front T.root + T.globalForm) x = quadValue (T.front T.root + T.globalForm) y
  root_positive : ∃ P : Submodule ℝ (Fin a ⊕ Fin b → ℝ), P ≤ T.rootSpace ∧
    Nat.card {i : Fin a // ¬ T.IsEliminatedSomewhere i} ≤ Module.finrank ℝ P ∧
    IsPositiveOn (T.front T.root + T.globalForm) P

end YangMills.FormCertificate.Finite

end
end

-- ===== CertCell/StatementDefs.lean lines 1239-1448
section

open Matrix YangMills.FormCertificate.Finite

noncomputable section

namespace YangMills.FormCertificate

structure SignedTree (A B : Type) where
  Leaf : Type
  leafFintype : Fintype Leaf
  Node : Type
  nodeFintype : Fintype Node
  Column : Type
  columnFintype : Fintype Column
  leafForm : Leaf → Matrix (A ⊕ B) (A ⊕ B) ℝ
  leafNode : Leaf → Node
  parent : Node → Option Node
  root : Node
  front : Node → Matrix (A ⊕ B) (A ⊕ B) ℝ
  pivots : Node → Finset (A ⊕ B)
  slack : Node → A ⊕ B → ℝ
  columnNode : Column → Node
  column : Column → A ⊕ B → ℝ

namespace SignedTree

variable {A B : Type} [Fintype A] [Fintype B] (T : SignedTree A B)

open Classical in
def nodeInput (ν : T.Node) : Matrix (A ⊕ B) (A ⊕ B) ℝ :=
  haveI := T.leafFintype; haveI := T.nodeFintype
  (∑ l ∈ Finset.univ.filter (fun l => T.leafNode l = ν), T.leafForm l)
    + ∑ μ ∈ Finset.univ.filter (fun μ => T.parent μ = some ν), T.front μ

end SignedTree

structure PassesPivotCount {A B : Type} [Fintype A] [Fintype B] (T : SignedTree A B) : Prop where
  every_variable_pivoted : ∀ j, ∃ ν, j ∈ T.pivots ν
  slack_positive : ∀ ν, ∀ j ∈ T.pivots ν, 0 < T.slack ν j
  root_front_nonneg : ∀ x, 0 ≤ quadValue (T.front T.root) x
  column_count : (haveI := T.columnFintype; Fintype.card T.Column) ≤ Fintype.card B

def pivotDiagonal {n : Type*} [DecidableEq n] (pivot : Finset n) (δ : n → ℝ) : Matrix n n ℝ :=
  diagonal (fun j => if j ∈ pivot then δ j else 0)

def slackRemainder {n p q : Type*} [Fintype n] [DecidableEq n] [Fintype p] [Fintype q]
    (M S : Matrix n n ℝ) (pivot : Finset n) (δ : n → ℝ) (Fp : Matrix n p ℝ) (Fm : Matrix n q ℝ) :
    Matrix n n ℝ :=
  M - pivotDiagonal pivot δ - Fp * Fpᵀ + Fm * Fmᵀ - S

def complexDiagonal {n : Type*} [DecidableEq n] (pivot : Finset n) (δ : n → ℝ) : Matrix n n ℂ :=
  (pivotDiagonal pivot δ).map (fun t : ℝ => (t : ℂ))

def complexSlackRemainder {n p q : Type*} [Fintype n] [DecidableEq n] [Fintype p] [Fintype q]
    (M S : Matrix n n ℂ) (pivot : Finset n) (δ : n → ℝ) (Fp : Matrix n p ℂ) (Fm : Matrix n q ℂ) :
    Matrix n n ℂ :=
  M - complexDiagonal pivot δ - Fp * Fpᴴ + Fm * Fmᴴ - S

def ofRealVec {m : Type*} (y : m → ℝ) : m → ℂ := fun k => (y k : ℂ)

def realRestriction {n m : Type*} [Fintype n] (E : Matrix n m ℂ) (M : Matrix n n ℂ) : Matrix m m ℝ :=
  (Eᴴ * M * E).map Complex.re

def realColumns {n m q : Type*} [Fintype n] (E : Matrix n m ℂ) (t : ℝ) (F : Matrix n q ℂ) :
    q ⊕ q → m → ℝ
  | Sum.inl c => fun k => Real.sqrt t * ((Eᴴ *ᵥ fun i => F i c) k).re
  | Sum.inr c => fun k => Real.sqrt t * ((Eᴴ *ᵥ fun i => F i c) k).im

structure CoordinateRealification (n m : Type) where
  realIndex : n → Option m
  imagIndex : n → Option m
  imagSign : n → ℝ

structure IsCoordinateOn {n m : Type} (R : CoordinateRealification n m) (pivot : Finset n) :
    Prop where
  sign_sq : ∀ j ∈ pivot, R.imagSign j ^ 2 = 1
  real_ne_imag : ∀ j ∈ pivot, ∀ k, R.realIndex j = some k → R.imagIndex j ≠ some k

namespace CoordinateRealification

variable {n m : Type} (R : CoordinateRealification n m)

def matrix [DecidableEq m] : Matrix n m ℂ := fun j k =>
  (if R.realIndex j = some k then 1 else 0)
    + (R.imagSign j : ℂ) * Complex.I * (if R.imagIndex j = some k then 1 else 0)

def Owns (j : n) (k : m) : Prop := R.realIndex j = some k ∨ R.imagIndex j = some k

open Classical in
def pivotImage [Fintype m] (pivot : Finset n) : Finset m :=
  Finset.univ.filter (fun k => ∃ j ∈ pivot, R.Owns j k)

open Classical in
def slackOn (pivot : Finset n) (s : n → ℝ) (k : m) : ℝ :=
  ∑ j ∈ pivot, if R.Owns j k then s j else 0

end CoordinateRealification

namespace SignedTree

variable {A B : Type} [Fintype A] [Fintype B] (T : SignedTree A B)

open Classical in
def nodeColumns (ν : T.Node) : Matrix (A ⊕ B) T.Column ℝ := fun i c =>
  if T.columnNode c = ν then T.column c i else 0

end SignedTree

structure RealNodeData (A B : Type) where
  Pos : Type
  posFintype : Fintype Pos
  input : Matrix (A ⊕ B) (A ⊕ B) ℝ
  base : Matrix (A ⊕ B) (A ⊕ B) ℝ
  pivotValue : A ⊕ B → ℝ
  weight : A ⊕ B → ℝ
  radius : A ⊕ B → ℝ
  posColumns : Matrix (A ⊕ B) Pos ℝ

structure ComplexNodeData (A B : Type) where
  Index : Type
  indexFintype : Fintype Index
  Pos : Type
  posFintype : Fintype Pos
  Neg : Type
  negFintype : Fintype Neg
  coords : CoordinateRealification Index (A ⊕ B)
  factor : ℝ
  input : Matrix Index Index ℂ
  base : Matrix Index Index ℂ
  pivot : Finset Index
  pivotValue : Index → ℝ
  weight : Index → ℝ
  radius : Index → ℝ
  posColumns : Matrix Index Pos ℂ
  negColumns : Matrix Index Neg ℂ

end YangMills.FormCertificate

end
end

section

open Matrix YangMills.FormCertificate.Finite

noncomputable section

namespace YangMills.FormCertificate

open Classical in
structure PassesRealNodeEnclosure {A B : Type} [Fintype A] [Fintype B] (T : SignedTree A B)
    (ν : T.Node) (D : RealNodeData A B) (E F : Matrix (A ⊕ B) (A ⊕ B) ℝ) : Prop where
  input_lower : ∀ x, quadValue D.input x ≤ quadValue (T.nodeInput ν) x + quadValue E (fun i => |x i|)
  input_symm : D.inputᵀ = D.input
  base_symm : D.baseᵀ = D.base
  weight_pos : ∀ j, 0 < D.weight j
  input_error_nonneg : ∀ i j, 0 ≤ E i j
  input_error_symm : Eᵀ = E
  front_error_nonneg : ∀ i j, 0 ≤ F i j
  front_error_symm : Fᵀ = F
  row_bound : ∀ i, D.weight i * ∑ j, (|(haveI := D.posFintype; haveI := T.columnFintype;
    slackRemainder D.input D.base (T.pivots ν) D.pivotValue D.posColumns (T.nodeColumns ν)) i j|
      + E i j + F i j) / D.weight j ≤ D.radius i
  front_upper : ∀ x, quadValue (T.front ν) x
    ≤ quadValue (D.base - pivotDiagonal (Finset.univ \ T.pivots ν) D.radius) x
      + quadValue F (fun i => |x i|)
  slack_le : ∀ j ∈ T.pivots ν, T.slack ν j ≤ D.pivotValue j - D.radius j

open Classical in
structure PassesComplexNodeEnclosure {A B : Type} [Fintype A] [Fintype B] (T : SignedTree A B)
    (ν : T.Node) (D : ComplexNodeData A B) (E F : Matrix D.Index D.Index ℝ) : Prop where
  coordinates : IsCoordinateOn D.coords D.pivot
  factor_nonneg : 0 ≤ D.factor
  input_self_adjoint : D.inputᴴ = D.input
  base_self_adjoint : D.baseᴴ = D.base
  weight_pos : ∀ j, 0 < D.weight j
  input_error_nonneg : ∀ i j, 0 ≤ E i j
  input_error_symm : Eᵀ = E
  front_error_nonneg : ∀ i j, 0 ≤ F i j
  front_error_symm : Fᵀ = F
  row_bound : ∀ i, D.weight i * (haveI := D.indexFintype; ∑ j,
    (‖(haveI := D.posFintype; haveI := D.negFintype;
      complexSlackRemainder D.input D.base D.pivot D.pivotValue D.posColumns D.negColumns) i j‖
      + E i j + F i j) / D.weight j) ≤ D.radius i
  input_lower : ∀ x, quadValue (haveI := D.indexFintype;
      D.factor • realRestriction D.coords.matrix D.input) x
    ≤ quadValue (T.nodeInput ν) x + D.factor * (haveI := D.indexFintype;
      quadValue E (fun i => ‖(D.coords.matrix *ᵥ ofRealVec x) i‖))
  front_upper : ∀ x, quadValue (T.front ν) x
    ≤ quadValue (haveI := D.indexFintype; D.factor • realRestriction D.coords.matrix
        (D.base - complexDiagonal (Finset.univ \ D.pivot) D.radius)) x
      + D.factor * (haveI := D.indexFintype;
        quadValue F (fun i => ‖(D.coords.matrix *ᵥ ofRealVec x) i‖))
  pivots_eq : T.pivots ν = D.coords.pivotImage D.pivot
  slack_le : ∀ k ∈ T.pivots ν,
    T.slack ν k ≤ D.factor * D.coords.slackOn D.pivot (fun j => D.pivotValue j - D.radius j) k
  columns : ∃ e : D.Neg ⊕ D.Neg → T.Column, Function.Injective e ∧ ∀ c,
    T.columnNode (e c) = ν ∧
      T.column (e c) = (haveI := D.indexFintype; realColumns D.coords.matrix D.factor D.negColumns c)

def PassesNodeEnclosure {A B : Type} [Fintype A] [Fintype B] (T : SignedTree A B) (ν : T.Node) :
    Prop :=
  (∃ (D : RealNodeData A B) (E F : Matrix (A ⊕ B) (A ⊕ B) ℝ), PassesRealNodeEnclosure T ν D E F) ∨
    ∃ (D : ComplexNodeData A B) (E F : Matrix D.Index D.Index ℝ), PassesComplexNodeEnclosure T ν D E F

end YangMills.FormCertificate

end
end

-- ===== FracCell/FiniteDefs.lean

open Matrix

noncomputable section

namespace YangMills.FormCertificate.Finite

def IsStateBound {V : Type*} {a b : ℕ} (Q : V → ℝ) (z₀ : V → Fin a → ℝ) (L : Matrix (Fin a) (Fin b) ℝ)
    (Ψ : Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) ℝ) : Prop :=
  ∀ (x : V) (u : Fin b → ℝ), quadValue Ψ (Sum.elim (z₀ x + L *ᵥ u) u) ≤ Q x

namespace TreeCertificate

variable {a b : ℕ} (T : TreeCertificate a b)

end TreeCertificate

end YangMills.FormCertificate.Finite
end

-- ===== CertCell/CertificateStatements.lean

open Matrix YangMills.FormCertificate.Finite

noncomputable section

namespace YangMills.FormCertificate

def IsState {V A B : Type*} [Fintype A] [Fintype B] (Q : V → ℝ) (v₀ : V) (z₀ : V → A → ℝ)
    (L : Matrix A B ℝ) (Ψ : Matrix (A ⊕ B) (A ⊕ B) ℝ) : Prop :=
  z₀ v₀ = 0 ∧ ∀ (x : V) (u : B → ℝ), quadValue Ψ (Sum.elim (z₀ x + L *ᵥ u) u) ≤ Q x

def IsIndependentOf {A B : Type*} [Fintype A] [Fintype B] (Ψ : Matrix (A ⊕ B) (A ⊕ B) ℝ)
    (E : Finset A) : Prop :=
  ∀ x y : A ⊕ B → ℝ, (∀ i, i ∉ E → x (Sum.inl i) = y (Sum.inl i)) →
    (∀ j, x (Sum.inr j) = y (Sum.inr j)) → quadValue Ψ x = quadValue Ψ y

def StateTerminalTest : Prop :=
  ∀ (V A B : Type) [Fintype A] [Fintype B] (Q : V → ℝ) (v₀ : V) (z₀ : V → A → ℝ)
    (L : Matrix A B ℝ) (Ψ : Matrix (A ⊕ B) (A ⊕ B) ℝ) (E : Finset A)
    (P : Submodule ℝ (A ⊕ B → ℝ)),
    Q v₀ ≤ 0 → IsState Q v₀ z₀ L Ψ → IsIndependentOf Ψ E →
    Fintype.card A ≤ Module.finrank ℝ P + E.card → IsPositiveOn Ψ P → ∀ x, 0 ≤ Q x

namespace SignedTree

variable {A B : Type} [Fintype A] [Fintype B] (T : SignedTree A B)

def totalForm : Matrix (A ⊕ B) (A ⊕ B) ℝ :=
  haveI := T.leafFintype; ∑ l, T.leafForm l

def pivotGain (ν : T.Node) (x : A ⊕ B → ℝ) : ℝ :=
  ∑ j ∈ T.pivots ν, T.slack ν j * x j ^ 2

open Classical in
def columnLoss (ν : T.Node) (x : A ⊕ B → ℝ) : ℝ :=
  haveI := T.columnFintype
  ∑ c ∈ Finset.univ.filter (fun c => T.columnNode c = ν), (T.column c ⬝ᵥ x) ^ 2

open Classical in
def rootForm : Matrix (A ⊕ B) (A ⊕ B) ℝ :=
  haveI := T.nodeFintype; haveI := T.columnFintype
  T.front T.root + (∑ ν, diagonal (fun j => if j ∈ T.pivots ν then T.slack ν j else 0))
    - ∑ c, vecMulVec (T.column c) (T.column c)

end SignedTree

structure IsSignedTree {A B : Type} [Fintype A] [Fintype B] (T : SignedTree A B) : Prop where
  root_parent : T.parent T.root = none
  only_root : ∀ ν, T.parent ν = none → ν = T.root
  node_bound : ∀ ν (x : A ⊕ B → ℝ),
    quadValue (T.front ν) x + T.pivotGain ν x - T.columnLoss ν x ≤ quadValue (T.nodeInput ν) x

def SignedTreeLowerBound : Prop :=
  ∀ (A B : Type) [Fintype A] [Fintype B] (T : SignedTree A B), IsSignedTree T →
    ∀ x, quadValue T.rootForm x ≤ quadValue T.totalForm x

def PivotCountPositive : Prop :=
  ∀ (A B : Type) [Fintype A] [Fintype B] (T : SignedTree A B), PassesPivotCount T →
    ∃ P : Submodule ℝ (A ⊕ B → ℝ), Fintype.card A ≤ Module.finrank ℝ P ∧ IsPositiveOn T.rootForm P

def SignedCertificateTerminal : Prop :=
  ∀ (V A B : Type) [Fintype A] [Fintype B] (Q : V → ℝ) (v₀ : V) (z₀ : V → A → ℝ)
    (L : Matrix A B ℝ) (T : SignedTree A B), IsSignedTree T → PassesPivotCount T → Q v₀ ≤ 0 →
    IsState Q v₀ z₀ L T.totalForm → ∀ x, 0 ≤ Q x

def TreeCertificateIsSigned : Prop :=
  ∀ (a b : ℕ) (T : TreeCertificate a b), IsTreeCertificate T →
    ∃ S : SignedTree (Fin a) (Fin b), IsSignedTree S ∧
      S.totalForm = (haveI := T.cellFintype; ∑ c, T.cellForm c) + T.globalForm ∧
      ∃ (E : Finset (Fin a)) (P : Submodule ℝ (Fin a ⊕ Fin b → ℝ)), IsIndependentOf S.rootForm E ∧
        a ≤ Module.finrank ℝ P + E.card ∧ IsPositiveOn S.rootForm P

def SignedSlackBound : Prop :=
  ∀ (n p q : Type) [Fintype n] [DecidableEq n] [Fintype p] [Fintype q] (M S : Matrix n n ℝ)
    (pivot : Finset n) (δ w r : n → ℝ) (Fp : Matrix n p ℝ) (Fm : Matrix n q ℝ),
    Mᵀ = M → Sᵀ = S → (∀ j, 0 < w j) →
    (∀ i, w i * ∑ j, |slackRemainder M S pivot δ Fp Fm i j| / w j ≤ r i) →
    ∀ x : n → ℝ, quadValue (S - pivotDiagonal (Finset.univ \ pivot) r) x
        + ∑ j ∈ pivot, (δ j - r j) * x j ^ 2 - ∑ c, (∑ i, Fm i c * x i) ^ 2 ≤ quadValue M x

def complexFormValue {n : Type*} [Fintype n] (M : Matrix n n ℂ) (z : n → ℂ) : ℝ :=
  (star z ⬝ᵥ (M *ᵥ z)).re

def ComplexSignedSlackBound : Prop :=
  ∀ (n p q : Type) [Fintype n] [DecidableEq n] [Fintype p] [Fintype q] (M S : Matrix n n ℂ)
    (pivot : Finset n) (δ w r : n → ℝ) (Fp : Matrix n p ℂ) (Fm : Matrix n q ℂ),
    Mᴴ = M → Sᴴ = S → (∀ j, 0 < w j) →
    (∀ i, w i * ∑ j, ‖complexSlackRemainder M S pivot δ Fp Fm i j‖ / w j ≤ r i) →
    ∀ z : n → ℂ, complexFormValue (S - complexDiagonal (Finset.univ \ pivot) r) z
        + ∑ j ∈ pivot, (δ j - r j) * ‖z j‖ ^ 2 - ∑ c, ‖∑ i, star (Fm i c) * z i‖ ^ 2
        ≤ complexFormValue M z

def RealRestrictionValue : Prop :=
  ∀ (n m : Type) [Fintype n] [Fintype m] (E : Matrix n m ℂ) (M : Matrix n n ℂ) (y : m → ℝ),
    quadValue (realRestriction E M) y = complexFormValue M (E *ᵥ ofRealVec y)

def RealRestrictionAdd : Prop :=
  ∀ (n m : Type) [Fintype n] (E : Matrix n m ℂ) (M M' : Matrix n n ℂ),
    realRestriction E (M + M') = realRestriction E M + realRestriction E M'

def ComplexColumnSplit : Prop :=
  ∀ (n m q : Type) [Fintype n] [Fintype m] (E : Matrix n m ℂ) (F : Matrix n q ℂ) (t : ℝ) (y : m → ℝ)
    (c : q), 0 ≤ t →
    t * ‖∑ i, star (F i c) * (E *ᵥ ofRealVec y) i‖ ^ 2
      = (realColumns E t F (Sum.inl c) ⬝ᵥ y) ^ 2 + (realColumns E t F (Sum.inr c) ⬝ᵥ y) ^ 2

namespace CoordinateRealification

variable {n m : Type} (R : CoordinateRealification n m)

end CoordinateRealification

def CoordinateSlack : Prop :=
  ∀ (n m : Type) [Fintype n] [Fintype m] [DecidableEq m] (R : CoordinateRealification n m)
    (pivot : Finset n) (s : n → ℝ) (y : m → ℝ), IsCoordinateOn R pivot →
    ∑ j ∈ pivot, s j * ‖(R.matrix *ᵥ ofRealVec y) j‖ ^ 2
      = ∑ k ∈ R.pivotImage pivot, R.slackOn pivot s k * y k ^ 2

def ComplexNodeRealBound : Prop :=
  ∀ (n m p q : Type) [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype p] [Fintype q]
    (R : CoordinateRealification n m) (t : ℝ) (M S : Matrix n n ℂ) (pivot : Finset n)
    (δ w r : n → ℝ) (Fp : Matrix n p ℂ) (Fm : Matrix n q ℂ),
    IsCoordinateOn R pivot → 0 ≤ t → Mᴴ = M → Sᴴ = S → (∀ j, 0 < w j) →
    (∀ i, w i * ∑ j, ‖complexSlackRemainder M S pivot δ Fp Fm i j‖ / w j ≤ r i) →
    ∀ y : m → ℝ,
      quadValue (t • realRestriction R.matrix (S - complexDiagonal (Finset.univ \ pivot) r)) y
        + ∑ k ∈ R.pivotImage pivot, t * R.slackOn pivot (fun j => δ j - r j) k * y k ^ 2
        - ∑ c : q ⊕ q, (realColumns R.matrix t Fm c ⬝ᵥ y) ^ 2
        ≤ quadValue (t • realRestriction R.matrix M) y

structure SignedInvolution (n : Type) where
  perm : Equiv.Perm n
  sign : n → ℝ

structure IsSignedInvolution {n : Type} (σ : SignedInvolution n) : Prop where
  perm_involutive : ∀ i, σ.perm (σ.perm i) = i
  sign_sq : ∀ i, σ.sign i ^ 2 = 1
  sign_perm : ∀ i, σ.sign (σ.perm i) = σ.sign i

namespace SignedInvolution

variable {n : Type} (σ : SignedInvolution n)

def conjVec (u : n → ℂ) : n → ℂ := fun i => (σ.sign i : ℂ) * star (u (σ.perm i))

def conjMatrix (M : Matrix n n ℂ) : Matrix n n ℂ := fun a b =>
  ((σ.sign (σ.perm a) * σ.sign (σ.perm b) : ℝ) : ℂ) * star (M (σ.perm a) (σ.perm b))

end SignedInvolution

def ConjugateFormValue : Prop :=
  ∀ (n : Type) [Fintype n] (σ : SignedInvolution n) (M : Matrix n n ℂ) (u : n → ℂ),
    IsSignedInvolution σ → complexFormValue M (σ.conjVec u) = complexFormValue (σ.conjMatrix M) u

def ConjugateHalfLowerBound : Prop :=
  ∀ (n : Type) [Fintype n] (σ : SignedInvolution n) (M : Matrix n n ℂ)
    (Φ Φ' : (n → ℂ) → ℝ), IsSignedInvolution σ → (∀ u, Φ' (σ.conjVec u) = Φ u) →
    (∀ u, complexFormValue M u ≤ Φ u) → ∀ u, complexFormValue (σ.conjMatrix M) u ≤ Φ' u

def ConjugateOnRealSubspace : Prop :=
  ∀ (n m : Type) [Fintype n] [Fintype m] (σ : SignedInvolution n) (E : Matrix n m ℂ)
    (M : Matrix n n ℂ), IsSignedInvolution σ →
    (∀ y : m → ℝ, σ.conjVec (E *ᵥ ofRealVec y) = E *ᵥ ofRealVec y) →
    ∀ y, quadValue (realRestriction E (σ.conjMatrix M)) y = quadValue (realRestriction E M) y

def StateLowerStep : Prop :=
  ∀ (V A B B' : Type) [Fintype A] [Fintype B] [Fintype B'] (Q : V → ℝ) (v₀ : V) (z₀ : V → A → ℝ)
    (L : Matrix A B ℝ) (Ψ : Matrix (A ⊕ B) (A ⊕ B) ℝ) (Ψ' : Matrix (A ⊕ (B ⊕ B')) (A ⊕ (B ⊕ B')) ℝ),
    IsState Q v₀ z₀ L Ψ →
    (∀ z u u', quadValue Ψ' (Sum.elim z (Sum.elim u u')) ≤ quadValue Ψ (Sum.elim z u)) →
    IsState Q v₀ z₀ (fromCols L 0) Ψ'

def StateChangeStep : Prop :=
  ∀ (V A A' B : Type) [Fintype A] [DecidableEq A] [Fintype A'] [Fintype B] (Q : V → ℝ) (v₀ : V)
    (z₀ : V → A → ℝ) (L : Matrix A B ℝ) (T : Matrix A A' ℝ) (T' : Matrix A B ℝ) (Ti : Matrix A' A ℝ)
    (Ψ : Matrix (A ⊕ B) (A ⊕ B) ℝ) (Ψ' : Matrix (A' ⊕ B) (A' ⊕ B) ℝ),
    IsState Q v₀ z₀ L Ψ → T * Ti = 1 →
    (∀ z u, quadValue Ψ' (Sum.elim z u) ≤ quadValue Ψ (Sum.elim (T *ᵥ z + T' *ᵥ u) u)) →
    IsState Q v₀ (fun x => Ti *ᵥ z₀ x) (Ti * (L - T')) Ψ'

def StateRestrictStep : Prop :=
  ∀ (V A B B' : Type) [Fintype A] [Fintype B] [Fintype B'] (Q : V → ℝ) (v₀ : V) (z₀ : V → A → ℝ)
    (L : Matrix A B ℝ) (E : Matrix B B' ℝ) (Ψ : Matrix (A ⊕ B) (A ⊕ B) ℝ)
    (Ψ' : Matrix (A ⊕ B') (A ⊕ B') ℝ),
    IsState Q v₀ z₀ L Ψ →
    (∀ z u, quadValue Ψ' (Sum.elim z u) ≤ quadValue Ψ (Sum.elim z (E *ᵥ u))) →
    IsState Q v₀ z₀ (L * E) Ψ'

def StateEliminateStep : Prop :=
  ∀ (V A₁ A₂ B : Type) [Fintype A₁] [Fintype A₂] [Fintype B] (Q : V → ℝ) (v₀ : V)
    (z₀ : V → A₁ ⊕ A₂ → ℝ) (L : Matrix (A₁ ⊕ A₂) B ℝ)
    (Ψ : Matrix ((A₁ ⊕ A₂) ⊕ B) ((A₁ ⊕ A₂) ⊕ B) ℝ) (Ψ' : Matrix (A₂ ⊕ B) (A₂ ⊕ B) ℝ),
    IsState Q v₀ z₀ L Ψ →
    (∀ z₁ z₂ u, quadValue Ψ' (Sum.elim z₂ u) ≤ quadValue Ψ (Sum.elim (Sum.elim z₁ z₂) u)) →
    IsState Q v₀ (fun x i => z₀ x (Sum.inr i)) (L.submatrix Sum.inr id) Ψ'

def StateNullFormStep : Prop :=
  ∀ (V A B R : Type) [Fintype A] [Fintype B] [Fintype R] (Q : V → ℝ) (v₀ : V) (z₀ : V → A → ℝ)
    (L : Matrix A B ℝ) (N : Matrix A A ℝ) (Z : Matrix R A ℝ) (Ψ : Matrix (A ⊕ B) (A ⊕ B) ℝ)
    (Ψ' : Matrix (A ⊕ (B ⊕ R)) (A ⊕ (B ⊕ R)) ℝ),
    IsState Q v₀ z₀ L Ψ → (∀ x u, quadValue N (z₀ x + L *ᵥ u) ≤ 0) →
    (∀ x u, Z *ᵥ (z₀ x + L *ᵥ u) = 0) →
    (∀ z u u', quadValue Ψ' (Sum.elim z (Sum.elim u u'))
      ≤ quadValue Ψ (Sum.elim z u) + quadValue N z + 2 * (u' ⬝ᵥ (Z *ᵥ z))) →
    IsState Q v₀ z₀ (fromCols L 0) Ψ'

def StateIdentityStep : Prop :=
  ∀ (V A A' B R : Type) [Fintype A] [Fintype A'] [Fintype B] [Fintype R] (Q : V → ℝ) (v₀ : V)
    (z₀ : V → A → ℝ) (L : Matrix A B ℝ) (C : Matrix A' A ℝ) (Z : Matrix R A ℝ)
    (Ψ : Matrix (A ⊕ B) (A ⊕ B) ℝ) (Ψ' : Matrix (A' ⊕ B) (A' ⊕ B) ℝ),
    IsState Q v₀ z₀ L Ψ → (∀ x u, Z *ᵥ (z₀ x + L *ᵥ u) = 0) →
    (∀ z u, Z *ᵥ z = 0 → quadValue Ψ' (Sum.elim (C *ᵥ z) u) ≤ quadValue Ψ (Sum.elim z u)) →
    IsState Q v₀ (fun x => C *ᵥ z₀ x) (C * L) Ψ'

def copyIndex {A G K : Type*} : A ⊕ (K × G) → A ⊕ G :=
  Sum.elim Sum.inl (fun p => Sum.inr p.2)

def StateUnshareStep : Prop :=
  ∀ (V A G K B X : Type) [Fintype A] [Fintype G] [Fintype K] [Fintype B] [Fintype X] (Q : V → ℝ)
    (v₀ : V) (z₀ : V → A ⊕ G → ℝ) (L : Matrix (A ⊕ G) B ℝ) (Ψ : Matrix ((A ⊕ G) ⊕ B) ((A ⊕ G) ⊕ B) ℝ)
    (Ψ' : Matrix ((A ⊕ (K × G)) ⊕ (B ⊕ X)) ((A ⊕ (K × G)) ⊕ (B ⊕ X)) ℝ),
    IsState Q v₀ z₀ L Ψ →
    (∀ z u χ, quadValue Ψ' (Sum.elim (z ∘ copyIndex) (Sum.elim u χ)) ≤ quadValue Ψ (Sum.elim z u)) →
    IsState Q v₀ (fun x => z₀ x ∘ copyIndex) (fromCols (L.submatrix copyIndex id) 0) Ψ'

def StateGaugeStep : Prop :=
  ∀ (V A₀ J B : Type) [Fintype A₀] [Fintype J] [Fintype B] [DecidableEq J] (Q : V → ℝ) (v₀ : V)
    (z₀ : V → A₀ ⊕ J → ℝ) (L : Matrix (A₀ ⊕ J) B ℝ) (Nm : Matrix (A₀ ⊕ J) J ℝ)
    (Ψ : Matrix ((A₀ ⊕ J) ⊕ B) ((A₀ ⊕ J) ⊕ B) ℝ) (Ψ' : Matrix (A₀ ⊕ B) (A₀ ⊕ B) ℝ),
    IsState Q v₀ z₀ L Ψ → Nm.submatrix Sum.inr id = 1 →
    (∀ z u w, quadValue Ψ (Sum.elim (z + Nm *ᵥ w) u) = quadValue Ψ (Sum.elim z u)) →
    (∀ z u, quadValue Ψ' (Sum.elim z u) ≤ quadValue Ψ (Sum.elim (Sum.elim z 0) u)) →
    IsState Q v₀ (fun x i => (z₀ x - Nm *ᵥ (fun j => z₀ x (Sum.inr j))) (Sum.inl i))
      ((L - Nm * L.submatrix Sum.inr id).submatrix Sum.inl id) Ψ'

def GaugeFromNullVectors : Prop :=
  ∀ (A₀ J C B : Type) [Fintype A₀] [Fintype J] [Fintype C] [Fintype B] [DecidableEq J]
    (Ψ : Matrix ((A₀ ⊕ J) ⊕ B) ((A₀ ⊕ J) ⊕ B) ℝ) (N : Matrix (A₀ ⊕ J) C ℝ) (Ki : Matrix C J ℝ),
    N.submatrix Sum.inr id * Ki = 1 →
    (∀ z u w, quadValue Ψ (Sum.elim (z + N *ᵥ w) u) = quadValue Ψ (Sum.elim z u)) →
    (N * Ki).submatrix Sum.inr id = 1 ∧
      ∀ z u w, quadValue Ψ (Sum.elim (z + (N * Ki) *ᵥ w) u) = quadValue Ψ (Sum.elim z u)

def RowDominantRightInverse : Prop :=
  ∀ (J : Type) [Fintype J] [DecidableEq J] (K : Matrix J J ℝ),
    (∀ k, ∑ j ∈ Finset.univ.erase k, |K k j| < |K k k|) → ∃ Ki : Matrix J J ℝ, K * Ki = 1

def TriangularRightInverse : Prop :=
  ∀ (J : Type) [Fintype J] [DecidableEq J] (K : Matrix J J ℝ) (rank : J → ℕ),
    (∀ k j, j ≠ k → rank k ≤ rank j → K k j = 0) → (∀ k, K k k ≠ 0) →
    ∃ Ki : Matrix J J ℝ, K * Ki = 1

def StateFreeCopyStep : Prop :=
  ∀ (V A B₁ B₂ : Type) [Fintype A] [Fintype B₁] [Fintype B₂] (Q : V → ℝ) (v₀ : V)
    (z₀ : V → A → ℝ) (L : Matrix A (B₁ ⊕ B₂) ℝ) (Ψ : Matrix (A ⊕ (B₁ ⊕ B₂)) (A ⊕ (B₁ ⊕ B₂)) ℝ)
    (Ψt : Matrix (A ⊕ ((B₁ ⊕ B₁) ⊕ B₂)) (A ⊕ ((B₁ ⊕ B₁) ⊕ B₂)) ℝ)
    (Ψ' : Matrix ((A ⊕ B₁) ⊕ ((B₁ ⊕ B₁) ⊕ B₂)) ((A ⊕ B₁) ⊕ ((B₁ ⊕ B₁) ⊕ B₂)) ℝ),
    IsState Q v₀ z₀ L Ψ →
    (∀ z a u, quadValue Ψ (Sum.elim z (Sum.elim a u))
      = quadValue Ψt (Sum.elim z (Sum.elim (Sum.elim a a) u))) →
    (∀ z χ a a' u, quadValue Ψ' (Sum.elim (Sum.elim z χ) (Sum.elim (Sum.elim a a') u))
      = quadValue Ψt (Sum.elim z (Sum.elim (Sum.elim a a') u)) + 2 * (χ ⬝ᵥ (a - a'))) →
    ∃ (z₀' : V → A ⊕ B₁ → ℝ) (L' : Matrix (A ⊕ B₁) ((B₁ ⊕ B₁) ⊕ B₂) ℝ),
      (∀ x i, z₀' x (Sum.inl i) = z₀ x i) ∧
      (∀ (a a' : B₁ → ℝ) (u : B₂ → ℝ) (i : A),
        (L' *ᵥ Sum.elim (Sum.elim a a') u) (Sum.inl i) = (L *ᵥ Sum.elim a u) i) ∧
      IsState Q v₀ z₀' L' Ψ'

namespace SignedTree

variable {A B : Type} [Fintype A] [Fintype B] (T : SignedTree A B)

end SignedTree

open Classical in
structure PassesRealNodeCondition {A B : Type} [Fintype A] [Fintype B] (T : SignedTree A B)
    (ν : T.Node) (D : RealNodeData A B) : Prop where
  input_eq : T.nodeInput ν = D.input
  input_symm : D.inputᵀ = D.input
  base_symm : D.baseᵀ = D.base
  weight_pos : ∀ j, 0 < D.weight j
  row_bound : ∀ i, D.weight i * ∑ j, |(haveI := D.posFintype; haveI := T.columnFintype;
    slackRemainder D.input D.base (T.pivots ν) D.pivotValue D.posColumns (T.nodeColumns ν)) i j|
      / D.weight j ≤ D.radius i
  front_eq : T.front ν = D.base - pivotDiagonal (Finset.univ \ T.pivots ν) D.radius
  slack_le : ∀ j ∈ T.pivots ν, T.slack ν j ≤ D.pivotValue j - D.radius j

open Classical in
structure PassesComplexNodeCondition {A B : Type} [Fintype A] [Fintype B] (T : SignedTree A B)
    (ν : T.Node) (D : ComplexNodeData A B) : Prop where
  coordinates : IsCoordinateOn D.coords D.pivot
  factor_nonneg : 0 ≤ D.factor
  input_self_adjoint : D.inputᴴ = D.input
  base_self_adjoint : D.baseᴴ = D.base
  weight_pos : ∀ j, 0 < D.weight j
  row_bound : ∀ i, D.weight i * (haveI := D.indexFintype; ∑ j,
    ‖(haveI := D.posFintype; haveI := D.negFintype;
      complexSlackRemainder D.input D.base D.pivot D.pivotValue D.posColumns D.negColumns) i j‖
      / D.weight j) ≤ D.radius i
  input_eq : T.nodeInput ν = (haveI := D.indexFintype; D.factor • realRestriction D.coords.matrix D.input)
  front_eq : T.front ν = (haveI := D.indexFintype;
    D.factor • realRestriction D.coords.matrix (D.base - complexDiagonal (Finset.univ \ D.pivot) D.radius))
  pivots_eq : T.pivots ν = D.coords.pivotImage D.pivot
  slack_le : ∀ k ∈ T.pivots ν,
    T.slack ν k ≤ D.factor * D.coords.slackOn D.pivot (fun j => D.pivotValue j - D.radius j) k
  columns : ∃ e : D.Neg ⊕ D.Neg → T.Column, Function.Injective e ∧ ∀ c,
    T.columnNode (e c) = ν ∧
      T.column (e c) = (haveI := D.indexFintype; realColumns D.coords.matrix D.factor D.negColumns c)

def PassesNodeCondition {A B : Type} [Fintype A] [Fintype B] (T : SignedTree A B) (ν : T.Node) : Prop :=
  (∃ D : RealNodeData A B, PassesRealNodeCondition T ν D) ∨
    ∃ D : ComplexNodeData A B, PassesComplexNodeCondition T ν D

structure SignedStateCertificate (V : Type) where
  Slaved : Type
  slavedFintype : Fintype Slaved
  Free : Type
  freeFintype : Fintype Free
  basePoint : V
  data : V → Slaved → ℝ
  freeMap : Matrix Slaved Free ℝ
  tree : SignedTree Slaved Free

structure IsSignedStateCertificate {V : Type} (Q : V → ℝ) (C : SignedStateCertificate V) :
    Prop where
  base_value : Q C.basePoint ≤ 0
  state : (haveI := C.slavedFintype; haveI := C.freeFintype;
    IsState Q C.basePoint C.data C.freeMap C.tree.totalForm)
  root_parent : C.tree.parent C.tree.root = none
  only_root : ∀ ν, C.tree.parent ν = none → ν = C.tree.root
  node_conditions : ∀ ν, (haveI := C.slavedFintype; haveI := C.freeFintype; PassesNodeCondition C.tree ν)
  pivot_count : (haveI := C.slavedFintype; haveI := C.freeFintype; PassesPivotCount C.tree)

def StateCertificateNonneg : Prop :=
  ∀ (V : Type) (Q : V → ℝ) (C : SignedStateCertificate V), IsSignedStateCertificate Q C →
    ∀ x, 0 ≤ Q x

structure CertificateLayerHolds : Prop where
  terminal_test : StateTerminalTest
  tree_lower : SignedTreeLowerBound
  pivot_count : PivotCountPositive
  certificate_terminal : SignedCertificateTerminal
  tree_is_signed : TreeCertificateIsSigned
  slack_real : SignedSlackBound
  slack_complex : ComplexSignedSlackBound
  real_restriction : RealRestrictionValue
  real_restriction_add : RealRestrictionAdd
  column_split : ComplexColumnSplit
  coordinate_slack : CoordinateSlack
  complex_node : ComplexNodeRealBound
  conjugate_value : ConjugateFormValue
  conjugate_lower : ConjugateHalfLowerBound
  conjugate_real : ConjugateOnRealSubspace
  step_lower : StateLowerStep
  step_change : StateChangeStep
  step_restrict : StateRestrictStep
  step_eliminate : StateEliminateStep
  step_null : StateNullFormStep
  step_identity : StateIdentityStep
  step_unshare : StateUnshareStep
  step_gauge : StateGaugeStep
  gauge_null_vectors : GaugeFromNullVectors
  row_dominant : RowDominantRightInverse
  triangular_inverse : TriangularRightInverse
  step_free_copy : StateFreeCopyStep
  state_certificate : StateCertificateNonneg

theorem signedCertificateTerminal_of_parts (h₁ : StateTerminalTest) (h₂ : SignedTreeLowerBound)
    (h₃ : PivotCountPositive) : SignedCertificateTerminal := by
  intro V A B _ _ Q v₀ z₀ L T hT hP hQ hS
  obtain ⟨P, hcard, hpos⟩ := h₃ A B T hP
  refine h₁ V A B Q v₀ z₀ L T.rootForm ∅ P hQ
    ⟨hS.1, fun x u => (h₂ A B T hT _).trans (hS.2 x u)⟩ ?_ (by simpa using hcard) hpos
  intro x y hx hy
  have hxy : x = y := by
    funext i
    cases i with
    | inl i => exact hx i (by simp)
    | inr j => exact hy j
  rw [hxy]

theorem complexNodeRealBound_of_parts (h₁ : ComplexSignedSlackBound) (h₂ : RealRestrictionValue)
    (h₃ : ComplexColumnSplit) (h₄ : CoordinateSlack) : ComplexNodeRealBound := by
  intro n m p q _ _ _ _ _ _ R t M S pivot δ w r Fp Fm hR ht hM hS hw hr y
  have key := h₁ n p q M S pivot δ w r Fp Fm hM hS hw hr (R.matrix *ᵥ ofRealVec y)
  have hsmul : ∀ N : Matrix m m ℝ, quadValue (t • N) y = t * quadValue N y := by
    intro N
    simp only [quadValue, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hslack : ∑ k ∈ R.pivotImage pivot, t * R.slackOn pivot (fun j => δ j - r j) k * y k ^ 2
      = t * ∑ j ∈ pivot, (δ j - r j) * ‖(R.matrix *ᵥ ofRealVec y) j‖ ^ 2 := by
    have hc := h₄ n m R pivot (fun j => δ j - r j) y hR
    rw [hc, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hcol : ∑ c : q ⊕ q, (realColumns R.matrix t Fm c ⬝ᵥ y) ^ 2
      = t * ∑ c, ‖∑ i, star (Fm i c) * (R.matrix *ᵥ ofRealVec y) i‖ ^ 2 := by
    rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => (h₃ n m q R.matrix Fm t y c ht).symm
  rw [hsmul, hsmul, h₂, h₂, hslack, hcol]
  have hk := mul_le_mul_of_nonneg_left key ht
  linarith

theorem tree_terminal_of_signed (h₁ : StateTerminalTest) (h₂ : SignedTreeLowerBound)
    (h₃ : TreeCertificateIsSigned) (V : Type) [AddCommGroup V] [Module ℝ V] {a b : ℕ} (Q : V → ℝ)
    (z₀ : V →ₗ[ℝ] Fin a → ℝ) (L : Matrix (Fin a) (Fin b) ℝ) (T : TreeCertificate a b) :
    IsTreeCertificate T → Q 0 ≤ 0 →
    IsStateBound Q z₀ L ((haveI := T.cellFintype; ∑ c, T.cellForm c) + T.globalForm) →
    ∀ x, 0 ≤ Q x := by
  intro hT hQ hS
  obtain ⟨S, hSig, htot, E, P, hind, hcard, hpos⟩ := h₃ a b T hT
  refine h₁ V (Fin a) (Fin b) Q 0 (⇑z₀) L S.rootForm E P hQ ⟨map_zero z₀, fun x u => ?_⟩ hind
    (by simpa using hcard) hpos
  refine (h₂ _ _ S hSig _).trans ?_
  rw [htot]
  exact hS x u

theorem isSignedTree_of_nodeConditions (h₁ : SignedSlackBound) (h₂ : ComplexNodeRealBound)
    {A B : Type} [Fintype A] [Fintype B] (T : SignedTree A B) (hroot : T.parent T.root = none)
    (honly : ∀ ν, T.parent ν = none → ν = T.root) (hnode : ∀ ν, PassesNodeCondition T ν) :
    IsSignedTree T := by
  refine ⟨hroot, honly, fun ν x => ?_⟩
  letI := T.columnFintype
  rcases hnode ν with ⟨D, hD⟩ | ⟨D, hD⟩
  · letI := D.posFintype
    open Classical in
    have key := h₁ (A ⊕ B) D.Pos T.Column D.input D.base (T.pivots ν) D.pivotValue D.weight
      D.radius D.posColumns (T.nodeColumns ν) hD.input_symm hD.base_symm hD.weight_pos
      hD.row_bound x
    have hgain : T.pivotGain ν x ≤ ∑ j ∈ T.pivots ν, (D.pivotValue j - D.radius j) * x j ^ 2 :=
      Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (hD.slack_le j hj) (sq_nonneg _)
    have hloss : ∑ c, (∑ i, T.nodeColumns ν i c * x i) ^ 2 = T.columnLoss ν x := by
      classical
      unfold SignedTree.columnLoss SignedTree.nodeColumns
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun c _ => ?_
      split_ifs with hc
      · simp only [dotProduct]
      · simp
    rw [hD.front_eq, hD.input_eq]
    linarith
  · letI := D.indexFintype
    letI := D.posFintype
    letI := D.negFintype
    open Classical in
    have key := h₂ D.Index (A ⊕ B) D.Pos D.Neg D.coords D.factor D.input D.base D.pivot
      D.pivotValue D.weight D.radius D.posColumns D.negColumns hD.coordinates hD.factor_nonneg
      hD.input_self_adjoint hD.base_self_adjoint hD.weight_pos hD.row_bound x
    have hgain : T.pivotGain ν x ≤ ∑ k ∈ T.pivots ν,
        D.factor * D.coords.slackOn D.pivot (fun j => D.pivotValue j - D.radius j) k * x k ^ 2 :=
      Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (hD.slack_le k hk) (sq_nonneg _)
    obtain ⟨e, he, hec⟩ := hD.columns
    have hloss : ∑ c : D.Neg ⊕ D.Neg,
        (realColumns D.coords.matrix D.factor D.negColumns c ⬝ᵥ x) ^ 2 ≤ T.columnLoss ν x := by
      classical
      calc ∑ c : D.Neg ⊕ D.Neg, (realColumns D.coords.matrix D.factor D.negColumns c ⬝ᵥ x) ^ 2
          = ∑ c ∈ Finset.univ.map ⟨e, he⟩, (T.column c ⬝ᵥ x) ^ 2 := by
            rw [Finset.sum_map]
            exact Finset.sum_congr rfl fun c _ => by simp only [Function.Embedding.coeFn_mk, (hec c).2]
        _ ≤ T.columnLoss ν x := by
            unfold SignedTree.columnLoss
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => sq_nonneg _
            intro c hc
            obtain ⟨d, -, rfl⟩ := Finset.mem_map.1 hc
            simpa using (hec d).1
    rw [hD.pivots_eq] at hgain
    rw [hD.front_eq, hD.input_eq]
    linarith

theorem stateCertificateNonneg_of_parts (h₁ : SignedCertificateTerminal) (h₂ : SignedSlackBound)
    (h₃ : ComplexNodeRealBound) : StateCertificateNonneg := by
  intro V Q C hC
  letI := C.slavedFintype
  letI := C.freeFintype
  exact h₁ V C.Slaved C.Free Q C.basePoint C.data C.freeMap C.tree
    (isSignedTree_of_nodeConditions h₂ h₃ C.tree hC.root_parent hC.only_root hC.node_conditions)
    hC.pivot_count hC.base_value hC.state

end YangMills.FormCertificate
end

-- ===== CertCell/CertTerminalTest.lean

open Matrix YangMills.FormCertificate.Finite

noncomputable section

namespace YangMills.FormCertificate

theorem stateTerminalTest : StateTerminalTest := by
  intro V A B _ _ Q v₀ z₀ L Ψ E P hQ hS hE hcard hpos x
  classical
  obtain ⟨hz₀, hbound⟩ := hS
  let N := {i : A // i ∉ E}
  let r : (A ⊕ B → ℝ) →ₗ[ℝ] (N ⊕ B → ℝ) := LinearMap.funLeft ℝ ℝ (Sum.map Subtype.val id)
  let s : (B → ℝ) →ₗ[ℝ] (A ⊕ B → ℝ) :=
    { toFun := fun u => Sum.elim (L *ᵥ u) u
      map_add' := fun u w => by
        funext k
        cases k <;> simp [Matrix.mulVec_add]
      map_smul' := fun c u => by
        funext k
        cases k <;> simp [Matrix.mulVec_smul] }
  let G : (P × (B → ℝ)) →ₗ[ℝ] (N ⊕ B → ℝ) :=
    r ∘ₗ P.subtype ∘ₗ LinearMap.fst ℝ P (B → ℝ) - r ∘ₗ s ∘ₗ LinearMap.snd ℝ P (B → ℝ)
  have hsame : ∀ y w : A ⊕ B → ℝ, r y = r w → quadValue Ψ y = quadValue Ψ w := by
    intro y w h
    refine hE y w (fun i hi => ?_) (fun j => ?_)
    · simpa [r, LinearMap.funLeft_apply] using congrFun h (Sum.inl ⟨i, hi⟩)
    · simpa [r, LinearMap.funLeft_apply] using congrFun h (Sum.inr j)
  have hneg : ∀ u, quadValue Ψ (s u) ≤ 0 := by
    intro u
    have h := hbound v₀ u
    rw [hz₀, zero_add] at h
    exact h.trans hQ
  have hinj : Function.Injective G := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨⟨p, hp⟩, u⟩ hG
    have hr : r p = r (s u) := sub_eq_zero.mp hG
    have hp0 : p = 0 := by
      by_contra hne
      have h1 := hpos p hp hne
      have h2 := hsame _ _ hr
      have h3 := hneg u
      linarith
    subst hp0
    have hu : u = 0 := by
      funext j
      simpa [r, s, LinearMap.funLeft_apply] using (congrFun hr (Sum.inr j)).symm
    subst hu
    rfl
  have hsurj : Function.Surjective G := by
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    have hN : Fintype.card N + E.card = Fintype.card A := by
      have h1 : Fintype.card N = Fintype.card A - Fintype.card {i : A // i ∈ E} :=
        Fintype.card_subtype_compl _
      have h2 : Fintype.card {i : A // i ∈ E} = E.card := Fintype.card_coe E
      have h3 : E.card ≤ Fintype.card A := Finset.card_le_univ E
      omega
    have hge : Module.finrank ℝ (N ⊕ B → ℝ) ≤ Module.finrank ℝ (P × (B → ℝ)) := by
      rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
        Module.finrank_fintype_fun_eq_card, Fintype.card_sum]
      omega
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (le_antisymm hle hge)).mp hinj
  obtain ⟨⟨⟨p, hp⟩, u⟩, hG⟩ := hsurj (r (Sum.elim (z₀ x) 0))
  have hG' : r p - r (s u) = r (Sum.elim (z₀ x) 0) := hG
  have hsplit : (Sum.elim (z₀ x + L *ᵥ u) u : A ⊕ B → ℝ) = Sum.elim (z₀ x) 0 + s u := by
    funext k
    cases k <;> simp [s]
  have hr : r p = r (Sum.elim (z₀ x + L *ᵥ u) u) := by
    rw [hsplit, map_add, ← hG']
    abel
  have hnn : 0 ≤ quadValue Ψ p := by
    by_cases h0 : p = 0
    · simp [h0, quadValue]
    · exact (hpos p hp h0).le
  rw [hsame _ _ hr] at hnn
  exact hnn.trans (hbound x u)

end YangMills.FormCertificate
end

-- ===== CertCell/CertTreeLowerBound.lean

open Matrix YangMills.FormCertificate.Finite

noncomputable section

namespace YangMills.FormCertificate

private theorem quad_add_forms {ι : Type*} [Fintype ι] (M N : Matrix ι ι ℝ) (x : ι → ℝ) :
    quadValue (M + N) x = quadValue M x + quadValue N x := by
  simp [quadValue, Matrix.add_mulVec, dotProduct_add]

private theorem quad_sub_forms {ι : Type*} [Fintype ι] (M N : Matrix ι ι ℝ) (x : ι → ℝ) :
    quadValue (M - N) x = quadValue M x - quadValue N x := by
  simp [quadValue, Matrix.sub_mulVec, dotProduct_sub]

private theorem quad_finset_sum {ι κ : Type*} [Fintype ι] (s : Finset κ) (M : κ → Matrix ι ι ℝ)
    (x : ι → ℝ) : quadValue (∑ k ∈ s, M k) x = ∑ k ∈ s, quadValue (M k) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [quadValue]
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, quad_add_forms, ih]

private theorem quad_diagonal_form {ι : Type*} [Fintype ι] [DecidableEq ι] (d x : ι → ℝ) :
    quadValue (diagonal d) x = ∑ j, d j * x j ^ 2 := by
  simp only [quadValue, mulVec_diagonal, dotProduct]
  exact Finset.sum_congr rfl (fun j _ => by ring)

private theorem quad_outer_form {ι : Type*} [Fintype ι] (c x : ι → ℝ) :
    quadValue (vecMulVec c c) x = (c ⬝ᵥ x) ^ 2 := by
  simp only [quadValue, mulVec, vecMulVec, dotProduct, of_apply, sq, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))

theorem signedTreeLowerBound : SignedTreeLowerBound := by
  intro A B _ _ T hT x
  classical
  let _ := T.leafFintype
  let _ := T.nodeFintype
  let _ := T.columnFintype
  set f : T.Node → ℝ := fun μ => quadValue (T.front μ) x with hf
  set g : T.Leaf → ℝ := fun l => quadValue (T.leafForm l) x with hg
  have hsum : ∑ ν, (f ν + T.pivotGain ν x - T.columnLoss ν x) ≤ ∑ ν, quadValue (T.nodeInput ν) x :=
    Finset.sum_le_sum (fun ν _ => hT.node_bound ν x)
  have hin : ∀ ν, quadValue (T.nodeInput ν) x =
      (∑ l, if T.leafNode l = ν then g l else 0) + ∑ μ, if T.parent μ = some ν then f μ else 0 := by
    intro ν
    unfold SignedTree.nodeInput
    rw [quad_add_forms, quad_finset_sum, quad_finset_sum, Finset.sum_filter, Finset.sum_filter]
  have hleaves : ∑ ν, (∑ l, if T.leafNode l = ν then g l else 0) = ∑ l, g l := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    simp
  have hkids : ∑ ν, (∑ μ, if T.parent μ = some ν then f μ else 0) = ∑ μ, f μ - f T.root := by
    rw [Finset.sum_comm]
    have h1 : ∀ μ ∈ (Finset.univ : Finset T.Node),
        (∑ ν, if T.parent μ = some ν then f μ else 0) = f μ - if μ = T.root then f μ else 0 := by
      intro μ _
      by_cases hne : μ = T.root
      · subst hne
        simp [hT.root_parent]
      · obtain ⟨ν0, hν0⟩ : ∃ ν0, T.parent μ = some ν0 := by
          cases h : T.parent μ with
          | none => exact absurd (hT.only_root μ h) hne
          | some ν0 => exact ⟨ν0, rfl⟩
        rw [hν0]
        simp [hne]
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib]
    simp
  have htot : quadValue T.totalForm x = ∑ l, g l := by
    unfold SignedTree.totalForm
    rw [quad_finset_sum]
  have hgain : ∀ ν, quadValue (diagonal (fun j => if j ∈ T.pivots ν then T.slack ν j else 0)) x
      = T.pivotGain ν x := by
    intro ν
    rw [quad_diagonal_form]
    unfold SignedTree.pivotGain
    simp only [ite_mul, zero_mul]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  have hloss : ∑ c, quadValue (vecMulVec (T.column c) (T.column c)) x = ∑ ν, T.columnLoss ν x := by
    unfold SignedTree.columnLoss
    simp only [quad_outer_form]
    rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun c => {T.columnNode c})]
    · simp
    · intro c ν
      simp [eq_comm]
  have hroot : quadValue T.rootForm x = f T.root + ∑ ν, T.pivotGain ν x - ∑ ν, T.columnLoss ν x := by
    unfold SignedTree.rootForm
    rw [quad_sub_forms, quad_add_forms, quad_finset_sum, quad_finset_sum, ← hloss]
    simp only [hgain, hf]
  rw [Finset.sum_congr rfl (fun ν _ => hin ν), Finset.sum_add_distrib, hleaves, hkids,
    Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum
  rw [hroot, htot]
  linarith
end YangMills.FormCertificate
end

-- ===== CertCell/CertPivotCount.lean

open Matrix YangMills.FormCertificate.Finite

noncomputable section

namespace YangMills.FormCertificate

private theorem quadValue_add_matrix {ι : Type*} [Fintype ι] (M N : Matrix ι ι ℝ) (x : ι → ℝ) :
    quadValue (M + N) x = quadValue M x + quadValue N x := by
  simp [quadValue, add_mulVec, dotProduct_add]

private theorem quadValue_sub_matrix {ι : Type*} [Fintype ι] (M N : Matrix ι ι ℝ) (x : ι → ℝ) :
    quadValue (M - N) x = quadValue M x - quadValue N x := by
  simp [quadValue, sub_mulVec, dotProduct_sub]

private theorem quadValue_sum_matrix {ι κ : Type*} [Fintype ι] (s : Finset κ)
    (M : κ → Matrix ι ι ℝ) (x : ι → ℝ) :
    quadValue (∑ k ∈ s, M k) x = ∑ k ∈ s, quadValue (M k) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [quadValue]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, quadValue_add_matrix, ih]

private theorem quadValue_diagonal_matrix {ι : Type*} [Fintype ι] [DecidableEq ι] (d x : ι → ℝ) :
    quadValue (diagonal d) x = ∑ j, d j * x j ^ 2 := by
  simp only [quadValue, dotProduct, mulVec_diagonal]
  exact Finset.sum_congr rfl (fun j _ => by ring)

private theorem quadValue_vecMulVec_self {ι : Type*} [Fintype ι] (c x : ι → ℝ) :
    quadValue (vecMulVec c c) x = (c ⬝ᵥ x) ^ 2 := by
  simp only [quadValue, vecMulVec_mulVec]
  simp [dotProduct_smul, dotProduct_comm x c, sq]

theorem pivotCountPositive : PivotCountPositive := by
  intro A B _ _ T hT
  classical
  let _ : Fintype T.Node := T.nodeFintype
  let _ : Fintype T.Column := T.columnFintype
  let f : (A ⊕ B → ℝ) →ₗ[ℝ] (T.Column → ℝ) :=
    { toFun := fun x c => T.column c ⬝ᵥ x
      map_add' := by
        intro x y
        funext c
        simp [dotProduct_add]
      map_smul' := by
        intro r x
        funext c
        simp [dotProduct_smul] }
  refine ⟨LinearMap.ker f, ?_, ?_⟩
  · have h1 := LinearMap.finrank_range_add_finrank_ker f
    have h2 : Module.finrank ℝ (LinearMap.range f) ≤ Fintype.card T.Column := by
      simpa using Submodule.finrank_le (LinearMap.range f)
    have h3 : Module.finrank ℝ (A ⊕ B → ℝ) = Fintype.card A + Fintype.card B := by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum]
    have h4 : Fintype.card T.Column ≤ Fintype.card B := hT.column_count
    omega
  · intro y hy hy0
    have hcol : ∀ c, T.column c ⬝ᵥ y = 0 := fun c => congrFun (LinearMap.mem_ker.mp hy) c
    unfold SignedTree.rootForm
    rw [quadValue_sub_matrix, quadValue_add_matrix, quadValue_sum_matrix, quadValue_sum_matrix]
    simp only [quadValue_diagonal_matrix, quadValue_vecMulVec_self, hcol]
    have hzero : ∑ c : T.Column, (0 : ℝ) ^ 2 = 0 := by simp
    rw [hzero, sub_zero]
    refine add_pos_of_nonneg_of_pos (hT.root_front_nonneg y) ?_
    obtain ⟨j, hj⟩ : ∃ j, y j ≠ 0 := by
      by_contra h
      exact hy0 (funext fun i => not_not.mp fun hi => h ⟨i, hi⟩)
    obtain ⟨ν, hν⟩ := hT.every_variable_pivoted j
    refine Finset.sum_pos' (fun μ _ => Finset.sum_nonneg (fun i _ => ?_))
      ⟨ν, Finset.mem_univ _, Finset.sum_pos' (fun i _ => ?_) ⟨j, Finset.mem_univ _, ?_⟩⟩
    · split_ifs with h
      · exact mul_nonneg (hT.slack_positive _ _ h).le (sq_nonneg _)
      · simp
    · split_ifs with h
      · exact mul_nonneg (hT.slack_positive _ _ h).le (sq_nonneg _)
      · simp
    · rw [if_pos hν]
      exact mul_pos (hT.slack_positive _ _ hν) (by positivity)

end YangMills.FormCertificate
end

-- ===== CertCell/CertSlackBound.lean

open Matrix YangMills.FormCertificate.Finite

noncomputable section

namespace YangMills.FormCertificate

private theorem quadValue_add_forms {n : Type*} [Fintype n] (A B : Matrix n n ℝ) (x : n → ℝ) :
    quadValue (A + B) x = quadValue A x + quadValue B x := by
  simp [quadValue, Matrix.add_mulVec, dotProduct_add]

private theorem quadValue_sub_forms {n : Type*} [Fintype n] (A B : Matrix n n ℝ) (x : n → ℝ) :
    quadValue (A - B) x = quadValue A x - quadValue B x := by
  simp [quadValue, Matrix.sub_mulVec, dotProduct_sub]

private theorem quadValue_pivotDiagonal {n : Type*} [Fintype n] [DecidableEq n] (s : Finset n)
    (d x : n → ℝ) : quadValue (pivotDiagonal s d) x = ∑ j ∈ s, d j * x j ^ 2 := by
  rw [quadValue, pivotDiagonal, dotProduct]
  simp only [mulVec_diagonal]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => j ∈ s)]
  have h1 : ∑ j ∈ Finset.univ.filter (fun j => j ∈ s), x j * ((if j ∈ s then d j else 0) * x j)
      = ∑ j ∈ s, d j * x j ^ 2 := by
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [if_pos hj]; ring
  have h2 : ∑ j ∈ Finset.univ.filter (fun j => j ∉ s), x j * ((if j ∈ s then d j else 0) * x j)
      = 0 := by
    refine Finset.sum_eq_zero (fun j hj => ?_)
    rw [if_neg (Finset.mem_filter.mp hj).2]; ring
  rw [h1, h2, add_zero]

private theorem quadValue_pairMatrix {n p : Type*} [Fintype n] [Fintype p] (F : Matrix n p ℝ)
    (x : n → ℝ) : quadValue (F * Fᵀ) x = ∑ c, (∑ i, F i c * x i) ^ 2 := by
  rw [quadValue, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  simp [dotProduct, mulVec, sq]

private theorem two_abs_mul_le_weighted (a b u v : ℝ) (hu : 0 < u) (hv : 0 < v) :
    2 * (|a| * |b|) ≤ a ^ 2 * u / v + b ^ 2 * v / u := by
  rw [div_add_div _ _ hv.ne' hu.ne', le_div_iff₀ (mul_pos hv hu), ← sq_abs a, ← sq_abs b]
  nlinarith [sq_nonneg (|a| * u - |b| * v)]

private theorem neg_weighted_le_quadValue {n : Type*} [Fintype n] (D : Matrix n n ℝ)
    (hD : Dᵀ = D) (w r : n → ℝ) (hw : ∀ j, 0 < w j)
    (hr : ∀ i, w i * ∑ j, |D i j| / w j ≤ r i) (x : n → ℝ) :
    -∑ i, r i * x i ^ 2 ≤ quadValue D x := by
  have hsymm : ∀ i j, |D j i| = |D i j| := by
    intro i j
    have := congrFun (congrFun hD i) j
    rw [transpose_apply] at this
    rw [this]
  have h1 : quadValue D x = ∑ i, ∑ j, x i * (D i j * x j) := by
    simp [quadValue, dotProduct, mulVec, Finset.mul_sum]
  have h2 : |quadValue D x| ≤ ∑ i, ∑ j, |D i j| * (|x i| * |x j|) := by
    rw [h1]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl (fun j _ => ?_)))
    rw [abs_mul, abs_mul]; ring
  have h3 : 2 * ∑ i, ∑ j, |D i j| * (|x i| * |x j|)
      ≤ ∑ i, ∑ j, |D i j| * (x i ^ 2 * w i / w j) + ∑ i, ∑ j, |D i j| * (x j ^ 2 * w j / w i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun i _ => ?_)
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun j _ => ?_)
    have := two_abs_mul_le_weighted (x i) (x j) (w i) (w j) (hw i) (hw j)
    have hab := abs_nonneg (D i j)
    nlinarith [mul_le_mul_of_nonneg_left this hab]
  have h4 : ∑ i, ∑ j, |D i j| * (x j ^ 2 * w j / w i)
      = ∑ i, ∑ j, |D i j| * (x i ^ 2 * w i / w j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [hsymm i j]
  have h5 : ∑ i, ∑ j, |D i j| * (x i ^ 2 * w i / w j) ≤ ∑ i, r i * x i ^ 2 := by
    refine Finset.sum_le_sum (fun i _ => ?_)
    have he : ∑ j, |D i j| * (x i ^ 2 * w i / w j) = x i ^ 2 * (w i * ∑ j, |D i j| / w j) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      ring
    rw [he, mul_comm (r i)]
    exact mul_le_mul_of_nonneg_left (hr i) (sq_nonneg _)
  have h6 := neg_abs_le (quadValue D x)
  linarith

theorem signedSlackBound : SignedSlackBound := by
  intro n p q _ _ _ _ M S pivot δ w r Fp Fm hM hS hw hr x
  set D := slackRemainder M S pivot δ Fp Fm with hDdef
  have hdecomp : M = pivotDiagonal pivot δ + Fp * Fpᵀ - Fm * Fmᵀ + S + D := by
    rw [hDdef, slackRemainder]; abel
  have hDsym : Dᵀ = D := by
    rw [hDdef, slackRemainder, pivotDiagonal]
    simp only [transpose_sub, transpose_add, transpose_mul, transpose_transpose, diagonal_transpose,
      hM, hS]
  have hkey := neg_weighted_le_quadValue D hDsym w r hw hr x
  have hfp : 0 ≤ ∑ c, (∑ i, Fp i c * x i) ^ 2 := Finset.sum_nonneg (fun c _ => sq_nonneg _)
  have hsplit : ∑ j ∈ Finset.univ \ pivot, r j * x j ^ 2 + ∑ j ∈ pivot, r j * x j ^ 2
      = ∑ j, r j * x j ^ 2 := Finset.sum_sdiff (Finset.subset_univ pivot)
  have hdiff : ∑ j ∈ pivot, (δ j - r j) * x j ^ 2
      = ∑ j ∈ pivot, δ j * x j ^ 2 - ∑ j ∈ pivot, r j * x j ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring
  conv_rhs => rw [hdecomp]
  simp only [quadValue_add_forms, quadValue_sub_forms, quadValue_pivotDiagonal, quadValue_pairMatrix]
  rw [hdiff]
  linarith

end YangMills.FormCertificate
end

-- ===== CertCell/CertComplexSlackBound.lean

open Matrix

noncomputable section

namespace YangMills.FormCertificate

private lemma formValue_add {n : Type*} [Fintype n] (M N : Matrix n n ℂ) (z : n → ℂ) :
    complexFormValue (M + N) z = complexFormValue M z + complexFormValue N z := by
  unfold complexFormValue
  rw [add_mulVec, dotProduct_add, Complex.add_re]

private lemma formValue_sub {n : Type*} [Fintype n] (M N : Matrix n n ℂ) (z : n → ℂ) :
    complexFormValue (M - N) z = complexFormValue M z - complexFormValue N z := by
  unfold complexFormValue
  rw [sub_mulVec, dotProduct_sub, Complex.sub_re]

private lemma formValue_eq_sum {n : Type*} [Fintype n] (M : Matrix n n ℂ) (z : n → ℂ) :
    complexFormValue M z = ∑ i, ∑ j, (star (z i) * M i j * z j).re := by
  unfold complexFormValue
  simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum, Complex.re_sum, mul_assoc]

private lemma re_star_mul_self {z : ℂ} : (star z * z).re = ‖z‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [Complex.mul_re]

private lemma formValue_diagonal {n : Type*} [Fintype n] [DecidableEq n] (P : Finset n)
    (δ : n → ℝ) (z : n → ℂ) :
    complexFormValue (complexDiagonal P δ) z = ∑ j ∈ P, δ j * ‖z j‖ ^ 2 := by
  rw [formValue_eq_sum]
  have h : ∀ i, ∑ j, (star (z i) * complexDiagonal P δ i j * z j).re
      = if i ∈ P then δ i * ‖z i‖ ^ 2 else 0 := by
    intro i
    rw [Finset.sum_eq_single i]
    · simp only [complexDiagonal, pivotDiagonal, map_apply, diagonal_apply_eq]
      split_ifs
      · rw [← re_star_mul_self]
        simp [Complex.mul_re]
        ring
      · simp
    · intro j _ hj
      simp [complexDiagonal, pivotDiagonal, map_apply, diagonal_apply_ne _ (Ne.symm hj)]
    · intro h
      exact absurd (Finset.mem_univ i) h
  simp_rw [h]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

private lemma formValue_pairMatrix {n q : Type*} [Fintype n] [Fintype q] (F : Matrix n q ℂ)
    (z : n → ℂ) :
    complexFormValue (F * Fᴴ) z = ∑ c, ‖∑ i, star (F i c) * z i‖ ^ 2 := by
  unfold complexFormValue
  rw [← mulVec_mulVec, dotProduct_mulVec]
  have h : star z ᵥ* F = star (Fᴴ *ᵥ z) := by
    rw [star_mulVec, conjTranspose_conjTranspose]
  rw [h]
  simp only [dotProduct, Complex.re_sum, Pi.star_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [re_star_mul_self]
  simp [mulVec, dotProduct, conjTranspose_apply]

private lemma weighted_product_le {a b u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    a * b ≤ (u / v * a ^ 2 + v / u * b ^ 2) / 2 := by
  have key : (u / v * a ^ 2 + v / u * b ^ 2) / 2 - a * b = (u * a - v * b) ^ 2 / (2 * u * v) := by
    field_simp
    ring
  have : 0 ≤ (u * a - v * b) ^ 2 / (2 * u * v) := by positivity
  linarith

private lemma remainder_lower {n : Type*} [Fintype n] (R : Matrix n n ℂ) (w r : n → ℝ)
    (hR : ∀ i j, ‖R j i‖ = ‖R i j‖) (hw : ∀ j, 0 < w j)
    (hr : ∀ i, w i * ∑ j, ‖R i j‖ / w j ≤ r i) (z : n → ℂ) :
    -∑ i, r i * ‖z i‖ ^ 2 ≤ complexFormValue R z := by
  rw [formValue_eq_sum]
  have h1 : ∀ i j, -(‖R i j‖ * ((w i / w j * ‖z i‖ ^ 2 + w j / w i * ‖z j‖ ^ 2) / 2))
      ≤ (star (z i) * R i j * z j).re := by
    intro i j
    have e1 : -‖star (z i) * R i j * z j‖ ≤ (star (z i) * R i j * z j).re := by
      have := Complex.abs_re_le_norm (star (z i) * R i j * z j)
      have := neg_abs_le (star (z i) * R i j * z j).re
      linarith
    have e2 : ‖star (z i) * R i j * z j‖ = ‖R i j‖ * (‖z i‖ * ‖z j‖) := by
      rw [norm_mul, norm_mul, norm_star]
      ring
    have e3 := weighted_product_le (a := ‖z i‖) (b := ‖z j‖) (hw i) (hw j)
    have e4 := mul_le_mul_of_nonneg_left e3 (norm_nonneg (R i j))
    linarith
  have h2 : ∑ i, ∑ j, ‖R i j‖ * ((w i / w j * ‖z i‖ ^ 2 + w j / w i * ‖z j‖ ^ 2) / 2)
      = ∑ i, (w i * ∑ j, ‖R i j‖ / w j) * ‖z i‖ ^ 2 := by
    have s1 : ∀ i j, ‖R i j‖ * ((w i / w j * ‖z i‖ ^ 2 + w j / w i * ‖z j‖ ^ 2) / 2)
        = ‖R i j‖ * (w i / w j * ‖z i‖ ^ 2) / 2 + ‖R i j‖ * (w j / w i * ‖z j‖ ^ 2) / 2 := by
      intro i j
      ring
    simp_rw [s1, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j => ‖R i j‖ * (w j / w i * ‖z j‖ ^ 2) / 2)]
    simp_rw [hR]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have h3 : ∑ i, (w i * ∑ j, ‖R i j‖ / w j) * ‖z i‖ ^ 2 ≤ ∑ i, r i * ‖z i‖ ^ 2 :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hr i) (by positivity)
  have h4 : -∑ i, ∑ j, ‖R i j‖ * ((w i / w j * ‖z i‖ ^ 2 + w j / w i * ‖z j‖ ^ 2) / 2)
      ≤ ∑ i, ∑ j, (star (z i) * R i j * z j).re := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun j _ => h1 i j
  linarith

private lemma complexDiagonal_conjTranspose {n : Type*} [DecidableEq n] (P : Finset n)
    (δ : n → ℝ) : (complexDiagonal P δ)ᴴ = complexDiagonal P δ := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [complexDiagonal, pivotDiagonal, conjTranspose_apply]
  · simp [complexDiagonal, pivotDiagonal, conjTranspose_apply, diagonal_apply_ne _ h,
      diagonal_apply_ne _ (Ne.symm h)]

theorem complexSignedSlackBound : ComplexSignedSlackBound := by
  intro n p q _ _ _ _ M S pivot δ w r Fp Fm hM hS hw hr z
  set R := complexSlackRemainder M S pivot δ Fp Fm with hRdef
  have hRH : Rᴴ = R := by
    simp only [hRdef, complexSlackRemainder, conjTranspose_sub, conjTranspose_add,
      conjTranspose_mul, conjTranspose_conjTranspose, hM, hS, complexDiagonal_conjTranspose]
  have hRn : ∀ i j, ‖R j i‖ = ‖R i j‖ := by
    intro i j
    have := congrFun (congrFun hRH j) i
    rw [conjTranspose_apply] at this
    rw [← this, norm_star]
  have hMdec : M = S + complexDiagonal pivot δ + Fp * Fpᴴ - Fm * Fmᴴ + R := by
    simp only [hRdef, complexSlackRemainder]
    abel
  have hrem := remainder_lower R w r hRn hw hr z
  have hFp : 0 ≤ ∑ c, ‖∑ i, star (Fp i c) * z i‖ ^ 2 :=
    Finset.sum_nonneg fun c _ => by positivity
  have hsplit := Finset.sum_sdiff (f := fun j => r j * ‖z j‖ ^ 2) (Finset.subset_univ pivot)
  have hpiv : ∑ j ∈ pivot, (δ j - r j) * ‖z j‖ ^ 2
      = ∑ j ∈ pivot, δ j * ‖z j‖ ^ 2 - ∑ j ∈ pivot, r j * ‖z j‖ ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hval : complexFormValue M z = complexFormValue S z + ∑ j ∈ pivot, δ j * ‖z j‖ ^ 2
      + ∑ c, ‖∑ i, star (Fp i c) * z i‖ ^ 2 - ∑ c, ‖∑ i, star (Fm i c) * z i‖ ^ 2
      + complexFormValue R z := by
    rw [hMdec, formValue_add, formValue_sub, formValue_add, formValue_add, formValue_diagonal,
      formValue_pairMatrix, formValue_pairMatrix]
  have hlhs : complexFormValue (S - complexDiagonal (Finset.univ \ pivot) r) z
      = complexFormValue S z - ∑ j ∈ Finset.univ \ pivot, r j * ‖z j‖ ^ 2 := by
    rw [formValue_sub, formValue_diagonal]
  rw [hval, hlhs]
  linarith

end YangMills.FormCertificate
end

-- ===== CertCell/CertRealRestriction.lean

open Matrix YangMills.FormCertificate.Finite

noncomputable section

namespace YangMills.FormCertificate

private lemma re_real_quadratic {m : Type} [Fintype m] (K : Matrix m m ℂ) (y : m → ℝ) :
    (ofRealVec y ⬝ᵥ (K *ᵥ ofRealVec y)).re = y ⬝ᵥ (K.map Complex.re *ᵥ y) := by
  simp only [dotProduct, mulVec, ofRealVec, Complex.re_sum, Complex.re_ofReal_mul,
    Complex.re_mul_ofReal, Matrix.map_apply]

theorem realRestrictionValue : RealRestrictionValue := by
  intro n m _ _ E M y
  have hstar : star (E *ᵥ ofRealVec y) = ofRealVec y ᵥ* Eᴴ := by
    rw [Matrix.star_mulVec]
    congr 1
    funext k
    simp [ofRealVec]
  unfold complexFormValue quadValue realRestriction
  rw [hstar, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    re_real_quadratic]

theorem realRestrictionAdd : RealRestrictionAdd := by
  intro n m _ E M M'
  ext i j
  simp [realRestriction, Matrix.mul_add, Matrix.add_mul]

private lemma column_pairing {n m q : Type} [Fintype n] [Fintype m] (E : Matrix n m ℂ)
    (F : Matrix n q ℂ) (y : m → ℝ) (c : q) :
    ∑ i, star (F i c) * (E *ᵥ ofRealVec y) i
      = ∑ k, star ((Eᴴ *ᵥ fun i => F i c) k) * (y k : ℂ) := by
  have h1 : ∑ i, star (F i c) * (E *ᵥ ofRealVec y) i
      = (star fun i => F i c) ⬝ᵥ (E *ᵥ ofRealVec y) := rfl
  have h2 : star (Eᴴ *ᵥ fun i => F i c) = (star fun i => F i c) ᵥ* E := by
    rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
  rw [h1, Matrix.dotProduct_mulVec, ← h2]
  rfl

theorem complexColumnSplit : ComplexColumnSplit := by
  intro n m q _ _ E F t y c ht
  rw [column_pairing]
  set g := Eᴴ *ᵥ fun i => F i c
  have hre : (∑ k, star (g k) * (y k : ℂ)).re = ∑ k, (g k).re * y k := by
    simp [Complex.re_sum]
  have him : (∑ k, star (g k) * (y k : ℂ)).im = -∑ k, (g k).im * y k := by
    simp [Complex.im_sum, Finset.sum_neg_distrib]
  have hl : realColumns E t F (Sum.inl c) ⬝ᵥ y = Real.sqrt t * ∑ k, (g k).re * y k := by
    simp only [realColumns, dotProduct, Finset.mul_sum, g]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hr : realColumns E t F (Sum.inr c) ⬝ᵥ y = Real.sqrt t * ∑ k, (g k).im * y k := by
    simp only [realColumns, dotProduct, Finset.mul_sum, g]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hl, hr, Complex.sq_norm, Complex.normSq_apply, hre, him, mul_pow, mul_pow, Real.sq_sqrt ht]
  ring

end YangMills.FormCertificate
end

-- ===== CertCell/CertCoordinateSlack.lean

open Matrix

noncomputable section

namespace YangMills.FormCertificate

private def optionValue {m : Type} [Fintype m] [DecidableEq m] (y : m → ℝ) (o : Option m) : ℝ :=
  ∑ k, if o = some k then y k else 0

private lemma optionValue_sq {m : Type} [Fintype m] [DecidableEq m] (y : m → ℝ) (o : Option m) :
    optionValue y o ^ 2 = ∑ k, if o = some k then y k ^ 2 else 0 := by
  cases o with
  | none => simp [optionValue]
  | some a => simp [optionValue]

private lemma matrix_mulVec_apply {n m : Type} [Fintype m] [DecidableEq m]
    (R : CoordinateRealification n m) (y : m → ℝ) (j : n) :
    (R.matrix *ᵥ ofRealVec y) j
      = ((optionValue y (R.realIndex j) : ℝ) : ℂ)
        + (R.imagSign j : ℂ) * Complex.I * ((optionValue y (R.imagIndex j) : ℝ) : ℂ) := by
  simp only [Matrix.mulVec, dotProduct, CoordinateRealification.matrix, ofRealVec, optionValue,
    Complex.ofReal_sum, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> push_cast <;> ring

private lemma norm_sq_coordinate (a b s : ℝ) (hs : s ^ 2 = 1) :
    ‖(a : ℂ) + (s : ℂ) * Complex.I * (b : ℂ)‖ ^ 2 = a ^ 2 + b ^ 2 := by
  have h : (a : ℂ) + (s : ℂ) * Complex.I * (b : ℂ) = (a : ℂ) + ((s * b : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
  have h' : (s * b) ^ 2 = s ^ 2 * b ^ 2 := by ring
  rw [h', hs, one_mul]

open Classical in
private lemma owned_sum {n m : Type} [Fintype m] [DecidableEq m]
    (R : CoordinateRealification n m) (y : m → ℝ) (j : n)
    (h : ∀ k, R.realIndex j = some k → R.imagIndex j ≠ some k) :
    optionValue y (R.realIndex j) ^ 2 + optionValue y (R.imagIndex j) ^ 2
      = ∑ k, if R.Owns j k then y k ^ 2 else 0 := by
  rw [optionValue_sq, optionValue_sq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h1 : R.realIndex j = some k <;> by_cases h2 : R.imagIndex j = some k
  · exact absurd h2 (h k h1)
  · simp [CoordinateRealification.Owns, h1, h2]
  · simp [CoordinateRealification.Owns, h1, h2]
  · simp [CoordinateRealification.Owns, h1, h2]

theorem coordinateSlack : CoordinateSlack := by
  intro n m _ _ _ R pivot s y hR
  classical
  have hnorm : ∀ j ∈ pivot, s j * ‖(R.matrix *ᵥ ofRealVec y) j‖ ^ 2
      = ∑ k, s j * if R.Owns j k then y k ^ 2 else 0 := by
    intro j hj
    rw [matrix_mulVec_apply, norm_sq_coordinate _ _ _ (hR.sign_sq j hj),
      owned_sum R y j (hR.real_ne_imag j hj), Finset.mul_sum]
  rw [Finset.sum_congr rfl hnorm, Finset.sum_comm, CoordinateRealification.pivotImage,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [CoordinateRealification.slackOn, Finset.sum_mul]
  split_ifs with hk
  · refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  · push Not at hk
    refine Finset.sum_eq_zero fun j hj => ?_
    simp [hk j hj]

end YangMills.FormCertificate
end

-- ===== CertCell/Certificate.lean

namespace YangMills.FormCertificate

theorem signedCertificateTerminal : SignedCertificateTerminal :=
  signedCertificateTerminal_of_parts stateTerminalTest signedTreeLowerBound pivotCountPositive

theorem complexNodeRealBound : ComplexNodeRealBound :=
  complexNodeRealBound_of_parts complexSignedSlackBound realRestrictionValue complexColumnSplit
    coordinateSlack

theorem stateCertificateNonneg : StateCertificateNonneg :=
  stateCertificateNonneg_of_parts signedCertificateTerminal signedSlackBound complexNodeRealBound

end YangMills.FormCertificate

