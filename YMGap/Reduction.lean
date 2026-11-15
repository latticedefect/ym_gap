import YMGap.MassGap
import YMGap.PhaseUniqueness
import YMGap.EnergyGap

/-!
# The terminal, reduced to three named inputs (2026-11-15)

`JointExistenceWithGap` is the submission's target with a mass gap added. This file states three inputs on the
submission's public objects and proves the terminal from them (`jointExistenceWithGap_of_inputs`). Nothing here is
a proof of any of the three.

* `ClusteringInput` (**physics; this is the open problem**). The submission's existence theorem holds for a family
  of lattices whose connected correlations decay exponentially in physical units, uniformly in the lattice spacing
  and in the volume (`WilsonFamily.ClustersUniformly`), and whose phases coincide (`Hierarchy.PhasesAgree`). It
  contains the submission's theorem (`ClusteringInput.toJointExistence`); the two additions are open.
* `TransferInput` (analysis). Uniform clustering of the lattice family passes to the continuum correlations of the
  mixed state. The public field `Hierarchy.Properties.wilson` ties the lattice expectations to those correlations.
* `SpectralInput` (analysis). Exponential clustering in Euclidean time of the selected phase gives the mass gap of
  its reconstructed Wightman theory. This is the Osterwalder–Schrader step from decay of Schwinger functions to the
  spectrum.

The analysis inputs are standard arguments and are not carried out here. The spectral input is split further
(`spectralInput_of_parts`): its Paley–Wiener step is proved (`YM.Paley.supports_above` in `GapSupport.lean`, from the
submission's own `YM.Paley.supports`, and `WightmanTheory.energy_gap_of_timeDecay_dense` in `EnergyGap.lean`), and it
follows from two smaller inputs.

* `ReconstructionInput` (analysis). Clustering of the selected phase gives, on a dense set of vectors, decay in
  Euclidean time of the matrix elements of the time translations. Not proved. `YMGap/EuclideanGap.lean` records
  why the public fields do not reach it directly, and replaces it on the route to the terminal by the sharper
  `EuclideanInput` (the theory has Euclidean vectors), from which the spectral input is proved.
* `LorentzInput`. For a Wightman theory with the public axioms, the energy gap `σ(H) ⊂ {0} ∪ [Δ, ∞)` gives the
  mass-shell form `HasMassGap Δ`. **Proved** in `YMGap/LorentzGap.lean` (`lorentzInput_holds`), by Lorentz
  covariance of the energy–momentum measure; it is no longer an input.

The definitions of clustering are written in this file and have not been checked against a proof of the
reconstruction or the transfer input; an error in them would show as one of those being false.

## What is here

* `WilsonFamily.Shaped`, `WilsonFamily.ClustersUniformly`: a cluster of lattice sites of a given physical shape;
  uniform exponential clustering of the lattice family.
* `Hierarchy.Shaped`, `Hierarchy.TimeClustersAt`: the same for the continuum correlations of a state.
* `Hierarchy.PhasesAgree`, `Hierarchy.phasesAgree_of_squaring` (from `PhaseUniqueness.lean`).
* `Hierarchy.TimeClustersAt.mono`, `Hierarchy.TimeClustersAt.of_phasesAgree`.
* `SpectralInput`, `TransferInput`, `ClusteringInput`.
* `jointExistenceWithGap_of_inputs`: **the terminal from the three inputs.**
* `ReconstructionInput`, `LorentzInput`, `spectralInput_of_parts`, `jointExistenceWithGap_of_four_inputs`: the
  spectral input from its two parts, and the terminal from clustering, transfer, reconstruction and Lorentz.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills

open Filter
open scoped Topology

variable {g : GaugeGroup}

/-! ## Clustering of the lattice family -/

namespace WilsonFamily

variable (C : WilsonFamily g)

/-- A cluster of lattice sites of physical shape `(M, η)` about the site `o`: every site within physical distance
`M` of `o`, and distinct sites at physical distance at least `η`. Distances are on the torus. -/
def Shaped (N p : ℕ) {n : ℕ} (M η : ℝ) (o : Site (C.period p * C.denominator N))
    (x : Fin n → Site (C.period p * C.denominator N)) : Prop :=
  (∀ i, ‖C.place N p (x i - o)‖ ≤ M) ∧ ∀ i j, i ≠ j → η ≤ ‖C.place N p (x i - x j)‖

/-- **Uniform exponential clustering of the lattice family, in physical units.** For two nonempty groups of
insertions of given physical shapes, the connected lattice expectation is at most `K · exp(−Δ · d)`, where `d` is
the physical distance between the centres of the groups. `K` depends on the insertions and the shapes, not on the
lattice spacing or the volume. The bound is required for all large volumes and, in each, all fine lattices. -/
def ClustersUniformly (Δ : ℝ) : Prop :=
  ∀ (n m : ℕ), 0 < n → 0 < m → ∀ (v : Fin n → C.Token) (w : Fin m → C.Token) (M η : ℝ), 0 ≤ M → 0 < η →
    ∃ K : ℝ, ∀ᶠ p : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      ∀ (x : Fin n → Site (C.period p * C.denominator N))
        (y : Fin m → Site (C.period p * C.denominator N)) (o : Site (C.period p * C.denominator N)),
        C.Shaped N p M η 0 x → C.Shaped N p M η o y → 2 * M + η ≤ ‖C.place N p o‖ →
        ‖C.finiteMoment N p (Fin.append v w) (Fin.append x y)
            - C.finiteMoment N p v x * C.finiteMoment N p w y‖
          ≤ K * Real.exp (-Δ * ‖C.place N p o‖)

end WilsonFamily

/-! ## Clustering of the continuum correlations -/

namespace Hierarchy

variable {C : WilsonFamily g} (T : Hierarchy C)

/-- The displacement by `t` in Euclidean time. -/
def timeShift (t : ℝ) : Spacetime := EuclideanSpace.single timeAxis t

/-- A cluster of points of shape `(M, η)`: every point within `M` of the origin, distinct points at distance at
least `η`. -/
def Shaped {n : ℕ} (M η : ℝ) (x : Fin n → Spacetime) : Prop :=
  (∀ i, ‖x i‖ ≤ M) ∧ ∀ i j, i ≠ j → η ≤ ‖x i - x j‖

/-- **Exponential clustering in Euclidean time, for the correlations of the state `s`.** For two nonempty groups of
insertions of given shapes, the second moved by `t` in time, the connected correlation is at most
`K · exp(−Δ · t)`, with `K` independent of `t` and of the positions within the shapes. -/
def TimeClustersAt (s : Option T.Character) (Δ : ℝ) : Prop :=
  ∀ (n m : ℕ), 0 < n → 0 < m → ∀ (a : Fin n → T.Tag) (b : Fin m → T.Tag) (M η : ℝ), 0 ≤ M → 0 < η →
    ∃ K : ℝ, ∀ (x : Fin n → Spacetime) (y : Fin m → Spacetime) (t : ℝ),
      Shaped M η x → Shaped M η y → 2 * M + η ≤ t →
      (WithLp.toLp 2 x : Points n) ∈ WilsonFamily.separated n →
      (WithLp.toLp 2 (fun j => y j + timeShift t) : Points m) ∈ WilsonFamily.separated m →
      (WithLp.toLp 2 (Fin.append x fun j => y j + timeShift t) : Points (n + m))
        ∈ WilsonFamily.separated (n + m) →
      ‖T.correlation s (Fin.append a b) (WithLp.toLp 2 (Fin.append x fun j => y j + timeShift t))
          - T.correlation s a (WithLp.toLp 2 x)
            * T.correlation s b (WithLp.toLp 2 fun j => y j + timeShift t)‖
        ≤ K * Real.exp (-Δ * t)

/-- **The phases coincide**: every phase has the correlations of the mixed state, at separated points. -/
def PhasesAgree : Prop :=
  ∀ (ξ : T.Character) {n : ℕ} (a : Fin n → T.Tag) (x : Points n), x ∈ WilsonFamily.separated n →
    T.correlation (some ξ) a x = T.correlation none a x

variable {T}

/-- From `PhaseUniqueness.lean`: if every word has a squaring sequence along which the mixed state clusters, the
phases coincide. -/
theorem phasesAgree_of_squaring (R : T.Reconstructed)
    (h : ∀ {n : ℕ} (a : Fin n → T.Tag) (x : Points n), x ∈ WilsonFamily.separated n →
      ∃ sq : T.SquaringSequence a x, sq.MixedClusters) : T.PhasesAgree := by
  intro ξ n a x hx
  obtain ⟨sq, hsq⟩ := h a x hx
  exact phase_eq_mixed R hx sq hsq ξ

/-- Clustering at rate `Δ` is clustering at every smaller rate. -/
theorem TimeClustersAt.mono {s : Option T.Character} {Δ Δ' : ℝ} (h : T.TimeClustersAt s Δ)
    (hle : Δ' ≤ Δ) : T.TimeClustersAt s Δ' := by
  intro n m hn hm a b M η hM hη
  obtain ⟨K, hK⟩ := h n m hn hm a b M η hM hη
  refine ⟨max K 0, fun x y t hx hy ht sx sy sxy => ?_⟩
  have ht0 : 0 ≤ t := by linarith
  have hexp : Real.exp (-Δ * t) ≤ Real.exp (-Δ' * t) :=
    Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hle ht0])
  calc ‖T.correlation s (Fin.append a b) (WithLp.toLp 2 (Fin.append x fun j => y j + timeShift t))
          - T.correlation s a (WithLp.toLp 2 x)
            * T.correlation s b (WithLp.toLp 2 fun j => y j + timeShift t)‖
      ≤ K * Real.exp (-Δ * t) := hK x y t hx hy ht sx sy sxy
    _ ≤ max K 0 * Real.exp (-Δ * t) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    _ ≤ max K 0 * Real.exp (-Δ' * t) := mul_le_mul_of_nonneg_left hexp (le_max_right _ _)

/-- If the phases coincide, clustering of the mixed state is clustering of every phase. -/
theorem TimeClustersAt.of_phasesAgree {Δ : ℝ} (h : T.TimeClustersAt none Δ) (hph : T.PhasesAgree)
    (ξ : T.Character) : T.TimeClustersAt (some ξ) Δ := by
  intro n m hn hm a b M η hM hη
  obtain ⟨K, hK⟩ := h n m hn hm a b M η hM hη
  refine ⟨K, fun x y t hx hy ht sx sy sxy => ?_⟩
  rw [hph ξ (Fin.append a b) _ sxy, hph ξ a _ sx, hph ξ b _ sy]
  exact hK x y t hx hy ht sx sy sxy

end Hierarchy

/-! ## The three inputs -/

/-- **The spectral input (analysis).** For a hierarchy with the submission's properties, exponential clustering in
Euclidean time of the selected phase at rate `Δ` gives the mass gap `Δ` of its reconstructed Wightman theory. -/
def SpectralInput : Prop :=
  ∀ (g : GaugeGroup) (C : WilsonFamily g) (T : Hierarchy C) (order : ℕ → ℕ), T.Properties order →
    ∀ Δ : ℝ, 0 < Δ → T.TimeClustersAt (some T.selected) Δ → T.theory.HasMassGap Δ

/-- **The transfer input (analysis).** For a hierarchy with the submission's properties, uniform exponential
clustering of the lattice family at rate `Δ` gives exponential clustering in Euclidean time of the mixed state. -/
def TransferInput : Prop :=
  ∀ (g : GaugeGroup) (C : WilsonFamily g) (T : Hierarchy C) (order : ℕ → ℕ), T.Properties order →
    ∀ Δ : ℝ, 0 < Δ → C.ClustersUniformly Δ → T.TimeClustersAt none Δ

/-- **The clustering input (physics; open).** The submission's existence theorem, for a family of lattices that
clusters uniformly in physical units at some rate `Δ > 0` and whose hierarchies have coinciding phases. -/
def ClusteringInput : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∃ C : WilsonFamily g, WilsonRegularity C ∧
    ∃ Δ : ℝ, 0 < Δ ∧ C.ClustersUniformly Δ ∧
      ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧
        ∃ T : Hierarchy C, T.Properties (p ∘ q) ∧ T.PhasesAgree

/-- The clustering input contains the target the submission proves. -/
theorem ClusteringInput.toJointExistence (h : ClusteringInput) : JointExistence := by
  intro g hg
  obtain ⟨C, hreg, _, _, _, horders⟩ := h g hg
  refine ⟨C, hreg, fun p hp => ?_⟩
  obtain ⟨q, hq, T, hT, _⟩ := horders p hp
  exact ⟨q, hq, T, hT⟩

/-- **The terminal from the three inputs.** -/
theorem jointExistenceWithGap_of_inputs (hS : SpectralInput) (hL : TransferInput)
    (hP : ClusteringInput) : JointExistenceWithGap := by
  intro g hg
  obtain ⟨C, hreg, Δ, hΔ, hcl, horders⟩ := hP g hg
  refine ⟨C, hreg, fun p hp => ?_⟩
  obtain ⟨q, hq, T, hT, hph⟩ := horders p hp
  have hmixed : T.TimeClustersAt none Δ := hL g C T (p ∘ q) hT Δ hΔ hcl
  have hselected : T.TimeClustersAt (some T.selected) Δ := hmixed.of_phasesAgree hph T.selected
  exact ⟨q, hq, T, hT, Δ, hS g C T (p ∘ q) hT Δ hΔ hselected⟩

/-! ## The spectral input in two parts -/

/-- **The reconstruction input (analysis).** For a hierarchy with the submission's properties, exponential clustering
of the selected phase at rate `Δ` gives a dense set of vectors of the reconstructed Hilbert space on which, after
removing the zero-momentum part, the time translations decay in Euclidean time at rate `Δ`. -/
def ReconstructionInput : Prop :=
  ∀ (g : GaugeGroup) (C : WilsonFamily g) (T : Hierarchy C) (order : ℕ → ℕ), T.Properties order →
    ∀ Δ : ℝ, 0 < Δ → T.TimeClustersAt (some T.selected) Δ →
      ∃ D : Set T.H.carrier, Dense D ∧
        ∀ ψ ∈ D, T.theory.TimeDecay (T.theory.energyMomentum.projection ({0}ᶜ) ψ) Δ

/-- **The Lorentz statement.** For a Wightman theory with the public axioms, if the energy–momentum projection of
`{p ≠ 0, time p < Δ}` is zero then the theory has mass gap `Δ`. Proved in `YMGap/LorentzGap.lean`
(`lorentzInput_holds`). -/
def LorentzInput : Prop :=
  ∀ (H : HilbertSpace) (Labels : FieldLabels) (theory : WightmanTheory H Labels), theory.Axioms →
    ∀ Δ : ℝ, 0 < Δ → theory.energyMomentum.projection (energyBelow Δ) = 0 → theory.HasMassGap Δ

/-- **The spectral input from its two parts.** The step between them, from decay on a dense set to the energy gap,
is `WightmanTheory.energy_gap_of_timeDecay_dense`. -/
theorem spectralInput_of_parts (hR : ReconstructionInput) (hLz : LorentzInput) : SpectralInput := by
  intro g C T order hT Δ hΔ hcl
  obtain ⟨D, hD, hdec⟩ := hR g C T order hT Δ hΔ hcl
  exact hLz T.H T.labels T.theory hT.reconstruction.axioms Δ hΔ
    (T.theory.energy_gap_of_timeDecay_dense hT.reconstruction.axioms.w0 D hD hdec)

/-- **The terminal from four inputs**: clustering, transfer, reconstruction and Lorentz. -/
theorem jointExistenceWithGap_of_four_inputs (hR : ReconstructionInput) (hLz : LorentzInput)
    (hL : TransferInput) (hP : ClusteringInput) : JointExistenceWithGap :=
  jointExistenceWithGap_of_inputs (spectralInput_of_parts hR hLz) hL hP

end YangMills
