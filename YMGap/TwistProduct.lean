import YMGap.TwistKept
import YMGap.TwoComponent

/-!
# The twist kept at `SO(3) × ℤ/2`: the twisted torus factors (2026-11-19)

## Where this comes from

Tom, 2026-11-19, after `TwistKept` (with the twist kept, the `ℤ/2` field's doubling defect loses `TwoComponent`'s
constant): asked "Build the `SO(3) × ℤ/2` twisted product next?", "Yes, build it".

`TwoComponent.partition_eq₂` factors the plain torus of `SO(3) × ℤ/2`. The twist-kept start needs the twisted torus:
their `FluxSectors.twistZ τ β`, the torus of any gauge group with a twist `τ f` multiplying the holonomy of every face.
The central element of `SO(3) × ℤ/2` is `diag(1₃, −1₄)` (`Phi (1, negEl)`); twisting by it touches the `ℤ/2` factor
only.

## What is here

* **`twEnergy_sig`**, **`twistZ_eq`**: for `ℤ/2` (`Z2G`), the twist `sig ∘ c` by a plaquette field `c` gives
  `twistZ = 2^{−4V} ∑_s e^{−2β |c + d1 s|}`; **`twistZ_coc`**: with `c = coc h` it is `2^{−4V} Zt m (e^{−2β}) h`
  (`TwistKept.Zt`, the torus with the flux `h`).
* `twist₂ τ p = Phi (1, τ p)`: the twist of `SO(3) × ℤ/2` by the central element where `τ` is `−1`.
  **`twEnergy_Psi`**, **`twistZ_eq₂`**: `twistZ (twist₂ τ) β = partition SO β · twistZ τ (4β/7)`, the twisted form of
  `partition_eq₂` (same Haar product, `measurePreserving_Psi`).
* **`ZK₂`**, the electric-flux-zero sector of `SO(3) × ℤ/2`: the average over the eight twists by `diag(1₃, −1₄)` in
  the planes through the time axis. **`ZK₂_eq`**: `ZK₂ m β = partition SO m β · 2^{−4V} · ZK m (e^{−8β/7})`.
* **`twistKeptDefect₂_eq`**: its doubling defect is the doubling defect of `SO(3) ⊕ 1₄` plus the twist-kept defect of
  the `ℤ/2` field at `y = e^{−8β/7}` (the factor `2^{−4V}` cancels).
* **`twistKeptDefect₂_le`**, **`twistKeptDefect₂_ge`**: with `TwistKept.twistKept_defect_le`/`_ge`,
  `D_{SO} + dDual + log Peven(m) − log(1 + 7Gs(2m)/Peven(2m))/16 ≤ D₂ᵗʷ ≤ D_{SO} + dDual + log(1 + 7Gs(m)/Peven(m))
  − log Peven(2m)/16`, `dDual` the dual `ℤ/2` defect at `r = (1 − y)/(1 + y)`.

## What it means

At `SO(3) × ℤ/2`, the start asked with the twist kept is the start of `SO(3) ⊕ 1₄` plus the start of the dual `ℤ/2`
field at strong coupling, up to Peierls terms that fall like `n⁴ (C y)^{n²}` (`TwistKept.twistKept_defect_le_decay`).
`TwoComponent`'s constant `(29/16) log 2` belongs to the plain torus (the sum over the electric-flux sectors) and is not
in this sector. So the two-component group is no counterexample to the twist-kept start: there it asks what the
connected group `SO(3) ⊕ 1₄` asks, and the dual `ℤ/2` start.

## Not here

* The dual `ℤ/2` start at strong coupling (no cluster expansion for this field here).
* A door from a twist-kept start to the terminal: the doors of line A use the plain torus.
* The co-torus twist placed at `x_q = 0`; `FluxSectors.sheetTwist` places its sheet at `x_a = −1`. For a twist of
  order two the orientation does not matter; the two placements are translates, not identified here.
-/

set_option autoImplicit false

noncomputable section

namespace YangMills.TwistProduct

open YM YM.Lattice YM.Wilson MeasureTheory Finset Matrix YangMills.Z2Torus YangMills.Z2Poisson YangMills.Z2Gauge
  YangMills.Centreless YangMills.TwoComponent YangMills.TwistKept YangMills.FluxSectors

/-! ## The twisted `ℤ/2` torus -/

lemma twEnergy_sig (m : Side) (c : Face (Per m) → ZMod 2) (s : Edge (Site m) → ZMod 2) :
    twEnergy (G := Z2G) (n := m) (sig ∘ c) (sig ∘ s) = 2 * wt (c + d1 m *ᵥ s) := by
  simp only [twEnergy, Function.comp, faceValue_sig, ← sig_add, price_sig]
  rw [sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul, mul_comm]
  rfl

/-- **Their twisted torus of `ℤ/2` is the explicit twisted sum.** -/
theorem twistZ_eq (m : Side) (β : ℝ) (c : Face (Per m) → ZMod 2) :
    twistZ (G := Z2G) (n := m) (sig ∘ c) β
      = (1 / 2) ^ (4 * m.val ^ 4) * ∑ s : Edge (Site m) → ZMod 2, Real.exp (-2 * β) ^ wt (c + d1 m *ᵥ s) := by
  unfold twistZ
  rw [integral_fintype (Integrable.of_finite)]
  have hpt : ∀ U : Config Z2G m, (prior Z2G m).real {U} = (1 / 2) ^ (4 * m.val ^ 4) := by
    intro U
    rw [Measure.real, prior, ← Set.univ_pi_singleton, Measure.pi_pi]
    simp only [probHaar_single, prod_const, card_univ, card_edge]
    rw [ENNReal.toReal_pow]
    norm_num
  simp only [hpt, smul_eq_mul, ← mul_sum]
  congr 1
  have hb : Function.Bijective fun s : Edge (Site m) → ZMod 2 => sig ∘ s :=
    ⟨fun s t h => funext fun l => sig_bijective.1 (congrFun h l),
      fun U => ⟨fun l => Classical.choose (sig_bijective.2 (U l)),
        funext fun l => Classical.choose_spec (sig_bijective.2 (U l))⟩⟩
  refine (Fintype.sum_equiv (Equiv.ofBijective _ hb) _ _ fun s => ?_).symm
  simp only [Equiv.ofBijective_apply]
  rw [twEnergy_sig, ← Real.exp_nat_mul]
  congr 1
  ring

/-- **With the flux `h` on the co-tori, it is `TwistKept.Zt`.** -/
theorem twistZ_coc (m : Side) (β : ℝ) (h : PlaqAxes → ZMod 2) :
    twistZ (G := Z2G) (n := m) (sig ∘ coc m h) β = (1 / 2) ^ (4 * m.val ^ 4) * Zt m (Real.exp (-2 * β)) h := by
  rw [twistZ_eq]; rfl

/-! ## The twisted torus of `SO(3) × ℤ/2` -/

/-- The twist of `SO(3) × ℤ/2` by its central element `diag(1₃, −1₄)` where `τ` is `−1`. -/
def twist₂ {m : Side} (τ : Face (Per m) → Z2G.El) : Face (Per m) → G₂.El := fun p => Phi (1, τ p)

lemma twEnergy_Psi (m : Side) (τ : Face (Per m) → Z2G.El) (U : Config SO m) (V : Config Z2G m) :
    twEnergy (G := G₂) (n := m) (twist₂ τ) (Psi m (U, V)) = energy U + 4 / 7 * twEnergy τ V := by
  rw [show Psi m (U, V) = fun e => Phi (U e, V e) from rfl]
  simp only [twEnergy, energy, twist₂]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [faceValue_hom Phi (fun e => (U e, V e)) p, faceValue_pair, ← map_mul, Prod.mk_mul_mk, one_mul, price_Phi]

lemma twistZ_cont (G : Gauge) (m : Side) (τ : Face (Per m) → G.El) (β : ℝ) :
    Continuous fun U : Config G m => Real.exp (-β * twEnergy τ U) := by
  unfold twEnergy faceValue; fun_prop

/-- **The twisted torus of `SO(3) × ℤ/2` factors**: the twist touches the `ℤ/2` factor only. -/
theorem twistZ_eq₂ (m : Side) (τ : Face (Per m) → Z2G.El) (β : ℝ) :
    twistZ (G := G₂) (n := m) (twist₂ τ) β = partition SO m β * twistZ (G := Z2G) (n := m) τ (4 / 7 * β) := by
  have hΨ := measurePreserving_Psi m
  unfold twistZ partition
  rw [← hΨ.map_eq, integral_map hΨ.measurable.aemeasurable (twistZ_cont G₂ m _ β).aestronglyMeasurable]
  have e : ∀ x : Config SO m × Config Z2G m, Real.exp (-β * twEnergy (twist₂ τ) (Psi m x))
      = bare β x.1 * Real.exp (-(4 / 7 * β) * twEnergy τ x.2) := by
    intro x
    rw [twEnergy_Psi, bare, ← Real.exp_add]
    congr 1; ring
  simp only [e]
  exact integral_prod_mul (fun U => bare β U) (fun V => Real.exp (-(4 / 7 * β) * twEnergy τ V))

/-! ## The electric-flux-zero sector of `SO(3) × ℤ/2` -/

/-- **The electric-flux-zero sector of `SO(3) × ℤ/2`**: the average of its torus over the eight twists by
`diag(1₃, −1₄)` in the planes through the time axis. -/
def ZK₂ (m : Side) (β : ℝ) : ℝ :=
  (1 / 8) * ∑ k : Fin 3 → ZMod 2, twistZ (G := G₂) (n := m) (twist₂ (sig ∘ coc m (tsTwist k))) β

theorem ZK₂_eq (m : Side) (β : ℝ) :
    ZK₂ m β = partition SO m β * ((1 / 2) ^ (4 * m.val ^ 4) * ZK m (Real.exp (-2 * (4 / 7 * β)))) := by
  unfold ZK₂ ZK
  simp only [twistZ_eq₂, twistZ_coc, ← mul_sum]
  ring

/-- The doubling defect of the electric-flux-zero sector of `SO(3) × ℤ/2`. -/
def twistKeptDefect₂ (m : Side) (β : ℝ) : ℝ := Real.log (ZK₂ m β) - Real.log (ZK₂ (2 * m) β) / 16

/-- **The twist-kept defect of `SO(3) × ℤ/2` splits**: the doubling defect of `SO(3) ⊕ 1₄` plus the twist-kept
defect of the `ℤ/2` field at `y = e^{−8β/7}`. -/
theorem twistKeptDefect₂_eq (m : Side) (β : ℝ) :
    twistKeptDefect₂ m β = StiffnessDoor.doublingDefect gaugeSO m β
      + (Real.log (ZK m (Real.exp (-2 * (4 / 7 * β)))) - Real.log (ZK (2 * m) (Real.exp (-2 * (4 / 7 * β)))) / 16) := by
  set y := Real.exp (-2 * (4 / 7 * β)) with hy
  have hy0 : 0 < y := Real.exp_pos _
  have hS1 : 0 < partition SO m β := partition_pos (G := SO) (n := m) β
  have hS2 : 0 < partition SO (2 * m) β := partition_pos (G := SO) (n := 2 * m) β
  have hK1 := ZK_pos m hy0
  have hK2 := ZK_pos (2 * m) hy0
  have hV2 : (2 * m : Side).val ^ 4 = 16 * m.val ^ 4 := by simp [PNat.mul_coe]; ring
  unfold twistKeptDefect₂ StiffnessDoor.doublingDefect
  rw [ZK₂_eq, ZK₂_eq, hV2]
  rw [Real.log_mul hS1.ne' (by positivity), Real.log_mul (by positivity) hK1.ne',
    Real.log_mul hS2.ne' (by positivity), Real.log_mul (by positivity) hK2.ne', Real.log_pow, Real.log_pow]
  show _ = Real.log (partition SO m β) - Real.log (partition SO (2 * m) β) / 16 + _
  push_cast
  ring

/-- **From above**: `SO(3) ⊕ 1₄`'s defect plus the dual `ℤ/2` defect plus Peierls terms; no constant. -/
theorem twistKeptDefect₂_le (m : Side) {β : ℝ} (hβ : 0 < β) :
    twistKeptDefect₂ m β ≤ StiffnessDoor.doublingDefect gaugeSO m β
      + ((Real.log (Zs m ((1 - Real.exp (-2 * (4 / 7 * β))) / (1 + Real.exp (-2 * (4 / 7 * β)))))
          - Real.log (Zs (2 * m) ((1 - Real.exp (-2 * (4 / 7 * β))) / (1 + Real.exp (-2 * (4 / 7 * β))))) / 16)
        + Real.log (1 + 7 * (Gs m (Real.exp (-2 * (4 / 7 * β))) / Peven m (Real.exp (-2 * (4 / 7 * β)))))
        - Real.log (Peven (2 * m) (Real.exp (-2 * (4 / 7 * β)))) / 16) := by
  have hy0 : 0 < Real.exp (-2 * (4 / 7 * β)) := Real.exp_pos _
  have hy1 : Real.exp (-2 * (4 / 7 * β)) < 1 := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by nlinarith)
  rw [twistKeptDefect₂_eq]
  linarith [twistKept_defect_le m hy0 hy1]

/-- **From below**: `SO(3) ⊕ 1₄`'s defect plus the dual `ℤ/2` defect minus Peierls terms. -/
theorem twistKeptDefect₂_ge (m : Side) {β : ℝ} (hβ : 0 < β) :
    StiffnessDoor.doublingDefect gaugeSO m β
      + ((Real.log (Zs m ((1 - Real.exp (-2 * (4 / 7 * β))) / (1 + Real.exp (-2 * (4 / 7 * β)))))
          - Real.log (Zs (2 * m) ((1 - Real.exp (-2 * (4 / 7 * β))) / (1 + Real.exp (-2 * (4 / 7 * β))))) / 16)
        + Real.log (Peven m (Real.exp (-2 * (4 / 7 * β))))
        - Real.log (1 + 7 * (Gs (2 * m) (Real.exp (-2 * (4 / 7 * β)))
            / Peven (2 * m) (Real.exp (-2 * (4 / 7 * β))))) / 16)
      ≤ twistKeptDefect₂ m β := by
  have hy0 : 0 < Real.exp (-2 * (4 / 7 * β)) := Real.exp_pos _
  have hy1 : Real.exp (-2 * (4 / 7 * β)) < 1 := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by nlinarith)
  rw [twistKeptDefect₂_eq]
  linarith [twistKept_defect_ge m hy0 hy1]

end YangMills.TwistProduct
