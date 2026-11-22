import YM.RG.History
import YMGap.CellCode

/-! Their renormalisation group keeps the cell's code at every level (scratch, 2026-11-21).

Tom: "we know the invariants if e8 and its folds hold up"; "Prove it". -/

namespace YangMills.LevelCode

open YM YM.Lattice YangMills.CellCode

/-- On the doubling cell (`ZMod 2` coordinates) their signed action is a pure permutation of the axes: `−x = x`. -/
theorem act_two (s : Signed) (x : Four (ZMod 2)) : s.act x = fun i => x (s.perm.symm i) := by
  funext i
  unfold Signed.act
  split_ifs
  · exact ZMod.neg_eq_self_mod_two _
  · rfl

/-- So their `affine s b` on the cell is `x ↦ (x ∘ σ⁻¹) + b`, an affine map of `𝔽₂⁴`. -/
theorem affine_two (s : Signed) (b x : Four (ZMod 2)) :
    affine s b x = (fun i => x (s.perm.symm i)) + b := by
  unfold affine
  rw [act_two]

/-- **Every lattice symmetry of theirs maps the cell's code into itself**: if `f` is plaquette-even on the cell `2⁴`
(the first-order Reed–Muller code, the Hamming code on three of its axes, `CellCode.hamming_eq_cell`), so is
`f ∘ affine s b`, for every signed permutation `s` and every translation `b`. -/
theorem plaqEven_affine (s : Signed) (b : Four (ZMod 2)) (f : Four (ZMod 2) → ZMod 2) (hf : PlaqEven f) :
    PlaqEven (fun x => f (affine s b x)) := by
  rw [plaqEven_iff_affine] at hf ⊢
  obtain ⟨c, ℓ, hcl⟩ := hf
  refine ⟨c + ∑ i, ℓ i * b i, fun j => ℓ (s.perm j), fun x => ?_⟩
  show f (affine s b x) = c + ∑ i, ℓ i * b i + ∑ i, ℓ (s.perm i) * x i
  rw [affine_two, hcl]
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  have hre : ∑ i, ℓ i * x (s.perm.symm i) = ∑ j, ℓ (s.perm j) * x j :=
    (Equiv.sum_comp s.perm (fun i => ℓ i * x (s.perm.symm i))).symm.trans (by simp)
  rw [hre]
  ring

/-- **At every level of every selected history their activities are carried by every lattice symmetry**:
`History.Selected.represents` gives `Conv`, its `good` field is `Lawful`, whose `labels` are `Valid`, whose `moves`
field is this. -/
theorem level_moves {G : Gauge} {A : YM.RG.History G} (h : A.Selected) (N p m : ℕ) (hm : m ≤ N) :
    ∀ s b, Nonempty ((A.rep N p m).activities.Moves s b) :=
  (h.represents N p m hm).good.labels.moves

/-- **Their renormalisation group keeps the cell's code at every level**: at every level `m ≤ N` of every selected
history, every signed permutation `s` and translation `b` carries the level's activities (`level_moves`), and on the
doubling cell the same `affine s b` maps the code into itself (`plaqEven_affine`). -/
theorem code_kept_every_level {G : Gauge} {A : YM.RG.History G} (h : A.Selected) (N p m : ℕ) (hm : m ≤ N) :
    (∀ s b, Nonempty ((A.rep N p m).activities.Moves s b)) ∧
      ∀ (s : Signed) (b : Four (ZMod 2)) (f : Four (ZMod 2) → ZMod 2), PlaqEven f →
        PlaqEven (fun x => f (affine s b x)) :=
  ⟨level_moves h N p m hm, plaqEven_affine⟩

end YangMills.LevelCode

#print axioms YangMills.LevelCode.code_kept_every_level
