import YMGap.SheetPurity
import YMGap.EvenOddTrace

/-!
# `ω ≤ 0` is the twisted kernel contracting the areas of two copies at least as much (2026-11-18)

Tom, 2026-11-18: "are you sure dilation, thermo ghost.. you haven't really searched"; to "Write the equivalence
(ω ≤ 0 ⟺ the twisted kernel contracts two-copy areas more) into Lean?": "Yes, write it".

## The frame

`EvenOddTrace`: two copies of a system along a period `n`, with the swap of the copies, have the trace `Z(n)²`
without the swap and `Z(2n)` with it (two sheets of period `n` joined crosswise are one sheet of period `2n`). On the
swap-even part the trace is `E = (Z(n)² + Z(2n))/2`, on the swap-odd part `O = (Z(n)² − Z(2n))/2`, and
`O/E = tanh(p/2)` with `p = 2 log Z(n) − log Z(2n)` the defect of doubling (`odd_div_even`). The odd part has no
vacuum pair: for a spectrum it is `½ Σ_{i≠j} λ_iⁿ λ_jⁿ` (`oddTr_eq`), the trace on the antisymmetric tensors, whose
norms are the areas of `KreinPencil` (`gramDet`, `contractsAt_iff_area`). So `O/E` is how much of two copies is
carried by areas.

Along the twist's sheet (`SheetKernel`: the torus is the trace of `T` along a sheet direction `j`, the twisted torus
that of `T_k`) the sheet's defect of one twist is `ω_k = W_k − W` (`SheetPurity.twistDefect_nonpos`), `W` the defect
of doubling the sheet. So **`ω_k ≤ 0` exactly when the two copies of the twisted kernel carry a smaller fraction on
their areas than the two copies of the untwisted one** (`twistDefect_two_nonpos_iff`). That is the thesis's item
(x) of Chapter 5 §5.5.5, "no twisted sector softens before the untwisted one" (there Deligne's bound on the Hecke
eigenvalues), stated for the transfer kernel along the sheet; rh-lean's Hawking–Page intake has it in its letter model
(`polyakovMass_twisted`, `z_twisted_lt_one`).

## What is here

* `evenPair`, `oddPair`: the two copies' even and odd traces from `Z(n)` and `Z(2n)`; `evenPair_spectrum`,
  `oddPair_spectrum`: for a finite spectrum they are `EvenOddTrace.evenTr`, `oddTr`.
* **`oddPair_div_evenPair`**: `O/E = (u − 1)/(u + 1)`, `u = Z(n)²/Z(2n) = e^p`; **`defect_le_iff_area_le`**: for any
  two pairs of positive traces, the defect of doubling of the one is at most that of the other exactly when its
  fraction on the areas is.
* **`twistDefect_two_nonpos_iff`**: for the twist `z^k` and two tori `x`, `x'` (in use `x'` is `x` with the sheet's
  direction doubled), `ω_k ≤ 0` ⟺ `O_k/E_k ≤ O/E`, the fractions on the areas of two copies of the twisted and of
  the untwisted torus.
* `twistDefect_nonpos_iff_purity`: for any `b`, `ω_k ≤ 0` ⟺ `Z(x′)/Z(x)^b ≤ Z_k(x′)/Z_k(x)^b`: the twisted torus is
  at least as pure under the cyclic shift of `b` copies (`Z(bn)` is the trace of `b` copies with the cyclic shift
  inserted).
* `wb_two_le_iff_area`: for finite spectra, `wb S′ 2 n ≤ wb S 2 n` ⟺ `oddTr S′ n / evenTr S′ n ≤ oddTr S n / evenTr S n`.

## What it does not do

It proves no side of the equivalence for the Wilson kernels. On the exact `ℤ₂` tori the right side holds sector by
sector in both phases (`scratch_vortex_letter/sheet_sectors.out`: relative to its own vacuum, every nonzero twisted
sector sits lower) and fails at sheet length `1` and past the transition (`sheet_spectra.out`). Its analogue in the
thesis is Deligne's theorem; for the Wilson transfer kernels no such theorem is here.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace YangMills.SheetArea

open YangMills.TraceConcentration YangMills.EvenOddTrace YangMills.BoxWinding

/-! ## Two copies from two traces -/

/-- The trace on the swap-even part of two copies, from `Z(n)` and `Z(2n)`. -/
def evenPair (Z1 Z2 : ℝ) : ℝ := (Z1 ^ 2 + Z2) / 2

/-- The trace on the swap-odd part of two copies (the areas), from `Z(n)` and `Z(2n)`. -/
def oddPair (Z1 Z2 : ℝ) : ℝ := (Z1 ^ 2 - Z2) / 2

lemma evenPair_spectrum {ι : Type*} [Fintype ι] (S : Spectrum ι) (n : ℕ) :
    evenPair (S.Z n) (S.Z (2 * n)) = evenTr S n := rfl

lemma oddPair_spectrum {ι : Type*} [Fintype ι] (S : Spectrum ι) (n : ℕ) :
    oddPair (S.Z n) (S.Z (2 * n)) = oddTr S n := rfl

/-- **The fraction on the areas through the defect of doubling**: `O/E = (u − 1)/(u + 1)`, `u = Z(n)²/Z(2n)`. -/
lemma oddPair_div_evenPair {Z1 Z2 : ℝ} (h2 : 0 < Z2) :
    oddPair Z1 Z2 / evenPair Z1 Z2 = (Z1 ^ 2 / Z2 - 1) / (Z1 ^ 2 / Z2 + 1) := by
  unfold oddPair evenPair
  have hE : (Z1 ^ 2 + Z2) / 2 ≠ 0 := by positivity
  field_simp

lemma ratio_le_iff {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (u - 1) / (u + 1) ≤ (v - 1) / (v + 1) ↔ u ≤ v := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  constructor <;> intro h <;> nlinarith

/-- **Less defect of doubling, less on the areas**: for positive traces `Z1, Z2` and `Y1, Y2`,
`2 log Y1 − log Y2 ≤ 2 log Z1 − log Z2` exactly when `O_Y/E_Y ≤ O_Z/E_Z`. -/
theorem defect_le_iff_area_le {Z1 Z2 Y1 Y2 : ℝ} (hZ1 : 0 < Z1) (hZ2 : 0 < Z2) (hY1 : 0 < Y1) (hY2 : 0 < Y2) :
    2 * Real.log Y1 - Real.log Y2 ≤ 2 * Real.log Z1 - Real.log Z2 ↔
      oddPair Y1 Y2 / evenPair Y1 Y2 ≤ oddPair Z1 Z2 / evenPair Z1 Z2 := by
  rw [oddPair_div_evenPair hY2, oddPair_div_evenPair hZ2,
    ratio_le_iff (div_pos (pow_pos hY1 2) hY2) (div_pos (pow_pos hZ1 2) hZ2)]
  have eY : 2 * Real.log Y1 - Real.log Y2 = Real.log (Y1 ^ 2 / Y2) := by
    rw [Real.log_div (pow_pos hY1 2).ne' hY2.ne', Real.log_pow]; push_cast; ring
  have eZ : 2 * Real.log Z1 - Real.log Z2 = Real.log (Z1 ^ 2 / Z2) := by
    rw [Real.log_div (pow_pos hZ1 2).ne' hZ2.ne', Real.log_pow]; push_cast; ring
  rw [eY, eZ]
  exact Real.log_le_log_iff (div_pos (pow_pos hY1 2) hY2) (div_pos (pow_pos hZ1 2) hZ2)

/-- **For finite spectra**: the defect of doubling of `S′` is at most that of `S` exactly when the fraction of two
copies of `S′` on the swap-odd part is at most that of `S`. -/
theorem wb_two_le_iff_area {ι κ : Type*} [Fintype ι] [Fintype κ] (S : Spectrum ι) (S' : Spectrum κ) (n : ℕ) :
    wb S' 2 n ≤ wb S 2 n ↔ oddTr S' n / evenTr S' n ≤ oddTr S n / evenTr S n := by
  unfold wb
  rw [← evenPair_spectrum, ← oddPair_spectrum, ← evenPair_spectrum, ← oddPair_spectrum]
  push_cast
  exact defect_le_iff_area_le (S.Z_pos n) (S.Z_pos _) (S'.Z_pos n) (S'.Z_pos _)

/-! ## Along the twist's sheet -/

section Sheet

open YM YM.Lattice YM.Slice YangMills.TorusLattice YangMills.TorusTwist YangMills.VortexBlock

variable {G : Gauge} {a : Axis} {q : ℕ} [NeZero q] {z : G.El}

/-- **`ω ≤ 0` is the twisted torus carrying less on the areas of two copies.** For the twist `z^k` and two tori
`x`, `x'` (in use `x'` is `x` with a direction of the sheet doubled, so that `Z(x)²` and `Z(x')` are the traces of two
copies along the sheet without and with the swap), `ω_k ≤ 0` exactly when `O_k/E_k ≤ O/E`. -/
theorem twistDefect_two_nonpos_iff {β : ℝ} (hβ : 0 ≤ β) (i : Flat a) (x x' : Axis → Side) (k : ZMod q) :
    twistDefect G q a β z i x x' 2 k ≤ 0 ↔
      oddPair (xtwistZ G x (xsheetTwist a (z ^ k.val) i (-1)) β) (xtwistZ G x' (xsheetTwist a (z ^ k.val) i (-1)) β)
          / evenPair (xtwistZ G x (xsheetTwist a (z ^ k.val) i (-1)) β)
            (xtwistZ G x' (xsheetTwist a (z ^ k.val) i (-1)) β)
        ≤ oddPair (boxZ G x β) (boxZ G x' β) / evenPair (boxZ G x β) (boxZ G x' β) := by
  have h := defect_le_iff_area_le (boxZ_pos (G := G) a hβ x) (boxZ_pos (G := G) a hβ x')
    (xtwistZ_pos x (xsheetTwist a (z ^ k.val) i (-1)) β) (xtwistZ_pos x' (xsheetTwist a (z ^ k.val) i (-1)) β)
  rw [← h]
  unfold twistDefect
  push_cast
  constructor <;> intro hh <;> linarith

/-- **For any `b`, the purity form**: `ω_k ≤ 0` exactly when `Z(x′)/Z(x)^b ≤ Z_k(x′)/Z_k(x)^b`, the twisted torus at
least as pure under the cyclic shift of `b` copies. -/
theorem twistDefect_nonpos_iff_purity {β : ℝ} (hβ : 0 ≤ β) (i : Flat a) (x x' : Axis → Side) (b : ℕ)
    (k : ZMod q) :
    twistDefect G q a β z i x x' b k ≤ 0 ↔
      boxZ G x' β / boxZ G x β ^ b
        ≤ xtwistZ G x' (xsheetTwist a (z ^ k.val) i (-1)) β / xtwistZ G x (xsheetTwist a (z ^ k.val) i (-1)) β ^ b := by
  have hZ := boxZ_pos (G := G) a hβ x
  have hZ' := boxZ_pos (G := G) a hβ x'
  have hY := xtwistZ_pos x (xsheetTwist a (z ^ k.val) i (-1)) β
  have hY' := xtwistZ_pos x' (xsheetTwist a (z ^ k.val) i (-1)) β
  rw [← Real.log_le_log_iff (div_pos hZ' (pow_pos hZ b)) (div_pos hY' (pow_pos hY b)),
    Real.log_div hZ'.ne' (pow_pos hZ b).ne', Real.log_div hY'.ne' (pow_pos hY b).ne', Real.log_pow, Real.log_pow]
  unfold twistDefect
  constructor <;> intro hh <;> linarith

end Sheet

end YangMills.SheetArea
