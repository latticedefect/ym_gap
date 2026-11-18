import Mathlib
import YMGap.GolayCode

/-!
# The Golay code is the extended quadratic-residue code mod 23 (2026-11-18)

Tom, 2026-11-18: "Yes, prove it", on the follow-up named after the port of `GolayCode`: the classical construction of
the binary Golay code as the quadratic-residue code of length `23`, extended by a parity digit to length `23 + 1 = 24`.
`GolayCode` builds the code from the squares mod `11` (the Paley biplane); this file proves that the code built from
the squares mod `23` is the same code, up to a relabelling of the twenty-four coordinates. So the prime `23` (the
"Leech prime" of `Level23`) gives the code of length `24` directly.

## What is here

* **The squares mod 23.** `qrSet = {1, 2, 3, 4, 6, 8, 9, 12, 13, 16, 18}`; **`qrSet_eq_squares`**: it is the set of
  nonzero squares in `ZMod 23`.
* **The quadratic-residue code.** `qrShift k`: the indicator of `qrSet + k` (the cyclic shift by `k`);
  `qrCode`: the span over `ZMod 2` of the twenty-three shifts. (Sage: this span is `QuadraticResidueCode(23, GF(2))`,
  the cyclic code with generator polynomial `x¹¹ + x⁹ + x⁷ + x⁶ + x⁵ + x + 1`, a factor of `x²³ − 1` over `𝔽₂`, of
  dimension 12; `scratch_golay/qr23_name.out`. The Lean takes the span as the definition and does not use this.)
* **The extension and the relabelling.** `extendL`: the parity extension, the twenty-three letters and their sum at
  index `23`. `sigma`: a bijection of `Fin 24` (`sigma_bijective`), found by Sage (`scratch_golay/qr23.sage`).
  `phi = (· ∘ sigma) ∘ extendL`, linear; `extQRCode = qrCode.map phi`.
* **Each shift is a Golay word.** **`shift_mem`**: for every `k`, `phi (qrShift k)` is `encode` of its first twelve
  letters, so it is in `GolayCode.extendedBinaryGolayConcrete` (the code is systematic). By the kernel, 23 cases.
* **Each Golay generator is a sum of shifts.** `basisK i`: a set of shifts; **`basis_eq`**: `phi (∑_{k ∈ basisK i}
  qrShift k) = encode (eᵢ)` for the twelve unit messages `eᵢ`. By the kernel, 12 cases.
* **The equality.** **`extQRCode_eq_golay`**: `extQRCode = range encodeL` as submodules, and
  **`golay_eq_extendedQR`**: `(extQRCode : Set _) = extendedBinaryGolayConcrete`. Hence
  **`isExtendedBinaryGolayCode_extQR`**: the extended quadratic-residue code mod 23, relabelled by `sigma`, is linear,
  has `2¹²` words, and has minimum distance `8`.

## What is not here

That the span of the shifts is the quadratic-residue code in the sense of a generator polynomial or of an idempotent
(Sage's identification, not Lean's). The automorphisms of the code (`PSL₂(23)` acting on `𝔽₂₃ ∪ {∞}`, inside `M₂₄`).
The `759` octads as a theorem, the Leech lattice. Any link to the three supersingular classes at `23` of `Level23`:
both are built from the prime `23`, and nothing here joins them. Not on a route.
-/

namespace YangMills.GolayQR

open YangMills.GolayCode

/-- The nonzero squares mod `23`. -/
def qrSet : Finset (ZMod 23) := {1, 2, 3, 4, 6, 8, 9, 12, 13, 16, 18}

/-- **The set is the squares mod `23`.** -/
theorem qrSet_eq_squares :
    qrSet = (Finset.univ.filter (fun x : ZMod 23 => x ≠ 0)).image (fun x => x ^ 2) := by
  decide

/-- The indicator of `qrSet + k`: the cyclic shift by `k` of the indicator of the squares. -/
def qrShift (k : ZMod 23) : BinWord 23 :=
  fun j => if (((j : ℕ) : ZMod 23) - k) ∈ qrSet then (1 : ZMod 2) else 0

/-- **The quadratic-residue code of length `23`**: the span of the twenty-three shifts. -/
def qrCode : Submodule (ZMod 2) (BinWord 23) :=
  Submodule.span (ZMod 2) (Set.range qrShift)

/-- The parity extension: the twenty-three letters, then their sum at index `23`. -/
def extendFun (w : BinWord 23) : BinWord 24 :=
  fun k => if h : k.1 < 23 then w ⟨k.1, h⟩ else ∑ j, w j

/-- The parity extension, as a linear map. -/
def extendL : BinWord 23 →ₗ[ZMod 2] BinWord 24 where
  toFun := extendFun
  map_add' := by
    intro u v
    funext k
    by_cases h : k.1 < 23 <;> simp [extendFun, h, Finset.sum_add_distrib]
  map_smul' := by
    intro c u
    funext k
    by_cases h : k.1 < 23 <;> simp [extendFun, h, Finset.mul_sum]

/-- The relabelling of the twenty-four coordinates (Sage, `scratch_golay/qr23.sage`). -/
def sigma : Fin 24 → Fin 24 :=
  ![0, 1, 2, 3, 4, 5, 12, 18, 13, 10, 7, 19, 6, 22, 15, 14, 17, 23, 8, 16, 20, 11, 21, 9]

/-- `sigma` is a bijection. -/
theorem sigma_bijective : Function.Bijective sigma := by
  decide

/-- The extension followed by the relabelling, as a function. -/
def phiFun (w : BinWord 23) : BinWord 24 :=
  fun k => extendFun w (sigma k)

/-- The extension followed by the relabelling, as a linear map. -/
def phi : BinWord 23 →ₗ[ZMod 2] BinWord 24 :=
  LinearMap.funLeft (ZMod 2) (ZMod 2) sigma ∘ₗ extendL

theorem phi_apply (w : BinWord 23) : phi w = phiFun w := rfl

/-- **The extended quadratic-residue code mod `23`, relabelled by `sigma`.** -/
def extQRCode : Submodule (ZMod 2) (BinWord 24) :=
  qrCode.map phi

/-- The systematic encoder of `GolayCode`, as a linear map. -/
def encodeL : BinWord 12 →ₗ[ZMod 2] BinWord 24 where
  toFun := encode
  map_add' := fun m₁ m₂ => encode_add m₁ m₂
  map_smul' := by
    intro c m
    rcases GolayBounds.zmod2_eq_zero_or_eq_one c with rfl | rfl
    · simpa using encode_zero
    · simp

theorem range_encodeL : (LinearMap.range encodeL : Set (BinWord 24)) = extendedBinaryGolayConcrete := by
  ext w
  simp [encodeL, extendedBinaryGolayConcrete]

/-- **Each shift is a Golay word**: `phi (qrShift k)` is `encode` of its own first twelve letters. -/
theorem shift_mem :
    ∀ k : ZMod 23,
      encode (fun i : Fin 12 => phiFun (qrShift k) ⟨i.1, by omega⟩) = phiFun (qrShift k) := by
  decide +kernel

/-- The shifts whose sum gives the `i`-th Golay generator (Sage, `scratch_golay/qr23.sage`). -/
def basisK : Fin 12 → Finset (ZMod 23) :=
  ![{0, 2, 3, 4, 8, 9, 10}, {0, 3, 6, 9, 10, 11}, {3, 5, 7, 8, 10, 11}, {0, 2, 9, 10, 11},
    {0, 2, 3, 5, 9, 11}, {0, 1, 6}, {0, 8, 9}, {1, 5, 9, 10}, {0, 1, 3, 5, 6, 7, 9}, {0, 2, 3, 6, 9},
    {2, 4, 5, 6, 7, 8, 9}, {0, 1, 4, 7, 9, 11}]

/-- **Each Golay generator is a sum of shifts**: for the unit message `eᵢ`. -/
theorem basis_eq :
    ∀ i : Fin 12,
      phiFun (∑ k ∈ basisK i, qrShift k) = encode (fun j : Fin 12 => if i = j then (1 : ZMod 2) else 0) := by
  decide +kernel

/-- **The equality of the two codes**, as submodules of `BinWord 24`. -/
theorem extQRCode_eq_golay : extQRCode = LinearMap.range encodeL := by
  apply le_antisymm
  · -- each shift maps into the Golay code
    rw [extQRCode, qrCode, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    refine ⟨fun i : Fin 12 => phiFun (qrShift k) ⟨i.1, by omega⟩, ?_⟩
    change encode _ = phi (qrShift k)
    rw [phi_apply]
    exact shift_mem k
  · -- each Golay word is a combination of the generators, each a sum of shifts
    rintro _ ⟨m, rfl⟩
    rw [pi_eq_sum_univ m, map_sum]
    refine Submodule.sum_mem _ (fun i _ => ?_)
    rw [map_smul]
    refine Submodule.smul_mem _ _ ?_
    refine ⟨∑ k ∈ basisK i, qrShift k, ?_, ?_⟩
    · exact Submodule.sum_mem _ (fun k _ => Submodule.subset_span ⟨k, rfl⟩)
    · rw [phi_apply, basis_eq i]
      rfl

/-- **The Golay code of `GolayCode` is the extended quadratic-residue code mod `23`**, with the coordinates
relabelled by `sigma`. -/
theorem golay_eq_extendedQR : (extQRCode : Set (BinWord 24)) = extendedBinaryGolayConcrete := by
  rw [extQRCode_eq_golay, range_encodeL]

/-- So the extended quadratic-residue code mod `23`, relabelled by `sigma`, is an extended binary Golay code. -/
theorem isExtendedBinaryGolayCode_extQR : IsExtendedBinaryGolayCode (extQRCode : Set (BinWord 24)) := by
  rw [golay_eq_extendedQR]
  exact isExtendedBinaryGolayCode_extendedBinaryGolayConcrete

end YangMills.GolayQR
