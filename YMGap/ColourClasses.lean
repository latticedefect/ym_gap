import YMGap.FoldCycle

/-!
# Each compressed node of `E₈` is in one colour field: fifteen classes, three colours, five each (2026-11-24)

Tom, 2026-11-24: "lets put a contrainst in that each e8 node once compressed is in one gauge feild e.g R G B";
asked which reading fits, "which one fits"; to "15 classes = 3 × 5", "Yes, build it".

## The compression and its classes

The half-step `1 + i` on each pair of coordinates (`FoldCycle.hs`; `hsZ` on doubled vectors) maps `E₈` into itself with
image of index `16`. Modulo the image the 240 roots fall into the fifteen nonzero classes of `F₂⁴`, sixteen in each
(`scratch_fold`, `scratch_colour/find_classes.py`). `cls` is the class map in doubled coordinates `u = 2v`: four
functionals `⟨f, v⟩ mod 2` with `f` in the half-step image (`u₁`, `(u₀+u₁+u₂+u₃)/2`, `(u₀+u₁+u₄+u₅)/2`,
`(u₁+u₃+u₅+u₇)/2`).

## The colours

Read the classes as the units of the field with sixteen elements, `F₂[x]/(x⁴ + x + 1)` (`mul16`; a class is the bit
pattern of its four functionals). Its unit group is cyclic of order `15 = 3 × 5`, and the Chinese remainder theorem
splits it: the **colour** `c⁵` is a cube root of unity, `R = 1`, `G = x⁵ = 6`, `B = x¹⁰ = 7`; the **weak index** `c³` is
a fifth root of unity. The field structure is a choice (an order-15 symmetry of `F₂⁴`); another choice relabels the
classes, not the split. The class walk is the complete graph on fifteen (`scratch_fold`), so every choice is a
symmetry of it.

## What is here

1. **The field.** `mul16`, `pow16`; `mul16_comm`, `mul16_assoc`; **`pow16_fifteen`**: `c¹⁵ = 1` for every class.
2. **Three colours, five classes each.** **`colour_mem`**: every class has colour `R`, `G` or `B`; `colours_ne`;
   **`colour_count`**: five classes of each colour. **`colour_cycle`**: multiplying a class by `ω = x⁵` multiplies its
   colour by `ω²` (`R → B → G → R`); **`colour_cycle_ne`**: no class keeps its colour.
3. **Colour and weak index together.** **`colour_weak_inj`**: a class is fixed by its colour and its weak index.
   **`rgb_triple`**: the three classes of each weak index carry the three colours, one each: the fifteen classes are
   five colour-neutral triples `R, G, B`.
4. **The 240 nodes.** `roots_length`; **`class_ne_zero`**: no root is in the zero class; **`class_count`**: sixteen
   roots in each class; **`halfStep_class`**: the half-step of every root is in the zero class (the compression);
   `hsZ_cast`: `hsZ` is `FoldCycle.hs`. `nodeColour`; **`nodeColour_count`**: eighty roots of each colour.
5. **The constraint.** `OneColour ψ`: every compressed node is in exactly one of `R`, `G`, `B`, and nodes in the same
   class are in the same one. **`oneColour_nodeColour`**: the canonical colouring satisfies it.

## What it does not

Nothing here puts a gauge field on the nodes or ties the colour to their `SU(3)`: the three colours are the cube roots
of unity in `F₁₆`, which as a group is the centre `ℤ/3` of `SU(3)` (`SU3Group.gauge₃`) and the record's colour cycle,
and no map between them is built. The constraint is on `E₈`'s compression, not on their lattice, and it is on no
route.

Standard axioms (checked 2026-11-24).
-/

set_option autoImplicit false

namespace YangMills.ColourClasses

open YangMills.H4Fold YangMills.E8Names

/-! ## 1. The field with sixteen elements -/

/-- Multiplication in `F₂[x]/(x⁴ + x + 1)` on bit patterns: shift-and-add, the carry `x⁴ = x + 1`. -/
def gmulAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | k + 1, a, b, acc =>
    gmulAux k (if 8 ≤ a then (2 * a - 16) ^^^ 3 else 2 * a) (b / 2) (if b % 2 = 1 then acc ^^^ a else acc)

/-- **The product of two classes.** -/
def mul16 (a b : Fin 16) : Fin 16 := ⟨gmulAux 4 a.val b.val 0 % 16, Nat.mod_lt _ (by decide)⟩

/-- Powers of a class. -/
def pow16 (c : Fin 16) (n : ℕ) : Fin 16 := (mul16 c)^[n] 1

theorem mul16_comm : ∀ a b : Fin 16, mul16 a b = mul16 b a := by decide
theorem mul16_assoc : ∀ a b c : Fin 16, mul16 (mul16 a b) c = mul16 a (mul16 b c) := by decide +kernel

/-- **Every class to the fifteenth power is `1`**: the units form a group of order `15`. -/
theorem pow16_fifteen : ∀ c : Fin 16, c ≠ 0 → pow16 c 15 = 1 := by decide

/-! ## 2. Three colours, five classes each -/

/-- **The colour of a class**: `c⁵`, a cube root of unity. -/
def colour (c : Fin 16) : Fin 16 := pow16 c 5

/-- **The weak index of a class**: `c³`, a fifth root of unity. -/
def weak (c : Fin 16) : Fin 16 := pow16 c 3

/-- Red, green and blue: `1`, `x⁵`, `x¹⁰`. -/
def R : Fin 16 := 1
def G : Fin 16 := 6
def B : Fin 16 := 7

/-- `ω = x⁵`, the colour cycle's generator. -/
def ω : Fin 16 := 6

theorem colours_ne : R ≠ G ∧ G ≠ B ∧ R ≠ B := by decide

/-- **Every class has exactly one colour, `R`, `G` or `B`.** -/
theorem colour_mem : ∀ c : Fin 16, c ≠ 0 → colour c = R ∨ colour c = G ∨ colour c = B := by decide

/-- **Five classes of each colour.** -/
theorem colour_count : ∀ k : Fin 16, (k = R ∨ k = G ∨ k = B) →
    (Finset.univ.filter fun c : Fin 16 => c ≠ 0 ∧ colour c = k).card = 5 := by decide

/-- **The colour cycle**: multiplying a class by `ω` multiplies its colour by `ω²`: `R → B → G → R`. -/
theorem colour_cycle : ∀ c : Fin 16, c ≠ 0 → colour (mul16 ω c) = mul16 B (colour c) := by decide

/-- **No class keeps its colour under the cycle.** -/
theorem colour_cycle_ne : ∀ c : Fin 16, c ≠ 0 → colour (mul16 ω c) ≠ colour c := by decide

/-! ## 3. Colour and weak index together -/

/-- **A class is fixed by its colour and its weak index** (`15 = 3 × 5`). -/
theorem colour_weak_inj : ∀ c d : Fin 16, c ≠ 0 → d ≠ 0 → colour c = colour d → weak c = weak d → c = d := by
  decide

/-- **The three classes of each weak index carry the three colours**: five colour-neutral triples. -/
theorem rgb_triple : ∀ c : Fin 16, c ≠ 0 →
    ((Finset.univ.filter fun d : Fin 16 => d ≠ 0 ∧ weak d = weak c).image colour) = {R, G, B} := by decide

/-- Five weak indices. -/
theorem weak_count : ((Finset.univ.filter fun c : Fin 16 => c ≠ 0).image weak).card = 5 := by decide

/-! ## 4. The 240 nodes -/

/-- **The half-step class of a doubled vector**: the four functionals, as a bit pattern. -/
def cls (u : Fin 8 → ℤ) : Fin 16 :=
  ⟨((u 1 % 2).toNat + 2 * (((u 0 + u 1 + u 2 + u 3) / 2) % 2).toNat + 4 * (((u 0 + u 1 + u 4 + u 5) / 2) % 2).toNat
    + 8 * (((u 1 + u 3 + u 5 + u 7) / 2) % 2).toNat) % 16, Nat.mod_lt _ (by decide)⟩

/-- The half-step on doubled vectors. -/
def hsZ (u : Fin 8 → ℤ) : Fin 8 → ℤ :=
  ![u 0 - u 1, u 0 + u 1, u 2 - u 3, u 2 + u 3, u 4 - u 5, u 4 + u 5, u 6 - u 7, u 6 + u 7]

/-- `hsZ` is the record's half-step `FoldCycle.hs`. -/
theorem hsZ_cast (u : Fin 8 → ℤ) : (fun i => ((hsZ u i : ℤ) : ℝ)) = FoldCycle.hs.mulVec (fun i => (u i : ℝ)) := by
  rw [FoldCycle.hs_mulVec]
  funext i; fin_cases i <;> simp [hsZ]

theorem roots_length : rootRows.length = 240 := by decide +kernel

/-- **No root is in the zero class.** -/
theorem class_ne_zero : ∀ r ∈ rootRows, cls (toV r.v) ≠ 0 := by decide +kernel

/-- **Sixteen roots in each of the fifteen classes.** -/
theorem class_count : ∀ c : Fin 16, c ≠ 0 → (rootRows.filter fun r => cls (toV r.v) = c).length = 16 := by
  decide +kernel

/-- **The compression**: the half-step of every root is in the zero class. -/
theorem halfStep_class : ∀ r ∈ rootRows, cls (hsZ (toV r.v)) = 0 := by decide +kernel

/-- **The colour of a node**: the colour of its class. -/
def nodeColour (r : Row) : Fin 16 := colour (cls (toV r.v))

/-- **Eighty nodes of each colour.** -/
theorem nodeColour_count : ∀ k : Fin 16, (k = R ∨ k = G ∨ k = B) →
    (rootRows.filter fun r => nodeColour r = k).length = 80 := by decide +kernel

/-! ## 5. The constraint -/

/-- **Each compressed node is in one colour field**: every root is in exactly one of `R`, `G`, `B`, and roots in the
same class of the compression are in the same one. -/
def OneColour (ψ : Row → Fin 16) : Prop :=
  (∀ r ∈ rootRows, ψ r = R ∨ ψ r = G ∨ ψ r = B) ∧
    ∀ r ∈ rootRows, ∀ s ∈ rootRows, cls (toV r.v) = cls (toV s.v) → ψ r = ψ s

/-- **The canonical colouring satisfies the constraint.** -/
theorem oneColour_nodeColour : OneColour nodeColour :=
  ⟨fun r hr => colour_mem _ (class_ne_zero r hr), fun r _ s _ h => by simp only [nodeColour, h]⟩

end YangMills.ColourClasses
