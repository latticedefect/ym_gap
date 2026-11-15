-- NEW definitions (no source declaration): written 2026-10-29 for Gate A, plan dag/plans/2026-10-29_golden_closure.md.
-- Def bundle Def_RH_Golden_Chi5: fact_prime_five, chi5, GoldenRH. Built on Mathlib only (0df444a).
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

namespace RH.Golden

/-- `5` is prime, so `ZMod 5` is a field (needed for `quadraticChar`). -/
instance fact_prime_five : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- The quadratic character mod 5, the character of `ℚ(√5)`, as a Dirichlet character with complex values:
`χ₅(a) = (a/5)` (Legendre symbol), `χ₅(0) = 0`. -/
noncomputable def chi5 : DirichletCharacter ℂ 5 :=
  (quadraticChar (ZMod 5)).ringHomComp (Int.castRingHom ℂ)

/-- **The golden closure.** `ζ(s) · L(χ₅, s)` (the Dedekind zeta function of `ℚ(√5)`, written with Mathlib's
analytically continued `riemannZeta` and `DirichletCharacter.LFunction`) has no zero with real part `> 1/2`. -/
def GoldenRH : Prop :=
  ∀ s : ℂ, 1 / 2 < s.re → riemannZeta s * DirichletCharacter.LFunction chi5 s ≠ 0

end RH.Golden
