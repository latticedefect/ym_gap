# scratch_ns_mine — the Navier–Stokes repository read for ym_gap (2026-11-22)

Source: `github.com/tristanbuckmaster/navier-stokes`, commit `ad53419` (2026-11-20). It holds Alpöge and Buckmaster's blow-up
paper and its Lean (Lean 4.33.1, Mathlib `0df444a`, about 2,270 files). It was cloned to the session scratchpad, not
into this folder.

Two Mathlib-only chains of theirs, joined into one file each by `concat.sh`, checked at our pin (Lean 4.32.0, Mathlib
`81a5d25`) with `scripts/lean_check.sh`:

| file | their modules | change at our pin | axioms (receipt) |
|---|---|---|---|
| `NSFixedPoint.lean` | `Cert/FixedPoint{Count,Defs,Pivot,Face,Odd,Box}`, `Held/{Statements,ConvexCompactFixedPoint,TestSetZero}` | none | `exists_fixedPoint_box`, `Held.convexCompactFixedPoint`, `Held.testSetZero_of`: `propext`, `Classical.choice`, `Quot.sound` (`fixedpoint.out`) |
| `NSSpectral.lean` | `Defs`, `Base/Framework`, `Spectral/*` (12 files) | two lines (`NSSpectral.pin.diff`): `isClosed_setOfPred_isCompactOperator` renamed `isClosed_setOf_isCompactOperator`; one `simpa` on `⇑0` replaced | `dichotomyHolds`, `Spectral.finite_spectrum_outside`, `Spectral.norm_pow_mul_specProj_le`: the same three (`spectral.out`) |

What they are:
- `exists_fixedPoint_box`: Brouwer's theorem on a box of `ℝᵏ`, proved through Sperner's lemma by a parity count of
  doors. `convexCompactFixedPoint` extends it to every convex compact set. `testSetZero_of` gives a zero of `Φ` in a
  framed box (Poincaré–Miranda form). Mathlib at our pin has no Brouwer theorem.
- `dichotomyHolds`: on a real Hilbert space, if `‖T₀‖ ≤ b` and `C` is compact, then `T₀ + C` has a finite-rank invariant
  projection `Pu` with `‖(T₀ + C)ⁿ(1 − Pu)‖ ≤ K r₁ⁿ` for some `r₁` just above `b`. `finite_spectrum_outside`: the spectrum
  of `T₀ + C` outside any radius `> ‖T₀‖` is finite.

Nothing here is imported by `YMGap`. The joined `.lean` files are not committed: the source repository has no
license, so its code is not copied into this one. To rebuild them, clone it and run
`concat.sh <clone>/lean/Breakdown <out>.lean <modules…>` with the module lists above, then apply `NSSpectral.pin.diff`.
