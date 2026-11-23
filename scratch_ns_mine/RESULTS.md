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

A third chain, read 2026-11-22 on Tom's "what else form naviar stokes to pull I know you barely looked": their
**quadratic-form certificate engine**, lifted by `lift_certificate.py` (the finite definitions of
`FracCell/StatementDefs.lean` 119–193 and `CertCell/StatementDefs.lean` 1239–1448, `FracCell/FiniteDefs.lean`,
`CertCell/CertificateStatements.lean`, the seven proof files `CertCell/Cert*.lean` and `CertCell/Certificate.lean`),
checked at our pin with no change (`certificate.out`): `stateCertificateNonneg`, `signedCertificateTerminal`,
`pivotCountPositive`, `signedSlackBound`, `complexNodeRealBound`, `tree_terminal_of_signed`, standard axioms.

- `StateCertificateNonneg`: for any `Q : V → ℝ` and a finite signed state certificate (a base point `v₀` with
  `Q v₀ ≤ 0`, coordinates `z₀`, a free map `L`, a signed tree of cell forms with pivots and slacks), `Q ≥ 0`.
- `IsState Q v₀ z₀ L Ψ` (a finite form `Ψ` below `Q` along the affine states) and ten steps that transform it:
  lower, change of variables, restrict, eliminate, null form, identity, unshare, gauge (`GaugeFromNullVectors`: the
  directions along which the form is invariant are removed), free copy.
- `SignedSlackBound`, `ComplexSignedSlackBound`: a weighted Schur–Gershgorin bound that turns an approximate
  factorisation into an exact lower bound with slack, for real and Hermitian forms. `PivotCountPositive`: a signed
  tree that passes its pivot count is positive on a subspace of the stated dimension (a lower bound on the inertia).
  `StateTerminalTest`: enough positive directions and `Q v₀ ≤ 0` give `Q ≥ 0`.
- `SignedInvolution`, `ConjugateOnRealSubspace`: an antilinear signed permutation; on its fixed real subspace a
  complex form is its real restriction.

The joined `.lean` files are not committed: the source repository has no
license, so its code is not copied into this one. To rebuild them, clone it and run
`concat.sh <clone>/lean/Breakdown <out>.lean <modules…>` with the module lists above, then apply `NSSpectral.pin.diff`.
