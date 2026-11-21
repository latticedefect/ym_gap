### `IcosianBaseChange.lean`: The level quaternions are icosian quaternions: the inert base change at every prime level

**Kind.** Theorem (the second rung of any Ramanujan family, `rung_two`, `eigen_rung_two`; the loops of every level
over three CM curves, `phiTwo_diag`, `loop_cm`; the closed icosian trace from two closed statements,
`icoTrace_closed`; the every-level door, `classTimeInput_of_everyLevel`, `jointExistenceWithGap_of_classTimeEveryLevel`);
statements at every prime level (`WeilEveryLevel`, `MassEveryLevel`, `TraceTwoEveryLevel`, `IcoTraceEveryLevel`,
`ShadowEveryLevel`), their `sorry` in `IcosianEveryLevel.lean` outside the root; Computation at the guide levels 23 and
167 (`decide +kernel`: `bc23_poly`, `shadow23`, `shadow167`); Identification by receipt (LMFDB `2.2.5.1-529.1-c`).

**What it proves.** Tom, 2026-11-21: "it should be for all levels"; "we have holomony the quaterions are a shadow o the
octoninas"; "yes and the modular cycles"; "BUild it … it should be all lelves (we should have weild bound if not sorry
it)"; "the finite levels are a guide the primes level are essentall the levels"; "with the map we can extract the closed
polynominal". A level is any finite set of `j`-invariants in characteristic `p` closed under 2-isogeny with the
multiplicities of a half-step family of norm 2 (`TwoIsogenyLevel`); in odd characteristic that is the supersingular
family. **`rung_two`**: for any family with the bound of Ramanujan and Deligne at norm `q`, `B² − 2q` is inside the
bound at norm `q²` on the observables off the constants; that is the eigenvalue `α² + β² = a² − 2q` of the base change
to `ℚ(√5)` at an inert prime, the doubled Satake angle (`eigen_rung_two`). **`loop_cm`**: at every level the loops of
the walk sit over `j = 8000, 1728, −3375`, the roots of `Φ₂(X, X)` (`phiTwo_diag`). **`icoTrace_closed`**: Eichler's
count and rung 2 of the closed polynomial give the trace of `B₂² − 4` at every prime level `q > 7` as one polynomial in
`q` and the coins `χ₋₄, χ₋₃, χ₋₇, χ₋₁₅`. **`icosian_rung_of_weil`** and the door
**`jointExistenceWithGap_of_classTimeEveryLevel`**: with the Weil bound at every level, the base-changed operator is
inside `2√4` at every odd prime level, and `ClassClock.lean`'s class door runs on any prime level. The guide levels:
`icosian_rung_level23`, `icosian_rung_level167` (no hypothesis); `shadow23`, `shadow167` (`p = a² + b²` in `ℤ[φ]`, so
`J = a j + b k` has `J² = −p` and anticommutes with `i`: the level algebra in the icosian algebra); `bc23_poly`
(`B₂(23)² − 4` has LMFDB's Hecke polynomial `x² + 5x + 5` of the base change of `23.2.a.a`).

**The proof, in words.** `B` is symmetric for the masses and keeps mass zero (balance, Ward), so
`‖(B² − 2q)u‖² = ‖B(Bu)‖² − 4q‖Bu‖² + 4q²‖u‖²`, and the bound applied to `Bu` gives `≤ 4q²‖u‖²`. A loop at `i`
makes `Φ₂(jᵢ, jᵢ) = 0` through the fibre identity, and the diagonal factors. The closed trace is arithmetic on the two
closed statements. The door feeds `ClassTimeInput` with the family of the level and `κ = 8/9`.

**Route.** The door `jointExistenceWithGap_of_classTimeEveryLevel` reaches the terminal with `WeilEveryLevel`,
`ClassTimeInputEveryLevel`, `ProjectedInputRef` and `ConditionalInput` as inputs; `IcosianEveryLevel.lean` discharges
the first with a `sorry`.

**Status.** Proved at every level: the second rung, the loops over the CM curves, the closed trace from its two inputs,
the door. Open at every level (as `sorry` in `IcosianEveryLevel.lean`): the Weil bound (rh-lean has it from twenty FLT
statements, `RH.FLTRamanujan.Levels.ramanujan_every_level`), Eichler's count, rungs 1 and 2 of the closed polynomial
(Deuring's criterion; rh-lean `closed_polynomial`, checked by PARI at 667 prime levels), the shadow (class number of
`ℚ(i, √5)`). Proved at 23 and 167. Not here: that the icosian Brandt operators of level `(p)` on the base change are
`B₂(p)² − 4` (Jacquet–Langlands and base change); spin above 0 at other levels.
