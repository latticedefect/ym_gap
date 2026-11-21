### `IcosianTower.lean`: The Iwasawa tower of the icosians: the cyclotomic `ℤ₅`-tower over `ℚ(√5)`, every layer

**Kind.** Theorem (the layers are totally real number fields; the icosian algebra totally definite over every layer;
2 a primitive root mod `5^{n+1}` and inert up the tower; the rungs and the one-layer step; Ramanujan at every layer of
every level); a statement at every layer (`IwasawaZero`), its `sorry` in `IcosianEveryLevel.lean`; Imported, not used
by a proof (the degree of the layers and cyclotomic reciprocity, the unramifiedness of the icosian algebra at finite
places).

**What it proves.** Tom, 2026-11-21: "now build the Iwasawa towers instead of brandt" (in rh-lean, the day before: "it's
the icosian work is Iwasawa towers", "we shoud really change the brandt towers to Iwasawa towers", "via the iconsin").
A Brandt tower is a tower of levels; this is a tower of fields: `layer n`, the maximal real subfield of `ℚ(ζ_{5^{n+1}})`,
the `n`-th layer of the cyclotomic `ℤ₅`-extension of `ℚ(√5)`, with the icosian algebra `(−1, −1)` over it.
**`icosian_definite`**: totally definite over every layer. **`two_order`**, **`two_inert`**: 2 is a primitive root mod
`5^{n+1}` for every `n`, and its class in `(ℤ/5^{n+1})ˣ/{±1}` has order `2·5ⁿ`: the prime 2 stays inert up the whole
tower. **`dk_comp`**: one layer of a cyclic tower is a rung of the rung. **`towerRung_zero`** (`λ² − 4` at `ℚ(√5)`),
**`towerRung_succ`** (the next layer is the fifth rung at norm `2^{2·5ⁿ}`), **`towerRung_sq_le`**: the eigenvalue at
the prime above 2 is inside Ramanujan's bound at every layer. **`tower_of_family`**, **`tower_of_weil`**: for any
Ramanujan family of norm 2, and with `WeilEveryLevel` at every odd prime level, at every layer.
**`iwasawa_invariants_zero`**: if `5 ∤ h(layer n)` at every layer (`IwasawaZero`), Iwasawa's `μ = λ = ν = 0`.

**The proof, in words.** Lifting the exponent gives `v₅(16^{5ⁿ} − 1) = v₅(4^{5ⁿ} + 1) = n + 1`, so `2^{4·5ⁿ} = 1`,
`2^{2·5ⁿ} = −1`, and `2^{4·5^{n−1}} ≠ 1`: the order is `4·5ⁿ`. A rung is `αˣ + βˣ`; through a complex pair `α, β` with
`α + β = λ`, `αβ = q`, the rung of the rung is `(αᵐ)ᵏ + (βᵐ)ᵏ`. The bound at every layer is rh-lean's `dk_sq_le`
(`λ = 2√q cos θ`, rung `x` is `2q^{x/2} cos xθ`).

**Route.** No door of its own; `tower_of_weil` takes `WeilEveryLevel` from `IcosianBaseChange.lean`.

**Status.** Proved at every layer: definiteness, inertness of 2, the tower step, Ramanujan for the base-changed
eigenvalues. Open: `IwasawaZero` (classical: `h(ℚ(√5)) = 1`, totally ramified at the one prime above 5); the degree
`2·5ⁿ` and Frobenius at 2 (not in Mathlib at this pin); the icosian classes over a layer and their own Hecke operators;
the masses `2^{1−d}|ζ(−1)| h` and `#K₂`; the 2-power cyclotomic tower of the alpo.ge tree.
