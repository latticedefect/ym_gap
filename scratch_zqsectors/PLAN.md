# The ℤ_q sectors of G₀ × ℤ_q: steps (C)–(E) (2026-11-24)

Tom: "The ℤ_q gas (#1)". Goal: discharge the ℤ_q half of `SectorProductQ.BlockHalvesQ` (on the route through
`jointExistenceWithGap_of_blockZq`), as `CycleDoor` did for `SO(3) × ℤ/2`, leaving only `G₀`'s time defect.

`SectorCyclesQ` (step B) wrote each sector as `Re(q^{−|F|} Σ_{τ ∈ sector} G(τ))`,
`G(τ) = Σ_{ω closed} Π_p w(ω_p) χ(−τ·ω)`, `w(a) = e^{−β(1 − cos 2πa/q)}`.

## The ℤ/2 chain and what changes

| ℤ/2 module | lines | ℤ_q change |
|---|---|---|
| SignedGas | 373 | polymer = connected support γ; activity A_τ(γ) = Σ over closed labellings with support γ (real: ℓ ↦ −ℓ) |
| SignedGasReady | 373 | geometry the same (adjacency through cubes); norm bound `|A| ≤ ((q−1)y)^{|γ|}` in place of `= y^{|γ|}` |
| SmallExact | 565 | a closed ℤ_q field with few faces is exact: the primitives with the signs of `xd1q`, `xd2q` |
| SignedTail | 172 | generic part reused (`abs_term_sub_le`, `abs_logSum_sub_le`); torus part with A_τ |
| TimeCoverPoly/Clusters/TimeCover | 1087 | activities of G(0) are covering-invariant; copy with the new polymer type |
| CycleCount | 701 | ℤ_q cycles of a sector: `q^{3V}` each; the count at `2M` the square of the count at `M` |
| CycleDefect, CycleDoor | 371 | constants with `(q−1) y`, `y = e^{−w₂β(1 − cos 2π/q)}` |

## Steps

- [x] (C) `QGas` (2026-11-24, with (C')): : `G(τ) = Σ_s Gas.value Clash (A_τ) s` for any `D : Matrix C F (ZMod q)`; `|A_τ(γ)| ≤ (Σ_{a≠0} w a)^{|γ|}`;
      exact polymers have `A_τ = A_0`.
- [x] (C') readiness on the torus with four periods (in `QGas`: `pat_xd2q` makes the record's geometry apply; `log_xGq`, `xGq_pos`).
- [x] (D1) `SmallExactQ`: `exact_of_card_lt`, `act_eq_of_small_slab`. (D2) tail, in the same file: `log_xGq_sub_le`
      (`QGas.ready_of_le` makes the comparison gas `t^{|γ|}` ready).
- [x] (D3) time cover: `TimeCoverQ` (`act0_proj`, `time_defect_leQ`, `time_defect_le_selfQ`).
- [x] (E) `CycleCountQ` (`card_sector_doubleQ`), `CycleDoorQ` (the defect and the family in one file: `cycleInputQ`,
      door `jointExistenceWithGap_of_blockTime`): the ℤ_q half of `BlockHalvesQ` along every family, every `q`.
- [x] simplicity of `gaugeProd SO (ZqG q)`: `BlockSimple.isSimple_SOZq`, from `isSimple_prod_iff` (any finite second factor).

## Notes

- Along their families `β → ∞` (`MixingExponent.running_at_cutoff` with `ε < slope`, `eventually_scale_ge`), so every
  smallness condition in `q` and `β` holds eventually for fixed `q`; no explicit `875`-type constant is needed.
- The generic `CycleDefect.log_sum_defect_le` is reused as is.
