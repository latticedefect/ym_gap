# F2 and F3 of PLAN.md "The attack": two readings of their Lean (2026-11-17)

Tom: "Plan order: F2, F3". Read-only work on their library (`YM/`); one Sage receipt. The same two readings were
written into the F2 and F3 rows of `PLAN.md` by another session at the same time; they agree. This note keeps the
receipt and the three points it adds.

## F3: how large the reference coupling is

Their small-field condition (`YM/RG/History.lean`, `Calendar.threshold`, required by `Fits.smallField` at every
level `m`) is `(√β)⁻¹ · exp((log log β)²) ≤ 1` at `β = hatBeta m = bar + slope · scale m`, with
`slope = 11·casimir/(24π²)` and `scale 0 = 0`, so `hatBeta 0 = bar`. With `u = log β` it is `(log u)² ≤ u/2`.

`F3_small_field_branches.sage` (Sage 10.9, RealField(140), bisection to 25 digits):

| | `u` | `β = e^u` |
|---|---|---|
| lower end of the lower branch | 0.5828442523774887954085191 | 1.791125605978633229772056 |
| upper end of the lower branch | 4.428062216723203291120682 | 83.76893349384962703395624 |
| start of the upper branch | 13.70645120761981120903182 | 896677.1978183853619933478 |

The condition holds on `[1.7911…, 83.7689…]` and on `[896677.19…, ∞)` and fails elsewhere; past `u ≈ 8.61` the
function `(log u)² − u/2` decreases, so the upper branch has no further gap.

What this adds to the PLAN row:

1. **The lower end.** The condition also fails just above `β = 1` (`(log log β)² → ∞`), so the lower branch starts
   at `1.7911`, not at `1`.
2. **What stepping over the gap costs, and that it is permanent.** `hatBeta` grows by `slope · log(block m)` at the
   step `m`. A history whose `bar` is in the lower branch must cross `(83.77, 896677.2)` in one step, so some block
   has `log(block) ≥ (896677.2 − 83.77)/slope`. Their colours are orthonormal for `−(1/N) tr(XY)`
   (`YM/Gauge/Colors.lean`), which is `1/(2N)` times the physics normalisation `tr(TₐT_b) = δ/2`, so their
   `casimir` (`−(1/dim) Σ tr(ad(bᵢ)²)`) is `2N²` for SU(N), and `slope = 11·2N²/(24π²)`: the one-loop coefficient
   for their Wilson coupling `β = 2N/g²` (derived from the definitions, not in Lean). So `log(block) ≥ 2.41·10⁶`
   for SU(2) and `1.07·10⁶` for SU(3). By `Fits.sameFactor`
   (`factor (J (m+1)) = block m`), `Fits.monotoneL` and `Fits.mono`, the blocks never decrease, so every later block
   is at least that large. `Fits.mesh` (`Gentle`: `log(block m)/scale m → 0`) is a limit and allows this.
3. **The calibrated families.** Their `Bar` (`YM/Price/Intent.lean`) asks the inequality at every `x ≥ value`, so a
   calibrated family has `bar ≥ 896677.2`: more than `2·10⁸` times the coupling `0.0039` below which the cluster
   bound of `PlaquetteWeightClustering.lean` applies. For a family with `Makes` alone the reading allows
   `bar ≥ 1.7911`, still `460` times that coupling.

## F2: is the law at a level reflection positive

* **It commutes with the time reflection.** `Levels.blocks : ∀ m p, clock.BlockControl m p`, and
  `BlockControl.symmetric` (`YM/RG/History.lean`) says the block density is unchanged under `pull s` about an
  embedded coarse site, for every `s : Signed`, the signed permutations of the four axes (`YM/Lattice/Path.lean`,
  `pull`, `affine`). The time reflection is one of them.
* **Positivity does not follow, and is not in their library.** A coarse site's frame reads the fine field on
  `expandAt (ratio.embed x) U` over `Patch.sites = box ((J + 3) · L)` (`YM/RG/Patch.lean`, `radius`), half-width at
  least `21` fine sites (`J ≥ 4`, `L ≥ 3`). That box straddles every reflection plane through the site, so the
  density is not a product of a function of the fine field on each side, which is what the usual argument for the
  image of a reflection-positive measure needs. A search of `YM/RG` for reflection positivity of a level law found
  none; `YMGap/LevelEntropy.lean` records it as absent.
* **What it blocks and what it does not.** It blocks transfer-operator arguments run on a level's law (a transfer
  step at the reference level). It does not block Line A: the doubling criterion's `Positivity` is about the Wilson
  partition functions of the fine tori, where reflection positivity is proved (their `YM.Slice`, and
  `SliceGaussLaw`, `SliceDoubling` here), and `YM.RG.History.partition_eq` carries those numbers to every level
  without any positivity of the level law.

## In Lean

`YMGap/ReferenceCoupling.lean` (2026-11-17, Tom: "finish it up please properly"): `smallField_fails` (the condition
fails at `exp(exp(13/5))`, where `log log x = 13/5`), `Bar.value_gt` (every `Bar` exceeds `6.5·10⁵`),
**`calibrated_bar_gt`** and **`final_bar_gt`** (the reference coupling of every calibrated family, so of every family
their theorem delivers, exceeds `6.5·10⁵`), `Levels.smallField_bar` (any history: the condition holds at `bar`).

## Not done

* The sharp threshold `896677.2` in Lean; the Lean bound is `exp(exp(13/5)) ≈ 7.0·10⁵`, certified below `6.5·10⁵`.
* `casimir = 2N²` for SU(N) in Lean.
