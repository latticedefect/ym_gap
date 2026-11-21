# Insert this session's Part III row after the R8ʰ row in PLAN.md, and its paragraph in README.md (read, then write).
plan = open('PLAN.md').read()
lines = plan.split('\n')
idx = [i for i, l in enumerate(lines) if l.startswith('| R8ʰ |')]
assert len(idx) == 1
row = ("| R8ᶜ | **The steps at the mapped corners** (2026-11-21, `ProofPath` Part III; Tom: \"so only certain anngles are particles which are mapped\", \"and they should be the steps e.g. lette to words\", \"Yes, state it\") "
       "| `ProofPath.jointExistenceWithGap_of_cornerPath`, door `jointExistenceWithGap_of_corner` (proved) "
       "| **H′** `cornerClassInput`: every family has, on a half-step family of norm 3 with the Ramanujan bound, a class model of its descent whose step's link angle `arccos(linkTerm)` is a corner `π/n`, `2 ≤ n ≤ 6`; at least as strong as `AreaClassInput` and `ClassBlockInput` (the model's `proj`, `cond` still open) "
       "| proved: `linkTerm_of_corner` (at `π/n` the link term is `cos(π/n)`), `cos_sq_corner_le` (`cos²(π/n) ≤ 3/4` for `2 ≤ n ≤ 6`), `cos_sq_hexagon` (`cos²(π/6) = 3/4`, exactly the norm-3 contraction `kappa_of_three`), `three_quarters_lt_cos_sq_heptagon` (the corner `π/7` fails), `areaClassInput_of_corner` "
       "| the angle is the model's link angle, not their kernel's plaquette letter (`letterAngle`, at the cusp at their reference coupling); that the model's coupling can sit at a corner coupling is the renormalisation step, not proved |")
lines.insert(idx[0] + 1, row)
open('PLAN.md', 'w').write('\n'.join(lines))
readme = open('README.md').read()
anchor = "leaves G, with its rate per family, as it is.\n"
assert readme.count(anchor) == 1
para = ("\n**The skeleton's Part III: the steps at the mapped corners** (`ProofPath`, 2026-11-21, main session; Tom, after the reading that energy which cannot pass the photon channel disperses as heat or, if sufficient, reforms as a particle going back and forth: \"so only certain anngles are particles which are mapped\", \"and they should be the steps e.g. lette to words\", \"Yes, state it\"; no error, six warnings, one per named `sorry`; `scratch_proofpath/check_corner.out`, `axioms.out`). "
        "*The record it rests on:* an angle closes only at a rational part of a turn (\"The walk and phase closure\" above: 32 of 38,437 pairs); the letter is an angle at every coupling and at the triangle's corner `π/n` its square is `ladderS n` (`PlaquetteAngle.letterAngle`, `ladder_of_corner`); the class door at the area coupling asks only that the model's link term be no slower than the classes (`AreaClassInput`, `rate_eq_kappa_iff`). "
        "*Proved, no `sorry`:* `linkAngle` (`arccos` of a step's link term); `linkTerm_of_corner`; **`cos_sq_corner_le`** (`cos²(π/n) ≤ 3/4` for `2 ≤ n ≤ 6`); **`cos_sq_hexagon`** (`cos²(π/6) = 3/4`, exactly the contraction of a half-step family of norm 3, `kappa_of_three`); **`three_quarters_lt_cos_sq_heptagon`** (the corner `π/7` fails); **`areaClassInput_of_corner`**, door **`jointExistenceWithGap_of_corner`**. For the strong half-step the passing corners are the two- to six-fold ones and the hexagon is the edge. "
        "*Open:* **H′ `cornerClassInput`**: every family has, on a half-step family of norm 3 with the Ramanujan bound, a class model of its descent whose step's link angle is a corner `π/n`, `2 ≤ n ≤ 6`; terminal `jointExistenceWithGap_of_cornerPath`. It is at least as strong as `AreaClassInput` and so as `ClassBlockInput`: it fixes the model's coupling at a corner coupling, and the model itself (`proj`, `cond`) is as open as there. The angle is the model's link angle, not the plaquette letter of their kernel (`letterAngle`), which sits at the cusp at their reference coupling.\n")
readme = readme.replace(anchor, anchor + para, 1)
open('README.md', 'w').write(readme)
print('ok')
