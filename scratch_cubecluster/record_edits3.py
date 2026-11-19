"""Apply the comparison step's edits to the shared files: the working copies ('work') or HEAD's versions ('stage')."""
import subprocess, sys

EDITS = {
 "YMGap.lean": [
  ("import YMGap.MixedToSelected\n", "import YMGap.MixedToSelected\nimport YMGap.GroundCube\nimport YMGap.CubeSector\n"),
 ],
 "scripts/graph.py": [
  ("CubeGap MixedToSelected ReplicaArea", "CubeGap MixedToSelected GroundCube CubeSector ReplicaArea"),
 ],
 "README.md": [
  ("the `sorry` about the mixed state); no `sorry` |\n",
   "the `sorry` about the mixed state); no `sorry` |\n"
   "| `YMGap/GroundCube.lean` | on `MixedToSelected.lean`: **the vacua of the mixed theory are fixed by the cube**. Every phase gives a word and its image under a spatial signed permutation the same character (`character_act`: their `chosen` and each phase's `RealSpin.mirror`), so the difference `B` of the two slots has `‖BΩ‖² = ∫ |χₓ(B)|² dμ = 0` (their `Out.ground`): a spatial move does not change the ground part of a word's vector (`orth_plant_move`). **`ground_fixed`**: every ground vector of the mixed chamber is fixed by every spatial signed permutation (the cubic symmetry is not broken among the vacua; `VacuumUnique` stays open); no `sorry` |\n"
   "| `YMGap/CubeSector.lean` | on `GroundCube.lean`: **the gap of the mixed cube-invariant sector passes to the selected phase**. The gap inequality on a sector closed under the transfer contracts it (`contracts_of_gapAboveOn`); slab operators are covariant (`place_rep`), so on a ground vector the 48 moved slab operators are the images of one (`sum_place_ground`), and the selected correlation of the 48 images of a word converges at the sector's rate (`family_decay`, through a character bound on an abstract Hilbert space, `character_sum_bound`); the sums are dense in the selected cube-invariant sector (**`selected_fixed_contract`**, `cubeGap_of_gapAboveOn`). Door **`jointExistenceWithGap_of_mixedCubeGap`** from `MixedCubeGap` (open: the gap inequality on the cube-invariant vectors of the mixed theory); **`mixedCubeGap_of_oneScaleGap`**: weaker than `OneScaleGap`. Not yet: its lattice form (cube-symmetric tests) and line A's bridge from the A₁g part of the slice spectrum; no `sorry` |\n"),
 ],
 "PLAN.md": [
  ("| the `A₁g` gap itself (the channel of the lightest scalar); the mixed state |\n",
   "| the `A₁g` gap itself (the channel of the lightest scalar); from the mixed theory: R1ᵐᶜ |\n"
   "| R1ᵐᶜ | **The cube-invariant sector of the mixed theory** (2026-11-19) | `CubeSector.jointExistenceWithGap_of_mixedCubeGap` | `CubeSector.MixedCubeGap`: the gap inequality at some step with `κ < 1` on the vectors of the mixed chamber fixed by the 48 spatial signed permutations; nothing on the other sectors | the vacua of the mixed theory are cube-fixed (`GroundCube.ground_fixed`, from each phase's mirror invariance and their `Out.ground`), so the mixed cube-invariant gap passes to the selected one (`CubeSector.cubeGap_of_gapAboveOn`) and R1ᶜ's door applies; weaker than `OneScaleGap` (`mixedCubeGap_of_oneScaleGap`) | its lattice form (the lattice gap inequality on cube-symmetric tests: the cube's action on their past tests, covariance of their lattice pairs); line A's bridge on the A₁g part of the slice spectrum (row A4ᵒʰ) |\n"),
  ("\n| A5 | **the input (T8):**",
   "\n| A4ᵒʰ | **line A on the A₁g sector: the landing (2026-11-19, `GroundCube`, `CubeSector`; Tom: \"Line A on A₁g\").** Line A's chain ends in `LatticeGapAbove` ⟺ `GapAbove F.α.room` on every vector, because the lattice sees only the mixed state. Proved: the vacua of the mixed theory are fixed by the cube (`ground_fixed`), so the gap inequality on the mixed cube-invariant vectors alone passes to the selected phase and gives the terminal (`jointExistenceWithGap_of_mixedCubeGap`, row R1ᵐᶜ). So line A needs to deliver the gap only on cube-symmetric tests. Not yet: the lattice form of that inequality (the cube's action on their past tests and the covariance of their lattice pairs; their tori are cubic, F6), and the bridge from the A₁g part of the slice spectrum. The A₁g restriction reaches the ratio half of the bridge only: the thermal half (the excited part of the pairs at the own period) still runs over every state, since the trace at the period does | landing proved; lattice form and bridge open |\n| A5 | **the input (T8):**"),
 ],
}

def apply(text, path):
    for old, new in EDITS[path]:
        if text.count(old) != 1:
            sys.exit(f"{path}: pattern found {text.count(old)} times: {old[:80]!r}")
        text = text.replace(old, new)
    return text

mode = sys.argv[1]
for path in EDITS:
    if mode == "work":
        t = open(path).read()
        open(path, "w").write(apply(t, path))
    else:
        head = subprocess.run(["git", "show", f"HEAD:ym_gap/{path}"], capture_output=True, text=True, check=True).stdout
        new = apply(head, path)
        h = subprocess.run(["git", "hash-object", "-w", "--stdin"], input=new, capture_output=True, text=True, check=True).stdout.strip()
        subprocess.run(["git", "update-index", "--cacheinfo", f"100644,{h},ym_gap/{path}"], check=True)
        print("staged", path, h)
