"""Apply the comparison step's edits to the shared files: the working copies ('work') or HEAD's versions ('stage')."""
import subprocess, sys

EDITS = {
 "YMGap.lean": [
  ("import YMGap.CubeLattice\n", "import YMGap.CubeLattice\nimport YMGap.CubeBridge\n"),
 ],
 "scripts/graph.py": [
  ("CubeSector CubeLattice ReplicaArea", "CubeSector CubeLattice CubeBridge ReplicaArea"),
 ],
 "README.md": [
  ("Not written: line A's bridge to it from the A₁g part of the slice spectrum (that needs the lattice's own cube symmetry); no `sorry` |\n",
   "Line A's bridge to it is `CubeBridge.lean`; no `sorry` |\n"
   "| `YMGap/CubeBridge.lean` | on `CubeLattice.lean` and `SectorBridge.lean`: **line A's bridge on the A₁g sector**. Line A's T7b with the ratio asked only on the states the top row of the weights reaches (`gap_form_ge_reach`); a transfer form labelled by such a set (`CubeRep`, `CubeRep.gap`), for the orbit families (`LatticeCubeRep`). **`latticeCubeGapAbove_of_cubeSliceGap`**: the ratio on the labelled states and the vanishing excited part give `LatticeCubeGapAbove`. Door at one group **`jointExistenceWithGapAt_of_cubeSliceGapAt`** and at all, **`jointExistenceWithGap_of_cubeSliceGap`** (`FamilyCubeSliceGap`, open); line A's inputs and line A's start give it with every state labelled (`cubeSliceGapFamily_of_pairs`, **`cubeSliceGapAt_of_startAt`**), so it asks no more than line A. Open: the transfer form on a spectrum adapted to the cube (`A` the A₁g states; their family is covariant on the lattice, `LatticeFamily.oriented`, but a cube move need not permute their quadrature's tiles: sector kernels as in `SectorSum`); the thermal part is unchanged; no `sorry` |\n"),
 ],
 "PLAN.md": [
  ("line A's bridge on the A₁g part of the slice spectrum (row A4ᵒʰ) |",
   "line A's bridge: written as a door (`CubeBridge.jointExistenceWithGap_of_cubeSliceGap`, ratio only on the states the top row reaches; asks no more than line A's start); open: the cube-adapted transfer form (row A4ᵒʰ) |"),
  ("Not yet: the bridge from the A₁g part of the slice spectrum, which needs the lattice's own cube symmetry (the moved tests sample moved cells; their tori are cubic, F6).",
   "The bridge is written (2026-11-19, `CubeBridge`; Tom: \"Yes, the bridge\"): line A's T7b needs the ratio only on the states the top row of the weights reaches (`gap_form_ge_reach`); a transfer form labelled by such a set gives `LatticeCubeGapAbove` (`latticeCubeGapAbove_of_cubeSliceGap`), door `jointExistenceWithGap_of_cubeSliceGap` at every group and `jointExistenceWithGapAt_of_cubeSliceGapAt` at one; line A's start gives the input with every state labelled (`cubeSliceGapAt_of_startAt`). Not yet: the transfer form on a spectrum adapted to the cube, with the A₁g states labelled. Their family is covariant under lattice signed permutations with the limit's token action (`LatticeFamily.oriented`), so the orbit family's insertion commutes with the lattice cube; their transfer form diagonalises quadrature matrices of `heat` (`BrickPairs.brickQuad`), whose tiles a cube move (links permuted, some reversed) need not permute, so the cube sectors would need their own kernels and quadratures, as the flux sectors do (`SectorSum`)."),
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
