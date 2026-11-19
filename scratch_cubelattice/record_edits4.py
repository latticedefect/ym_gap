"""Apply the comparison step's edits to the shared files: the working copies ('work') or HEAD's versions ('stage')."""
import subprocess, sys

EDITS = {
 "YMGap.lean": [
  ("import YMGap.CubeSector\n", "import YMGap.CubeSector\nimport YMGap.CubeLattice\n"),
 ],
 "scripts/graph.py": [
  ("GroundCube CubeSector ReplicaArea", "GroundCube CubeSector CubeLattice ReplicaArea"),
 ],
 "README.md": [
  ("Not yet: its lattice form (cube-symmetric tests) and line A's bridge from the A₁g part of the slice spectrum; no `sorry` |\n",
   "Its lattice form is `CubeLattice.lean`; line A's bridge from the A₁g part of the slice spectrum is not written; no `sorry` |\n"
   "| `YMGap/CubeLattice.lean` | on `CubeSector.lean`: **the lattice form of the cube-invariant gap**. A test moved by a spatial signed permutation, in the limit's coordinates (`moveTest`: the function composed with `g⁻¹`, the tokens moved); its vector is the moved vector (`smearedVec_move`, a change of variables by the componentwise isometry, which preserves their volume). The vectors of peaked tests converge to the word's vector (`tendsto_smearedVec_bulb`, with an approximate identity at the peak), so smeared vectors are dense (`mem_closure_smeared`). `LatticeCubeGapAbove`: their lattice gap inequality, word for word, on the 48 images of every family of tests (`orbitTests`); no symmetry of the lattice is used. **`latticeCubeGapAbove_iff`**: on their construction it is the gap inequality on the mixed cube-invariant vectors. Door **`jointExistenceWithGap_of_latticeCubeGap`** from `LatticeCubeGap` (open); **`latticeCubeGap_of_oneScaleGap`**: weaker than `OneScaleGap`. Not written: line A's bridge to it from the A₁g part of the slice spectrum (that needs the lattice's own cube symmetry); no `sorry` |\n"),
 ],
 "PLAN.md": [
  ("its lattice form (the lattice gap inequality on cube-symmetric tests: the cube's action on their past tests, covariance of their lattice pairs); line A's bridge on the A₁g part of the slice spectrum (row A4ᵒʰ) |",
   "its lattice form is proved equivalent (`CubeLattice.latticeCubeGapAbove_iff`: their lattice gap inequality on the 48 images of every family of tests; door `jointExistenceWithGap_of_latticeCubeGap`, weaker than `OneScaleGap`); line A's bridge on the A₁g part of the slice spectrum (row A4ᵒʰ) |"),
  ("Not yet: the lattice form of that inequality (the cube's action on their past tests and the covariance of their lattice pairs; their tori are cubic, F6), and the bridge from the A₁g part of the slice spectrum.",
   "The lattice form is proved (2026-11-19, `CubeLattice`; Tom: \"Yes, lattice form\"): `LatticeCubeGapAbove`, their lattice inequality on the 48 images of every family of tests, moved in the limit's coordinates, is the mixed cube-invariant gap (`latticeCubeGapAbove_iff`), door `jointExistenceWithGap_of_latticeCubeGap`. So line A's target is now one lattice statement on cube-symmetric tests. Not yet: the bridge from the A₁g part of the slice spectrum, which needs the lattice's own cube symmetry (the moved tests sample moved cells; their tori are cubic, F6)."),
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
