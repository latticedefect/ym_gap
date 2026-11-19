"""Apply the comparison step's edits to the shared files: the working copies ('work') or HEAD's versions ('stage')."""
import subprocess, sys

EDITS = {
 "YMGap.lean": [
  ("import YMGap.CubeGap\n", "import YMGap.CubeGap\nimport YMGap.MixedToSelected\n"),
 ],
 "scripts/graph.py": [
  ("CubeCluster CubeGap ReplicaArea", "CubeCluster CubeGap MixedToSelected ReplicaArea"),
 ],
 "README.md": [
  ("it is weaker than `ThreeMirrors.SelectedFullEvenGap`. Not compared with the `sorry`; no `sorry` |\n",
   "it is weaker than `ThreeMirrors.SelectedFullEvenGap`. Compared with the `sorry` in `MixedToSelected.lean`; no `sorry` |\n"
   "| `YMGap/MixedToSelected.lean` | on `CubeGap.lean` and `LossContraction.lean`: **the `sorry` against the cube-invariant gap**. The `sorry` contracts the mixed chamber off its ground space; through their characters of the compressed slab operators (`atom_sandwich_sub_le`) every future word of the selected chamber decays (`selected_plant_decay`); the planted vectors are dense, so one step contracts everything off the selected ground space (`contracts_off_ground_of_plants`), which is the vacuum's line (their `heat`): **`selectedGap_of_mixedLossContraction`**, the gap of the whole selected phase. **`selectedCubeGapRead_of_wordLossContraction`**: the `sorry` implies the cube-invariant gap on every family with a reader (`SelectedCubeGapRead`); `SelectedCubeGap` implies it too, and it is a door (**`jointExistenceWithGap_of_selectedCubeGapRead`**). The converse is not shown (the cube gap is about the selected phase, the `sorry` about the mixed state); no `sorry` |\n"),
 ],
 "PLAN.md": [
  ("(`ParitySwap`: door `wordLossContraction_of_sectors`, not weaker) ",
   "(`ParitySwap`: door `wordLossContraction_of_sectors`, not weaker); the `sorry` gives the gap of the whole selected phase (`MixedToSelected.selectedGapRead_of_wordLossContraction`), so it implies R1ᶜ's input on every family with a reader (`selectedCubeGapRead_of_wordLossContraction`) "),
  ("Weaker than R1ᵉ³ (`selectedCubeGap_of_selectedFullEvenGap`) |",
   "Weaker than R1ᵉ³ (`selectedCubeGap_of_selectedFullEvenGap`). In its reader form (`MixedToSelected.SelectedCubeGapRead`, a door: `jointExistenceWithGap_of_selectedCubeGapRead`) it is implied by the `sorry` (`selectedCubeGapRead_of_wordLossContraction`) |"),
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
