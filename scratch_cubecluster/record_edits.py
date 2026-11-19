"""Apply this step's edits to the shared files: both to the working copies and to HEAD's versions (for staging)."""
import subprocess, sys

EDITS = {
 "YMGap.lean": [
  ("import YMGap.CubeSchwarz\n", "import YMGap.CubeSchwarz\nimport YMGap.CubeCluster\nimport YMGap.CubeGap\n"),
 ],
 "scripts/graph.py": [
  ("CubeChessboard CubeSchwarz ReplicaArea", "CubeChessboard CubeSchwarz CubeCluster CubeGap ReplicaArea"),
 ],
 "README.md": [
  ("`v` the 48 copies. Open: the vacuum part of `v` as the copies separate (clustering of 48 groups), and the door from the cube-invariant gap; no `sorry` |\n",
   "`v` the 48 copies. The clustering and the door are in `CubeCluster.lean` and `CubeGap.lean`; no `sorry` |\n"
   "| `YMGap/CubeCluster.lean` | on `CubeSchwarz.lean`: **clustering of the 48 copies through their slab operators**. A slab followed by a future word moved forward and across is `place d Z ∘ e^{−tH} ∘ U_s` on the word's vector (`peel`). `e^{−tH} U_s ψ → ⟪Ω, ψ⟫Ω` uniformly in the translation (`tendsto_E_U`). A chain of slabs in time order, with offsets growing in time, tends to the product of the later groups' expectations times the first group's vector (**`chain_tendsto`**). The copies are put in time order by their rotation covariance, through the rational orthogonal map with time row `(2, 14, 23, 0)/27` (`qturn`); the 48 heights `(2, 14, 23)·g(3, 2, 1)` are distinct (`hZ_inj`, kernel). **`cube_cluster`**: 48 words moved to `a·g(3, 2, 1)` have expectation tending to the product of theirs as `a → ∞`; no `sorry` |\n"
   "| `YMGap/CubeGap.lean` | on `CubeCluster.lean`: **the gap of the cube-invariant sector gives the terminal**. For a real word (every token its own conjugate) the 48 copies' vector is cube-invariant (`act_confP_perm`, `cubeFixed_confP`). The chessboard, the gap (`CubeGap`, through `sector_bound`) and the clustering of the copies and of their time pairs give `‖e^{−NℓH}z‖² ≤ |⟪Ω, z⟫|² + (κ^{1/24})^N K` (**`real_bound`**). Every word is a sum of real words at the same points: their table is multilinear in the token values, so the vector is additive in each token (`plantW_cons_add`, **`split_real`**, `bound_all`). Door **`jointExistenceWithGap_of_selectedCubeGap`** from `SelectedCubeGap` (open: the gap on the `A₁g` sector of the selected phase). **`selectedCubeGap_of_selectedFullEvenGap`**: it is weaker than `ThreeMirrors.SelectedFullEvenGap`. Not compared with the `sorry`; no `sorry` |\n"),
 ],
 "PLAN.md": [
  ("open: the vacuum part of `v` as the copies separate (clustering of 48 groups, planned through their slab operators along a generic turned direction) and the door; the mixed state |\n",
   "the clustering and the door done (R1ᶜ); the mixed state |\n"
   "| R1ᶜ | **The cube-invariant sector of the selected phase** (2026-11-19) | `CubeGap.jointExistenceWithGap_of_selectedCubeGap` | `CubeGap.SelectedCubeGap`: one step of the selected phase's transfer contracts, by `κ < 1`, every vector fixed by the 48 signed permutations of the spatial cube and orthogonal to the vacuum (the `A₁g` sector); nothing on the other nine representations | every word decays at `κ^{1/24}` per step. The pieces: the chessboard (`CubeSchwarz`); the clustering of the 48 copies through their slab operators, turned into time order by `qturn` (`CubeCluster.cube_cluster`); the cube-invariance of a real word's copies; the split of every word into real words (`CubeGap.split_real`). Weaker than R1ᵉ³ (`selectedCubeGap_of_selectedFullEvenGap`) | the `A₁g` gap itself (the channel of the lightest scalar); the mixed state |\n"),
  ("door `jointExistenceWithGap_of_selectedFullEvenGap` (`SelectedFullEvenGap`, weaker again). Charge conjugation: no axiom of their table gives it |",
   "door `jointExistenceWithGap_of_selectedFullEvenGap` (`SelectedFullEvenGap`, weaker again). **The cube-invariant sector** (`DiagonalPositivity`, `CubeChessboard`, `CubeSchwarz`, `CubeCluster`, `CubeGap`): positivity across the six diagonal planes, the chessboard over the cube's walls, the clustering of the 48 copies; door `jointExistenceWithGap_of_selectedCubeGap` (`SelectedCubeGap`, weaker again). Charge conjugation: no axiom of their table gives it |"),
  ("  (R1ᵉ³). Next, the chessboard over the cube's nine planes, for the cube-invariant sector: positivity across the\n  diagonal plane `x₀ = x₁` is proved for the selected phase (`DiagonalPositivity.lean`). Charge conjugation is not an\n  axiom of their table.\n",
   "  (R1ᵉ³). Then the cube-invariant sector (`DiagonalPositivity`, `CubeChessboard`, `CubeSchwarz`, `CubeCluster`,\n  `CubeGap`): positivity across the six diagonal planes, the chessboard over the cube's walls, and the clustering of\n  the 48 copies through their slab operators give every word from the gap of the sector fixed by all 48 spatial\n  symmetries, door `jointExistenceWithGap_of_selectedCubeGap` (R1ᶜ). Charge conjugation is not an axiom of their\n  table.\n"),
 ],
}

def apply(text, path):
    for old, new in EDITS[path]:
        if text.count(old) != 1:
            sys.exit(f"{path}: pattern found {text.count(old)} times: {old[:80]!r}")
        text = text.replace(old, new)
    return text

mode = sys.argv[1]  # 'work' or 'stage'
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
