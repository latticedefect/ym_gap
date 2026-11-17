"""The LMFDB lattices of levels 11 and 23 against Sage's Brandt modules.

Tom, 2026-11-17: "Yes, pull them" (the level-11 and level-23 lattices with their neighbours, from LMFDB through the
MCP connector). `lattices_level_11_23.json` holds what the connector returned. This script checks, with nothing
from the network:

1. each LMFDB lattice is the norm form of I_i conj(I_j) / (N(I_i) N(I_j)) for a pair (i <= j) of right ideal
   classes of a maximal order of the quaternion algebra ramified at p and infinity (Sage: BrandtModule(p));
2. the l-neighbours LMFDB lists for the lattice of the pair (i, j) are the lattices of the pairs (i', j') with
   B_l[i, i'] != 0 and B_l[j, j'] != 0, for the Brandt matrices B_l, l = 2, 3, 5.

Run from ym_gap: sage scratch_lmfdb/check.sage      (then delete the check.sage.py that Sage leaves)
"""
import json

data = json.load(open('scratch_lmfdb/lattices_level_11_23.json'))
rows = data['rows']

for p in (11, 23):
    B = BrandtModule(p)
    R = B.right_ideals()
    h = len(R)
    lm = [r for r in rows if r['level'] == p]
    print("== level %d: %d ideal classes (Sage), %d lattices in the genus (LMFDB) ==" % (p, h, len(lm)))
    forms = {}
    for r in lm:
        forms[r['label']] = QuadraticForm(matrix(ZZ, 4, 4, r['gram']))
    # the lattice of a pair of classes
    pair_label = {}
    for i in range(h):
        for j in range(i, h):
            IJ = R[i].multiply_by_conjugate(R[j])
            # Sage's gram_matrix of an ideal is twice the even form x -> 2 N(x), so divide by 2 N(I_i) N(I_j)
            G = IJ.gram_matrix() / (2 * R[i].norm() * R[j].norm())
            G = matrix(ZZ, G)
            assert G.det() == p**2 and all(G[k, k] % 2 == 0 for k in range(4))
            Q = QuadraticForm(G)
            match = [lab for lab, F in forms.items() if Q.is_globally_equivalent_to(F)]
            assert len(match) == 1, (p, i, j, match)
            pair_label[(i, j)] = match[0]
            rec = [r for r in lm if r['label'] == match[0]][0]
            print("   pair (%d, %d): LMFDB %s (minimum %d, kissing %d, automorphisms %s)" % (
                i, j, match[0], rec['minimum'], rec['kissing'], rec['aut_size']))
    assert sorted(pair_label.values()) == sorted(forms.keys()), "the pairs do not give every lattice exactly once"
    print("   every LMFDB lattice is the lattice of exactly one pair of classes: True")
    lab = lambda i, j: pair_label[(min(i, j), max(i, j))]
    for l in (2, 3, 5):
        T = B.hecke_matrix(l)
        ok = True
        for (i, j), L in pair_label.items():
            pred = sorted(set(lab(a, b) for a in range(h) for b in range(h) if T[i, a] != 0 and T[j, b] != 0))
            got = sorted([r for r in lm if r['label'] == L][0]['pneighbors'][str(l)])
            if pred != got:
                ok = False
                print("   l = %d, pair %s: predicted %s, LMFDB %s" % (l, (i, j), pred, got))
        print("   l = %d: Brandt matrix %s; LMFDB neighbours = pairs of Brandt neighbours: %s" % (l, T.rows(), ok))
