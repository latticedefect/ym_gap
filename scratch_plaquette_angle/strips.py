# Choose, for each coarse loop of 1+i+j, seven strips with pairing ±1 and pairwise disjoint coboundary supports.
# A certificate only: Lean checks every entry by decide.
import itertools, re, json, sys
out = open('scratch_plaquette_angle/loops_eval.out').read()
loops = []
for blk in re.findall(r'\[([^\[\]]*)\]', out):
    loops.append([(int(a), b == 'true') for a, b in re.findall(r'\((\d), (true|false)\)', blk)])
assert len(loops) == 6 and all(len(L) == 12 for L in loops)
base = (2, 2, 2, 2)
def layout(L):
    x = list(base); st = []
    for mu, neg in L:
        if not neg:
            st.append((tuple(x), mu, True)); x[mu] += 1
        else:
            x[mu] -= 1; st.append((tuple(x), mu, False))
    assert tuple(x) == base
    return st
def pairing(st, mu, nu, a, h, d):
    s = 0
    for y, i, fwd in st:
        if i == mu and y[mu] == a and h < y[nu] <= d:
            s += 1 if fwd else -1
    return s
planes = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
cert = []
for k, L in enumerate(loops):
    st = layout(L)
    assert all(0 <= c <= 6 for y, _, _ in st for c in y)
    cands = []
    for mu, nu in planes:
        for a in range(8):
            for h in range(8):
                for d in range(h + 1, 10):
                    if abs(pairing(st, mu, nu, a, h, d)) == 1:
                        cands.append((mu, nu, a, h, d))
    def disjoint(s, t):
        if (s[0], s[1]) != (t[0], t[1]): return True
        return s[2] != t[2] or not ({s[3], s[4]} & {t[3], t[4]})
    best = None
    def search(chosen, rest):
        global best
        if len(chosen) == 7:
            best = list(chosen); return True
        for idx, c in enumerate(rest):
            if all(disjoint(c, t) for t in chosen):
                if search(chosen + [c], rest[idx + 1:]): return True
        return False
    ok = search([], cands)
    print(k, 'found' if ok else 'NONE', best)
    if not ok: sys.exit(1)
    cert.append(best)
json.dump(cert, open('scratch_plaquette_angle/strips.json', 'w'))
