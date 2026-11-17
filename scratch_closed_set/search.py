"""The smallest closed set of fine plaquettes on the fine loop of a coarse plaquette, half-step by 1 + i + j.

A set C of plaquettes of Z^4 is closed on a loop W (a set of links) when
  (i)  every link of W lies on a plaquette of C, and
  (ii) every link of a plaquette p of C lies on W or on another plaquette of C.
A plaquette of C with a link that fails (ii) drops out of the tilted Haar mean at every coupling
(SpatialCluster.tilt_haar_drop); a link of W that fails (i) makes the mean the Haar mean.

Run: python3 scratch_closed_set/search.py
"""
import itertools, sys

E = [(1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1)]
def add(x, y): return tuple(a+b for a, b in zip(x, y))
def sub(x, y): return tuple(a-b for a, b in zip(x, y))
def qmul(a, x):
    return (a[0]*x[0]-a[1]*x[1]-a[2]*x[2]-a[3]*x[3],
            a[0]*x[1]+a[1]*x[0]+a[2]*x[3]-a[3]*x[2],
            a[0]*x[2]-a[1]*x[3]+a[2]*x[0]+a[3]*x[1],
            a[0]*x[3]+a[1]*x[2]-a[2]*x[1]+a[3]*x[0])

def stair(v):
    out = []
    for mu in range(4):
        k = v[mu]
        out += [(mu, k >= 0)] * abs(k)
    return out

def path_word(x, p):
    w = []
    for (mu, fwd) in p:
        if fwd:
            w.append(((x, mu), True)); x = add(x, E[mu])
        else:
            x = sub(x, E[mu]); w.append(((x, mu), False))
    return w

def rev(w): return [(l, not s) for (l, s) in reversed(w)]

def quat_word(alpha, c):
    y, mu = c
    return path_word(qmul(alpha, y), stair(qmul(alpha, E[mu])))

def fine_word(alpha, gamma):
    out = []
    for (c, s) in gamma:
        w = quat_word(alpha, c)
        out += w if s else rev(w)
    return out

def plaquette(y, mu, nu):
    return [((y, mu), True), ((add(y, E[mu]), nu), True), ((add(y, E[nu]), mu), False), ((y, nu), False)]

def face_links(f):
    y, mu, nu = f
    return ((y, mu), (add(y, E[mu]), nu), (add(y, E[nu]), mu), (y, nu))

def around(l):
    x, mu = l
    out = []
    for nu in range(4):
        if nu == mu: continue
        a, b = (mu, nu) if mu < nu else (nu, mu)
        out.append((x, a, b))
        out.append((sub(x, E[nu]), a, b))
    return out

def reduce_word(w):
    """cancel backtracks, cyclically"""
    w = list(w)
    changed = True
    while changed and w:
        changed = False
        for i in range(len(w)):
            j = (i + 1) % len(w)
            if i != j and w[i][0] == w[j][0] and w[i][1] != w[j][1]:
                for k in sorted([i, j], reverse=True): del w[k]
                changed = True
                break
    return w

def deficient(C, W):
    cnt = {}
    for f in C:
        for l in face_links(f):
            cnt[l] = cnt.get(l, 0) + 1
    out = [l for l in W if l not in cnt]
    out += [l for l, n in cnt.items() if n == 1 and l not in W]
    return out

def search(W, depth):
    """all closed sets with at most `depth` plaquettes"""
    found = set()
    seen = set()
    def go(C):
        key = frozenset(C)
        if key in seen: return
        seen.add(key)
        D = deficient(C, W)
        if not D:
            if C: found.add(key)
            return
        if len(C) >= depth: return
        if len(D) > 4 * (depth - len(C)): return
        l = D[0]
        for f in around(l):
            if f not in C:
                go(C | {f})
    go(frozenset())
    return found

if __name__ == "__main__":
    alpha = (1, 1, 1, 0)
    for mu, nu in itertools.combinations(range(4), 2):
        w = fine_word(alpha, plaquette((0,0,0,0), mu, nu))
        links = [l for (l, s) in w]
        r = reduce_word(w)
        W = frozenset(l for (l, s) in r)
        print(f"plane ({mu},{nu}): word {len(w)} steps, {len(set(links))} links; reduced {len(r)} steps, {len(W)} links")
        a, b = qmul(alpha, E[mu]), qmul(alpha, E[nu])
        wedge = [a[i]*b[j] - a[j]*b[i] for i in range(4) for j in range(i+1, 4)]
        print("   a =", a, " b =", b, " a^b =", wedge, " sum |a^b| =", sum(abs(c) for c in wedge),
              " |a||b| =", "sqrt(%d)" % (sum(c*c for c in a) * sum(c*c for c in b)))
        for d in range(0, 12):
            S = search(W, d)
            if S:
                m = min(len(C) for C in S)
                mins = [C for C in S if len(C) == m]
                print(f"   smallest closed set: {m} plaquettes; {len(mins)} of that size")
                surfaces = 0
                for C in mins:
                    cnt = {}
                    for f in C:
                        for l in face_links(f): cnt[l] = cnt.get(l, 0) + 1
                    if all((cnt[l] == 1) if l in W else (cnt[l] == 2) for l in cnt): surfaces += 1
                print(f"   of these, surfaces (loop links on one plaquette, the others on two): {surfaces}")
                for C in sorted(mins, key=lambda C: sorted(C))[:3]:
                    print("     ", sorted(C))
                break
        else:
            print("   none up to 11")
