import re, sys, math
rows = {}
for line in open('z2_vortex_letter_3d.out'):
    m = re.match(r'^(\d+x\d+)\s+(\d+)\s+([\d.]+)\s+([\d.e+-]+)\s+([\d.e+-]+)\s+([\d.]+)\s+([\d.]+)', line)
    if m:
        dims, N, beta, p, la = m.group(1), int(m.group(2)), float(m.group(3)), float(m.group(4)), float(m.group(5))
        ni, nj = map(int, dims.split('x'))
        rows[(ni, nj, N, beta)] = (p, la)
print("SWAP TEST  Phi(n_i, n_j; N) vs Phi(N, n_j; n_i)")
done = set()
worst = 0.0
for (ni, nj, N, beta), (p, la) in sorted(rows.items()):
    key = (min(ni, N), max(ni, N), nj, beta)
    if ni != N and (N, nj, ni, beta) in rows and key not in done:
        done.add(key)
        q = rows[(N, nj, ni, beta)][0]
        rel = abs(p - q) / max(p, q)
        worst = max(worst, rel)
        if beta in (0.1, 0.5, 1.0):
            print(f"  n_j={nj} beta={beta}: Phi({ni},{nj};{N}) = {p:.10e}  Phi({N},{nj};{ni}) = {q:.10e}  rel diff {rel:.1e}")
print(f"  pairs tested: {len(done)}, worst relative difference {worst:.2e}")
print()
print("AREA LETTER  max over N of Phi/ell^(n_i N) and of Phi/(n_j ell^(n_i N)), per slice and beta")
for beta in sorted({k[3] for k in rows}):
    line = f"  beta={beta:4}:"
    for (ni, nj) in [(2,2),(3,2),(2,3),(4,2),(3,3),(2,4),(5,2),(4,3),(3,4),(6,2),(7,2)]:
        vals = [(p / la) for (a, b, N, bb), (p, la) in rows.items() if (a, b, bb) == (ni, nj, beta)]
        if vals:
            line += f"  {ni}x{nj}:{max(vals):.3g}"
    print(line)
print()
print("EFFECTIVE LETTER per cross-section plaquette, Phi^(1/(n_i N)) at the largest N, against tanh(beta)")
for beta in sorted({k[3] for k in rows}):
    line = f"  beta={beta:4} tanh={math.tanh(beta):.4f}:"
    for (ni, nj) in [(2,2),(3,3),(4,3),(7,2)]:
        Ns = [N for (a, b, N, bb) in rows if (a, b, bb) == (ni, nj, beta)]
        if Ns:
            N = max(Ns); p = rows[(ni, nj, N, beta)][0]
            line += f"  {ni}x{nj},N={N}: {p ** (1.0 / (ni * N)):.4f}"
    print(line)
