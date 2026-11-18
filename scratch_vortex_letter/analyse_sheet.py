"""The sheet defect on the exact Z2 tori (3D, scratch z2_vortex_letter_3d.out).

For q = 2 the twisted ratio is r = Z_1/Z = 1 - 2 Phi.  Winding the sheet's direction j by b = 2 (n_j -> 2 n_j):
  omega = b log r(n_j) - log r(2 n_j)     (the twist's own defect along the sheet less the trace's, VortexBlock)
  sheet = max(0, b log(1 - Phi) - log(1 - Phi'))   (W0 - W, the sheet defect of the no-flux trace)
compared with Phi (the step's size) and with the area letter ell^{n_i N}, ell = tanh(beta).
"""
import math, collections
rows = {}
for line in open('z2_vortex_letter_3d.out'):
    p = line.split()
    if len(p) != 7 or 'x' not in p[0]:
        continue
    try:
        ni, nj = map(int, p[0].split('x')); N = int(p[1]); beta = float(p[2]); phi = float(p[3])
    except ValueError:
        continue
    rows[(ni, nj, N, beta)] = phi
print("n_i  n_j->2n_j  N  beta    Phi(n_j)      Phi(2n_j)/(2Phi)   omega          W0-W          omega/Phi     ell^A")
out = []
for (ni, nj, N, beta), phi in sorted(rows.items()):
    key2 = (ni, 2 * nj, N, beta)
    if key2 not in rows:
        continue
    phi2 = rows[key2]
    r1, r2 = 1 - 2 * phi, 1 - 2 * phi2
    if r1 <= 0 or r2 <= 0:
        continue
    om = 2 * math.log(r1) - math.log(r2)
    sh = 2 * math.log(1 - phi) - math.log(1 - phi2)
    ellA = math.tanh(beta) ** (ni * N)
    out.append((ni, nj, N, beta, phi, phi2 / (2 * phi), om, sh, om / phi, ellA))
    print(f"{ni:3d}  {nj}->{2*nj}     {N:2d}  {beta:4.2f}  {phi:12.5e}  {phi2/(2*phi):10.6f}  {om:13.5e}  {sh:13.5e}  {om/phi:11.3e}  {ellA:10.3e}")
