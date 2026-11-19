# eta(z)eta(23z) = (theta_{x^2+xy+6y^2} - theta_{2x^2+xy+3y^2})/2, against LMFDB 23.1.b.a (n <= 30)
import json
lm = json.load(open('scratch_theta23/pull_2026-11-19.json'))['forms']['23.1.b.a']
def r(Q, n, R=20): return sum(1 for x in range(-R, R+1) for y in range(-R, R+1) if Q(x, y) == n)
Q1 = lambda x, y: x*x + x*y + 6*y*y
Q2 = lambda x, y: 2*x*x + x*y + 3*y*y
bad = [n for n in range(1, 31) if r(Q1, n) - r(Q2, n) != 2 * lm[n-1]]
print("n <= 30 with 2 a_n != r_Q1 - r_Q2:", bad)
