# Integer vectors u, v orthogonal to n=(2,14,23), to each other, each of squared length 27^2:
# rows of a rational orthogonal 3x3 matrix with last row n/27.
n=(2,14,23); N=27*27
sols=[]
R=27
for a in range(-R,R+1):
  for b in range(-R,R+1):
    r=N-a*a-b*b
    if r<0: continue
    c=int(round(r**0.5))
    for cc in {c,-c}:
      if cc*cc==r and 2*a+14*b+23*cc==0: sols.append((a,b,cc))
for u in sols:
  for v in sols:
    if sum(x*y for x,y in zip(u,v))==0:
      print(u,v); raise SystemExit
print("none", len(sols))
