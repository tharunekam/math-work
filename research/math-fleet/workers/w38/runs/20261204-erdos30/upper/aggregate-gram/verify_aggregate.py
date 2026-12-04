from fractions import Fraction as F
from itertools import combinations, product
import json
import sympy as sp

receipt={"scope":"Finite exact diagnostics for the aggregate Gram argument; not a proof of a fourth-moment extension.","hypergeometric_cases":[],"pseudoinverse_cases":[],"laplacian_cases":[],"parameter_cases":[]}
for t,B,r in [(2,4,2),(2,5,2),(2,6,3),(3,4,2)]:
 n=t*B;p=F(r,B)
 blocks=[list(range(b*B,(b+1)*B)) for b in range(t)]
 choices=[list(combinations(bl,r)) for bl in blocks]
 samples=[set(sum((tuple(s) for s in pick),())) for pick in product(*choices)]
 den=len(samples)
 C=[[F(sum(i in A and j in A for A in samples),den)-p*p for j in range(n)] for i in range(n)]
 delta=F(r-1,B-2)-p
 assert delta==F(2*p-1,B-2)
 for d in range(1,n):
  edges=[(i,i+d) for i in range(n-d)]
  f=[sum(z in e for e in edges) for z in range(n)]
  inside=[e for e in edges if e[0]//B==e[1]//B]
  h=[sum(z in e for e in inside) for z in range(n)]
  counts=[sum(i in A and j in A for i,j in edges) for A in samples]
  R=F(sum(counts),den)
  b=[F(sum(c for A,c in zip(samples,counts) if z in A),den)-p*R for z in range(n)]
  rhs=[sum(C[z][j]*(p*f[j]+delta*h[j]) for j in range(n)) for z in range(n)]
  assert b==rhs
 receipt["hypergeometric_cases"].append({"t":t,"B":B,"r":r,"samples":den,"distances_checked":n-1,"all_exact":True})
for t,B,r in [(2,4,2),(3,4,2)]:
 n=t*B;p=sp.Rational(r,B);a=p*(1-p)/(B-1)
 C=sp.Matrix(n,n,lambda i,j:p*(1-p) if i==j else -a*max(sp.Rational(0),1-sp.Rational(min(abs(i-j),n-abs(i-j)),B)))
 J=sp.ones(n)/n
 Cp=(C+J).inv()-J
 assert C*Cp==sp.eye(n)-J
 assert Cp*sp.ones(n,1)==sp.zeros(n,1)
 receipt["pseudoinverse_cases"].append({"n":n,"rank":C.rank(),"exact_CCplus_equals_IminusJovern":True})
for v in [[F(1,10),F(1,8),F(1,20),F(3,40)],[F(1,4)]*4,[F(1,20),F(1,20),F(1,10)]]:
 S=sum(v);assert 2*max(v)<=S
 intervals=[];x=F(0)
 for a in v:intervals.append((x,x+a));x+=a
 W=[]
 for lo,hi in intervals:
  row=[]
  for low,high in intervals:
   row.append(sum(max(F(0),min(hi,high-S/2+j*S)-max(lo,low-S/2+j*S)) for j in [-1,0,1]))
  W.append(row)
 assert all(W[i][i]==0 and sum(W[i])==v[i] for i in range(len(v)))
 assert all(W[i][j]==W[j][i]>=0 for i in range(len(v)) for j in range(len(v)))
 for seed in range(4):
  z=[F((i*7+seed*3)%11-5) for i in range(len(v))]
  q=sum(v[i]*z[i]*z[i] for i in range(len(v)))-sum(W[i][j]*z[i]*z[j] for i in range(len(v)) for j in range(len(v)))
  energy=sum(W[i][j]*(z[i]-z[j])**2 for i in range(len(v)) for j in range(i+1,len(v)))
  assert q==energy>=0
 receipt["laplacian_cases"].append({"diagonal":[str(x) for x in v],"weights":[[str(x) for x in row] for row in W],"all_exact":True})
for t in [64,68,128,1000]:
 r=65536*t;B=t*r*(2*r-1)//2;p=F(r,B)
 check=p*p*t*t<=F(1,29491200)
 assert check
 receipt["parameter_cases"].append({"t":t,"p2t2":str(p*p*t*t),"required_upper":"1/29491200","passed":check})
print(json.dumps(receipt,indent=2))

