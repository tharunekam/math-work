from fractions import Fraction as F
from itertools import combinations
import json
def harmonic(N,seed):
 es=list(combinations(range(N),2));h={e:F((7*e[0]+11*e[1]+seed)%17-8) for e in es}
 s=[sum(v for e,v in h.items() if i in e) for i in range(N)];T=sum(s)
 u=[(x-T/(2*(N-1)))/(N-2) for x in s]
 f={e:h[e]-u[e[0]]-u[e[1]] for e in es}
 assert all(sum(v for e,v in f.items() if i in e)==0 for i in range(N))
 return f
out=[]
for n in [8,12,16,20]:
 N=n//2;f={}
 for color in [0,1]:
  for (a,b),v in harmonic(N,color).items():f[2*a+color,2*b+color]=v
 raw=[[F((3*a+5*b)%13-6) for b in range(N)] for a in range(N)]
 row=[sum(v) for v in raw];col=[sum(raw[a][b] for a in range(N)) for b in range(N)];total=sum(row)
 for a in range(N):
  for b in range(N):f[tuple(sorted((2*a,2*b+1)))]=raw[a][b]-row[a]/N-col[b]/N+total/(N*N)
 assert all(sum(v for e,v in f.items() if i in e and next(j for j in e if j!=i)%2==color)==0 for i in range(n) for color in [0,1])
 cf={Q:2*(f[Q[0],Q[1]]*f[Q[2],Q[3]]+f[Q[0],Q[2]]*f[Q[1],Q[3]]+f[Q[0],Q[3]]*f[Q[1],Q[2]]) for Q in combinations(range(n),4)}
 l1=F(0);rows=0
 for T in combinations(range(n),3):
  for color in [0,1]:
   actual=sum(cf[tuple(sorted(T+(x,)))] for x in range(n) if x%2==color and x not in T)
   rhs=F(0)
   for e in combinations(T,2):
    z=next(v for v in T if v not in e)
    rhs-=2*f[e]*sum(f[tuple(sorted((z,v)))] for v in T if v!=z and v%2==color)
   assert actual==rhs
   l1+=abs(actual);rows+=1
 norm=sum(v*v for v in f.values())
 assert l1<=4*(n-2)*norm
 out.append(dict(n=n,pair_coordinates=len(f),colored_margin_rows=rows,identity="all exact entries passed",l1_over_norm2=str(l1/norm),bound=4*(n-2)))
print(json.dumps(dict(scope="Exact checks of the color-refined quadratic-coface identity and its l1 bound; not a full pair-PSD verification.",cases=out),indent=2))
