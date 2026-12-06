"""Exact shared-core conditioning with independent private digits after fixing t."""
from five import *
import ast
ranks={ast.literal_eval(s):sum(x[0] for x in r) for s,r in json.load(open('ranks.json')).items()}
def pair(a,b):return tuple(sorted((a,b)))
def minbad(L,a):
 x,y,z=(a[q] for q in L);k,l,m=(ranks[S] for S in combinations(L,2)); best=x*y*z
 for i in range(1,x+1):
  for j in range(1,y+1):
   v=i*j-k
   h=z if v<=0 else min(z,(l*j+m*i)//v)
   if h>=1:best=min(best,(x-i)*y*z+(y-j)*x*z+(z-h)*x*y)
 return F(best,x*y*z)
records=[]
for b in BASES:
 w=weights(b);a={q:q-(w[q,]*q).__floor__() for q in P};out=[]
 for U in combinations(P,5):
  for C in combinations(U,2):
   L=rem(U,C);M=prod(a[q] for q in C)-ranks[C];B=sum(F(ranks[pair(C[0],q)]*a[C[1]]+ranks[pair(C[1],q)]*a[C[0]]+ranks[tuple(sorted((*C,q)))],a[q]) for q in L)
   th=minbad(L,a);margin=th*M-B; good=M-(B/th).__floor__();assert good>0 and margin>0
   # complement: after the same singleton elimination, the remaining three groups of size two and one of size three have a union bound <1.
   T=rem(P,U);c=1-sum(F(ranks[S],prod(a[q] for q in S)) for S in sub(T,2));assert c>0
   out.append((margin,U,C,th,M,B,good,c))
   records.append(dict(base=b,U=U,C=C,alphabet=[a[q] for q in U],threshold=str(th),M=M,B=str(B),margin=str(margin),good=good,complement=str(c)))
 print(b,'pass',len(out),'worst',min(out),'min good cores',min(x[6] for x in out),'min complement',min(x[7] for x in out),'target',next(x for x in out if x[1:3]==((7,13,17,23,29),(7,13))),flush=True)
json.dump(records,open('conditional_receipts.json','w'),indent=2)
