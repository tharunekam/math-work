from sympy import primerange,n_order,factorint,primitive_root
from fractions import Fraction
from collections import defaultdict
from math import lcm
import sys
Y=int(sys.argv[1])

def exact(p,H,J):
    H,J=sorted((H,J))
    if H==1: return 1
    g=int(primitive_root(p)); A=[pow(g,k*((p-1)//H),p) for k in range(H)]
    # classes of nonzero squares modulo subgroup of order J; others marked -1
    cls=[-1]*p; x=1; g2=g*g%p; C=(p-1)//(2*J)
    for i in range((p-1)//2):
        cls[x]=i%C; x=x*g2%p
    mx=0; n=1
    for i in range((p-1)//H):
        counts={}
        for a in A:
            c=cls[(n-a)%p]
            if c>=0:
                counts[c]=counts.get(c,0)+1
                mx=max(mx,counts[c])
        n=n*g%p
    return mx

rows=[]; rough=defaultdict(Fraction)
for p in primerange(7,Y+1):
    if p%4!=3:continue
    h=int(n_order(9,p)); j=int(n_order(25,p));q=max(factorint(lcm(h,j)));H=q**factorint(h).get(q,0);J=q**factorint(j).get(q,0)
    f=Fraction(1,h if q==3 else max(H,J));rough[q]+=f;rows.append((p,h,j,q,H,J,f))
# use exact only in q blocks with rough >= 3/4
G=defaultdict(Fraction); counts=defaultdict(int); actual=[]
for p,h,j,q,H,J,f in rows:
    if q!=3 and rough[q]>=Fraction(3,4):
        m=exact(p,H,J); f=Fraction(m,H*J);counts[q]+=1
    G[q]+=f;actual.append((p,h,j,q,H,J,f))
print('Y',Y,'prime count',len(rows),'groups',len(G),'exact computations',sum(counts.values()),flush=True)
print('bad',[(q,str(v)) for q,v in sorted(G.items()) if v>=1],flush=True)
print('largest',[(q,str(v),float(v)) for q,v in sorted(G.items(),key=lambda x:x[1],reverse=True)[:15]],flush=True)
print('rough max',max(rough.values()),'q_max',max(G),flush=True)
