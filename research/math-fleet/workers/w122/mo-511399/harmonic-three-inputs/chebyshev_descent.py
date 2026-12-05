from itertools import combinations
from math import gcd,prod
from sympy import factorint
from rank_bounds import insert,local,symbol
import json

def bound(roots):
    e=sorted(roots,reverse=True)
    support=[set(factorint(abs(prod(v-w for w in e if w!=v)))) for v in e]
    S=[-1]+sorted(set.union(*support))
    n=len(S)
    rows={}
    for j,p in enumerate(S[1:],1):
        if p not in support[0]:insert(rows,1<<j)
        if p not in support[1]:insert(rows,1<<(n+j))
        if p not in support[2]:insert(rows,(1<<j)|(1<<(n+j)))
    insert(rows,1|(1<<n))
    places=[]
    for p in sorted({2,*S[1:]}):
        dims,im,count=local(e,p)
        cols=[symbol(s,p) for s in S]
        cols+=[v<<dims for v in cols]
        for a in range(1<<(2*dims)):
            if all((a&v).bit_count()%2==0 for v in im):
                insert(rows,sum(((a&v).bit_count()%2)<<j for j,v in enumerate(cols)))
        places.append([p,im,count])
    return dict(roots=e,support=S,places=places,rankBound=2*n-len(rows)-2)

if __name__=='__main__':
    rs=[4*1207704789,-4*12929579667,1182350943]
    g=gcd(abs(rs[1]-rs[0]),abs(rs[2]-rs[0]))
    sq=prod(p**(2*(m//2)) for p,m in factorint(g).items())
    roots=[(v-rs[0])//sq for v in rs]
    print(json.dumps(bound(roots)))
