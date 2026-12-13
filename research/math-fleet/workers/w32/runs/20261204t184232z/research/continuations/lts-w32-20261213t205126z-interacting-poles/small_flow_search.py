from itertools import combinations, product
from math import gcd,prod
from collections import Counter
import json
# Symmetry: center of first group at zero; doubled center gap C>0.
def kernel(ab):
    d=[a*b for a,b in ab]
    R=lambda i,j:prod(r-s for r in ab[i] for s in ab[j])
    v=[(d[1]-d[0])*(d[3]-d[2]),R(0,2),-R(0,3),-R(1,2),R(1,3),(d[1]-d[0])*(d[3]-d[2])]
    g=gcd(*v); return tuple(a//g for a in v)
def search(B):
    best={}; count=0
    for C in range(1,B+1):
        for a,b in combinations(range(1,B+1),2):
            A=((-a,a),(-b,b)); old={-a,a,-b,b}
            choices=[(v,C-v) for v in range(-B,(C-1)//2+1) if v not in old and C-v not in old]
            for p,q in combinations(choices,2):
                ab=A+(p,q); v=kernel(ab); count+=1
                m=max(map(abs,v)); k=min(v,tuple(-x for x in v))
                if m<=24 and k not in best: best[k]=ab
    return count,best
if __name__=='__main__':
    c,best=search(25)
    rows=sorted([(max(map(abs,v)),v,a) for v,a in best.items()])
    print(json.dumps(dict(scanned=c,unique=len(rows),minima=rows[:30]),separators=(',',':')))
