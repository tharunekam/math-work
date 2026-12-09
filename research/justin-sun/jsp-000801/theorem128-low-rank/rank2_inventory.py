#!/usr/bin/env python3
"""Independent finite plane inventory, using exhaustive signed rows and Pluecker parity."""
from itertools import product,combinations
from math import gcd
from collections import defaultdict
import sys
P=list(combinations(range(6),2))
def wedge(r,s):
    v=tuple(r[i]*s[j]-r[j]*s[i] for i,j in P);g=gcd(*v)
    if not g:return None
    return tuple(x//g*(1 if next(y for y in v if y)>0 else -1) for x in v)
def odd(w):
    p=dict(zip(P,w));p.update({(j,i):-x for (i,j),x in zip(P,w)})
    a,b=next((i,j) for i,j in P if p[i,j]%2)
    free=[i for i in range(6) if i not in (a,b)]
    return sum(p[b,i] for i in free)%2==1 and sum(p[a,i] for i in free)%2==1

def main():
    # Generate a second row up to overall sign and orbit under stabilizer of first.
    signed=[s for s in product(range(-3,4),repeat=6) if max(map(abs,s))>=2 and sum(s)%2==0 and gcd(*s)==1 and next(x for x in s if x)>0]
    first=sorted({tuple(sorted(map(abs,s))) for s in signed})
    allw=set();n=0
    for r in first:
        blocks=defaultdict(list)
        for i,x in enumerate(r):blocks[x].append(i)
        seen=set()
        def normalize(s):
            return tuple(y for k,block in sorted(blocks.items()) for y in sorted(abs(s[i]) if k==0 else s[i] for i in block))
        for s in signed:
            a=normalize(s);b=normalize(tuple(-x for x in s));s=min(a,b)
            if s in seen:continue
            seen.add(s);w=wedge(r,s)
            if w is None:continue
            n+=1;allw.add(w)
    oddw=sorted(w for w in allw if odd(w))
    with open(sys.argv[1],'w') as f:
        for w in oddw:f.write(' '.join(map(str,w))+'\n')
    print('first_rows',len(first),'primitive_projective_rows',len(signed),'pair_presentations',n,'unique_planes',len(allw),'odd_feasible_planes',len(oddw))
if __name__=='__main__':main()
