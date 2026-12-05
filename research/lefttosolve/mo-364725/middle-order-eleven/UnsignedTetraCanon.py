"""Canonicalization of signed-support exceptions and the complete tetra cycles."""
from collections import Counter, defaultdict
from itertools import permutations, product
import sys
def cone_basis(base):
    even=set()
    for t in base:
        for i in range(8):
            if t>>i&1:
                r=t^(1<<i)
                if r in even: even.remove(r)
                else: even.add(r)
    return tuple(sorted(list(base)+[256+r for r in even]))
def canonical(faces):
    vs=sorted(set(i for f in faces for i in range(9) if f>>i&1))
    degree={i:sum(f>>i&1 for f in faces) for i in vs}
    key=lambda i:(degree[i],tuple(sorted((degree[j],sum((f>>i&1) and (f>>j&1) for f in faces)) for j in vs if j!=i)))
    groups=defaultdict(list)
    for v in vs:groups[key(v)].append(v)
    groups=[groups[k] for k in sorted(groups)]
    best=None
    for order in product(*(permutations(g) for g in groups)):
        p={v:k for k,v in enumerate(sum(order,()))}
        cur=tuple(sorted(sum(1<<p[i] for i in vs if f>>i&1) for f in faces))
        if best is None or cur<best:best=cur
    return best
if __name__=="__main__":
    counter=Counter()
    for line in open(sys.argv[1]):
        w=line.split()
        if len(w)>5 and w[0]=="unsigned":
            faces=cone_basis(tuple(map(int,w[3:])))
            counter[canonical(faces)]+=1
    for c,n in sorted(counter.items()):print(n,*c)
