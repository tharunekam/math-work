from itertools import combinations,permutations,product
from math import gcd
from pathlib import Path
import sys
h=int(sys.argv[1]); triples=[]
for a,b,c in combinations(range(1,h+1),3):
    if gcd(gcd(a,b),c)>1:continue
    for sb,sc in product((1,-1),repeat=2):
        t=(a,sb*b,sc*c)
        # When [1]G is a physical row, r>0 and [-2]G cannot have two
        # entries of its sign after normalization by L(G).
        if a==1 and -2 in t:continue
        triples.append(t)
work=[]
for i,a in enumerate(triples):
    for b in triples[i:]:
        for p in permutations(range(3)):
            bp=tuple(b[j] for j in p)
            if any(abs(x)==abs(y)==1 for x,y in zip(a,bp)):continue
            if a==b and p>tuple(p.index(k) for k in range(3)):continue
            if max(map(abs,a+bp))!=h:continue
            work.append(a+bp)
for v in work:print(*v)
