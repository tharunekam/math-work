from fractions import Fraction as Q
from collections import defaultdict, Counter
from math import gcd
from itertools import combinations
from pathlib import Path
import json
P=[2,3,5,7,11,13,17,19,23,29,31,37,41,43]
H=36
total=0; double=0; maximum=0
for p,q in combinations(P,2):
    found=defaultdict(set)
    for a in range(H+1):
        for b in range(H+1):
            x,y=p**a,q**b
            for R in {Q(x*y), max(Q(x,y),Q(y,x))}:
                if R==1:continue
                for S in {Q(x*y),max(Q(x,y),Q(y,x))}:
                    if S==1:continue
                    if R==S:z=(R-1)/(R+1)
                    elif R==x*y:z=Q(abs(x-y),x*y+1)
                    else:z=Q(x*y-1,x+y)
                    if gcd(z.numerator*z.denominator,p*q)!=1:continue
                    found[(a%2,b%2,z)].add((R,S))
    counts=Counter(map(len,found.values()))
    assert max(counts)<=2
    double+=counts[2];maximum=max(maximum,max(counts));total+=len(found)
    if (p,q)==(2,3):
        assert found[(1,1,Q(1,5))]=={(Q(24),Q(8,3)),(Q(3,2),Q(3,2))}
examples=[(5,120,3,8),(20,30,4,6)]
assert all(k*l==600 and n*w==24 and Q(1,n)-Q(1,w)==Q(1,k)+Q(1,l) for k,l,n,w in examples)
r=dict(primes=P,max_exponent=H,prime_pairs=len(P)*(len(P)-1)//2,systems=total,two_orbits=double,max_orbits=maximum)
print(r);Path('balanced-replay.json').write_text(json.dumps(r,separators=(',',':'))+'\n')

