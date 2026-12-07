"""Exact stress checks with varying counts of singleton and four-cycle blocks and unequal outside parts."""
from random import Random
from collections import Counter
from itertools import combinations
import json
rng=Random(712)
cases=Counter();minimum=None
for squares in range(7):
    for extra_parts in range(1,8):
        for trial in range(12):
            vertices=[];components=[];mass=[];part=[];squaresets=[]
            def vertex(p):
                i=len(mass);part.append(p);mass.append(rng.randrange(9));return i
            for m in range(squares+4):
                if m<squares:
                    blocks=[[vertex(j%2)for _ in range(1+rng.randrange(3))]for j in range(4)]
                    components.append([i for B in blocks for i in B]);squaresets.append(blocks)
                else:components.append([vertex(rng.randrange(2))])
            for k in range(extra_parts):
                for _ in range(1+rng.randrange(4)):vertex(k+2)
            T=sum(mass)
            if not T:continue
            rank={i:j for j,C in enumerate(components)for i in C}
            inner={v:(j,k)for j,sets in enumerate(squaresets)for k,B in enumerate(sets)for v in B}
            arbitrary=[rng.random()for _ in mass]
            out=[0]*len(mass)
            for i,j in combinations(range(len(mass)),2):
                if part[i]==part[j]:continue
                if max(part[i],part[j])<2:
                    if rank[i]!=rank[j]:ij=rank[i]<rank[j]
                    else:
                        s,k=inner[i];z,l=inner[j];assert z==s
                        ij=(k+1)%4==l
                else:ij=arbitrary[i]<arbitrary[j]
                if ij:out[i]+=mass[j]
                else:out[j]+=mass[i]
            sides=Counter()
            for c,w in zip(part,mass):sides[c]+=w
            miss=0
            for blocks in squaresets:
                S=[sum(mass[i]for i in b)for b in blocks]
                miss+=min(a*b*c for a,b,c in combinations(S,3))
            Vnum=sum(w*(3*o-T)**2 for w,o in zip(mass,out))
            Dnum=T**3-sum(s**3 for s in sides.values())-3*sum(w*o**2 for w,o in zip(mass,out))-6*miss
            surplus=20*T**3-36*Dnum-3*Vnum-162*miss
            assert surplus>=0
            cases[(squares,extra_parts)]+=1
            minimum=surplus if minimum is None else min(minimum,surplus)
print(json.dumps(dict(seed=712,square_block_counts=list(range(7)),extra_part_counts=list(range(1,8)),trials=sum(cases.values()),smallest_integer_surplus=minimum),indent=2))
