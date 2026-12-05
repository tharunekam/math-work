#!/usr/bin/env python3
"""Independent exact integer replay; no floating point, no primality oracle."""
from itertools import product
from math import prod
from fractions import Fraction
import json

CASES = [
    ("37-present", 22, 4428567, [11,13,31,37],
     [43,47,61,71,73],
     [0,43,103,571,61,4091,2417,26597,73,1627,3847,21163,2293,454211,178931,1968251],
     1055),
    ("43-present", 23, 8889777, [13,19,31,43],
     [47,61,71,103,113,127],
     [0,103,113,1481,61,2417,3533,15313,257,1117,9803,84967,10663,207947,1823543,40168621],
     1059),
]

def factor(n):
    out = {}
    d = 2
    while d*d <= n:
        while n % d == 0:
            out[d] = out.get(d,0)+1
            n //= d
        d += 1
    if n > 1: out[n] = out.get(n,0)+1
    return out

def ranks(floor, req, count):
    # Inductive necessary condition: every prime factor of r+1 outside
    # {2} U coeff primes must be a smaller residual support prime.
    seen = set()
    rejected = []
    for r in range(floor, 10000):
        if factor(r) != {r: 1}: continue
        ff = factor(r+1)
        invalid = [p for p in ff if p not in {2,3,*req} and p not in seen]
        if invalid or ff.get(3,0)>2 or any(ff.get(p,0)>1 for p in req):
            rejected.append((r,invalid,ff))
            continue
        seen.add(r)
        if len(seen) == count: return sorted(seen),rejected
    raise AssertionError("insufficient ranks")

def replay():
    rows=[]
    for name,shift,K,req,rank,mins,C in CASES:
        floor=38 if shift==22 else 44
        rr,rejected=ranks(floor,req,len(rank))
        assert rr==rank
        assert factor(K)=={3:3,**{p:1 for p in req}}
        assert C*(1<<shift)*2049 <= 1000*K*2048
        target=Fraction(K*(1<<256),(1<<shift)*((1<<256)+1))
        for n in range(1,len(rank)+1):
            survives=[]; relaxed_survives=0; best=Fraction(0)
            for assignment in product(range(n),repeat=4):
                masks=[0]*n
                for j,i in enumerate(assignment): masks[i] |= 1<<j
                lower=[max(rank[i],mins[masks[i]]) for i in range(n)]
                raw=Fraction(prod(r+1 for r in lower),prod(lower))
                if raw>=Fraction(C,1000): relaxed_survives+=1
                for i in range(1,n): lower[i]=max(lower[i],lower[i-1]+1)
                ratio=Fraction(prod(r+1 for r in lower),prod(lower))
                best=max(best,ratio)
                if ratio>=target:
                    survives.append({"assignment":assignment,"lower":lower,
                                     "ratio":str(ratio)})
            rows.append({"case":name,"n":n,"assignments":n**4,
                         "relaxed_survivors":relaxed_survives,
                         "ordered_survivors":len(survives),
                         "ordered_max_ratio":str(best),
                         "rank_exclusions":rejected,
                         "survivors":survives})
    assert all(r["relaxed_survivors"]==0 for r in rows
               if r["n"] <= (3 if r["case"]=="37-present" else 4))
    assert next(r for r in rows if r["case"]=="37-present" and r["n"]==4)["ordered_survivors"]==19
    assert next(r for r in rows if r["case"]=="43-present" and r["n"]==5)["ordered_survivors"]==12
    return rows

def scalar_modes():
    output=[]
    periods={11:10,13:12,19:18,31:10,37:36,43:14}
    residues={}
    for q,m in periods.items():
        assert m%2==0 and pow(2,m,q)==1
        residues[q]=[a for a in range(1,m,2) if (pow(2,a,q)+1)%q==0]
    assert residues=={11:[5],13:[],19:[9],31:[],37:[],43:[7]}
    assert pow(2,18,27)==1 and (2**9+1)%27==0
    for name,shift,K,req,rank,mins,C in CASES:
        n=3 if shift==22 else 4
        opts=[0] if shift==22 else [1,3]
        passed=[]
        for assignment in product(*[range(-1 if j in opts else 0,n) for j in range(4)]):
            masks=[0]*n
            for j,i in enumerate(assignment):
                if i>=0: masks[i] |= 1<<j
            lower=[max(rank[i],mins[masks[i]]) for i in range(n)]
            if 1000*prod(r+1 for r in lower) >= C*prod(lower):
                passed.append(assignment)
        if shift==22: assert not passed
        else:
            assert len(passed)==2 and all(a[1]==a[3]==-1 for a in passed)
            # If scalar supplies 19, it also supplies 27. No residual
            # successor can be divisible by 3. Only 61 is admissible
            # between 44 and 102: every other prime in this interval
            # has successor divisible by 3, 5, 7, 11, 17, 23, or 37.
            bans={3,5,7,11,17,23,37}
            admissible=[r for r in range(44,103) if factor(r)=={r:1}
                        and not any((r+1)%q==0 for q in bans)]
            assert admissible==[61]
            vector=[61,103,103,103]
            assert 1000*prod(r+1 for r in vector)<1059*prod(vector)
        output.append({"case":name,"size":n,"raw_survivors":passed,
                       "scalar19_rank_screen":shift==23})
    return {"odd_residues":residues,"cases":output}

if __name__ == "__main__":
    print(json.dumps({"all_successor_supply":replay(),"scalar_modes":scalar_modes()},indent=2))
