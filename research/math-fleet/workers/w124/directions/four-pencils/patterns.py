"""Global and per-point profile capacities for two completed, disjoint STS sections."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import json, sys
from build import read_blocks

def group(p):
    return 0 if p<=13 else 1 if p<=26 else 2

def kind(b):
    return (sum(group(v)==0 for v in b),sum(group(v)==1 for v in b))

def limits(secants):
    typ=Counter(map(kind,secants))
    assert not typ[(3,3)] and sum(typ[i,j] for i,j in typ if i==3)==26 and sum(typ[i,j] for i,j in typ if j==3)==26
    a,b=typ[3,1],typ[1,3]
    total=dict(typ)
    total.update({(1,1):169-3*(a+b),(1,0):-78+3*a+2*b,(0,1):-78+2*a+3*b,(0,0):78-2*(a+b)})
    if min(total.values())<0:raise ValueError('inconsistent global profile')
    return total

def per_point(secants,totals):
    assert totals[0,0]==0
    cap={}
    for p in range(1,67):
        local=[r for r in secants if p in r]
        remaining=13-len(local)
        x_need=13-int(group(p)==0)-sum(sum(group(t)==0 and t!=p for t in r) for r in local)
        y_need=13-int(group(p)==1)-sum(sum(group(t)==1 and t!=p for t in r) for r in local)
        # For X and Y points the remaining rows all contain that point, so
        # their own group's contribution to the pair equations has been zeroed.
        x_rows=remaining if group(p)==0 else x_need
        y_rows=remaining if group(p)==1 else y_need
        cap[p]={(1,1):x_rows+y_rows-remaining,(1,0):remaining-y_rows,(0,1):remaining-x_rows}
    return cap


if __name__=='__main__':
    rows=read_blocks(Path(sys.argv[1]))
    sec=[r for r in rows if max(kind(r))==3]
    total=limits(sec); cap=per_point(sec,total)
    failures=[]
    for p in range(1,67):
        occ=Counter(kind(r) for r in rows if r not in sec and p in r)
        for t in set(occ)|set(cap[p]):
            if occ[t]>cap[p].get(t,0):failures.append([p,list(t),occ[t],cap[p].get(t,0)])
    print(json.dumps({'secant_rows':len(sec),'target_populations':{str(k):v for k,v in sorted(total.items())},'remaining_violations':failures},indent=2))
