"""Original signed last-layer graph certificate using only first-column multiplicities."""
from collections import Counter,defaultdict
from functools import lru_cache
from itertools import product
from math import gcd
from pathlib import Path
import json

DATA=Path(__file__).resolve().parents[1]/'enumeration'
FILES=[
    'odd-terminal-above-24-549-633.jsonl','odd-terminal-above-24-659-729.jsonl',
    'odd-terminal-above-24-733-823.jsonl','odd-terminal-above-24-833-867.jsonl',
    'odd-terminal-above-24-871-973.jsonl','odd-terminal-above-24-981-993.jsonl',
    'projective-compact-343-529-challenge.jsonl','projective-compact-531-1021-challenge-a.jsonl',
    'projective-compact-531-1021-challenge-b.jsonl','terminal-bulk-203-337-challenge.jsonl',
    'terminal-bulk-3-199.jsonl'
]


def unmatched(neighborhoods):
    owner={}
    def add(copy,seen):
        for target in neighborhoods[copy//2]:
            if target in seen:
                continue
            seen.add(target)
            if target not in owner or add(owner[target],seen):
                owner[target]=copy
                return True
        return False
    return sum(not add(copy,set()) for copy in range(2*len(neighborhoods)))


def translation_debt(points,n,step,excluded):
    edges=[]
    for x,y in points:
        candidates={((x+u)%n,(y+v)%n) for u,v in ((0,0),(step,0),(-step,0),(0,step),(0,-step))}
        edges.append([q for q in candidates if not excluded(*q)])
    return unmatched(edges)


@lru_cache(None)
def seven_margins(counts):
    """Worst corner deficiency for every support with the given seven marginals."""
    E=range(-3,4)
    orbits=[]
    seen=set()
    for a,b in product(E,repeat=2):
        if (a,b) in seen:
            continue
        orbit={(a,b),(b,a),(-a,-b),(-b,-a)}
        orbits.append(orbit)
        seen.update(orbit)
    assert len(orbits)==16
    remaining=list(counts)
    points=[]
    feasible=worst=0
    def visit(i):
        nonlocal feasible,worst
        if i==len(orbits):
            if not any(remaining):
                feasible+=1
                corner=[(x,y) for x,y in points if x and y]
                individual=translation_debt(corner,19,1,lambda x,y:not x or not y)
                worst=max(worst,individual)
            return
        visit(i+1)
        orbit=orbits[i]
        for x,_ in orbit:
            remaining[x+3]-=1
        if min(remaining)>=0:
            points.extend(orbit)
            visit(i+1)
            del points[-len(orbit):]
        for x,_ in orbit:
            remaining[x+3]+=1
    visit(0)
    assert feasible>0
    return worst,feasible


def certificate(n,columns):
    W=defaultdict(Counter)
    for (a,c),mass in columns.items():
        W[c][a]+=mass
    paid=loss=old_loss=0
    seen=set()
    audited=[]
    rowtypes=Counter()
    def evaluate(c,mode,refine=False):
        lab=set(W[c])
        if mode=='corner':
            raw=translation_debt(product(lab-{0},repeat=2),n,c,lambda a,d:not a or not d)
            if raw and refine:
                inv=pow(c,-1,n)
                normalized={a*inv%n:v for a,v in W[c].items()}
                if set(normalized)=={i%n for i in range(-3,4)}:
                    counts=tuple(normalized[i%n] for i in range(-3,4))
                    value,feasible=seven_margins(counts)
                    audited.append((c,counts,feasible))
                    return min(raw,value)
            return raw
        def reserved(a,d):
            if mode=='marked':
                return not a
            if mode=='axes':
                return not a or not d
            return False
        return translation_debt(product(lab,repeat=2),n,c,reserved)
    for c in range(1,n):
        if c in seen:
            continue
        if gcd(c,n)>1:
            for mass in W[c].values():
                rowtypes[mass]+=1
                # A right-translation row is an n-cycle. Every one- or two-point subset doubles.
                if mass>2:
                    raise ValueError(f'uncovered nonunit row n={n}, c={c}, population={mass}')
            continue
        d=pow(c,-1,n)
        if d in (c,n-c):
            z=evaluate(c,'marked')
            loss+=z
            old_loss+=z
            continue
        quartet=[c,n-c,d,n-d]
        seen.update(quartet)
        k=W[0][c]
        assert all(W[0][s]==k for s in quartet)
        if k:
            paid+=4*(min(n,k+4)-1)
            z=sum(evaluate(s,'axes') for s in quartet)
            loss+=z
            old_loss+=z
        else:
            plain=[evaluate(s,'plain') for s in quartet]
            def choose(corner):
                return min(sum(plain),sum(corner[:2]+plain[2:]),sum(plain[:2]+corner[2:]))
            original=choose([evaluate(s,'corner') for s in quartet])
            old_loss+=original
            if original:
                loss+=choose([evaluate(s,'corner',True) for s in quartet])
            else:
                loss+=original
    return paid-loss,paid-old_loss,audited,rowtypes


def main():
    levels={}
    for name in FILES:
        for line in (DATA/name).read_text().splitlines():
            r=json.loads(line)
            n=r['n']
            if n<5 or n%2==0:
                continue
            assert len(r['matrices'])==r['terminal']
            columns=Counter((a,c) for a,_,c,_ in r['matrices'])
            if n in levels:
                assert levels[n]==columns
            levels[n]=columns
    original=[]
    refinements=[]
    rowtypes=Counter()
    for n,columns in sorted(levels.items()):
        slack,old_slack,candidates,counts=certificate(n,columns)
        assert slack>=0,(n,slack)
        if old_slack<0:
            original.append((n,old_slack))
        if candidates:
            refinements.append((n,candidates))
        rowtypes.update(counts)
    assert len(levels)==187 and original==[(21,-24),(39,-24),(1007,-24)]
    assert rowtypes=={1:700,2:88}
    print(json.dumps(dict(odd_levels=len(levels),coarse_passed=len(levels)-len(original),
                          residuals=original,refinements=refinements,nonunit_row_counts=rowtypes)))


if __name__=='__main__':
    main()
