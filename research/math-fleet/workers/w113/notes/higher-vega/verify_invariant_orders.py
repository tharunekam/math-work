"""Replay a selector tree on arbitrary real orbit capacities of the original Vega16."""
from fractions import Fraction as F
from itertools import permutations
from math import gcd,lcm
from functools import reduce,lru_cache
from pathlib import Path
from hashlib import sha256
import json,lzma,base64
HERE=Path(__file__).parent
GRAPH_SHA='7285dde2a30fc356d89c9ac4322c94803600ab2aee9f5fc0e46697a63050f9a7'
ORBITS=((0,5),(1,4),(2,3),(6,7),(8,9,11,12),(10,13),(14,15))
rows=json.loads((HERE/'six-cuts-and-folds.json').read_bytes())['rows']
assert sha256((HERE/'six-cuts-and-folds.json').read_bytes()).hexdigest()==GRAPH_SHA
D=[int(row).bit_count() for row in rows]
def enumerate_group(mapping,free):
    if not free:
        yield tuple(mapping[i] for i in range(16))
        return
    domains=[]
    for i in set(range(16))-mapping.keys():
        choices=[j for j in free if D[i]==D[j] and all((rows[i]>>a^rows[j]>>b)&1==0 for a,b in mapping.items())]
        domains.append((len(choices),i,choices))
    _,i,choices=min(domains)
    for j in choices:yield from enumerate_group({**mapping,i:j},free-{j})
group=list(enumerate_group({},set(range(16))))
assert len(group)==4 and {tuple(sorted({g[i] for g in group})) for i in range(16)}==set(ORBITS)
def midpoint(a,b):
    aq=sum(a);bq=sum(b);d=lcm(aq,bq)
    c=[u*(d//aq)+v*(d//bq) for u,v in zip(a,b)]
    g=reduce(gcd,c)
    return tuple(t//g for t in c)
@lru_cache(maxsize=None)
def adjacency(x):return tuple(sum(x[j] for j in range(16) if rows[i]>>j&1) for i in range(16))
@lru_cache(maxsize=None)
def polar(x,y):return sum(a*b for a,b in zip(x,adjacency(y)))
def replay(path):
    cert=json.loads(lzma.decompress(base64.b64decode(path.read_bytes(),validate=True)))
    simplex=0;leaves=0;splits=0;checks=0;strict=0;globalC=None
    def walk(corners,tree):
        nonlocal leaves,splits,checks
        if isinstance(tree[0],str):
            _,i,j,left,right=tree;assert 0<=i<7 and 0<=j<7 and i!=j
            m=midpoint(corners[i],corners[j]);l=corners.copy();r=corners.copy();l[j]=m;r[i]=m;splits+=1
            return min(walk(l,left),walk(r,right))
        assert len(tree)==7
        pairs=[];floor_weights=[]
        for q,selector in zip(corners,tree):
            den=sum(q)
            if type(selector) is int:x=tuple(2*z*((selector>>i)&1) for i,z in enumerate(q))
            else:x=tuple(selector)
            assert len(x)==16 and sum(x)==den and all(type(a) is int and 0<=a<=2*b for a,b in zip(x,q))
            pairs.append((den,x))
        for i,(di,a) in enumerate(pairs):
            for dj,b in pairs[:i+1]:
                assert 25*polar(a,b)<=4*di*dj
                checks+=1
            minimum=min(corners[i])
            if minimum:
                margin=F(1,50)-F(polar(a,a),8*di**2)
                if margin==0:floor_weights.append(None)
                else:floor_weights.append(F(minimum,di)**2/margin)
        leaves+=1
        if None in floor_weights or not floor_weights:return F(0)
        return 1/sum(floor_weights)
    for i,p in enumerate(permutations(range(7))):
        key=str(i)
        if key not in cert:continue
        corners=[];occupied=set()
        for a in p:
            occupied.update(ORBITS[a]);corners.append(tuple(int(k in occupied) for k in range(16)))
        c=walk(corners,cert[key]);simplex+=1
        if c>0:
            strict+=1
            globalC=c if globalC is None else min(globalC,c)
    assert simplex==len(cert)
    return {'group_order':len(group),'orbits':ORBITS,'total_coordinate_orders':5040,'certified_coordinate_orders':simplex,'certified_subsimplexes':leaves,'bisected_edges':splits,'original_mixed_energy_controls':checks,'quantitatively_strict_orders':strict,'coefficient_of_minimum_weight_squared_on_strict_orders':str(globalC)}
if __name__=='__main__':print(json.dumps(replay(HERE/'invariant-order-selectors.json.xz.b64'),indent=2))
