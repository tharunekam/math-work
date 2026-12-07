"""Replay ordinary dense-prefix identity and exhaustive small matching probabilities."""
from fractions import Fraction
from hashlib import sha256
from itertools import combinations, product
from pathlib import Path
from random import Random
import json
import math


def strata(start, stop, length):
    blocks=[]
    b=start
    while b <= stop:
        size=length(b)
        blocks.append(range(b,b+size))
        b+=size
    return blocks


def main_case(x, stop, seed):
    rng=Random(seed)
    blocks=strata(x+1,stop,lambda b:max(1,math.floor(2*x/math.log(b))))
    b=sorted(rng.choice(block) for block in blocks)
    full=set(range(x+1)).union(b)
    sparse=set(b)
    field=[]
    max_mixed_error=0
    max_sparse=0
    for n in range(3*x,stop+1):
        direct=sum(n-a in full for a in full)
        cross=2*sum(n-x<=t<=n for t in b)
        self_sparse=sum(n-t in sparse for t in sparse)
        assert direct == cross+self_sparse
        max_mixed_error=max(max_mixed_error,abs(cross-math.log(n)))
        max_sparse=max(max_sparse,self_sparse)
        field.append(direct)
    return dict(X=x,U=stop,seed=seed,targets=len(field),strata=len(blocks),
                ordered_max_sparse=max_sparse,min_total=min(field),max_total=max(field),
                max_mixed_error_ceil=math.ceil(max_mixed_error))


def matching_case():
    blocks=[range(start,start+3) for start in range(7,22,3)]
    checked=0
    maxima={}
    for n in range(14,43):
        edges=[]
        for i,j in combinations(range(len(blocks)),2):
            pairs=sum(a+b==n for a in blocks[i] for b in blocks[j])
            if pairs:
                edges.append((i,j,Fraction(pairs,len(blocks[i])*len(blocks[j]))))
        mean=sum((p for _,_,p in edges),Fraction(0))
        moments=[0]*3
        choices=0
        for points in product(*blocks):
            active=[(i,j) for i,j,_ in edges if points[i]+points[j]==n]
            assert len({i for pair in active for i in pair})==2*len(active)
            for k in (1,2):
                moments[k]+=math.comb(len(active),k)
            choices+=1
        for k in (1,2):
            exact=Fraction(moments[k],choices)
            predicted=sum((math.prod(e[2] for e in es) for es in combinations(edges,k)
                           if len({i for e in es for i in e[:2]})==2*k),Fraction(0))
            assert exact == predicted
            assert exact <= mean**k/math.factorial(k)
            maxima[k]=max(maxima.get(k,Fraction(0)),exact)
        checked+=choices
    return dict(strata=len(blocks),selections_per_target=3**len(blocks),
                target_selection_pairs=checked,max_moments={k:str(v) for k,v in maxima.items()})


if __name__=="__main__":
    rows=[main_case(180,3500,1903),main_case(400,8500,4213),main_case(750,15000,7117)]
    print(json.dumps(dict(script_sha256=sha256(Path(__file__).read_bytes()).hexdigest(),
                          identity_cases=rows,matching_exhaustion=matching_case()),indent=2))
