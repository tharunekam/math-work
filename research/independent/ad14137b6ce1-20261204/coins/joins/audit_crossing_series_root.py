"""Independent ternary-digit and scalar-series audit of the reset-block formula.

Does not import the reset-state, Fenwick, packed-coefficient or original
two-endpoint implementations. This is a mathematical computation audit.
"""
from collections import Counter, defaultdict
from hashlib import sha256
from itertools import product
from math import gcd
from pathlib import Path
import json

HERE=Path(__file__).resolve().parent


def signed_offers(width):
    offers=defaultdict(set)
    # Enumerate every ternary signed expansion through the possible leading
    # carry bit; the top digit may be zero or positive.
    for top in (0,1):
        for low in product((-1,0,1),repeat=width):
            value=(top<<width)+sum(digit*(1<<j) for j,digit in enumerate(low))
            if 0<=value<(1<<width):
                offers[value].add((top+low.count(1),low.count(-1)))
    assert len(offers)==1<<width
    return offers


def scalar_series(a,d,L):
    b=d-a
    # D=1/(1-z)+zD+AD+BD. Each token has positive width, so this
    # uncompressed ordinary recurrence is triangular in width.
    values={}
    result=[]
    for l in range(L+1):
        for p in range(L+1):
            for n in range(L+1):
                value=int(p==0 and n==0)+values.get((p,n,l-1),0)
                for i in range(1,p+1):
                    length=1+d*i//b
                    value+=values.get((p-i,n,l-length),0)
                for j in range(1,n+1):
                    length=(d*j+a-1)//a
                    value+=values.get((p,n-j,l-length),0)
                values[p,n,l]=value
        row=Counter({(0,0):1})
        for p in range(1,L+2):
            for n in range(L+1):
                value=values.get((p-1,n,l),0)-int(p==1 and n==0)
                assert value>=0
                if value:
                    row[p,n]=value
        assert sum(row.values())==1<<l
        result.append(row)
    return result


def main():
    L,den=8,16
    offers=[signed_offers(l) for l in range(L+1)]
    checked=0
    for d in range(2,den+1):
        for a in range(1,d):
            if gcd(a,d)!=1:
                continue
            series=scalar_series(a,d,L)
            for l in range(L+1):
                expected=Counter(min(pairs,key=lambda c:(a*c[0]+(d-a)*c[1],c[0]-c[1]))
                                 for pairs in offers[l].values())
                assert series[l]==expected,(a,d,l,series[l],expected)
                checked+=1
    paths=['crossing_block_series.py','verify_crossing_block_series.py',
           'crossing-block-series-audit.json','../algebra/RESET_BLOCK_CROSSINGS.md']
    result=dict(scope='independent exhaustive signed-digit / uncompressed series audit',
                root_verdict=None,accepted=True,complete_distribution_controls=checked,
                maximum_width=L,maximum_denominator=den,
                source_sha256=sha256(Path(__file__).read_bytes()).hexdigest(),
                inputs={p:sha256((HERE/p).read_bytes()).hexdigest() for p in paths})
    (HERE/'crossing-block-series-root-audit.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))


if __name__=='__main__':
    main()
