"""Count binary two-zero weight-four words by ratio shapes, and cross-check directly.

Run from an arbitrary working directory. No multiplicative invertibility of
the two fixed exponents modulo the field order is required.
"""
from collections import Counter
import importlib.util
import json
import math
from pathlib import Path


source=Path(__file__).resolve().parent.parent/'three-over-five'/'verify.py'
spec=importlib.util.spec_from_file_location('binary_field',source)
binary=importlib.util.module_from_spec(spec)
spec.loader.exec_module(binary)


def count(a,b,m,exp,log):
    n=2**m-1
    ga,gb=math.gcd(a,n),math.gcd(b,n)
    shapes,zero_a,zero_b=Counter(),Counter(),Counter()
    for j in range(1,n):
        aw=1^exp[(a*j)%n]
        bw=1^exp[(b*j)%n]
        if not aw:
            assert bw
            zero_a[log[bw]%gb]+=1
        elif not bw:
            zero_b[log[aw]%ga]+=1
        else:
            shapes[(b*log[aw]-a*log[bw])%n]+=1
    assert sum(zero_a.values())==ga-1 and sum(zero_b.values())==gb-1
    assert all(v%2==0 for v in shapes.values())
    ordinary=sum(v*(v-2) for v in shapes.values())
    boundary_a=gb*sum(v*v for v in zero_a.values())-2*(ga-1)
    boundary_b=ga*sum(v*v for v in zero_b.values())-2*(gb-1)
    all_orders=n*(ordinary+boundary_a+boundary_b)
    assert all_orders%24==0
    exact=all_orders//24
    if m<=9:
        # Independent count by summing collisions at all actual 2D syndromes.
        columns=[(exp[(a*j)%n] << m) | exp[(b*j)%n] for j in range(n)]
        assert len(set(columns))==n
        pairs=Counter(p^q for i,p in enumerate(columns) for q in columns[i+1:])
        total=sum(v*(v-1)//2 for v in pairs.values())
        assert total==3*exact
    return dict(m=m,a=a,b=b,A4=exact,ordinary_shape_pairs=ordinary,
                zero_a=boundary_a,zero_b=boundary_b,gcd_a=ga,gcd_b=gb,
                exhaustively_crosschecked=m<=9)


def main():
    pairs=[(3,5),(5,9),(5,13),(5,17),(7,19),(-3,5),(-5,7),(-5,9),
           (1,3),(-1,1),(1,1)]
    rows=[]
    for m in range(2,18):
        low=next(l for l in range(1,2**m,2) if binary.irreducible(m,l))
        exp,log=binary.tables(m,low)
        for a,b in pairs:
            rows.append(count(a,b,m,exp,log))
    print(json.dumps(rows,indent=2))


if __name__=='__main__':
    main()
