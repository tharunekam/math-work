"""Verify explicit independence certificates without any curve group arithmetic."""
from itertools import product
from math import gcd,isqrt
from pathlib import Path
import json

HERE=Path(__file__).resolve().parent
PAIRS={(1,2),(1,3),(1,4),(1,6),(1,12),(2,3),(3,4)}


def trim(v,p):
    v=[x%p for x in v]
    while v and not v[-1]:v.pop()
    return v


def remainder(a,b,p):
    a=trim(a,p);b=trim(b,p)
    while len(a)>=len(b):
        lead=a[-1]*pow(b[-1],-1,p)
        offset=len(a)-len(b)
        for j in range(len(b)):
            a[j+offset]=(a[j+offset]-lead*b[j])%p
        a=trim(a,p)
    return a


def good(f,p):
    if p<3 or any(p%k==0 for k in range(2,isqrt(p)+1)) or f[-1]%p==0:return False
    a=trim(f,p)
    b=trim([i*f[i] for i in range(1,len(f))],p)
    while b:a,b=b,remainder(a,b,p)
    return len(a)==1


def verify(data):
    a,b=data['a'],data['b']
    f=[9*b*b,16*a*b,0,-50*a*b,0,16*a*b,9*a*a]
    p=data['irreducible_reduction_prime']
    assert good(f,p)
    # Any reducible sextic has a monic factor of degree 1, 2, or 3.
    for deg in (1,2,3):
        for low in product(range(p),repeat=deg):
            assert remainder(f,[*low,1],p)
    points=data['selected_points']
    for t,q,z in points:
        assert q>0 and gcd(t,q)==1 and z*z==sum(v*t**j*q**(6-j) for j,v in enumerate(f))
    rr=data['rank_lower_bound']
    assert rr==len(points)
    rows=[]
    for w in data['character_witnesses']:
        p=w['prime'];u=w['root_1'];v=w['root_2']
        assert good(f,p) and (u-v)%p
        assert all(sum(c*pow(z,j,p) for j,c in enumerate(f))%p==0 for z in (u,v))
        out=[]
        for t,q,_ in points:
            e=(t-u*q)*(t-v*q)%p
            assert e
            # Deliberately use a square table instead of Euler's criterion.
            out.append(int(e not in {i*i%p for i in range(p)}))
        assert sum(v<<j for j,v in enumerate(out))==w['on_selected_points']
        rows.append(out)
    # Recompute independence by exhaustively testing every nonzero subset.
    for mask in range(1,2**rr):
        assert any(sum(v*((mask>>j)&1) for j,v in enumerate(row))%2 for row in rows)
    return rr


if __name__=='__main__':
    data=json.loads((HERE/'jacobian_rank_lower.json').read_text())
    assert len(data)==7 and {(x['a'],x['b']) for x in data}==PAIRS
    results=[dict(a=x['a'],b=x['b'],rank_lower_bound=verify(x)) for x in data]
    print(results)
    (HERE/'verify_jacobian_rank_lower.json').write_text(json.dumps(results,indent=2)+'\n')
