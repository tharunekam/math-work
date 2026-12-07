"""Reconstruct the size-53 dual with named variables and exact integer arithmetic."""
import collections
import gzip
import hashlib
import json
from pathlib import Path
import sys

N = 328
X = lambda a: ("member", a)
Z = lambda s, r: ("site", s, r)
D = lambda h: ("positive_diff", h)
E = lambda h: ("squared_diff", h)
EQUAL = {"card", "one", "parity", "mass", "dmass", "odd", "m1", "m2"}

def verify(path):
    source = path.read_bytes()
    cert = json.loads(gzip.decompress(source))
    k = cert["k"]
    q = cert["denominator"]
    assert k == 53 and type(q) is int and q > 0
    assert cert["known"] == [0, 1] and cert["excluded"] == []
    boxes = {X(a): (int(a <= 1), 1) for a in range(N+1)}
    values = [[] for _ in range(2*N+1)]
    residual = collections.defaultdict(int)
    for s, allowed in enumerate(values):
        for r in range(min(7, s+1, 2*N+1-s) + 1):
            if (s <= N and r == 0) or (s % 2 == 1 and r % 2 == 1): continue
            if s == 0 and r != 1 or s == 1 and r != 2 or s == 2 and r % 2 == 0: continue
            allowed.append(r)
            boxes[Z(s,r)] = (0, 1)
            residual[Z(s,r)] = -q*r*r
    for h in range(1,N+1):
        size = min(k,N-h+1)
        boxes[D(h)] = (0,size)
        boxes[E(h)] = (0,size*size)
        residual[E(h)] = 2*q
    sum_pairs = collections.defaultdict(list)
    diff_pairs = collections.defaultdict(list)
    for a in range(N+1):
        for b in range(a,N+1):
            sum_pairs[a+b].append((a,b,1 if a==b else 2))
            if a!=b: diff_pairs[b-a].append((a,b,1))
    F = cert["five"]["F"]
    W = cert["five"]["W"]
    L = cert["five"]["L"]
    t = cert["five"]["t"]
    five_delta = cert["five"]["delta"]
    assert len(F)==329 and len(L)==657 and len(W)==329 and all(len(row)==5 for row in F)
    assert all(type(x) is int for row in [L,W,*F] for x in row)
    assert type(t) is int and type(five_delta) is int
    five_slack = min(W[b-a]-t-L[a+b]+five_delta-sum(u*v for u,v in zip(F[a],F[b]))
                     for a in range(N+1) for b in range(a,N+1))
    assert five_slack>=0
    tables = {}
    for key,(A,C,V) in cert["tables"].items():
        assert len(A)==329 and len(C)==657 and len(V)==329
        assert all(type(z) is int for row in [A,C,V] for z in row)
        delta=max(0,max(2*A[a]*A[b]-C[a+b]-V[b-a] for a in range(N+1) for b in range(a,N+1)))
        tables[key]=(A,C,V,delta)
    counts=collections.Counter()
    rhs_total=0
    for tag, weight in cert["dual"]:
        assert type(weight) is int
        kind,*args=tag
        assert kind in EQUAL or weight<=0
        counts[kind]+=1
        linear=collections.defaultdict(int)
        rhs=0
        def reps(s, coefficient):
            for r in values[s]: linear[Z(s,r)]+=coefficient*r
        if kind == "card":
            for a in range(N+1): linear[X(a)]=1
            rhs=k
        elif kind == "one":
            s,=args
            for r in values[s]: linear[Z(s,r)]=1
            rhs=1
        elif kind == "parity":
            s,=args
            assert s%2==0
            for r in values[s]: linear[Z(s,r)]=r%2
            linear[X(s//2)]=-1
        elif kind == "mass":
            for s in range(2*N+1): reps(s,1)
            rhs=k*k
        elif kind == "dmass":
            for h in range(1,N+1): linear[D(h)]=1
            rhs=k*(k-1)//2
        elif kind == "odd":
            for s in range(1,2*N+1,2): reps(s,1)
            for h in range(1,N+1,2): linear[D(h)]=-2
        elif kind in {"m1","m2"}:
            power=int(kind[1])
            for s in range(2*N+1): reps(s,s**power)
            for a in range(N+1): linear[X(a)]=-(2**power)*k*a**power
            if power==2:
                for h in range(1,N+1): linear[D(h)]=2*h*h
        elif kind == "quad":
            h,j=args
            linear[D(h)]=2*j+1
            linear[E(h)]=-1
            rhs=j*(j+1)
        elif kind in {"fixedsum","fixeddiff","pair"}:
            if kind=="pair":
                axis,index,side,hexmask=args
                bitmask=int(hexmask,16)
                assert bitmask>=0 and side in {"lower","upper"}
            else:
                index,=args
                axis="sum" if kind=="fixedsum" else "diff"
                side="fixed"
            assert axis in {"sum","diff"}
            pairs=sum_pairs[index] if axis=="sum" else diff_pairs[index]
            for pos,(a,b,m) in enumerate(pairs):
                if side=="fixed":
                    if a<=1 and b<=1: rhs-=m
                    elif a<=1: linear[X(b)]+=m
                    elif b<=1: linear[X(a)]+=m
                    continue
                selected=(bitmask//(2**pos))%2
                if a==b: linear[X(a)]+=(m if side=="lower" else -m)
                elif side=="lower":
                    if selected:
                        linear[X(a)]+=m
                        linear[X(b)]+=m
                        rhs+=m
                else:
                    linear[X(a if selected else b)]-=m
            coefficient=1 if side=="upper" else -1
            if axis=="sum": reps(index,coefficient)
            else: linear[D(index)]+=coefficient
        elif kind=="five":
            center,=args
            assert len(center)==5 and all(type(z) is int for z in center)
            for s in range(2*N+1): reps(s,L[s])
            for h in range(1,N+1): linear[D(h)]=-2*W[h]
            for a in range(N+1): linear[X(a)]=2*sum(u*v for u,v in zip(F[a],center))
            rhs=W[0]*k+(five_delta-t)*k*k+sum(z*z for z in center)
        elif kind=="spectrum":
            key,y=args
            assert type(y) is int
            A,C,V,delta=tables[key]
            for s in range(2*N+1): reps(s,-C[s])
            for h in range(1,N+1): linear[D(h)]=-2*V[h]
            for a in range(N+1): linear[X(a)]=4*y*A[a]
            rhs=V[0]*k+2*y*y+delta*k*k
        else: raise ValueError(kind)
        for coordinate,coefficient in linear.items():
            assert coordinate in boxes
            residual[coordinate]-=weight*coefficient
        rhs_total+=weight*rhs
    box_minimum=sum(min(residual[v]*lo,residual[v]*hi) for v,(lo,hi) in boxes.items())
    floor=rhs_total+box_minimum
    gap=floor+k*k*q
    assert gap>0
    return {"certificate_sha256":hashlib.sha256(source).hexdigest(),"variables":len(boxes),
            "k":k,"row_count":sum(counts.values()),"row_families":dict(sorted(counts.items())),
            "pair_sites":(N+1)*(N+2)//2,"five_min_slack":five_slack,"spectral_tables":len(tables),
            "rhs_part":rhs_total,"box_part":box_minimum,"lower_numerator":floor,
            "energy_numerator":-k*k*q,"gap_numerator":gap,"denominator":q}

if __name__=="__main__":
    if not __debug__: raise RuntimeError("Run with assertion checking enabled")
    print(json.dumps(verify(Path(sys.argv[1])),indent=2,sort_keys=True))
