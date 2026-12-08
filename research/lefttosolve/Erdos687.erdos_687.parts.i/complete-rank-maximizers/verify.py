"""Recompute the additional 28 finite reverse searches with compact state keys.

Pass original remainders.txt and remainders_c.txt as optional arguments to
compare each of the 3,717 source rows directly to its primary numerical file.
"""
from array import array
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import prod, gcd, isqrt
from pathlib import Path
import json
import re
import sys

HERE = Path(__file__).resolve().parent


def original(path):
    result = {}
    rank = None
    for line in path.read_text().splitlines():
        match = re.match(r"(?:n|k)=(\d+), p_[nk]=(\d+).*?(?:omega|Omega)\([nk]\)=(\d+), n_(?:seq|cov)=(\d+)",line)
        if match:
            rank, threshold, width, count = map(int, match.groups())
            result[rank] = [threshold,width,count,[]]
        elif rank is not None and line.startswith("primes"):
            primes = list(map(int,line.split()[1:]))
        elif rank is not None and re.match(r"^\s*\d+\s+\d+\s*\*",line):
            row = line.split("*")[1].split()
            assert len(row)==len(primes)
            result[rank][3].append(tuple((p,int(r)) for p,r in zip(primes,row) if r!="."))
    for _, _, count, rows in result.values():
        assert len(rows)==count
    return result


def is_prime(p):
    return p>=2 and all(p%i for i in range(2,isqrt(p)+1))


def crt(rows):
    x,M=0,1
    for p,r in rows:
        x+=M*((r-x)*pow(M,-1,p)%p)
        M*=p
    return x or M


def check_rank(k, seed, expected, supports, originals):
    width=seed["width"]
    cutoff=max(3,width)
    small=[p for p in range(3,cutoff,2) if is_prime(p)]
    primes=[0]+small
    index={p:i for i,p in enumerate(primes)}
    late=[index[p] for p in small if p>seed["threshold"]]
    raw=[tuple((p,r) for p,r in zip(seed["primes"],a) if r is not None) for a in seed["profiles"]]
    if originals:
        prim,other=originals
        assert prim[k][:2]==[seed["threshold"],width]
        want=prim[k][3][:]
        if k in other:
            assert other[k][:2]==[seed["threshold"],width]
            want+=other[k][3]
        assert raw==want
    assert len(set(raw))==len(raw)==expected["balancedRows"]
    masks={}
    def mask(code):
        if code not in masks:
            p,r=primes[code>>9],code%512
            masks[code]=sum(1<<(i-1) for i in range(r or p,width+1,p)) if p else 1<<(r-1)
        return masks[code]
    full=(1<<width)-1
    data=expected["physical"]
    retained=[frozenset(map(tuple,c["fixed"])) for c in data["cylinders"]]
    mandatory=set.intersection(*(set(dict(c)) for c in retained))
    def partial(c):
        return frozenset((p,r) for p,r in c if p in mandatory)
    grouped={}
    for i,c in enumerate(retained):
        grouped.setdefault(partial(c),[]).append((i,c-partial(c)))
    witnessed=set()
    basis=supports["smallPrimeBasis"]
    assert basis==[2]+small
    support_count=Counter()
    seen=set()
    stack=[]
    def put(a):
        code=array("H",sorted(a)).tobytes()
        if code not in seen:
            seen.add(code)
            stack.append(code)
    for row in raw:
        assert len(row)==len(dict(row))==k-1
        assert all(p>2 and is_prime(p) and 0<=r<p for p,r in row)
        put([(r or p) if p>=cutoff else index[p]*512+r for p,r in row])
    assert len(seen)==expected["normalizedSeeds"]
    transitions=0
    while stack:
        a=list(array("H",stack.pop()))
        left=[0]
        for z in a:
            left.append(left[-1]|mask(z))
        assert left[-1]==full
        used={z>>9 for z in a}
        support_count[format(1+sum(1<<s for s in used if s),"x")]+=1
        fixed=frozenset({(2,1)}|{(primes[z>>9],-2*(z%512)%primes[z>>9]) for z in a if z>>9})
        key=partial(fixed)
        outside=fixed-key
        matches=[(i,required) for i,required in grouped.get(key,[]) if required<=outside]
        assert matches
        witnessed.update(i for i,req in matches if req==outside)
        right=0
        for j in range(len(a)-1,-1,-1):
            z=a[j]
            private=full^(left[j]|right)
            assert private
            right|=mask(z)
            if not z>>9 or primes[z>>9]>seed["threshold"] or private.bit_count()!=1:
                continue
            pos=private.bit_length()
            rest=a[:j]+a[j+1:]
            for s in [0]+[idx for idx in late if idx not in used]:
                put(rest+[s*512+(pos%primes[s] if s else pos)])
                transitions+=1
    assert len(witnessed)==len(retained)
    assert all(not a<=b and not b<=a for a,b in combinations(retained,2))
    assert [len(seen),len(support_count),transitions]==[expected["phases"],expected["supports"],expected["transitions"]]
    assert support_count==dict(supports["rows"])
    coeff=Counter(k-int(mask,16).bit_count() for mask in support_count)
    assert dict(coeff)=={int(d):n for d,n in expected["supportCoefficients"].items()}
    for c, desc in zip(retained,data["cylinders"]):
        holes=[t for t in range(2,2*width+1,2) if all((t+r)%p for p,r in c)]
        assert holes==desc["holes"] and len(holes)+len(c)==k
        for x,y in combinations(holes,2):
            diff=abs(y-x)
            for p,_ in c:
                while diff%p==0:
                    diff//=p
            assert diff==1
    ps=sorted(set().union(*(set(dict(c)) for c in retained)))
    period=prod(ps)
    assert int(data["period"])==period
    assert int(data["firstStart"])==min(map(crt,retained))
    assert sorted(w[0] for w in data["essentialPrimeWitnesses"])==ps
    for p,i,fill,change in data["essentialPrimeWitnesses"]:
        vector={q:dict(retained[i]).get(q,fill%q) for q in ps}
        left=crt(vector.items())
        vector[p]=change
        right=crt(vector.items())
        assert (left-right)%(period//p)==0
        assert not any(all(right%q==r for q,r in c) for c in retained)
    spectrum=Counter()
    for group in grouped.values():
        ids=[i for i,_ in group]
        counts={}
        for size in range(len(ids),0,-1):
            for subset in combinations(ids,size):
                combined=frozenset().union(*(retained[i] for i in subset))
                den=prod(dict(combined))
                count=period//den if len(dict(combined))==len(combined) else 0
                s=frozenset(subset)
                exact=count-sum(v for t,v in counts.items() if s<t)
                assert exact>=0
                counts[s]=exact
                if exact==0:
                    continue
                holes=[data["cylinders"][i]["holes"] for i in subset]
                degree=max(map(len,holes))
                top=[h for h in holes if len(h)==degree]
                variance=sum(v*v for v in Counter(t for h in top for t in h).values())
                spectrum[degree,len(top),variance]+=Fraction(exact,period)
    assert spectrum=={(d,m,v):Fraction(int(n),int(q)) for d,m,v,n,q in data["spectrum"]}
    assert sum(spectrum.values())==Fraction(*map(int,data["density"]))
    print(f"rank {k}: {len(seen)} phases, {len(support_count)} supports, {len(retained)} physical systems",flush=True)


def main():
    seeds=json.loads((HERE/"balanced-input.json").read_text())
    expect=json.loads((HERE/"complete-census.json").read_text())
    supports=json.loads((HERE/"support-counts.json").read_text())
    originals=list(map(original,map(Path,sys.argv[1:])))
    assert len(originals) in (0,2)
    assert len(seeds)==len(expect)==len(supports)==28
    for k,seed in seeds.items():
        check_rank(int(k),seed,expect[k],supports[k],originals)
    assert sum(s["phases"] for s in expect.values())==280558
    assert sum(s["supports"] for s in expect.values())==5413
    assert sum(len(s["physical"]["cylinders"]) for s in expect.values())==194
    print("All 280558 normalized states, 5413 support patterns and 194 physical systems agree.")


if __name__=="__main__":
    main()
