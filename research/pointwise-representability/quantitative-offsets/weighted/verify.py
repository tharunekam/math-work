"""Validate a weighted obstruction certificate with exact integers, independent of the optimizer."""
from collections import defaultdict
from hashlib import sha256
from math import isqrt
from pathlib import Path
import json,sys

DIR=Path(__file__).resolve().parent


def exponents(base,limit):
    xs=[]
    v=1
    while v<=limit:
        xs.append(v)
        v*=base
    return xs


def verify():
    residue=3 if '--r3' in sys.argv[1:] else 7
    path=DIR/('weights3.json' if residue==3 else 'weights.json')
    c=json.loads(path.read_text())
    limit=c['limit']
    assert limit==2**20 and c['r']==residue
    # Generate every dyadic power and discard residues impossible for a
    # sum of two squares before enumerating the second restricted square.
    l=[u*v for u in exponents(4,64) for v in exponents(9,limit//u)]
    r=[u*v for u in exponents(4,64) for v in exponents(25,limit//u)]
    # Positive norms in these classes have odd part equal to one modulo four.
    norms={1,2,5}
    offsets=sorted({a+b for a in l for b in r if a+b<=limit and (residue-a-b)%8 in norms})
    w=c['weights']
    assert offsets==c['offsets'] and len(w)==len(offsets)=={3:140,7:92}[residue]
    assert all(type(z)==int and z>=0 for z in w) and sum(w)==c['total_weight']
    positive=[(s,z) for s,z in zip(offsets,w) if z]
    k=c['excluded_prime_count']
    span=offsets[-1]-offsets[0]
    keep=bytearray([1])*(span+1)
    for d in range(2,isqrt(span)+1):
        if keep[d]:
            keep[d*d::d]=bytes((span-d*d)//d+1)
    checked=0
    rows=[]
    for p in range(3,span+1,4):
        if not keep[p]:continue
        checked+=1
        fibers=defaultdict(list)
        for s,z in positive: fibers[s%p].append((s,z))
        cap=max(w)
        for block in fibers.values():
            if sum(z for s,z in block)<=cap:continue
            # At most p-1 distinct next digits ensures that every member
            # of this mod-p fiber can simultaneously have valuation one.
            if len({s//p%p for s,z in block})<p:
                cap=max(cap,sum(z for s,z in block))
                continue
            # For any n choose an offset of maximal agreement e (base-p
            # digits). If e is finite and p^e <= span, some u=1,...,p-1
            # copies n through digit e (zero based). Greater e isolates
            # the offset, for which the odd case dominates the even case.
            def odd(m):
                if m==0:return 0
                m=abs(m)
                v=0
                while m%p==0:
                    m//=p
                    v^=1
                return v
            probes=set()
            for s,z in block:
                power=p
                while power<=span:
                    probes.update(s+t*power for t in range(1,p))
                    power*=p
                probes.add(s+power)
                probes.add(s+power*p)
            cap=max(cap,max(sum(z*odd(n-s) for s,z in block) for n in probes))
        if cap>max(w):rows.append((cap,p))
    rows.sort(key=lambda e:(-e[0],e[1]))
    while len(rows)<k:
        rows.append((max(w),'tail'))
    top=rows[:k]
    total=sum(x for x,p in top)
    assert total==c['largest_k_capacity_sum'] and total <2*sum(w)
    return dict(residue=residue,limit=limit,threshold=max(offsets),supported_offsets=len(positive),
                min_weight=min(w),max_weight=max(w),distinct_candidate_offsets=len(offsets),
                weight_sum=sum(w),required_incidences=2*sum(w),excluded_prime_count=k,
                min_obstructing_primes=k+1,weighted_top_sum=total,strict_margin=2*sum(w)-total,
                inert_primes_checked=checked,span=span,top=[dict(prime=p,capacity=z) for z,p in top],
                weights_sha256=sha256(path.read_bytes()).hexdigest())


if __name__=='__main__':
    print(json.dumps(verify(),indent=2))
