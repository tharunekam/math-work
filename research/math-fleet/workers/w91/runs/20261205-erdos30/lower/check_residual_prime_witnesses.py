"""Build and recheck the witnesses for every odd prime left by the quartic sieve."""
import argparse
import hashlib
import json
from pathlib import Path
from prime_quartic_witnesses import witness


def factor(n):
    d = 2
    result = []
    while d*d <= n:
        if n % d == 0:
            result.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        result.append(n)
    return result


def companion_power(t,n,p,k):
    def mul(a,b):
        a0,a1,a2,a3 = a
        b0,b1,b2,b3 = b
        return ((a0*b0+a1*b2)%p,(a0*b1+a1*b3)%p,
                (a2*b0+a3*b2)%p,(a2*b1+a3*b3)%p)
    matrix = (0, -n%p, 1, t)
    ident = (1,0,0,1)
    result = ident
    for bit in bin(k)[2:]:
        result = mul(result,result)
        if bit == '1':
            result = mul(result,matrix)
    return result


def check(row):
    p,t,n,gap = row
    assert factor(p) == [p] and 0<=t<p and 0<n<p
    assert pow((t*t-4*n)%p,(p-1)//2,p)==p-1
    order = p*p-1
    ident = (1,0,0,1)
    assert companion_power(t,n,p,order)==ident
    assert all(companion_power(t,n,p,order//ell)!=ident
               for ell in set(factor(p-1)+factor(p+1)))
    if gap:
        # Enumerate the trace sequence by its second-order recurrence.
        a,b = 2,t
        hits = []
        for i in range(order):
            if a==1:
                hits.append(i)
            a,b = b,(t*b-n*a)%p
        assert len(hits)==p and (a,b)==(2,t)
        assert max(y-x-1 for x,y in zip(hits,hits[1:]+[hits[0]+order]))==gap
        assert gap>=2*p+2
    else:
        assert (n*(t*t-1)-n*n-t)%p==0
        assert (t*t*t-5*n*t+n+n*n)%p!=0


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("input",type=Path)
    ap.add_argument("output",type=Path)
    ap.add_argument("--shard",type=int,default=0)
    ap.add_argument("--shards",type=int,default=1)
    args=ap.parse_args()
    raw=args.input.read_bytes()
    assert hashlib.sha256(raw).hexdigest()=="e8fad4b07035c0ac5e150a69c4496d19548a2cd9f473c6351785c5b5faf54c48"
    primes=list(map(int,raw.splitlines()))
    assert primes==sorted(set(primes)) and len(primes)==49365
    assert primes[-1]==22486309
    selected=primes[args.shard::args.shards]
    rows=[witness(p) for p in selected]
    for row in rows:
        check(row)
    assert [r[0] for r in rows]==selected
    args.output.mkdir(parents=True,exist_ok=True)
    compact=lambda obj:(json.dumps(obj,separators=(",",":"))+"\n").encode()
    loc=args.output/("prime-witnesses-%02d.json"%args.shard)
    loc.write_bytes(compact(rows))
    summary=dict(shard=args.shard,total_shards=args.shards,count=len(rows),
        minimum=selected[0],maximum=selected[-1],fallback=[r for r in rows if r[-1]],
        input_sha256=hashlib.sha256(raw).hexdigest(),witness_sha256=hashlib.sha256(loc.read_bytes()).hexdigest())
    (args.output/("summary-%02d.json"%args.shard)).write_bytes(compact(summary))
    print(json.dumps(summary))


if __name__=="__main__":
    main()
