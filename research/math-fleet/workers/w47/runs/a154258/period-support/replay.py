"""Audit seven exact Fibonacci-period prime universes on a fresh, fixed index square."""
from collections import defaultdict
from functools import cache
from math import gcd, isqrt, prod
from pathlib import Path
import json


def main():
    root=Path(__file__).resolve().parent
    factors=json.loads((root/"factorizations.json").read_text())
    cert=json.loads((root/"prime-certificates.json").read_text())
    fib=[0,1]
    for _ in range(2,2*max(map(int,factors))+2):
        fib.append(fib[-1]+fib[-2])

    @cache
    def prime(p):
        if p<=200000:
            assert p>=2 and all(p%d for d in range(2,isqrt(p)+1))
            return
        rows=cert[str(p)]
        assert len({row["prime"] for row in rows})==len(rows)
        assert prod(row["prime"]**row["exponent"] for row in rows)==p-1
        for row in rows:
            q,e,b=row["prime"],row["exponent"],row["base"]
            assert 2<=q<p and e>0
            prime(q)
            assert pow(b,p-1,p)==1 and gcd(pow(b,(p-1)//q,p)-1,p)==1

    outcomes=[]
    for half,primes in factors.items():
        d=2*int(half)
        remaining=gcd(fib[d],fib[d+1]-1)
        assert len(set(primes))==len(primes) and all(p%2 for p in primes)
        for p in [2,*primes]:
            prime(p)
            assert remaining%p==0
            while remaining%p==0:
                remaining//=p
        assert remaining==1
        for parity in (0,1):
            shifts=sorted({a+b*b for a in fib[2:71] for b in fib[2:71]
                           if (a%2 or b%2) and (a+b*b)%2!=parity})
            partitions=[]
            for p in primes:
                classes=defaultdict(int)
                for i,u in enumerate(shifts):
                    classes[u%p] |= 1<<i
                partitions.append(list(classes.values()))
            nodes=leaves=0

            def cover(live,rows):
                nonlocal nodes,leaves
                nodes+=1
                if not live:
                    return True
                count=live.bit_count()
                peaks=[max((m&live).bit_count() for m in partitions[j]) for j in rows]
                total=sum(peaks)
                if total<count:
                    leaves+=1
                    return False
                i=max(range(len(rows)),key=peaks.__getitem__)
                need=max(1,count-(total-peaks[i]))
                other=rows[:i]+rows[i+1:]
                return any(cover(live & ~m,other) for m in partitions[rows[i]]
                           if (m&live).bit_count()>=need)

            possible=cover((1<<len(shifts))-1,list(range(len(primes))))
            outcomes.append(dict(period=d,primes=len(primes),parity=parity,
                                 distinct_shifts=len(shifts),largest_shift=shifts[-1],
                                 cover=possible,nodes=nodes,leaves=leaves))
    print(json.dumps({"index_lower":2,"index_upper":70,"checks":outcomes},indent=2))


if __name__=="__main__":
    main()
