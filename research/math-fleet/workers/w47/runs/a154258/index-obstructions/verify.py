"""Verify the explicit progressions by direct gcd on the complete index square."""
import json
import math
from pathlib import Path
import sys


def fib_period(p, t):
    a,b=0,1
    values=[]
    for _ in range(t):
        values.append(a)
        a,b=b,(a+b)%p
    assert (a,b)==(0,1)
    return values


def primes(packet):
    evidence=json.loads((packet/"period-upper/period-table-480.json").read_text())["lucas"]
    for loc in ("period-support/prime-certificates.json","local-moment/lucas.json"):
        for key,rows in json.loads((packet/loc).read_text()).items():
            evidence.setdefault(key,[(r["prime"],r["exponent"],r["base"]) for r in rows])
    seen=set()
    def verify(p):
        if p in seen:
            return
        if p<=200000:
            assert p>=2 and all(p%d for d in range(2,math.isqrt(p)+1))
        else:
            rows=[tuple(map(int,row)) for row in evidence[str(p)]]
            assert len({q for q,_,_ in rows})==len(rows)
            assert all(2<=q<p and 1<=e and 1<a<p for q,e,a in rows)
            assert math.prod(q**e for q,e,_ in rows)==p-1
            for q,e,a in rows:
                verify(q)
                assert pow(a,p-1,p)==1
                assert math.gcd(pow(a,(p-1)//q,p)-1,p)==1
        seen.add(p)
    return verify


def verify(c, validate_prime):
    M,r,D,b=(int(c[k]) for k in ("groundModulus","groundResidue","modulus","residue"))
    T,parity=c["period"],c["parity"]
    ps=[int(x[0]) for x in c["primeResidues"]]
    assert 0<=r<M and r%2==parity and T%3==0
    assert len(set(ps))==len(ps) and M==2*math.prod(ps)
    for (a,t,h),p in zip(c["primeResidues"],ps):
        validate_prime(p)
        assert p>2 and r%p==int(h) and T%t==0
        fib_period(p,t)
    f=fib_period(M,T)
    f2=[v*v%M for v in f]
    good_s=set()
    good_t=set()
    count=0
    for i,y in enumerate(f):
        for j,v in enumerate(f2):
            if not (y%2 or f[j]%2) or (y+v+1)%2!=parity:
                continue
            if math.gcd(r-y-v,M)==1:
                good_s.add(i)
                good_t.add(j)
                count+=1
    assert count==c["eligibleSurvivingPairs"]
    for key,g,h in (("Linear",good_s,c["excludedLinearThrough"]),("Squared",good_t,c["excludedSquaredThrough"])):
        bad=sorted(set(range(T))-g)
        assert bad==c["blocked"+key]
        assert all(i%T not in g for i in range(2,h+1)) and (h+1)%T in g
    q,Q=int(c["auxiliaryPrime"]),c["auxiliaryPeriod"]
    assert q==433494437 and all(q%l for l in range(2,math.isqrt(q)+1))
    assert 0<=b<D and D==M*q and b%M==r and b%q==int(c["auxiliaryResidue"])
    small=fib_period(q,Q)
    bad={(p+u+v*v)%q for p in ps for u in set(small) for v in set(small)}
    assert len(bad)==c["forbiddenCount"] and b%q not in bad
    s,t=c["seed"]
    assert min(s,t)>=2 and (f[s%T]%2 or f[t%T]%2)
    assert math.gcd(b-f[s%T]-f2[t%T],M)==1
    assert (b-small[s%Q]-small[t%Q]**2)%q!=0
    return dict(parity=parity,period=T,linear_through=c["excludedLinearThrough"],
                squared_through=c["excludedSquaredThrough"],seed=[s,t],eligible_pairs=count,
                forbidden_auxiliary_values=len(bad),all_checks="passed")


if __name__=="__main__":
    packet=Path(sys.argv[1])
    c=json.loads(Path(sys.argv[2]).read_text())
    test=primes(packet)
    print(json.dumps([verify(v,test) for v in c],indent=2))
