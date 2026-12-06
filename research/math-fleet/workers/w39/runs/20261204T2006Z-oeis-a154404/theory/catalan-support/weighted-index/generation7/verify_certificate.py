"""Independent integer-only verification of the strengthened wheel bounds.
No SciPy, SymPy, primality oracle, optimizer, or assumed factorization is used.
"""
import json, math, sys
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
from pathlib import Path

@lru_cache(None)
def fib(n):
    if n==0:return (0,1)
    a,b=fib(n//2);c=a*(2*b-a);d=a*a+b*b
    return (d,c+d) if n%2 else (c,d)

def small_primes(limit):
    # Separate trial-division sieve, with each composite removed by a prime.
    ps=[]
    for n in range(2,limit+1):
        prime=True
        for p in ps:
            if p*p>n:break
            if n%p==0:prime=False;break
        if prime:ps.append(n)
    return ps

def audit(data):
    B,D,L,K,target=data['B'],data['D'],data['L'],data['result']['K'],data['target_parity']
    w=data['weights'];W=sum(w)
    assert B%6==0 and B==len(w) and W>0
    assert all(type(x)==int and x>=0 and (not x or (i%3!=0)==bool(target)) for i,x in enumerate(w))
    primes=small_primes(L);G=[0]+[math.gcd(fib(d)[0],fib(d)[1]-1) for d in range(1,D+1)]
    old_product=1;rows=[];known_count=0;unknown_count=0
    @lru_cache(None)
    def marginal(g):
        out=[0]*g
        for i,x in enumerate(w):out[i%g]+=x
        return out
    @lru_cache(None)
    def period_bound(P):
        g=math.gcd(B,P);m=marginal(g);a=b=0
        # Direct period scan, count both *possible* same-parity partners.
        # Overestimate projected self-pairs even if the actual state coincides.
        for i in range(P):
            x=m[i%g]
            if i%2:b=max(b,x+m[(-i)%g])
            else:a=max(a,x+(m[(P//2-i)%g] if P%4==0 else 0))
        return Fraction(g*(a+b),P*W)
    for P in range(1,D+1):
        # Unlike the producer, strip all earlier gcds in one product.
        n=G[P]
        while (g:=math.gcd(n,old_product))>1:n//=g
        old_product*=G[P]
        if P%2:
            assert n==1 or n==2 or n%2==0 and n&(n-1)==0
            continue
        for p in primes:
            if n==1:break
            if n%p:continue
            while n%p==0:n//=p
            if p==2:continue
            known_count+=1
            # Direct modular pair iteration and period check.
            g=math.gcd(B,P);m=marginal(g);a,b=0,1;counts=defaultdict(int)
            for i in range(P):
                counts[a]+=m[i%g];a,b=b,(a+b)%p
                assert i==P-1 or (a,b)!=(0,1)
            assert (a,b)==(0,1)
            rows.append(Fraction(g*max(counts.values()),P*W))
        # Verify all residual divisors are >L by integer trial on primes.
        assert all(n%p for p in primes)
        q=L+1;u=0
        while q<=n:u+=1;q*=L+1
        unknown_count+=u;rows.extend([period_bound(P)]*u)
    # Exhaustively bound tail using a finite exact cutoff independent of the
    # producer's gcd-type compression. For any P, conditional state mass <=
    # B/P times its largest individual index weight; at most four states hit.
    # First scan until the crude bound drops below the largest observed peak.
    crude=2*B*(max(w[::2])+max(w[1::2]))
    peak=Fraction(0);P=D+2
    while True:
        peak=max(peak,period_bound(P))
        if Fraction(crude,(P+2)*W)<=peak:break
        P+=2
        assert P<=1000000
    rows.extend([peak]*K);rows.sort(reverse=True);total=sum(rows[:K])
    expected=data['result']['sum'];assert total==Fraction(*expected)
    assert peak==Fraction(*data['result']['tail'][:2]);assert total<3
    print('PASS', 'target', 'even' if target else 'odd', 'K',K,'known',known_count,'unknown_slots',unknown_count,'tail_last_period',P,'tail',peak,'sum',total,'strict_margin',3-total)

if __name__=='__main__':
    import base64, zlib
    for p in sys.argv[1:]:
        raw=Path(p).read_bytes()
        data=json.loads(zlib.decompress(base64.b64decode(raw)) if p.endswith('.b64') else raw)
        for row in data if isinstance(data,list) else [data]:audit(row)
