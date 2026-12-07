"""Exercise the deterministic finite maps on signed, independently translated rows."""
from itertools import combinations, product
from math import gcd
import json

def supports(s, d, r):
    return any(all(x+j*d in s for j in range(r)) for x in s)

def fibres(s, q):
    out=[set() for _ in range(q)]
    for x in s:
        u,v=divmod(x,q)
        out[v].add(u)
    assert sum(map(len,out))==len(s)
    return out

def check():
    counts=dict(configurations=0, single_fibres=0, unit_rows=0, valuation_rows=0, simultaneous_covers=0, nonunit_rows=0)
    for n in range(1,5):
        for size in range(1,n+1):
            for D in combinations(range(1,n+1),size):
                for starts in product((-6,0,7),repeat=size):
                    for k in (4,6,9,12):
                        A={a+j*d for d,a in zip(D,starts) for j in range(k)}
                        counts['configurations']+=1
                        for p,q in ((2,2),(2,4),(3,3)):
                            r=k//q
                            fs=fibres(A,q)
                            for c,E in enumerate(fs):
                                counts['single_fibres']+=1
                                for d in D:
                                    if gcd(d,q)==1:
                                        assert supports(E,d,r)
                                        counts['unit_rows']+=1
                            smallest=min(fs,key=len)
                            if size==n:
                                v=1; restored=set()
                                while v<=n:
                                    restored.update(v*x for x in smallest)
                                    v*=p
                                for d in D:
                                    assert supports(restored,d,r)
                                    counts['valuation_rows']+=1
                            fp=fibres(A,p)
                            for d,a in zip(D,starts):
                                if d%p==0:
                                    assert supports(fp[a%p],d//p,k)
                                    counts['nonunit_rows']+=1
                        E=min(fibres(A,2),key=len)|min(fibres(A,3),key=len)
                        assert 6*len(E)<=5*len(A)
                        assert all(supports(E,d,k//3) for d in D)
                        counts['simultaneous_covers']+=1
    return counts

if __name__=='__main__':
    print(json.dumps(check(),indent=2,sort_keys=True))
