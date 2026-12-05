"""Replay exact orbit upper bounds using independently indexed, sorted pairs."""
import json,sys
from math import gcd,lcm,isqrt
from fractions import Fraction
from pathlib import Path
import numpy as np

def cycle(q):
    v=[];a,b=0,1
    while not v or a or b!=1:
        v.append(a);a,b=b,(a+b)%q
    return np.array(v,dtype=np.int64)

def max_frequency(keys):
    x=np.sort(keys,axis=None)
    breaks=np.r_[0,1+np.flatnonzero(x[1:]!=x[:-1]),len(x)]
    return int(np.diff(breaks).max())

def verify(packet):
    B=packet['bound']
    rem={q for q in range(3,B+1,2) if all(q%k for k in range(2,isqrt(q)+1))}
    assert len(rem)==packet['primes']
    v={q:cycle(q) for q in rem}
    refinements=0
    for group in packet['groups']:
        rows=group['terms'];cut={q for q,_,_,_ in rows}
        assert cut and len(cut)==len(rows) and cut<=rem
        L=lcm(6,*(len(v[q]) for q in rem-cut))
        total=Fraction()
        for q,g,d,upper in rows:
            f=v[q]
            assert g==gcd(len(f),L) and d*g==len(f)
            cells=np.arange(len(f))%g
            coarse=d*max_frequency(cells*q+f)
            if coarse>upper:
                refinements+=1
                m=0
                for a in range(g):
                    u=f[a::g]
                    # Collisions from different t-index cosets are counted separately.
                    if d*len(f)<=1_000_000:
                        z=cells*q+(u[:,None]+f[None,:]**2)%q
                        m=max(m,max_frequency(z))
                    else:
                        for b in range(g):
                            z=(u[:,None]+f[b::g][None,:]**2)%q
                            m=max(m,max_frequency(z))
                assert m<=upper,(q,m,upper)
            total+=Fraction(upper,d*d)
        assert total==Fraction(group['cost']) and total<1
        rem-=cut
    assert sorted(rem)==packet['core']
    return dict(bound=B,primes=packet['primes'],groups=len(packet['groups']),
                core=len(rem),exact_pair_refinements=refinements)
print(json.dumps(verify(json.loads(Path(sys.argv[1]).read_text())),sort_keys=True))
