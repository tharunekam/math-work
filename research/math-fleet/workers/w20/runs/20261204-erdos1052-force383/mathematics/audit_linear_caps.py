"""Exact integer screen of cheap terminal bounds; no Lean acceptance asserted.

A single nonpure terminal spends a cost d>1.  Every consumed token q<=d
implies r>=2*q-1 and r>=N. When at least two tokens are consumed, each q
satisfies r>=2*q*qmin-1. Charging half of 2/(r-1) to each of two tokens
therefore covers the full coarse charge. Singleton prices use the already
proved refined dyadic bound. These formulae avoid enumerating all divisors.
"""
from pathlib import Path
from functools import lru_cache
from fractions import Fraction
import json, math, time, sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1]/'certificate'))
import generate_subtrees as g

S = 2**80
def cd(a,b): return (a+b-1)//b
def bound_product(xs):
    v=S
    for x in xs: v=cd(v*x,S)
    return v
@lru_cache(None)
def prime_floor(q,N):
    a=1
    while a<=100:
        t=q*2**a-1
        if t>=N and (t>=2**50 or not g.composite(t)): return t
        a+=1
    return q*2**a-1
@lru_cache(None)
def price(r):
    k=1
    while k<=40 and 2*k*r-1<2**50 and g.composite(2*k*r-1): k+=1
    v=2*k*r-1
    return cd(S*(r+1)*(v+1),r*(v-1))
@lru_cache(None)
def pure(N):
    return cd(bound_product([price(2**a-1) for a in (2,3,5,7,13,17,19,31) if N<=2**a-1])*cd(S*2**59,2**59-1),S)

def audit(label,path):
    ts=time.monotonic()
    _,raw=g.read_compressed_packet(path)
    records=json.loads(raw)['records']
    counts={}
    cats=['coarse_N','coarse_token','singleton_half','singleton_pair_half','singleton_no_prime_half','uniform_max','cutoff_immediate']
    leaves=sum(r['kind']=='pruned' for r in records)
    for rec in records:
        if rec['kind']!='pruned':continue
        tokens=[q for q,e in rec['budget'] for _ in range(e)]
        N=rec['N'];need=Fraction(rec['need']);pure_cap=pure(N)
        minq=min(tokens,default=1);M=len(tokens)
        ws={c:[] for c in cats[:6]}
        for i,q in enumerate(tokens):
            coarse=lambda n: S+cd(2*S,n-1)
            # Each actual composite cost consumes at least two tokens. For
            # a given token, refine the minimum possible *other* prime.
            other=min((t for j,t in enumerate(tokens) if j!=i),default=1)
            den=max(N,2*q*other-1)-1
            f=prime_floor(q,N); singleton=price(f)
            ws['coarse_N'].append(coarse(N))
            ws['coarse_token'].append(coarse(max(N,2*q-1)))
            ws['singleton_half'].append(max(singleton,S+cd(S,max(N,2*q*minq-1)-1)))
            ws['singleton_pair_half'].append(max(singleton,S+cd(S,den)))
            # An index lower bound can omit all primality tests.
            a=max(1,(N//q).bit_length())
            while q*2**a-1<N:a+=1
            ws['singleton_no_prime_half'].append(max(coarse(q*2**a-1),S+cd(S,den)))
            # Universally valid: cover a terminal by the single largest of
            # its consumed tokens. For d=q use singleton; otherwise d>=q*other.
            ws['uniform_max'].append(max(singleton,coarse(max(N,2*q*other-1))))
        for c,weights in ws.items():
            cap=cd(bound_product(weights)*pure_cap,S)
            if cap*need.denominator<S*need.numerator:counts[c]=counts.get(c,0)+1
        if (N-2*M-3)*need.numerator>(N+1)*need.denominator and N>2*M+3:
            counts['cutoff_immediate']=counts.get('cutoff_immediate',0)+1
    return dict(label=label,leaves=leaves,accepted=counts,elapsed_seconds=round(time.monotonic()-ts,3))
if __name__=='__main__':
    root=Path(__file__).resolve().parent
    out=[audit('no281',root/'search_no383_v2.result.json.gz'),audit('with281',root/'search281_cert_v2.result.json.gz')]
    info={'status':'EXACT_INTEGER_EXPLORATORY_AUDIT_NOT_LEAN_CHECKED','runs':out}
    (root/'audit_linear_caps.result.json').write_text(json.dumps(info,indent=2)+'\n')
    print(json.dumps(info))
