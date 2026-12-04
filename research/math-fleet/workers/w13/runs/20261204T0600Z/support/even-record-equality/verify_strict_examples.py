"""Verify strict-record examples using exact segmented division and a complete lookback."""
from math import isqrt
from pathlib import Path
import json


def primes(bound):
    flags=bytearray([1])*(bound+1)
    flags[:2]=bytes(2)
    for p in range(2,isqrt(bound)+1):
        if flags[p]: flags[p*p::p]=bytes((bound-p*p)//p+1)
    return [p for p in range(2,bound+1) if flags[p]]


def counts(n,k,ps):
    lo=n-k
    m=list(range(lo,n)); tau=[1]*k
    for p in ps:
        if p*p>=n: break
        for i in range((-lo)%p,k,p):
            e=0
            while m[i]%p==0:
                m[i]//=p; e+=1
            tau[i]*=e+1
    return [t*(1 if u==1 else 2) for t,u in zip(tau,m)]


def verify(n,r):
    # For m<lo, m+tau(m)<=m+2*isqrt(n)<=n-3. Include zero (score zero).
    k=2*isqrt(n)+2; lo=n-k
    assert 0<lo<=r<n and n%360360==0
    ts=counts(n,k,primes(isqrt(n)+1))
    vals=[m+t for m,t in zip(range(lo,n),ts)]
    i=r-lo
    before=max(vals[:i])
    assert before>=n-3 and before<vals[i]==n+2
    # find the first later strict record, which is earlier than the proposed endpoint
    nxt=next(j for j in range(i+1,k) if vals[j]>vals[i])
    return dict(n=n,r=r,shift=n-r,wheel_multiplier=n//360360,r_mod_4=r%4,
        tau_r=ts[i],record_score=vals[i],lookback_lower=lo,
        unenumerated_earlier_score_upper=n-3,previous_max=before,
        preceding_max_index=lo+vals[:i].index(before),next_strict_record=lo+nxt,
        next_score=vals[nxt],violating_shift=n-(lo+nxt),
        maximum_before_n=max(vals),good_endpoint=False)


if __name__=='__main__':
    pairs=json.loads(Path(__file__).with_name('record_example_inputs.json').read_text())
    print(json.dumps([verify(*p) for p in pairs],indent=2))
