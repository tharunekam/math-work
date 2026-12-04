"""External replay for a prospective bounded certificate beyond Tolo's 10^13."""
from math import isqrt, gcd
from hashlib import sha256
import json,sys

W=360360
D=(1,2,3,4,5,6,8,9,10,12,18,20,24)

def primes(high):
    flags=bytearray(b'\1')*(high+1)
    flags[0:2]=b'\0\0'
    for p in range(2,isqrt(high)+1):
        if flags[p]: flags[p*p::p]=b'\0'*((high-p*p)//p+1)
    return [p for p in range(17,high+1) if flags[p]]

def scan(low,high,caps):
    first=low//W+1
    last=high//W
    size=last-first+1
    flags=bytearray(b'\1')*size
    results=[]
    start=17
    for cap in caps:
        assert (24*cap)**2+24<low
        for p in primes(cap):
            if p<start: continue
            inv=pow(W,-1,p)
            for r in {(d*inv-first)%p for d in D}:
                if r<size: flags[r::p]=b'\0'*((size-1-r)//p+1)
        results.append({'p_max':cap, 'survivors':flags.count(1)})
        start=cap+1
    survivors=[W*(first+i) for i,b in enumerate(flags) if b]
    return {'low_exclusive':low,'high_inclusive':high,'first_multiplier':first,'last_multiplier':last,'multipliers':size,'stages':results,'survivors':survivors,'flags_sha256':sha256(flags).hexdigest()}

if __name__=='__main__':
    lo,hi=map(int,sys.argv[1:3]);print(json.dumps(scan(lo,hi,[97,997,4093,16381,65521]),indent=2))
