"""Measure exact weighted-search sample maxima for every possible short-period prime."""
import json,sys
from pathlib import Path
from collections import Counter
from functools import lru_cache

def blocks(parity,count,width):
    mask=2**64-1
    state=47
    def random():
        nonlocal state
        state=(state+0x9e3779b97f4a7c15)&mask
        z=state
        z=(z^(z>>30))*0xbf58476d1ce4e5b9&mask
        z=(z^(z>>27))*0x94d049bb133111eb&mask
        return z^(z>>31)
    sample=[]
    for block in range(count):
        s0=2+random()%100000000;t=2+random()%100000000
        for s in range(s0,s0+width,2):
            if not(s%3 or t%3) or int((s%3!=0)!=(t%3!=0))==parity:continue
            sample.append((s,t))
    return sample

def caps(sample,qs):
    out={}
    for q,T in qs.items():
        a,b=0,1
        f=[]
        for k in range(T):f.append(a);a,b=b,(a+b)%q
        assert (a,b)==(0,1)
        out[q]=max(Counter((f[s%T]+f[t%T]**2)%q for s,t in sample).values())
    return out

def evaluate(catalog,count,width):
    qs={int(p):t for p,t in catalog['candidates'].items()}
    result=[]
    for parity in (0,1):
        sample=blocks(parity,count,width)
        peaks=caps(sample,qs)
        # Distinct odd primes, with largest at least 2309 and second at least 503.
        both=max(peaks[p]+peaks[q] for p in qs for q in qs if p<q and q>=2309)
        result.append(dict(parity=parity,sample_count=len(sample),peaks=peaks,
                           short_max=max(peaks.values()),two_short_max=both))
    return result

if __name__=='__main__':
    cat=json.loads(Path(sys.argv[1]).read_text())
    print(json.dumps(evaluate(cat,int(sys.argv[2]),int(sys.argv[3])),indent=2))
