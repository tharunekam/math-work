"""Restore unions of period prime-power groups with a strictly subunit total cost."""
import ctypes
import json
import sys
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import gcd, lcm
from pathlib import Path
from peel import factor

packet = json.loads(Path(sys.argv[1]).read_text())
remaining = set(packet['core'])
lib = ctypes.CDLL(sys.argv[3])
lib.peak.argtypes = [ctypes.POINTER(ctypes.c_int),ctypes.c_int,ctypes.c_int,ctypes.c_int,ctypes.c_int]
values = {}
for p in remaining:
    a,b = 0,1
    orbit = []
    while not orbit or (a,b) != (0,1):
        orbit.append(a)
        a,b = b,(a+b)%p
    values[p] = orbit
buf = {p:(ctypes.c_int*len(v))(*v) for p,v in values.items()}
period = {p:len(v) for p,v in values.items()}
@lru_cache(None)
def slice_peak(p,g):
    v=values[p]
    return max(max(Counter(v[i::g]).values()) for i in range(g))
@lru_cache(None)
def fine(p,g):
    d=period[p]//g
    m=lib.peak(buf[p],period[p],p,g,d*slice_peak(p,g))
    if m<0: raise MemoryError
    return m
while True:
    powers={}
    for p in remaining:
        for q,e in factor(period[p]).items():
            for j in range(1,e+1):
                k=q**j
                if 6%k: powers.setdefault(k,set()).add(p)
    cuts={frozenset().union(*c) for l in range(1,min(4,len(powers))+1) for c in combinations(powers.values(),l)}
    accepted=[]
    for cut in sorted(cuts,key=lambda c:(len(c),sorted(c))):
        L=lcm(6,*(period[p] for p in remaining-cut))
        terms=[]
        for p in sorted(cut):
            g=gcd(period[p],L); d=period[p]//g
            terms.append([p,g,d,(d*d+p-1)//p])
        lower=sum((Fraction(a,d*d) for _,_,d,a in terms),Fraction())
        if lower>=1: continue
        for row in sorted(terms,key=lambda row:(row[2],period[row[0]])):
            p,g,d,minimum=row
            peak=fine(p,g)
            lower+=Fraction(peak-minimum,d*d)
            row[3]=peak
            if lower>=1: break
        if lower<1: accepted.append((len(cut),-lower,sorted(cut),terms))
    if not accepted: break
    _,cost,cut,terms=max(accepted)
    print('remove',cut,'cost',-cost,flush=True)
    remaining-=set(cut)
    packet['groups'].append(dict(terms=terms,cost=str(-cost)))
    packet['core']=sorted(remaining)
folder=Path(sys.argv[2]);folder.mkdir(parents=True,exist_ok=True)
(folder/'refined.json').write_text(json.dumps(packet,separators=(',',':'))+'\n')
(folder/'refined-core.txt').write_text(' '.join(map(str,sorted(remaining)))+'\n')
print('remaining',len(remaining),'groups',len(packet['groups']))
