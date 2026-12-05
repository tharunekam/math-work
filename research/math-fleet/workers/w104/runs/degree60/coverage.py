"""Independent CRT in the ambient exponent ring and exact exhaustion of every projection."""
import csv
import math
from functools import lru_cache
from pathlib import Path
from inventory import orbit,standard

q=2**30; A=q-1; H=q+1; M=q*q-1

def join(a,m,b,n):
    g=math.gcd(m,n)
    if (a-b)%g: return None
    t=(b-a)//g*pow(m//g,-1,n//g)%(n//g)
    return a+t*m,math.lcm(m,n)

@lru_cache(None)
def base_shift(s):return min(((s<<j)%A,j) for j in range(30))

def key(s,r):
    u,j=base_shift(s); v=(r<<j)%H
    return (u<<30)|min(v,H-v)

def projected():
    low={n:set.union(*(orbit(d,n) for d in standard(n))) for n in (12,20)}
    good=set()
    for s in standard(30):
        pairs=set()
        for x in low[12]:
            y=join(s,A,x,4095)
            if y is None:continue
            for z in low[20]:
                p=join(*y,z,2**20-1)
                if p is not None:pairs.add(p)
        for a,n in pairs:
            for d in range(a,M,n):
                if math.gcd(d,M)==1:good.add(key(s,d%H))
    return good

def read_base(n):
    with open(f'base{n}.csv') as f:
        return {int(row['d']) for row in csv.DictReader(f) if row['uniformity_or_lower_bound'] in ('2','4')}

assert read_base(12)==standard(12)
small={n:set.union(*(orbit(d,n) for d in read_base(n))) for n in (6,10)}
aq=2**15; am=aq-1; ah=aq+1
pairs=set()
for s in read_base(15):
    for r in range(1,aq//2+1):
        if math.gcd(r,ah)!=1:continue
        d=s+am*((r-s)*pow(am,-1,ah)%ah)
        if all(d%(2**n-1) in ds for n,ds in small.items()):pairs.add((s,r))
seen=set(); live=set()
with open('slice30.csv') as f:
    for row in csv.DictReader(f):
        s,r=int(row['subfield']),int(row['torus'])
        assert (s,r) not in seen
        seen.add((s,r))
        if row['verdict']=='survives':
            live.add(min(orbit(s+am*((r-s)*pow(am,-1,ah)%ah),30)))
        else:assert row['verdict']=='6'
assert seen==pairs and len(pairs)==54450
residual={min(orbit(int(line.split()[2]),30)) for line in Path('residual30.tsv').read_text().splitlines()}
assert len(residual)==110 and not(residual&standard(30)) and live==standard(30)|residual
print('degree30_cover=54450 slice_negatives=54323 standard_positives=17 residual=110')

negative=set();search=set()
for name in ('gold4','gold14','inverse0','inverse1'):
    with open(name+'.csv') as f:
        for row in csv.DictReader(f):
            s,r,d=int(row['s']),int(row['r']),int(row['d'])
            assert d%A==s and d%H==r
            k=key(s,r); assert k not in search; search.add(k)
            if row['status']=='6':
                negative.update((k,key(pow(s,-1,A),pow(r,-1,H))))
            else:assert row['status']=='open'
all_classes=projected()
positive={key(d%A,d%H) for d in standard(60)}
assert (len(search),len(negative),len(all_classes),len(positive))==(198002,395997,396000,3)
assert negative|positive==all_classes and not(negative&positive)
print('degree60_projected=396000 direct_classes=198002 certified_negative=395997 standard_positives=3 unexplained=0')
