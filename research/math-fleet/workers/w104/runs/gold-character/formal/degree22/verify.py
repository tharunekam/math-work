"""Verify each conventional-basis field power, all admissible orbits and the exact classical list."""
from math import gcd
from pathlib import Path
from collections import defaultdict
import csv, gzip, sys

N=(1<<22)-1
MOD=6974579

def multiply(x,y):
    total=0
    while y:
        if y&1: total^=x
        x<<=1
        if x&(1<<22): x^=MOD
        y>>=1
    return total

def power(x,d):
    y=1
    while d:
        if d&1:y=multiply(y,x)
        x=multiply(x,x)
        d>>=1
    return y

def pgcd(x,y):
    while y:
        while x.bit_length()>=y.bit_length():
            x ^= y<<(x.bit_length()-y.bit_length())
        x,y=y,x
    return x

def orbit(d,n):
    mask=(1<<n)-1
    result=set()
    while d not in result:
        result.add(d)
        d=((d<<1)&mask)|(d>>(n-1))
    return result

h=2
for i in range(1,23):
    h=multiply(h,h)
    if 22%i==0 and i<22: assert pgcd(h^2,MOD)==1
assert h==2
assert 3*23*89*683==N and power(2,N)==1
assert all(power(2,N//p)!=1 for p in (3,23,89,683))
here=Path(__file__).resolve().parent
direct=Path(sys.argv[1]) if len(sys.argv)>1 else here/'primitive.csv.gz'
base=Path(sys.argv[2]) if len(sys.argv)>2 else here.parent/'base11'/'base11.csv'
survivors=set()
with base.open() as f:
    for r in csv.DictReader(f):
        if r['uniformity_or_lower_bound'] in ('2','4'):
            survivors.update(orbit(int(r['d']),11))
assert len(survivors)==31*11
known=set(orbit(N-1,22))
for s in range(2,22,2):
    if gcd(s,22)!=2:continue
    v=1<<s
    for exponent in (v+1,v*v-v+1):
        known.update(orbit(exponent%N,22))
        known.update(orbit(pow(exponent,-1,N),22))
assert len(known)==21*22
bytes_seen=bytearray(N)
keys=[]
self_dual=0
with (gzip.open(direct,'rt') if direct.suffix=='.gz' else direct.open()) as f:
    for r in csv.DictReader(f):
        d=int(r['d']); b=int(r['b'])
        points=[int(r['x'+str(i)]) for i in range(3)]
        full={v for x in points for v in (x,x^1)}
        assert len(full)==6 and max(full)<=N and min(full)>=0
        assert all(power(x,d)^power(x^1,d)==b for x in points)
        left=orbit(d,22);right=orbit(pow(d,-1,N),22)
        assert d==min(left|right) and not (known&(left|right))
        if left==right:self_dual+=1
        for v in left|right:
            assert not bytes_seen[v] and v%2047 in survivors
            bytes_seen[v]=1
        keys.append(d)
assert keys==sorted(set(keys)) and len(keys)==10561 and self_dual==1
for v in known:
    assert not bytes_seen[v] and v%2047 in survivors
    bytes_seen[v]=2
base_count=neg_count=pos_count=0
for d in range(1,N):
    if gcd(d,N)!=1:continue
    if d%2047 not in survivors:
        assert bytes_seen[d]==0
        base_count+=1
    elif bytes_seen[d]==1: neg_count+=1
    else:
        assert bytes_seen[d]==2
        pos_count+=1
assert (base_count,neg_count,pos_count)==(98890*22,21121*22,21*22)
print(f"irreducible modulus={MOD}; direct reciprocal classes={len(keys)}; reciprocal-fixed negatives={self_dual}")
print(f"verified six-input rows={len(keys)}; direct carryless power evaluations={6*len(keys)}")
print(f"unit exponents={base_count+neg_count+pos_count}; classified Frobenius orbits={(base_count+neg_count+pos_count)//22}")
print("excluded by degree-11 restriction=98890; excluded by conventional-basis witnesses=21121; classical positives=21")
