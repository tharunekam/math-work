"""Independent signed midpoint -259 replay; no third-party modules."""
from pathlib import Path
from math import isqrt
import json
p=Path(__file__).resolve().parent
d=json.loads((p/'certificate.json').read_text())
original=json.loads((p.parent.parent.parent/'verification/midpoint-extension/-259/maps.json').read_text())
assert [r[0] for r in original]==[1,2,3]
def ev(f,s,t):return sum(c*s**i*t**(4-i) for i,c in enumerate(f))
for q in [7,37]:
    assert (-259)%q==0 and all((z**3-z-210768)%q!=0 for z in range(q))
reduced=[]
for (i,f0,g0,scale0),row in zip(original,d['models'],strict=True):
    f,g=map(lambda a:list(map(int,a)),[row['F'],row['G']])
    a,b,c,e=map(int,row['M']); s2=int(row['square'])
    assert a*e!=b*c and isqrt(s2)**2==s2 and s2>0 and int(row['B'])==1
    for v in range(-2,3):
        assert ev(f0,a*v+b,c*v+e)==s2*ev(f,v,1)
        assert ev(g0,a*v+b,c*v+e)==s2*scale0*ev(g,v,1)
    reduced.append((f,g))
for i,q in [(0,7),(1,3)]:
    f,g=reduced[i]
    assert all(z%q==0 for z in f) and all(z%(q*q)==0 for z in g)
    f=[z//q for z in f];g=[z//(q*q) for z in g]
    assert not any(ev(f,s,t)%q==ev(g,s,t)%q==0 for s in range(q)
                   for t in range(q) if s or t)
f,g=reduced[2]
assert [z%4 for z in f]==[1,0,0,0,1] and all(z%4==0 for z in g)
assert not any(ev(f,s,t)%4 in (0,1) and (ev(g,s,t)-2*ev(f,s,t))%4==0
               for s in range(4) for t in range(4) if s%2 or t%2)
j=-259
a=-(6*j)**2;b=(6*j)**3*(210768-2*j**3+2*j)
characters=[]
for row in d['characters']:
    prime,theta=row['p'],row['z']
    assert all(prime%q for q in range(2,isqrt(prime)+1))
    assert (theta**3+a*theta+b)%prime==0 and (3*theta**2+a)%prime
    values=[(g[4]-theta*f[4])%prime for f,g in reduced]
    bits=[int(not any(x*x%prime==v for x in range(prime))) for v in values]
    assert values==row['vals'] and 0 not in values and bits==row['c']
    characters.append(bits)
assert len({(0,0)}|set(zip(*characters)))==4
print("3 original covers: 6 polynomial changes checked; 3 nonneutral signatures.")
print("Classes 1,2,3 excluded at 7,3,2 respectively, including infinity charts.")
