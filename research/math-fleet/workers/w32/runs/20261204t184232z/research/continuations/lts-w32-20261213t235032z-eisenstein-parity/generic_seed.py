"""Independent exact finite certificate in doubled Cartesian coordinates."""
from collections import Counter
from fractions import Fraction
import json

H = [(0,0),(2,0),(-2,0),(-1,1),(1,-1),(1,1),(-1,-1)]

def add(a,b): return a[0]+b[0],a[1]+b[1]
def sub(a,b): return a[0]-b[0],a[1]-b[1]
def conj(a): return a[0],-a[1]
def mul(a,b):
    u,v=a; x,y=b
    assert (u*x-3*v*y)%2==0 and (u*y+v*x)%2==0
    return (u*x-3*v*y)//2,(u*y+v*x)//2

def norm(a):
    u,v=a
    assert (u*u+3*v*v)%4==0
    return (u*u+3*v*v)//4

def residue(a): return (((a[0]+a[1])//2)&1)+2*(a[1]&1)
def cart(a): return 2*a[0]-a[1],a[1]
def digest(labels):
    h=14695981039346656037
    for z in sorted(labels):
        for c in str(z)+'\n': h=((h^ord(c))*1099511628211)%(1<<64)
    return f'{h:016x}'

w=[cart((10,1)),cart((9,-1))]
S={add(mul(w[0],a),mul(w[1],b)) for a in H for b in H}
D=Counter(sub(a,b) for a in S for b in S)
freq=Counter(residue(z) for z in D)
forms={0:set(),1:set()}
for a in D:
    for b in D:
        E=norm(a)+norm(b); C=mul(a,conj(b))
        forms[(E+C[0])%2].add((E,C))
rotations=Counter()
for a in D:
    if a==(0,0): continue
    for b in D:
        if norm(a)!=norm(b): continue
        c=mul(b,conj(a)); q=norm(a)
        rotations[(Fraction(c[0],q),Fraction(c[1],q))]+=1
units={tuple(map(Fraction,u)) for u in H if u!=(0,0)}
max_overlap=max(n+1 for u,n in rotations.items() if u not in units)
local=dict(seed_size=len(S),difference_size=len(D),energy=sum(v*v for v in D.values()),residue_frequencies=[freq[i] for i in range(4)],odd_generic=len(forms[1]),even_generic=len(forms[0]),rotation_count=len(rotations),max_nonunit_overlap=max_overlap,max_norm_shell=max(Counter(map(norm,D)).values()))
assert local==dict(seed_size=49,difference_size=361,energy=30625,residue_frequencies=[97,88,88,88],odd_generic=8194,even_generic=2808,rotation_count=234,max_nonunit_overlap=19,max_norm_shell=12)

def direct(weights,chars,expected):
    P=[((0,0),0)]
    for z,c in zip(map(cart,weights),chars):
        P=[(add(x,mul(z,d)),p^((residue(d)&c).bit_count()%2)) for x,p in P for d in H]
    # The alphabet enumeration differs from sweep.js; the surviving palette is deletion invariant.
    A=[z for z,p in P if p==0]; B=[z for z,p in P if p==1]
    (A if len(A)>len(B) else B).pop()
    assert len(A)==len(B) and len(set(A+B))==len(A)+len(B)
    labels={norm(sub(a,b)) for a in A for b in B}
    assert len(labels)==expected
    return dict(weights=weights,chars=chars,n=len(A),K=len(labels),edges=len(A)*len(B),hash=digest(labels))

out=dict(local=local,direct=[direct([(-163,102),(-122,145),(-267,-145),(-265,-102)],[1,2,3,1],7746),direct([(25,-218),(230,-3),(173,-90),(250,43)],[1,2,1,2],15212)])
assert out['direct'][0]['hash']=='d869ed1480851620'
assert out['direct'][1]['hash']=='d55e8302e5ecd379'
print(json.dumps(out,indent=2))
