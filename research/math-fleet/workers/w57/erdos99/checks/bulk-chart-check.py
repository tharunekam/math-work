"""Exact finite checks of the chart transport and triple-partition interfaces."""
import functools, hashlib, json, random, sys
from pathlib import Path

DIR = [(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]

def add(a,b): return (a[0]+b[0],a[1]+b[1])
def sub(a,b): return (a[0]-b[0],a[1]-b[1])
def norm(a): return a[0]**2+a[0]*a[1]+a[1]**2
def half(a): return int(a[1]<0 or (a[1]==0 and a[0]<0))
def cmp(a,b):
    if half(a)!=half(b): return half(a)-half(b)
    c=a[0]*b[1]-a[1]*b[0]
    return -1 if c>0 else 1 if c<0 else 0

def triple(z):
    r=(z[0]+2*z[1])%3
    p=sub(z,DIR[r-1]) if r else z
    return (p,add(p,DIR[0]),add(p,DIR[1]))

rng=random.Random(5701212)
counts=dict(meshes=0,vertices=0,chart_adjacencies=0,triangle_labels=0,one_separation_checks=0)
for R in range(4,15):
    for _ in range(12):
        Q=10**9; stretch=Q+20
        vertices=[(i,j) for i in range(-R-2,R+3) for j in range(-R-2,R+3)]
        V=set(vertices)
        shifts={z:(rng.randrange(-2,3),rng.randrange(-2,3)) for z in V}
        shifts[(0,0)]=shifts[(1,0)]=(0,0)
        P={z:(stretch*z[0]+shifts[z][0],stretch*z[1]+shifts[z][1]) for z in V}
        # Nearest ideal pairs are separated: reverse triangle inequality;
        # nonnearest pairs also separated because perturbations have norm <= 4.
        for z in V:
            for d in DIR:
                w=add(z,d)
                if w in V:
                    assert norm(sub(P[w],P[z]))>=Q*Q
                    counts['one_separation_checks']+=1
        assert (stretch-8)**2>=Q*Q
        assert 3*stretch**2> (Q+8)**2
        star={}
        for z in V:
            if all(add(z,d) in V for d in DIR):
                nb=[add(z,d) for d in DIR]
                star[z]=sorted(nb,key=functools.cmp_to_key(lambda a,b:cmp(sub(P[a],P[z]),sub(P[b],P[z]))))
        def follow(steps):
            z=(0,0); prev=None; last=None
            for k in steps:
                ring=star[z]
                if prev is None: offset=ring.index((1,0))
                else: offset=(ring.index(prev)-(last+3)%6)%6
                nxt=ring[(offset+k)%6]
                prev,z,last=z,nxt,k
            return z
        def path(z):
            i,j=z
            return [0 if i>=0 else 3]*abs(i)+[1 if j>=0 else 4]*abs(j)
        labels=[z for z in V if abs(z[0])+abs(z[1])<=R]
        images={z:follow(path(z)) for z in labels}
        assert len(set(images.values()))==len(labels)
        for z,w in images.items():
            assert norm(sub(P[w],(Q*z[0],Q*z[1])))<Q*Q//100
            for k,d in enumerate(DIR):
                t=add(z,d)
                if t in images:
                    assert follow(path(z)+[k])==images[t]
                    counts['chart_adjacencies']+=1
            T=triple(z)
            assert z in T and len(set(T))==3
            assert all(triple(t)==T for t in T)
            assert all(norm(sub(a,b))==1 for a in T for b in T if a!=b)
            counts['triangle_labels']+=1
        counts['meshes']+=1;counts['vertices']+=len(labels)
receipt=dict(counts=counts,python=sys.version,source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),exit=0,scope='Exact oblique-coordinate synthetic perturbed triangular meshes with prescribed nearest-neighbor graph; not a Delaunay or optimizer proof. Exact triple partition and canonical transport consistency tests.')
print(json.dumps(receipt,indent=2))
