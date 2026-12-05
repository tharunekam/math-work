from itertools import combinations
from math import gcd
from functools import reduce
import json, random

def primitive(w):
    g=reduce(gcd,w); w=tuple(x//g for x in w)
    return w if next(x for x in w if x)>0 else tuple(-x for x in w)

def cross(x,y):
    return (x[1]*y[2]-x[2]*y[1],x[2]*y[0]-x[0]*y[2],x[0]*y[1]-x[1]*y[0])

def positive(g):
    a,b,c=g; return a>0 and a*c>b*b

def forms(A,B):
    V=sorted({(x*x,2*x*y,y*y) for u,v in A for s,t in B for x,y in [(u-s,v-t)]})
    assert (0,0,0) not in V
    lines={primitive(tuple(x-y for x,y in zip(i,j))) for i,j in combinations(V,2)}
    L=[]; G={(1,0,1)}
    for p,q,r in sorted(lines):
        d=p-r; e=q; f=p+r; h=d*d+e*e
        if h<=f*f:continue
        L.append((p,q,r)); G.add(primitive((h-f*d,-f*e,h+f*d)))
    for u,v in combinations(L,2):
        g=cross(u,v)
        if not any(g):continue
        if g[0]<0:g=tuple(-x for x in g)
        if positive(g):G.add(primitive(g))
    def score(g):return len({sum(x*y for x,y in zip(g,v)) for v in V})
    g=min(G,key=lambda g:(score(g),sum(map(abs,g)),g))
    return g,score(g),score((1,0,1)),len(V),len(L),len(G)

def hist(A,B,g):
    a,b,c=g;h={}
    for x,y in A:
        for u,v in B:
            X,Y=x-u,y-v;d=a*X*X+2*b*X*Y+c*Y*Y;h[d]=h.get(d,0)+1
    return sorted(h.items())

def grid(R,n):
    A=sorted(((x,y) for x in range(-R,R+1) for y in range(-R,R+1) if (x+y)%2==0),key=lambda p:(p[0]**2+p[1]**2,p))[:n]
    B=sorted(((x,y) for x in range(-R,R+1) for y in range(-R,R+1) if (x+y)%2==1),key=lambda p:(p[0]**2+p[1]**2,p))[:n]
    return A,B

def cases():
    yield 'primitive-six-four',[(1,13),(1,15),(3,13),(12,2),(12,4),(10,4)],[(0,3),(13,14),(2,3),(2,5),(11,12),(11,14)]
    yield 'primitive-six-five',[(0,0),(-13,-9),(-11,-11),(-11,-9),(-11,-7),(-9,-9)],[(-21,-8),(-12,-19),(-12,1),(-10,1),(-1,-10),(-1,-8)]
    yield 'three-value-six',[(1,-11),(0,12),(23,13),(-22,-12),(24,-10),(-23,11)],[(11,24),(-10,-23),(12,1),(-11,0),(13,-22),(-12,23)]
    for n in [6,7,8,9,10,12,16,18,24]:
        yield f'disk-{n}',*grid(6,n)
    rng=random.Random(661)
    for n in [7,8,9,10,12]:
        A,B=grid(5,n+3)
        for i in range(8):
            yield f'trim-{n}-{i}',rng.sample(A,n),rng.sample(B,n)
    yield 'eisenstein-twelve',[(0,0),(1,-2),(1,1),(2,-1),(2,2),(3,-3),(3,0),(4,-2),(4,1),(5,-4),(5,-1),(6,-3)],[(1,-1),(1,0),(2,-2),(2,0),(2,1),(3,-2),(3,-1),(3,1),(4,-3),(4,-1),(4,0),(5,-3)]

if __name__=='__main__':
    rows=[]
    for name,A,B in cases():
        g,k,k0,V,L,G=forms(A,B)
        h=hist(A,B,g);assert len(h)==k and sum(v for _,v in h)==len(A)*len(B) and min(h)[0]>0 and positive(g)
        rows.append(dict(name=name,A=A,B=B,G=g,k=k,baseline=k0,vectors=V,lines=L,candidates=G,hist=h))
        print(name,len(A),k0,k,g,V,L,G,flush=True)
    with open('affine-results.json','w') as f:json.dump(rows,f,indent=2)
