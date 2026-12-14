from itertools import product
from math import isqrt, gcd, prod
from collections import defaultdict
from functools import reduce

POOLS=[(7,13,43,61),(7,19,103,127),(13,31,157,181)]
SPECS=[(1,1,'random'),(1,4,'random'),(1,7,'random'),(2,4,'random'),(6,1,'random'),(6,1,'orbit'),(6,4,'random'),(6,4,'orbit')]
EXPECTED=[
(906,14,76,49005932,43430160179492,4,4,0),(927,38,244,518071963,1543880985743023,4,4,0),(948,62,436,1579971146,7709570185106090,4,4,0),(928,76,965,1954165456,5322753482691688,16,14,0),(1619,84,2567,1692984700,1557832610205280,143,143,0),(1088,84,453,322680022,338802756551098,144,144,0),(932,228,8194,16829043971,47212470639669377,144,137,8),(1463,228,1440,3032534555,8938824220757783,144,138,12),
(906,14,76,395538371,3042649489591913,4,4,0),(927,38,244,3827310340,85236517604921668,4,4,0),(948,62,436,11464286312,404127736045210940,4,4,0),(1282,76,971,14422285001,290364840467939639,16,16,0),(911,84,2680,13113956107,91439507590314211,143,143,0),(911,84,456,2393820336,18734386780945872,144,144,0),(932,228,8615,130659286593,2736092482270150245,143,143,0),(1286,228,1457,21689489503,438822781098373219,144,144,0),
(1524,14,76,2470725383,115078778801671049,4,4,0),(1545,38,244,24170948270,3283517473110010826,4,4,0),(1566,62,436,76827402741,18458753674458215919,4,4,0),(1546,76,975,96389211804,13047626924095405068,16,16,0),(2060,84,2700,84357433427,3651375093031849277,144,144,0),(1529,84,456,13909621428,575698481482094076,144,144,0),(2258,228,8751,866587260078,117673510937570954052,144,144,0),(2258,228,1463,141390044219,18313668955065743159,144,144,0)]

def norm(z):
    x,y=z; return (x*x+y*y+(x-y)**2)//2

def mul(a,b):
    x,y=a; u,v=b; return x*u-y*v,x*v+y*u-y*v

def add(a,b): return a[0]+b[0],a[1]+b[1]
def sub(a,b): return a[0]-b[0],a[1]-b[1]
def conjugate(z): return z[0]-z[1],-z[1]
def disk(t):
    R=isqrt(2*t)+1
    return [z for z in product(range(-R,R+1),repeat=2) if norm(z)<=t]
def factors(p):
    R=isqrt(2*p)+1
    return next(z for z in product(range(1,R+1),repeat=2) if norm(z)==p)
def nearest(x,p): return (1 if x>=0 else -1)*((2*abs(x)+p)//(2*p))
def construct(ps,c,t,mode,seed):
    gs=list(map(factors,ps)); H=reduce(mul,gs,(1,0)); P=prod(ps)
    assert norm(H)==P
    roots=[(-x*pow(y,-1,p))%p for (x,y),p in zip(gs,ps)]
    assert all((r*r+r+1)%p==0 and (2*r+1)%p for r,p in zip(roots,ps))
    def tag(z): return tuple((z[0]+r*z[1])%p for r,p in zip(roots,ps))
    def center(a): return sub(a,mul(H,tuple(nearest(x,P) for x in mul(a,conjugate(H)))))
    def rand():
        nonlocal seed
        seed=(1664525*seed+1013904223)%(2**32)
        return seed%61-30
    used=set(); w=disk(t); units=[z for z in disk(1) if norm(z)==1]
    def side(ideals):
        out=[]
        for i,g in enumerate(ideals):
            k=0
            for _ in range(2000):
                a=center(mul(g,(rand(),rand())))
                cand=[mul(u,a) for u in units] if mode=='orbit' else [a]
                keys=set(map(tag,cand))
                if len(keys)!=len(cand) or keys&used or k+len(cand)>c: continue
                used.update(keys); k+=len(cand)
                out.extend((i,add(x,mul(H,v))) for x in cand for v in w)
                if k==c: break
            assert k==c
        return out
    return side([mul(gs[0],gs[1]),mul(gs[2],gs[3])]),side([mul(gs[0],gs[2]),mul(gs[1],gs[3])]),P,tag

def replay(ps,spec,expected):
    seed,n,K,s1,s2,ng,ni,nchecks=expected
    A,B,P,tag=construct(ps,*spec,seed); AA={z for _,z in A}; BB={z for _,z in B}
    assert len(A)==len(B)==len(AA)==len(BB)==n and AA.isdisjoint(BB)
    assert max(map(norm,AA|BB))<P*P
    if spec[2]=='orbit':
        for u in disk(1):
            if norm(u)==1:
                assert {mul(u,z) for z in AA}==AA and {mul(u,z) for z in BB}==BB
    L=set(); G=defaultdict(set)
    for (i,a),(j,b) in product(A,B):
        z=sub(b,a); l=norm(z)
        assert l>0 and l%ps[2*i+j]==0
        L.add(l); G[tag(z)].add(z)
    assert reduce(gcd,L)==1 and all(any(l%p==0 for l in L) for p in ps)
    assert (len(L),sum(L),sum(l*l for l in L),len(G))==(K,s1,s2,ng)
    injections=checks=0
    for tag0,Z in G.items():
        C=prod(p for p,r in zip(ps,tag0) if r==0); M=P*(P//C)
        spans=[max(v)-min(v) for v in ([z[0] for z in Z],[z[1] for z in Z],[z[0]-z[1] for z in Z])]
        D=sum(s*s for s in spans)//2
        injections+=D<M
        F=defaultdict(list)
        for z in Z:
            l=norm(z); assert l%C==0; F[l].append(z)
        for l,f in F.items():
            assert len(f)<=len(disk(D//M))
            if M>3*l: assert len(f)<=2
            for i,z in enumerate(f):
                for zz in f[:i]:
                    assert norm(sub(z,zz))%M==0
                    checks+=1
    assert (injections,checks)==(ni,nchecks)
    return n*n

def compact(n):
    points=sorted(disk(4*n),key=lambda z:(norm(z),z))[:2*n]
    assert len(points)==2*n
    return len({norm(sub(b,a)) for a,b in product(points[::2],points[1::2])})

if __name__=='__main__':
    cases=list(product(POOLS,SPECS)); edges=sum(replay(ps,sp,e) for (ps,sp),e in zip(cases,EXPECTED))
    controls={n:compact(n) for n in sorted({e[1] for e in EXPECTED})}
    assert all(e[2]>controls[e[1]] for e in EXPECTED)
    print('24 exact independent Python reconstructions; mixed edges',edges)
    print('All cardinalities, label moments, coset counts, injection counts and chord checks match.')
    print('Compact lattice controls:',controls)
    print('All 12 unit-orbit color invariance checks and primitive/subperiod/coverage tests passed.' if False else 'All six orbit configurations invariant under every unit; all 24 primitive/subperiod/coverage tests passed.')
