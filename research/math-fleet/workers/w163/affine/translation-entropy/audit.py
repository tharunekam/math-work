from itertools import combinations
from random import Random
from math import sqrt
import json

def rank(rows):
    p={}
    for x in rows:
        while x:
            j=x.bit_length()-1
            if j not in p:p[j]=x;break
            x^=p[j]
    return len(p)

def plane(x,y):return tuple(sorted((x,y,x^y)))

def setup(A):
    ps={p:i for i,p in enumerate(sorted({plane(x^y,x^z) for x,y,z in combinations(A,3)}))}
    def bit(x,y,z):return 0 if len({x,y,z})<3 else 1<<ps[plane(x^y,x^z)]
    a=A[0];g=lambda x,y:bit(a,x,y)
    rows=[g(x,y)^g(x,z)^g(y,z)^bit(x,y,z) for x,y,z in combinations(A[1:],3)]
    groups={}
    for x,y in combinations(A,2):groups.setdefault(x^y,[]).append((x,y))
    return ps,g,rows,groups

def encode(A,T,data):
    ps,g,rows,groups=data;S=set(A);enc=[];potential=0;components=0;local=0;earliest=0
    for t in T:
        At=[x for x in A if x^t in S];o=At[0]
        U={x:g(x^t,o^t)^g(x,o) for x in At}
        enc.extend(U.values());potential+=len(At)
        for x,y in combinations(At,2):
            # Verify that the translated cut equation is in the tetrahedron span.
            assert rank(rows+[g(x^t,y^t)^g(x,y)^U[x]^U[y]])==rank(rows)
            local+=1
    for d,edges in groups.items():
        parent=list(range(len(edges)))
        def find(x):
            while parent[x]!=x:parent[x]=parent[parent[x]];x=parent[x]
            return x
        for i,(x,y) in enumerate(edges):
            earlier=0
            for j,(u,v) in enumerate(edges[:i]):
                if x^u in T or x^v in T:
                    parent[find(i)]=find(j);earlier+=1
            earliest+=earlier==0
        reps=[i for i in range(len(edges)) if find(i)==i]
        components+=len(reps);enc.extend(g(*edges[i]) for i in reps)
    assert components<=earliest and len(enc)==potential+components
    assert rank(rows+enc)==len(ps)
    return potential,components,earliest,local

def run():
    rng=Random(16313)
    shapes=[[0]+[i for i in range(1,8) if mask>>(i-1)&1] for mask in range(128)]
    for m in (4,5,6):
        for _ in range(60):
            n=rng.randrange(3,min(17,1<<m)+1);shapes.append([0]+sorted(rng.sample(range(1,1<<m),n-1)))
    shapes.append([0,3,10,11,12,15,19,21,27,30])
    out=dict(shapes=0,rankInjections=0,translationEquations=0,exactSamplingMasks=0,exactExpectationChecks=0,nontrivialExcess=0,planeIncidences=0)
    for A in shapes:
        n=len(A);data=setup(A);ps,g,rows,groups=data;t=len(groups);c=len(ps)-rank(rows)
        assert c*c<=4*t*n*(n-1) and 6*len(ps)>=t*(n-2)
        out['shapes']+=1;out['planeIncidences']+=t
        incidence=[sum(1<<x for x in p) for p in ps]
        out['nontrivialExcess']+=c>rank(incidence)
        if not t:continue
        D=sorted(groups)
        if t<=7:
            pot=comp=ear=0
            for mask in range(1<<t):
                T={d for i,d in enumerate(D) if mask>>i&1};P,C,E,L=encode(A,T,data)
                pot+=P;comp+=C;ear+=E;out['rankInjections']+=1;out['translationEquations']+=L;out['exactSamplingMasks']+=1
            # At p=1/2, potential expectation is n(n-1)/2; exact earliest
            # expectation for each j is 4^-j, represented with a common denominator.
            assert 2*pot==n*(n-1)*(1<<t)
            maxj=max(len(e)-1 for e in groups.values());den=4**maxj
            expect=sum(4**(maxj-j) for e in groups.values() for j in range(len(e)))
            assert ear*den==(1<<t)*expect and comp<=ear
            out['exactExpectationChecks']+=1
        else:
            p=sqrt(t/(n*(n-1)))
            for _ in range(4):
                T={d for d in D if rng.random()<p};P,C,E,L=encode(A,T,data)
                out['rankInjections']+=1;out['translationEquations']+=L
    return out
if __name__=='__main__':print(json.dumps(run(),sort_keys=True))
