from functools import lru_cache
from itertools import combinations, product
from math import comb
import random, json
rng=random.Random(16320261208)

def C(n,k): return comb(n,k) if n>=k else 0
def E(m): return 3*C(m,3)+2*C(m,4)
class Model:
    def __init__(self,m):
        self.m=m; self.w=list(combinations(range(m),2)); self.D=len(self.w)
        self.b=list(combinations(range(self.D),2)); self.bi={x:i for i,x in enumerate(self.b)}
        self.ws={(a,b):i for i,(a,b) in enumerate(self.w)}
        self.N=1<<m
        self.wedge=[[sum((((x>>a&1)*(y>>b&1))^((x>>b&1)*(y>>a&1)))<<i for i,(a,b) in enumerate(self.w)) for y in range(self.N)] for x in range(self.N)]
        self.wf=[]
        for i,j,k,l in combinations(range(m),4):
            self.wf.append(sum(1<<self.bi[tuple(sorted((self.ws[a],self.ws[b])))] for a,b in [((i,j),(k,l)),((i,k),(j,l)),((i,l),(j,k))]))
    def polar(self,p,q):
        return sum((((p>>i&1)*(q>>j&1))^((p>>j&1)*(q>>i&1)))<<k for k,(i,j) in enumerate(self.b))
    @lru_cache(maxsize=None)
    def tetra(self,a,b,c):
        p,q,r=self.wedge[a][b],self.wedge[a][c],self.wedge[b][c]
        return self.polar(p,q)^self.polar(p,r)^self.polar(q,r)
    def rows(self,S):
        a=S[0]; T=[x^a for x in S[1:]]
        return [self.tetra(*sorted((x,y,z))) for x,y,z in combinations(T,3)]
    def K(self,a,b,c,d):
        return self.polar(self.wedge[a][b],self.wedge[c][d])^self.polar(self.wedge[a][c],self.wedge[b][d])
    def radical_rows(self,d):
        es=[1<<i for i in range(self.m)]
        return [self.K(d,b,c,e) for b,c,e in product(es,repeat=3)]
    def cylinder_rows(self,h):
        return [x for i in range(h) for x in self.radical_rows(1<<i)]

def rank(rows):
    piv={}
    for x in rows:
        while x:
            j=x.bit_length()-1
            if j in piv: x^=piv[j]
            else: piv[j]=x;break
    return len(piv)

def parity(x):return x.bit_count()&1

def span(es):
    s=[0]
    for e in es:s+=[x^e for x in s]
    return s

def basis(m):
    es=[]
    for i in range(m):
        s=set(span(es))
        e=rng.choice([x for x in range(1<<m) if x not in s]);es.append(e)
    return es

counts=dict(simplexCylinders=0,arbitraryCylinders=0,tetrahedronRows=0,radicalRankChecks=0,radicalClosureChecks=0,threeFlatSubsets=0,threeFlatMasks=0,descentChecks=0,coordinateChanges=0)
# Exact 3-flat maximum compatible restriction for all polar forms, plus sum-law.
A=Model(3)
for B in range(1<<len(A.b)):
    counts['threeFlatMasks']+=1
    L={}
    for s in combinations(range(8),4):
        a,b,c,d=s; v=parity(A.tetra(a^b,a^c,a^d)&B); k=a^b^c^d
        assert k not in L or L[k]==v;L[k]=v
    assert L[0]==0
    assert all(L[a^b]==(L[a]^L[b]) for a,b in product(range(8),repeat=2))
    assert sum(L.values())==(4 if B else 0)
    for n in range(5,9):
        for s in combinations(range(8),n):
            assert all(not parity(row&B) for row in A.rows(s))==(B==0)
            counts['threeFlatSubsets']+=1
# Cylinder rank and radical rank, arbitrary affine base and coordinate transforms.
for m in range(1,7):
    A=Model(m)
    for h in range(m+1):
        r=m-h; modelU=Model(r); RR=A.cylinder_rows(h)
        assert rank(RR)==E(m)-E(r); counts['radicalRankChecks']+=1
        assert all(not parity(x&f) for x in RR for f in A.wf)
        for j in range(4):
            es=[1<<i for i in range(m)] if j==0 else basis(m)
            H=span(es[:h]); T=[0]+es[h:]; S=[x^y for x in T for y in H]
            rows=A.rows(S); assert rank(rows)==E(m)-E(r)+C(r,3)
            counts['simplexCylinders']+=1;counts['tetrahedronRows']+=len(rows)
            if j: counts['coordinateChanges']+=1
        if r>=2:
            for j in range(5):
                T=sorted(set([0]+[1<<i for i in range(r)]+rng.sample(range(1<<r),rng.randrange(1,1<<r))))
                S=[(t<<h)^x for t in T for x in range(1<<h)]
                rows=A.rows(S); baseRank=rank(modelU.rows(T))
                assert rank(rows)==E(m)-E(r)+baseRank
                assert rank(rows+RR)==rank(rows)
                counts['arbitraryCylinders']+=1;counts['tetrahedronRows']+=len(rows)
                # Every B satisfying the radical constraints has identical parity after projection.
                # Generate B directly from quotient coordinates and random Plucker gauge.
                B=0
                for i,(p,q) in enumerate(A.b):
                    if min(*A.w[p],*A.w[q])>=h and rng.getrandbits(1):B^=1<<i
                for f in A.wf:
                    if rng.getrandbits(1):B^=f
                assert all(not parity(B&x) for x in RR)
                for k in range(30 if len(S)>=4 else 0):
                    a,b,c,d=rng.sample(S,4)
                    def row(q): return A.tetra(*(x^q[0] for x in q[1:]))
                    assert parity(B&row([a,b,c,d]))==parity(B&row([x&~((1<<h)-1) for x in (a,b,c,d)]))
                    counts['descentChecks']+=1
    if m>=2:
        rad=[A.radical_rows(d) for d in range(A.N)]
        for _ in range(24):
            B=rng.getrandbits(len(A.b)); R={d for d in range(A.N) if all(not parity(B&x) for x in rad[d])}
            assert 0 in R and all(a^b in R for a,b in product(R,repeat=2));counts['radicalClosureChecks']+=len(R)**2
print(json.dumps(counts,sort_keys=True))
