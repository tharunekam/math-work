"""Exact Gaussian complementary-denominator transport; research only."""
import json, math, itertools, random
from collections import defaultdict, Counter

def add(z,w): return (z[0]+w[0],z[1]+w[1])
def sub(z,w): return (z[0]-w[0],z[1]-w[1])
def mul(z,w): return (z[0]*w[0]-z[1]*w[1],z[0]*w[1]+z[1]*w[0])
def conj(z): return (z[0],-z[1])
def N(z): return z[0]**2+z[1]**2
def scale(z,k): return (z[0]*k,z[1]*k)
def prod(gs):
    t=(1,0)
    for g in gs:t=mul(t,g)
    return t
def div(z,w):
    a,b=mul(z,conj(w)); q=N(w); assert a%q==b%q==0; return a//q,b//q

def centered(x,q): return (x+q//2)%q-q//2

def representative(z,g):
    """Even-parity numerator u congruent to z modulo g; physical u/g bounded by 2."""
    q=N(g); x,y=mul(z,conj(g)); x,y=centered(x,q),centered(y,q)
    u=div((x,y),conj(g))
    if (u[0]+u[1])%2: u=add(u,g)
    assert (u[0]+u[1])%2==0
    return u

def mod_inverse_gaussian(w,g):
    q=N(g); return scale(conj(w),pow(N(w),-1,q))

def build(gs,hs):
    m=len(gs); U=[set() for _ in gs]; witness=[]
    for i,j in itertools.permutations(range(m),2):
        gi,gj=gs[i],gs[j]; inv=mod_inverse_gaussian(gj,gi)
        for h in hs:
            t=mul(mul(conj(gi),conj(gj)),h)
            u=representative(mul(inv,t),gi)
            v=div(sub(mul(gj,u),t),gi)
            assert (v[0]+v[1])%2==1
            # v/gj belongs to B_j = A_j+1.
            U[i].add(u)
            U[j].add(sub(v,gj))
            witness.append((i,j,u,v,h))
    return U,witness

def primitive(u,g): return math.gcd(N(g),N(u))==1 # stronger than denominator primitivity; not used

def case(gs,hs):
    G=prod(gs); Q=N(G); U,W=build(gs,hs); g=len(gs)
    C=[div(G,gi) for gi in gs]
    A=[{mul(c,u) for u in us} for c,us in zip(C,U)]
    B=[{add(a,G) for a in aa} for aa in A]
    AA=set.union(*A); BB=set.union(*B)
    n=len(AA); assert n==len(BB)==sum(map(len,A))==sum(map(len,B)); assert not AA&BB
    spectra={}; pairs=defaultdict(set)
    for i,j in itertools.product(range(g),repeat=2):
        vals={N(sub(a,b)) for a in A[i] for b in B[j]}; assert 0 not in vals
        spectra[i,j]=vals
        for s in vals:pairs[s].add((i,j))
    labels=set(pairs); d=math.gcd(*labels); assert d==1
    common=set.intersection(*(spectra[i,j] for i,j in itertools.permutations(range(g),2)))
    expected={Q*N(h) for h in hs}; assert expected<=common
    shifted=defaultdict(set)
    for i,j,u,v,h in W:
        a=mul(C[i],u); b=mul(C[j],v)
        assert a in A[i] and b in B[j] and N(sub(a,b))==Q*N(h)
        reverseA=sub(b,G); reverseB=add(a,G)
        assert reverseA in A[j] and reverseB in B[i]
        l=N(sub(reverseA,reverseB)); assert l in spectra[j,i]
        assert Q//math.gcd(Q,l)==N(gs[i])*N(gs[j])
        if i<j: shifted[i,j].add(l)
    assert all(len(s)==len(hs) for s in shifted.values())
    shifted_count=len(set.union(*shifted.values())); assert shifted_count==g*(g-1)*len(hs)//2 and 4*shifted_count>=n
    # Exact denominators of physical labels after division by Q.
    den=Counter(Q//math.gcd(Q,s) for s in labels)
    # Orthogonal matched controls: rotate B_j as a whole by units, preserving each radius.
    rng=random.Random(661); controls=[]
    for k in range(4):
        units=[(0,1) if k==0 else (rng.choice([(1,0),(0,1),(-1,0),(0,-1)])) for j in range(g)]
        BC=set.union(*[{mul(unit,b) for b in bb} for unit,bb in zip(units,B)])
        assert len(BC)==n and not AA&BC
        controls.append(len({N(sub(a,b)) for a in AA for b in BC}))
    maxnorm=max(map(N,AA|BB)); assert maxnorm<Q**2
    return dict(gs=gs,hs=hs,n=n,quotas=list(map(len,A)),Q=Q,primitiveGcd=d,rawRadiusSquared=maxnorm,actualPalette=len(labels),commonOffDiagonal=len(common),expectedCommon=len(expected),crossClassWitnesses=len(W),fullDenominatorWitnesses=shifted_count,denominatorClasses=len(den),integerLabels=den[1],controls=controls,edges=n*n,coordsA=sorted(AA),coordsB=sorted(BB))

def prime(p): return p>=2 and all(p%d for d in range(2,math.isqrt(p)+1))
def gaussian(p):
    assert prime(p) and p%4==1
    for a in range(1,math.isqrt(p)+1):
        b=math.isqrt(p-a*a)
        if a*a+b*b==p:return (a,b)
    raise ValueError(p)

def main():
    cases=[]
    for ps in [[5,13,101],[5,13,101,109],[5,13,101,109,1009],[5,13,101,109,1009,1013],[17,29,1009,1013,10009]]:
        gs=list(map(gaussian,ps))
        for hmax in [3,7,11]:
            hs=[(h,0) for h in range(1,hmax+1,2) if math.gcd(h,math.prod(ps))==1]
            if len(hs)<2:continue
            row=case(gs,hs); cases.append(row)
            print({k:v for k,v in row.items() if k not in ['coordsA','coordsB','gs','hs','Q','rawRadiusSquared']},flush=True)
    # Composite disjoint blocks, separated by multiple orders of magnitude.
    gs=[prod(map(gaussian,ps)) for ps in [[5,13],[17,29],[101,109],[1009,1013],[10009,10037]]]
    hs=[(1,0),(3,0),(7,0),(9,0),(11,0),(19,0)]
    cases.append(case(gs,hs))
    with open('core-results.json','w') as f:json.dump(dict(cases=[{k:v for k,v in c.items() if k not in ['coordsA','coordsB']} for c in cases],totalEdges=sum(c['edges'] for c in cases)),f,indent=2)
if __name__=='__main__':main()
