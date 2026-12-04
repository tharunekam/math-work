"""Exact full distance, collinearity and incidence calculations for the two known pinned examples."""
import itertools
import json
from collections import Counter
from fractions import Fraction as F
from math import comb
import sympy as S

class Cyclotomic:
    def __init__(self,n):
        x=S.Symbol('x')
        phi=[int(v) for v in reversed(S.Poly(S.cyclotomic_poly(n,x),x).all_coeffs())]
        self.n=n
        self.one=(1,)+(0,)*(len(phi)-2)
        self.zero=tuple(0 for _ in self.one)
        self.powers=[self.one]
        for j in range(n):
            v=(0,)+self.powers[-1]
            self.powers.append(tuple(a-v[-1]*b for a,b in zip(v[:-1],phi[:-1])))
        assert self.powers.pop()==self.one
    def z(self,j):return self.powers[j%self.n]
    def conj(self,p):
        return tuple(sum(u*self.z(-j)[k] for j,u in enumerate(p)) for k in range(len(p)))
    def prod(self,p,q):
        return tuple(sum(a*b*self.z(i+j)[k] for i,a in enumerate(p) for j,b in enumerate(q) if a and b) for k in range(len(p)))
    def add(self,p,q):return tuple(a+b for a,b in zip(p,q))
    def sub(self,p,q):return tuple(a-b for a,b in zip(p,q))

def matrix(field,points):
    diff={(a,b):field.sub(points[a],points[b]) for a,b in itertools.permutations(range(len(points)),2)}
    values={}
    M=[[-1]*len(points) for _ in points]
    for (a,b),v in diff.items():
        z=field.prod(v,field.conj(v))
        assert z!=field.zero
        M[a][b]=values.setdefault(z,len(values))
    # Double the imaginary component of a product by subtracting its conjugate.
    for a,b,c in itertools.combinations(range(len(points)),3):
        z=field.prod(diff[a,b],field.conj(diff[a,c]))
        assert field.sub(z,field.conj(z))!=field.zero
    return M

def stats(M,kept,diam):
    ed=list(itertools.combinations(kept,2))
    centers={v for a,b in ed if M[a][b]==diam for v in (a,b)}
    assert centers
    n=len(kept)
    bins=Counter()
    pins=Counter()
    for p in kept:
        groups=Counter(M[p][q] for q in kept if q!=p)
        pins[len(groups)]+=1
        bins.update(groups.values())
    W=sum(comb(j,2)*count for j,count in bins.items())
    T=sum(max(0,2*j-3)*count for j,count in bins.items())
    C=comb(n,2)
    blocks=Counter(sum(M[p][a]==M[p][b] for p in kept if p not in (a,b)) for a,b in ed)
    assert not set(blocks)-{0,1,2} and blocks[2]-blocks[0]==W-C
    bound=3*n//2+3*(n-len(centers))
    return {"n":n,"global_distances":len({M[a][b] for a,b in ed}),"diameter_endpoints":len(centers),"pinned_counts":dict(sorted(pins.items())),"spoke_bin_sizes":dict(sorted(bins.items())),"base_multiplicities":dict(sorted(blocks.items())),"W":W,"B2_minus_B0":W-C,"T":T,"T_minus_C":T-C,"diameter_adjusted_hypothesis_threshold":bound,"raw_margin":W-C-bound,"truncated_margin":T-C-bound}

def harborth():
    K=Cyclotomic(24)
    # The central square's coordinates are (±a,±a), a=(sqrt3-1)/2.
    sq3=K.add(K.z(2),K.z(-2))
    a=tuple(F(t,2) for t in K.sub(sq3,K.one))
    I=K.z(6)
    P=[K.z(k) for k in (0,6,12,18)]
    for fx,fy in itertools.product((-1,1),repeat=2):
        P.append(K.prod(a,K.add(tuple(fx*z for z in K.one),tuple(fy*z for z in I))))
    M=matrix(K,P)
    return stats(M,list(range(8)),M[0][2])

def xichuan():
    K=Cyclotomic(42)
    r=K.sub(K.zero,K.add(K.z(12),K.z(-12)))  # -2cos(4pi/7) = 2cos(3pi/7)
    P=[K.z(2*j) for j in range(21)]+[K.prod(r,K.z(2*j+1)) for j in range(21)]
    M=matrix(K,P)
    diam=M[0][10]
    # The diameter remains after two deletions. Examine representatives under rotation.
    types={}
    for outer,inner in ((0,0),(0,1),(1,1)):
        for d in range(21):
            i,j=21*outer,21*inner+d
            if i==j:continue
            kept=[t for t in range(42) if t not in (i,j)]
            row=stats(M,kept,diam)
            key=f'{outer},{inner}'
            if key not in types or row['truncated_margin']>types[key]['margin']:
                types[key]={'deleted':[i,j],'margin':row['truncated_margin'],'raw_margin':row['raw_margin']}
    return {"full":stats(M,list(range(42)),diam),"two_deletion_maxima":types}

if __name__=='__main__': print(json.dumps({"harborth":harborth(),"xichuan":xichuan()},indent=2,sort_keys=True))
