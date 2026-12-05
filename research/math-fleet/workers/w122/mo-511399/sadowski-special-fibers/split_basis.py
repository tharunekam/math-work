"""Check compact generators spanning powers of each possible split-ideal direction."""
from collections import Counter
from itertools import product
from math import gcd,lcm,prod
from pathlib import Path
import gzip,base64,json
from compact_ideals import Data,factor,chi,base_root,local_factor,power,qp
root=Path(__file__).resolve().parent
class Basis:
    def __init__(self,D):
        body=json.loads(gzip.decompress(base64.b64decode((root/f'split-basis-{D}.json.gz.b64').read_bytes())))
        field,self.k,self.primes,self.powers,self.factors,self.terms=body
        assert field==D
        self.D=D;self.R=lcm(*self.powers);fs=factor(self.k)
        assert self.primes==[p for p in sorted(fs) if chi(D,p)==1]
        self.labels=list(product(*(range(-fs[p],fs[p]+1) for p in self.primes)))
        unit=Data(D,1,self.factors,[self.terms[0]],[0])
        self.sign=[unit.sgn[0]];self.side=[]
        for p,r,row in zip(self.primes,self.powers,self.terms[1:],strict=True):
            assert r>=1
            vals=Counter();s=ns=1
            for i,e in row:
                if e%2:s*=unit.sign[i];ns*=unit.normsign[i]
                for loc,val in unit.valuations[i].items():vals[loc]+=e*val
            v={loc:z for loc,z in vals.items() if z}
            assert ns==1 and v in ({(p,0):2*r},{(p,1):2*r}), (p,r,v)
            self.sign.append(s);self.side.append(next(iter(v))[1])
    def residues(self,p,unit_only=False):
        D=self.D;ch=chi(D,p);assert ch and self.k%p
        loc=[local_factor(D,p,a,b,q)[1] for a,b,q in self.factors];out=[]
        for i,terms in enumerate(self.terms[:1] if unit_only else self.terms):
            if ch==1:
                z=[self.sign[i]]*2
                for j,e in terms:
                    for c in (0,1):z[c]=z[c]*pow(loc[j][c],e%(p-1),p)%p
                a=(z[0]+z[1])*pow(2,-1,p)%p;b=(z[0]-z[1])*pow(2*base_root(D,p),-1,p)%p
            else:
                a,b=self.sign[i],0
                for j,e in terms:a,b=qp((a,b),power(loc[j],e%(p*p-1),D,p),D,p)
            if i:
                n=pow(self.primes[i-1],-self.powers[i-1],p);a=a*n%p;b=b*n%p
            assert (a*a-D*b*b)%p==1
            out.append((a,b))
        return out
def group(D,p):
    G=p-chi(D,p);fs=factor(G)
    for t in range(1,p):
        m=D*t*t%p
        if m==1:continue
        inv=pow(1-m,-1,p);z=((1+m)*inv%p,2*t*inv%p)
        if all(power(z,G//q,D,p)!=(1,0) for q in fs):break
    else:
        assert G==2;z=(p-1,0)
    v=(1,0);elements=[]
    for _ in range(G):elements.append(v);v=qp(v,z,D,p)
    assert v==(1,0) and len(set(elements))==G
    return elements
def saturation(data,primes):
    from sympy import primerange
    D=data.D;k=data.k;need=sorted({q for p in primes for q in factor(p-chi(D,p))});cache={};sat={}
    for q in need:
        for v in map(int,primerange(3,750000)):
            if (D*k)%v==0:continue
            n=v-chi(D,v)
            if n%q:continue
            if v not in cache:cache[v]=data.residues(v,True)[0]
            z=cache[v]
            if power(z,n//q,D,v)!=(1,0):
                sat[q]=[v,n,list(z)];break
        else:raise ValueError(('unsaturated prime',q))
    return sat
