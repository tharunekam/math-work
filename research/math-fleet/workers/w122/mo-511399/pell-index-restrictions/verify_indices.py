"""Independent integer/NumPy replay; compute the period via powers of 17+12 sqrt(2)."""
from functools import lru_cache
from math import gcd,isqrt,lcm
from pathlib import Path
import gzip,json,sys
import numpy as np

@lru_cache(maxsize=None)
def states(m):
    # U=3 mod 24 permanently, so (U-3)/24 recovers t in Z/m even for nonunits.
    M=24*m;u,v=3,1;out=[]
    t,w=0,3%m
    while True:
        value=((u-3)%M)//24
        assert value==t
        out.append(value)
        u,v=(17*u+24*v)%M,(12*u+17*v)%M
        t,w=w,(34*w-t+4)%m
        if (t,w)==(0,3%m):break
    return np.array(out,dtype=np.int64)

@lru_cache(maxsize=None)
def squares(m):
    mask=np.zeros(m,dtype=bool);r=np.arange(m,dtype=np.int64);mask[r*r%m]=True
    return mask

def filter_values(t,x,m):
    a=(6*t+1)*t%m;b=(12*t+3)*t%m;c=(6*t+1)*(4*t+1)%m
    return squares(m)[((1+a*x)%m)*((1+b*x)%m)*((1+c*x)%m)%m]

def base():
    doc=json.load(open('pell-indices2520.json'));L=doc['period'];H=doc['height'];mods=doc['moduli']
    xs=np.arange(1,H+1,dtype=np.int64);count=np.zeros(H+1,dtype=np.int32);g=np.full(H+1,L,dtype=np.int32)
    seq=[states(m) for m in mods]
    for S in seq:assert L%len(S)==0
    for n in range(L):
        q=xs
        for m,S in zip(mods,seq):q=q[filter_values(S[n%len(S)],q,m)]
        count[q]+=1;g[q]=np.gcd(g[q],n)
    actual=[(x,int(count[x]),int(g[x])) for x in range(1,H+1) if count[x]]
    assert actual==[(x,c,d) for x,c,d,f in doc['survivors']]
    assert all(isqrt(x+1)**2==x+1 for x,c,d in actual)
    print('independent bounded-height and complete-period replay',L,H,len(actual),flush=True)
    return {x:d for x,c,d in actual if x!=24}

def primes(n):
    a=bytearray([1])*(n+1);a[:2]=b'\0\0'
    for p in range(2,isqrt(n)+1):
        if a[p]:a[p*p:n+1:p]=bytes((n-p*p)//p+1)
    return {i for i,b in enumerate(a) if b}
def main():
    initial=base();combined=initial.copy();raw=primes(20000)|{64,81,125,49,121,169,27,25,16,8,4,9}
    # Period checking uses fast matrix powering so unnecessary orbits are never retained.
    def mul(z,w,m):return ((z[0]*w[0]+2*z[1]*w[1])%m,(z[0]*w[1]+z[1]*w[0])%m)
    def term(n,m):
        M=24*m;unit=(17,12);v=(3,1)
        while n:
            if n&1:v=mul(v,unit,M)
            unit=mul(unit,unit,M);n//=2
        return ((v[0]-3)%M)//24
    for fn in sorted(Path('.').glob('index-factor-*.json')):
        d=json.loads(fn.read_text());L=d['period']
        mods=sorted(m for m in raw if term(L,m)==0 and term(L+1,m)==3%m)
        assert len(mods)==d['accepted_moduli']
        for x,c,g in d['residues']:
            candidates=np.arange(0,L,initial[x],dtype=np.int64)
            for m in mods:
                seq=states(m);t=seq[candidates%len(seq)]
                candidates=candidates[filter_values(t,x,m)]
                if len(candidates)==1:break
            assert candidates[0]==0 and len(candidates)==c and gcd(L,*map(int,candidates))==g
            combined[x]=lcm(combined[x],g)
        print('replayed period',L,flush=True)
    out={'fixed_height':24,'all_other_x_max':65536,'common_required_index_divisor':gcd(*combined.values()),
         'smallest_positive_index_bound':min(combined.values()),'required_divisors':combined}
    Path('index-conclusion.json').write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':main()
