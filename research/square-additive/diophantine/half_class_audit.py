"""Verify the exact parity kernels through independent signed local squareclass characters."""
import argparse,itertools,json,math,time
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
from half_classes import registry
from genus_two_intersections import sqrtq

def row_class(t,c):
    roots=[sqrtq(t+x) for x in c]
    # Coefficients of the odd-in-Y part of prod(Y+s), evaluated at r+c_j.
    coeff=[F(1)]
    for z in roots:
        coeff=[(coeff[k-1] if k else 0)+(coeff[k]*z if k<len(coeff) else 0) for k in range(len(coeff)+1)]
    return [sum(coeff[k]*(t+b)**((k-1)//2) for k in (1,3,5)) for b in c]
def weight(t,z,cs):
    return t+z if t+z else math.prod(t+a for a in cs if t+a)
def add_row(basis,row):
    for k in sorted(basis,reverse=True):
        if row>>k&1:row^=basis[k]
    if row:basis[row.bit_length()-1]=row
def kernel_basis(cols,limit):
    base={};w=len(cols);qmax=0
    for comp in range(5):add_row(base,sum((col[comp]<0)<<j for j,col in enumerate(cols)))
    if len(base)==limit:return base,qmax
    for p in range(3,10000,2):
        if any(p%i==0 for i in range(3,math.isqrt(p)+1,2)):continue
        for k in range(5):
            val=leg=0
            for j,col in enumerate(cols):
                z=col[k];v=z.numerator*z.denominator;e=0
                while not v%p:v//=p;e+=1
                val|=(e&1)<<j;leg|=(pow(v,(p-1)//2,p)==p-1)<<j
            for a in [val,leg]:add_row(base,a)
        assert len(base)<=limit
        if len(base)==limit:qmax=p;break
    assert len(base)==limit;return base,qmax
def integer_sq(q):
    return q>=0 and math.isqrt(q.numerator)**2==q.numerator and math.isqrt(q.denominator)**2==q.denominator
def main():
    cli=argparse.ArgumentParser(description=__doc__);cli.add_argument('--base',type=Path,required=True);cli.add_argument('--extra',type=Path,required=True);cli.add_argument('--out',type=Path,required=True);o=cli.parse_args();start=time.monotonic()
    d=json.loads(o.base.read_bytes());e=json.loads(o.extra.read_bytes());T=d['torsion_subsets'];G=registry([o.base.parent/n for n,s in d['sources']]);bb=dict(d['live']);extra={i:(list(map(F,z)),v) for i,z,v in e['cases']};st=Counter();maxp=0;per=sha256()
    for g in G:
        c=[F(u*u) for u in g['roots']];idx=g['id'];r=sorted(g['known']);extras,allowed=extra.get(idx,([] ,[]));datasets=[([],[[m,0,j] for m,j in bb.get(idx,[[0,0]])])]
        if extras:datasets.append((extras,allowed))
        for pts,raw in datasets:
            A=[row_class(t,c) for t in r]+[[t+b for b in c] for t in pts]+[[weight(-old,b,c) for b in c] for old in c[:4]]
            n=len(A);admitted=[]
            for am,bm,ti in raw:
                tor=sum(1<<h for h in T[ti])
                if tor&16:tor^=31  # The sum of the five Weierstrass points is principal.
                mask=am+(bm<<4)+(tor<<(n-4));admitted.append(mask)
                for j in range(5):assert integer_sq(math.prod((A[k][j] for k in range(n) if mask>>k&1),start=F(1)))
            h=len(admitted);assert h&(h-1)==0 and len(set(admitted))==h
            rr=n-(h.bit_length()-1);B,pmax=kernel_basis(A,rr);maxp=max(pmax,maxp)
            assert all(all((k&mask).bit_count()%2==0 for k in B.values()) for mask in admitted)
            per.update((json.dumps([idx,len(pts),sorted(B.values()),pmax],separators=(',',':'))+'\n').encode());st['verified_cosets']+=1<<n;st['verified_domains']+=1;st['basis_characters']+=rr;st['exact_kernel_members']+=h
    out=dict(base_sha256=sha256(o.base.read_bytes()).hexdigest(),extra_sha256=sha256(o.extra.read_bytes()).hexdigest(),counts=st,largest_prime=maxp,basis_sha256=per.hexdigest(),seconds=time.monotonic()-start);o.out.write_text(json.dumps(out,indent=2)+'\n');print(out,flush=True)
if __name__=='__main__':main()
