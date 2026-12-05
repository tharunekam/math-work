"""Restrict global full two-descent classes by necessary local integrality at all bad primes."""
from fractions import Fraction as Q
from itertools import combinations
from math import prod,isqrt
from pathlib import Path
import json,sys
from local_rank import symbol,insert
root=Path(__file__).resolve().parent
def span(basis):
    points=[0]
    for v in basis: points += [x^v for x in points]
    return points
def mask(q,S):
    q=Q(q);z=abs(q.numerator*q.denominator);res=int(q<0)
    for j,p in enumerate(S[1:],1):
        while z%p==0:res^=1<<j;z//=p
    assert isqrt(z)**2==z,(q,z)
    return res
def integer(bits,S):return prod(p for j,p in enumerate(S) if bits>>j&1)
def kernel(row):
    e=row['roots'];S=[-1]+row['primes'];n=len(S);piv={}
    for j,p in enumerate(S[1:],1):
        support=[any((x-y)%p==0 for y in e if y!=x) for x in e]
        for present,word in zip(support,[1<<j,1<<(n+j),(1<<j)|(1<<(n+j))]):
            if not present:insert(piv,word)
    insert(piv,1|(1<<n))
    for p,img,_ in row['places']:
        k=3 if p==2 else 2
        vals=[symbol(s,p) for s in S]
        cols=vals+[v<<k for v in vals]
        for w in range(1<<(2*k)):
            if all((w&x).bit_count()%2==0 for x in img):
                insert(piv,sum(((w&v).bit_count()%2)<<i for i,v in enumerate(cols)))
    basis=[]
    for i in range(2*n):
        if i in piv:continue
        v=1<<i
        for k,h in sorted(piv.items()): v^=((v&h).bit_count()%2)<<k
        assert all(not (v&h).bit_count()%2 for h in piv.values())
        basis.append(v)
    assert len(basis)==row['upper']+2
    return S,span(basis)
def necessary(p,coeff,ds):
    if p==2:
        # Modulo 256 is necessary even when a square is highly divisible by two.
        m=256
        squares={i*i%m for i in range(m)}
        residues=[{d*z%m for z in squares} for d in ds]
        return any(all((1+a*x)%m in sq for a,sq in zip(coeff,residues)) for x in range(m))
    if any(a%p==0 and (d%p==0 or pow(d%p,(p-1)//2,p)!=1) for a,d in zip(coeff,ds)): return False
    forced={-pow(a,-1,p)%p for a,d in zip(coeff,ds) if d%p==0}
    if len(forced)>1:return False
    if len(forced)==1: candidates=forced
    elif p<=97:candidates=range(p)
    else:return True
    for x in candidates:
        ok=True
        for a,d in zip(coeff,ds):
            v=(a*x+1)%p
            if d%p and v and pow(v*d%p,(p-1)//2,p)!=1:ok=False;break
            if d%p==0 and v!=0:ok=False;break
        if ok:return True
    return False
def solve(row):
    t=row['t'];b=12*t+7;c=12*t*t+19*t+8;A=b*c;S,points=kernel(row);n=len(S);M=(1<<n)-1
    cls=[]
    for v in points:
        u,w=v&M,v>>n
        ds=[integer(k^mask(d,S),S) for k,d in [(u^w,A),(w,c),(u,b)]]
        if min(ds)>0:cls.append(ds)
    positive=len(cls)
    stages=[]
    for p in [2]+[l for l in S[1:] if l!=2]:
        cls=[ds for ds in cls if necessary(p,[1,b,c],ds)]
        stages.append([p,len(cls)])
    marks=[0,t,4*t+1,(21*t+13-3*row['s'])//2,(21*t+13+3*row['s'])//2,(16*t*t+20*t+5)*(144*t**3+276*t*t+157*t+24)]
    known={}
    for x in marks:
        ds=tuple(integer(mask(1+a*x,S),S) for a in [1,b,c])
        assert list(ds) in cls
        known.setdefault(ds,[]).append(x)
    return dict(t=t,upper=row['upper'],selmer_classes=len(points),positive_classes=positive,integral_candidates=len(cls),stages=stages,classes=[dict(squarefree=ds,known=known.get(tuple(ds),[])) for ds in cls])
if __name__=='__main__':
    records=[solve(r) for r in map(json.loads,(root/'seed-ranks.jsonl').read_text().splitlines())]
    (root/'integral-classes.json').write_text(json.dumps(records,indent=1)+'\n')
    for r in records:print(r['t'],r['selmer_classes'],r['positive_classes'],r['integral_candidates'],sum(bool(c['known']) for c in r['classes']))
