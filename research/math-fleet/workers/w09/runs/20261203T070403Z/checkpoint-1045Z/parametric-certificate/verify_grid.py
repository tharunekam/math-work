"""Verify stored witnesses without importing the generator, Dinic, or any solver."""
from bisect import bisect_right
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from math import comb, factorial, prod
from pathlib import Path
import gzip
import json
import sys

here=Path(__file__).resolve().parent


def left(n):
    r=2*n-2; counts={};den=n**r
    # Independent recurrence: choose the occupancy of the first among h labeled heavy boxes.
    heavy=[[0]*(r+1) for _ in range(n+1)]
    heavy[0][0]=1
    for h in range(1,n+1):
        for N in range(3*h,r+1):
            heavy[h][N]=sum(comb(N,b)*heavy[h-1][N-b] for b in range(3,N-3*(h-1)+1))
    for z in range(n+1):
        for o in range(n-z+1):
            for t in range(n-z-o+1):
                h=n-z-o-t; N=r-o-2*t
                if N<0 or not heavy[h][N]:continue
                box_choices=factorial(n)//prod(factorial(x) for x in (z,o,t,h))
                low_assignments=factorial(r)//(factorial(N)*2**t)
                key=(z,2*z+o,3*z+2*o+t-(n+2))
                assert min(key)>=0 and key not in counts
                counts[key]=Q(box_choices*low_assignments*heavy[h][N],den)
    assert sum(counts.values())==1
    return counts


def right(n):
    base=Counter()
    for s in range(n):
        q,t=divmod(2*(n-1-s),n)
        for j in range(max(0,t+s-n),min(t,s)+1):
            shape=(q+3,)*j+(q+2,)*(s-j)+(q+1,)*(t-j)+(q,)*(n-s-t+j)
            assert len(shape)==n and sum(shape)==2*n-2
            P=Q((1+(s==0))*comb(n,s)*comb(s,j)*comb(n-s,t-j),2**n*comb(n,t))
            base[shape]+=P
    assert sum(base.values())==1
    # 8 equally weighted choices per matched pair give 6 stay, 1 inward, 1 outward.
    kernels=[{(0,0):1}]
    for _ in range(n//2):
        new=Counter()
        for (i,j),v in kernels[-1].items():
            new[i,j]+=6*v
            new[i+1,j]+=v
            new[i,j+1]+=v
        kernels.append(new)
    out=Counter()
    for shape,w in base.items():
        g=min(shape.count(1),shape.count(3))
        for (inn,ext),mult in kernels[g].items():
            hist=Counter(shape)
            hist[1]-=inn+ext;hist[3]-=inn+ext
            hist[2]+=2*inn;hist[0]+=ext;hist[4]+=ext
            assert min(hist.values())>=0
            H=tuple(sum(max(k-c,0)*num for c,num in hist.items()) for k in (1,2,3))
            key=H[0],H[1],H[2]-(n+2)
            out[key]+=w*Q(mult,8**g)
    assert sum(out.values())==1
    return out


def verify(n,receipt):
    path=here/'grid-witnesses'/f'n{n}.json.gz'
    raw=gzip.decompress(path.read_bytes())
    assert sha256(raw).hexdigest()==receipt['witness_sha256']
    certificate=json.loads(raw);den=certificate['denominator']
    assert certificate['n']==n and den>0 and isinstance(den,int)
    A=left(n); B=right(n)
    levels=[sorted({v[k] for v in B}) for k in range(3)]
    shape=list(map(len,levels))
    assert shape==certificate['grid']==receipt['grid']
    def coarsen(x):
        cell=tuple(bisect_right(axis,val)-1 for axis,val in zip(levels,x))
        assert min(cell)>=0
        return cell
    balance=Counter()
    for dist,sign in [(A,1),(B,-1)]:
        for x,v in dist.items():
            mass=v*den
            assert mass.denominator==1
            balance[coarsen(x)]+=sign*mass.numerator
    assert sum(balance.values())==0
    edges=certificate['edges']
    assert len(edges)==receipt['active_edges']
    assert len({(i,k) for i,k,x in edges})==len(edges)
    for i,k,x in edges:
        assert 0<=i<prod(shape) and k in range(3) and x>0 and isinstance(x,int)
        i0,rem=divmod(i,shape[1]*shape[2]);i1,i2=divmod(rem,shape[2])
        a=(i0,i1,i2)
        assert a[k]>0
        b=tuple(c-1 if j==k else c for j,c in enumerate(a))
        balance[a]-=x;balance[b]+=x
    assert all(x==0 for x in balance.values())
    return len(edges)

if __name__=='__main__':
    records=[json.loads(s) for s in (here/'finite-17-39.jsonl').read_text().splitlines()]
    assert [r['n'] for r in records]==list(range(17,40)) and all(r['passed'] for r in records)
    rows={r['n']:r for r in records}
    target=list(map(int,sys.argv[1:])) or list(rows)
    edges=sum(verify(n,rows[n]) for n in target)
    print(f'Validated {len(target)} dimensions and {edges} positive directed grid edges.')
