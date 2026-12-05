"""Generate primitive all-square doubled-mark curves on the other index parities."""
import argparse
import gzip
import json
from itertools import combinations
from math import gcd,isqrt,prod
from pathlib import Path

def models(start,stop,last,blocklist):
    # The common index gcd gives the same primitive family at another Pell unit.
    inds=[(i,j,k) for i,j,k in combinations(range(1,last+1),3)
          if gcd(i,gcd(j,k))==1 and sum(s%2==0 for s in (i,j,k))!=1]
    for n in range(start,stop+1):
        roots=[0,1]
        for m in range(2,last+1):
            roots.append(2*n*roots[-1]-roots[-2])
        for i,j,k in inds:
            abc=tuple(roots[m]**2 for m in (i,j,k))
            assert gcd(abc[0],gcd(abc[1],abc[2]))==1
            if abc in blocklist:continue
            yield n,(i,j,k),abc
def read_blocklist(paths):
    keys=set()
    for p in paths:
        f=gzip.open(p,'rt') if p.suffix=='.gz' else p.open()
        with f:
            for line in f:
                v=json.loads(line)
                if isinstance(v,dict):key=tuple(v['abc'])
                else:key=tuple(map(int,v[0].split(',')))
                keys.add(key)
    return keys
def extra_marks(abc,n,screen):
    a,b,c=abc
    x=n*n-1
    xs={x,*screen}
    v,r=divmod(c-a-b,a*b)
    if not r and v>0:xs.add(v)
    out=[]
    for z in sorted(xs):
        f=prod(1+a*z for a in abc);y=isqrt(f)
        assert y*y==f
        out.append([z,y])
    return out

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('n_start',type=int);p.add_argument('n_stop',type=int);p.add_argument('index',type=int)
    p.add_argument('--exclude',nargs='*',type=Path,default=[])
    p.add_argument('--merge',type=Path);p.add_argument('--strong',type=Path);a=p.parse_args()
    blocks=read_blocklist(a.exclude)
    if a.merge:
        hits={tuple(v[0]):[x for x,_ in v[2]] for v in map(json.loads,a.merge.open())}
        counts={};strong={}
        for n,ids,abc in models(a.n_start,a.n_stop,a.index,blocks):
            marks=extra_marks(abc,n,hits.get(abc,[]))
            counts[len(marks)]=counts.get(len(marks),0)+1
            if len(marks)>=2:strong[abc]=[n,ids,abc,marks]
        print(json.dumps(dict(counts=counts,strong=len(strong))))
        if a.strong:
            with a.strong.open('w') as f:
                for row in strong.values():print(json.dumps(row,separators=(',',':')),file=f)
    else:
        for _,_,abc in models(a.n_start,a.n_stop,a.index,blocks):print(*abc)
