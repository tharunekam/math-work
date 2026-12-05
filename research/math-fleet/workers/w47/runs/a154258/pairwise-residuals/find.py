"""Find a family of compatible Fibonacci shifts for each wheel class."""
from argparse import ArgumentParser
from functools import lru_cache
from math import gcd, prod
from pathlib import Path
import json

def catalogue(limit):
    f=[0,1]
    while f[-1]<=limit:
        f.append(f[-2]+f[-1])
    shifts={}
    for s in range(2,len(f)):
        for t in range(2,len(f)):
            b=f[s]+f[t]*f[t]
            if b<=limit and (f[s]%2 or f[t]%2):
                shifts.setdefault(b,(s,t))
    return shifts

def make_graph(xs, primes):
    @lru_cache(None)
    def smooth(d):
        for q in (2,*primes):
            while d%q==0:
                d//=q
        return d==1
    return [sum(1<<j for j in range(len(xs)) if i!=j and smooth(abs(b-xs[j]))) for i,b in enumerate(xs)]

def indices(mask):
    while mask:
        q=mask&-mask
        yield q.bit_length()-1
        mask^=q

def find_clique(g,mask,k):
    if not k: return []
    if mask.bit_count()<k: return None
    order=sorted(indices(mask),key=lambda i:(mask&g[i]).bit_count(),reverse=True)
    for i in order:
        mask^=1<<i
        extend=mask&g[i]
        if extend.bit_count()>=k-1:
            out=find_clique(g,extend,k-1)
            if out is not None: return [i,*out]
    return None

def run(primes,limit,k,out):
    M=2*prod(primes)
    cat=catalogue(limit)
    families=[]
    rows=[]
    for parity in (0,1):
        xs=sorted(x for x in cat if (x+1)%2==parity)
        g=make_graph(xs,primes)
        forbidden=[]
        for n in range(parity,M,2):
            residues=tuple(n%q for q in primes)
            local=next((item for item in forbidden if all(not (mask>>r & 1) for mask,r in zip(item[0],residues))),None)
            if local is None:
                profile=[]
                for q in primes:
                    profile.append(sum(1<<i for i,x in enumerate(xs) if x%q==n%q))
                allowed=g.copy()
                for mask in profile:
                    for i in indices(mask):
                        allowed[i]&=~mask
                picked=find_clique(allowed,(1<<len(xs))-1,k)
                if picked is None:
                    print('failed',n,k,len(xs),flush=True);return
                f=sorted(xs[i] for i in picked)
                c=len(families);families.append(f)
                masks=[]
                for q in primes:
                    res=[x%q for x in f]
                    masks.append(sum(1<<r for r in set(res) if res.count(r)>1))
                forbidden.append((masks,c))
            else:
                c=local[1]
            rows.append((n,c))
    data=dict(wheel=M,primes=primes,bound=limit,k=k,families=families,
              shifts={str(x):cat[x] for x in sorted({x for f in families for x in f})},
              class_to_family=[c for _,c in sorted(rows)])
    Path(out).write_text(json.dumps(data,separators=(',',':'))+'\n')
    print('covered',M,'classes with',k,'pairwise coprime residuals;',len(families),'families, max shift',max(max(f) for f in families),flush=True)

if __name__=='__main__':
    a=ArgumentParser(description=__doc__)
    a.add_argument('--primes',type=int,nargs='+',default=[3,5,7,11])
    a.add_argument('--limit',type=int,default=3000)
    a.add_argument('--k',type=int,default=8)
    a.add_argument('--output',default='cover.json')
    a=a.parse_args()
    run(a.primes,a.limit,a.k,a.output)
