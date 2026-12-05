"""Complete rational normalization search on the pairs retained by split_pairs.py."""
from bisect import bisect_left, bisect_right
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import cache
from itertools import permutations
from math import gcd, isqrt, lcm, prod
from pathlib import Path
from sympy import factorint, isprime
import json
import sys

p = Path(__file__).resolve().parent
certs = {}

@cache
def factors(n):
    f = {int(k):int(v) for k,v in factorint(n).items()}
    assert prod(k**v for k,v in f.items())==n
    for k in f:
        certify(k)
    return f

@cache
def certify(n):
    assert isprime(n)
    if n < 2**64:
        return
    # Lucas' primality criterion, allowing a separate witness for each prime q|n-1.
    f=factors(n-1); witnesses={}
    for q in f:
        a=2
        while pow(a,n-1,n)!=1 or gcd(pow(a,(n-1)//q,n)-1,n)!=1:
            a+=1
        witnesses[q]=a
    certs[n]={'factorization_of_p_minus_1':f,'bases':witnesses}

def candidates(g, l, roots, bound):
    choices=[]
    for k,j in permutations(range(3),2):
        if k==2: continue
        top=(g[k]-1)//(l*(roots[2]-roots[k]))
        D=l*(roots[k]-roots[j]); u=gcd(g[k],g[j],D)
        a,b,d=g[k]//u,g[j]//u,D//u
        choices.append((a.bit_length()+b.bit_length(),top,k,j,a,b,d))
    _,top,k,j,a,b,d=min(choices)
    if min(bound)<1000:
        k=min(range(2),key=bound.__getitem__)
        return k,range(1,bound[k]+1)
    fs=Counter(factors(a));fs.update(factors(b))
    low,high=sorted((a+d,a+d*top)); low=max(low,1)
    sides=[[1],[1]]
    for q,e in sorted(fs.items(),key=lambda x:-x[1]):
        side=min(range(2),key=lambda i:len(sides[i]))
        sides[side]=[v*q**j for v in sides[side] for j in range(e+1) if v*q**j<=high]
    left,right=sides
    right.sort()
    ds=[]
    for v in left:
        ilo=bisect_left(right,(low+v-1)//v);ihi=bisect_right(right,high//v)
        for w in right[ilo:ihi]:
            n,r=divmod(v*w-a,d)
            if not r and 1<=n<=top: ds.append(n)
    return k,ds

def edge(E,v,w,stats):
    l=lcm(v.denominator,w.denominator)
    g=[gcd(v.numerator-v.denominator*r,w.numerator-w.denominator*r) for r in E]
    top=[(g[i]-1)//(l*(E[-1]-E[i])) for i in range(2)]
    assert min(top)>=1
    k,qs=candidates(g,l,E,top)
    stats['candidate_q']+=len(qs)
    for q in qs:
        o=E[k]+Q(g[k],q*l)
        if not E[-1]<o<min(v,w):continue
        ratios=[Q(g[i],l)/(o-e) for i,e in enumerate(E)]
        if not all(r.denominator==1 for r in ratios):continue
        diffs=[o-r for r in E]
        h=Q(lcm(*(d.numerator for d in diffs)),gcd(*(d.denominator for d in diffs)))
        slopes=sorted(h/d for d in diffs)
        xs=[(z-o)/h for z in (v,w)]
        assert all(z.denominator==1 for z in slopes+xs) and gcd(*map(int,slopes))==1
        slopes=tuple(map(int,slopes));xs=list(map(int,xs))
        ys=[prod(1+a*x for a in slopes) for x in xs]
        if isqrt(ys[0])**2!=ys[0]:continue
        assert isqrt(ys[1])**2==ys[1]
        yield slopes,xs

def run(name):
    out=[]
    for line in (p/name).read_text().splitlines():
        row=json.loads(line)
        if row[0]=='edge':
            _,roots,sign,v,w=row
            if not out or out[-1]['roots']!=roots:
                out.append({'roots':roots,'stats':Counter(),'hits':defaultdict(set)})
            s=out[-1]; s['stats']['edges']+=1
            for abc,xs in edge(sorted(sign*e for e in roots),Q(v),Q(w),s['stats']):
                s['hits'][abc].update(xs)
        else:
            assert row[0]==out[-1]['roots'] and row[2]==out[-1]['stats']['edges']
            out[-1]['possible_pairs']=row[1];out[-1]['gcd_tests']=row[6]
            out[-1]['hits']=[[a, sorted(x)] for a,x in sorted(out[-1]['hits'].items())]
            print(out[-1],flush=True)
    (p/(name+'.results.json')).write_text(json.dumps(out,indent=2)+'\n')
    (p/(name+'.prime-certs.json')).write_text(json.dumps(certs,indent=2)+'\n')

if __name__=='__main__':
    run(sys.argv[1])
