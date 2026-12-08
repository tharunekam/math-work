"""Search two-neighbor completions of a fixed edge on a symmetric elliptic triple."""
import argparse,json
from fractions import Fraction as F
from itertools import combinations_with_replacement,product
from math import isqrt,prod
from pathlib import Path
from symmetric_completion import group,multiples,partial_sums,root

def neg(P,p=None):
    if P is None:return None
    x,y=P
    return x,(-y if p is None else -y%p)

def reduce_point(P,p):
    if P is None or P[0].denominator%p==0:return None
    x,y=P
    return (x.numerator*pow(x.denominator,-1,p)%p,y.numerator*pow(y.denominator,-1,p)%p)

def projective_gate(p,A,edge,base,centers,candidates,bound):
    add=group([v%p for v in A],p)
    quotient=partial_sums([multiples(add,reduce_point(P,p),bound,p) for P in base],add)
    buckets={}
    for i,P in enumerate(quotient):buckets[P]=buckets.get(P,0)|(1<<i)
    qr={}
    for y in range(p):qr.setdefault(y*y%p,[]).append(y)
    e=[u.numerator*pow(u.denominator,-1,p)%p for u in edge]
    accepted=[[None],[None]]
    for x in range(p):
        for y in qr.get(prod(x+b for b in A)%p,()):
            for j in range(2):
                if (x+e[j])%p in qr:accepted[j].append((x,y))
    cache={}
    for i,C in enumerate(centers):
        if not any(candidates[i]):continue
        U=neg(reduce_point(C,p),p)
        if U not in cache:
            masks=[0,0]
            for j in range(2):
                for y in accepted[j]:masks[j]|=buckets.get(add(y,U),0)
            cache[U]=masks
        for j in range(2):candidates[i][j]&=cache[U][j]

def main():
    a=argparse.ArgumentParser(description=__doc__);a.add_argument('points',type=Path)
    a.add_argument('search',type=Path);a.add_argument('out',type=Path);a.add_argument('--bound',type=int,required=True)
    a.add_argument('--extra-count',type=int,choices=(1,2,3),default=2)
    args=a.parse_args();chart=json.loads(args.points.read_bytes())['charts'][0];z=chart['z'];A=[2*w*w for w in z]
    orig=next(row for row in json.loads(args.search.read_bytes())['receipts'] if row['triangle']==z)
    assert len(orig['edges'])==1;edge=list(map(F,orig['edges'][0]))
    add=group(A)
    def marked(t):
        roots=[root(t+b) for b in A];assert all(r is not None for r in roots)
        return F(t),prod(roots)
    base=list(map(marked,A));extras=[marked(t) for t in sorted(set(map(F,chart['points']))-set(A))]
    generators=[None]+extras+[neg(P) for P in extras]
    centers={None}
    for _ in range(args.extra_count):centers={add(P,Q) for P in centers for Q in generators}
    centers=sorted(centers,key=lambda C:(C is not None,C))
    width=(2*args.bound+1)**3;full=(1<<width)-1;candidates=[[full,full] for C in centers]
    counts=[]
    for p in range(101,500):
        if any(p%d==0 for d in range(2,isqrt(p)+1)) or len({v%p for v in A})!=3:continue
        if any(t.denominator%p==0 for t in edge):continue
        projective_gate(p,A,edge,base,centers,candidates,args.bound)
        counts.append([p,*[sum(m[j].bit_count() for m in candidates) for j in range(2)]])
        if len(counts)==28:break
    tables=[multiples(add,P,args.bound) for P in base]
    neighbors=[set(),set()];seen={};identities=[0,0]
    for C,sides in zip(centers,candidates,strict=True):
        for j,m in enumerate(sides):
            while m:
                k=m&-m;i=k.bit_length()-1;m^=k
                if i not in seen:
                    u,v=divmod(i,2*args.bound+1);w,x=divmod(u,2*args.bound+1)
                    seen[i]=add(add(tables[0][w],tables[1][x]),tables[2][v])
                P=add(C,seen[i])
                if P is None:identities[j]+=1;continue
                t=P[0]
                if root(t+edge[j]) is not None:
                    assert all(root(t+b) is not None for b in A)
                    neighbors[j].add(t)
    for j in range(2):
        assert (set(A)|{edge[1-j]}).issubset(neighbors[j])
    extra=[neighbors[j]-(set(A)|{edge[1-j]}) for j in range(2)]
    works=[]
    for x,y in product(*extra):
        if root(x+y) is not None:
            rows=A+[edge[1],x];cols=A+[edge[0],y]
            assert all(root(r+c) is not None for r in rows for c in cols)
            works.append([list(map(str,rows)),list(map(str,cols))])
    result=dict(triangle=z,edge=list(map(str,edge)),coefficient_bound=args.bound,max_additional_points=args.extra_count,
                extra_generators=len(extras),distinct_centers=len(centers),translations=width*len(centers),
                prime_gates=counts,identities=identities,additional_neighbors=[sorted(map(str,s)) for s in extra],witnesses=works)
    args.out.write_text(json.dumps(result,indent=2)+'\n');print({k:v for k,v in result.items() if k!='prime_gates'})
if __name__=='__main__':main()
