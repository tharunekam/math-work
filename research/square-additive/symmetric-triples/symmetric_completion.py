"""Complete variable row and column shapes around a symmetric three-by-three core."""
import argparse
import hashlib
import json
import sys
from fractions import Fraction as F
from itertools import combinations
from math import gcd, isqrt, lcm, prod
from pathlib import Path
base=Path(__file__).resolve().parent.parent
engine=next(path for path in (base/'row-extension',base/'square-lattice') if (path/'search_lattice.py').exists())
sys.path.insert(0,str(engine))
from search_lattice import group,multiples,partial_sums

def root(t):
    if t<0:return None
    a,b=isqrt(t.numerator),isqrt(t.denominator)
    return F(a,b) if a*a==t.numerator and b*b==t.denominator else None

def test(triangle,bound,extra=(),mix=False):
    A=tuple(2*z*z for z in triangle)
    add=group(A)
    fixed=[(F(t),prod(root(F(t+b)) for b in A)) for t in A]
    pts=partial_sums([multiples(add,p,bound) for p in fixed],add)
    occupied={q[0] for q in pts if q is not None}
    extra=set(extra)-occupied
    values=occupied|extra
    if mix:
        for x in extra:
            point=(x,prod(root(x+b) for b in A))
            for q in pts:
                translated=add(point,q)
                if translated is not None:values.add(translated[0])
    xs=sorted(values-set(A))
    assert all(root(x+b) is not None for x in xs for b in A)
    size=len(xs)
    candidates=[(1<<size)-(1<<i) for i in range(size)]
    for p in (7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127):
        buckets={}
        vals=[]
        for i,x in enumerate(xs):
            d=x.denominator%p
            v=x.numerator*pow(d,-1,p)%p if d else None
            vals.append(v)
            buckets[v]=buckets.get(v,0)|(1<<i)
        squares={a*a%p for a in range(p)}
        allow={v:buckets.get(None,0)|sum(buckets.get((s-v)%p,0) for s in squares) for v in buckets if v is not None}
        for i,v in enumerate(vals):
            if v is not None:candidates[i]&=allow[v]
    adjacency=[set() for x in xs]
    survivors=sum(mask.bit_count() for mask in candidates)
    for i,m in enumerate(candidates):
        while m:
            b=m&-m;j=b.bit_length()-1;m^=b
            if root(xs[i]+xs[j]) is not None:
                adjacency[i].add(j);adjacency[j].add(i)
    edges=[[str(xs[i]),str(xs[j])] for i,b in enumerate(adjacency) for j in sorted(b) if i<=j]
    witnesses=[]
    near=0
    for i,b in enumerate(adjacency):
        for j in range(i+1,size):
            common=sorted(b&adjacency[j])
            if len(common)>=2:
                for k,l in combinations(common,2):
                    rows=A+(xs[i],xs[j]);cols=A+(xs[k],xs[l])
                    roots=[[root(F(x+y)) for y in cols] for x in rows]
                    assert all(v is not None for row in roots for v in row)
                    witnesses.append({'rows':list(map(str,rows)),'columns':list(map(str,cols)),'roots':[list(map(str,row)) for row in roots]})
                    return dict(triangle=triangle,rows=size,exact_tests=survivors,edges=edges,three_edge_rectangles=near,witnesses=witnesses)
            if len(common)==1:
                near+=len(b|adjacency[j])-1
    return dict(triangle=triangle,rows=size,exact_tests=survivors,edges=edges,three_edge_rectangles=near,witnesses=witnesses)

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--triangles',type=Path,required=True);p.add_argument('--bound',type=int,required=True)
    p.add_argument('--output',type=Path,required=True)
    p.add_argument('--direct',type=Path);p.add_argument('--mix',action='store_true')
    args=p.parse_args()
    raw=args.triangles.read_bytes()
    triangles=set()
    for line in raw.splitlines():
        a,b,c,d=map(int,line.split());s=lcm(b,d)
        t=tuple(sorted((a*(s//b),c*(s//d),s)))
        assert gcd(*t)==1
        triangles.add(t)
    config=dict(triangle_sha256=hashlib.sha256(raw).hexdigest(),bound=args.bound)
    extra={}
    if args.direct:
        data=args.direct.read_bytes();d=json.loads(data)
        assert d['seed_sha256']==config['triangle_sha256']
        extra={tuple(v['z']):list(map(F,v['points'])) for v in d['charts']}
        config.update(direct_sha256=hashlib.sha256(data).hexdigest(),mix=args.mix)
        triangles.intersection_update(extra)
    if args.output.exists():
        old=json.loads(args.output.read_bytes());assert old['config']==config
        receipts=old['receipts']
    else: receipts=[]
    ordered=sorted(triangles,key=lambda v:(v[-1],v))
    for i,t in enumerate(ordered):
        if i<len(receipts):assert tuple(receipts[i]['triangle'])==t;continue
        r=test(t,args.bound,extra.get(t,()),args.mix);receipts.append(r)
        tmp=args.output.with_suffix('.tmp')
        tmp.write_text(json.dumps(dict(config=config,receipts=receipts),separators=(',',':'))+'\n');tmp.replace(args.output)
        if r['witnesses']:print(r,flush=True);return
        if len(receipts)%50==0:print(i+1, sum(len(v['edges']) for v in receipts),flush=True)
if __name__=='__main__':main()
