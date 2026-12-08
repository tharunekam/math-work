"""Generate untrusted witnesses for the WitegForest Lean program."""
from fractions import Fraction as F
from functools import cache
from math import prod
from pathlib import Path
import argparse
import json


def ratio(x):
    return [x.numerator, x.denominator]


def trace(w, e, refined):
    z = 2**e
    kmax = max(100, e + 13)
    imax = max(5, (e + 13) // (w.bit_length() - 1))
    ws = [w**i for i in range(imax + 1)]
    inv = sum(F(1, wi) for wi in ws)
    raw = F(2*w,(w-1)*(z-1)) + 2*(F(w,w-1)-inv) + F(2,2**kmax)*inv
    tail = raw - (F(1365,1024*z) if refined else 0)
    assert 0 < tail < 1
    base = prod(F(n+1,n) for n in (2**128, w**32, z**2))
    target = F(4196191,4194304)

    @cache
    def permit(p):
        return p >= 2100 and p != w and all((p+1)%q for q in (3,5,7,19)) and all(pow(a,p-1,p)==1 for a in (2,3,5,7,11))

    terms = [p for j in range(1,kmax+1) for wi in ws if permit(p:=2**j*wi-1)]
    tailcap = 1/(1-tail)
    cfg = dict(w=w,Z=z,residue=refined,base=ratio(base),terminals=terms,tailCap=ratio(tailcap),valid=True)
    slabs = {}
    caps = {}
    tcaps = {}
    nodes = []

    def slab(L, tags):
        key = (L,tags)
        if key not in slabs:
            ds = [1]
            for q in reversed(tags):
                ds += [d*q for d in ds if d*q < L]
            xs = []
            for d in ds:
                v = d
                while v < L:
                    p = (1 << (L//v).bit_length())*v-1
                    if L <= p < 2*L and permit(p):
                        xs.append((p,d))
                    v *= w
            slabs[key] = (len(slabs),xs)
        return slabs[key]

    def consume(ts,left):
        keep = []
        for q in ts:
            if left % q == 0:
                left //= q
                keep = [q]+keep
        assert left == 1
        return keep

    def visit(low,tags,r,depth):
        i = len(nodes)
        node = dict(id=i,low=low,tags=tags,ratio=ratio(r),depth=depth)
        nodes.append(node)
        assert depth > 0
        if r >= target:
            node['kind']='lower'
            return i
        x,y=r.numerator*target.denominator,r.denominator*target.numerator
        L=max(low,1<<((x//(y-x)+1).bit_length()-1))
        node['L']=L
        if L not in tcaps:
            tcaps[L]=prod((F(p+1,p-1) for p in terms if p>=L),start=tailcap)
        if (L,tags) not in caps:
            windows=[slab(L*2**j,tags) for j in range(6)]
            future=[(p,min(q for q in tags if d%q==0)) for _,xs in windows for p,d in xs if d>1]
            floors=[max(L,2*q-1,min([min(64*L,2*q*min(L,z)-1)]+[p for p,t in future if q==t])) for q in tags]
            caps[L,tags]=(len(caps),[j for j,_ in windows],prod((F(n+1,n-1) for n in floors),start=F(1)))
        node['capacity']=caps[L,tags][0]
        if r*base*tcaps[L]*caps[L,tags][2] < target:
            node['kind']='upper'
            return i
        assert (2*L <= 4*z-1 if refined else L < z)
        node['kind']='children'
        node['children']=[]
        pool=prod(tags)
        ix,pairs=slab(L,tags)
        node['slab']=ix
        choices=[[]]
        for p in reversed(pairs): choices += [[p]+xs for xs in choices]
        for xs in choices:
            charge=prod(d for _,d in xs)
            if pool%charge: continue
            ps=[p for p,_ in xs]
            childtags=tuple(sorted(ps+consume(tags,pool//charge)))
            child=visit(2*L,childtags,r*prod((F(p+1,p) for p in ps),start=F(1)),depth-1)
            node['children'].append(child)
        return i

    visit(2048,(31,223,607),F(1),e+2)
    return dict(config=cfg,e=e,termCaps=[dict(L=k,value=ratio(v)) for k,v in tcaps.items()],
                slabs=[dict(id=i,L=L,tags=ts,pairs=xs) for (L,ts),(i,xs) in slabs.items()],
                caps=[dict(id=i,L=L,tags=ts,slabs=ix,value=ratio(v)) for (L,ts),(i,ix,v) in caps.items()],nodes=nodes)


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('w',type=int);parser.add_argument('out',type=Path)
    parser.add_argument('--exp',type=int,default=53);parser.add_argument('--refined',action='store_true')
    a=parser.parse_args()
    data=trace(a.w,a.exp,a.refined)
    a.out.write_text(json.dumps(data,separators=(',',':'))+'\n')
    print('nodes',len(data['nodes']),'slabs',len(data['slabs']),'capacities',len(data['caps']))
