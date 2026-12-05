"""Test two prescribed, rational Campbell branch roots across the 66 archived input-pair tables."""
from collections import Counter, defaultdict
from itertools import combinations
from fractions import Fraction as Q
from hashlib import sha256
from math import isqrt,prod
from pathlib import Path
import argparse,json
from contact import contact
from shape import normalize

def labels(tr,a,b):
    x,y,z=tr
    s=x+y+z; v=x*y+x*z+y*z; w=x*y*z
    def signed_root(c):
        n=((w*c+v)*c+s)*c+1
        r=isqrt(n);assert r*r==n
        return r
    return tuple(tr),s,v,w,signed_root(a),signed_root(b)
def candidates(records,a,b):
    st=Counter();out=[]
    table=[labels(tr,a,b) for tr in records]
    for left,right in combinations(table,2):
        t,s,v,w,ay,by=left;u,S,V,W,aY,bY=right
        st['partitions']+=1
        if any(x in u for x in t): continue
        st['disjoint']+=1
        e1=s+S;e2=v+V+s*S;e3=w+W+v*S+s*V;e4=w*S+s*W+v*V
        p2=-64*e1;p1=16*(4*e2-e1*e1);p0=-64*e3-(p2*p1//128)
        E=(16384*e4-p1*p1-2*p2*p0)//256
        if not E:continue
        st['nondegenerate']+=1
        def pairs(c,H):
            ps=((p0*c-p1)*c+p2)*c-128
            for sign in (-1,1):
                den=128*sign*H-ps
                if den:yield (-den-E*c**4,c*den)
        for m,n in pairs(a,ay*aY):
            for p,q in pairs(b,by*bY):
                if m*q!=n*p:continue
                st['coincident']+=1;xs=tuple(sorted(t+u));rho=Q(m,n)
                for rr,f in contact(xs,a):
                    if Q(*rr)!=rho:continue
                    f0,f1,f2,f3=f
                    assert f0*b**3-f1*b*b+f2*b-f3==0
                    if not f3:continue
                    roots=[Q(-1,a),Q(-1,b),Q(-f2,f3)+Q(1,a)+Q(1,b)]
                    if len(set(roots))!=3:continue
                    st['simpleSplit']+=1
                    count,hits=normalize(roots,xs)
                    out.append(dict(xs=xs,rho=str(rho),roots=list(map(str,roots)),normalizations=count,hits=hits))
    return st,out
def run(directory):
    parent=Path(directory);agg=Counter();rows=[];controls=[];ledger={}
    for fn in sorted(parent.glob('pair-*.json')):
        _,a,b=fn.stem.split('-');a,b=int(a),int(b)
        buf=fn.read_bytes();ledger[fn.name]=sha256(buf).hexdigest()
        st,out=candidates(json.loads(buf),a,b);agg.update(st)
        if out:controls.extend(dict(branches=[a,b],**v) for v in out)
        rows.append([a,b,dict(st)])
    origins=defaultdict(set);back=Counter();cross=set()
    fn=parent/'pell-100.jsonl';buf=fn.read_bytes();ledger[fn.name]=sha256(buf).hexdigest()
    for line in buf.splitlines():
        r=json.loads(line);xs=r['abc'];marks=list(map(int,r['marks']))
        for abc in combinations(marks,3):
            back['rectangles']+=1
            valid=[x for x in xs if isqrt(prod(1+c*x for c in abc))**2==prod(1+c*x for c in abc)]
            back['squareColumns'+str(len(valid))]+=1
            origins[tuple(abc)].update(valid)
            if len(valid)==3:cross.add(tuple(abc))
    dual=[dict(abc=list(abc),xs=sorted(vs)) for abc,vs in sorted(origins.items()) if len(vs)>=3]
    return dict(inputs=ledger,counts=dict(agg),perPair=rows,coincident=controls,dualCounts=dict(back),dualThreeColumnRows=len(cross),dual=dual)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('directory');args=p.parse_args()
    print(json.dumps(run(args.directory),separators=(',',':')))
