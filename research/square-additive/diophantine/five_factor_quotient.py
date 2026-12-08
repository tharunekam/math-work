"""Prove the sign condition by exact divided differences and test squareclass-compatible four-point inputs."""
import argparse,itertools,json,math,time
from collections import Counter,defaultdict
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
from asymmetric_campaign_registry import add
from asymmetric_report import certificate
from genus_two_intersections import datum,multiply
from marked_census import read_census
from transpose_search import Registry,rational_square

def coefficients(ix,x,jet,sign):
    u=[F(1)];g=[F(0)]*len(ix);dd=[]
    for i,z in enumerate(ix):
        s=-1 if sign>>z&1 else 1
        h=[s*jet[z][0]]
        for k in range(1,i+1):
            old=ix[i-k];h.append(s*jet[z][k] if z==old else (h[-1]-dd[-1][k-1])/(x[z]-x[old]))
        dd.append(h)
        for j,a in enumerate(u):g[j]+=a*h[-1]
        u=multiply(u,[-x[z],F(1)])
    return g

def test_one(g,extended):
    col,f,x,y,jet=datum(g,extended);branches=[-c for c in col];known=g['known']
    delta=[[r+c if r!=-c else math.prod(k-c for k in col if k!=c) for c in col] for r in x]
    for i,t in enumerate(x):assert all(rational_square(z) for z in delta[i])==(t in known or all(rational_square(t+c) for c in col))
    cache={};found=[];counts=Counter();old_indices={i for i,t in enumerate(x) if t in known}
    for ix in itertools.combinations_with_replacement(range(len(x)),4):
        active=sorted(set(ix));odd=tuple(k for k in active if ix.count(k)%2)
        if any(not y[k] and ix.count(k)>1 for k in active):continue
        if odd not in cache:cache[odd]=all(rational_square(math.prod((delta[i][j] for i in odd),start=F(1))) for j in range(5))
        if not cache[odd]:continue
        nz=[j for j in active if y[j]]
        if not nz:continue
        base4=set(ix)==old_indices and len(set(ix))==4
        counts['squareclass_compatible_supports']+=1
        if base4:counts['original_four_supports']+=1
        # Equalities in this interpolation are homogeneous in the selected signs.
        weights=[]
        for k in nz:
            h=[[r if i==k else F(0) for r in row] for i,row in enumerate(jet)]
            weights.append(coefficients(ix,x,h,0)[3])
        for signs in itertools.product([1,-1],repeat=len(nz)-1):
            sg=(1,*signs);counts['compatible_signed_interpolations']+=1
            if base4:counts['original_four_signs']+=1
            if sum(v*s for v,s in zip(weights,sg)):continue
            mask=sum(1<<k for k,s in zip(nz,sg) if s<0);curve=coefficients(ix,x,jet,mask);assert curve[3]==0
            w=curve[2]**2-sum(col)-sum(x[i] for i in ix)
            q=[F(1)]
            for z in [*(x[i] for i in ix),w]:q=multiply(q,[-z,F(1)])
            gg=multiply(curve[:3],curve[:3])
            assert q==[f[i]-(gg[i] if i<len(gg) else 0) for i in range(6)]
            assert all(rational_square(w+c) for c in col)
            counts['quadratic_relations']+=1
            if base4:counts['original_quadratic_relations']+=1
            repeated=w in {x[i] for i in ix}
            if repeated:counts['repeated_residual']+=1
            found.append([g['id'],[str(x[i]) for i in ix],mask,str(w),repeated,w in known])
    return counts,found

def main():
    p=argparse.ArgumentParser(description=__doc__)
    for s in ['census','out']:p.add_argument('--'+s,type=Path,required=True)
    p.add_argument('--previous',nargs='+',type=Path,required=True);p.add_argument('--extra',nargs='*',type=Path,default=[]);p.add_argument('--only-extra',action='store_true');o=p.parse_args()
    since=time.monotonic();gs,_=read_census(o.census);reg=Registry()
    for g in gs:reg.add(g['roots'],g['known'],{},1)
    for f in o.previous:
        for row in json.loads(f.read_bytes()):add(reg,row,{})
    ext=defaultdict(set);extra_raw=[]
    for f in o.extra:
        for i,t,_ in json.loads(f.read_bytes())['extra_points']:ext[i].add(F(t))
    counts=Counter();hits=[];ww=[]
    for g in reg.grids:
        i=g['id']
        if o.only_extra and not ext[i]:continue
        c,found=test_one(g,sorted(ext[i]));counts.update(c);counts['charts']+=1
        hits.extend(found)
        for gid,inputs,msk,v,rep,old in found:
            if not old:
                w=certificate([*g['known'],F(v)],[F(k*k) for k in g['roots']]);ww.append(w);print('FIVE',gid,v,flush=True)
                Path(str(o.out)+'.fifth.json').write_text(json.dumps(ww)+'\n')
    sr=[o.census,*o.previous,*o.extra];st=dict(sources=[[f.name,sha256(f.read_bytes()).hexdigest()] for f in sr],counts=counts,relations=hits,witnesses=ww,seconds=time.monotonic()-since)
    Path(str(o.out)+'.json').write_text(json.dumps(st,separators=(',',':'))+'\n');print(dict(counts),'full',len(ww))
if __name__=='__main__':main()
