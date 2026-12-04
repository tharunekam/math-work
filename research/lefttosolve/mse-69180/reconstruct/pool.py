from collections import Counter
from fractions import Fraction
from itertools import combinations,permutations,product
from math import gcd,lcm
from functools import reduce
import json,re
import numpy as np
from analyze import DIR,Z,graph,add,sub,mul,neg,zero,cross,dif,dot,between,collision

def ray(v):
    t=next(x for x in v if x!=Z);conj=(sum(t),-t[1])
    coeff=tuple(c for y in v for c in mul(y,conj));g=reduce(gcd,(abs(c) for c in coeff))
    nz=next(c for c in coeff if c)
    return tuple(c//g*(1 if nz>0 else -1) for c in coeff)

def normal(s):
    p=[(Fraction(a),Fraction(b)) for b,a in re.findall(r'\(([^,]+),([^\)]+)\)',s)];mult=lcm(*(x.denominator for pair in p for x in pair))
    return tuple((int(a*mult),int(b*mult)) for a,b in p)

def precompute(extended=False,full=False):
    vs,es=graph()
    if extended:
        pool=set(vs)
        for pt in vs:
            if not full and dot(pt,pt) not in [(123,199),(188,304)]: continue
            for perm in permutations(pt):
                for signs in product([1,-1],repeat=3):
                    pool.add(tuple(mul((t,0),v) for t,v in zip(signs,perm)))
        vs=vs+sorted(pool-set(vs))
    prefix = 'full-pool' if full else 'extended-pool' if extended else 'pool'
    (DIR/(prefix+'-points.json')).write_text(json.dumps(vs)+'\n')
    aliases={}
    for l in (DIR/'replay-direction-rays.tsv').read_text().splitlines():
        name,s=l.split('\t');key=ray(normal(s));aliases.setdefault(key,set()).add(name)
    n=len(vs);all_edges=list(combinations(range(n),2))
    idx={edge:i for i,edge in enumerate(all_edges)};ids=[idx[e] for e in es]
    legal=[];legalnames=[];clipped=[]
    for u,v in all_edges:
        delta=dif(vs[v],vs[u]);den=dot(delta,delta)
        names=aliases.get(ray(delta),set())
        clips=any(z not in [u,v] and zero(cross(t:=dif(vs[z],vs[u]),delta)) and between(dot(delta,t),den,True) for z in range(n))
        legalnames.append(sorted(names));clipped.append(clips);legal.append(bool(names) and not clips)
    print('length-unfiltered available pairs',sum(legal),'of',len(legal),'source valid',sum(legal[i] for i in ids),'of',len(ids),'clipped',sum(clipped),flush=True)
    print('families source',Counter('/'.join(legalnames[i]) for i in ids),flush=True)
    print('families pool',Counter('/'.join(x) for x in legalnames),flush=True)
    edgemat=np.full((n,n),-1,dtype=np.int32)
    for i,(u,v) in enumerate(all_edges):edgemat[u,v]=edgemat[v,u]=i
    conflict=np.zeros((len(all_edges),len(all_edges)),dtype=np.uint8)
    # Prefilter by a determinant modulo a split prime; nonzero implies skew.
    prime=1009;tau=383
    coords=np.array([[int((a+tau*b)%prime) for a,b in v] for v in vs],dtype=np.int64)
    u=list(e[0] for e in all_edges);v=list(e[1] for e in all_edges)
    origin=coords[u];d=(coords[v]-origin)%prime
    for i,(a,b) in enumerate(all_edges):
        coplanar=(((np.cross(d[i],d)*(origin-origin[i])).sum(axis=1))%prime)==0
        for j in np.flatnonzero(coplanar[:i]):
            c,e=all_edges[j]
            if {a,b}.isdisjoint((c,e)) and collision(vs[a],vs[b],vs[c],vs[e]):
                conflict[i,j]=conflict[j,i]=1
    lp=DIR/(prefix+'.bin')
    with lp.open('wb') as f:
        np.asarray([n,len(all_edges),len(es)],dtype='<i4').tofile(f);np.asarray(es,dtype='<i4').tofile(f);edgemat.tofile(f);np.asarray(legal,dtype=np.uint8).tofile(f);conflict.tofile(f)
    (DIR/(prefix+'-stats.json')).write_text(json.dumps(dict(legal_pairs=sum(legal),pairs=len(legal),source_legal=sum(legal[i] for i in ids),source_edges=len(ids),crossing_pairs_all=int(conflict.sum()//2),scope='Direction membership in 19 named families, before checking allowed length'),indent=2))
    return legalnames

if __name__=='__main__':
    import sys
    precompute('--extended' in sys.argv or '--full' in sys.argv,'--full' in sys.argv)
