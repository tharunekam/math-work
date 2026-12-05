"""Four independently generated Bose charts on a finite family of Sidon rulers."""
from functools import lru_cache
from math import gcd
from itertools import combinations
import argparse
import json
import random


def sidon(xs):
    if len(set(xs))!=len(xs): return False
    ds=[abs(b-a) for a,b in combinations(xs,2)]
    return len(ds)==len(set(ds))


@lru_cache(None)
def bose(p):
    # The parameters in this test are odd primes.
    c=next(i for i in range(2,p) if pow(i,(p-1)//2,p)==p-1)
    def mul(x,y):
        a,b=x%p,x//p
        d,e=y%p,y//p
        return (a*d+c*b*e)%p+p*((a*e+b*d)%p)
    V=p*p-1
    for g in range(p,V+1):
        values=[];x=1
        while not values or x!=1:
            values.append(x);x=mul(x,g)
        if len(values)==V: break
    assert len(values)==V
    D=tuple(sorted(values.index(p+i) for i in range(p)))
    residues={(x-y)%V for x in D for y in D if x!=y}
    assert len(residues)==p*(p-1)
    return D


@lru_cache(None)
def charts(q):
    V=q*q-1
    D=bose(q)
    # Identify charts only if all translates and independent reflections
    # are literally equal. Preserve a translate for positive reconstruction.
    seen_units=set();seen_shapes=set();classes=[]
    for u in range(1,V):
        if gcd(u,V)>1 or u in seen_units: continue
        shape=tuple(sorted((u*x)%V for x in D))
        # A translated coalescence in this class must take its first point
        # from one of the q marks. Canonicalize over these anchors.
        def canonical(xs):
            return min(tuple(sorted((s*(x-y))%V for x in xs)) for y in xs for s in (-1,1))
        key=canonical(shape)
        if key in seen_shapes:continue
        seen_shapes.add(key)
        classes.append((u,shape))
        # These four come from Frobenius and global reflection.
        seen_units.update([u,(u*q)%V,-u%V,(-u*q)%V])
    return classes


def local(xs,V,shape):
    if not xs:return 0,0,1,[]
    best=(0,0,1,[])
    for sign in (1,-1):
        counts={}
        for x in xs:
            for d in shape:
                t=(x-sign*d)%V
                counts[t]=counts.get(t,0)+1
        t=max(counts,key=counts.get)
        if counts[t]>best[0]:
            residues={(t+sign*d)%V for d in shape}
            retained=[x for x in xs if x%V in residues]
            best=(len(retained),t,sign,retained)
    return best


def optimize(m,q,source):
    W=m*m;V=q*q-1
    assert min(source)>=0 and max(source)<4*W and sidon(source)
    rows=[]
    pieces=[[x for x in source if j*W<=x<(j+1)*W] for j in range(4)]
    for u,shape in charts(q):
        rows.append([dict(unit=u,count=a,translate=t,sign=s,marks=sub)
                     for a,t,s,sub in (local(xs,V,shape) for xs in pieces)])
    common=max(rows,key=lambda row:sum(z['count'] for z in row))
    independent=[max(col,key=lambda z:z['count']) for col in zip(*rows)]
    cnt=lambda row:sum(z['count'] for z in row)
    for z in [common,independent]:
        assert sidon([x for piece in z for x in piece['marks']])
    return dict(common=cnt(common),independent=cnt(independent),
                gain=cnt(independent)-cnt(common),common_witness=common,
                independent_witness=independent)


def mk_reservoir(m,p,u,start):
    # If the window contains a whole period use just V+1 sites. Only the
    # endpoint residue can then occur twice; the direct Sidon test is run too.
    V=p*p-1
    W=min(4*m*m,V+1)
    base={(u*x-start)%V for x in bose(p)}
    src=sorted([v for v in base if v<W]+([V] if W==V+1 and 0 in base else []))
    assert sidon(src)
    return src


def run(m,q,parent,tries,seed):
    rng=random.Random(seed)
    V=parent*parent-1
    units=[u for u in range(1,V) if gcd(u,V)==1]
    params=[(rng.choice(units),rng.randrange(V)) for _ in range(tries)]
    book={};hist={};win=0;total=0;best_common=0;best_ind=0;pool={}
    optimum=['largest_independent','largest_gain','largest_strict_independent']
    for u,start in dict.fromkeys(params):
        src=mk_reservoir(m,parent,u,start)
        key=tuple(src)
        if key in pool:continue
        pool[key]=True
        out=optimize(m,q,src)
        common,ind,gain=out['common'],out['independent'],out['gain']
        total+=1;win+=gain>0;best_common=max(best_common,common);best_ind=max(best_ind,ind)
        hist[gain]=hist.get(gain,0)+1
        for name,score in zip(optimum,[(ind,gain),(gain,ind),(ind if gain else -1,gain)]):
            if name not in book or score>book[name][0]:
                book[name]=(score,dict(parent_unit=u,parent_cut=start,source=src,**out))
    return dict(m=m,chart_field=q,parent_field=parent,seed=seed,requested_samples=tries,
                distinct_reservoirs=total,number_generator_classes=len(charts(q)),
                gains=hist,strict_improvements=win,best_common=best_common,
                best_independent=best_ind,examples={x:y[1] for x,y in book.items()})


if __name__=='__main__':
    a=argparse.ArgumentParser()
    a.add_argument('--samples',type=int,default=100)
    a.add_argument('--seed',type=int,default=65003)
    args=a.parse_args()
    configs=[(6,5,13),(6,7,13),(10,7,19),(10,11,19),(12,11,23),(12,13,23),
             (14,13,29),(14,17,29),(15,13,31),(18,17,37)]
    print(json.dumps([run(m,q,p,args.samples,args.seed+10000*m+100*q+p)
                      for m,q,p in configs],indent=2))
