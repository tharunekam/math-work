"""Exact sparse-half verification using order chambers of the original barycentric coefficients."""
from collections import Counter
from fractions import Fraction as Q
from itertools import permutations,product
from math import lcm
import hashlib,json,sys
from pathlib import Path
from vega_degree_vertices import degree_vertices

ROWS=(300,312,593,579,1158,3139,4268,2384,4739,3340,4656,4768,3392)
U=tuple(range(13))
HERE=Path(__file__).resolve().parent
def edge(i,j):
    return (ROWS[i]>>j)&1

def iso(source,target):
    def search(p,used):
        if len(p)==len(source):
            yield p
            return
        def options(a):
            return [v for v in target if v not in used and sum(edge(a,j) for j in source)==sum(edge(v,j) for j in target)
                    and all(edge(a,k)==edge(v,t) for k,t in p.items())]
        a=min((i for i in source if i not in p),key=lambda j:len(options(j)))
        for v in options(a):
            yield from search({**p,a:v},used|{v})
    return search({},set())

def chamber(w,order):
    c=list(w)
    for j,i in enumerate(order,1):
        c[i]=tuple(sum(w[h][b] for h in order[:j])/j for b in range(len(w[0])))
    return c

def bound(w,vs,distribution):
    m,n=len(w),len(vs)
    D=lcm(2,*(x.denominator for u in w for x in u))
    caps=[tuple(int(D*x) for x in u) for u in w]
    neighbors=[[j for j,v in enumerate(vs) if edge(v,u)] for u in vs]
    terms=[[0]*m for _ in w]
    denom=sum(p for p,_ in distribution)
    assert denom==1000000
    for p,o in distribution:
        assert type(p) is int and p>0 and sorted(o)==list(range(n))
        Y=[]
        for c in caps:
            x=[0]*n;rem=D//2
            for j in o:
                x[j]=min(rem,c[j]);rem-=x[j]
            assert rem==0 and sum(x)==D//2 and all(0<=a<=b for a,b in zip(x,c))
            Y.append(x)
        for i,x in enumerate(Y):
            z=[sum(x[h] for h in ne) for ne in neighbors]
            for j in range(i,m):
                terms[i][j]+=p*sum(a*b for a,b in zip(z,Y[j]))
    high=max((terms[i][j],i,j) for i in range(m) for j in range(i,m))
    cap=Q(high[0],2*D**2*denom)
    assert cap<Q(1,50)
    return cap,m*(m+1)//2,high[1:]

def check(data):
    key=data['key'];vs=[i for i in U if not key>>i&1]
    w,_=degree_vertices(ROWS,vs,Q(1,3))
    sy=[]
    for transform in iso(vs,vs):
        sy.append(tuple(w.index(tuple(u[vs.index(transform[i])] for i in vs)) for u in w))
    groups=data['groups'];gs=[set(g) for g in groups]
    assert all(len(v)>1 for v in gs) and sum(map(len,gs))==len(set.union(*gs))
    for g in gs:
        t=next(iter(g));assert g=={p[t] for p in sy}
    reps={tuple(t) for t in permutations(groups[0]) if t==min(tuple(p[i] for i in t) for p in sy)}
    table=data['representatives']
    assert len(table)==len(reps) and {tuple(r['order']) for r in table}==reps
    # Every full ordering extends the partial order of at least one certified leaf.
    # At equality of coefficients any compatible ordering may be used.
    ncontrols=0;nregions=0;best=Q(0);worst=None;entries=0
    completions=list(product(*(permutations(g) for g in groups[1:])))
    for r in table:
        base=chamber(w,r['order'])
        cover=set()
        for ix,leaf in enumerate(r['cells']):
            states=leaf['states']
            assert len(states)<=len(groups)-1
            c=base
            for g,o in zip(groups[1:],states):
                assert sorted(o)==sorted(g[:len(o)])
                c=chamber(c,o)
            for j,full in enumerate(completions):
                if all(tuple(u for u in full[g] if u in o)==tuple(o) for g,o in enumerate(states)):
                    cover.add(j)
            b,n,pair=bound(c,vs,leaf['orders'])
            nregions+=1;ncontrols+=n;entries+=len(leaf['orders'])
            if b>best:
                best=b;worst={'outer':r['order'],'partial_orders':states,'mixed_pair':pair}
        assert len(cover)==len(completions)
    return dict(deleted=[i for i in U if key>>i&1],true_vertices=len(w),host_automorphisms=len(sy),
        outer_order_representatives=len(reps),order_completions_per_representative=len(completions),
        certified_regions=nregions,positive_weighted_orders=entries,exact_mixed_controls=ncontrols,
        upper=str(best),gap=str(Q(1,50)-best),worst=worst)

if __name__=='__main__':
    results=[]
    for name in sys.argv[1:]:
        p=Path(name);r=check(json.loads(p.read_bytes()));r['packet_sha256']=hashlib.sha256(p.read_bytes()).hexdigest()
        if r['deleted']==[3]:
            src=[j for j in U if j!=3];dst=[j for j in U if j!=12];trans=next(iso(src,dst))
            assert all(edge(a,b)==edge(trans[a],trans[b]) for a in src for b in src)
            r['also_deletion_12_by_isomorphism']={str(k):v for k,v in sorted(trans.items())}
        results.append(r)
    print(json.dumps(results,sort_keys=True,indent=2))

