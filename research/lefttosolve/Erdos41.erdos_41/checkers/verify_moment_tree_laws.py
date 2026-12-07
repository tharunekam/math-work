"""Finite verification of the moment-orbit construction on loose trees."""
from collections import Counter, defaultdict
from itertools import combinations_with_replacement
from random import Random
import json

def primitive_root_of_order(p,r):
    for z in range(2,p):
        if pow(z,r,p)==1 and all(pow(z,d,p)!=1 for d in range(1,r)):
            return z
    raise ValueError((p,r))

def build_maps(h,p,parents,centers):
    r=h+1;z=primitive_root_of_order(p,r);maps=[(1,0)];edges=[]
    for parent,b in zip(parents,centers):
        a,c=maps[parent];edge=[parent]
        for j in range(1,r):
            u=pow(z,j,p)
            edge.append(len(maps));maps.append((u*a%p,(u*c+(1-u)*b)%p))
        edges.append(edge)
    return maps,edges

def nullity(h,p,parents,rng):
    n=1+h*len(parents);basis={}
    for _ in range(55):
        b=[rng.randrange(p) for e in parents]
        maps,edges=build_maps(h,p,parents,b)
        for k in range(1,h+1):
            for x in range(1,h+1):
                a=[(pow((u*x+v)%p,k,p)-pow(v,k,p))%p for u,v in maps]
                for edge in edges: assert sum(a[j] for j in edge)%p==0
                for j in sorted(basis):
                    t=a[j]
                    if t:a=[(v-t*w)%p for v,w in zip(a,basis[j])]
                if any(a):
                    j=next(i for i,v in enumerate(a) if v)
                    inv=pow(a[j],-1,p);basis[j]=[v*inv%p for v in a]
    assert len(basis)==n-len(parents)
    return n-len(basis)

def case(h,p,parents,seed):
    rng=Random(seed);r=h+1
    rank_nullity=nullity(h,p,parents,rng)
    while True:
        centers=[rng.randrange(p) for _ in parents]
        maps,edges=build_maps(h,p,parents,centers)
        if len(set(maps))==len(maps):break
    cs=[rng.randrange(1,p) for _ in range(h)]
    def poly(y):return sum(c*pow(y,j,p) for j,c in enumerate(cs,1))%p
    bins=defaultdict(list)
    for x in range(p):
        ys=[(a*x+b)%p for a,b in maps]
        if len(set(ys))!=len(ys):continue
        pattern=tuple(sum(poly(ys[j]) for j in e) for e in edges)
        bins[pattern].append((x,ys))
    targets,options=max(bins.items(),key=lambda kv:len(kv[1]))
    seen=set();copies=[];rng.shuffle(options)
    for x,ys in options:
        if not seen.intersection(ys):
            copies.append((x,ys));seen.update(ys)
    assert copies
    B=(24*h+4)*p;sites=[];common=None;largest_move=0
    for x,ys in copies:
        dig=[[pow(y,j,p) for j in range(1,h)]+[poly(y)] for y in ys]
        for j in range(h-1):
            for center,e in zip(centers,edges):
                delta=sum(dig[v][j] for v in e)-(r*pow(center,j+1,p))%p
                assert delta%p==0
                quo=delta//p
                t,extra=divmod(quo,h)
                for i,v in enumerate(e[1:]):
                    move=t+int(i<extra);largest_move=max(largest_move,abs(move))
                    dig[v][j]-=p*move
                    assert abs(move)<=8
        vals=[sum(c*B**j for j,c in enumerate(d))+9*p*sum(B**j for j in range(h-1)) for d in dig]
        tot=[sum(vals[v] for v in e) for e in edges]
        if common is None:common=tot
        assert tot==common
        assert all(x>=0 for x in vals)
        sites+=vals
    assert len(sites)==len(set(sites))
    sums=set()
    for v in combinations_with_replacement(sites,h):
        s=sum(v)
        assert s not in sums
        sums.add(s)
    return dict(h=h,prime=p,vertices_per_copy=len(maps),edges=len(edges),
                free_edge_relations=rank_nullity,selected_copies=len(copies),
                sites=len(sites),maximum_carry_quotient=largest_move,
                exact_edge_totals=common,exhaustive_h_sums=len(sums))

if __name__=='__main__':
    cases=[]
    for h,p,parents in [(2,193,[0,1,2,4]),(2,337,[0,1,2,5,7]),
                         (3,257,[0]),(3,337,[0,1]),(3,401,[0,1,2,6]),
                         (3,601,[0,1,4,7]),(4,151,[0,1,2]),(4,211,[0,1,6])]:
        cases.append(case(h,p,parents,10009*h+p))
    print(json.dumps({'cases':cases,'total_exhaustive_h_sums':sum(
        a['exhaustive_h_sums'] for a in cases)},indent=2))
