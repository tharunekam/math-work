"""Exact search for all free real inversion centers of triangular-lattice seeds."""
from fractions import Fraction as F
from itertools import combinations
from math import lcm
from collections import Counter
import json
from mixed_square_templates import normalize,wedge
from mixed_octagon_search import difference,fast_key,normals,representatives


def norm(x,y):
    return x*x+x*y+y*y


def lift(site):
    x,y=site
    return (1,x,y,norm(x,y))


def normal_through_three(a,b,c):
    i,j,k,m=fast_key(c,wedge(a,b))
    return normalize((m,-k,j,-i))


def pinned_forms(sites):
    pair_lengths=[[norm(*difference(a,b)) for b in sites] for a in sites]
    scale=lcm(*(n for row in pair_lengths for n in row if n))
    pins=[]
    for i,row in enumerate(pair_lengths):
        forms=[]
        for j,((a,b),d) in enumerate(zip(sites,row)):
            if i==j:
                continue
            v=(norm(a,b),-2*a-b,-a-2*b,1)
            forms.append(tuple(q*(scale//d) for q in v))
        pins.append(forms)
    return pins


def largest_incompatible_clique(forms,forbidden):
    neighbors=[sum(1<<j for j,f in enumerate(forms) if i!=j and normalize(difference(f,h)) in forbidden) for i,h in enumerate(forms)]
    best=0
    def expand(candidates,size):
        nonlocal best
        if size>best:
            best=size
        while candidates and size+candidates.bit_count()>best:
            v=candidates & -candidates
            candidates^=v
            expand(candidates & neighbors[v.bit_length()-1],size+1)
    expand((1<<len(forms))-1,0)
    return best


def sweep(name,sites):
    sites=sorted(sites)
    n=len(sites);s=n//2-1;t=s+1
    pins=pinned_forms(sites)
    forbidden={normal_through_three(*v) for v in combinations(map(lift,sites),3)}
    assert all(any(h) for h in forbidden)
    cliques=[largest_incompatible_clique(pin,forbidden) for pin in pins]
    output={'name':name,'sites':sites,'n':n,'budget':s,'general_position_forbidden_planes':len(forbidden),'incompatible_clique_sizes_by_pin':cliques}
    if max(cliques)>s:
        return {**output,'settled_by_pinned_incompatibility':True}
    missing=Counter();W2={};rank1=[];rational=set();rank2=[]
    first=pins[cliques.index(max(cliques))][:t]
    H=normals(first)
    for h in H:
        if h in forbidden:
            missing['forbidden_first']+=1;continue
        for pin in pins:
            reps=representatives(pin,lambda v:wedge(v,h),t)
            if len(reps)==t:break
        else:
            rank1.append(h);continue
        for k in normals(reps):
            W=normalize(wedge(h,k));W2[W]=(h,k)
    for W in W2:
        if any(not any(fast_key(f,W)) for f in forbidden):
            missing['forbidden_second']+=1;continue
        for pin in pins:
            reps=representatives(pin,lambda v:fast_key(v,W),t)
            if len(reps)==t:break
        else:
            rank2.append(W);continue
        keys=[fast_key(v,W) for v in reps]
        for f,k in combinations(keys,2):
            u,v,w,z=difference(f,k)
            if z and -z*u==norm(-w,v):rational.add(normalize((z,-w,v,-u)))
    hits=[];admissible=0
    for p in sorted(rational):
        if any(sum(a*b for a,b in zip(p,f))==0 for f in forbidden):continue
        admissible+=1
        den,x,y,_=p
        offsets=[(a*den-x,b*den-y) for a,b in sites]
        image=[(F(a,norm(a,b)),F(b,norm(a,b))) for a,b in offsets]
        assert all((a[0]-c[0])*(b[1]-c[1])!=(a[1]-c[1])*(b[0]-c[0]) for a,b,c in combinations(image,3))
        lengths={norm(*difference(a,b)) for a,b in combinations(image,2)}
        if len(lengths)<=s:hits.append({'point':p,'lengths':list(map(str,sorted(lengths)))})
    return {**output,'first_collision_count':len(H),'rank_two_spaces':len(W2),'pruned':dict(missing),'unresolved_rank_one':rank1,'unresolved_rank_two':rank2,'rational_candidates':len(rational),'general_position_rational_candidates':admissible,'counterexamples':hits}


def hexagon(r):
    return {(a,b) for a in range(-r,r+1) for b in range(-r,r+1) if abs(a+b)<=r}


def sets():
    h=hexagon(2)
    yield 'standard16',h-{(2,0),(-2,2),(0,-2)}
    yield 'hexagon19',h
    for deleted in [(0,0),(0,1),(0,2),(1,1)]:
        yield 'hexagon18_missing_'+str(deleted),h-{deleted}
    yield 'hexagon37',hexagon(3)


if __name__=='__main__':
    for name,seed in sets():
        print(json.dumps(sweep(name,seed),sort_keys=True),flush=True)
