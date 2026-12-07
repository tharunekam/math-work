"""Exact whole-profile minimum and real optimal faces of two ordered C6 columns."""
from fractions import Fraction as Q
from collections import Counter
from itertools import combinations
from hashlib import sha256
import json

N=12
HD=Q(1,2)
CUT=Q(2,3)
EDGES=[(i,j) for i in range(N) for j in range(i+1,N) if (j-i)%12 in (2,3,9,10)]
NEI=[{(j if i==v else i) for i,j in EDGES if i==v or j==v} for v in range(N)]
CAP=[(0,1) if i%2==0 else (1,-1) for i in range(N)]

def prod(a,b):
    return (a[0]*b[0],a[0]*b[1]+a[1]*b[0],a[1]*b[1])

def add(a,b):
    return tuple(x+y for x,y in zip(a,b))

def val(p,z):
    return sum(x*z**i for i,x in enumerate(p))

def feasible(r,h):
    lo,hi=HD,Q(1)
    for c,b in [r,h]:
        if b<0: hi=min(hi,Q(-c,b))
        if b>0: lo=max(lo,Q(-c,b))
        if b==0 and c<0: return None
    return (lo,hi) if lo<=hi else None

def records():
    for mask in range(1<<N):
        S=[i for i in range(N) if mask>>i&1]
        B=sum(i%2 for i in S)
        rem=(3-B,2*B-len(S))
        core=(0,0,0)
        for i,j in EDGES:
            if mask>>i&mask>>j&1: core=add(core,prod(CAP[i],CAP[j]))
        for v in range(N):
            if mask>>v&1: continue
            h=(CAP[v][0]-rem[0],CAP[v][1]-rem[1])
            span=feasible(rem,h)
            if span is None: continue
            nb=(0,0)
            for j in NEI[v]:
                if mask>>j&1: nb=add(nb,CAP[j])
            yield mask,v,span,add(core,prod(rem,nb)),rem

def real_faces(z,endpoints):
    cap=tuple(val(p,z) for p in CAP)
    incs={frozenset([e]) for e in endpoints}
    for mask in range(1,1<<N):
        V=[i for i in range(N) if mask>>i&1]
        if any(cap[i]==0 for i in V) or any(j in NEI[i] for i,j in combinations(V,2)):
            continue
        other=[i for i in range(N) if i not in V]
        fixed={tuple(e[i] for i in other) for e in endpoints if all(e[i] in (0,cap[i]) for i in other)}
        for key in fixed:
            mass=3-sum(key)
            if not 0<mass<sum(cap[i] for i in V): continue
            dev={sum(a for j,a in zip(other,key) if j in NEI[i]) for i in V}
            if len(dev)!=1: continue
            face=frozenset(e for e in endpoints if tuple(e[i] for i in other)==key)
            assert face
            incs.add(face)
    maximal=[f for f in incs if not any(f<g for g in incs)]
    counts=Counter(len(f) for f in maximal)
    all_sizes=Counter(len(f) for f in incs)
    # Components and vertex incidences computed from the minimum-energy faces.
    unseen=set(endpoints)
    components=[]
    while unseen:
        reach={next(iter(unseen))}
        old=0
        while len(reach)!=old:
            old=len(reach)
            for f in maximal:
                if reach&f: reach.update(f)
        unseen-=reach
        components.append(len(reach))
    orb=[]
    unseen=set(endpoints)
    while unseen:
        e=min(unseen)
        O=set()
        for k in range(0,12,1 if z==HD else 2):
            for a in [-1,1]:
                O.add(tuple(e[(k+a*i)%12] for i in range(12)))
        assert O<=unseen
        unseen-=O
        orb.append((len(O),[str(x) for x in e]))
    return {'endpoints':len(endpoints),'weight_preserving_dihedral_orbits':orb,
            'maximal_faces_by_num_vertices':dict(sorted(counts.items())),
            'all_faces_by_num_vertices':dict(sorted(all_sizes.items())),
            'component_sizes':sorted(components)}

def main():
    rows=list(records())
    sampled=[HD,Q(3,5),CUT,Q(3,4),Q(1)]
    winners={z:set() for z in sampled}
    events={HD,CUT,Q(1)}
    pieces=0
    identities=0
    source=[]
    for mask,v,(a,b),p,rem in rows:
        source.append([mask,v,str(a),str(b),p])
        for l,h,f in [(HD,CUT,(0,1,0)),(CUT,Q(1),(0,3,-3))]:
            lo,hi=max(l,a),min(h,b)
            if lo>hi: continue
            pieces+=1
            P=tuple(x-y for x,y in zip(p,f))
            test={lo,hi}
            if P[2]>0:
                pt=Q(-P[1],2*P[2])
                if lo<pt<hi: test.add(pt)
            values={z:val(P,z) for z in test}
            assert min(values.values())>=0,(mask,v,lo,hi,P)
            if not any(P):
                identities+=1
                events.update([lo,hi])
            else:
                events.update(z for z,g in values.items() if g==0)
            for z in sampled:
                if lo<=z<=hi and val(P,z)==0:
                    e=[val(CAP[i],z) if mask>>i&1 else Q(0) for i in range(N)]
                    e[v]=val(rem,z)
                    assert all(0<=y<=val(CAP[i],z) for i,y in enumerate(e)) and sum(e)==3
                    assert sum(e[i]*e[j] for i,j in EDGES)==val(f,z)
                    winners[z].add(tuple(e))
    assert events==set([HD,CUT,Q(1)]),sorted(events)
    assert any((mask,v,a,b,p)==(454,0,HD,Q(1),(0,1,0)) for mask,v,(a,b),p,_ in rows)
    assert any((mask,v,a,b,p)==(818,0,HD,Q(1),(0,3,-3)) for mask,v,(a,b),p,_ in rows)
    return dict(graph='Cayley(Z/12,{2,3,9,10})',edges=EDGES,symbolic_policies=12*2**11,
                feasible_policies=len(rows),feasible_tagged_polynomials=pieces,
                identically_sharp_tagged_policies=identities,lower_or_endpoint_events=list(map(str,sorted(events))),
                policy_sha256=sha256(json.dumps(source,separators=(',',':')).encode()).hexdigest(),
                raw_graph_mass=6,raw_half_mass=3,
                minima={'[1/2,2/3]':'z','[2/3,1]':'3z(1-z)'},maximum_normalized='1/54',
                attaining_masks_with_pivot_0=[454,818],tested_faces={str(z):real_faces(z,winners[z]) for z in sampled})

if __name__=='__main__':
    print(json.dumps(main(),indent=2))
