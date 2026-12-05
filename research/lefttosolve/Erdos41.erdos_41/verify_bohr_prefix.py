from collections import defaultdict
from itertools import combinations, combinations_with_replacement
from random import Random

from verify_prefix_transplant import b3


def distance(x,modulus):
    a=x%modulus
    return min(a,modulus-a)


def trial(P,T,rng,certificate=None):
    m=len(P);M=max(P);q=2003
    radius=max(1,q//(3*(4*m*m+5*m)))
    pairs={x+y for x,y in combinations_with_replacement(P,2)}
    differences={y-x for x,y in combinations(P,2)}
    for _ in range(500):
        theta,v=certificate or (rng.randrange(1,q),rng.randrange(q))
        if any(distance(theta*d,q)<=4*radius for d in differences):continue
        if any(distance(v-theta*p,q)<=5*radius for p in P):continue
        if any(distance(2*v-theta*d,q)<=4*radius for d in pairs):continue
        break
    else:raise AssertionError('failed to find discrete good parameters')
    selected=[t for t in T if t>3*M and distance(theta*t-v,q)<=radius]
    buckets=defaultdict(list)
    for trip in combinations_with_replacement([(p,False) for p in P]+[(t,True) for t in selected],3):
        buckets[sum(x for x,_ in trip)].append([x for x,tail in trip if tail])
    remove=set()
    for values in buckets.values():
        for a,b in combinations(values,2):
            assert tuple(sorted((len(a),len(b)))) in {(1,1),(1,2)}
            remove.update(a+b)
    h=m*(m+1)//2
    assert len(remove)<=h*(h-1)+3*h*m
    assert b3(list(P)+[t for t in selected if t not in remove])
    return len(selected),len(remove)


if __name__=='__main__':
    rng=Random(41)
    P_families=[(0,),(0,1),(0,17),(0,1,4),(0,5,14),(0,1,4,26),(0,1,4,26,38)]
    T_families=[tuple(4**j+k for j in range(180)) for k in (0,1,17)]
    T_families += [(0,5,14,25,78,99,200,329,353,565,842,1060,1468,1784,2065)]
    cases=survivors=removed=0
    for P in P_families:
        for T in T_families:
            for _ in range(8):
                n,k=trial(P,T,rng)
                cases+=1;survivors+=n-k;removed+=k
    q=2003
    theta=(q+1)//2;v=300
    base=v*pow(theta,-1,q)%q+q
    assert trial((0,1),(base,base+2),rng,(theta,v))==(2,2)
    theta=340;v=2*theta
    offsets=tuple(2+k*q for k in (1,4,5))
    assert b3(offsets) and trial((0,1),offsets,rng,(theta,v))==(3,3)
    print(f'{cases} finite circle-filter trials; {survivors} surviving incidences; {removed} removed incidences')
    print('Two constructed low-tail-count collisions passed, deleting respectively 2 and 3 vertices.')
