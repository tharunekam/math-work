"""Independent incidence checks for group orbits of triples and affine-field examples."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations
from math import comb, isqrt, prod
import json

def choose2(x):
    return x*(x-1)//2

def fall(n,u):
    return prod(n-j for j in range(u)) if n>=u else 0

def brute_orbits(n, group):
    remaining=set(combinations(range(n),3))
    summary=[]
    pair_counts=[0,0,0]
    assert all(sorted(g)==list(range(n)) for g in group)
    stabilizer=max(sum(g[a]==a and g[b]==b for g in group) for a,b in combinations(range(n),2))
    while remaining:
        triple=min(remaining)
        block={tuple(sorted(g[x] for x in triple)) for g in group}
        remaining-=block
        degrees=Counter(x for t in block for x in t)
        degrees2=Counter(edge for t in block for edge in combinations(t,2))
        summary.append([len(block),max(degrees.values()),max(degrees2.values())])
        for t,u in combinations(block,2):
            pair_counts[len(set(t)|set(u))-4]+=1
    return max(row[0] for row in summary),max(row[1] for row in summary),max(row[2] for row in summary),sorted(summary),pair_counts,stabilizer

def affine_incidence(p):
    assert p>=5 and all(p%d for d in range(2,isqrt(p)+1))
    # Each third vertex relative to a directed pair is a value r in F_p excluding 0 and 1.
    # Permuting the three labelled vertices identifies at most six values.
    remaining=set(range(2,p))
    sizes=[]
    for r in range(2,p):
        if r not in remaining:
            continue
        values={((z-x)*pow((y-x)%p,-1,p))%p for x,y,z in permutations((0,1,r))}
        remaining-=values
        d2=len(values)
        sizes.append([d2*p*(p-1)//6,d2*(p-1)//2,d2])
    b4=sum(comb(p,2)*choose2(d2) for _,_,d2 in sizes)
    b5=sum(p*choose2(d1) for _,d1,_ in sizes)-2*b4
    b6=sum(choose2(d0) for d0,_,_ in sizes)-b4-b5
    assert sum(d0 for d0,_,_ in sizes)==comb(p,3)
    return sorted(sizes),[b4,b5,b6]

def verify_degree_bound(n,delta,pairs):
    d0,d1,d2=delta
    assert 2*d1<=d2*(n-1) and 3*d0<=n*d1
    b4,b5,b6=pairs
    assert 2*b4<=3*comb(n,3)*(d2-1)
    assert 2*b5<=3*comb(n,3)*(d1-1)
    assert 2*b6<=comb(n,3)*(d0-1)

def run():
    finite=[];large=[]
    for n in range(6,18):
        group={tuple((a*x+b)%n for x in range(n)) for a in (1,-1) for b in range(n)}
        d0,d1,d2,_,pairs,h=brute_orbits(n,group)
        verify_degree_bound(n,(d0,d1,d2),pairs)
        assert d2<=6*h and h==(1 if n%2 else 2)
        finite.append({'action':'dihedral','n':n,'max_pair_stabilizer':h,'max_block_pair_degree':d2,'same_block_pairs_by_union':pairs})
    for n in (7,11,13,17):
        group={tuple((a*x+b)%n for x in range(n)) for a in range(1,n) for b in range(n)}
        d0,d1,d2,blocks,pairs,h=brute_orbits(n,group)
        assert h==1 and d2<=6 and (blocks,pairs)==affine_incidence(n)
        finite.append({'action':'affine field','n':n,'max_pair_stabilizer':h,'max_block_pair_degree':d2,'same_block_pairs_by_union':pairs})
    for n in (31,61,251,1009,10007,65537):
        blocks,pairs=affine_incidence(n)
        delta=tuple(max(row[j] for row in blocks) for j in range(3));verify_degree_bound(n,delta,pairs)
        for k in (5,10):
            lam=sum(Fraction(b*fall(k,u),fall(n,u)) for b,u in zip(pairs,(4,5,6)))
            large.append({'n':n,'k':k,'action':'affine field','orbit_count':len(blocks),'max_block_pair_degree':delta[2],
                'expected_colliding_pairs':str(lam),'rainbow_fraction_lower_bound':str(max(0,1-lam))})
    return {'direct_group_checks':finite,'affine_ratio_checks':large}

if __name__=='__main__':
    print(json.dumps(run(),indent=2))
