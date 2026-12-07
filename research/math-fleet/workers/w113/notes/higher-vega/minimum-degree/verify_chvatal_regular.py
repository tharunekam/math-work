"""An independent exact replay for all regular weightings of the Chvatal graph."""
import hashlib
import itertools
import json
import math
from fractions import Fraction as F
from functools import lru_cache

from verify_two_scale_minimum import affine, coefficients, difference, nonnegative

EDGES = [[0,1],[2,3],[0,4],[3,4],[1,5],[2,5],[6,10],[6,11],[7,9],[7,11],[8,9],[8,10],[0,10],[0,11],[1,7],[1,8],[2,7],[2,10],[3,8],[3,11],[4,6],[4,9],[5,6],[5,9]]
ADJ = [set() for _ in range(12)]
for i,j in EDGES:
    ADJ[i].add(j)
    ADJ[j].add(i)
GROUPS = (2,0,2,0,2,0,3,1,3,1,1,3)
SYMMETRIES = {"0,1,2,3":[0,1,2,3,4,5,6,7,8,9,10,11],"2,3,0,1":[1,0,3,2,5,4,9,11,10,6,8,7],"1,0,2,3":[4,9,2,10,0,7,11,5,8,1,3,6],"3,2,0,1":[5,6,3,8,1,11,7,4,10,0,2,9],"0,1,3,2":[6,5,8,3,11,1,0,9,2,7,10,4],"3,2,1,0":[7,11,10,8,9,6,5,0,3,4,2,1],"2,3,1,0":[9,4,10,2,7,0,1,6,3,11,8,5],"1,0,3,2":[11,7,8,10,6,9,4,1,2,5,3,0]}
ANDRASFAI = [None,None,[0,4,-1,2,7,8,1,10,9,3,5,6],[0,4,2,-1,7,8,1,9,10,3,6,5],None,None,None,None,[0,7,8,1,5,3,10,2,-1,9,4,6],None,[0,4,5,1,7,9,2,10,8,3,-1,6],None]
VEGA = [[-1,9,1,4,2,3,6,8,10,9,5,7],[6,-1,1,4,2,3,6,8,10,9,5,7],None,None,[3,1,7,11,-1,4,2,8,5,1,6,9],[1,3,11,7,4,-1,1,9,6,2,5,8],[1,3,12,10,4,6,-1,6,9,2,8,5],[0,8,4,10,5,7,6,-1,9,11,2,5],None,[0,2,10,12,8,4,1,9,6,-1,5,8],None,[8,0,10,4,7,5,11,5,2,6,9,-1]]
PROBES = ((0,0), (1,0), (-1,0), (0,1), (0,-1), (1,1))
SIMPLEX = ((1,-2,0),(0,0,1),(0,1,-1))
TARGET = (0,1,1,0,-1,-1)


def capacities(a,b):
    return tuple((1-a,a,1-b,b)[i] for i in GROUPS)


def geometry(lines):
    vertices = set()
    for (a,x,y),(b,u,v) in itertools.combinations(lines,2):
        det = x*v-y*u
        if det:
            point = (F(b*y-a*v,det), F(a*u-b*x,det))
            if all(affine(row,point)>=0 for row in lines):
                vertices.add(point)
    return tuple(sorted(vertices))


@lru_cache(None)
def certify(residual, slack, cost):
    lines = SIMPLEX + (residual,slack)
    vertices = geometry(lines)
    if not vertices:
        return False
    assert nonnegative(difference(cost,TARGET),lines,vertices)
    return True


def verify_images():
    a4 = lambda i,j: 4 <= (i-j)%11 <= 7
    v13 = set()
    for i in range(5):
        v13.add(tuple(sorted((i,(i+2)%5))))
    for j in range(6):
        v13.add(tuple(sorted((5+j,5+(j+1)%6))))
        v13.add((5+j,11+j%2))
        for i in range(5):
            if i//2==j%3:
                v13.add((i,5+j))
    v13.add((11,12))
    count = {'A4':0, 'V13':0}
    assert len(v13)==28
    for missing in range(12):
        name = 'A4' if ANDRASFAI[missing] is not None else 'V13'
        image = (ANDRASFAI if name=='A4' else VEGA)[missing]
        assert image[missing] == -1
        assert all(0<=image[j]<(11 if name=='A4' else 13) for j in range(12) if j!=missing)
        for i,j in EDGES:
            if missing in (i,j):
                continue
            pair = tuple(sorted((image[i],image[j])))
            assert a4(*pair) if name=='A4' else pair in v13
        count[name] += 1
    return count


def verify_regular_plane():
    rows = [[F(int(j in ADJ[i])) for j in range(12)]+[F(2)] for i in range(12)]
    assert all(len(neighbors)==4 for neighbors in ADJ)
    pivots = []
    for j in range(12):
        k = len(pivots)
        i = next((i for i in range(k,12) if rows[i][j]),None)
        if i is None:
            continue
        rows[k],rows[i] = rows[i],rows[k]
        pivot = rows[k][j]
        rows[k] = [x/pivot for x in rows[k]]
        for i in range(12):
            if i!=k:
                m = rows[i][j]
                rows[i] = [x-m*y for x,y in zip(rows[i],rows[k])]
        pivots.append(j)
    assert pivots==list(range(10))
    for a,b in PROBES:
        w = capacities(a,b)
        assert list(w[10:]) == [a,b]
        assert all(sum(c*x for c,x in zip(row,w))==row[-1] for row in rows)
    assert len(SYMMETRIES)==8
    for groups, permutation in SYMMETRIES.items():
        shift = list(map(int,groups.split(',')))
        assert sorted(permutation)==list(range(12))
        assert all((j in ADJ[i]) == (permutation[j] in ADJ[permutation[i]])
                   for i,j in itertools.combinations(range(12),2))
        assert all(GROUPS[permutation[i]]==shift[GROUPS[i]] for i in range(12))
        assert {shift[0],shift[1]} in ({0,1},{2,3})
        assert {shift[2],shift[3]} == set(range(4)) - {shift[0], shift[1]}
    return len(pivots)


def verify_ordinary_example():
    w = tuple(int(4*x) for x in capacities(F(1,2), F(1,4)))
    total, profiles, minimum, winners, winning_profiles = 0,0,10000,0,0
    for v in itertools.product(*(range(t+1) for t in w)):
        if sum(v)!=12:
            continue
        profiles += 1
        count=math.prod(math.comb(t,s) for t,s in zip(w,v))
        total += count
        energy=sum(v[i]*v[j] for i,j in EDGES)
        if energy<minimum:
            minimum,winners,winning_profiles = energy,0,0
        if energy==minimum:
            winners+=count
            winning_profiles+=1
    assert total==math.comb(24,12)
    return dict(vertices=sum(w),degree=8, ordinary_halves=total, profiles=profiles,
                minimum=minimum, minimizing_halves=winners, minimizing_profiles=winning_profiles)


def main():
    rank=verify_regular_plane()
    images=verify_images()
    capacities_at_probes=[capacities(*v) for v in PROBES]
    digest=hashlib.sha256()
    policies=0
    witness_seen=False
    for mask in range(1<<12):
        full=[i for i in range(12) if mask>>i & 1]
        induced=[(i,j) for i,j in EDGES if (mask>>i) & (mask>>j) & 1]
        remainders=[3-sum(w[i] for i in full) for w in capacities_at_probes]
        base=[sum(w[i]*w[j] for i,j in induced) for w in capacities_at_probes]
        residual=(remainders[0], remainders[1]-remainders[0], remainders[3]-remainders[0])
        for pivot in range(12):
            if mask>>pivot & 1:
                continue
            neighbors=set(full)&ADJ[pivot]
            values=[e+r*sum(w[i] for i in neighbors) for e,r,w in zip(base,remainders,capacities_at_probes)]
            cost=coefficients(values)
            s=[w[pivot]-r for w,r in zip(capacities_at_probes,remainders)]
            slack=(s[0],s[1]-s[0],s[3]-s[0])
            if not certify(residual,slack,cost):
                continue
            policies+=1
            digest.update((str((mask,pivot,residual,slack,cost))+'\n').encode())
            if (mask,pivot)==(489,9):
                assert cost==TARGET and residual==(0,1,-1)
                assert all(affine(row,v)>=0 for row in (residual,slack) for v in geometry(SIMPLEX))
                witness_seen=True
    assert policies==16710 and witness_seen
    return dict(regular_rank=rank, feasible_policies=policies, all_policies=24576,
                automorphisms=8, attaining_full_mask=489, attaining_pivot=9,
                proper_deletions_by_target=images, rows_sha256=digest.hexdigest(),
                extremizer=verify_ordinary_example())


if __name__=='__main__':
    print(json.dumps(main(),indent=2))
