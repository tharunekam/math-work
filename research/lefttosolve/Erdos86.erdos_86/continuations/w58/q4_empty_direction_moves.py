"""Exhaust direction replacements from the forced-empty 21-edge Q4 family."""
from collections import Counter, deque
from functools import cache
from itertools import combinations, permutations, product
from pathlib import Path
import json

N = 4
EDGES = [(v,i) for i in range(N) for v in range(1<<N) if not (v>>i)&1]
ID = {e:k for k,e in enumerate(EDGES)}
def face(v,i,j):
    edges=((v,i),(v^(1<<j),i),(v,j),(v^(1<<i),j))
    return sum(1<<ID[e] for e in edges)
FACES = tuple(face(v,i,j) for i,j in combinations(range(N),2)
              for v in range(1<<N) if not v&((1<<i)|(1<<j)))
def starts():
    # Q2 x Q2. The distinguished horizontal face above address zero is empty.
    # All four outer fibers and other three horizontal layers must have size 3.
    blocks=[face(base,2,3) for base in range(4)]+[face(outer,0,1) for outer in (4,8,12)]
    full=sum(blocks)
    omitted=[[1<<k for k in range(len(EDGES)) if block>>k&1] for block in blocks]
    result=set()
    for missing in product(*omitted):
        g=full^sum(missing)
        if all(g&f!=f for f in FACES):
            assert g.bit_count()==21 and g&face(0,0,1)==0
            result.add(g)
    return result
def empties(g):return sum(g&f==0 for f in FACES)

@cache
def completions(i,fixed):
    shift=8*i
    minimum=21-fixed.bit_count()
    result=[]
    for t in range(256):
        if t.bit_count()<minimum:continue
        g=fixed|(t<<shift)
        if all(g&f!=f for f in FACES):result.append(g)
    return tuple(result)
def neighbors(g):
    for i in range(N):
        for h in completions(i,g&~(255<<(8*i))):
            if h!=g:yield i,h

def single_best(g):
    return max((h.bit_count() for _,h in neighbors(g) if empties(h)==0),default=0)

def face_stabilizer():
    maps=[]
    for base, outer, flip in product(permutations((0,1)),permutations((2,3)),range(4)):
        perm=base+outer
        def vertex(v):
            return flip ^ sum(((v>>i)&1)<<perm[i] for i in range(N))
        maps.append(tuple(ID[min(vertex(v),vertex(v^(1<<i))),perm[i]] for v,i in EDGES))
    return maps

def transform(g,permutation):
    return sum(1<<target for src,target in enumerate(permutation) if g>>src&1)

@cache
def goals(g):
    return tuple(h for _,h in neighbors(g) if h.bit_count()>21 and empties(h)==0)

def shortest_improvement(g,covered_intermediates):
    parent={g:None}
    queue=deque([g])
    while queue:
        x=queue.popleft()
        if goals(x):
            path=[goals(x)[0]]
            while x is not None:
                path.append(x)
                x=parent[x]
            return list(reversed(path))
        for _,h in neighbors(x):
            if h.bit_count()!=21 or h in parent:continue
            if covered_intermediates and empties(h):continue
            parent[h]=x
            queue.append(h)
    raise AssertionError('No route to a covered strict improvement')

def check_move(g,h):
    changed=g^h
    assert changed and sum(bool(changed&(255<<(8*i))) for i in range(N))==1
    for x in (g,h):
        assert x.bit_count()>=21 and all(x&f!=f for f in FACES)

def checked_path(path,covered_intermediates):
    for g,h in zip(path,path[1:]):
        check_move(g,h)
    assert all(g.bit_count()==21 for g in path[:-1])
    assert path[-1].bit_count()>21 and not empties(path[-1])
    if covered_intermediates:assert all(not empties(g) for g in path[1:])

def main():
    initial=starts()
    automorphisms=face_stabilizer()
    remaining=set(initial)
    reps=[]
    histograms={key:Counter() for key in ('empties','one_move_maximum','strict_distance','strict_covered_distance')}
    while remaining:
        g=min(remaining)
        orbit={transform(g,p) for p in automorphisms}
        assert orbit<=remaining
        remaining.difference_update(orbit)
        best=single_best(g)
        first=next(h for _,h in neighbors(g) if h.bit_count()==best and empties(h)==0)
        unrestricted=shortest_improvement(g,False)
        covered=shortest_improvement(g,True)
        for p in automorphisms:
            x,y=transform(g,p),transform(first,p)
            check_move(x,y)
            assert best==y.bit_count() and not empties(y)
            assert x in initial
            checked_path([transform(v,p) for v in unrestricted],False)
            checked_path([transform(v,p) for v in covered],True)
        for name,val in (('empties',empties(g)),('one_move_maximum',best),
                         ('strict_distance',len(unrestricted)-1),('strict_covered_distance',len(covered)-1)):
            histograms[name][val]+=len(orbit)
        reps.append({'graph':hex(g),'orbit_size':len(orbit),'initial_empty':empties(g),
                     'one_move_maximum':best,'one_move_witness':hex(first),
                     'strict_path':list(map(hex,unrestricted)),
                     'strict_covered_path':list(map(hex,covered))})
    values={key:dict(sorted(counter.items())) for key,counter in histograms.items()}
    assert values['empties']=={1:440,2:16}
    assert values['one_move_maximum']=={21:136,22:312,23:8}
    assert values['strict_distance']=={1:320,2:136}
    assert values['strict_covered_distance']=={1:320,2:120,3:16}
    # Direct recomputation, independent of the orbit partition.
    assert Counter(single_best(x) for x in initial)==histograms['one_move_maximum']
    for flag,key in ((False,'strict_distance'),(True,'strict_covered_distance')):
        assert Counter(len(shortest_improvement(x,flag))-1 for x in initial)==histograms[key]
    print(json.dumps({'initial_graphs':len(initial),'orbits':len(reps),'census':values,
                      'witnesses':reps},indent=2))

if __name__=='__main__':main()

