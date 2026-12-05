"""Audit the Q5 single-direction covering threshold by preorder closure."""
from collections import Counter
from functools import cache
from itertools import combinations, permutations, product
import json
from pathlib import Path

EDGES=[(u,i) for i in range(5) for u in range(32) if not u>>i&1]
INDEX={e:k for k,e in enumerate(EDGES)}
FACES=[(i,j,sum(1<<INDEX[e] for e in ((u,i),(u^(1<<j),i),(u,j),(u^(1<<i),j))))
       for i,j in combinations(range(5),2) for u in range(32) if not u&((1<<i)|(1<<j))]
def empty_count(g):
    return sum(not (g&f) for _,_,f in FACES)
def transverse_data(i):
    sites=[u for u in range(32) if not u>>i&1]
    even=sum(1<<k for k,u in enumerate(sites) if u.bit_count()%2==0)
    arcs=[]
    for k,u in enumerate(sites):
        for j in range(5):
            if j==i or u>>j&1:continue
            l=sites.index(u^(1<<j))
            pair=(1<<INDEX[u,j]) | (1<<INDEX[u^(1<<i),j])
            a,b=(k,l) if even>>k&1 else (l,k)
            arcs.append((a,b,pair))
    return even,arcs
DATA=[transverse_data(i) for i in range(5)]
@cache
def best_completion(i,fixed):
    if any(i not in (a,b) and not fixed&f for a,b,f in FACES):return None
    even,arcs=DATA[i]
    reach=[1<<k for k in range(16)]
    for a,b,pair in arcs:
        value=pair&fixed
        if value==pair:reach[a]|=1<<b
        if not value:reach[b]|=1<<a
    for k in range(16):
        for a in range(16):
            if reach[a]>>k&1:reach[a]|=reach[k]
    closures=[0]
    for v in range(16):
        if even>>v&1:
            closures += [u|reach[v] for u in closures]
    odd=65535^even
    mask=max((u^odd for u in closures),key=int.bit_count)
    h=fixed|(mask<<(16*i))
    assert all(0<(h&f).bit_count()<4 for _,_,f in FACES)
    return h

def direct(g):
    per=[best_completion(i,g&~(65535<<(16*i))) for i in range(5)]
    return max((h for h in per if h is not None),key=int.bit_count,default=None)

@cache
def neutral_completions(i,fixed):
    even,arcs=DATA[i]
    odd=65535^even
    target=55-fixed.bit_count()
    # Enumerate choices on the eight even sites, then free odd sites.
    k_neighbors=[0]*16
    for a,b,pair in arcs:
        if fixed&pair==pair:k_neighbors[a]|=1<<b
    choices=[(0,0)]
    for v in range(16):
        if even>>v&1:
            choices += [(e|1<<v,t|k_neighbors[v]) for e,t in choices]
    result=[]
    for chosen,blocked in choices:
        need=target-chosen.bit_count()
        if need<0:continue
        free=odd&~blocked
        if free.bit_count()<need:continue
        for indices in combinations((x for x in range(16) if free>>x&1),need):
            result.append(fixed|((chosen|sum(1<<x for x in indices))<<(16*i)))
    return tuple(result)

def neutral_neighbors(g):
    return {h for axis in range(5)
            for h in neutral_completions(axis,g&~(65535<<(16*axis))) if h!=g}

def stabilizer():
    maps=[]
    for p,z in product((a+b for a in permutations((0,1)) for b in permutations((2,3,4))),range(4)):
        nodes=[z^sum(((u>>i)&1)<<p[i] for i in range(5)) for u in range(32)]
        maps.append([INDEX[min(nodes[u],nodes[u^(1<<i)]),p[i]] for u,i in EDGES])
    return maps

def permute(g,p):
    return sum(1<<target for k,target in enumerate(p) if (g>>k)&1)

def classes(gs):
    remaining=set(gs)
    maps=stabilizer()
    result=[]
    while remaining:
        g=min(remaining)
        orbit={permute(g,p) for p in maps}
        assert orbit<=remaining
        remaining.difference_update(orbit)
        result.append((g,len(orbit)))
    return result

def shortest_two(g):
    h=direct(g)
    if h.bit_count()==56:return ([g,h],[g,h])
    chosen=[]
    for n in sorted(neutral_neighbors(g)):
        h=direct(n)
        if h is not None and h.bit_count()==56:
            chosen.append([g,n,h])
            if not empty_count(n):break
    general=chosen[0] if chosen else None
    covered=next((p for p in chosen if not empty_count(p[1])),None)
    return general,covered

def brute_bound(g,expected):
    for i in range(5):
        shifted=65535<<(16*i)
        fixed=g&~shifted
        if any(i not in (a,b) and not fixed&f for a,b,f in FACES):continue
        blocked=[f>> (16*i)&65535 for a,b,f in FACES
                 if i in (a,b) and fixed&(f&~shifted)==(f&~shifted)]
        demanded=[f>>(16*i)&65535 for a,b,f in FACES
                  if i in (a,b) and fixed&(f&~shifted)==0]
        for s in range(65536):
            if fixed.bit_count()+s.bit_count()<=expected:continue
            assert any((s&m)==m for m in blocked) or any(not(s&m) for m in demanded)

def verify_move(g,h):
    difference=g^h
    assert difference and sum(bool(difference & (65535<<(i*16))) for i in range(5))==1
    for x in (g,h):
        assert x.bit_count()>=55 and all(x&f!=f for _,_,f in FACES)

def main():
    import argparse
    parser=argparse.ArgumentParser()
    parser.add_argument('catalog',type=Path)
    args=parser.parse_args()
    gs=sorted(int(s,16) for s in args.catalog.read_text().split())
    assert len(gs)==len(set(gs))==1736
    for g in gs:
        assert g.bit_count()==55 and not (g&FACES[0][2]) and all(g&f!=f for _,_,f in FACES)
    assert Counter(empty_count(g) for g in gs)=={1:1736}
    symmetry=stabilizer()
    vals=Counter()
    paths=[]
    for g,w in classes(gs):
        best=direct(g)
        value=best.bit_count()
        brute_bound(g,value)
        _,path=shortest_two(g)
        assert path and len(path)-1==(1 if value==56 else 2)
        for p in symmetry:
            sequence=[permute(v,p) for v in path]
            for x,y in zip(sequence,sequence[1:]):verify_move(x,y)
            assert not any(empty_count(y) for y in sequence[1:])
            assert sequence[-1].bit_count()==56
            assert all(y.bit_count()==55 for y in sequence[:-1])
            verify_move(sequence[0],permute(best,p))
        vals[value]+=w
        paths.append({'graph':hex(g),'orbit_size':w,'one_move_maximum':value,
                      'one_move_witness':hex(best),'covered_path_to_56':list(map(hex,path))})
    assert vals=={55:768,56:968}
    assert Counter(direct(g).bit_count() for g in gs)==vals
    print(json.dumps({'initial_graphs':len(gs),'initial_empties':{'1':len(gs)},'orbits':len(paths),
                      'maximum_covering_one_move':dict(sorted(vals.items())),
                      'minimum_covered_steps_to_56':{'1':vals[56],'2':vals[55]},'witnesses':paths},indent=2))

if __name__=='__main__':main()
