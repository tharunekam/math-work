"""Exact star/triangle cover for the universal degree-one-fifth graph."""
from hashlib import sha256
from pathlib import Path
from functools import lru_cache
from itertools import combinations, permutations
import json

def main():
    pair_masks=[(1<<i)|(1<<j) for i,j in combinations(range(10),2)
                if (i//2-j//2)%5 in (0,2,3)]
    assert len(pair_masks)==25
    stars=[sum(1<<j for j,s in enumerate(pair_masks) if s>>i&1) for i in range(10)]
    assert all(s.bit_count()==5 for s in stars)
    triangles=[]
    for i,j,k in combinations(range(25),3):
        a,b,c=pair_masks[i],pair_masks[j],pair_masks[k]
        if a&b and a&c and b&c and not(a&b&c):
            triangles.append((1<<i)|(1<<j)|(1<<k))
    assert len(triangles)==20
    parts=stars+triangles
    @lru_cache(None)
    def covering(S):
        if not S: return ()
        pivot=S&-S
        return min(((i,)+covering(S&~part) for i,part in enumerate(parts) if part&pivot),key=len)
    allv=(1<<25)-1
    opt=covering(allv)
    assert len(opt)==7 and covering.cache_info().currsize==656
    cover=0
    for i in opt:cover|=parts[i]
    assert cover==allv
    solutions=[]
    def enumerate_covers(start,picks,covered):
        if len(picks)==7:
            if covered==allv:solutions.append(tuple(picks))
            return
        for j in range(start,len(parts)-(7-len(picks))+1):
            if parts[j]&~covered:
                enumerate_covers(j+1,picks+[j],covered|parts[j])
    enumerate_covers(0,[],0)
    assert len(solutions)==230
    genuine=set()
    assignments=0
    for cover in solutions:
        choices=[[i for i,j in enumerate(cover) if parts[j]>>v&1] for v in range(25)]
        classes=[0]*7
        def put(v):
            nonlocal assignments
            if v==25:
                assert all(classes)
                assignments+=1
                genuine.add(tuple(sorted(classes)))
                return
            for i in choices[v]:
                classes[i]|=1<<v
                put(v+1)
                classes[i]^=1<<v
        put(0)
    assert assignments==17360 and len(genuine)==11920
    neighbors=[sum(1<<j for j,y in enumerate(pair_masks) if not x&y) for x in pair_masks]
    united={0:0}
    for part in parts:
        sub=part
        while sub:
            if sub not in united:
                united[sub]=0
                for i,a in enumerate(neighbors):
                    if sub>>i&1:united[sub]|=a
            sub=(sub-1)&part
    orders=[p for p in permutations(range(1,7)) if p[0]<p[-1]]
    assert len(orders)==360
    verified=0
    for groups in genuine:
        first=groups[0]
        for o in orders:
            reached=first
            while reached:
                previous=reached
                for j in o:reached=united[reached]&groups[j]
                reached=united[reached]&first
                if reached==previous:break
            assert reached
            verified+=1
    assert verified==4291200
    print(json.dumps(dict(source_sha256=sha256(Path(__file__).read_bytes()).hexdigest(),symbols=10,
           pair_masks=pair_masks,valid_type_count=25,stars=stars,triangles=triangles,states=covering.cache_info().currsize,
           chromatic_number=7,fractional_chromatic_number=5,independence_number=5,minimum_cover=opt,minimum_cover_families=len(solutions),color_assignments=assignments,
           unlabeled_color_partitions=len(genuine),all_cyclic_orders_have_directed_cycle=verified,circular_chromatic_number=7),
           sort_keys=True,separators=(",",":")))
if __name__=="__main__": main()
