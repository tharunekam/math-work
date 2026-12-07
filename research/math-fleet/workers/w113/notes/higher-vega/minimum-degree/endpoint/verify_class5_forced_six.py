"""Certified extra six-cycle for the fifth zero-indexed twelve-landmark graph."""
import itertools
import json
from pathlib import Path


def indices(mask):
    return [i for i in range(12) if mask >> i & 1]


def main():
    rows=[30,225,1793,1793,353,2578,3090,3586,2076,172,204,480]
    base=json.loads(Path(__file__).with_name("critical-landmark-census.json").read_bytes())["4"]["classes"][5]
    assert base["rows"]==rows
    types=[m for m in range(4096) if m.bit_count()==4 and all(not (rows[i]&m) for i in indices(m))]
    assert len(types)==26
    while True:
        nxt=[b for b in types if all(any(c>>i&1 and not (b&c) for c in types)
                                     for i in indices(4095^b))]
        if nxt==types:break
        types=nxt
    assert types==base["allowed_types"] and len(types)==20
    proofs=[]
    for pair1,pair2,cycle in [((5,10),(6,9),["x",5,9,"y",6,10]),
                              ((0,11),(1,8),["x",0,1,"y",8,11])]:
        forced=[]
        for i,j in [pair1,pair2]:
            assert not(rows[i]>>j&1)
            compatible=[c for c in types if c>>i&1 and c>>j&1]
            assert len(compatible)==1 and compatible[0] not in rows
            forced.append(compatible[0])
        x,y=forced
        assert x!=y and (x&y)
        old=[z for z in cycle if isinstance(z,int)]
        oldmask=sum(1<<j for j in old)
        def adjacent(u,v):
            if isinstance(u,str) and isinstance(v,str):return False
            if isinstance(v,str):u,v=v,u
            if isinstance(u,str):return bool((x if u=="x" else y)>>v&1)
            return bool(rows[u]>>v&1)
        for i,j in itertools.combinations(range(6),2):
            assert adjacent(cycle[i],cycle[j])==(j-i in [1,5])
        hits={str(c):(c&oldmask).bit_count()+int(not(c&x))+int(not(c&y)) for c in types}
        assert set(hits.values())=={2}
        proofs.append(dict(nonedge_pairs=[pair1,pair2],forced_types=forced,cycle=cycle,
                           largest_possible_neighborhood_hits=hits))
    print(json.dumps(dict(class_index=5,source_commit="635e9e589100912f60016985da0647acf99c7e2d",
                          allowed_types=types,forced_cycles=proofs),indent=2,sort_keys=True))


if __name__=="__main__":
    main()
