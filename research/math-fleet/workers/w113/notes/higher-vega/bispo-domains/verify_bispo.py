"""Check the eleven physical maps and the complete all-index Bispo-target inventory."""
import hashlib
import json
from pathlib import Path

here=Path(__file__).resolve().parent
packet=json.loads((here/'bispo-domains.json').read_bytes())

def adjacency(index,apices):
    core=3*index-1
    n=core+6+(2 if apices else 0)
    def adjacent(a,b):
        if a==b:return False
        if a<core and b<core:return index<=(b-a)%core<=2*index-1
        if b<core:return adjacent(b,a)
        if a<core:return b-core<6 and (b-core)%3==a//index
        a,b=sorted((a-core,b-core))
        if b<6:return b-a in (1,5)
        if a<6:return (a%2==0 and b==6) or (a%2==1 and b==7)
        return a==6 and b==7
    return [sum(1<<b for b in range(n) if adjacent(a,b)) for a in range(n)]

def vertices(mask):
    while mask:
        v=(mask&-mask).bit_length()-1
        yield v
        mask^=1<<v

A=adjacency(3,True)
B=adjacency(3,False)
assert A==[2360,2416,2528,4801,4739,4615,9230,9244,25095,34104,19136,37895,26680,37312,38144,27136]
def hom_edges(mask,labels,target):
    count=0
    for u in vertices(mask):
        assert 0<=labels[u]<len(target)
        for v in vertices(A[u]&mask):
            assert target[labels[u]]>>labels[v]&1
            count+=1
    return count

def exhaustive_hom(mask,target):
    calls=0
    all_targets=(1<<len(target))-1
    def run(free,domains):
        nonlocal calls
        calls+=1
        if not free:return True
        v=min(vertices(free),key=lambda u:(domains[u].bit_count(),-(A[u]&free).bit_count(),u))
        others=free^(1<<v)
        for image in vertices(domains[v]):
            trial=domains.copy()
            ok=True
            for u in vertices(A[v]&others):
                trial[u]&=target[image]
                if not trial[u]:
                    ok=False
                    break
            if ok and run(others,trial):return True
        return False
    return run(mask,[all_targets]*16),calls

def covered(mask,domains):
    return any((mask&~d)==0 for d in domains)
old=packet['original_vega13_domains']
records=packet['bispo_domains']; domains=[p['mask'] for p in records]
assert len(old)==30 and len(set(domains))==len(domains)==11
edges=sum(hom_edges(p['mask'],p['image'],B) for p in records)
old_only=[m for m in range(65536) if not covered(m,old)]
new=[m for m in old_only if covered(m,domains)]
remaining=[m for m in old_only if not covered(m,domains)]
assert len(old_only)==268 and len(new)==160 and remaining==packet['remaining']
assert sorted(m for m in new if not any(m!=n and m&~n==0 for n in new))==domains
minimal=[m for m in remaining if not any(m!=n and n&~m==0 for n in remaining)]
obstructions=[]; totals=[]
# A source of size twelve compresses to the index-five target, including the shorter final phase.
for family in packet['obstruction_classes']:
    rep=family['representative'];assert rep.bit_count()==12
    for g in family['members']:
        mask,image=g['mask'],g['isomorphism'];obstructions.append(mask)
        assert set(image[v] for v in vertices(mask))==set(vertices(rep))
        assert mask.bit_count()==rep.bit_count()
        for u in vertices(mask):
            for v in vertices(mask):
                assert (A[u]>>v)&1==(A[image[u]]>>image[v])&1
    positive,calls=exhaustive_hom(rep,adjacency(5,False))
    assert not positive
    totals.append({'representative':rep,'multiplicity':len(family['members']),'complete_search_nodes':calls})
assert sorted(obstructions)==minimal and len(minimal)==15
assert all(any(o&~m==0 for o in obstructions) for m in remaining)
answer={'source_adjacency':A,'original_domains':len(old),'originally_covered':65536-len(old_only),
        'new_domains':len(domains),'additional_supports':len(new),'total_covered':65536-len(remaining),
        'remaining':len(remaining),'minimal_remaining':len(minimal),'maximal_map_directed_edges':edges,
        'minimal_families':totals,'apex_occupancy':[sum((m>>14)==k for m in new) for k in range(4)],
        'sizes':{k:sum(m.bit_count()==k for m in new) for k in range(11,15)},
        'native_source_sha256':packet['source_sha256']}
print(json.dumps(answer,sort_keys=True,indent=2))
