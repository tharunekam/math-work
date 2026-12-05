"""Integer verification that a square-free Q5 cannot have 57 edges."""
from collections import Counter
from itertools import combinations, product

def edges(n):
    return [(u,i) for i in range(n) for u in range(1<<n) if not (u>>i)&1]

def faces(n):
    es=edges(n)
    return [sum(1<<es.index(t) for t in ((u,i),(u^(1<<j),i),(u,j),(u^(1<<i),j)))
            for i,j in combinations(range(n),2) for u in range(1<<n) if not u&((1<<i)|(1<<j))]

def make_dense_q4():
    e3,e4,fs=edges(3),edges(4),faces(3)
    triples={s:[] for s in range(5,10)}
    for h in range(4096):
        if 5<=h.bit_count()<=9 and all(h&f!=f for f in fs):
            triples[h.bit_count()].append(h)
    images=[{} for _ in range(2)]
    for layer in (0,1):
        for family in triples.values():
            for h in family:
                images[layer][h]=sum(1<<e4.index((u+8*layer,i)) for k,(u,i) in enumerate(e3) if h>>k&1)
    dense={s:[] for s in (22,23,24)}
    for vertical in range(256):
        conflict=sum(1<<k for k,(u,i) in enumerate(e3) if (vertical>>u)&(vertical>>(u^(1<<i)))&1)
        for a,b in product(triples,repeat=2):
            size=a+b+vertical.bit_count()
            if size<22:continue
            for x in triples[a]:
                absent=x&conflict
                for y in triples[b]:
                    if not absent&y:
                        assert size<=24
                        dense[size].append(images[0][x] | images[1][y] | (vertical<<24))
    return dense

EVENS=[u for u in range(16) if u.bit_count()%2==0]
ODDS=[u for u in range(16) if u.bit_count()%2]
ROWS=[[(edges(4).index((min(u,u^(1<<i)),i)),ODDS.index(u^(1<<i))) for i in range(4)] for u in EVENS]

def matching(h):
    partner=[None]*8
    def augment(u,seen):
        for k,v in ROWS[u]:
            if not ((h>>k)&1) or v in seen:continue
            seen.add(v)
            if partner[v] is None or augment(partner[v],seen):
                partner[v]=u
                return True
        return False
    return sum(augment(u,set()) for u in range(8))

dense=make_dense_q4()
print('dense Q4:', {s:len(v) for s,v in dense.items()})
for a,b in ((22,24),(23,23),(23,24),(24,24)):
    peak=0
    counts=Counter()
    for x,y in product(dense[a],dense[b]):
        m=matching(x&y)
        counts[m]+=1
        peak=max(peak,a+b+16-m)
    assert peak<=56, (a,b,peak)
    print(a,b,sum(counts.values()),'maximum',peak,'matching sizes',sorted(counts.items()))

