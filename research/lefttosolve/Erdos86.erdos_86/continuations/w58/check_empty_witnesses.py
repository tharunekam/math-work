"""Verify all stored integer witness masks and finite face counts."""
from collections import Counter
from itertools import combinations
import json
from pathlib import Path

def check(n,mask,reverse=False):
    edges=[(u,i) for i in range(n) for u in range(1<<n) if not (u>>i)&1]
    idx={ed:(len(edges)-1-k if reverse else k) for k,ed in enumerate(edges)}
    counts=Counter()
    empty=None
    single=None
    for i,j in combinations(range(n),2):
        for v in range(1<<n):
            if v&((1<<i)|(1<<j)):continue
            face=[idx[e] for e in ((v,i),(v^(1<<j),i),(v,j),(v^(1<<i),j))]
            occ=[f for f in face if mask>>f&1]
            counts[len(occ)]+=1
            if not occ:empty=(v,i,j)
            if len(occ)==1:single=occ[0]
    assert not counts[4]
    return counts, empty, single

if __name__=='__main__':
    witnesses={2:('e','0'),3:('e7d','fc8'),4:('7edbbddb','6fbd78ec'),5:('debd79e6679ebed7db7d','b6df79ef7a97e95cbff4')}
    for n,(covered,forced) in witnesses.items():
        a,b=int(covered,16),int(forced,16)
        assert check(n,a)[1] is None and check(n,b)[1] is not None
        print(n,'covered',a.bit_count(),'forced',b.bit_count())
    h=int('0xe7be7ddbda67b7f9ed9f5be659e7a79ee79a79e57ddeebb7',16)
    c,z,s=check(6,h)
    assert h.bit_count()==132 and c=={1:8,2:44,3:188}
    assert check(6,h^(1<<s))[1] is not None
    print(6,'132-edge face counts',dict(sorted(c.items())),'delete one for 131 with empty')
    f=Path(__file__).with_name('q7_orbit_masks.json')
    q7=json.loads(f.read_text())['canonical']
    assert len(q7)==len(set(q7))==180
    odd=0
    for bits in q7:
        h=int(bits,16);c,z,s=check(7,h,reverse=True)
        assert h.bit_count()==304 and z is None
        odd += c[2]==0
        assert s is not None and check(7,h^(1<<s),reverse=True)[1] is not None
    print(7,'304-edge orbit reps',len(q7),'all covered','odd reps',odd)

