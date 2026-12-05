from itertools import combinations
from functools import lru_cache
from collections import Counter

def vec(x): return tuple(x//3**i%3 for i in range(4))
def enc(v): return sum((x%3)*3**i for i,x in enumerate(v))
def norm(v): return min(enc(v),enc([-x for x in v]))
P=[i for i in range(1,81) if norm(vec(i))==i]
idx={x:i for i,x in enumerate(P)}
def bit(x): return 1<<idx[x]
def line(a,b):
    u,v=vec(a),vec(b)
    return bit(a)|bit(b)|bit(norm([x+y for x,y in zip(u,v)]))|bit(norm([x-y for x,y in zip(u,v)]))
L=sorted({line(a,b) for a,b in combinations(P,2)})
assert len(P)==40 and len(L)==130 and all(l.bit_count()==4 for l in L)
T=sum(bit(i) for i in [1,3,9,27]); mandatory=[line(a,b) for a,b in combinations([1,3,9,27],2)]
C=[]
def caps(c,lo):
    if c.bit_count()==10:
        C.append(c); return
    for i in range(lo,40):
        b=1<<i
        if c&b: continue
        if all(not(l&b) or (l&c).bit_count()<2 for l in L): caps(c|b,i+1)
caps(T,0); assert len(C)==24
counts=Counter()
for c in C:
    f=[l&~c for l in mandatory]; used=0
    for a in f:
        assert not a&used; used|=a
    extras=c&~T
    rows=[(l&~c,l&extras) for l in L if l&T and not ((l&~c)&used)]
    # exact packing of at least 8 extra lines, covering all six extras
    @lru_cache(None)
    def go(i,occ,covered,need):
        if not need and covered==extras: return True
        if i==len(rows) or len(rows)-i<need or (30-occ.bit_count())//2<need: return False
        f,e=rows[i]
        if not f&occ and go(i+1,occ|f,covered|e,max(0,need-1)): return True
        return go(i+1,occ,covered,need)
    counts[go(0,used,0,8)]+=1
print('caps',len(C),'results',dict(counts))
