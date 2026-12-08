from collections import Counter
from itertools import combinations
from nine_prime_norm import EDGES,cycles,find_relation,sign

def canonical(k):
    return min(tuple(e*x*sign(s,edge) for x,edge in zip(k,EDGES)) for s in range(16) for e in [-1,1])
def orbits():
    counts=Counter()
    for p in combinations(range(1,16),8):
        s=(0,)+p
        if cycles(s):continue
        for m in (3,5):
            r=find_relation(s,m)
            if r:break
        assert r
        pos,neg=r;k=[pos.count(i)-neg.count(i) for i in range(10)]
        counts[canonical(k)]+=1
    return counts
if __name__=='__main__':
 d=orbits()
 print(len(d),Counter((sum(abs(v) for v in k),freq) for k,freq in d.items()))
 for k in list(d)[:2]+[k for k in d if all(k)][:1]: print(k)
