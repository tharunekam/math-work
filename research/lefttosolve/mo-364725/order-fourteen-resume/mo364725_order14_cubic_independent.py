from itertools import combinations
from collections import Counter
from functools import lru_cache
T=tuple(map(frozenset,combinations(range(7),3)))
A=tuple(frozenset(j for j,t in enumerate(T) if not s&t) for s in T)
counts=Counter(); calls=0
@lru_cache(None)
def dfs(R,C,NR,NC,doneR,doneC):
    global calls
    calls+=1
    if R&NR or C&NC or len(R)>14 or len(C)>14:return
    if R==doneR and C==doneC:
        assert len(R)==len(C)
        counts[len(R)]+=1;return
    side=0 if R-doneR else 1
    if side==0:
        i=min(R-doneR)
        for j in A[i]-C:
            dfs(R,C|(A[i]-{j}),NR,NC|{j},doneR|{i},doneC)
    else:
        i=min(C-doneC)
        for j in A[i]-R:
            dfs(R|(A[i]-{j}),C,NR|{j},NC,doneR,doneC|{i})
if __name__=='__main__':
    missing=min(A[0]); dfs(frozenset({0}),A[0]-{missing},frozenset(),frozenset({missing}),frozenset({0}),frozenset())
    print('calls',calls,'completed',sorted(counts.items()))
