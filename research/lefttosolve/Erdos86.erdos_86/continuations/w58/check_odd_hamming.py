"""Check the all-odd Hamming-code gauge and count its incident faces."""
from itertools import combinations
from collections import Counter

def verify(r):
    n = (1 << r) - 1
    size = 1 << n
    def original(v,i):
        return -1 if (v & ((1 << i)-1)).bit_count() % 2 else 1
    # Hamming parity check columns are the distinct nonzero r-bit words.
    syndrome = [0]*size
    centers=[]
    for v in range(size):
        if v:
            low=v & -v
            syndrome[v] = syndrome[v^low] ^ low.bit_length()
        if syndrome[v]==0:
            centers.append(v)
    tests=[]
    for mode in ("positive","mixed"):
        t={c:1 if mode=="positive" or c.bit_count()%3 else -1 for c in centers}
        phases=[1]*size
        for c in centers:
            for i in range(n):
                phases[c^(1<<i)] = original(c,i)*t[c]
        def edge(v,i):
            return phases[v]*phases[v^(1<<i)]*original(v,i)
        degree=[sum(edge(v,i) for i in range(n)) for v in range(size)]
        for v,h in enumerate(degree):
            s=syndrome[v]
            assert h==(n*t[v] if not s else t[v^(1<<(s-1))])
        assert sum(h*h for h in degree)==n*size
        census=Counter()
        imbalance=[0]*size
        for i,j in combinations(range(n),2):
            mi,mj=1<<i,1<<j
            for v in range(size):
                if v&(mi|mj):
                    continue
                signs=edge(v,i),edge(v^mj,i),edge(v,j),edge(v^mi,j)
                k=sum(s>0 for s in signs)
                assert k in (1,3)
                census[k]+=1
                for u in (v,v^mi,v^mj,v^mi^mj):
                    imbalance[u]+=k-2
        if mode=="positive":
            for v,b in enumerate(imbalance):
                assert 2*b==(n*(n-1) if syndrome[v]==0 else 3*(n-1))
            assert sum(degree)*(n+1)==2*n*size
        tests.append((mode,census[1],census[3]))
    print(n,len(centers),tests)
for r in (2,3,4):
    verify(r)
