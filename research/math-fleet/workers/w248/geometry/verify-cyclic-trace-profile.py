"""Exact cyclic trace-occupancy minimization for the marked translation bound."""
import json
from pathlib import Path

def contribution(L,a,b,c):
    return max(0,a+int(a%L!=0)-b,c+int(c%L!=0)-b)

def minima(L,M):
    infinite=10**8
    if L==1:
        return [contribution(L,k,k,k) for k in range(M+1)]
    best=[infinite]*(M+1)
    for first in range(M+1):
        for second in range(M+1-first):
            states={(first,second,first+second):0}
            for _ in range(2,L):
                more={}
                for (a,b,s),cost in states.items():
                    for c in range(M+1-s):
                        state=(b,c,s+c)
                        candidate=cost+contribution(L,a,b,c)
                        if candidate<more.get(state,infinite):
                            more[state]=candidate
                states=more
            for (a,b,s),cost in states.items():
                best[s]=min(best[s],cost+contribution(L,a,b,first)+contribution(L,b,first,second))
    return best

def weak_compositions(m,L):
    if L==1:
        yield (m,)
    else:
        for v in range(m+1):
            for tail in weak_compositions(m-v,L-1):yield (v,)+tail

def direct(m,L):
    return min(sum(contribution(L,v[i-1],v[i],v[(i+1)%L]) for i in range(L))
               for v in weak_compositions(m,L))

def main():
    rows=[minima(L,12) for L in range(1,25)]
    for L in range(1,9):
        for m in range(7):
            assert rows[L-1][m]==direct(m,L)
    for L in range(11,25):
        assert all(v>=m for m,v in enumerate(rows[L-1]))
    assert rows[9][12]==11
    record={'max_mass':12,'lengths':list(range(1,25)),'minima_including_mass_zero':rows}
    assert record==json.loads(Path(__file__).with_name('cyclic-trace-profile-results.json').read_text())
    print(json.dumps(record,separators=(',',':')))

if __name__=='__main__':
    main()
