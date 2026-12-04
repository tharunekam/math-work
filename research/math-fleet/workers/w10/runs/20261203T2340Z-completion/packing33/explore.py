from itertools import product
from time import monotonic
from collections import Counter

N=33
def points(r,c,i,j):
    return {(r+2*i,c+k) for k in range(3)} | {(r+k,c+2*j) for k in range(3)}
tiles=[points(r,c,i,j) for r,c,i,j in product(range(N-2),range(N-2),range(2),range(2))]
incident=[[] for _ in range(N*N)]
def boardmask(cells):
    return sum(1<<(r*N+c) for r,c in cells)
footprint=[boardmask(t) for t in tiles]
for t,U in enumerate(tiles):
    for r,c in U: incident[r*N+c].append(t)

def trial(require, limit):
    visits=0
    def go(remaining,occupied):
        nonlocal visits
        visits+=1
        if visits>limit: raise OverflowError
        if not remaining: return True
        best=None
        probe=remaining
        while probe:
            bit=probe&-probe
            probe-=bit
            v=bit.bit_length()-1
            a=[t for t in incident[v] if not occupied&footprint[t]]
            if not a: return False
            if best is None or len(a)<len(best): best=a
            if len(a)==1: break
        return any(go(remaining&~footprint[t],occupied|footprint[t]) for t in best)
    try: b=go(require,0)
    except OverflowError: b=None
    return b,visits
if __name__=='__main__':
    for m in range(3,18):
        U=boardmask(product(range(m),repeat=2))
        a=monotonic()
        res=trial(U,40000)
        print(m,res,round(monotonic()-a,3),flush=True)
        if res[0] is False: break
