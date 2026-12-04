"""Repeat the frozen 2+2+9 projection verification with wider Sturm intervals."""
from pathlib import Path
import sys
from functools import lru_cache
from collections import Counter
import sympy as sp
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'global_forcing'))
import verify_two_two_nine as screen
@lru_cache(None)
def wide(p,v):
    if p.is_zero:return True
    if p.degree()==0:return False
    q=p.sqf_part()
    q=q.exquo(q.gcd(sp.Poly(v*(3*v*v-1),v,domain=sp.QQ)))
    return q.count_roots(0,sp.QQ(3,5))!=0
def run():
    screen.possible=wide
    screen.algebra.possible=wide
    screen.algebra.factors.cache_clear()
    screen.pivots.trigpoly=screen.trigpoly
    screen.pivots.facts.cache_clear()
    screen.projected.trigpoly=screen.trigpoly
    screen.projected.possible=wide
    screen.projected.substituted.cache_clear()
    counts=Counter();stats=Counter()
    for J,K,b,r in screen.rows():
        s,res=screen.check(J,K,b,r)
        counts[s]+=1
        if res:stats.update(res)
        if s=='signed eight':
            neighbors=screen.graph(J,K)[1]
            path=screen.signed_eight(neighbors,b)
            assert len(path)==len(set(path))==8
            assert all(v in neighbors[u] for u,v in zip(path,path[1:]))
            signatures=[]
            for a,c,d in zip(path,path[1:],path[2:]):
                N=neighbors[c]
                lo,hi=sorted((N.index(a),N.index(d)))
                signatures.append(((c-a)%13 < (d-a)%13,tuple(sorted(b[v] for v in N[lo:hi]))))
            assert len(set(signatures))==1
    print('Sturm upper 3/5 for every coordinate, physical x-box upper 1/4')
    print('word results',sorted(counts.items()))
    print('box results',dict(stats))
    assert sum(counts.values())==84 and not any(k.startswith('open') for k in counts)
if __name__=='__main__':run()
