"""Replay the complete two-omission coverage directly over the rational coefficient rings."""
import itertools
import json
from pathlib import Path

root = Path(__file__).resolve().parent
charts = json.loads((root/'four-coefficient-spokes.json').read_text())
totals = dict(fields=0, unordered_omissions=0, covered=0, listed=0, nondegenerate=0, rational_four_tuples=0, old_radii_survivors=[])
misses = []
for c in charts:
    n, word, mod, pal = c['n'], c['word'], c['modulus'], c['palette']
    degree = len(mod)
    def mul(u,v):
        out = [0]*(2*degree-1)
        for i,a in enumerate(u):
            for j,b in enumerate(v):
                out[i+j] += a*b
        for i in reversed(range(degree,len(out))):
            for j,coefficient in enumerate(mod):
                out[i-degree+j] -= out[i]*coefficient
        return out[:degree]
    def edge(a,b):
        if a>b:
            a,b=b,a
        return pal[int(word[a*(2*n-a-1)//2+b-a-1])]
    triangles = []
    for a,b,h in c['old']:
        assert 0<=a<b<h<n
        A,C,B = edge(a,b),edge(a,h),edge(b,h)
        T = [x+y-z for x,y,z in zip(A,C,B)]
        G = [4*x-y for x,y in zip(mul(A,C),mul(T,T))]
        assert any(G)
        triangles.append((a,b,h))
    totals['fields']+=1
    totals['listed']+=len(c['old'])
    totals['nondegenerate']+=len(triangles)
    for i,j in itertools.combinations_with_replacement(range(n),2):
        totals['unordered_omissions']+=1
        if any(i not in q and j not in q for q in triangles):
            totals['covered']+=1
        else:
            misses.append([c['id'],c['index'],i,j])
            assert n==6 and pal==[[9],[3],[1],[4]]
            assert [edge(a,b)[0] for a,b in [(0,4),(0,5),(4,5),(4,1),(5,1),(0,2),(0,3),(1,2),(1,3)]] == [1,4,1,4,1,3,3,3,3]
            for x,y,z,w in itertools.product([1,3,4,9], repeat=4):
                totals['rational_four_tuples']+=1
                if x-2*y+z==2 and y-2*z+w==2:
                    totals['old_radii_survivors'].append([x,y,z,w])
assert misses==[[5434,0,2,3]]
assert totals==dict(fields=159,unordered_omissions=3883,covered=3882,listed=880,nondegenerate=880,rational_four_tuples=256,old_radii_survivors=[[3,1,1,3]])
print(json.dumps(dict(**totals,exceptional_omissions=misses),sort_keys=True))
