"""Exact 10-point ≤6-distance constructions containing eight sites of a regular m-gon."""
from pathlib import Path
from itertools import combinations,permutations
from functools import cache
from collections import Counter
import json,sys
import sympy as s
from refine_patterns import refinement,matrix

D=Path(__file__).parent
def circular(m,known):
    K=s.QQ.cyclotomic_field(2*m);z=K.unit;o=K.one;O=K.zero
    ps=[o]
    for k in range(1,2*m):ps.append(ps[-1]*z)
    x=lambda j:ps[j%(2*m)]
    co=lambda j:x(j)+x(-j)
    points=[(x(2*j),x(-2*j)) for j in range(m)]
    def d(p,q):return (p[0]-q[0])*(p[1]-q[1])
    steps=[2*o-co(2*j) for j in range(m//2+1)]
    @cache
    def pool(labels):
        vals=[steps[j] for j in labels];qq={(O,O)}
        for k in range(1+int(m%2==0)):
            proj=set(co(2*j-k) for j in range(m));radii=set()
            for a,b in combinations(proj,2):
                for i,j in permutations(vals,2):
                    h=(j-i)/(a-b)
                    if h not in (o,-o,O) and h*h-a*h+o==i:radii.add(h)
            for h in radii:
                for i in range(k,2*m,2):qq.add((h*x(i),h*x(-i)))
        return set(qq)|set(points)
    seen=set();news=[];tally=Counter()
    for I in combinations(range(m),8):
        if I in seen:continue
        seen.update(tuple(sorted((k+sign*j)%m for j in I)) for k in range(m) for sign in (-1,1))
        P=[points[i] for i in I];J=tuple(sorted(set(min(j-i,m-(j-i)) for i,j in combinations(I,2))))
        pal={steps[j] for j in J}
        if len(pal)>6:continue
        assert len(pal)>=4
        rq={q:{d(p,q) for p in P} for q in pool(J)-set(P)}
        rq={q:t for q,t in rq.items() if len(t|pal)<=6}
        tally['masks']+=1
        for q,h in combinations(rq,2):
            values=pal|rq[q]|rq[h]|{d(q,h)}
            if len(values)>6:continue
            sites=P+[q,h];M=[[0]*10 for _ in range(10)]
            colors=list(values)
            for j in range(10):
                for i in range(j):M[i][j]=M[j][i]=colors.index(d(sites[i],sites[j]))+1
            key=refinement(M);tally['completions']+=1
            if key in known:continue
            known.add(key)
            news.append({'m':m,'mask':I,'two_extra_as_Qzeta2m':[[str(v) for v in u[0].to_list()] for u in (q,h)],'palette_as_Qzeta2m':[[str(v) for v in a.to_list()] for a in colors],'matrix':M,'refinement':key})
    return {'m':m,'counts':dict(tally),'new':news}
if __name__=='__main__':
    known={refinement(matrix(v)) for v in json.loads((D/'reconstructed.json').read_text())}
    for m in range(8,14):print(json.dumps(circular(m,known)),flush=True)
