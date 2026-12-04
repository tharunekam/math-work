"""Candidate Gram patterns from pairs of concentric regular pentagons with complex radius."""
from pathlib import Path
from itertools import combinations
import sympy as s
import json
from refine_patterns import refinement,matrix
D=Path(__file__).parent
r=s.Symbol('r');h=s.sqrt(5);T=(h-1)/2
X=[2,T,-1-T,-1-T,T]
A=[0,2-T,3+T,3+T,2-T]
def pol(e):return s.Poly(e,r,extension=h)
def check():
    catalog=json.loads((D/'reconstructed.json').read_text())
    known={refinement(matrix(row)) for row in catalog}
    hits=[];counts={}
    # A sign change of r includes the offset pi/5 after a permutation by an order-five rotation.
    lens=[]
    for i,j in combinations(range(10),2):
        f=(r*r if i>=5 else 1)*A[(i-j)%5] if i//5==j//5 else 1+r*r-r*X[(i-j)%5]
        lens.append(pol(f))
    classes=list(dict.fromkeys(lens))
    factors={q.monic() for a,b in combinations(classes,2) for q,e in (a-b).factor_list()[1]}
    for f in sorted(factors,key=lambda z:str(z.as_expr())):
        v=[a.rem(f) for a in lens]
        if any(a.is_zero for a in v) or len(set(v))>6:continue
        palette=list(dict.fromkeys(v));M=[[0]*10 for _ in range(10)]
        for p,(i,j) in zip(v,combinations(range(10),2)):M[i][j]=M[j][i]=palette.index(p)+1
        key=refinement(M);status='known' if key in known else 'new';counts[status]=counts.get(status,0)+1
        if status=='new':
            hits.append({'factor':str(f.as_expr()),'matrix':M,'palette_formulae':[str(p.as_expr()) for p in palette],'invariant':key})
            known.add(key)
    return {'initial_catalog_count':len(catalog),'irreducible_factors':len(factors),'counts':counts,'new':hits}
if __name__=='__main__':print(json.dumps(check(),indent=2))
