"""Independent admission and no-three-collinear witnesses for the two new words.

This uses full principal cubics to discover a candidate ideal, then checks all
nonprincipal cubics in the resulting quotient. Distinct-length saturation is
explicit. Classification coverage additionally uses published Table9.
"""
from pathlib import Path
from itertools import combinations,combinations_with_replacement
import json,sys,time
import sympy as s

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'ten_point_cores'))
from circular_patterns import invariant
from refine_patterns import matrix

def build(word):
    M=[[0]*10 for _ in range(10)]
    for (i,j),v in zip(combinations(range(10),2),word):M[i][j]=M[j][i]=v+1
    return M

def run():
    known=json.loads((HERE.parent/'ten_point_cores/reconstructed.json').read_text())
    old=[invariant(matrix(r)) for r in known]
    assert len(old)==len(set(old))==226
    new=list(map(json.loads,(HERE.parent/'nine_card_gluing/validated_field10.jsonl').read_text().splitlines()))
    xs=s.symbols('x0:5');L={0:s.S(0),6:s.S(1),**dict(zip(range(1,6),xs))}
    answer=[];newkeys=[]
    for row in new:
        word=row['key'];M=build(word);key=invariant(M);newkeys.append(key)
        assert key not in old
        def d(i,j):return L[M[i][j]]
        G=s.Matrix(9,9,lambda i,j:d(0,i+1)+d(0,j+1)-d(i+1,j+1))
        T=list(combinations(range(9),3))
        eq=list(set(s.expand(G.extract(t,t).det()) for t in T)-{0})
        gb=s.groebner(eq,*xs,domain=s.QQ,order='grevlex')
        assert all(p.as_expr()!=1 for p in gb.polys)
        # A separate nonprincipal-minor pass makes the rank implication exact.
        np=0
        for a,b in combinations_with_replacement(T,2):
            det=s.expand(G.extract(a,b).det())
            assert gb.reduce(det)[1]==0,(a,b)
            np+=1
        labels=[s.S(1),*xs];h=s.S(1)
        for f in xs+tuple(a-b for a,b in combinations(labels,2)):
            h=gb.reduce(s.expand(h*f))[1]
        inv=s.Symbol('inv');sat=s.groebner([p.as_expr() for p in gb.polys]+[inv*h-1],inv,*xs,domain=s.QQ,order='grevlex')
        assert all(p.as_expr()!=1 for p in sat.polys)
        witnesses=[]
        for a,b in combinations(range(10),2):
            pins=[c for c in range(10) if c not in (a,b) and M[c][a]==M[c][b]]
            if len(pins)>=3:witnesses.append({'base':[a,b],'apices':pins,'labels':[M[c][a]-1 for c in pins]})
        assert witnesses
        answer.append({'word':''.join(map(str,word)),'principal_basis':[str(p.as_expr()) for p in gb.polys],
                       'full_minor_checks':np,'saturated_basis':[str(p.as_expr()) for p in sat.polys],
                       'bisector_witnesses':witnesses,'invariant':key})
    assert len(set(newkeys))==2
    return {'known_distinct_patterns':226,'new_distinct_patterns':2,'total':228,'new_patterns':answer,
            'coverage_dependency':'Szollosi-Ostergard2020 Table9 exhaustive candidate upper bound228; not independently regenerated here'}

if __name__=='__main__':print(json.dumps(run(),indent=2))
