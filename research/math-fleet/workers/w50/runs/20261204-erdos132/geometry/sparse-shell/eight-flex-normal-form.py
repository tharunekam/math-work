import json,sys,sympy as s
from math import lcm
src=json.load(open(sys.argv[1]))
for r in src:
    K=max(r['w'])+1;X=s.symbols('x1:'+str(K));G=[s.sympify(t) for t in r['basis']]
    F,=[g for g in G if s.Poly(g,*X).total_degree()==2];u,v=sorted(F.free_symbols,key=str);Q=s.Poly(F,u)
    assert Q.LC()==1
    sol,=s.solve([g for g in G if g!=F],[x for x in X if x not in (u,v)],dict=True)
    vals=[s.Integer(1)]+[sol.get(t,t) for t in X]
    def poly(q):
        Z=s.Poly(q,v)
        return [str(Z.nth(i)) for i in range(max(0,Z.degree()+1))] if not Z.is_zero else []
    def elem(q):
        h=s.Poly(q,u);return [poly(h.nth(0)),poly(h.nth(1))]
    print(json.dumps({'i':r['i'],'a':poly(Q.nth(1)),'b':poly(Q.nth(0)),'L':list(map(elem,vals))}),flush=True)
