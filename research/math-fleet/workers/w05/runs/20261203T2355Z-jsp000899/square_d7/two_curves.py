"""Intersect each seven-label curve with necessary axial and across-orbit equalities."""
import json,sys
from collections import Counter
from functools import lru_cache
from itertools import combinations
import sympy as s
from two_parameters import setup

def sat(line,bs):
    L,Z,eq,S=setup(line);out={'input':line,'branches':[]};seen=set()
    axial=[s.expand((b-a)**2-4*(a+b-2)) for a,b in combinations(L,2)]
    def positions(T):
        a,b,c,d=T;x=(L[d]-L[a])/4;y=(L[c]-L[b])/4
        return [(p*h,q*k) for p,q in [(x,y),(y,x)] for h,k in [(1,1),(1,-1),(-1,1),(-1,-1)]]
    U,V=map(positions,S)
    def distance(p,q):return s.expand((p[0]-q[0])**2+(p[1]-q[1])**2)
    relative=[tuple(f-l for l in L) for f in (distance(U[0],v) for v in V)]
    sign=[L[0]]+[b-a for a,b in combinations(L,2)]
    def recurse(forms):
        G=s.groebner(forms,*Z,domain=s.QQ,order='lex');gs=tuple(p.as_expr() for p in G.polys)
        if gs in seen:return
        seen.add(gs)
        if 1 in gs:return
        @lru_cache(None)
        def red(f):return G.reduce(f)[1]
        if any(red(z).is_nonpositive for z in sign):return
        for p in G.polys:
            if p.total_degree()<=1:continue
            fac=p.factor_list()[1]
            if len(fac)>1 or fac[0][1]>1:
                for f,_ in fac:recurse(gs+(f.as_expr(),))
                return
        if G.is_zero_dimensional:
            out['branches'].append({'dim':'finite','G':list(map(str,gs))});return
        def normalized(options):
            return {s.Poly(y,*Z,domain=s.QQ).monic().as_expr() for x in options if (y:=red(x)).free_symbols}
        def branch(options):
            for f in sorted(normalized(options),key=str):recurse(gs+(f,))
        if not any(red(a)==0 for a in axial):
            branch(axial);return
        miss=[row for row in relative if not any(red(f)==0 for f in row)]
        if len(miss)>=5:
            miss.sort(key=lambda row:len(normalized(row)))
            branch([f for row in miss[:5] for f in row]);return
        out['branches'].append({'dim':'curve','G':list(map(str,gs))})
    for b in bs:
        if b['dim']=='curve':recurse(tuple(s.sympify(p) for p in b['G']))
    return out
if __name__=='__main__':
    for a in map(json.loads,open(sys.argv[1])):
        if any(b['dim']=='curve' for b in a['branches']):print(json.dumps(sat(a['input'],a['branches']),separators=(',',':')),flush=True)
