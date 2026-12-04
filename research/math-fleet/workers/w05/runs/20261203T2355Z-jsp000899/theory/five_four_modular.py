"""Finite Eisenstein residue-ring screening of five-site algebraic loci."""
from itertools import product,combinations
from fractions import Fraction
from pathlib import Path
from functools import lru_cache
from collections import defaultdict
from sympy import Poly,QQ,symbols
from classify_k5_three import edges,canonical_colors
from five_four_local_screen import flags
import json,sys

x,y,z=symbols('x y z')
def integer_form(s):
    p=Poly(s,x,y,z,domain=QQ).clear_denoms(convert=True)[1].primitive()[1]
    deg=p.total_degree()
    return [(int(c),(deg-sum(exps),)+exps) for exps,c in p.terms()]
def local(M,P):
    def N(x,y):return (x*x+x*y+y*y)%M
    coords=list(product(range(M),repeat=2))
    lens=defaultdict(list)
    for a,b in coords:lens[N(a,b),N(a-1,b)].append((a,b))
    norm_vals=sorted({N(a,b) for a,b in coords})
    @lru_cache(None)
    def separated(w):return set(flags(w,3 if P==3 else 4))
    @lru_cache(None)
    def ingredient(value,power):return pow(value,power,M)
    def eval_(e,vals):
        out=0
        for c,mons in e:
            for v,m in zip(vals,mons):c*=ingredient(v,m)
            out+=c
        return out%M
    def metric(w,r,vals):
        i,j=edges[w.index(r)]
        def d(a,b):return vals[w[edges.index(tuple(sorted((a,b))))]]
        rest=[k for k in range(5) if k not in [i,j]]
        candidates={k:lens[d(i,k),d(j,k)] for k in rest}
        if any(not v for v in candidates.values()):return False
        rest.sort(key=lambda k:len(candidates[k]));a,b,c=rest
        for v in candidates[a]:
            bs=[p for p in candidates[b] if N(p[0]-v[0],p[1]-v[1])==d(a,b)]
            if not bs:continue
            for p in candidates[c]:
                if N(p[0]-v[0],p[1]-v[1])!=d(a,c):continue
                if any(N(p[0]-q[0],p[1]-q[1])==d(b,c) for q in bs):return True
        return False
    def check(w,locus):
        forms=[integer_form(s) for s in locus];allowed=separated(w)
        for r in range(4):
            for vals_ in product(norm_vals,repeat=3):
                vals=vals_[:r]+(1,)+vals_[r:]
                if tuple(v%P for v in vals) not in allowed:continue
                if all(not eval_(e,vals) for e in forms) and metric(w,r,vals):return [r,list(vals)]
        return None
    return check
def main():
    path=Path(__file__).with_name('screen_five_four.jsonl')
    tests=[(int(k),int(p)) for p,k in (s.split(':') for s in sys.argv[1:])]
    r=[(a['class_id'],j,tuple(a['word']),c) for a in map(json.loads,path.open()) for j,c in enumerate(a['retained_nonfinite_loci'])]
    for m,p in tests:
        check=local(m,p)
        for i,j,w,c in r:
            print(json.dumps({'m':m,'p':p,'class_id':i,'locus':j,'specialization':check(w,c)},sort_keys=True),flush=True)
if __name__=='__main__':main()
