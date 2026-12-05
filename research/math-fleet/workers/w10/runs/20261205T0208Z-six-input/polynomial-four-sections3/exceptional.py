"""Find and directly resolve every possible exceptional specialization of a raw group-law formula."""
from functools import lru_cache
from pathlib import Path
import json,sys
import sympy as sp
import shell
sys.path.insert(0,str(shell.here.parent/'polynomial-four-sections'))
import search as p,verify as v
HERE=Path(__file__).resolve().parent
@lru_cache(None)
def iroots(poly):
    if len(poly)<=1:return ()
    # Every positive integer root is among the rational roots in QQ.
    P=sp.Poly(p.evalp(poly,p.V),p.V,domain=sp.QQ)
    return tuple(sorted(int(a) for a in P.ground_roots() if a.q==1 and a>0))
def poles(z,zero=False):
    n,d=p.normalized(z)
    return set(iroots(tuple(d))) | (set(iroots(tuple(n))) if zero else set())
def run():
    charts=[json.loads(l) for l in (HERE/'charts.jsonl').read_text().splitlines()]
    fam=json.loads((HERE/'families.json').read_text());checks=0;words=0;rows=[]
    for name,f in fam.items():
        cs=[r for r in charts if r['family']==name]
        byword={}
        for r in cs:byword.setdefault(tuple(r['word']),[]).append(r)
        start,b,c,X,Y,L,A,B=p.family(name);T=[None,-p.F.one,-1/b,-1/c]
        @lru_cache(None)
        def num(k):return v.curve(f,k,False)
        for w,data in byword.items():
            words+=1;P=None;exc=set()
            for weight,rx,ry in zip(w,X,Y):
                R=rx,ry if weight>=0 else -ry
                for _ in range(abs(weight)):
                    if P is not None:
                        exc|=poles(P[0])|poles(P[1])
                        if P[0]!=R[0]:exc|=poles(P[0]-R[0],True)
                        elif P[1]+R[1]!=0:exc|=poles(2*P[1],True)
                    P=shell.raw_add(P,R,L,A,B)
            if P is not None:exc|=poles(P[0])|poles(P[1])
            for r in data:
                j=r['torsion'];ex=set(exc)
                if j and P is not None and P[0]!=T[j]:ex|=poles(P[0]-T[j],True)
                ex={k for k in ex if k>=start}
                if ex:rows.append([name,list(w),j,sorted(ex)])
                for k in ex:
                    l,H,J,G,tors=num(k);R=v.linear_comb(G,w,tors[j],H,J)
                    if r.get('infinity'):assert R is None
                    else:
                        n,d=p.evalp(r['n'],k),p.evalp(r['d'],k)
                        if d==0:assert R is None
                        else:assert R and R[0]*d==l*n
                    checks+=1
    z=dict(words=words,charts=len(charts),cached_polynomials=iroots.cache_info().currsize,exceptional_group_evaluations=checks,events=rows)
    (HERE/'exceptional.json').write_text(json.dumps(z,separators=(',',':'))+'\n');print({k:v for k,v in z.items() if k!='events'})
if __name__=='__main__':run()
