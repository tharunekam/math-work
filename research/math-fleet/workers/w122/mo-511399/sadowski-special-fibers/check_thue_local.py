"""Independently exercise the local sieve on exact solutions and finite residue classes."""
from itertools import product
from fractions import Fraction as Q
from math import isqrt,gcd,prod
from pathlib import Path
import json
from fiber_thue import value
from thue_local import val,unitclass,admissible
root=Path(__file__).resolve().parent
def cross(u,v):return [u[1]*v[2]-u[2]*v[1],u[2]*v[0]-u[0]*v[2],u[0]*v[1]-u[1]*v[0]]
def dot(u,v):return sum(a*b for a,b in zip(u,v))
def main():
    rows=list(map(json.loads,(root/'fiber-thue-9932.jsonl').read_text().splitlines()))
    saved=list(map(json.loads,(root/'thue-local-9932.jsonl').read_text().splitlines()))
    hits=json.loads((root/'pell-projection-9932-1000.json').read_text())['marks']
    count=0;marks=[]
    for r,s in zip(rows,saved):
        M=r['matrix'];R=r['quartic'];D=r['squarefree'];A=r['coefficients']
        for xx in [0]+[x for x,y in hits]:
            ys=[]
            for a,d in zip(A,D):
                q,v=divmod(a*xx+1,d)
                if v or isqrt(q)**2!=q:break
                ys.append(isqrt(q))
            if len(ys)!=3:continue
            ts=list(zip(*M));adj=[cross(ts[i],ts[(i+1)%3]) for i in (1,2,0)]
            for weights in product([-1,1],repeat=3):
                y=[u*v for u,v in zip(ys,weights)];w=[dot(v,y) for v in adj];assert w[0]*w[2]==w[1]**2
                if w[2]==0:p,q=1,0
                else:
                    z=Q(w[1],w[2]);p,q=z.numerator,z.denominator
                n=value(R,p,q);assert n in s['remaining'],(r['id'],xx,n)
                marks.append([r['id'],xx,n])
        for p in [2,3,5,7,11,13,17,19,23,197,199,271,359]:
            obs=set()
            for x,y in product(range(-5,6),repeat=2):
                if gcd(x,y)!=1:continue
                n=value(R,x,y)
                if not n:continue
                G=gcd(*(value(v,x,y) for v in M))
                obs.add((val(n,p)[0],val(G,p)[0],unitclass(val(n,p)[1],p)))
            assert admissible(R,M,p,obs)==obs,(r['id'],p)
            count+=len(obs)
    out=dict(curve=rows[0]['coefficients'],classes=len(rows),test_symbols=count,exact_signed_representative_checks=len(marks),existing_inputs=sorted({s[1] for s in marks}),remaining_rhs=sum(len(s['remaining']) for s in saved))
    (root/'thue-checks.json').write_text(json.dumps(out,indent=2)+'\n')
    print(out)
if __name__=='__main__':main()
