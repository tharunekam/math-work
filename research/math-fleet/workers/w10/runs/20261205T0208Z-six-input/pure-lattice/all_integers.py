"""Refine every rational-polynomial tail using exact coefficient signs after translation."""
import json,gzip,sys
from pathlib import Path
from math import gcd,isqrt,lcm
from fractions import Fraction as Q
from sympy import Poly,Symbol,QQ
here=Path(__file__).resolve().parent;t=Symbol('t')
def horner(a,t):
    n=0
    for x in a:n=n*t+x
    return n
def run():
    rows=json.load(gzip.open(here/'functions.json.gz')); out=[]
    for r in rows:
        if r['bound'] is None:continue
        num,den=r['numerator'],r['denominator']
        N,D=Poly.from_list(num,t,domain=QQ),Poly.from_list(den,t,domain=QQ)
        q,rem=N.div(D)
        H=lcm(*(v.q for v in q.all_coeffs()))
        tests=[rem if rem.LC()>0 else -rem,D-H*rem,D+H*rem]
        def pass_at(s):
            return all(p.eval(s)>0 and min(p.shift(s).all_coeffs())>=0 for p in tests)
        l=0;h=1
        while not pass_at(h):h*=2
        while h-l>1:
            mid=(h+l)//2
            if pass_at(mid):h=mid
            else:l=mid
        out.append(dict(id=r['representatives'][0],cutoff=h,grid=H))
    (here/'sharp-bounds.json').write_text(json.dumps(out,separators=(',',':')))
    print('max',max(r['cutoff'] for r in out),'total',sum(r['cutoff'] for r in out),sorted(out,key=lambda r:r['cutoff'],reverse=True)[:8],flush=True)
if __name__=='__main__':run()
