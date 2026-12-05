"""Find all rational residual intersections in the Runge cases, including bad specializations."""
from pathlib import Path
from math import isqrt,prod
from fractions import Fraction as F
from itertools import product
from sympy import primerange
import json,sys
from symbolic_cubics import families,t
from runge_sections import parameters,root
def ev(poly,k,m=None):
    y=0
    for z in reversed(poly):y=y*k+z if m is None else (y*k+z)%m
    return y
def all_square(f,lo,hi):
    if hi<=lo:return []
    if hi-lo<5000:live=range(lo,hi)
    else:
        arr=bytearray(b'\x01')*hi
        arr[:lo]=bytes(lo)
        for p in primerange(3,210):
            sq={z*z%p for z in range(p)}
            for r in range(p):
                if ev(f,r,p) not in sq:arr[r::p]=bytes((hi-1-r)//p+1)
        live=[];i=arr.find(1)
        while i>=0:live.append(i);i=arr.find(1,i+1)
    out=[]
    for z in live:
        y=ev(f,z)
        if y>=0 and isqrt(y)**2==y:out.append(z)
    return out
def rational_roots(coeff):
    while coeff and coeff[-1]==0:coeff.pop()
    if len(coeff)<=1:return []
    if len(coeff)==2:return [F(-coeff[0],coeff[1])]
    c,b,a=coeff;d=b*b-4*a*c
    if d<0 or isqrt(d)**2!=d:return []
    return sorted({F(-b+e*isqrt(d),2*a) for e in (-1,1)})
def run(name):
    lo=2 if name=='sadowski' else 3
    records=json.loads((root/f'interpolation-{name}.json').read_bytes())
    runge=dict(json.loads((root/f'runge-{name}.json').read_bytes()))
    a,xs=families(name)
    out=[];new=set()
    for i,row in enumerate(records):
        f=row['discriminant'];exception=set(z for z in row['bad'] if z>=lo)
        if i not in runge:continue
        proof=runge[i];left=all_square(f,lo,proof['cut']);hits=[]
        assert len(row['residual'])==3
        for k in sorted(exception|set(left)):
            A=[int(q.subs(t,k)) if hasattr(q,'subs') else q for q in a]
            marks={int(q.subs(t,k)) if hasattr(q,'subs') else q for q in xs}
            rr=rational_roots([ev(v,k) for v in row['residual']]);valid=[]
            for x in rr:
                v=prod(1+b*x for b in A);assert v>=0 and isqrt(v.numerator)**2==v.numerator and isqrt(v.denominator)**2==v.denominator
                valid.append(str(x))
                if x.denominator==1 and x>0 and x not in marks:new.add((k,int(x)))
            if valid:hits.append([k,valid])
        out.append(dict(id=i,cut=proof['cut'],square_parameters=left,exceptional=sorted(exception),rational_roots=hits))
    result=dict(name=name,min_parameter=lo,cases=out,new_positive_integral_marks=sorted(new))
    (root/f'all-height-{name}.json').write_text(json.dumps(result,separators=(',',':'))+'\n')
    print(name,len(out),'with residual points',[(q['id'],q['rational_roots']) for q in out if q['rational_roots']],'new',sorted(new),flush=True)
if __name__=='__main__':run(sys.argv[1])
