"""Bound an original Sadowski squareclass from two exact complete norm-orbit lists."""
from itertools import combinations
from math import prod,isqrt
from pathlib import Path
from hashlib import sha256
import json,sys
from sympy import factorint
from flint import fmpz
from stream_unit import stream_unit
from long_pell import long_records
from wide_gap import paircheck
from fast_project import fast_records
from pell_fibers import records
from w10_follow import root_count
from special_fiber_rank import gp
root=Path(__file__).resolve().parent
def run(t,j):
    A=[1,12*t+7,12*t*t+19*t+8];st=next(r for r in json.loads((root/'integral-classes.json').read_bytes()) if r['t']==t);ds=st['classes'][j]['squarefree']
    R=[A[0]*A[1],A[0]*A[2],A[1]*A[2]];B=sum(R);C=sum(a*b for a,b in combinations(R,2));dd=9**6*prod((a-b)**2 for a,b in combinations(R,2));shortA=81*C-27*B*B;log=lambda z:3*len(str(z));c1=11*(isqrt(dd)+1)*(8+log(dd))**4;c2=10**4*max(16*shortA**2,256*dd);HH=5*10**64*c1*log(c1)*(c1+log(c2));exponent_bound=10**max(201,len(str(HH))+1)
    options=[];catalog=root/f'fiber-regulator-{t}.json'
    cached={row[1]:row[0] for row in json.loads(catalog.read_bytes())['legs'][j]} if catalog.exists() else {}
    for l,m in combinations(range(3),2):
        D=int(prod(p for p,e in factorint(A[l]*A[m]*ds[3-l-m]).items() if e%2));hint=root/f'regulator-D-{D}.json'
        est=cached.get(D)
        if est is None and hint.is_file() and hint.stat().st_size:est=json.loads(hint.read_bytes())[1]
        if est is None:continue
        k=A[m]-A[l];fac=factorint(k);ns=prod(1+sum(root_count(D,p,2*i) for i in range(1,e+1)) for p,e in fac.items())
        options.append((est*ns,est,D,l,m,ns))
    options.sort();legs=[];summary=[]
    for cost,est,D,l,m,ns in options[:2]:
        assert cost<700000000 and est<8000000
        a,b=A[l],A[m];k=b-a;E,F,period=stream_unit(D,4*est+100)
        bd=int(((fmpz(k)**2*(fmpz(E)+1))//2).isqrt());seeds={(k,0)}
        print('UNIT',t,j,D,E.bit_length(),period,ns,flush=True)
        for u,v in long_records(D,k,factorint(k),bd):seeds.update([(u,v),(u,-v)])
        print('SEEDS',t,j,D,len(seeds),flush=True)
        legs.append(dict(D=D,E=E,F=F,k=k,h=2*a*b,g=a+b,seeds=sorted(seeds)))
        summary.append(dict(D=D,estimate=est,pair=[l,m],period=period,bits=E.bit_length(),seeds=len(seeds),unit_sha256=sha256(fmpz(E).str().encode()).hexdigest()))
    assert len(legs)==2
    gap=paircheck(*legs,exponent_bound=exponent_bound);finite_exponent=max(285,len(gap['max_q'])+5);assert 8000*int(gap['max_q'])<10**finite_exponent
    _,_,D,l,m,ns=options[0];a,b=A[l],A[m];k=b-a;bound=10**finite_exponent;fs=factorint(k);end=2*a*b*bound+a+b
    def finite(solver):
        seen=set();num=0
        for u,v in solver(D,k,fs,end):
            num+=1;x,rem=divmod(u-a-b,2*a*b)
            if rem or x<=0:continue
            factors=[1+x*q for q in A]
            if not all(z%d==0 and isqrt(z//d)**2==z//d for z,d in zip(factors,ds)):continue
            y=isqrt(prod(factors));assert y*y==prod(factors);seen.add((x,y))
        return sorted(seen),num
    first=finite(fast_records);assert first==finite(records)
    z=dict(t=t,abc=A,squarefree=ds,class_id=j,height_start=HH,legs=summary,gap=gap,finite_exponent=finite_exponent,exponent_bound=exponent_bound,marks=first[0],norms=first[1])
    (root/f'paired-source-{t}-{j}.json').write_text(json.dumps(z,separators=(',',':'))+'\n');print('GLOBAL',t,j,ds,first,gap['pairs'],flush=True)
if __name__=='__main__':run(*map(int,sys.argv[1:]))
