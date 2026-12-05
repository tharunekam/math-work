"""All-power checks on the 60 marks in the separate 12-model published table."""
from pathlib import Path
import json,sys,hashlib
from fractions import Fraction as F
from math import gcd,isqrt,prod
from sympy import factorint,primerange
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here/'../chebyshev-catalog'))
import period
from all import try_m
p=here/'../published/table.json'
old={(tuple(v['abc']),v['anchor']):v for v in json.loads((here/'../chebyshev-catalog/results.json').read_text())['rows']}
res=[]
for rr in json.loads(p.read_text()):
    a,b,c=rr['abc'];known=set(x for x,y in rr['marks'])
    for x,y in rr['marks']:
        assert y*y==prod(1+k*x for k in (a,b,c))
        z=F(4*(c*x+1),b*x+1)-2; D=z.denominator;rec=dict(abc=[a,b,c],x=x,z=str(z))
        if (r:=old.get(((a,b,c),x))):
            assert r['result'] in ['complete_period','complete_denominator']
            rec.update(bound='previous catalog certificate',original_result=r);res.append(rec);continue
        if D>1:
            m=1;h,k=F(2),z
            while 4*(b-a)%D**(2*m)==0:
                assert not try_m(a,b,c,x,m,k,known)
                m+=1;h,k=k,z*k-h
            rec.update(bound='finite denominator',greatest_m=m-1);res.append(rec);continue
        if a==1 and c==1+b*(x+1) and isqrt(x)**2!=x:
            rec.update(bound='universal mark nonsquare',floor_root=isqrt(x));res.append(rec);continue
        mask=None;steps=[];z=int(z);L=720720
        for mult in [1,12,17,19,23]:
            oldL=L;L=L*mult;period.bound=L
            if mask is not None:mask=[l+j*oldL for l in mask for j in range(mult)]
            for pp,k in [(int(j),1) for j in factorint(4*a*b)]+[(2,4),(3,2),(5,2),(7,2),(11,2)]+[(int(j),1) for j in primerange(5,3000)]+[(2,8),(3,5),(5,4),(7,4)]:
                cyc,d,ok=period.constraint(a,b,c,z,pp,k)
                if len(ok)==d:continue
                if mask is None:mask=list(range(L))
                nxt=[h for h in mask if h%d in ok]
                if len(nxt)<len(mask):steps.append(dict(L=L,p=pp,k=k,cycle=cyc,projected=d,remaining=len(nxt)));mask=nxt
                if not mask:break
            if not mask:break
            if len(mask)>10000:break
        rec.update(bound='local residue covers' if mask==[] else 'unresolved',steps=steps)
        res.append(rec)
print(json.dumps(dict(table_sha256=hashlib.sha256(p.read_bytes()).hexdigest(),rows=res),indent=2))
