"""Verify original midpoint derivatives, the prime descent point, and finite coverage."""
from itertools import combinations
from math import comb
from pathlib import Path
import json
import runpy
from resultant import calc, reduced
from wide_inputs import prime
P=Path(__file__).resolve().parent
A=P.parent/'seven-minus-q'/'verify.py'
if not A.exists():A=P.parent/'seven-q-minus-one'/'verify.py'
arithmetic=runpy.run_path(str(A))['arithmetic']

def verify():
    direct={}
    coeffs=reduced(calc())
    assert max(i for i,a,b in coeffs)==36
    assert (P/'coefficients.inc').read_text()==',\n'.join('{%d,%d,%d}'%t for t in coeffs)+'\n'
    for filename in ['witnesses.txt','wide-witnesses.txt']:
        for line in (P/filename).read_text().splitlines():
            mm,ll,rr,trial,*values=line.split()
            m,low,r=int(mm),int(ll),int(rr,16);q=1<<m
            assert m not in direct and 0<=r<q and len(values)==12
            k=(m+1)//2;j=k+1;s=1<<j
            mul,power=arithmetic(m,low)
            def frob(x,h):
                for _ in range(h):x=mul(x,x)
                return x
            A=mul(r,r)^r^1
            R=frob(r,k)
            Ap=mul(R,R)^R^1
            cs=set();Cs=set();xs=[]
            for h in range(0,12,4):
                c,b,a,t=[int(x,16) for x in values[h:h+4]]
                assert 1<c<q and 0<=b<q and 0<=a<q and t==c^1 and c not in cs
                C=frob(c,k);B=frob(b,k)
                assert C not in Cs
                cs.add(c);Cs.add(C)
                v=frob(C^1,1);w=frob(c^1,2)
                assert mul(c,mul(b,b)^b)==v
                assert mul(C,mul(B,B)^B)==w
                assert mul(c,mul(mul(v,v),A)^mul(mul(C,C),mul(B,B)^b))==v
                assert mul(C,mul(mul(w,w),Ap)^mul(frob(c,2),frob(b,2)^B))==w
                assert mul(c,b)==mul(a,a)^mul(a,t)^mul(t,t)
                xs.append(a+q*t)
            direct[m]=low,r+q,xs
    for l in (P/'small.txt').read_text().splitlines():
        m,low,y,*xs=map(int,l.split());assert m not in direct
        direct[m]=low,y,xs
    verified_inputs=0
    for m,(low,y,xs) in sorted(direct.items()):
        q=1<<m;s=1<<((m+3)//2);d=q*q-1+s-q-1
        points={v for x in xs for v in [x,x^1]}
        assert len(points)==6 and all(0<=v<q*q for v in points)
        _,power=arithmetic(m,low)
        assert all(power(x,d)^power(x^1,d)==y for x in points)
        verified_inputs+=len(points)
    assert {41,9,15,25}<=direct.keys()
    assert set(range(7,92,2))|{p for p in range(93,231) if prime(p)}==direct.keys()
    finite={str(m):next(h for h in sorted(direct) if m%h==0) for m in range(7,231,2)}
    betti=comb(11,9)*20**12
    assert (1<<231)>betti**4
    print(json.dumps(dict(direct_half_degrees=len(direct),original_input_checks=verified_inputs,prime_descent=41,eliminant_degree=36,betti_bound=betti,eventual_from=231,finite_divisor_certificates=finite),indent=2))
if __name__=='__main__':verify()
