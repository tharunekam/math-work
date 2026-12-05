"""Check original q+h derivatives and reconstruct the complete finite exception set."""
from collections import Counter
from functools import cache
from pathlib import Path
import json,runpy,sys
P=Path(__file__).resolve().parent
V=runpy.run_path(str(P.parent/'fixed-cores-finite/verify.py'))
C=runpy.run_path(str(P/'cases.py'))
@cache
def field(m,low):
    q=1<<m;mod=V['check_mod'](m,low)
    def mul(a,b):return V['mul'](a,b,mod)
    def tr(a):
        v=a
        for _ in range(1,m):v=mul(v,v)^a
        assert v in (0,1)
        return v
    eta=next(1<<i for i in range(m) if tr(1<<i))
    basis={}
    for i in range(m):
        pre=1<<i;v=mul(pre,pre)^pre
        while v:
            z=v.bit_length()
            if z not in basis:
                basis[z]=(v,pre);break
            a,b=basis[z];v^=a;pre^=b
    assert len(basis)==m-1
    def assolve(v):
        result=0
        while v:
            a,b=basis[v.bit_length()];v^=a;result^=b
        return result
    def tm(x,y):
        a,b=x%q,x//q;c,d=y%q,y//q
        bd=mul(b,d)
        return (mul(a,c)^mul(eta,bd))+q*(mul(a,d)^mul(b,c)^bd)
    def tp(x,e):
        v=1
        for bit in bin(e)[2:]:
            v=tm(v,v)
            if bit=='1':v=tm(v,x)
        return v
    def diff(x,e):return tp(x,e)^tp(x^1,e)
    return eta,tr,assolve,diff
def make():
    packed=[]
    for l in sum(((P/name).read_text().splitlines() for name in ('tags.txt','extra-tags.txt') if (P/name).exists()),[]):
        m,h,low,base,y,t1,t2,tries=l.split()
        m,h,low=map(int,(m,h,low));base,y,t1,t2=[int(i,16) for i in [base,y,t1,t2]]
        eta,tr,solve,D=field(m,low)
        assert tr(t1)==tr(t2)==1 and t1!=t2
        xs=[base,(1<<m)+solve(t1^eta),(1<<m)+solve(t2^eta)]
        packed.append((m,h,low,eta,y,xs))
    for l in sum(((P/name).read_text().splitlines() for name in ('missing.txt','extra-missing.txt') if (P/name).exists()),[]):
        m,h,low=map(int,l.split());q=1<<m
        assert m<=12
        eta,tr,solve,D=field(m,low);bins={}
        for x in range(0,q*q,2):
            y=D(x,q+h);arr=bins.setdefault(y,[]);arr.append(x)
            if len(arr)==3:
                packed.append((m,h,low,eta,y,arr));break
        else:raise AssertionError((m,h))
    (P/'witnesses.txt').write_text(''.join(' '.join(map(str,[m,h,low,eta,y,*xs]))+'\n' for m,h,low,eta,y,xs in sorted(packed)))
def verify(upper):
    registry={(m,h):tag for m,h,tag in C['cases'](upper)}
    need={key for key,tag in registry.items() if tag=='search'}
    got=set();named=[]
    for l in (P/'witnesses.txt').read_text().splitlines():
        m,h,low,eta,y,*xs=map(int,l.split());q=1<<m
        if h>upper:continue
        expected,tr,solve,D=field(m,low)
        assert expected==eta and (m,h) in need-got
        pts={z for x in xs for z in (x,x^1)}
        assert len(pts)==6 and all(0<=z<q*q and D(z,q+h)==y for z in pts)
        got.add((m,h))
    assert got==need,need-got
    for (m,h),tag in sorted(registry.items()):
        if tag not in ('nonunit','subfield Frobenius','antipodal cubic','q+11','search'):named.append(dict(m=m,h=h,d=(1<<m)+h,family=tag))
        if tag=='antipodal cubic':
            j=(h-1).bit_length()-1
            assert h==1+2**j and j%m!=0 and 2*(j%m)!=m
        if tag=='q+11':assert h==11 and m%2==1 and m>=5
    return dict(maximum_odd_offset=upper,minimum_half_degree=6,finite_cases=len(registry),class_counts=dict(Counter(registry.values())),six_input_witnesses=len(got),checked_input_values=6*len(got),named=named)
if __name__=='__main__':
    if '--build' in sys.argv:make()
    print(json.dumps(verify(int(sys.argv[1])),indent=2))
