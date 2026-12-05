"""Independently check a finite modular exponent sieve using matrix arithmetic."""
import json,sys
from pathlib import Path
from math import prod,isqrt
from hashlib import sha256
from stream_unit import stream_unit
from flint import fmpz
root=Path(__file__).resolve().parent

def matrix_product(A,B,p):
    a,b,c,d=A;e,f,g,h=B
    return ((a*e+b*g)%p,(a*f+b*h)%p,(c*e+d*g)%p,(c*f+d*h)%p)
def matrix_power(A,n,p):
    v=(1,0,0,1)
    for bit in bin(n)[2:]:
        v=matrix_product(v,v,p)
        if bit=='1':v=matrix_product(v,A,p)
    return v
def verify(cert,abc,ds,leg,seed,unit_modulus=None,period=None,unit_provider=None):
    D,E,F,a,b=leg;u,v=seed;h=2*a*b;g=a+b;k=b-a
    assert u*u-D*v*v==k*k
    if unit_provider is not None:
        assert a>0 and b>a and u>0 and v>=0
    elif unit_modulus is None:
        assert E*E-D*F*F==1 and u*u*2<=k*k*(E+1) and E>=3
    else:
        assert unit_modulus>1 and (E*E-D*F*F-1)%unit_modulus==0
        # Every two positive partial quotients at least double the denominator.
        assert period>=6 and u*u*2<k*k*(1<<min(2048,(period-2)//2))
    def form(p):
        assert p>1 and all(p%d for d in range(2,isqrt(p)+1))
        q=1
        while h%(p*q)==0:q*=p
        m=p*q
        if unit_modulus is not None:assert unit_modulus%m==0
        if unit_provider is None:er,fr=E,F
        else:
            assert m==p
            er,fr=unit_provider(p);assert (er*er-D*fr*fr)%p==1
        T=(er%m,(D*fr)%m,fr%m,er%m)
        return q,m,T
    def possible(U,p,q):
        if (U-g)%q:return False
        x=((U-g)//q)*pow(h//q,-1,p)%p
        for coeff,d in zip(abc,ds):
            z=(1+coeff*x)%p
            if z==0:continue
            if d%p==0:return False
            if p!=2 and pow(z*pow(d,-1,p)%p,(p-1)//2,p)!=1:return False
        return True
    B,C,ps=cert['initial'];assert B>0
    live=list(range(B))
    for p in ps:
        q,m,T=form(p);x,y=u%m,v%m;allowed=set()
        for n in range(1,20000):
            if possible(x,p,q):allowed.add(n-1)
            x,y=(T[0]*x+T[1]*y)%m,(T[2]*x+T[3]*y)%m
            if (x,y)==(u%m,v%m):break
        else:raise AssertionError('no closed initial orbit')
        assert B%n==0;live=[j for j in live if j%n in allowed]
    assert live==C
    for prime,tests,count,digest in cert['steps']:
        new=B*prime;expanded=[r+B*j for r in live for j in range(prime)]
        for p in tests:
            q,m,T=form(p);assert matrix_power(T,new,m)==(1,0,0,1)
            jump=matrix_power(T,B,m);bybase={};byindex={0:(1,0,0,1)}
            for j in range(1,prime):byindex[j]=matrix_product(byindex[j-1],jump,m)
            out=[]
            for n in expanded:
                j,r=divmod(n,B)
                if r not in bybase:
                    A=matrix_power(T,r,m);bybase[r]=((A[0]*u+A[1]*v)%m,(A[2]*u+A[3]*v)%m)
                sx,sy=bybase[r];A=byindex[j]
                if possible((A[0]*sx+A[1]*sy)%m,p,q):out.append(n)
            expanded=out
        live=sorted(expanded);assert len(live)==count and sha256(','.join(map(str,live)).encode()).hexdigest()==digest;B=new
    assert B==cert['final_modulus'] and live==cert['final_residues'] and (not live or B>cert['goal'])
    return B,live

if __name__=='__main__':
    t=100831;abc=[1,12*t+7,12*t*t+19*t+8];ds=[44814,3388991529,302494];x=403325;D=366011387626;a,b=abc[:2];h=2*a*b;g=a+b;k=b-a
    E,F,period=stream_unit(D,4*904940+100);u=h*x+g;v=isqrt((u*u-k*k)//D)
    rec=json.loads((root/'exponent-source-100831-1-positive.json').read_bytes())
    B,rs=verify(rec,abc,ds,(D,E,F,a,b),(u,v));assert rs==[0] and B>10**201
    out=dict(t=t,class_id=1,period=period,unit_bits=E.bit_length(),seed=[u,v],modulus=str(B),residues=rs,stages=len(rec['steps']),prime_checks=sum(len(s[1]) for s in rec['steps'])+len(rec['initial'][2]),known_input=x)
    (root/'exponent-replay-100831-1.json').write_text(json.dumps(out,separators=(',',':'))+'\n');print('VERIFIED',out,flush=True)
