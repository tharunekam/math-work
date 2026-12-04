"""Evaluate the m=10 mixed-circle construction. No derivative-fiber search."""
from pathlib import Path
import json, math
from replay20 import Q, M, mul, pwr

def inv(a):
    assert a
    return pwr(a, M-1)

def trace(a):
    b=s=0
    b=a
    for _ in range(10):
        s ^= b
        b = mul(b,b)
    assert b==a and s in (0,1)
    return s

def artin_schreier_solve(t):
    # The linear transformation in exactly the twenty coordinate vectors;
    # do not scan the field for a root or a derivative collision.
    columns={}
    for j in range(20):
        x=1<<j;v=mul(x,x)^x
        while v:
            j=v.bit_length()-1
            if j not in columns:
                columns[j]=(v,x);break
            w,a=columns[j];v^=w;x^=a
    y=0
    while t:
        w,a=columns[t.bit_length()-1];t^=w;y^=a
    return y

def discrete_logs(xs):
    # BSGS certifies only six already fixed words, against the pinned generator 2.
    n=1024
    baby={};a=1
    for j in range(n):
        baby[a]=j;a=mul(a,2)
    g=inv(a);out=[]
    for x in xs:
        a=x
        for i in range(n):
            if a in baby:
                e=(i*n+baby[a])%M;assert pwr(2,e)==x;out.append(e);break
            a=mul(a,g)
        else: raise AssertionError(x)
    return out

def main():
    d0,d=25559,587201;m=10;H=574
    assert (d0<<6)%M==d and d+1==(2**m-1)*H
    A,B=math.gcd(H,1025),math.gcd(H+1,1025)
    assert (A,B)==(41,25)
    v,z=(pwr(2,M//e) for e in (A,B))
    r=mul(v,inv(pwr(v^1,2))); assert trace(r)==1
    # The mixed-circle trace-selector proof guarantees one of these 12 values.
    j=next(j for j in range(1,1+B//2) if trace(mul(r,pwr(z,j)^inv(pwr(z,j))))==1)
    u=pwr(z,j);e=mul(u,u)
    t=r^mul(e^inv(e),mul(r,r))
    assert pwr(t,1024)==t and trace(t)==0 and t
    x=mul(mul(e,v)^1,inv(pwr(v^1,2)))
    y=artin_schreier_solve(t); fx=pwr(x,1024)
    assert mul(y,y)^y==t and pwr(y,1024)==y
    pairs=sorted({a & ~1 for a in (x,fx,y)})
    xs=[w for a in pairs for w in (a,a^1)];assert len(set(xs))==6
    def deriv(x,d):return pwr(x,d)^pwr(x^1,d)
    b=inv(t);b0=pwr(b,2**14) # inverse of the sixth Frobenius shift in degree 20
    assert pwr(b0,64)==b
    assert all(deriv(x,d)==b and deriv(x,d0)==b0 for x in xs)
    logs=discrete_logs(xs);pt=[(x,logs[2*i],logs[2*i+1]) for i,x in enumerate(pairs)]
    print(json.dumps(dict(field_polynomial='X^20+X^3+1',method='deterministic mixed-circle extraction; one 20-column Artin-Schreier solve; no derivative search',source='mixed_six_of_selected + mixed_gcd_six (audit_prs, packet 135)',v=v,z=z,j=j,u=u,e=e,r=r,t=t,x=x,fx=fx,y=y,inputs=xs,log_pairs=pt,exponent=d0,output=b0,shift=6,shifted_exponent=d,shifted_output=b,checked_derivatives=12),indent=2))

if __name__=='__main__':main()
