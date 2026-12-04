"""All positive centered five-term product directions and scales to a certified cap."""
from hashlib import sha256
from math import gcd,isqrt
import json

def floor_root(v,k):
    l,h=0,1<<(1+(v.bit_length()+k-1)//k)
    while h-l>1:
        m=(l+h)//2
        if m**k<=v:l=m
        else:h=m
    return l

def convergents(p,q):
    a,b,c,d=0,1,1,0
    while q:
        j,r=divmod(p,q);a,b=b,j*b+a;c,d=d,j*d+c
        yield b,d
        p,q=q,r

def F(n):return n*(n*n-1)*(n*n-4)
def solve(a,b):
    cap=10**13;D=1<<192;A=floor_root(b*D**5//a,5)
    assert a*A**5<=b*D**5<a*(A+1)**5 and cap**2<D
    visits=dirs=0;hits=[];digest=sha256()
    cs=list(convergents(A,D));assert cs[-1][1]>cap
    for (h,k),(h1,k1) in zip(cs,cs[1:]):
        if k>cap:break
        assert abs(h*k1-k*h1)==1 and abs(A*k-h*D)*k1<=D
        inv=pow(h,-1,k)if k>1 else 0
        for m in range(-6,7):
            for q in range(k+(-m*inv)%k,min(cap,k1-1)+1,k):
                visits+=1;p,left=divmod(h*q+m,k);assert not left
                if p<=q or gcd(p,q)>1 or abs(A*q-p*D)*q>5*D:continue
                dirs+=1;digest.update(f'{p}/{q}\n'.encode())
                aa,bb,cc=a*p**5-b*q**5,-5*(a*p**3-b*q**3),4*(a*p-b*q)
                assert aa!=0
                disc=bb**2-4*aa*cc
                if disc<0:continue
                z=isqrt(disc)
                if z*z!=disc:continue
                for s in set([z,-z]):
                    g2,r=divmod(-bb+s,2*aa)
                    if r or g2<1:continue
                    g=isqrt(g2)
                    if g*g==g2 and 3<=g*q<=cap:
                        assert a*F(g*p)==b*F(g*q)
                        hits.append([g*q,g*p])
    return {"ratio":[b,a],"center_cap":str(cap),"tested_determinant_pairs":visits,"primitive_directions":dirs,
            "directions_sha256":digest.hexdigest(),"center_pairs":sorted(hits),
            "binomial_indices":sorted([[x+2,y+2]for x,y in hits])}
print(json.dumps([solve(3,4),solve(1,3)],indent=2))
