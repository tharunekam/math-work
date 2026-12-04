#!/usr/bin/env python3
"""Independent small-field examples for the symbolic odd-slope twist criterion."""
import hashlib,json,math,pathlib,runpy
p=pathlib.Path(__file__).with_name('slope-nine-small.py');raw=p.read_bytes()
assert hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()=='20e99a94dbad64808dc076fbc1b8bb093b37e422'
mod=runpy.run_path(str(p));base,tower,tr,AS,power=[mod[k] for k in ['base','tower','tr','AS','power']]
def dick(h,n,mul):
    x,y=0,h
    for _ in range(n):x,y=y,mul(h,y)^x
    return x
def dick_fast(h,n,mul):
    def pair(k):
        if not k:return 0,h
        a,b=pair(k//2);mid=mul(a,b)^h
        return (mid,mul(b,b)) if k%2 else (mul(a,a),mid)
    return pair(n)[0]
def derivative_poly(x):
    return sum(1<<(i-1) for i in range(1,x.bit_length(),2) if x>>i&1)
def dick_p(n):
    x,y=0,2
    for _ in range(n):x,y=y,(y<<1)^x
    return x
def field(e):
    r=1<<e;q=r*r;m=2*e
    f,F=base(e);eta=next(x for x in range(1,r) if tr(x,e,F));K=tower(e,F,eta)
    # Recurrence on x=1..q, with no extension-wide table and no search in L.
    exp=lambda x,k:power(x,k,K);inv=lambda x:exp(x,q-2)
    return r,q,f,eta,F,K,exp,inv
def sample(a,b,data):
    e=7;m=14;r,q,f,eta,F,K,exp,inv=data
    M=q+1;D=(a+b)//2;E=(a-b)//2;N=D if D%2 else E
    assert a>b>0 and (a&b&1) and math.gcd(a,b)==1 and N>=5 and 2*N>D
    assert math.gcd(a*b,M)==1
    poly=dick_p(D)^dick_p(E);de=derivative_poly(poly)
    assert poly.bit_length()==D+1 and de.bit_length()==N and mod['gcdp'](poly,de)==1
    slope=a*pow(b,-1,M)%M
    d=(-1+(q-1)*((slope-1)*pow(2,-1,M)%M))%((q-1)*M)
    assert (d+1)%(q-1)==(d+slope)%M==0 and math.gcd(d,q*q-1)==1
    for h in range(r,q):
        if tr(inv(h),m,K)!=1:continue
        P=dick(h,D,K)^dick(h,E,K)
        if not (0<P<r):continue
        hk=dick(h,b,K);hp=exp(hk,r)
        assert hp!=hk and tr(inv(hk),m,K)==1
        out=K(P,P);assert out==K(hk,dick_fast(hk,slope,K))
        eta2=inv(K(hk,hk));L=tower(m,K,eta2);X=q;XP=power(X,r,L);z=AS(inv(out),m,K)
        assert tr(eta2,m,K)==1 and z is not None
        pts=[X,X^1,XP,XP^1,z,z^1];vs=[power(x,d,L)^power(x^1,d,L) for x in pts]
        assert len(set(pts))==6 and vs==[out]*6
        return dict(a=a,b=b,D=D,N=N,s=slope,d=d,field=[f,eta,eta2],h=h,P=P,
                    actual_circle_coordinate=hk,output=out,six_inputs=pts,full_derivatives=vs)
    raise AssertionError((a,b,'no small-field witness; the asymptotic theorem need not force one yet'))
if __name__=='__main__':
    data=field(7);pairs=[(9,1),(11,1),(13,1),(17,1),(23,1),(11,3),(13,3),(19,7),(17,9),(23,11)]
    print(json.dumps({'m':14,'r':128,'q':16384,'claim':'finite illustrative witnesses, not proof of uniform bound',
                      'rows':[sample(a,b,data) for a,b in pairs]},indent=2))
