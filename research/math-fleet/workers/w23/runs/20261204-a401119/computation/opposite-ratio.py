#!/usr/bin/env python3
"""Test actual circle/canonical derivatives for opposite-parity ratios, no point-count inference."""
import hashlib,json,math,pathlib,runpy
p=pathlib.Path(__file__).with_name('slope-nine-small.py');raw=p.read_bytes()
assert hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()=='20e99a94dbad64808dc076fbc1b8bb093b37e422'
mod=runpy.run_path(str(p));base,tower,tr,AS,power=[mod[k] for k in ['base','tower','tr','AS','power']]
def dick(h,n,mul):
    def pair(k):
        if not k:return 0,h
        a,b=pair(k//2);mid=mul(a,b)^h
        return (mid,mul(b,b)) if k%2 else (mul(a,a),mid)
    return pair(n)[0]
def ex(a,b):
    m=8;q=1<<m;M=q+1;D=a+b
    assert (a+b)%2==1 and math.gcd(a,b)==math.gcd(a*b,M)==1
    f,K=base(m);inv=lambda h:power(h,q-2,K)
    ev=a if a%2==0 else b;oe=b if a%2==0 else a;two=ev&-ev
    e=two+1;g=math.gcd(e,q-1);assert g>1
    p=D>=2 and all(D%t for t in range(2,math.isqrt(D)+1))
    slope=a*pow(b,-1,M)%M;d=(-1+(q-1)*((slope-1)*pow(2,-1,M)%M))%((q-1)*M)
    assert 0<d and (d+1)%(q-1)==(d+slope)%M==0 and math.gcd(d,q*q-1)==1
    prior={}
    for h in range(1,q):
        if tr(inv(h),m,K)!=1:continue
        H=dick(h,b,K);Y=K(dick(h,a,K),H)
        if not Y or tr(inv(Y),m,K):continue
        assert tr(inv(H),m,K)==1 and K(H,dick(H,slope,K))==Y
        if Y not in prior:prior[Y]=(h,H);continue
        h0,H0=prior[Y];assert h0!=h and H0!=H
        eta=inv(K(H0,H0));assert tr(eta,m,K)==1
        L=tower(m,K,eta)
        sol=AS(eta^inv(K(H,H)),m,K);assert sol is not None
        zz=AS(inv(Y),m,K);assert zz is not None
        X=q;V=q^sol;pts=[X,X^1,V,V^1,zz,zz^1]
        vals=[power(x,d,L)^power(x^1,d,L) for x in pts];assert len(set(pts))==6 and vals==[Y]*6
        return dict(a=a,b=b,D=D,ramification=e,tangent_gcd=g,prime_nonmonomial=p and not(oe==1 and ev==two),
                    slope=slope,d=d,binary_modulus=f,quadratic_tower_constant=eta,h=[h0,h],
                    transformed_h=[H0,H],output=Y,six_inputs=pts,all_derivatives=vals)
    raise AssertionError((a,b,'no observed collision in the small illustrative field'))
if __name__=='__main__':
    pairs=[(2,1),(4,1),(6,1),(10,1),(12,1),(14,1),(20,1),(22,1),(6,5),(8,3),(10,7),(12,5)]
    print(json.dumps({'m':8,'q':256,'proof_status':'illustrative arithmetic, not kernel verification',
                      'rows':[ex(a,b) for a,b in pairs]},indent=2))
