from math import gcd, isqrt, lcm
import json

def tau(n):
    t=1; p=2
    while p*p<=n:
        e=0
        while n%p==0: n//=p; e+=1
        t*=e+1; p+=1 if p==2 else 2
    return t*(2 if n>1 else 1)

def divisors(n):
    return {d for d in range(1,n+1) if n%d==0}

single=double=packed=quartic=overlap=0
for E in range(1,41):
    ds=divisors(E)
    for U in range(2,26):
        if E%U==0: continue
        assert tau(E*U)>=2*tau(E)
        single+=1
        for V in range(2,26):
            if gcd(U,V)!=1 or E%V==0: continue
            vals={a*d for a in (1,U,V,U*V) for d in ds}
            assert len(vals)==4*len(ds) and all(E*U*V%x==0 for x in vals)
            assert tau(E*U*V)>=4*tau(E)
            double+=1; packed+=len(vals)
for u in range(1,25):
    for v in range(1,24,2):
        if gcd(u,v)!=1: continue
        U=u*u+(u-v)**2; V=u*u+(u+v)**2
        assert gcd(U,V)==1 and U%2==V%2==1 and U*V==4*u**4+v**4
        for E in range(1,32,2):
            if E%U==0 or E%V==0: continue
            assert tau(4*E*U*V)>=12*tau(E)
            quartic+=1
            if gcd(E,U*V)>1: overlap+=1
L=6126120; phi=1105920; P=L*41**2; H=72*lcm(L,phi,41**2,1640)
b0=1807; p0=59614921; e0=24285327350669; k0=1748543569248184
assert gcd(p0,P)==1 and all(p0%d for d in range(2,isqrt(p0)+1))
assert H==2277754539540480 and P==10298007720
for h in range(6):
    b=b0+H*h; num=164*b**4+4
    assert num%72==0
    e=num//72; k=164*b**4+20
    assert e>0 and 18*(4*e+1)==k+2 and (e-e0)%lcm(phi,1640)==0
    assert (41*256*pow(p0,4*e,L)+k)%L==0
    u=2*pow(p0,e,1681)%1681; v=b%1681
    assert (u*u+(u-v)**2)%1681==779 and (u*u+(u+v)**2)%1681==1250
    assert b%2==1 and 36>22
assert 164*b0**4+20==k0 and (164*b0**4+4)//72==e0
assert tau(6*4)==2*tau(6) and tau(2*2*3)<4*tau(2) and tau(2*2)<4*tau(1)
print(json.dumps(dict(single=single,double=double,packed=packed,quartic=quartic,overlap=overlap,period_cases=6,prime_seed=p0,modulus=P,period=H,seed_exponent=e0,seed_gap=k0),sort_keys=True,separators=(',',':')))
