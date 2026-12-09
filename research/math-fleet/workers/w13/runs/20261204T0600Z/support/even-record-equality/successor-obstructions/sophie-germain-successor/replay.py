import math,json
from itertools import product
M=14249952072804127680
p0=10671263697533255041
N=11600312724381981600
p=281420353080811680961
D=2465390915
fac=[(2,6),(3,2),(5,1),(7,1),(11,1),(13,1),(17,1),(19,4),(83,1),(26881,1)]
def trial(q):
    return q>=2 and all(q%d for d in range(2,math.isqrt(q)+1))
def tau(x):
    ans=1
    for q,_ in fac:
        e=0
        while x%q==0:x//=q;e+=1
        ans*=e+1
    assert x==1
    return ans
assert math.prod(q**e for q,e in fac)==M and all(trial(q) for q,_ in fac)
assert math.gcd(p0,M)==1 and p==p0+19*M
assert (4*83*(19*p0)**4+148)%M==N
assert N%360360==0 and N%17==14 and N%64==32
assert math.gcd(N-65,M)==D and tau(D)==32
assert (4*83*(19*p0)**4+148-65)%D==0
U=2*(19*p)**2-2*19*p+1; V=2*(19*p)**2+2*19*p+1
assert math.gcd(83*U,V)==1 and 83*U%145022995==0 and V%17==0
assert min(U,V)>D**2
assert 83*U*V==4*83*(19*p)**4+83
# Full p-1 certificates for p and its one large factor.
cert=[]
for m,fs in [(3871629001,[(2,3),(3,2),(5,3),(277,1),(1553,1)]),(p,[(2,6),(3,1),(5,1),(7,1),(19,4),(83,1),(3871629001,1)])]:
    assert math.prod(q**e for q,e in fs)==m-1
    assert all(trial(q) or q in [int(c['m']) for c in cert] for q,e in fs)
    a=next(a for a in range(2,100) if pow(a,m-1,m)==1 and all(math.gcd(pow(a,(m-1)//q,m)-1,m)==1 for q,e in fs))
    cert.append(dict(m=str(m),a=a,factors=fs))
T=tau(M); failures=[]; ties=[]; hist={}
for h in range(1,2*T+1):
    d=math.gcd(N-h,M);v=2*tau(d)
    if v>h+2:failures.append(h)
    if v==h+2:ties.append(h)
    hist[str(v)]=hist.get(str(v),0)+1
assert not failures and all(h<148 for h in ties)
assert p>10*T and p>148
# Externally verify the split uniformly via polynomial evaluation at p0.
u=19*p0;A=2*u*u-2*u+1;B=2*u*u+2*u+1
assert (83*A)%145022995==0 and B%17==0 and B%83!=0
print(json.dumps(dict(M=str(M),p0=str(p0),N=str(N),p=str(p),D=str(D),tau_M=T,tau_D=tau(D),paired_cases=2*T,failures=failures,ties=ties,adaptive_tail_bound=10*T,shift=65,budget=67,actual_lower=128,cert=cert,hist=hist),sort_keys=True,separators=(',',':')))
