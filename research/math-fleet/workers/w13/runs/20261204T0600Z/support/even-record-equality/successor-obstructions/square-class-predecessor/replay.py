import json, math
from functools import lru_cache
M0=22544121600; A=147200; K=160; Q=23; J=183; P0=10900159
extras=[83003,83009,83023,83047]
cert={1328981:([[2,2],[5,1],[66449,1]],2),47843317:([[2,2],[3,2],[1328981,1]],2),765493073:([[2,4],[47843317,1]],3),198043:([[2,1],[3,1],[13,1],[2539,1]],2),3168689:([[2,4],[198043,1]],3),120410183:([[2,1],[19,1],[3168689,1]],5),740814059:([[2,1],[8273,1],[44773,1]],2),254513057779:([[2,1],[3,2],[7,1],[31,1],[3821,1],[17053,1]],2),327812818419353:([[2,3],[7,1],[23,1],[254513057779,1]],5),134304597402943304428345281065630910407359:([[2,1],[3,1],[765493073,1],[120410183,1],[740814059,1],[327812818419353,1]],3)}
@lru_cache(None)
def prime(n):
    if n<100000:return n>1 and all(n%d for d in range(2,math.isqrt(n)+1))
    fs,a=cert[n]
    return math.prod(q**e for q,e in fs)==n-1 and all(prime(q) for q,e in fs) and pow(a,n-1,n)==1 and all(math.gcd(pow(a,(n-1)//q,n)-1,n)==1 for q,e in fs)
base={2:8,3:2,5:2,7:1,11:1,13:1,17:1,23:1}; fac=base|{q:1 for q in extras}
M=math.prod(q**e for q,e in fac.items()); assert math.prod(q**e for q,e in base.items())==M0
assert all(prime(q) for q in fac)
p0=sum((a*(M//m)*pow(M//m,-1,m)) for a,m in [(P0,M0)]+[(pow(80,-1,q),q) for q in extras])%M
N=(A*p0*p0+K)%M; assert N%360360==0 and N%17==14 and N%64==32 and math.gcd(p0,M)==1
D=math.gcd(N-J,M); assert D==69*math.prod(extras)
@lru_cache(None)
def tau(d):
    v=1
    for q in fac:
        e=0
        while d%q==0:d//=q;e+=1
        v*=e+1
    assert d==1
    return v
cut=2*tau(M); acut=6*tau(M); assert min(extras)>cut
fails=[]; ties=[]
for j in range(1,cut+1):
    v=2*tau(math.gcd(N-j,M))
    if v>j+2:fails.append(j)
    if v==j+2:ties.append(j)
assert not fails and all(j<=K for j in ties)
p=134304597402943304428345281065630910407359
assert prime(p) and p%M==p0 and p>acut and (80*p-1)>D*D
r=A*p*p; n=r+K; assert n%M==N and (n-J)%D==0 and n-J==Q*(80*p-1)*(80*p+1)
assert math.gcd(80*p-1,80*p+1)==1 and math.gcd(A,p)==1
assert A==Q*80**2 and (8+1)*(2+1)*2*3==K+2
assert A and M%A==0 and 4*tau(D)>J+2
out={'M':str(M),'p0':str(p0),'N':str(N),'D':str(D),'seed':str(p),'seed_cert_nodes':len(cert),'fixed_checks':cut,'adaptive_automatic_threshold':acut,'ties':ties,'fixed_failures':fails,'paired_at_183':2*tau(D),'actual_at_183':4*tau(D),'budget':J+2,'D_squared':str(D*D),'seed_s_minus_one':str(80*p-1)}
print(json.dumps(out,separators=(',',':')))
