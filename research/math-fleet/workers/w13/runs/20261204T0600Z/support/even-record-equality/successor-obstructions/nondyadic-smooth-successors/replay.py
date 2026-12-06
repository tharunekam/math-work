from math import isqrt, gcd
import json
M=17*360360
q=85765681
p=3063059
a=(q-1)//2
v=3
u=a//2**v
minus=[5,13,41,29,37,89,53,61,137,337,397,281,157,181,197,409,661,1009,521,617,1021,1093,6733,421,937,953,2861,3529]
plus=[97,769,401,113,2593,3169,3121,8161,17137,3697,18481,14561,24337,47521,7057,107713,118801,21169,101921,48049,199921,30577,77617,196561,39313,159937,27457,4798081]
def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))
def tau(n):
    return sum(1+(d*d!=n) for d in range(1,isqrt(n)+1) if n%d==0)
assert prime(p) and prime(q) and p<q
assert q% (2*M)==1 and (2*p+2)%M==0
assert a==2**v*u and u%2==1
assert (2*pow(q,a,M)*p+2*q)%M==0
for sign,ps in [(-1,minus),(1,plus)]:
    assert len(ps)==len(set(ps))==28
    assert all(prime(l) and pow(q,a,l)==(-sign)%l for l in ps)
T=2*q+2
A=2*p
lower=2**len(minus)
assert A<2*q and lower>T+A
# Independent finite check of a discrete sufficient growth threshold, not a prime search.
checks=0
for b in range(1,21):
    for B in range(1,21):
        for h in range(1,31):
            if h*h>=b*B+3:
                for Q in [2,2**b]:
                    P=Q**B
                    assert 2**(h*h)>2*Q+2+2*P
                    checks+=1
print(json.dumps(dict(M=M,q=q,p=p,a=a,v=v,u=u,tau_u=tau(u),T=T,A=A,lower=lower,minus=minus,plus=plus,threshold_checks=checks),sort_keys=True))
