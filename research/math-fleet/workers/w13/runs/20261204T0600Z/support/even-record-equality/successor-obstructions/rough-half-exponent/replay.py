import json, math, sys
Q=1361363; A=(Q-1)//2; E=A-1; LIMIT=2_000_000

def prime(n):
    return n>=2 and all(n%d for d in range(2,math.isqrt(n)+1))

assert prime(Q) and prime(A) and E==8*5*7*11*13*17
flags=bytearray(b'\1')*LIMIT;flags[:2]=b'\0\0'
for d in range(2,math.isqrt(LIMIT-1)+1):
    if flags[d]:flags[d*d:LIMIT:d]=b'\0'*((LIMIT-1-d*d)//d+1)
factors=[]
for l in range(3,LIMIT,2):
    if flags[l] and pow(Q,E,l)==1:
        assert prime(l) and l!=Q
        v=1
        while pow(Q,E,l**(v+1))==1:v+=1
        factors.append([l,v])
assert len(factors)==105 and pow(Q,E,32)==1 and pow(Q,E,64)!=1
D=math.prod(v+1 for l,v in factors); B=14*D; T=2*Q+2; cap=(2*B-T-1)//(2*Q)
assert T+2*Q*LIMIT<B and T+2*Q*cap<2*B<=T+2*Q*(cap+1)
assert 2**90<=cap
p=15834719; M=17*360360
assert prime(p) and p not in (2,Q) and (2*pow(Q,A,M)*p+2*Q)%M==0 and p<=cap
# Check the reduced residue class and elementary CRT construction for h=1..16.
P=8; checks=0
for l in [x for x in range(5,60) if prime(x)][:16]:
    P*=l
    candidates=[3+2*P*t for t in range(3) if (3+2*P*t)%6==5]
    assert len(candidates)==1
    R=candidates[0]
    assert math.gcd(R,6*P)==1 and math.gcd((R-1)//2,3*P)==1
    checks+=1
print(json.dumps(dict(q=Q,a=A,e=E,limit=LIMIT,factors=factors,divisor_product_count=str(D),lower_small=str(B),lower_large=str(2*B),cap=str(cap),wheel_prime=p,crt_checks=checks),separators=(',',':')))
