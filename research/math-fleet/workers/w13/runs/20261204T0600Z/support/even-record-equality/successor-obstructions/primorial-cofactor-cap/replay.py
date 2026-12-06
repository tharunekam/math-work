from math import gcd, prod, isqrt
from hashlib import sha256
import json
Q=313986271960080721
A=(Q-1)//2
FACT={2:4,3:2,5:1,7:1,11:1,13:1,17:1,19:1,23:1,29:1,31:1,37:1,41:1,43:1}
M=17*360360
P0=3063059
G=73

def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))
assert all(prime(l) for l in FACT)
assert prod(l**e for l,e in FACT.items())==Q-1
assert pow(G,Q-1,Q)==1
assert all(gcd(pow(G,(Q-1)//l,Q)-1,Q)==1 for l in FACT)
# Lucas criterion: each prime divisor of Q has an element of order Q-1.
assert Q%M==1 and prime(P0) and P0% (M//2)==M//2-1
lo=[];hi=[]
for l in range(3,400000,2):
    if not prime(l): continue
    x=pow(Q,A,l)
    if x==1 and len(lo)<512: lo.append(l)
    if x==l-1 and len(hi)<128: hi.append(l)
    if len(lo)==512 and len(hi)==128: break
assert len(lo)==512 and len(hi)==128
assert len(set(lo+hi))==640
assert all(prime(l) and pow(Q,A,l)==1 for l in lo)
assert all(prime(l) and pow(Q,A,l)==l-1 for l in hi)
assert pow(Q,A,128)==1 and pow(Q,A,256)!=1
T=2*Q+2
# 2^8 divides r-2p; 2^2 divides r+2p, for all odd p.
L=9*2**512; U=3*2**128
cap=(L-T-1)//2
assert T+2*cap<L<=T+2*(cap+1)
assert U>T+2*(Q-1)
assert P0<Q and (2*pow(Q,A,M)*P0+2*Q)%M==0
# Simple exact cap for p <= 2^514 (strictly below computed cap).
assert 2**514<=cap
print(json.dumps({'q':str(Q),'a':str(A),'generator':G,'minus_count':len(lo),'plus_count':len(hi),'minus_last':lo[-1],'plus_last':hi[-1],'minus_digest':sha256(','.join(map(str,lo)).encode()).hexdigest(),'plus_digest':sha256(','.join(map(str,hi)).encode()).hexdigest(),'minus_lower':str(L),'plus_lower':str(U),'predecessor_cap':str(cap),'p0':P0,'modulus':M,'v2_minus':7,'threshold_check':True},sort_keys=True))
