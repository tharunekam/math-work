from itertools import product
from math import gcd, isqrt, lcm, prod
import json

W=360360
M=1852538688000
N=1746729424440
A0=284
P=69847517
C=45221
PS=(2,3,5,7,11,13,17)
J=[j for j in range(1,25) if j not in (17,19,23)]

def val(x,p):
    assert x>0
    a=0
    while x%p==0:
        x//=p; a+=1
    return a

def tau_smooth(x):
    t=1
    for p in PS:
        e=val(x,p); x//=p**e; t*=e+1
    assert x==1
    return t

rows=[]
for j in J:
    choices=[range(val(W,p),j+2) if val(j,p)>=val(W,p) else [val(j,p)] for p in PS[:-1]]
    for es in product(*choices):
        d=prod(p**e for p,e in zip(PS,es)); t=prod(e+1 for e in es)
        b=(j+2)//t
        if b>=2:
            rows.append([j,d,b,str(2*d*C**(b-1))])
rows.sort(key=lambda x:(x[0],x[1]))
assert len(rows)==58 and max(row[2] for row in rows)==7
assert all(int(row[3])<10**30 for row in rows)
assert 13**25<10**28
assert W and M%W==0 and N%W==0 and N%64==56 and N%17==16 and N%49==14
assert gcd(P,M)==1
assert P>24 and all(P%d for d in range(2,isqrt(P)+1))
# Periods for 2 modulo the odd prime powers in M.
assert all(M%(p**(val(M,p)-1)*(p-1))==0 for p in PS[1:])
H=lcm(M,P-1); Q=P*P
S=(7-P*pow(2,A0,P))*pow(2,-1,Q)%Q
A=A0+H*((S-A0)*pow(H,-1,Q)%Q)
assert A>=Q and A%H==A0 and A%Q==S
assert (P*pow(2,A,Q)+2*A-7)%Q==0
assert val(2*A-7,P)==1
assert (P*pow(2,A,M)+2*A)%M==N
cap=2*tau_smooth(M)
fixed_failures=[j for j in range(1,cap+1) if 2*tau_smooth(gcd(abs(N-j),M))>j+2]
assert not fixed_failures
adaptive=[]
for j in range(1,25):
    delta=2*A-j
    d=gcd(N-j,M)
    g=2**min(A,val(delta,2))*(P if delta%P==0 else 1)
    assert g//(P if j==7 else 1)==gcd(g,d)
    assert (delta%P==0)==(j==7)
    # The full known divisor is lcm(d,g); p is outside M and occurs once in r.
    lower=2*tau_smooth(d)*(2 if j==7 else 1)
    assert lower<=j+2
    adaptive.append([j,d,str(g),lower])
assert adaptive[6]==[7,7,str(P),8]
assert 2*2*3>9
result={"rows":rows,"max_constant":str(max(int(r[3]) for r in rows)),"seed":{"p":str(P),"trial_limit":isqrt(P),"a":str(A),"H":str(H),"S":str(S),"M":str(M),"N":str(N),"delta_mod_p2":str((2*A-7)%Q)},"fixed_tests":cap,"fixed_failures":fixed_failures,"adaptive":adaptive,"actual_shift7_lower":12}
print(json.dumps(result,separators=(',',':')))
