from math import gcd, prod, isqrt
import json
W=360360
P=[3,5,7,11,13]
EXPECTED={3:229240,5:150696,7:205920,11:196560,13:277200}

def tau(n):
    t=1; p=2
    while p*p<=n:
        k=0
        while n%p==0: n//=p;k+=1
        t*=k+1;p+=1
    return t*(2 if n>1 else 1)

def check_row(D,s):
    T=tau(D); bound=2**(T-2)
    assert bound>(D+1)**s+1
    steps={q:tau(D*q)-T for q in [2,3,5,7,11,13] if D%q==0}
    for q,d in steps.items(): assert 2**d>=q**s
    return dict(D=D,tau=T,base_bound=str(bound),base_budget=str((D+1)**s+1),wheel_increments=steps,outside_prime_cap_power=T//s)
rows={}
for p in P:
    residues=[e%W for e in range(2,W+2,2) if (pow(p,e,W)+e-1)%W==0]
    assert residues==[EXPECTED[p]]
    rows[str(p)]={'residue':residues[0],**check_row(gcd(residues[0],W),1)}
rows['outside']=dict(residue=0,**check_row(W,1))
rows['squarefree_arity_10']=check_row(W,10)
# Direct modular period and congruence chain validation for all unit bases, not a low-range endpoint scan.
# Independently enumerate the relevant local constraints on each prime power modulus.
local_checks=0
for m in [8,9,5,7,11,13]:
    for p in range(m):
        if gcd(p,m)!=1: continue
        for e in range(0,60,2):
            if m==8 or (m==9 and e%6==0) or (m==5 and e%4==0) or (m==7 and e%6==0) or (m==11 and e%10==0) or (m==13 and e%12==0):
                assert pow(p,e,m)==1;local_checks+=1
# Check exact divisor formula in small cases by trial division. No claims about huge unexpanded powers.
small=0
for B in [3,5,7,9,11,15,17,21]:
    for e in [2,4,6,8,10,12]:
        N=B**e-1
        # limit direct factoring for runtime
        if N>10**9: continue
        v=0;x=N
        while x%2==0:v+=1;x//=2
        assert v>= (e&-e).bit_length()+1
        assert tau(N)>=(v+1)*2**(tau(e)-2)
        small+=1
a=425849; h=4432
for j in range(20):
    t=h+j; e=W*17*2**t
    assert 96*(t+4)>=a
    assert (a-1)%8==0 and e%(W*17)==0 and e%16==0
    assert (pow(2,a,45045)+a-1)%45045==0
    assert (pow(2,a,17)+a-1)%17==0
print(json.dumps(dict(rows=rows,local_checks=local_checks,small_power_checks=small,even_family_checks=20,root_solved=False),sort_keys=True,indent=2))
