import json
from math import prod

def factor(n):
    f = {}
    p = 2
    while p*p <= n:
        while n % p == 0:
            f[p] = f.get(p,0)+1
            n //= p
        p = 3 if p == 2 else p+2
    if n > 1: f[n] = f.get(n,0)+1
    return f

def tau(n):
    return prod(e+1 for e in factor(n).values())

W=360360
assert factor(W)=={2:3,3:2,5:1,7:1,11:1,13:1}
assert pow(527,60,W)==1 and pow(19,60,W)==1 and pow(29,60,W)==1
assert (512*pow(527,2300,W)+10*2301**2-2)%W==0
assert (pow(2,65489,W)+65488)%W==0
checks=0
for a in range(1,6):
    for B in [3,5,7,9,15,21]:
        for d in range(2,9):
            r=2**a*B**d
            for j in range(d-1):
                e=d-j
                if e%2: continue
                v=(e&-e).bit_length()-1; u=e>>v
                A=2**a*B**j
                lo=(a+v+3)*tau(B**j)*2**(tau(e)-2)
                hi=(a+2)*tau(B**j)*2**tau(u)
                assert tau(r-A)>=lo and tau(r+A)>=hi
                checks+=1
D=7230695474300; V=(D&-D).bit_length()-1; U=D>>V
T=10*(D+1)**2
assert D%W==2300 and (512*pow(527,D,W)+T-2)%W==0
assert T>514 and (12+V)*2**(tau(D)-2)>T+512 and 11*2**tau(U)>T+512
for h in range(1,101):
    assert 6*(60*h+1)**2 > 31+1200*h
    assert (2300*pow(19,60*h,W)*pow(29,60*h,W))%W==2300
for s in range(1,101):
    h=10000+100*s
    assert 48*(h+1)**2>max(65489,16+s*(20+9*h))+1
    assert 8*h>65491
print(json.dumps({'weighted_bounds_exact_small_cases':checks,'wheel_seed_527':pow(527,2300,W),'wheel_seed_2':pow(2,65489,W),'D':str(D),'D_factorization':factor(D),'v2':V,'tau_D':tau(D),'tau_odd_D':tau(U),'T':str(T),'T_bit_length':T.bit_length(),'minus_lower_bit_length':((12+V)*2**(tau(D)-2)).bit_length(),'plus_lower_bit_length':(11*2**tau(U)).bit_length(),'progression_checks':100,'arity_threshold_checks':100},sort_keys=True))
