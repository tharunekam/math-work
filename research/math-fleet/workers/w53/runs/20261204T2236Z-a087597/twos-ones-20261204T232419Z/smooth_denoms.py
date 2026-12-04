from math import lcm
import json
from sympy import primerange, n_order
P=[p for p in reversed(list(primerange(3,101))) if p!=5]
orders={p:int(n_order(10,p)) for p in P}
def vp(n,p):
    if n==0:raise ValueError
    v=0
    while n%p==0:v+=1;n//=p
    return v
t0={p:vp(10**orders[p]-1,p) for p in P}
rows=[]
def rec(i,q,H,R):
    if i==len(P):
        rows.append((q,H,R));return
    p=P[i];rec(i+1,q,H,R)
    t=t0[p]+vp(H,p); e=1
    while R*p**max(0,2*e-t)<=100:
        rec(i+1,q*p**e,lcm(H,orders[p]),R*p**max(0,2*e-t));e+=1
rec(0,1,1,1)
rows.sort()
print(json.dumps({'primes':P,'orders':orders,'t0':t0,'count':len(rows),'max_q':max(x[0] for x in rows),'rows':rows},indent=2))
