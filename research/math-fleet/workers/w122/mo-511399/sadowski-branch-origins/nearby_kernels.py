"""Determine which squarefree classes survive coefficient-prime obstructions."""
from itertools import product
from math import gcd,prod
from pathlib import Path
from sympy import factorint, isprime
import json
p=Path(__file__).resolve().parent
def kernels(n):
    factors=factorint(n)
    return [prod(x) for x in product(*[(1,int(pr)) for pr in factors])],factors
def unit_square(d,m,ff):
    if gcd(d,m)>1:return False
    return all((d%2**min(3,e)==1 if k==2 else pow(d,(int(k)-1)//2,int(k))==1) for k,e in ff.items())
rows=[]
for t in (4,47,9932,100831,20997716,213158159,44389163164,450616248767):
    b=12*t+7;c=12*t*t+19*t+8
    a=(c-b,c-1,c)
    rs,fp=kernels(b-1);ss,fq=kernels(b)
    fs=[factorint(v) for v in a]
    assert all(prod(q**e for q,e in f.items())==v and all(isprime(q) for q in f) for f,v in zip(fs,a))
    rows.append({'t':t,'coefficients':a,'prime_factors':fs,'kernel_supports':[fp,fq],'initial_classes':len(rs)*len(ss),'surviving_pairs':[(r,s) for r in rs for s in ss if all(unit_square(d,m,f) for d,m,f in zip((r*s,r,s),a,fs))]})
    print(t,rows[-1]['initial_classes'],len(rows[-1]['surviving_pairs']),flush=True)
(p/'nearby-kernels.json').write_text(json.dumps(rows,indent=2)+'\n')
