"""All-height squarefree kernel exclusions for the reflected t=9932 triple."""
from itertools import product
from math import gcd,isqrt,prod
from pathlib import Path
import json

p=Path(__file__).resolve().parent
b=119191; c=1183924204
a=(c-b,c-1,c)
fac=((3,17,19,41,83,359),(3,7,11,43,119191),(4,271,1092181))
assert [prod(fs) for fs in fac]==list(a)
def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))
assert all(prime(k) for fs in fac for k in fs if k!=4)
assert prime(b) and prod((2,3,5,29,137))==b-1
sieve=[]
for fs in product(*[(1,p) for p in (2,3,5,29,137)]):
    r=prod(fs)
    for s in (1,b):
        witness=None
        for i,d in enumerate((r*s,r,s)):
            for m in fac[i]:
                ok=d%4==1 if m==4 else pow(d,(m-1)//2,m)==1
                if not ok:
                    witness={'coefficient_index':i,'modulus':m,'kernel':d}
                    break
            if witness is not None:break
        sieve.append({'r':r,'s':s,'obstruction':witness})
assert [(j['r'],j['s']) for j in sieve if j['obstruction'] is None]==[(1,1)]
d=2;N=2*c-1;z=d*(2*N+(2*c-1)*d)
assert z==16*c-8
roots=[isqrt(1+v*z) for v in a]
assert [i*i for i in roots]==[1+v*z for v in a]
out={'coefficients':a,'b':b,'c':c,'coefficient_prime_powers':fac,'pair_kernel_candidates':sieve,'first_pell_input':z,'first_factor_square_roots':roots}
(p/'kernels.json').write_text(json.dumps(out,indent=2)+'\n')
print(z,roots)
