from bisect import bisect_left
from math import gcd, isqrt, prod
from pathlib import Path
from time import perf_counter
import json

dest = Path(__file__).resolve().parent
sieve = bytearray([1]) * 65536
sieve[:2] = bytes(2)
for d in range(2,256):
    if sieve[d]:
        sieve[d*d::d] = bytes(len(sieve[d*d::d]))
ds = [d for d,v in enumerate(sieve) if v]
ps = [p for p in ds if 2 < p <= 1499]
tops = [(p**3-1)//2 for p in ps]
bounds = [512,1024,2048,4096,8192,16384,32768,41038]
primorials = [prod(p for p in ds if p<=b) for b in bounds]
squares = [b*b for b in bounds]
tiny = prod(p for p in ds if p<=53)
start=perf_counter();count=0;tried=0;big=0;bits=0;left=0
for i in range(0,2500001,113):
    count+=1
    found=False
    for pi in range(bisect_left(tops,i+2),len(tops)):
        q=tops[pi]-i;tried+=1
        if q<65536: ok=sieve[q]
        elif gcd(q,tiny)==1:
            big+=1
            product=primorials[bisect_left(squares,q)]
            bits+=product.bit_length()
            ok=gcd(q,product)==1
        else: ok=False
        if ok:
            found=True
            break
    if not found:left+=1
ans={'scope':'Non-Lean fallback benchmark, only every 113th index for reproducibility. No changes to actual certificate.',
     'indices_sampled':count,'prime_tries':tried,'large_gcd_calls':big,'total_operand_bits':bits,'tail_or_cube_remaining':left,
     'wall_seconds':perf_counter()-start,'mean_tries':tried/count,'mean_large_gcd_calls':big/count,
     'mean_large_primorial_bits':bits/big,'projected_large_operand_GB':bits/count*2500001/8e9,
     'projected_large_gcd_calls':int(big/count*2500001)}
print(json.dumps(ans,indent=2))
