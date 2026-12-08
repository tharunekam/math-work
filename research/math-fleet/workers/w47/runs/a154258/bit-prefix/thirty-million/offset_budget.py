from math import isqrt
import json
from pathlib import Path

ceiling = 30_000_000
f = [0, 1]
while f[-1] <= ceiling:
    f.append(sum(f[-2:]))
odd_prime = bytearray(b'\1') * (ceiling + 1)
odd_prime[:3] = b'\0' * 3
odd_prime[4::2] = b'\0' * len(odd_prime[4::2])
for p in range(3, isqrt(ceiling)+1, 2):
    if odd_prime[p]:
        count = (ceiling-p*p)//(2*p)+1
        odd_prime[p*p::2*p] = b'\0' * count
packed = bytearray(ceiling//8+1)
for i in range(3,ceiling+1,2):
    if odd_prime[i]:
        packed[i//8] |= 1 << (i%8)
primes=int.from_bytes(packed,'little')
shifts={}
for s in range(2,len(f)):
    for t in range(2,len(f)):
        h=f[s]+f[t]**2
        if h<=ceiling and (f[s]%2 or f[t]%2):
            shifts.setdefault(h,(s,t))
mask=(1<<(ceiling+1))-(1<<5)
left=mask
counts={}
examples={}
for i,h in enumerate(sorted(shifts)):
    before=left
    left &= ~(primes << h)
    if left.bit_count()<32 and left!=before:
        n=before & ~left
        if n.bit_count()<70:
            xs=[]
            while n:
                k=(n&-n).bit_length()-1
                xs.append(k)
                n ^= 1<<k
            examples[h]=xs
    if i%32==0 or not left:
        counts[h]=left.bit_count()
    if not left: break
assert left == 0
assert h == 196443 and examples[h] == [17582216]
assert primes & (1 << (17582216 - h))
result={'upper':ceiling,'target_inputs':ceiling-4,'minimal_max_shift':h,'shifts_considered':i+1,
  'total_eligible_shifts':len(shifts),'last_source_indices':shifts[h],'remaining':left.bit_count(),
  'milestones':counts,'last_inputs_by_least_shift':examples,'elapsed_note':'Exact odd-prime sieve and shifts in increasing order. No new Lean theorem.'}
Path(__file__).with_name('offset_budget.json').write_text(json.dumps(result, indent=2)+'\n')
print(json.dumps({k:v for k,v in result.items() if k not in ('milestones','last_inputs_by_least_shift')}))
print(list(examples.items())[-5:])
