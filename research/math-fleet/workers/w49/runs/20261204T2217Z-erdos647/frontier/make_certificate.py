"""Build the 77 exceptional witnesses following the uniform prime-997 sieve."""
from scan import W, D, primes, scan
import json
from pathlib import Path
lo,hi=10**13,2*10**13
rows=scan(lo,hi,[997]); extra=primes(16381)
witnesses=[]
for n in rows['survivors']:
    found=next(([n//W,k,p] for p in extra if p>997 for k in D if (n-k)%p==0),None)
    if found is None: raise RuntimeError(f'Missing witness for {n}')
    witnesses.append(found)
packet={'lower_exclusive':lo,'upper_inclusive':hi,'wheel':W,'shifts':list(D),
        'small_primes_min_inclusive':17,'small_primes_max_inclusive':997,
        'exceptions_t_shift_prime':witnesses}
Path(__file__).with_name('doubling-certificate.json').write_text(json.dumps(packet,separators=(',',':'))+'\n')
