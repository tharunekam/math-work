import json
import math
import re
import time
import sys
from pathlib import Path

root = Path(__file__).resolve().parent
source = Path(sys.argv[1]).read_text()
primes = json.loads(re.search(r"private def allowed : List ℕ := (\[.*?\])", source)[1])
witness = int(re.search(r"private def witness : ℕ := (\d+)",source)[1])
bound = witness * (witness + 1)
minimum = [[math.prod(primes[i:i+k]) for k in range(25)] for i in range(len(primes)+1)]
groups = {}
counts = [0, 0, 0]
square_hits = []

def visit(start, count, product, prefix):
    if count == 0:
        quotient = bound // product
        counts[0] += 1
        counts[1] += quotient
        counts[2] = max(counts[2],quotient)
        key = ','.join(map(str,prefix))
        groups[key] = groups.get(key, 0) + 1
        for q in range(1, quotient+1):
            x = 4 * product * q + 1
            if math.isqrt(x) ** 2 == x:
                square_hits.append([product, q, math.isqrt(x)])
        return
    for i in range(start, len(primes) - count + 1):
        if product * minimum[i][count] > bound:
            break
        visit(i+1, count-1, product*primes[i], prefix+(primes[i],) if len(prefix)<10 else prefix)

t = time.monotonic()
visit(0,24,1,())
result={'witness':witness, 'cap':bound, 'primes':len(primes),'prime_max':primes[-1],'support_size':24,
        'supports':counts[0],'multiples':counts[1],'max_quotient':counts[2],'perfect_squares':square_hits,
        'first_ten_prime_groups':groups,'elapsed_seconds':round(time.monotonic()-t,3)}
(root / 'enumeration.json').write_text(json.dumps(result,indent=2)+'\n')
print({k:v for k,v in result.items() if k!='first_ten_prime_groups'},len(groups),flush=True)
