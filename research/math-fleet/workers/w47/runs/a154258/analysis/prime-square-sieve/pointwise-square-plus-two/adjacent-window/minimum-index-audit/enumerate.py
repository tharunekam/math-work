"""Independently scan the full original Fibonacci menu, by the smaller of its two indices."""
import collections
import gzip
import hashlib
import json
import math
from pathlib import Path
from sympy import isprime, primerange

out=Path(__file__).resolve().parent
low,cap=23,2_000_000
alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/"
primes=list(map(int,primerange(2,cap+1)))
fib=[0,1]
while fib[-1] <= cap*cap+2:
    fib.append(fib[-2]+fib[-1])
byheight=collections.defaultdict(list)
for i in range(2,len(fib)):
    for j in range(2,len(fib)):
        offset=fib[i]+fib[j]**2
        if offset<=cap*cap-1 and fib[i]%2 and fib[j]%2:
            byheight[min(i,j)].append((offset,i,j))
for candidates in byheight.values():
    candidates.sort()
def smallest_factor(n):
    for q in primes:
        if q*q>n:
            raise AssertionError(f"divisor missing for {n}")
        if n%q==0:
            return q
    raise AssertionError(n)
def packed_write(name, data):
    b=json.dumps(data,sort_keys=True,separators=(',',':')).encode()
    (out/name).write_bytes(gzip.compress(b,compresslevel=9,mtime=0))
def row_primes(n,h):
    result=[]
    for offset,i,j in byheight[h]:
        p=n-offset
        if p<3:
            break
        if isprime(p):
            result.append([i,j,p])
    return result
indices=[]
counts=collections.Counter()
unit_coverage=collections.Counter()
axis_positive=collections.Counter()
exceptions=[]
deep=[]
all_winners=[]
rejected=0
for m in primes:
    if m<low:continue
    n=m*m+2
    for h in sorted(byheight):
        wins=row_primes(n,h)
        if wins:break
    else:
        raise AssertionError(f"no original witness for root {m}")
    counts[h]+=1
    i,j,p=wins[0]
    indices.append(alphabet[i]+alphabet[j])
    all_winners.extend(w[2] for w in wins)
    if h==2:
        left=any(i==2 for i,j,p in wins)
        right=any(j==2 for i,j,p in wins)
        unit_coverage['both' if left and right else 'ordinary_only' if left else 'squared_only']+=1
        axis_positive['ordinary_unit']+=sum(i==2 for i,j,p in wins)
        axis_positive['squared_unit']+=sum(j==2 for i,j,p in wins)
        continue
    unit_coverage['neither']+=1
    lower=[(offset,i,j) for h0 in byheight if h0<h for offset,i,j in byheight[h0] if n-offset>=3]
    divisors=sorted((p,smallest_factor(p)) for p in set(n-off for off,_,_ in lower))
    rejected+=len(divisors)
    row=dict(m=m,height=h,witnesses=wins,rejected_lower_pairs=len(lower),lower_divisors=divisors)
    exceptions.append(row)
    if h>=5:
        all_w=[w for h0 in sorted(byheight) for w in row_primes(n,h0)]
        all_winners.extend(w[2] for w in all_w)
        deep.append(dict(row,all_witnesses=all_w))
s=''.join(indices)
raw=('\n'.join(s[k:k+128] for k in range(0,len(s),128))+'\n').encode()
(out/'index-pairs.txt').write_bytes(raw)
packed_write('exception-certificates.json.gz',exceptions)
packed_write('highest-cases.json.gz',deep)
# Distinct minimal-axis witness values form the positive primality replay's input.
packed_write('positive-values.json.gz',sorted(set(all_winners)))
summary=dict(range=[low,cap],root_count=len(indices),minimum_index_counts=dict(sorted(counts.items())),
    unit_axis_coverage=dict(unit_coverage),unit_axis_witness_count=dict(axis_positive),
    non_unit_roots=[r['m'] for r in exceptions],height_at_least_five=[(r['m'],r['height'],len(r['witnesses']),len(r['all_witnesses'])) for r in deep],
    rejected_lower_residuals=rejected,distinct_positive_values=len(set(all_winners)),
    all_minimal_index_witness_occurrences=sum(axis_positive.values())+sum(len(r['witnesses']) for r in exceptions),
    witness_table_sha256=hashlib.sha256(raw).hexdigest())
(out/'summary.json').write_text(json.dumps(summary,indent=2,sort_keys=True)+'\n')
print({k:v for k,v in summary.items() if k!='non_unit_roots'})
