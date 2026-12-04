"""Recompute both grouped modular score and prime-count histograms of a small complete run."""
import json
import sys
from collections import Counter
from pathlib import Path
from sympy import factorint, isprime, primerange
from verify_candidate import sums

record=json.loads(Path(sys.argv[1]).read_text().splitlines()[-1])
m,a,b=record['modulus'],record['first_n'],record['last_n']
assert (b-a)//m+1==record['every_progression_member_ranked']==record['exact_shortlist_n']==record['second_stage_n']
prime_scores=Counter()
sieve_scores=Counter()
pre=set(factorint(m))|set(primerange(2,record['first_prime_limit']+1))
for n in range(a,b+1,m):
    shifts=sums(n)
    sieve_scores[sum(all((n-x)%p for p in pre) for x in shifts)]+=1
    prime_scores[min(record['clamp'],sum(isprime(n-x) for x in shifts))]+=1
for counts,reported in [(prime_scores,record['prime_histogram_clamped']),(sieve_scores,record['first_sieve_score_histogram'])]:
    assert sum(counts.values())==sum(reported)
    assert all(reported[i]==counts[i] for i in range(len(reported)))
print(json.dumps({'recomputed_modular_and_prime_histograms':True,'fully_checked':sum(prime_scores.values())}))
