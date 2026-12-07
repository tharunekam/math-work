"""Construct Lucas witnesses for every retained prime in the joint W406 table."""
from pathlib import Path
import functools
import hashlib
import json
import math
import sympy

here=Path(__file__).resolve().parent
freq=here.parent/'full-lifted/residual-profile.json'
if not freq.exists():freq=here.parents[2]/'compact-release/predict-cutoffs/cached-search/cache-plan.json'
ranked={int(r[0]) for r in json.loads(freq.read_text())['rows'] if r and not r[2]}
retained={int(n) for n,_ in json.loads((here/'prime61-surviving-inputs.json').read_text())}
targets=sorted(ranked|retained)
assert len(targets)==395
rows={}
def build(n):
    if n in rows:return
    if n==2:
        rows[2]=[2,1,[]];return
    # Sympy proposes the factorization; the verifier below trusts only integer multiplication and powers.
    proposal=sympy.factorint(n-1)
    factors=sorted(p for prime,m in proposal.items() for p in [int(prime)]*int(m))
    assert math.prod(factors)==n-1
    for p in sorted(set(factors)):build(p)
    for witness in range(2,n):
        if pow(witness,n-1,n)==1 and all(pow(witness,(n-1)//p,n)!=1 for p in set(factors)):
            rows[n]=[n,witness,factors];return
    raise ValueError(f'No generator found for {n}')
for n in targets:build(n)
ordered=[rows[n] for n in sorted(rows)]
proved={2}
for n,a,fs in ordered:
    if n==2:
        assert [a,fs]==[1,[]];continue
    assert all(p<n and p in proved for p in fs) and math.prod(fs)==n-1
    assert n-1<256**16 and pow(a,n-1,n)==1%n
    assert all(pow(a,(n-1)//p,n)!=1%n for p in fs)
    proved.add(n)
assert set(targets)<=proved
data={'targets':targets,'certificates':ordered,'full_factor_product_checks':len(ordered)-1,
      'proper_power_checks_with_multiplicity':sum(len(fs) for n,a,fs in ordered),
      'distinct_modular_power_checks':sum(1+len(set(fs)) for n,a,fs in ordered if n!=2),
      'sampled_ranked_negatives':len(ranked),'retained_61_primes':len(retained),
      'scope':'Every one of the 395 distinct negative table entries is prime by the complete recursive Lucas witnesses. The finite replay uses the modular power and full factor list premises of the existing Lean MathFleet.W406.PrimeCertificates.certify theorem. Native Lean validation of these numerical premises is recorded separately.'}
(here/'prime-certificates.json').write_text(json.dumps(data,separators=(',',':'))+'\n')
print(len(targets),len(ordered),data['distinct_modular_power_checks'],max(targets))
