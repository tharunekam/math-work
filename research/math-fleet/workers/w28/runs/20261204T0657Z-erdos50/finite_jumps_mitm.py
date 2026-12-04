"""Exact weighted meet-in-the-middle evaluation of the prime-cutoff derivative tests.

Sort half-products by cross-multiplication, then count strict CDF values with a
monotone pointer. No floating-point comparison chooses membership of an interval.
"""
from fractions import Fraction
from functools import cmp_to_key
from math import prod, isqrt
from pathlib import Path
import datetime
import hashlib
import json


def half_states(primes):
    states = [(1, 1, 1)]  # numerator phi, denominator m, probability numerator
    for p in primes:
        states = ([(a, b, w*(p-1)) for a, b, w in states] +
                  [(a*(p-1), b*p, w) for a, b, w in states])
    def compare(x, y):
        d = x[0]*y[1] - x[1]*y[0]
        return (d > 0) - (d < 0)
    states.sort(key=cmp_to_key(compare))
    assert sum(w for a,b,w in states)==prod(primes)
    return states


def below(left, right, right_partial, num, den):
    # With left ascending, the largest eligible right index cannot increase.
    j = len(right)
    total = count = 0
    for a, b, w in left:
        u, v = den*a, num*b
        while j and u*right[j-1][0] >= v*right[j-1][1]:
            j -= 1
        total += w*right_partial[j]
        count += j
    return total, count


centres = [(3,4),(5,6),(1,2)]
rows=[]
for p in [71,83,97,109,127,139,149]:
    primes = [q for q in range(2,p) if all(q%d for d in range(2,isqrt(q)+1))]
    assert all(p%d for d in range(2,isqrt(p)+1))
    split = len(primes)//2
    left = half_states(primes[:split]); right = half_states(primes[split:])
    partial = [0]
    for a,b,w in right:
        partial.append(partial[-1]+w)
    common = prod(primes)
    observations=[]
    for a,b in centres:
        low,nlo=below(left,right,partial,a*(p-1),b*p)
        mid,nmid=below(left,right,partial,a,b)
        high,nhi=below(left,right,partial,a*p,b*(p-1))
        jp=Fraction(p*(high-mid),common); jm=Fraction(p*(mid-low),common)
        assert 0<=low<=mid<=high<=common
        observations.append({'x':f'{a}/{b}','J_plus_exact':str(jp),'J_minus_exact':str(jm),
            'right_probability_numerator':high-mid,'left_probability_numerator':mid-low,
            'right_pattern_count':nhi-nmid,'left_pattern_count':nmid-nlo,
            'J_plus_display':float(jp),'J_minus_display':float(jm)})
    rows.append({'prime':p,'prefix_patterns':len(left)*len(right),'left_states':len(left),
                 'right_states':len(right),'common_probability_denominator':common,
                 'observations':observations})
source=Path(__file__).resolve()
independent_file=source.with_name('finite_prime_jumps.json')
independent=json.loads(independent_file.read_text())
reference=next(r for r in independent['rows'] if r['prime']==71)
assert reference['common_probability_denominator']==rows[0]['common_probability_denominator']
assert reference['observations']==rows[0]['observations']
output={'status':'finite_exact_meet_in_the_middle','checked_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
        'command':['python3','erdos50-research/finite_jumps_mitm.py'],
        'source_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),
        'independent_cutoff_71_crosscheck':{'match_all_integer_weights_counts_and_fractions':True,
          'enumeration_receipt_sha256':hashlib.sha256(independent_file.read_bytes()).hexdigest()},
        'method':'Split independent prime bits; sort the two lists of rational products exactly. For each strict threshold sweep left half ascending and right half descending, accumulating integer probability weights including ties only as prescribed. Differences of strict CDFs are the exact half-open intervals.',
        'scope':'Selected finite cutoffs only; no limiting conclusion or evidence of a complete prize proof.', 'rows':rows}
source.with_suffix('.json').write_text(json.dumps(output,indent=2)+'\n')
print(json.dumps([{'p':r['prime'],'patterns':r['prefix_patterns'],'3/4':[round(r['observations'][0][k],8) for k in ['J_plus_display','J_minus_display']]} for r in rows]))
