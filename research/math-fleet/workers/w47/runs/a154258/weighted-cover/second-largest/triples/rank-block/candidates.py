"""Certify the exceptional primes having Fibonacci rank dividing 5040 and at most 503."""
from collections import Counter
from fractions import Fraction
import json
from math import isqrt, prod
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
sys.path.insert(0,str(HERE.parents[1]/'colliders'))
import check as arithmetic

G = 5040
RANK_LIMIT = 503
PRIME_THRESHOLD = 2200


def mobius(n):
    sign = 1
    for p in range(2,isqrt(n)+1):
        if n%p == 0:
            n //= p
            if n%p == 0:
                return 0
            sign = -sign
    return -sign if n>1 else sign


def exact_fibonacci(n):
    values = [0,1]
    for _ in range(2,n+1):
        values.append(values[-1]+values[-2])
    return values


def primitive_components(indices, fib):
    by_index = {}
    for d in indices:
        terms = [(e,mobius(d//e)) for e in indices if d%e==0]
        component = Fraction(prod(fib[e] for e,m in terms if m==1),
                             prod(fib[e] for e,m in terms if m==-1))
        assert component.denominator == 1
        integer = component.numerator
        assert fib[d] == integer*prod(by_index[e] for e in by_index if d%e==0)
        by_index[d] = integer
    return by_index


def first_return(q):
    x,y = 0,1
    first_zero = None
    for n in range(1,2*G+1):
        x,y = y,(x+y)%q
        if x==0 and first_zero is None:
            first_zero = n
        if (x,y)==(0,1):
            assert first_zero and n%first_zero==0 and (2*G)%n==0
            return first_zero,n
    raise ArithmeticError(f'No complete pair return by 2g for {q}')


def build():
    indices = [n for n in range(1,RANK_LIMIT+1) if G%n==0]
    fib = exact_fibonacci(max(indices))
    components = primitive_components(indices,fib)
    records = []
    all_primes = set()
    # Verify each factor multiset as a product, then prove all factors prime by
    # a sieve or by recursively certifying the complete factorization of p-1.
    factor_sets = dict(arithmetic.factor_batch(sorted(set(components.values()))))
    for d in indices:
        value = components[d]
        fs = factor_sets[value]
        assert prod(fs)==value
        records.append({'index':d,'mobius_component':value,'factorization':dict(sorted(Counter(fs).items()))})
        all_primes.update(fs)
    primality = arithmetic.certify_primes(all_primes)
    candidates = []
    for q in sorted(all_primes):
        if q <= PRIME_THRESHOLD:
            continue
        rank, period = first_return(q)
        assert rank in indices and G%rank==0
        occurrences = [d for d in indices if fib[d]%q==0]
        assert occurrences == [d for d in indices if d%rank==0]
        candidates.append({'prime':q,'rank':rank,'period':period,'period_quotient':(2*G)//period,
                           'indices_divisible':occurrences})
    # Independently reconstruct the complete factorization of each sampled
    # Fibonacci term by multiplying the Möbius components at its divisors.
    for d in indices:
        fs = [f for e in indices if d%e==0 for f in factor_sets[components[e]]]
        assert prod(fs)==fib[d]
        assert {q for q in fs if q>PRIME_THRESHOLD}=={r['prime'] for r in candidates if d in r['indices_divisible']}
    return {'g':G,'maximum_rank':RANK_LIMIT,'strict_prime_threshold':PRIME_THRESHOLD,
            'eligible_indices':indices,'index_count':len(indices),'component_count':len(records),
            'maximum_component_digits':max(len(str(v)) for v in components.values()),
            'primality':primality,'candidate_count':len(candidates),
            'distinct_candidate_ranks':len({r['rank'] for r in candidates}),
            'distinct_candidate_periods':len({r['period'] for r in candidates}),
            'components':records,'candidates':candidates}


if __name__=='__main__':
    print(json.dumps(build(),indent=2))
