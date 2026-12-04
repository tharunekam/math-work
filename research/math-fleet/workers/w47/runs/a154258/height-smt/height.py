"""Height-aware bounded search for OEIS A154258, using the Z3 C API."""
import argparse
import ctypes as ct
import ctypes.util
import hashlib
import json
from math import isqrt
from pathlib import Path
import re
import time


def primes_through(n):
    sieve = bytearray(b'\x01') * (n + 1)
    if n >= 2:
        for p in range(2, isqrt(n) + 1):
            if sieve[p]:
                sieve[p*p::p] = bytes((n-p*p)//p+1)
    return [p for p in range(2, n+1) if sieve[p]]


def fib_shifts(upper, parity):
    fib = [0, 1]
    while fib[-1] <= upper:
        fib.append(fib[-1] + fib[-2])
    return sorted({a + b*b for a in fib[2:] for b in fib[2:]
                   if (a % 2 or b % 2) and (a+b*b) % 2 != parity and a+b*b+3 <= upper})


def disj(terms):
    return 'false' if not terms else terms[0] if len(terms) == 1 else '(or ' + ' '.join(terms) + ')'


def make_query(lo, hi, parity, shifts, prime_limit, encoding):
    # Compress the factor list using one valid proper divisor per composite residual.
    # This is exact on the queried interval when prime_limit >= sqrt(hi - min(shifts)).
    domain = range(lo + ((parity-lo) % 2), hi+1, 2)
    primes = [q for q in primes_through(prime_limit) if q != 2]
    clauses = []
    complete = not shifts or prime_limit >= isqrt(max(0, hi - min(shifts)))
    for u in shifts:
        nums = [n for n in domain if n >= u+3]
        covered = {}
        for q in primes:
            if not nums or q*q > hi-u:
                break
            # Scan one parity at twice the prime period. Only record proper divisors.
            start = max(nums[0], u+q*q)
            first = start + (u-start) % q
            if first % 2 != parity:
                first += q
            for n in range(first, hi+1, 2*q):
                covered.setdefault(n, q)
        terms = [f'(< n {u+3})'] if lo < u+3 else []
        if encoding == 'mod':
            for q in sorted(set(covered.values())):
                terms.append(f'(and (> n {u+q}) (= (mod n {q}) {u%q}))')
        elif encoding == 'table':
            terms.extend(f'(= n {n})' for n in sorted(covered))
        else:
            raise ValueError(encoding)
        clauses.append(f'(assert {disj(terms)})')
    prefix = ['(set-logic QF_LIA)', '(declare-const n Int)',
              f'(assert (and (<= {lo} n) (<= n {hi}) (= (mod n 2) {parity})))']
    query = '\n'.join(prefix + clauses) + '\n'
    return query, complete, len(primes)


def z3_solve(query, timeout):
    z = ct.CDLL(ctypes.util.find_library('z3') or 'libz3.so.4')
    P, S, I = ct.c_void_p, ct.c_char_p, ct.c_int
    def fun(name, result, *args):
        f = getattr(z, 'Z3_' + name)
        f.restype, f.argtypes = result, args
        return f
    version = fun('get_full_version', S)().decode()
    cfg = fun('mk_config', P)()
    fun('set_param_value', None, P, S, S)(cfg, b'timeout', str(timeout).encode())
    ctx = fun('mk_context', P, P)(cfg)
    solver = fun('mk_solver', P, P)(ctx)
    fun('solver_inc_ref', None, P, P)(ctx, solver)
    fun('solver_from_string', None, P, P, S)(ctx, solver, query.encode())
    k = fun('solver_check', I, P, P)(ctx, solver)
    n = reason = None
    if k == 1:
        model = fun('solver_get_model', P, P, P)(ctx, solver)
        output = fun('model_to_string', S, P, P)(ctx, model).decode()
        match = re.search(r'\bn\s*->\s*(\d+)', output)
        if not match:
            raise ValueError(output)
        n = int(match.group(1))
    if k == 0:
        reason = fun('solver_get_reason_unknown', S, P, P)(ctx, solver).decode()
    fun('solver_dec_ref', None, P, P)(ctx, solver)
    fun('del_context', None, P)(ctx)
    fun('del_config', None, P)(cfg)
    return {-1: 'unsat', 0: 'unknown', 1: 'sat'}[k], n, reason, version


def primality(n):
    """Independent, exact trial division, used only for the SAT model."""
    return n >= 2 and all(n % d for d in range(2, isqrt(n)+1))


def run(lo, hi, parity, prime_limit=None, encoding='table', timeout=10000, toy=None, emit=None):
    if not 5 <= lo <= hi or parity not in (0, 1) or timeout < 1:
        raise ValueError('Require 5 <= lo <= hi, parity 0 or 1, and a positive timeout.')
    shifts = fib_shifts(hi, parity) if toy is None else sorted(set(toy))
    if any(u < 0 or (u % 2 == parity) for u in shifts):
        raise ValueError('Each shift must leave an odd residual for the selected parity.')
    if prime_limit is None:
        prime_limit = isqrt(max(0, hi-min(shifts, default=hi)))
    if prime_limit < 0:
        raise ValueError('prime_limit must be nonnegative')
    start = time.monotonic()
    query, complete, qcount = make_query(lo, hi, parity, shifts, prime_limit, encoding)
    if emit:
        Path(emit).write_text(query + '(check-sat)\n')
    build_time = time.monotonic() - start
    status, model, reason, version = z3_solve(query, timeout)
    record = dict(low=lo, high=hi, parity=parity, tested_inputs=len(range(lo+(parity-lo)%2, hi+1, 2)),
                  scope='registered shifts' if toy is None else 'toy shifts', shift_count=len(shifts),
                  height_transition_shifts=sum(lo < u+3 <= hi for u in shifts), divisor_limit=prime_limit,
                  odd_prime_count=qcount, completeness_certified=complete, encoding=encoding,
                  query_sha256=hashlib.sha256(query.encode()).hexdigest(), query_bytes=len(query),
                  z3=version, timeout_ms=timeout, status=status, reason_unknown=reason, model=model,
                  query_generation_seconds=round(build_time,3),
                  solver_seconds=round(time.monotonic()-start-build_time,3))
    if toy is not None:
        record['toy_shifts'] = shifts
    if model is not None:
        assert lo <= model <= hi and model % 2 == parity
        witnesses = [u for u in shifts if model-u >= 3 and primality(model-u)]
        if witnesses:
            raise AssertionError((model, witnesses))
        record['model_independent_trial_division_passed'] = True
    return record


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('lo',type=int)
    ap.add_argument('hi',type=int)
    ap.add_argument('parity',choices=[0,1],type=int)
    ap.add_argument('--encoding',choices=['table','mod'],default='table')
    ap.add_argument('--prime-limit',type=int)
    ap.add_argument('--timeout',type=int,default=10000,help='Z3 timeout in milliseconds')
    ap.add_argument('--toy',nargs='+',type=int)
    ap.add_argument('--emit',help='Optionally export the standalone SMT-LIB query')
    args=ap.parse_args()
    print(json.dumps(run(**vars(args)), indent=2))
