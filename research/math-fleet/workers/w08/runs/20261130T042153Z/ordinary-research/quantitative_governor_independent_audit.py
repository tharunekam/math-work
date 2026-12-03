"""Independent exact check of the quantitative governor-transfer counts.

This code does not import the author's script. It processes digits low to high
with the actual doubling carry and a subtraction borrow for X-n. Final borrow
zero enforces n<=X, giving a different DP from the author's high-to-low guesses.
"""
from collections import defaultdict
from functools import lru_cache
from math import comb, isqrt
from pathlib import Path
import hashlib
import json

ROOT = Path(__file__).resolve().parent
EXPECTED = {
    "GOVERNOR_TRANSFER.md": "bfc3ab275889f7eaca99382868782418f8573c6dddb80c1ae25d607b14e2955d",
    "governor_transfer.py": "fe333a827ee5b26df38c28981f3da266a28143e9bb3a53d53eb48ee3960d77e4",
    "finite_height_audit.json": "3ad29b775bad3b40ee4f45369f864d5a46c9fc0ff2035b235271d929b2964f16",
}


def primes_below(limit):
    return [p for p in range(2, limit)
            if all(p % d for d in range(2, isqrt(p)+1))]


def ord_p(n, p):
    assert n > 0
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e


def factorial_order(n, p):
    answer = 0
    power = p
    while power <= n:
        answer += n // power
        power *= p
    return answer


def binomial_order(n, p):
    return factorial_order(2*n, p)-2*factorial_order(n, p)


@lru_cache(None)
def histogram(x, p):
    assert x >= 0
    y = x
    digits = []
    while y:
        y, a = divmod(y, p)
        digits.append(a)
    if not digits:
        digits = [0]
    # (actual addition carry, borrow in X-n, number of prior carries)
    states = {(0, 0, 0): 1}
    for bound_digit in digits:
        nxt = defaultdict(int)
        for (carry, borrow, count), ways in states.items():
            for digit in range(p):
                next_carry = (2*digit+carry)//p
                next_borrow = int(bound_digit-digit-borrow < 0)
                nxt[next_carry, next_borrow, count+next_carry] += ways
        states = nxt
    answer = [0]*(len(digits)+1)
    for (carry, borrow, count), ways in states.items():
        if borrow == 0:
            answer[count] += ways
    assert sum(answer) == x+1
    return tuple(answer)


def interval_histogram(low, high, p):
    a, b = histogram(high, p), histogram(low-1, p)
    answer = [x-(b[i] if i < len(b) else 0) for i,x in enumerate(a)]
    assert min(answer) >= 0 and sum(answer) == high-low+1
    return answer


def residue_count(width, x, p, t):
    period = p**(t+1)
    # Sum separately over the distinct admissible residues, including P<=L.
    return sum((x-r)//period-(width-1-r)//period
               for r in range(min(width,period)))


def exception_bound(width, x):
    local = []
    for p in primes_below(width):
        hist = interval_histogram(width, x, p)
        c = factorial_order(width-1, p)
        candidates = []
        for t in range(len(hist)+1):
            high = residue_count(width,x,p,t)
            low = sum(v for k,v in enumerate(hist) if k<t+c)
            candidates.append((high+low,t,high,low))
        value,t,high,low = min(candidates)
        local.append({"prime":p,"factorial_cost":c,"threshold":t,
                      "high_power_endpoints":high,"low_carry_endpoints":low,
                      "union_bound":value})
    size = x-width+1
    total = sum(r["union_bound"] for r in local)
    return {"width":width,"height":x,"interval_size":size,
            "exception_bound":min(size,total),"uncapped_sum":total,
            "local_records":local}


def run():
    for name, sha in EXPECTED.items():
        assert hashlib.sha256((ROOT/name).read_bytes()).hexdigest() == sha
    direct_histograms = direct_binomial_checks = 0
    for p in [2,3,5,7,11,17]:
        for x in sorted({0,1,p-1,p,p+1,p*p-1,p*p,p*p+1,31,64,127,257}):
            expected = [0]*len(histogram(x,p))
            for n in range(x+1):
                v = ord_p(comb(2*n,n),p)
                assert v == binomial_order(n,p)
                expected[v] += 1
                direct_binomial_checks += 1
            assert tuple(expected) == histogram(x,p)
            direct_histograms += 1
    residue_checks = cost_checks = local_failure_checks = 0
    for width in [1,2,3,6,19]:
        for x in sorted({width,width+1,max(width,32),257}):
            for p in [2,3,5,7,11,17]:
                c = factorial_order(width-1,p)
                for t in range(6):
                    brute = sum(any((n-j)%p**(t+1)==0 for j in range(width))
                                for n in range(width,x+1))
                    assert brute == residue_count(width,x,p,t)
                    residue_checks += 1
                for n in range(width,x+1):
                    values = [ord_p(n-j,p) for j in range(width)]
                    assert sum(values) <= max(values)+c
                    cost_checks += 1
                if p < width:
                    hist = interval_histogram(width,x,p)
                    failures = sum(sum(ord_p(n-j,p) for j in range(width)) >
                                   binomial_order(n,p) for n in range(width,x+1))
                    for t in range(len(hist)+1):
                        bound = residue_count(width,x,p,t)+sum(v for k,v in enumerate(hist) if k<t+c)
                        assert failures <= bound
                        local_failure_checks += 1
    moment_checks = 0
    for p in [2,3,5,7,11,17]:
        for digits in range(1,13):
            hist = histogram(p**digits-1,p)
            scaled_moment = sum(v*2**(digits-k) for k,v in enumerate(hist))
            # 2^D * moment <= 2^D*(5p/6)^D, cleared of denominators.
            assert 3**digits * scaled_moment <= (5*p)**digits
            moment_checks += 1
    original = json.loads((ROOT/'finite_height_audit.json').read_text())
    checked = []
    local_record_checks = 0
    for record in original['height_certificates']:
        result = exception_bound(record['width'],record['height'])
        for key in result:
            assert result[key] == record[key],(record['width'],record['height'],key)
        local_record_checks += len(result['local_records'])
        checked.append(result)
    out = {
        "status":"all_independent_integer_checks_passed","lean_compiled":False,
        "reviewed_source_hashes":EXPECTED,
        "independent_method":"Least-significant-digit DP with actual doubling carry and subtraction borrow for X-n; distinct-residue interval counting.",
        "direct_histogram_cases":direct_histograms,
        "direct_binomial_checks":direct_binomial_checks,
        "residue_interval_checks":residue_checks,
        "window_cost_checks":cost_checks,
        "local_failure_union_bound_checks":local_failure_checks,
        "exact_scaled_moment_checks":moment_checks,
        "large_height_certificates_reproduced":len(checked),
        "prime_local_records_reproduced":local_record_checks,
        "height_certificates":checked,
        "scope":"Exact exception-bound computation only; no lower bound for governor runs, successful endpoint, asymptotic-density existence claim or Lean result."
    }
    target=ROOT/'QUANTITATIVE_GOVERNOR_INDEPENDENT_AUDIT.json'
    target.write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps({k:v for k,v in out.items() if k!='height_certificates'},indent=2))
    print(json.dumps({"width19":[{"height":a['height'],"exception_bound":a['exception_bound']}
          for a in checked if a['width']==19],"output":str(target)},indent=2))


if __name__=='__main__':
    run()
