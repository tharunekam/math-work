"""Independent CRT construction and arithmetic audit; no Lean verdict.

Does not import the author's constructor. CRT is formed by the direct sum
formula, the second congruence is solved as v=1+P^D*t, and the least admissible
lift is selected by an exact floor formula.
"""
from itertools import combinations
from math import comb, gcd, prod
from pathlib import Path
import hashlib
import json

ROOT = Path(__file__).resolve().parent
NOTE_SHA256 = "61123db16f2e24d164b0665cc8dc6415bc0add41504e24c85b8be4349f35f7f5"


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
    return factorial_order(2 * n, p) - 2 * factorial_order(n, p)


def carry_count(n, p):
    count = 0
    carry = 0
    while n > 0 or carry > 0:
        digit = n % p
        n //= p
        carry = (2 * digit + carry) // p
        count += carry
    return count


def direct_crt(pairs):
    modulus = prod(m for _, m in pairs)
    residue = sum(a * (modulus // m) * pow(modulus // m, -1, m)
                  for a, m in pairs) % modulus
    assert all(residue % m == a % m for a, m in pairs)
    return residue, modulus


def construct_and_check(selected, p, deficit, threshold):
    assert p not in selected and p >= 11 and deficit >= 1
    pairs = [(1, 2), (1, 9), (76, 125)] + [(1, q) for q in selected if q >= 7]
    b, modulus = direct_crt(pairs)
    pd = p ** deficit
    period = pd * modulus
    u = 1
    r = 0
    while u <= max(threshold, 40 * period):
        u *= p
        r += 1
    residue_t = ((b * pow(u, -1, modulus) - 1) * pow(pd, -1, modulus)) % modulus
    v0 = 1 + pd * residue_t
    lift = (5 * u - 8 * v0) // (8 * period) + 1
    v = v0 + lift * period
    assert 5 * u < 8 * v and 10 * v < 7 * u
    assert (u * v - b) % modulus == 0
    assert v % pd == 1 and v % 2 == 1 and gcd(u, v) == 1
    assert r > deficit
    x = u * v
    n = 4 * x ** 4 + 1
    assert n > threshold and x >= 4 and n >= 3
    blocks = [2*x*x - 2*x + 1, 2*x*x + 2*x + 1,
              4, u**4, v**4, 2*x*x - 1, 2*x*x + 1]
    assert blocks[0] * blocks[1] == n
    assert prod(blocks[2:5]) == n - 1
    assert prod(blocks[5:]) == n - 2
    assert prod(blocks) == n * (n - 1) * (n - 2)
    assert all(gcd(a, c) == 1 for a, c in combinations(blocks, 2))
    assert all(a*a < 2*n for a in blocks)
    assert 2*n - blocks[1]**2 == (x-3)*(4*x**3+4*x*x+4*x+8)+25
    assert n % 8 == 5 and n % 9 == 5 and n % 125 == 80
    for q in set(selected) | {2, 3, 5}:
        cost = sum(ord_p(n-j, q) for j in range(3))
        paid = binomial_order(n, q)
        assert paid == carry_count(n, q)
        assert cost <= paid
        if q in {2, 3, 5}:
            assert cost == {2: 2, 3: 1, 5: 1}[q]
        else:
            assert cost == 0
    exponent = 4*r
    quotient = 4*v**4
    assert n == p**exponent * quotient + 1
    assert quotient < p**exponent and quotient % pd == 4
    assert sum(ord_p(n-j, p) for j in range(3)) == exponent
    paid = binomial_order(n, p)
    assert paid == binomial_order(quotient, p)
    assert paid == carry_count(n, p) == carry_count(quotient, p)
    assert paid <= exponent - deficit
    assert p**(2*exponent) < 2*n and n < p**(2*exponent)
    # Height bound following the least chosen r, even when B dominates.
    bound = max(threshold, 40*period)
    assert u <= p*bound and n < (p*bound)**8
    return {"selected": selected, "P": p, "D": deficit, "B": threshold,
            "r": r, "digits_n": len(str(n)), "window_P_exponent": exponent,
            "binomial_P_exponent": paid, "deficit": exponent-paid}


def trial_factor(n):
    factors = {}
    p = 2
    while p*p <= n:
        while n % p == 0:
            factors[p] = factors.get(p, 0) + 1
            n //= p
        p += 1
    if n > 1:
        factors[n] = factors.get(n, 0) + 1
    return factors


def run():
    assert hashlib.sha256((ROOT/'SMOOTH_COUNTERFAMILY.md').read_bytes()).hexdigest() == NOTE_SHA256
    selected_sets = [[], [2], [3], [5], [7], [2,3,5,7], [2,7,13,19,47],
                     [2,3,5,7,11,13,17,19,23,29,31,37,41,43]]
    examples = []
    for selected in selected_sets:
        for p in [11, 17, 47]:
            if p in selected:
                continue
            for deficit in [1, 2, 5, 12]:
                for threshold in [0, 10**80]:
                    examples.append(construct_and_check(selected,p,deficit,threshold))
    exact_binomial_cases = 0
    for n in range(201):
        c = comb(2*n,n)
        for p in [2,3,5,7,11,13,17,19,23,29,31]:
            assert ord_p(c,p) == binomial_order(n,p) == carry_count(n,p)
            exact_binomial_cases += 1
    n = 4*15**4+1
    factors = {n-j: trial_factor(n-j) for j in range(3)}
    combined = {}
    for fs in factors.values():
        for p,e in fs.items():
            combined[p] = combined.get(p,0)+e
    assert all(p**(2*e) < 2*n for p,e in combined.items())
    assert combined[421] == 1 and binomial_order(n,421) == 0
    result = {
        "status": "all_independent_integer_checks_passed", "lean_compiled": False,
        "note_sha256": NOTE_SHA256,
        "construction_cases": len(examples),
        "construction_scope": "Arbitrary finite selected sets, including primes above P; deficits 1,2,5,12; thresholds 0 and 10^80.",
        "all_examples": examples,
        "exact_small_binomial_crosschecks": exact_binomial_cases,
        "independently_factored_prototype": {"n":n, "factorizations":factors,
             "whole_window_prime_power_square_bounds_pass":True,
             "unpaid_prime":421, "unpaid_deficit":1},
        "limitations": "Finite evidence supplements the reviewed universal argument; no kernel check or catalog closure."
    }
    output = ROOT/'SMOOTH_COUNTERFAMILY_INDEPENDENT_AUDIT.json'
    output.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({"status":result["status"],"construction_cases":len(examples),
          "exact_binomial_crosschecks":exact_binomial_cases,
          "n_digits_range":[min(x['digits_n'] for x in examples),max(x['digits_n'] for x in examples)],
          "deficit_range":[min(x['deficit'] for x in examples),max(x['deficit'] for x in examples)],
          "path":str(output)},indent=2))


if __name__ == "__main__":
    run()
