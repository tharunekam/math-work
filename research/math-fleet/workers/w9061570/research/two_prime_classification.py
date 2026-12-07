"""Complete arithmetic classification of fixed points having precisely two distinct primes."""
import json
from math import gcd, isqrt
from sympy import factorint, n_order, primerange

CONSTANT = 1500


def order_search(base, target, d):
    order = int(n_order(base, d))
    width = isqrt(order) + 1
    powers = {}
    v = 1
    for i in range(width):
        if v not in powers:
            powers[v] = i
        v = v*base % d
    giant_inv = pow(pow(base, width, d), -1, d)
    v = target
    for k in range((order + width - 1) // width):
        j = powers.get(v)
        if j is not None and k*width+j < order:
            length = k*width+j
            assert pow(base, length, d) == target
            return length, order
        v = v*giant_inv % d
    return None, order


def main():
    primes = list(primerange(2, 2*CONSTANT))
    rows = []
    screened = modular = no_log = quadratic = quadratic_kept = 0
    multi_hits = []
    for q in primes:
        for b in range(2, 32):
            if q**(b-1) >= CONSTANT*b:
                break
            for p in primes:
                if p >= q:
                    break
                for a in range(1, 32):
                    if p**(a-1)*q**(b-1) >= CONSTANT*a*b:
                        break
                    quadratic += 1
                    n = p**a*q**b
                    if n % 10 != b % 10:
                        continue
                    quadratic_kept += 1
                    if str(n) == f"{p}{a}{q}{b}":
                        multi_hits.append([p,a,q,b,n])
    for p in primes:
        if p in [2,5]:
            continue
        for a in range(2,32):
            if p**(a-1) >= CONSTANT*a:
                break
            f, c = p**a, int(f"{p}{a}")
            d = f-10
            if not 10*c < d <= 100*c:
                continue
            screened += 1
            if gcd(10*c, d) != 1:
                continue
            modular += 1
            length, period = order_search(10, (-pow(10*c, -1, d))%d, d)
            if length is None:
                no_log += 1
                continue
            while length == 0 or ((10*c*10**length+1)//d <= p if length <= 6 else False):
                length += period
            assert (10*c*pow(10,length,d)+1)%d == 0
            assert pow(10,period,d) == 1
            assert all(pow(10,period//t,d)!=1 for t in factorint(period))
            rows.append({"p":p,"a":a,"F":f,"C":c,"denominator":d,"first_length":length,"period":period})
    assert 2**30 >= CONSTANT*31
    print(json.dumps({"strict_ratio_bound":CONSTANT, "q_multiple_tests":quadratic,
        "q_multiple_matching_last_digit":quadratic_kept, "q_multiple_fixed_points":multi_hits,
        "q_simple_ratio_prefixes":screened,"q_simple_invertible_prefixes":modular,
        "q_simple_no_discrete_log":no_log,"q_simple_progressions":rows},sort_keys=True))


if __name__ == "__main__":
    main()
