"""Verify the width certificates and recompute every needed periodic residue independently."""
import argparse
import json
from math import gcd, isqrt, prod
from pathlib import Path


def reject_unless(condition):
    if not condition:
        raise ValueError("certificate check failed")


def factors(raw):
    result = {int(p): int(e) for p, e in raw.items()}
    reject_unless(all(p > 1 and e > 0 for p, e in result.items()))
    return result


def main(path):
    inputs = json.loads(path.read_text())
    known = {2}
    for p, record in sorted((int(k), v) for k, v in inputs["primes"].items()):
        ff = factors(record["p_minus_one"])
        g = record["generator"]
        reject_unless(set(ff) <= known and prod(q**e for q, e in ff.items()) == p - 1)
        reject_unless(pow(g, p-1, p) == 1)
        reject_unless(all(gcd(pow(g, (p-1)//q, p)-1, p) == 1 for q in ff))
        known.add(p)
    cases = inputs["widths"]
    reject_unless(set(range(1, 61)) <= {int(w) for w in cases})
    cs = set()
    max_cs = {}
    for w in range(1, 61):
        r = cases[str(w)]
        ff = factors(r["factorization"])
        reject_unless(set(ff) <= known and prod(p**e for p, e in ff.items()) == 10**w - 1)
        bound = prod(p**(e//2) for p,e in ff.items())
        reject_unless(bound == r["max_c"])
        max_cs[w] = bound
        cs.update(c for c in range(1, bound + 1) if bound % c == 0)
    result = {}
    for c in sorted(cs - {1}):
        mod = c*c
        # Every reduced numerator, including repetitions, rather than one representative per orbit.
        good, zero = 0, 0
        for a in range(1, mod):
            if gcd(a,c) != 1:
                continue
            r = start = 5*a*a % mod
            word = []
            while True:
                d, r = divmod(10*r,mod)
                word.append(d)
                if r == start:
                    break
            digits = [abs(word[i]-word[i-1]) for i in range(len(word))]
            B = 0
            for d in digits:
                B = 10*B+d
            M = 10**len(digits)-1
            den = M//gcd(M,B)
            if isqrt(den)**2 == den:
                good += 1
                zero += B == 0
        result[c] = {"passes": good, "zero_images": zero}
    print(json.dumps({"verified_primes_including_two":len(known), "widths":60,
                      "nondefault_maxima":{w:c for w,c in max_cs.items() if c != 3},
                      "cyclic_results_by_reduced_numerator":result},indent=2))


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("certificate",type=Path)
    main(p.parse_args().certificate)
