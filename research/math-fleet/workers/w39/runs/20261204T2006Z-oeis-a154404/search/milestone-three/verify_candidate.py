"""Independent enumerator and divisor-certificate verifier for Hou–Zeng candidates.

Usage: python verify_candidate.py check N, certificate N OUT.json, audit OUT.json,
or test ./exceptional_search. Certificate generation uses factorint for the
composite witnesses. Certificate auditing needs only integer arithmetic and
a separate primality test for the residuals recorded as prime.
"""
import argparse
import json
from math import comb
from pathlib import Path
from random import Random
import subprocess
from sympy import factorint, isprime

LIMIT = (1 << 64) - 1


def fib_pair(n):
    if n == 0:
        return 0, 1
    a, b = fib_pair(n // 2)
    c = a * (2*b-a)
    d = a*a + b*b
    return (d, c+d) if n % 2 else (c, d)


def sums(n):
    if not 0 <= n <= LIMIT:
        raise ValueError("expected unsigned 64-bit input")
    f = set()
    k = 1
    while (v := fib_pair(k)[0]) <= n-3:
        f.add(v)
        k += 1
    cat = set()
    j = 0
    while (v := comb(2*j, j)//(j+1)) <= n-3:
        cat.add(v)
        j += 1
    return sorted({a+b for a in f for b in cat if a+b <= n-3})


def classify(n):
    candidates = sums(n)
    return {"n":n, "valid_distinct_offsets":len(candidates),
            "odd_primes":[n-x for x in candidates if (n-x)%2 and isprime(n-x)]}


def certificate(n):
    rows = []
    for shift in sums(n):
        rem = n-shift
        if isprime(rem):
            rows.append([shift, "prime"])
        else:
            divisor = 2 if rem % 2 == 0 else min(factorint(rem))
            rows.append([shift, int(divisor)])
    return {"n": n, "offset_certificate":rows}


def audit(cert):
    n = cert["n"]
    rows = cert["offset_certificate"]
    if [s for s, evidence in rows] != sums(n):
        raise ValueError("offset omission, duplication or mismatch")
    prime_values = []
    for s, evidence in rows:
        r = n-s
        if evidence == "prime":
            if r % 2 == 0 or not isprime(r):
                raise ValueError("invalid prime")
            prime_values.append(r)
        elif type(evidence) is not int or not 1 < evidence < r or r % evidence:
            raise ValueError("invalid proper divisor")
    return {"n":n, "checked_offsets":len(rows), "prime_residuals":prime_values,
            "counterexample":n>4 and not prime_values}


def tests(exe):
    rng = Random(154404)
    ns = list(range(5,201)) + [52501220711815,63152599458985,LIMIT,LIMIT-58]
    ns.extend(rng.randrange(50000000000000,10**15) for _ in range(20))
    for n in ns:
        a = classify(n)
        b = json.loads(subprocess.check_output([exe,"count",str(n)]))
        assert b["odd_primes"] == a["odd_primes"], n
    primes = [0,1,2,3,4,5,341550071728321,3825123056546413051,LIMIT,LIMIT-58]
    primes.extend(rng.randrange(LIMIT+1) for _ in range(100))
    for n in primes:
        t = int(subprocess.check_output([exe,"prime",str(n)], text=True))
        assert t == isprime(n), n
    for n in (0,1,4,5,10,60,87):
        c = audit(certificate(n))
        assert c["prime_residuals"] == classify(n)["odd_primes"]
    print(json.dumps({"matched_exact_offset_sets_and_prime_lists":len(ns),
                      "matched_primality_tests":len(primes),"certificate_roundtrips":7}))


def main():
    parser = argparse.ArgumentParser()
    ops = parser.add_subparsers(dest="cmd", required=True)
    ops.add_parser("check").add_argument("n", type=int)
    c = ops.add_parser("certificate")
    c.add_argument("n",type=int)
    c.add_argument("file",type=Path)
    ops.add_parser("audit").add_argument("file",type=Path)
    ops.add_parser("test").add_argument("exe")
    args = parser.parse_args()
    if args.cmd == "check":
        print(json.dumps(classify(args.n)))
    elif args.cmd == "certificate":
        c = certificate(args.n)
        summary = audit(c)
        args.file.write_text(json.dumps(c,separators=(",",":"))+"\n")
        print(json.dumps(summary))
    elif args.cmd == "audit":
        print(json.dumps(audit(json.loads(args.file.read_text()))))
    else:
        tests(args.exe)


if __name__ == "__main__":
    main()
