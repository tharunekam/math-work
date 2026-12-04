"""Read the emitted Lean rows and Lucas equations without importing their generators."""

import argparse
import ast
import hashlib
import json
from math import comb, isqrt, prod
from pathlib import Path
import re


def audit(upper, exact):
    u, e = upper.read_text(), exact.read_text()
    n, bound = map(int, re.search(r"theorem count_le : a (\d+) ≤ (\d+)", u).groups())
    S = int(re.search(rf"have hF : {n} < Nat.fib (\d+)", u)[1])
    T = int(re.search(rf"have hC : {n} < catalan (\d+)", u)[1])
    exceptional = set(ast.literal_eval(re.search(r"private def exceptions .* := (\[.*\])", u)[1]))
    rows = {int(i): ast.literal_eval(values) for i, values in
            re.findall(r"private def row(\d+) : List ℕ := (\[.*\])", u)}
    assert len(exceptional) == bound and set(rows) == set(range(2, S))
    fibs = [0, 1]
    for _ in range(2, S + 1):
        fibs.append(fibs[-1] + fibs[-2])
    cats = [comb(2*t, t)//(t+1) for t in range(T+1)]
    assert fibs[S-1] <= n < fibs[S] and cats[T-1] <= n < cats[T]
    pairs = set()
    for s, row in rows.items():
        assert len(row) == T
        for t in range(1, T):
            r = max(0, n - fibs[s] - cats[t])
            d = row[t]
            if r < 3 or (s, t) in exceptional:
                continue
            assert 2 <= d < r and r % d == 0
            pairs.add((s,t))

    small = set(map(int, re.findall(r"private theorem prime(\d+) : Nat.Prime \d+ := by norm_num", e)))
    for q in small:
        assert q >= 2 and all(q % i for i in range(2, isqrt(q)+1))
    powers = {}
    for p,q,g,m,exp,v,steps in re.findall(
            r"private theorem power(\d+)_(\d+) : \((\d+) : ZMod (\d+)\) \^ (\d+) = \((\d+) : ℕ\) := by\n"
            r"  let steps : List \(Bool × ℕ\) := (\[.*\])", e):
        p,q,g,m,exp,v = map(int, (p,q,g,m,exp,v))
        assert m == p and exp == (p-1)//q
        x = 1
        exponent = 0
        chain = re.findall(r"\((true|false), (\d+)\)", steps)
        for bit, value in chain:
            flag = bit == "true"
            exponent = 2*exponent+int(flag)
            x = x*x*(g if flag else 1) % p
            assert x == int(value)
        assert exponent == exp and x == v
        powers[p,q] = (g,x,len(chain))
    checked = set(small)
    for p,g,divs in re.findall(r"\ntheorem prime(\d+) : Nat.Prime \d+ := by\n"
            r"  apply lucas_primality \d+ \((\d+) : ZMod \d+\) power\d+_1\n"
            r"  intro q hq hd\n  change q ∣ (.*) at hd",e):
        p,g = int(p),int(g)
        ds=list(map(int,re.findall(r"\d+",divs)))
        assert prod(ds) == p-1 and set(ds)<=checked
        assert powers[p,1][:2] == (g,1)
        assert all(powers[p,q][0]==g and powers[p,q][1] != 1 for q in set(ds))
        checked.add(p)
    triples = {(n-fibs[s]-cats[t],s,t) for s,t in exceptional}
    input_hits = set(tuple(map(int,x)) for x in re.findall(r"\((\d+), (\d+), (\d+)\)",
                        re.search(r"let hits .* := (.*)",e)[1]))
    assert input_hits == triples and all(p in checked and p % 2 for p, s, t in triples)
    return {"n":n,"bound":bound,"fib_cutoff":S,"catalan_cutoff":T,"proper_factor_pairs":len(pairs),
            "pratt_prime_count":len(checked-small),"small_prime_count":len(small),"power_chains":len(powers),
            "verified_modular_steps":sum(x[2] for x in powers.values()),
            "witnesses":sorted(triples),"upper_sha256":hashlib.sha256(upper.read_bytes()).hexdigest(),
            "exact_sha256":hashlib.sha256(exact.read_bytes()).hexdigest()}


if __name__ == "__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("pairs",nargs="+",type=Path)
    args=ap.parse_args()
    if len(args.pairs)%2: ap.error("provide upper / exact path pairs")
    print(json.dumps([audit(upper,exact) for upper,exact in zip(args.pairs[::2],args.pairs[1::2])],indent=2))
