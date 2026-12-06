"""Certify the finite Thue reduction for the B=6 linear section."""
from fractions import Fraction
from itertools import product
from math import gcd, isqrt, prod
from pathlib import Path
import json
import subprocess
import sys


def form(p, v):
    return (p**4 + 396*p**3*v + 12078*p*p*v*v
            - 352836*p*v**3 - 8405991*v**4)


def check_irreducible_mod_five():
    coefficients = [-8405991, -352836, 12078, 396, 1]
    for degree in (1, 2):
        for tail in product(range(5), repeat=degree):
            divisor = [*tail, 1]
            rem = [a % 5 for a in coefficients]
            for i in range(4, degree - 1, -1):
                lead = rem[i]
                for j, a in enumerate(divisor):
                    rem[i - degree + j] = (rem[i - degree + j] - lead*a) % 5
            assert any(rem[:degree]), (divisor, rem)


def lifts(p, v, n):
    if v <= 0 or gcd(p, 3*v) != 1:
        return []
    A, B = 165*v*v - p*p, 6*v*(3*p + 121*v)
    h = gcd(A, B)
    assert A*A - 22*A*B - 11*B*B == n
    candidates = []
    for k in (-2, -1, 1, 2):
        if (2*h)**2 != n*k*k:
            continue
        a, b = k*(A//h), k*(B//h)
        assert a*a - 22*a*b - 11*b*b == 4
        if (a-b) % 2:
            continue
        w = (3*a + Fraction(p*b, 3*v))/2
        if w.denominator != 1 or w <= 3:
            continue
        w = int(w)
        if (w*w-9) % 64:
            continue
        t = (a*a + 11*b*b)//4
        assert 3*w*w == 16*t+11
        z2, rem = divmod(12*t*t-1, 11)
        if rem or z2 < 0 or isqrt(z2)**2 != z2:
            continue
        coefficient = 3*((w*w-9)//64)
        c = 576*coefficient**3 + 432*coefficient**2 + 105*coefficient + 8
        for x in (3, 4, 6, 24*coefficient+10):
            y2 = (1+8*x)*(1+coefficient*x)*(1+c*x)
            assert isqrt(y2)**2 == y2
        candidates.append(dict(w=w, t=t, z=isqrt(z2), b=coefficient))
    return candidates


def main():
    check_irreducible_mod_five()
    hs = sorted(prod(xs) for xs in product((1, 4), (1, 11), (1, 13), (1, 23)))
    targets = sorted({(m*h)**2 for h in hs for m in (1, 2)})
    assert len(hs) == 16 and len(targets) == 32
    lines = [
        'print("VERSION ",version());',
        'P=x^4+396*x^3+12078*x^2-352836*x-8405991;',
        'T=thueinit(P,1);',
        'N=' + str(targets) + ';',
        'for(i=1,#N,S=thue(T,N[i]);print("ROW ",N[i]," ",S));',
        'print("COMPLETE ",#N);',
        'quit',
    ]
    outdir = Path(sys.argv[1] if len(sys.argv) > 1 else "results")
    outdir.mkdir(exist_ok=True, parents=True)
    gp = "\n".join(lines) + "\n"
    (outdir/"descent.gp").write_text(gp, encoding="ascii")
    run = subprocess.run(["gp", "-f", "-q", "-s", "256000000"],
                         input=gp, capture_output=True, text=True, timeout=2400)
    (outdir/"gp.stdout").write_text(run.stdout, encoding="utf-8")
    (outdir/"gp.stderr").write_text(run.stderr, encoding="utf-8")
    print(run.stdout, flush=True)
    if run.stderr.strip():
        print(run.stderr, file=sys.stderr)
    run.check_returncode()
    assert "***" not in run.stdout + run.stderr
    rows = run.stdout.strip().splitlines()
    assert rows[0].startswith("VERSION ") and rows[-1] == "COMPLETE 32"
    assert len(rows) == 34
    solutions, surviving = {}, []
    for n, line in zip(targets, rows[1:-1], strict=True):
        prefix, actual, payload = line.split(" ", 2)
        assert prefix == "ROW" and int(actual) == n
        pairs = json.loads(payload)
        assert len({tuple(pair) for pair in pairs}) == len(pairs)
        for p, v in pairs:
            assert type(p) is int and type(v) is int and form(p, v) == n
            surviving.extend(lifts(p, v, n))
        solutions[n] = pairs
    assert [-1, 0] in solutions[1] and [1, 0] in solutions[1]
    receipt = dict(pari=rows[0][8:], thueinit_flag=1, solutions=solutions,
                   targets=len(targets), pairs=sum(map(len, solutions.values())),
                   positive_admissible=surviving, exceptional_w=[3])
    (outdir/"result.json").write_text(json.dumps(receipt, indent=2)+"\n", encoding="utf-8")
    print("VERIFIED", json.dumps({k:v for k,v in receipt.items() if k != "solutions"}))


if __name__ == "__main__":
    main()
