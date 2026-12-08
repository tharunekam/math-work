"""Find and independently replay same-shell cubic-order and Fibonacci certificates."""
import argparse
import json
import math
import pathlib
import sys

import gmpy2 as g

if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)
here = pathlib.Path(__file__).resolve().parent
cfg = json.loads((here / "progressions.json").read_text())
m = g.mpz(cfg["root"]["n"])
C = m * m
F = g.mpz(cfg["F"])
ell = cfg["ell"]
step = g.mpz(cfg["step"])
out = pathlib.Path("result")
out.mkdir(exist_ok=True)


def primes_up_to(n):
    keep = bytearray(b"\1") * (n + 1)
    keep[:2] = b"\0\0"
    for i in range(2, math.isqrt(n) + 1):
        if keep[i]:
            keep[i*i::i] = bytes((n - i*i)//i + 1)
    return [i for i in range(2, n + 1) if keep[i]]


def discr(p):
    s, r = divmod((p - 1) // F, F)
    D = r*r - 4*s
    j = g.isqrt(max(D, 0))
    return D, j


def prime_check(p, a):
    assert F == ell**cfg["exponent"] and ell == 1117 and ell in primes_up_to(1117)
    assert 1 < p < F**3 and (p-1) % F == 0
    assert g.powmod(a, p-1, p) == 1 and g.gcd(g.powmod(a, (p-1)//ell, p)-1, p) == 1
    D, j = discr(p)
    assert D < 0 or j*j < D < (j+1)**2
    return j


def check_root():
    row = cfg["root"]
    E = int(row["ell"])
    G = g.mpz(E)**row["e"]
    assert E in (2, 3) and G*G > m and m == G*g.mpz(row["k"])+1
    a = int(row["base"])
    assert g.powmod(a,m-1,m) == 1 and g.gcd(g.powmod(a,(m-1)//E,m)-1,m) == 1


def candidate_indices(first, limit, small_primes):
    ok = bytearray(b"\1") * limit
    for l in small_primes:
        x, y = int(first % l), int(step % l)
        if y == 0:
            assert x != 0
            continue
        t = (-x * pow(y, -1, l)) % l
        if t < limit:
            ok[t::l] = bytes((limit-1-t)//l + 1)
    return (i for i, enabled in enumerate(ok) if enabled)


def check_small(d, B, presieve):
    p = B+d
    assert C < B < C+m//10**20 and B < (m+1)**2
    assert (B-C) % g.lcm(1, 2) == 0
    q_release = dict(cfg["least"])[d]
    bound = min(1109, q_release - 1) if q_release else 1109
    assert all((B-C)%i == 0 for i in range(1,bound+1))
    matches = []
    for u, q in cfg["least"]:
        if u == d:
            continue
        if q is None:
            if g.powmod(2, B+u-1, B+u) == 1:
                return None
        else:
            first = next((l for l in presieve if (B+u)%l == 0), None)
            if first != q or (B+u)%(q*q) == 0:
                return None
            assert (C+u)%q == 0 and (C+u)%(q*q) != 0
            matches.append([u,q])
    Fibs = [0, 1]
    while Fibs[-1] < 9000:
        Fibs.append(Fibs[-1]+Fibs[-2])
    designated = set(dict(cfg["least"]))
    divisors = dict(cfg["small"])
    hits = []
    for h in (3,11,27):
        for i in range(2,len(Fibs)):
            for j in range(2,len(Fibs)):
                u = Fibs[i]+Fibs[j]**2
                if u >= 9000 or u%2 == 0:
                    continue
                a = h-u
                if a == d:
                    hits.append([h,i,j])
                    assert p+u == B+h
                elif a and a not in designated:
                    q = divisors[a]
                    assert 1 < q < B+a and (B+a)%q == 0
    assert hits and (B < C or B > C)
    if g.powmod(2, B-1, B) == 1:
        return None
    return {"common_local_cutoff":bound, "shared_exact_least_factors":matches, "positive_labels":hits}


def axis_remainders(B):
    fib = [g.mpz(0),g.mpz(1)]
    while fib[-1] < B+50:
        fib.append(fib[-1]+fib[-2])
    # Precompute small-divisor coverage of all eight lines without performing
    # thousands of large divisions per Fibonacci index.
    rows = []
    for sq, h in cfg["seed_lines"]:
        ds = []
        for i in range(2,len(fib)):
            v = fib[i]**2 if sq else fib[i]
            if v > B+h-3:
                break
            d = h-v
            if d and (B+d)%2:
                ds.append(i)
        rows.append([sq,h,ds])
    total = sum(len(r[2]) for r in rows)
    for q, _ in cfg["moduli"]:
        if not any(row[2] for row in rows):
            break
        a, b = 0, 1
        rem = [0,1]
        for i in range(2,len(fib)):
            a,b=b,(a+b)%q
            rem.append(b)
        z = int(B%q)
        for sq,h,indices in rows:
            indices[:] = [i for i in indices if (z+h-(rem[i]**2 if sq else rem[i]))%q != 0
                           or B+h-(fib[i]**2 if sq else fib[i]) == q]
    survivors = set(g.mpz(d) for d in cfg["extra_displacements"] if d)
    for sq,h,ids in rows:
        for i in ids:
            survivors.add(h-(fib[i]**2 if sq else fib[i]))
    return total, sorted(survivors)


def geometry(B):
    total, survivors = axis_remainders(B)
    primorial = g.primorial(20000)
    witnesses = []
    for d in survivors:
        v = B+d
        a = g.gcd(v, primorial)
        if 1 < a < v:
            witnesses.append(["divisor",str(a)])
            continue
        for a in (2,3,5,7):
            if g.powmod(a, v-1, v) != 1:
                witnesses.append(["fermat",a])
                break
        else:
            return None
    return {"line_events":total,"indexed_separately_checked_events":len(survivors),"witnesses":witnesses}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("group", type=int)
    args = parser.parse_args()
    check_root()
    big_primes = primes_up_to(300000)
    small = [q for q in big_primes if q <= 1109]
    for ordinal,c in enumerate(cfg["cases"]):
        if ordinal%7 != args.group:
            continue
        d = c["d"]
        first = g.mpz(c["first_p"])
        found = False
        for k in candidate_indices(first, min(5000000,int(c["slots"])), big_primes):
            p = first + step*k
            if not g.is_prime(p,16):
                continue
            D,j = discr(p)
            if D >= 0 and j*j == D:
                continue
            for a in range(2,65):
                if g.gcd(g.powmod(a,(p-1)//ell,p)-1,p) == 1:
                    break
            else:
                continue
            j = prime_check(p,a)
            B = p-d
            facts = check_small(d,B,small)
            if facts is None:
                continue
            receipt = {"p":str(p),"B":str(B),"displacement":d,"step_index":k,"base":a,
                       "discriminant_sqrt":str(j),"shell_offset":str(B-C),**facts}
            name = out / ("same-shell-"+str(d))
            if not name.with_suffix(".local.json").exists():
                name.with_suffix(".local.json").write_text(json.dumps(receipt)+"\n")
                print(d, "cubic verified; whole small fiber checked; within shell",k,flush=True)
            detail = geometry(B)
            if detail is None:
                continue
            receipt["geometry"] = detail
            name.with_suffix(".global.json").write_text(json.dumps(receipt)+"\n")
            print(d,"complete unrestricted axis and intersection check",detail["line_events"],flush=True)
            found = True
            break
        if not found:
            raise RuntimeError(("no fully checked center in configured prefix",d))


if __name__ == "__main__":
    main()
