"""Extend all 25 moving-stripe residual cells by independent prime-order pencils."""
import argparse
from fractions import Fraction
from hashlib import sha256
import json
from math import gcd, isqrt, lcm, prod
from pathlib import Path
import sys


def sieve(n):
    # Factor table for both primality and orders dividing p-1.
    from array import array
    least = array("I", [0]) * (n+1)
    primes = []
    for i in range(2, n+1):
        if least[i]:
            continue
        least[i] = i
        primes.append(i)
        if i*i <= n:
            for j in range(i*i, n+1, i):
                if not least[j]:
                    least[j] = i
    return least, primes


def discrete(base, value, order, p):
    if base == 1:
        assert value != 1
        return -1  # vertical equation t=0
    width = isqrt(order) + 1
    small, element = {}, 1
    for j in range(width):
        small[element] = j
        element = element*base % p
    stride = pow(element,-1,p)
    element = value
    for i in range(width+1):
        if element in small:
            result = (i*width + small[element]) % order
            assert pow(base,result,p) == value
            return result
        element = element*stride % p
    raise AssertionError("prime-order logarithm not found")


def primitive_rows(primes, least, A, L):
    out = {}
    for p in primes:
        if p <= 3 or A % p == 0:
            continue
        a,b = pow(2,288,p),pow(3,720,p)
        factors, rest = [], p-1
        while rest > 1:
            f = least[rest]
            factors.append(f)
            while rest % f == 0:
                rest //= f
        order = p-1
        for f in factors:
            while (order%f == 0 and pow(a,order//f,p) == 1
                   and pow(b,order//f,p) == 1):
                order //= f
        if order < 2 or least[order] != order or L % order == 0:
            continue
        out.setdefault(order,[]).append((p,discrete(a,b,order,p)))
    return out


def strip_old(g,A):
    while (d := gcd(g,A)) > 1:
        g //= d
    return g


def full_gcd_screen(A, primes, cert):
    def common(q):
        x = (1 << (288*q))-1
        return strip_old(gcd(x,pow(3,720*q,x)-1),A)
    assert common(1) == 1
    for q,expected in cert["period_prime_upper_bounds"]:
        rem = common(q)
        upper = 0
        for p in primes:
            if p > 20_000:
                break
            if rem%p == 0:
                upper += 1
                while rem%p == 0:
                    rem //= p
        # Every remaining possible prime has a nontrivial element of order q.
        while rem >= q+1:
            rem //= q+1
            upper += 1
        assert upper == expected and upper < q
    assert [r[0] for r in cert["period_prime_upper_bounds"]] == [p for p in primes if p<=241]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--full-gcd",action="store_true",help="also prove that no fresh single-coordinate cover exists for any prime q<=241")
    args = ap.parse_args()
    if hasattr(sys,"set_int_max_str_digits"):
        sys.set_int_max_str_digits(1_000_000)
    here = Path(__file__).resolve().parent
    read = lambda name: json.loads((here / name).read_text())
    cert = read("stripe-720-common-pencils.json")
    old = read("stripe-720-first-fresh.json")
    tree = read("stripe-720-tree-density.json")
    A,m = int(old["modulus"]),int(old["seed"])
    L = int(read("stripe-720-power-grids.json")["period"])
    assert all(x["anchor"][0]%288 == 267 for x in tree["cases"])
    assert 4320%288 == 0
    least,primes = sieve(cert["prime_cutoff"])
    groups = primitive_rows(primes,least,A,L)
    scaled = int(cert["rounding_denominator"])
    upper = scaled
    check = cert["independent_integer_replay"]
    fine_scale = int(check["denominator"])
    fine_lo = fine_hi = fine_scale
    small_remain = Fraction(1)
    small,chosen,full_table = [],[],[]
    centers = {int(q): tuple(uv) for q,uv in cert["nonzero_centers"].items()}
    assert set(centers) == {41,43,47,53}
    code = sha256()
    for q,rows in sorted(groups.items()):
        by_direction = {}
        for p,d in rows:
            by_direction.setdefault(d,p)
        for d,p in by_direction.items():
            chosen.append(p)
            full_table.append((q,p,d))
            code.update(f"{q} {p} {d}\n".encode("ascii"))
            if q<=cert["small_degree_limit"]:
                small.append([q,p,d])
        hits = 1+len(by_direction)*(q-1)
        assert hits < q*q
        upper = (upper*(q*q-hits)+q*q-1)//(q*q)
        fine_lo = fine_lo*(q*q-hits)//(q*q)
        fine_hi = (fine_hi*(q*q-hits)+q*q-1)//(q*q)
        if q<=cert["small_degree_limit"]:
            small_remain *= Fraction(q*q-hits,q*q)
    assert len(groups) == cert["all_coordinate_count"]
    assert sum(map(len,groups.values())) == cert["enumerated_prime_moduli"]
    assert len(chosen) == len(set(chosen)) == cert["all_primes"]
    assert code.hexdigest() == cert["all_table_sha256"]
    assert small == cert["small_table"] and str(small_remain) == cert["small_remaining_fraction"]
    center_bytes = "".join(f"{q} {s} {v}\n" for q,(s,v) in sorted(centers.items())).encode("ascii")
    assert sha256(center_bytes).hexdigest() == cert["center_sha256"]
    witnesses = {tuple(r["anchor"]): list(map(int,r["witness"][2:])) for r in tree["cases"]}
    witnesses[1131,720] = list(map(int,read("stripe-720-power-grids.json")["repaired_witness"]))
    assert {tuple(a) for a,_ in cert["first_four_witness_hits"]} == set(witnesses)
    points = [((k-267)//288,l//720) for k,l in witnesses.values()]
    diffs = [(u-points[0][0],t-points[0][1]) for u,t in points]
    assert gcd(*(x*v-y*u for x,y in diffs for u,v in diffs)) == 1
    assert strip_old(gcd((1 << 288)-1,3**720-1),A) == 1
    eight = cert["eight_factor_witness_packet"]
    assert len(eight)==len({p for p,v in eight})==8
    assert all(least[p]==p and gcd(p,A)==1 and v%p for p,v in eight)
    for k,l in witnesses.values():
        assert any(pow(2,k,p)*pow(3,l,p)%p == v for p,v in eight)
    assert sum(q<=53 for q,p,d in small) == 22
    for anchor, hit in cert["first_four_witness_hits"]:
        q,p,d = hit
        assert q<=53 and hit in small
        k,l = witnesses[tuple(anchor)]
        s,v = centers[q]
        u,t = (k-267)//288, l//720
        assert (t-v if d == -1 else u-s+d*(t-v))%q == 0
        # The displayed prime really divides the term at the exact exponent pair.
        residue = -pow(pow(2,267+288*s,p)*pow(3,720*v,p),-1,p)%p
        assert (residue*pow(2,k,p)*pow(3,l,p)+1)%p == 0
    assert upper == int(cert["all_remaining_upper_numerator"])
    assert fine_lo == int(check["residual_lower_numerator"])
    assert fine_hi == int(check["residual_upper_numerator"])
    whole = 1 - (1-Fraction(tree["covered_lower_bound"])) * Fraction(upper,scaled)
    assert whole == Fraction(cert["whole_covered_lower_bound"])
    # The new-coordinate pair (0,2) misses every chosen affine line.
    U,T = cert["uncovered_new_coordinates"]
    assert all(((T-centers.get(q,(0,0))[1]) if d == -1 else
                U-centers.get(q,(0,0))[0]+d*(T-centers.get(q,(0,0))[1]))%q
               for q,p,d in full_table)
    assert gcd(prod(groups),L) == 1
    def canonical(cut):
        m1,A1 = m,A
        extra = []
        for q,p,d in full_table:
            if q>cut:
                break
            if q not in centers:
                extra.append(p)
                continue
            s,v = centers[q]
            coefficient = pow(2,267+288*s,p)*pow(3,720*v,p)%p
            m1 += A1*((-pow(coefficient,-1,p)-m1)*pow(A1,-1,p)%p)
            A1 *= p
        if extra:
            mod = prod(extra)
            c = 1 << 267
            residue = (mod*pow(mod,-1,c)-1)//c
            m1 = residue + mod*((m1-residue)*pow(mod,-1,A1)%A1)
            A1 *= mod
            assert (c*m1+1)%mod == 0
        assert m1%A == m and m1>max(chosen) and 0<m1<A1
        result = cert["canonical_progressions"][str(cut)]
        for key,value in (("residue",m1),("modulus",A1)):
            digits = str(value)
            assert len(digits)==result[key+"_digits"]
            assert sha256(digits.encode()).hexdigest()==result[key+"_sha256"]
    for cut in (53,251,1_000_000):
        canonical(cut)
    if args.full_gcd:
        full_gcd_screen(A,primes,cert)
    print("Fresh prime factors, independent coordinates:",len(chosen),len(groups))
    print("Compact packet and exact relative gain:",len(small),1-small_remain)
    print("Guaranteed recovered fraction of every remaining cell:",1-upper/scaled)
    print("Guaranteed full-stripe coverage:",whole)
    print("Full gcd single-period exclusion replayed:",args.full_gcd)


if __name__ == "__main__":
    main()
