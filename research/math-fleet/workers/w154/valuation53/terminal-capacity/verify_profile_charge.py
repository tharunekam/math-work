"""Independently verify the four terminal-capacity bounds for either certified endpoint."""
from bisect import bisect_right
from fractions import Fraction
from functools import lru_cache
from hashlib import sha256
from math import gcd, prod
from pathlib import Path
from ctypes import CDLL, c_char_p, c_int
import sys
import argparse
import json
from check_terminal_bounds import read_pairs
from verify_core_terminal_reach import coefficients, probable
from verify_terminal_reachability import can_be_binary_root

BASE = {3, 5, 7, 13, 127, 211, 421}
EXTRAS = [(3301,8191,16381,26407),(3391,6781,13567,53887),
          (3391,8191,13567,16381),(3391,8191,13567,27127)]
ENDPOINTS = {2054: (1284, 2125549, 41), 2058: (1287, 2134515, 51)}

def demand(condition, detail):
    if not condition:
        raise ValueError(detail)

def log53(x):
    d = 0
    while x >= 53:
        x //= 53
        d += 1
    return d

def v53(x):
    d = 0
    while x % 53 == 0:
        x //= 53
        d += 1
    return d

def gmp_filter(library):
    test = CDLL(str(library.resolve())).profile_possible_prime
    test.argtypes, test.restype = [c_char_p], c_int

    def check(n):
        value = test(str(n).encode("ascii"))
        if value < 0:
            raise ValueError("Invalid GMP input")
        return value > 0

    return check


def run(enclosing, profiles, losses, prime_test=probable, progress=False):
    prof = [json.loads(s) for s in profiles.read_text().splitlines()]
    demand(len(prof)==4, "profile count")
    bits = prof[0]["bits"]
    count_expected, binary_expected, radius = ENDPOINTS[bits]
    pairs, _, digest = read_pairs(enclosing)
    demand(digest == "16e4f9c53501624b63e19f300e9aba64126bd9fae6ff14115bb4be1524492c31", digest)
    M = 1 << bits
    within = [(u,v,(53**v << u)-1) for u,v in pairs if (53**v << u) <= M]
    demand(len(within) == count_expected, "coordinate count")
    A = sum(bits-1-((t-1).bit_length()-1)+u for u,v,t in within)
    demand(A == binary_expected, "binary bound")
    retained = {(u,v):t for u,v,t in within if t==3 or pow(3,t-1,t)==1}
    lost = [tuple(map(int, s.split())) for s in losses.read_text().splitlines()]
    demand(len(lost) == len({(u,v) for u,v,_ in lost}), "duplicate top losses")
    results = []
    # The companion independent GMP program verifies the impossibility of every
    # last-charge allocation in the exact file supplied as losses.
    for data, extra in zip(prof, EXTRAS):
        demand(data["bits"]==bits and data["radius"]==radius and tuple(data["extra"])==extra, extra)
        core = BASE | set(extra)
        spent = {5} | {p for p in core if any((q+1)%p==0 for q in core)}
        demand(set(data["spent"]) == spent, "spent ordinary primes")
        weight = prod(Fraction(p+1,p) for p in core)
        minimum = weight / (2-weight)
        def extra_budget(t):
            return log53((M-2)//(2*(t-1)))
        capacities = {(u,v):v+extra_budget(t) for (u,v),t in retained.items()
                      if t!=3 and (t in core or t>minimum)}
        core_paths = sum(c for k,c in capacities.items() if retained[k] in core)
        fixed = sum(v53(q+1) for q in core) + sum(extra_budget(q) for q in core-spent)
        cap = 1 << radius
        co = coefficients(cap, core, spent, prime_test)
        trial = prod(q for q in range(2,900) if all(q%p for p in range(2,int(q**0.5)+1)))
        @lru_cache(None)
        def reaches(x):
            if pow(53,262144,x)==x-1 or can_be_binary_root(x,A):
                return True
            for c in co[:bisect_right(co,M//x)]:
                y = c*x-1
                if y%3==1 and (y+1)%5 and gcd(y,trial)==1 and prime_test(y) and reaches(y):
                    return True
            return False
        removed = {(u,v) for u,v,c in data["removed"]}
        demand(len(removed)==len(data["removed"]), "duplicate excluded terminal")
        for u,v,c in data["removed"]:
            x = retained[u,v]
            demand(capacities[u,v]==c and x>M//cap and not reaches(x), (u,v,c))
        before = sum(capacities.values())
        partial = before-core_paths+fixed-sum(capacities[k] for k in removed)
        demand([before,core_paths,fixed,partial] ==
               [data[k] for k in ("initial_capacity","core_terminal_capacity",
                                   "core_component_capacity","remaining")], "profile counts")
        count = 0
        for u,v,d in lost:
            x = (53**v << u)-1
            demand(x>100000 and d==extra_budget(x) and d>0, (u,v,d))
            if (u,v) in capacities and (u,v) not in removed and x not in core:
                count += 1
        demand(partial-count < 262144, "insufficient charge reduction")
        results.append({"profile":sorted(extra),"initial":before,"core_substitution":fixed-core_paths,
                        "unreachable_charge":sum(capacities[k] for k in removed),
                        "last_units_removed":count,"remaining":partial-count})
        if progress:
            print(f"Profile {extra} checked; upper bound {partial-count}.", file=sys.stderr, flush=True)
    return {"bits":bits,"envelope":digest,"bits_candidates":len(within),
            "max_binary_exponent":A,"losses_sha256":sha256(losses.read_bytes()).hexdigest(),
            "profiles":results}

if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("pairs",type=Path)
    ap.add_argument("profiles",type=Path)
    ap.add_argument("losses",type=Path)
    ap.add_argument("--gmp-filter", type=Path, help="Compiled GMP compositeness filter")
    ap.add_argument("--progress", action="store_true")
    a=ap.parse_args()
    test = gmp_filter(a.gmp_filter) if a.gmp_filter else probable
    print(json.dumps(run(a.pairs,a.profiles,a.losses,test,a.progress),indent=2))
