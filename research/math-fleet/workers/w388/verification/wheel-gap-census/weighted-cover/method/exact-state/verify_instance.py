"""Check every pair class in the concrete exact-state obstruction, with integers only."""
from itertools import combinations
from math import comb, isqrt
import json
from pathlib import Path

root = Path(__file__).resolve().parent
spec = json.loads((root / "instance-32.json").read_text())
k, scale = spec["k"], spec["T"]

def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n)+1))

small = [r for r in range(2, 4*k+1) if prime(r)]
assert small == spec["small_prime_classes_fixed_to_zero"]
primes = [p for b in spec["blocks"] for p in (b["q"], b["p"])]
assert len(set(primes)) == len(primes) == 2*k
assert all(prime(p) and 100*scale <= 100*p <= 101*scale for p in primes)
assert len({p % 3 for p in primes}) == 1
assert not any(a+c == 2*b for a,b,c in combinations(sorted(primes), 3))
points = []
expected = {}
for block in spec["blocks"]:
    a,p,q = (block[key] for key in ("a","p","q"))
    assert 0 <= 100*a <= scale and q < p
    pts = [a,a+2*(p-q),a+2*q,a+2*p]
    assert pts == block["points"]
    assert all(n%r for r in small for n in pts)
    points.extend(pts)
    expected[q] = {tuple(sorted((pts[0],pts[2]))),tuple(sorted((pts[1],pts[3])))}
    expected[p] = {tuple(sorted((pts[0],pts[3])))}
assert len(points) == len(set(points)) == 4*k
assert max(points)-min(points) == spec["span"] < 4*scale
for p in primes:
    classes = {}
    for n in points:
        classes.setdefault(n%p,[]).append(n)
    assert max(map(len,classes.values())) <= 2
    doubles = {tuple(sorted(row)) for row in classes.values() if len(row)==2}
    assert doubles == expected[p]
assert sum(map(len,expected.values())) == 3*k == spec["pairCount"]
# Audit the implicit full primorial assignment without materializing a large row table.
actual = spec["realization"]
lo,hi = actual["interval"]
assert (lo,hi) == (min(points),max(points))
flags = bytearray(b"\\x01")*(hi-lo+1)
for r in small:
    start = (-lo)%r
    flags[start::r] = bytes(len(flags[start::r]))
assert sum(flags) == actual["survivors_after_small_zero_rows"]
need = sum(flags)-len(points)
assert need == actual["other_survivors_to_remove"]
cut = actual["cutoff"]
prime_flags = bytearray(b"\\x01")*(cut+1)
prime_flags[:2] = bytes(2)
for q in range(2,isqrt(cut)+1):
    if prime_flags[q]:
        prime_flags[q*q::q] = bytes(len(prime_flags[q*q::q]))
start = actual["fixing_prime_lower_exclusive"]
assert prime_flags[cut] and sum(prime_flags[start+1:]) == need
assert start >= hi-lo and len(set(actual["free_dummy_primes"])) == 3*k//4
assert all(hi-lo < p <= start and prime_flags[p] for p in actual["free_dummy_primes"])
assert not set(primes).intersection(actual["free_dummy_primes"])
assert k%8 == 0
t = k//8
assert str(comb(4*k-4,t)) == spec["distinct_survivor_states_lower"]
print(json.dumps({"k":k,"span":spec["span"],"points":len(points),"special_primes":2*k,
                  "cutoff":cut,"fixing_primes":need,"pair_classes":3*k,"dummy_primes":3*k//4,"nonterminal_depth":t,
                  "distinct_nonterminal_states_at_depth":comb(4*k-4,t),
                  "distinct_states_at_next_depth":comb(4*k-4,t+1)},sort_keys=True))
