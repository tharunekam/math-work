"""Recheck both receipt files with a sieve and direct unscaled integer comparisons."""
from array import array
from fractions import Fraction as Q
from itertools import product
from math import isqrt, prod
from pathlib import Path
import json

ROOT = Path(__file__).parent
CORE = {3, 5, 7, 13, 127, 211, 421}


def weight(ps):
    return prod((Q(p+1, p) for p in ps), start=Q(1))


def bits(q):
    return (q & -q).bit_length()-1


def check_profiles():
    profile_dir = ROOT / 'prime-profiles'
    if not profile_dir.is_dir():
        profile_dir = ROOT / 'packet'
    rows = json.loads((profile_dir / 'receipts.json').read_bytes())['rows']
    limit = max(r['cutoff'] for r in rows) + 1
    spf = array('I', [0]) * (limit+1)
    for p in range(2, isqrt(limit)+1):
        if spf[p] == 0:
            for n in range(p*p, limit+1, p):
                if spf[n] == 0:
                    spf[n] = p
    for r in rows:
        cutoff = r['cutoff']
        forbidden = set(r['forbidden'])
        required = set(r['required'])
        consumed = {3, 5, 7, 211} | ({13} if r['seed_supplies_13'] else set())
        choices = {}
        for q in range(3, cutoff+1, 2):
            if (spf[q] or q in CORE | forbidden | {53} or q % 3 != 1 or q % 5 == 4
                    or weight(CORE)*Q(q+1, q) >= 2):
                continue
            factors = set()
            n = q+1
            while n > 1:
                p = spf[n] or n
                n //= p
                if p in (2, 53):
                    continue
                if p in factors or p in consumed or (p not in CORE and p not in choices):
                    break
                factors.add(p)
            else:
                choices[q] = factors
        j = 0
        while 53**(j+1) <= cutoff:
            j += 1
        fixed = ((1+Q(1, 2**18))*(1+Q(1, 53**32)) * Q(cutoff+1, cutoff-3)**(j+1)
                 * Q(53**(j+1), 53**(j+1)-3))
        states = [(CORE, consumed, weight(CORE))]
        for q, deps in choices.items():
            nxt = [] if q in required else list(states)
            for chosen, used, w in states:
                w2 = w*Q(q+1, q)
                if w2 < 2 and deps <= chosen-used:
                    nxt.append((chosen | {q}, used | deps, w2))
            states = nxt
        best = max(w*fixed*Q(cutoff+1, cutoff-1)**len(chosen-used) for chosen, used, w in states)
        assert sorted(choices) == r['candidates']
        assert len(states) == r['surviving_finite_sets']
        assert best == Q(r['maximum_numerator'], r['maximum_denominator']) < 2
    return len(rows)


def check_forest():
    rows = json.loads((ROOT/'forest/receipts.json').read_text())['rows']
    for r in rows:
        ps = CORE | set(r['required_extra_primes'])
        triple = r['divides_three']
        # Recover the components by undirected graph traversal.
        remaining = set(ps)
        blocks = []
        while remaining:
            start = min(remaining)
            todo = [start]
            component = {start}
            remaining.remove(start)
            while todo:
                p = todo.pop()
                adj = {q for q in remaining if (p+1) % q == 0 or (q+1) % p == 0}
                remaining -= adj
                component |= adj
                todo.extend(adj)
            blocks.append(component)
        windows = []
        for flags in product((False, True), repeat=len(blocks)):
            first = set().union(*(b for b, f in zip(blocks, flags) if f))
            if 5 not in first or (triple and 13 not in first):
                continue
            second = ps-first
            windows.append((weight(first), 2/weight(second), sum(bits(p+1) for p in first),
                            sum(bits(p+1) for p in second), first))
        assert len(windows) == r['colorings']
        tiny_cost = min(v[2] for v in windows)
        x, t, k, y = 1, 0, 0, 1
        smallest_a = smallest_t = None
        while True:
            t += 1
            x *= 53
            while 2*y <= x:
                y *= 2
                k += 1
            if smallest_a is not None and k+tiny_cost >= smallest_a:
                break
            for lo, hi, cost, other_cost, first in windows:
                if (x*lo.denominator <= y*lo.numerator or x*hi.denominator >= y*hi.numerator
                        or k < other_cost):
                    continue
                t_first = 0
                for p in first:
                    v = p+1
                    while v % 53 == 0:
                        v //= 53
                        t_first += 1
                if t < t_first:
                    continue
                a = k+cost
                while a % 4 != 2 or (a % 3 == 0) != triple:
                    a += 1
                if smallest_t is None:
                    smallest_t = t
                smallest_a = a if smallest_a is None else min(a, smallest_a)
        assert smallest_a == r['minimum_a'] and smallest_t == r['minimum_feasible_t']
        assert 4096*((smallest_t+4095)//4096) == r['implied_e_floor']
    return len(rows)


if __name__ == '__main__':
    print('Exact prime profiles verified:', check_profiles(), flush=True)
    print('Exact forest bounds verified:', check_forest(), flush=True)
