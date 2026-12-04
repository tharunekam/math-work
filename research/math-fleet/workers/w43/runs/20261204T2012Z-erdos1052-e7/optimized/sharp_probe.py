#!/usr/bin/env python3
"""Bounded exact-integer prototype of the credited SevenHigh sharp checker.

Adapted mathematically from @nocluetoday PR 52334, immutable source head
437342f54bc5f1b4e2771b7175215298c7bbe742. This program is an untrusted certificate
generator/probe. Only subsequent Lean checks establish any theorem.
"""
import argparse
import bisect
import hashlib
import json
import math
import pathlib
import re
import time


class LimitReached(Exception):
    pass


def parse_hint_tree(text):
    tokens = re.findall(r"if|then|else|[()]|[a-zA-Z_]+|<|\d+", text)
    at = 0

    def take(expected=None):
        nonlocal at
        token = tokens[at]
        at += 1
        if expected is not None:
            assert token == expected, (token, expected)
        return token

    def expr():
        if tokens[at] == "(":
            take("(")
            out = expr()
            take(")")
            return out
        if tokens[at] == "if":
            take("if")
            assert take() in ("p", "k")
            take("<")
            pivot = int(take())
            take("then")
            left = expr()
            take("else")
            return (pivot, left, expr())
        return int(take())

    tree = expr()
    assert at == len(tokens)
    return tree


def eval_hint(tree, x):
    while isinstance(tree, tuple):
        pivot, left, right = tree
        tree = left if x < pivot else right
    return tree


def valuation3(n):
    assert n > 0
    out = 0
    while n % 3 == 0:
        n //= 3
        out += 1
    return out


class Search:
    def __init__(self, mode, cap, arith, enhanced=False, fermat=False):
        self.mode, self.cap, self.enhanced, self.fermat = mode, cap, enhanced, fermat
        self.anchor = {"high": None, "five": 5, "seventeen": 17, "fermat257": 257}[mode]
        self.nodes = self.closed = self.tested = self.candidates = 0
        self.max_depth = self.max_bits = self.max_roots = 0
        self.hints = parse_hint_tree(re.search(r"^def hints .* := (.*)$", arith, re.M).group(1))
        self.retry = parse_hint_tree(re.search(r"^def retry .* := (.*)$", arith, re.M).group(1))
        self.primorial = int(re.search(r"let g := Nat.gcd v (\d+)", arith).group(1))
        self.comp_cache = {}
        self.new_witnesses = {}
        self.fermat_rejections = 0
        self.last_state = None
        self.trace = hashlib.sha256()
        self.frontier = None
        self.pow256 = 2**256

    def seed(self, p):
        return self.mode == "high" and p % 3 == 2 and p % 1024 == 1

    def composite(self, p):
        if p in self.comp_cache:
            return self.comp_cache[p]
        g = math.gcd(p, self.primorial)
        h = math.gcd(p, eval_hint(self.hints, p % 257)) if g == 1 else g
        d = eval_hint(self.retry, p) if h == p else h
        good = 1 < d < p and p % d == 0
        if not good and self.fermat:
            for base in (2, 3, 5):
                if base < p and pow(base, p - 1, p) != 1:
                    good = True
                    self.fermat_rejections += 1
                    break
        if not good and self.enhanced and p.bit_length() <= 64:
            from sympy import factorint, isprime
            if not isprime(p):
                factors = factorint(p, limit=1000, use_ecm=False)
                ds = [int(x) for x in factors if 1 < int(x) < p and p % int(x) == 0]
                if ds:
                    d = min(ds)
                    good = True
                    self.new_witnesses[p] = d
        self.comp_cache[p] = good
        return good

    def params(self, X):
        S = math.prod(p + 1 for p in X)
        Z = math.prod(X)
        O = [p for p in X if p != 547 and p != self.anchor and all((q + 1) % p for q in X)]
        c = 7 - valuation3(S)
        assert c >= 0
        self.max_roots = max(self.max_roots, len(O))
        return S, Z, O, c

    def skip(self, p, known, S, Z):
        return 2 * 2187 * p * Z <= 2188 * (p + 1) * S or p == 3 or p in known or self.composite(p)

    def range_candidates(self, X, O, S, N, U):
        out = set()
        has_seed = any(self.seed(p) for p in X)
        for j in range(8):
            factor = 3**j
            if factor * S % 3**8 == 0:
                continue
            free = self.mode != "high" or has_seed or factor * S % 2187 != 0
            prods = [1]
            top = U // factor
            for p in O:
                prods += [d * p for d in prods if d * p <= top]
            if len(prods) > 65536:
                raise LimitReached("subset-count cap")
            for d in prods:
                w = factor * d
                if not free:
                    p = 2 * w - 1
                    if N <= p < U and self.seed(p):
                        out.add(p)
                    continue
                lo = max(0, (N // w).bit_length() - 1) + 1
                hi = max(0, (U // w).bit_length() - 1) + 1
                for b in range(lo, hi):
                    p = 2**b * w - 1
                    assert N <= p < U
                    out.add(p)
        self.candidates += len(out)
        return sorted(out)

    def mass_test(self, S, Z, W, t):
        assert t >= 5 and all(w >= 2 for w in W)
        return ((self.pow256 + 1) * 2188 * S * math.prod(w + 1 for w in W) * (t + 1)
                < 2 * self.pow256 * 2187 * Z * math.prod(w - 1 for w in W) * (t - 3))

    def rough(self, params, L):
        S, Z, O, c = params
        return self.mass_test(S, Z, [max(L, 2 * p - 1) for p in O] + [L] * c, L)

    def sharp(self, X, params, L, V):
        self.tested += 1
        S, Z, O, c = params
        known = {p for p in X if L <= p}
        ps = [p for p in self.range_candidates(X, O, S, L, V) if not self.skip(p, known, S, Z)]
        first = lambda pred: next((p for p in ps if pred(p)), V)
        W = [first(lambda p, r=r: (p + 1) % r == 0) for r in O]
        no_open = lambda p: all((p + 1) % r for r in O)
        W += [first(lambda p: no_open(p) and (p + 1) % 3 == 0)] * c
        t = first(lambda p: no_open(p) and (p + 1) % 3 != 0)
        return self.mass_test(S, Z, W, t)

    def cutoff(self, X, params, N):
        low = max(5, N)
        high = low
        while not self.rough(params, high):
            high *= 2
            if high.bit_length() > 512:
                raise LimitReached("cutoff bit cap")
        # Binary search the sharp, monotone first-candidate bound with V=4U.
        while low < high:
            mid = (low + high) // 2
            if self.sharp(X, params, mid, 4 * mid):
                high = mid
            else:
                low = mid + 1
        assert self.sharp(X, params, low, 4 * low)
        self.max_bits = max(self.max_bits, low.bit_length())
        return low, 4 * low

    def visit(self, X, N, depth=0):
        self.last_state = {"X": X, "N": N, "depth": depth}
        if self.nodes >= self.cap:
            self.frontier = {"X": X, "N": N, "depth": depth}
            raise LimitReached("node cap")
        self.nodes += 1
        self.max_depth = max(self.max_depth, depth)
        params = self.params(X)
        U, V = self.cutoff(X, params, N)
        self.trace.update(json.dumps([X, N, U, V], separators=(",", ":")).encode())
        S, Z, O, c = params
        known = {p for p in X if N <= p}
        candidates = [p for p in self.range_candidates(X, O, S, N, U) if not self.skip(p, known, S, Z)]
        children = []
        for p in candidates:
            children.append([p, self.visit([p] + X, p + 1, depth + 1)])
        self.closed += 1
        return [U, V, children]

    def run(self):
        started = time.monotonic()
        X = [23, 137, 547]
        if self.anchor:
            X = [self.anchor] + X
        status, reason, cert = "COMPLETE_UNVERIFIED", None, None
        try:
            cert = self.visit(X, 3)
        except LimitReached as exc:
            status, reason = "BOUNDED_INCOMPLETE", str(exc)
            if self.frontier is None:
                self.frontier = self.last_state
        return {"mode": self.mode, "status": status, "limit_reason": reason,
                "node_cap": self.cap, "nodes": self.nodes, "closed_nodes": self.closed,
                "max_depth": self.max_depth, "max_cutoff_bits": self.max_bits,
                "max_open_roots": self.max_roots, "sharp_tests": self.tested,
                "candidate_enumerations": self.candidates, "composite_cache": len(self.comp_cache),
                "new_witnesses": len(self.new_witnesses), "trace_sha256": self.trace.hexdigest(),
                "fermat_enabled": self.fermat, "fermat_rejections": self.fermat_rejections,
                "seconds": time.monotonic() - started, "frontier": self.frontier,
                "lean_verified": False, "certificate": cert}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--nodes", type=int, default=1000)
    ap.add_argument("--mode", choices=["high", "five", "seventeen", "fermat257"], default="high")
    ap.add_argument("--enhanced", action="store_true")
    ap.add_argument("--fermat", action="store_true")
    ap.add_argument("--output", type=pathlib.Path, required=True)
    args = ap.parse_args()
    arith = pathlib.Path(__file__).with_name("SevenArith.lean").read_text()
    search = Search(args.mode, args.nodes, arith, args.enhanced, args.fermat)
    result = search.run()
    result["source_sha256"] = hashlib.sha256(pathlib.Path(__file__).read_bytes()).hexdigest()
    result["attribution"] = "@nocluetoday PR52334; exponent-seven prototype by w43"
    args.output.write_text(json.dumps(result, indent=2) + "\n")
    witness_path = args.output.with_suffix(".witnesses.json")
    witness_path.write_text(json.dumps(search.new_witnesses, sort_keys=True) + "\n")
    print(json.dumps({k: v for k, v in result.items() if k != "certificate"}))


if __name__ == "__main__":
    main()
