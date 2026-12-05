"""Recompute the ordered terminal list using a primorial gcd and OpenSSL powers."""

import argparse
from bisect import bisect_right
from ctypes import CDLL, c_int, c_ulong, c_void_p
from ctypes.util import find_library
from hashlib import sha256
import json
from math import gcd, isqrt, prod
from pathlib import Path


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


class FermatBaseTwo:
    def __init__(self):
        lib = CDLL(find_library("crypto") or "libcrypto.so")
        signatures = {
            "BN_new": ([], c_void_p), "BN_free": ([c_void_p], None),
            "BN_CTX_new": ([], c_void_p), "BN_CTX_free": ([c_void_p], None),
            "BN_bin2bn": ([c_void_p, c_int, c_void_p], c_void_p),
            "BN_set_word": ([c_void_p, c_ulong], c_int),
            "BN_mod_exp": ([c_void_p] * 5, c_int), "BN_is_one": ([c_void_p], c_int),
        }
        for name, (args, result) in signatures.items():
            func = getattr(lib, name)
            func.argtypes, func.restype = args, result
        self.lib = lib
        self.ctx = lib.BN_CTX_new()
        self.base, self.mod, self.exp, self.result = (lib.BN_new() for _ in range(4))
        if not all([self.ctx, self.base, self.mod, self.exp, self.result]):
            raise MemoryError("OpenSSL bignum allocation failed")
        if not lib.BN_set_word(self.base, 2):
            raise RuntimeError("Cannot initialize base 2")

    def test(self, n):
        length = (n.bit_length() + 7) // 8
        for value, target in [(n, self.mod), (n-1, self.exp)]:
            if not self.lib.BN_bin2bn(value.to_bytes(length, "big"), length, target):
                raise RuntimeError("Cannot import a candidate")
        if not self.lib.BN_mod_exp(self.result, self.base, self.exp, self.mod, self.ctx):
            raise RuntimeError("OpenSSL modular exponentiation failed")
        return bool(self.lib.BN_is_one(self.result))

    def close(self):
        for obj in [self.base, self.mod, self.exp, self.result]:
            self.lib.BN_free(obj)
        self.lib.BN_CTX_free(self.ctx)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("pairs", type=Path)
    args = parser.parse_args()
    raw = args.pairs.read_bytes()
    lines = raw.decode("ascii").splitlines()
    original = json.loads(lines.pop())
    expected = [tuple(map(int, row.split())) for row in lines]
    bits, trial = original["bits"], original["trial"]
    primes = {p for p in range(2, max(bits, trial)+1) if prime(p)}
    primorial = prod(p for p in primes if p <= trial)
    top = 1 << bits
    powers = [1]
    while powers[-1] * 53 <= top:
        powers.append(53 * powers[-1])
    retained = []
    checks = 0
    fermat = FermatBaseTwo()
    try:
        for u in range(1, bits+1):
            for v, power in enumerate(powers):
                y = power << u
                if y > top:
                    break
                if (v == 0 and u not in primes) or (v > 0 and gcd(u, v) != 1):
                    continue
                n = y - 1
                if n <= 2 or n == 53:
                    continue
                if gcd(n, primorial) != 1 and n not in primes:
                    continue
                checks += 1
                if fermat.test(n):
                    retained.append((u, v))
    finally:
        fermat.close()
    retained.sort(key=lambda pair: (pair[1], pair[0]))
    k = len(powers)-1
    cost = sum(k+1-bisect_right(powers, (1 << u)*powers[v])+v for u,v in retained)
    actual = {"bits": bits, "trial": trial, "max_log53": k, "fermat_tests": checks,
              "terminal_candidates": len(retained), "ordinary_capacity": cost,
              "full_capacity": cost+1+k}
    if retained != expected or actual != original:
        raise ValueError("Recomputed coordinates or counts differ")
    print(json.dumps({"pair_file_sha256": sha256(raw).hexdigest(),
                      "ordered_coordinates_match": True, "sieve": actual},
                     indent=2))


if __name__ == "__main__":
    main()
