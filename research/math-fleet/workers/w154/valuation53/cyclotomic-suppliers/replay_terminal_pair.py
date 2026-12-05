"""Verify a complete prime-power table of proper divisors or Fermat witnesses.

Use OpenSSL integer exponentiation for the few large Fermat witnesses.
The enumerator uses GMP. Every small-factor witness is checked exactly.
"""
from argparse import ArgumentParser
from collections import Counter
from ctypes import CDLL, c_int, c_void_p
from ctypes.util import find_library
from hashlib import sha256
from math import isqrt
from pathlib import Path
import json


def prime_power(s):
    q = next((d for d in range(2, isqrt(s) + 1) if s % d == 0), s)
    if q < 11:
        return False
    while s % q == 0:
        s //= q
    return s == 1


def openssl_witness(n, a):
    lib = CDLL(find_library("crypto") or "libcrypto.so")
    types = {"BN_new": ([], c_void_p), "BN_free": ([c_void_p], None),
             "BN_CTX_new": ([], c_void_p), "BN_CTX_free": ([c_void_p], None),
             "BN_bin2bn": ([c_void_p, c_int, c_void_p], c_void_p),
             "BN_mod_exp": ([c_void_p]*5, c_int), "BN_is_one": ([c_void_p], c_int)}
    for name, (arguments, result) in types.items():
        f = getattr(lib, name)
        f.argtypes, f.restype = arguments, result
    ctx = lib.BN_CTX_new()
    a_bn, e_bn, n_bn, res = [lib.BN_new() for _ in range(4)]
    if not all((ctx, a_bn, e_bn, n_bn, res)):
        raise MemoryError("OpenSSL allocation failed")
    try:
        for v, b in ((a, a_bn), (n-1, e_bn), (n, n_bn)):
            raw = v.to_bytes((v.bit_length()+7)//8, "big")
            if not lib.BN_bin2bn(raw, len(raw), b):
                raise RuntimeError("OpenSSL import failed")
        if lib.BN_mod_exp(res, a_bn, e_bn, n_bn, ctx) != 1:
            raise RuntimeError("OpenSSL modular exponentiation failed")
        return not lib.BN_is_one(res)
    finally:
        for obj in (a_bn, e_bn, n_bn, res):
            lib.BN_free(obj)
        lib.BN_CTX_free(ctx)


def replay(path, cap):
    if cap < 11:
        raise ValueError("The bound must cover at least the first permitted prime")
    kinds = Counter()
    seen = []
    raw = path.read_bytes()
    for row in raw.decode("ascii").splitlines():
        s_text, kind, w_text = row.split()
        s, w = int(s_text), int(w_text)
        if s < 11 or s > cap or w <= 1:
            raise ValueError(row)
        u = 2*s+1
        if kind == "u":
            n = u
        elif kind in ("parent", "fermat-parent"):
            n = (1 << (u+1)) - 3
        elif kind in ("terminal", "fermat-terminal"):
            n = (1 << u) - 1
        else:
            raise ValueError(row)
        if w >= n:
            raise ValueError(row)
        ok = openssl_witness(n,w) if kind.startswith("fermat-") else n % w == 0
        if not ok:
            raise ValueError(row)
        seen.append(s)
        kinds[kind] += 1
    if seen != [s for s in range(11, cap+1) if prime_power(s)]:
        raise ValueError("Missing, duplicate, out-of-order, or extraneous prime power")
    return {"bound": cap, "prime_powers": len(seen), "witness_counts": dict(sorted(kinds.items())),
            "table_sha256": sha256(raw).hexdigest()}


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("table", type=Path)
    p.add_argument("bound", type=int)
    args = p.parse_args()
    print(json.dumps(replay(args.table, args.bound), indent=2))
