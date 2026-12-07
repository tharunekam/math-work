#!/usr/bin/env python3
"""Finite integer replay and exact comparison of the submitted declaration types."""
import hashlib
import itertools
import json
import math
from pathlib import Path

ROOT = Path(__file__).resolve().parent
BASE = "StabilizerSign"
EXT = "SignedInjectionExpansion"


def normalize(s):
    return " ".join(s.split())


def check_signature(stem, name, binders):
    src = (ROOT / f"{stem}.lean").read_text()
    expected = (ROOT / f"{stem}Expected.lean").read_text()
    theorem_start = f"theorem {name} {binders} :"
    statement = src.split(theorem_start, 1)[1].split(":=", 1)[0]
    expected_statement = expected.split("def W853Expected : Prop :=", 1)[1]
    assert normalize(f"∀ {binders}, {statement}") == normalize(expected_statement)


def sign(p):
    return (-1) ** sum(v > w for j, v in enumerate(p) for w in p[j + 1:])


def check(n, k):
    perms = list(itertools.permutations(range(k)))
    maps = list(itertools.product(range(n), repeat=k))
    embeddings = list(itertools.permutations(range(n), k))
    stable = [(sign(p), [f for f in maps if all(f[p[i]] == f[i] for i in range(k))])
              for p in perms]
    for f in maps:
        assert sum(s for s, fs in stable if f in fs) == (len(set(f)) == k)
    matrix = [[((7*i + 3*j + 2*i*j + 4) % 11) - 6 for j in range(n)] for i in range(n)]
    products = {(f, g): math.prod(matrix[i][j] for i, j in zip(f, g))
                for f in maps for g in maps}
    lhs = sum(products[f, g] for f in embeddings for g in embeddings)
    rhs = sum(s * t * sum(products[f, g] for f in fs for g in gs)
              for s, fs in stable for t, gs in stable)
    assert lhs == rhs
    return {"n": n, "k": k, "maps": len(maps), "injections": len(embeddings),
            "matrix_contraction": lhs}


check_signature(BASE, "stabilizer_sign_sum", "{k n : ℕ} (f : Fin k → Fin n)")
check_signature(EXT, "signed_injection_expansion", "{k n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)")
assert (ROOT / f"{EXT}.lean").read_bytes().startswith((ROOT / f"{BASE}.lean").read_bytes())
cases = [check(n, k) for n in range(5) for k in range(5)]
sources = {s.name: hashlib.sha256(s.read_bytes()).hexdigest() for s in sorted(ROOT.glob("*.lean"))}
print(json.dumps({"type_text_matches": True, "standalone_prefix_matches": True,
                  "lean_sources": sources, "finite_cases": cases}, indent=2))
