"""Verify the finite grid-order reduction and every exceptional factorization."""
import importlib.util
import json
from math import gcd, isqrt, prod
from pathlib import Path


def read(path):
    return json.loads(path.read_text())


def imported_kernel(here):
    prior = here.parent / "periods101-200"
    spec = importlib.util.spec_from_file_location("prime_verifier", prior / "replay.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    old = read(prior / "certificates.json")
    lucas, elliptic = old["lucas"], old["ecpp"]
    for path in (here.parent / "periods201-376", here):
        lucas.update(read(path / "lucas.json"))
        for shard in path.glob("ecpp-*.json"):
            elliptic.update(read(shard))
    return module, lucas, elliptic


def check_prime_factors(factorizations, here):
    verifier, lucas, elliptic = imported_kernel(here)
    primes = {int(p) for row in factorizations.values() for p in row}
    large = primes - set(map(int, lucas))
    required = primes - large
    for p in large:
        N, t, s, _, _ = elliptic[str(p)][-1]
        assert (N + 1 - t) % s == 0
        required.add((N + 1 - t) // s)
    todo = list(required)
    while todo:
        p = todo.pop()
        if p == 2:
            continue
        for text in lucas[str(p)]["minus_one"]:
            q = int(text)
            if q not in required:
                required.add(q)
                todo.append(q)
    small = verifier.check_small({str(p): lucas[str(p)] for p in required})
    for p in large:
        verifier.check_elliptic(p, elliptic[str(p)], small)
    return len(small), len(large)


def main():
    here = Path(__file__).resolve().parent
    rows = read(here / "factors.json")
    kernels = [0, 1, 11, 111, 1111, 11111, 111111]
    for n in range(1, 7):
        Q = 10**n - 1
        assert Q % kernels[n] == 0 and isqrt(Q // kernels[n])**2 == Q // kernels[n]
    pairs = [(m, n) for m in range(1, 178) for n in range(1, 7)
             if kernels[n] // gcd(kernels[n], m) <= 9 * m and m * n > 376]
    widths = sorted({m * n for m, n in pairs})
    assert widths == sorted(map(int, rows))
    small, large = check_prime_factors(rows, here)
    bounds = []
    for w in widths:
        row = {int(p): e for p, e in rows[str(w)].items()}
        assert all(type(e) is int and e > 0 for e in row.values())
        assert prod(p**e for p, e in row.items()) == 10**w - 1
        v = prod(p**(e // 2) for p, e in row.items())
        assert v <= 509384817
        bounds.append([w, v])
    print(json.dumps(dict(maximum_grid_order=177, largest_square_root=max(v for w, v in bounds),
                          initial_width_limit=376, exceptional_pairs=len(pairs), widths=len(widths),
                          lucas_primes=small, ecpp_primes=large, bounds=bounds),
                     indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
