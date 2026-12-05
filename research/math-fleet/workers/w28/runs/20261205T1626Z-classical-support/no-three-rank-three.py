"""Check 2*phi(n)=n+1, 3 not dividing n, with exactly three primes dividing n+1."""

from fractions import Fraction as F
from math import prod
from pathlib import Path
import runpy
import sys

if not __debug__:
    raise RuntimeError("the shared congruence verifier requires Python assertions")

directory = Path(__file__).resolve().parent
shared_path = directory.parent / "20261205T0536Z-fermat-support" / "ordinary-three-support-certificate.py"
if not shared_path.exists():
    shared_path = directory / "ordinary-three-support-certificate.py"
shared = runpy.run_path(str(shared_path))
prime = shared["prime"]
make_grid = shared["make_grid"]
log_row = shared["log_row"]
intersect = shared["intersect"]
forces = shared["forces"]
SCALE = shared["SCALE"]


def coarse_bounds():
    for r, s, expected in [(7, 11, F(17, 60)), (5, 17, F(21, 64))]:
        loss = F(r * s, (r - 1) * (s - 1)) - 1
        lower = F(3, 4) * (1 - loss)
        upper = F(1, 2) + F(1, 2 * (4*r*s - 1))
        assert loss == expected and lower > upper
        print("large bases", r, s, "lower", lower, "upper", upper)
    base_primes = sorted(p for a in range(1, 8) for j in range(5)
                         if (p := 1 + 2**a * 3**j) >= 5 and prime(p))
    tail = F(3, 2) / 2**7 + F(1, 2 * 3**4)
    base = prod(1 - F(1, p) for p in base_primes) * (1 - tail)
    lower = base * (1 - F(3, 2 * (101 - 1)))
    upper = F(1, 2) + F(1, 2 * (4 * 3 * 101 - 1))
    assert base > F(512, 1000) and lower > upper
    print("2,3 base primes", base_primes, "tail", tail, "lower", base)
    print("3 and s>=101 lower", lower, "upper", upper)


def verify(r, s, height, limit):
    assert 3 <= r < s and prime(r) and prime(s)
    grid, remaining = make_grid(r, s, height, limit)
    # Bound the tail by its reciprocal mass, then multiply every retained
    # remaining Euler factor with downward rounding.
    ratio = [0] * (len(grid) + 1)
    ratio[-1] = SCALE - remaining[-1]
    assert ratio[-1] > 0
    for j in range(len(grid) - 1, -1, -1):
        ratio[j] = ratio[j+1] * (grid[j]-1) // grid[j]
    initial = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
    # If 3 divides the support, n+1 is 0 mod 3. Otherwise forbid n+1 = 1 mod 3.
    forbidden = [] if r == 3 else [(2, tuple(0 if b % 3 == 1 else 1 for b in (2, r, s)))]
    completions = set()
    unresolved = []
    nodes = prunes = 0

    def visit(j, a, d, basis, excluded):
        nonlocal nodes, prunes
        nodes += 1
        if 2*a <= d:
            return
        if 2*a == d + 1 and (d + 1) % (r*s) == 0:
            completions.add(d)
        p = grid[j] if j < len(grid) else limit + 1
        minimum = max(4*r*s - 1, d*p)
        if 2*minimum*a*ratio[j] > (minimum + 1)*d*SCALE:
            return
        if j == len(grid):
            unresolved.append((d, a))
            return
        row = log_row(r, s, p)
        if row is None:
            visit(j+1, a*(p-1), d*p, basis, excluded)
            visit(j+1, a, d, basis, excluded)
            return
        included = intersect(basis, row)
        if any(forces(included, w) for w in excluded):
            prunes += 1
        else:
            visit(j+1, a*(p-1), d*p, included, excluded)
        if forces(basis, row):
            prunes += 1
        else:
            visit(j+1, a, d, basis, excluded + [row])

    visit(0, 1, 1, initial, forbidden)
    return len(grid), nodes, prunes, sorted(completions), unresolved


if __name__ == "__main__":
    coarse_bounds()
    if len(sys.argv) == 1:
        pairs = [(3, s) for s in range(5, 101) if prime(s)] + [(5, 7), (5, 11), (5, 13)]
    else:
        pairs = [(int(sys.argv[1]), int(sys.argv[2]))]
    total = unresolved_count = completion_count = 0
    for r, s in pairs:
        height, limit = {(3, 11): (64, 10**16), (3, 23): (80, 10**20)}.get(
            (r, s), (16, 10**4))
        result = verify(r, s, height, limit)
        count, nodes, prunes, completions, unresolved = result
        print("bases", r, s, "height", height, "cutoff", limit, "grid", count,
              "nodes", nodes, "prunes", prunes, "completions", completions,
              "unresolved", len(unresolved), unresolved,
              flush=True)
        total += nodes
        unresolved_count += len(unresolved)
        completion_count += len(completions)
    print("pairs", len(pairs), "total nodes", total, "completions", completion_count,
          "unresolved", unresolved_count)
    assert completion_count == unresolved_count == 0
