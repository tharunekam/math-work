"""Validate finite-search JSONL witnesses and produce finite-domain coverage evidence."""
import argparse
from collections import Counter
from functools import lru_cache
from itertools import permutations
import json
from pathlib import Path

MASK = (1 << 64) - 1
ORDERS = sorted(set(permutations((1, 1, 5, 5))))
FIELDS = {32: 0x409, 128: 0x402B}


def require(ok, why):
    if not ok:
        raise ValueError(why)


def multiply(x, y, poly):
    product = 0
    while y:
        if y & 1:
            product ^= x
        x <<= 1
        y >>= 1
    while product.bit_length() >= poly.bit_length():
        product ^= poly << (product.bit_length() - poly.bit_length())
    return product


@lru_cache(None)
def build_charts(q):
    poly = FIELDS[q]
    v = q * q - 1
    # Trace-one means y^q=y+1. Test the field criterion via the log of y+1
    # instead of generating either chart with the C++ search implementation.
    logs, y = {}, 1
    for j in range(v):
        require(y not in logs, "field generator has short cycle")
        logs[y] = j
        y = multiply(y, 2, poly)
    require(y == 1 and len(logs) == v, "invalid primitive generator")
    D = frozenset(j for y, j in logs.items() if y != 1 and logs[y ^ 1] == q*j % v)
    require(len(D) == q, "relative trace-one line cardinality")
    differences = {(i-j) % v for i in D for j in D if i != j}
    require(differences == set(range(v)) - set(range(0, v, q+1)), "invalid RDS")
    return {1: D, 5: frozenset(5*j % v for j in D)}


def trial_phases(seed, index, v):
    state = (seed + 0x5851F42D4C957F2D * index) & MASK
    out = []
    for _ in range(4):
        state = (state + 0x9E3779B97F4A7C15) & MASK
        z = ((state ^ (state >> 30)) * 0xBF58476D1CE4E5B9) & MASK
        z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK
        out.append((z ^ (z >> 31)) % v)
    return out


def verify_row(r):
    q, seed, trial, sweeps = (r[k] for k in ("q", "seed", "trial", "sweeps"))
    require(q in FIELDS and r["polynomial"] == FIELDS[q] and r["version"] == 1, "unsupported chart")
    require(all(type(k) is int and 0 <= k <= MASK for k in (seed, trial, sweeps)), "bad trial metadata")
    v = q*q-1
    w = (q+2)**2
    require((r["period"], r["m"], r["sites_per_window"]) == (v, q+2, w), "chart dimensions")
    phases, units = r["phases"], r["units"]
    require(phases == trial_phases(seed, trial, v), "phases differ from trial RNG")
    require(tuple(units) == ORDERS[trial % 6], "incorrect chart order for trial")
    charts = build_charts(q)
    pool_size = sum(1 + ((d + phase - j*w) % v < w-v)
                    for j, (unit, phase) in enumerate(zip(units, phases)) for d in charts[unit])
    require(pool_size == r["pool_size"] and r["add_attempts"] >= r["count"], "pool or operation total")
    xs = r["marks"]
    require(all(type(x) is int and 0 <= x < 4*w for x in xs) and xs == sorted(set(xs)), "invalid sites")
    require(len(xs) == r["count"], "incorrect mark count")
    for x in xs:
        j = x // w
        require((x-phases[j]) % v in charts[units[j]], "site outside specified chart")
    # Integer Sidon criterion checked by unordered *sums*, including diagonals.
    # This is independent of the difference bitset and its C++ replay.
    sums = {x + y for j, x in enumerate(xs) for y in xs[j:]}
    require(len(sums) == len(xs)*(len(xs)+1)//2, "an integer pair sum is repeated")
    return tuple(sum(j*w <= x < (j+1)*w for x in xs) for j in range(4))


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("paths", type=Path, nargs="+")
    cli.add_argument("--output", type=Path)
    for name in ["q", "seed", "first", "count", "sweeps"]:
        cli.add_argument("--"+name, type=int)
    a = cli.parse_args()
    require((a.first is None) == (a.count is None), "--first and --count are used together")
    if a.first is not None:
        require(a.q is not None and a.seed is not None and a.count > 0, "exact trial domain requires q, seed, positive count")
    groups = {}
    seen = set()
    for path in a.paths:
        with path.open() as inp:
            for line_number, line in enumerate(inp, start=1):
                try:
                    r = json.loads(line)
                    counts = verify_row(r)
                    q, seed, trial, sweeps = (r[k] for k in ("q", "seed", "trial", "sweeps"))
                    for name, val in [("q", q), ("seed", seed), ("sweeps", sweeps)]:
                        require(getattr(a, name) in (None, val), "unexpected "+name)
                    if a.first is not None:
                        require(a.first <= trial < a.first + a.count, "out-of-range trial id")
                    key = (q, seed, trial)
                    require(key not in seen, "duplicate trial key")
                    seen.add(key)
                    g = groups.setdefault((q, seed, sweeps), dict(
                        q=q, seed=seed, sweeps=sweeps, trials=0, add_attempts=0,
                        histogram=Counter(), best=None, best_chart_counts=None))
                    g["trials"] += 1
                    g["add_attempts"] += r["add_attempts"]
                    g["histogram"][r["count"]] += 1
                    if g["best"] is None or (r["count"], -trial) > (g["best"]["count"], -g["best"]["trial"]):
                        g["best"], g["best_chart_counts"] = r, counts
                except Exception as e:
                    raise ValueError(f"{path}:{line_number}: {e}") from e
    require(seen, "no records")
    if a.count is not None:
        require(len(seen) == a.count, "missing trials")
    text = json.dumps(dict(verified_trials=len(seen), groups=[groups[k] for k in sorted(groups)]),
                      indent=2, sort_keys=True) + "\n"
    if a.output:
        a.output.write_text(text)
    else:
        print(text, end="")


if __name__ == "__main__":
    main()
