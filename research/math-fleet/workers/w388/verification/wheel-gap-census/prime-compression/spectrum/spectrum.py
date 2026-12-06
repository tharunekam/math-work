# Recompute exact minimum distinct prime rows for even differences without fixed modulus.

def primes_below(n):
    return [p for p in range(2, n) if all(p % q for q in range(2, 1 + int(p ** 0.5)))]


def cover_cost(g):
    rows = []
    for p in primes_below(g):
        options = []
        for residue in range(p):
            if residue in (0, g % p):
                continue
            mask = sum(1 << (i - 1) for i in range(1, g) if i % p == residue)
            if mask.bit_count() >= 2:
                options.append((mask, residue))
        if options:
            rows.append((p, options))
    best = g - 1  # A different prime > g for each interior site.
    witness = ([], list(range(1, g)))
    visits = 0

    def search(idx, uncovered, used):
        nonlocal best, witness, visits
        visits += 1
        left = uncovered.bit_count()
        cost = len(used) + left
        if cost < best:
            best = cost
            witness = (used.copy(), [i for i in range(1, g) if uncovered >> (i-1) & 1])
        if idx == len(rows) or len(used) + 1 >= best or left <= 1:
            return
        # Largest optimistic savings of each remaining distinct prime,
        # compared with single-site rows. Intersections only lower the savings.
        saved = sorted(
            (max(0, max((uncovered & m).bit_count() for m, _ in options) - 1)
             for _, options in rows[idx:]), reverse=True)
        if cost - sum(saved[:best - len(used) - 1]) >= best:
            return
        prime, options = rows[idx]
        for _, mask, residue in sorted(
            (((uncovered & m).bit_count(), m, r) for m, r in options), reverse=True):
            if (uncovered & mask).bit_count() >= 2:
                search(idx+1, uncovered & ~mask, used + [(prime, residue)])
        search(idx+1, uncovered, used)

    search(0, (1 << (g-1)) - 1, [])
    assigned_rows, singletons = witness
    assert len({p for p, _ in assigned_rows}) == len(assigned_rows)
    assert all(0 < r < p and r != g % p for p, r in assigned_rows)
    assert all(any(i % p == r for p, r in assigned_rows) or i in singletons for i in range(1, g))
    assert len(assigned_rows) + len(singletons) == best
    return best, visits


if __name__ == "__main__":
    import json
    from pathlib import Path
    cases = json.loads((Path(__file__).with_name("spectrum.json")).read_text())["cases"]
    for case in cases:
        found, calls = cover_cost(case["gap"])
        if found != case["minimum_prime_rows"]:
            raise ValueError((case["gap"], found, case["minimum_prime_rows"]))
        print(case["gap"], found, calls)
