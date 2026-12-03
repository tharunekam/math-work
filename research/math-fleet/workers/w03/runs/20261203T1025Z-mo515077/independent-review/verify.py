"""Read-only audit of saved calculations; direct matrix checks only for small moduli."""
from collections import Counter, deque
from hashlib import sha256
from math import gcd
from pathlib import Path
import json

base = Path(__file__).resolve().parent.parent
quotient = base / "quotient"


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def records(path, expected):
    rows = [json.loads(line) for line in path.read_text().splitlines()]
    assert [row["n"] for row in rows] == list(expected), path
    return {row["n"]: row for row in rows}


def order(n):
    # Count primitive column pairs using gcd(a,n) and then count their n completions.
    divisors = set(gcd(a, n) for a in range(n))
    phi = {g: sum(gcd(c, g) == 1 for c in range(g)) for g in divisors}
    return n * sum(n // g * phi[g] for g in (gcd(a, n) for a in range(n)))


def peak(layers):
    assert layers[0] == 1 and min(layers) >= 1
    i = layers.index(max(layers))
    assert layers[:i+1] == sorted(layers[:i+1])
    assert layers[i:] == sorted(layers[i:], reverse=True)
    return i


def guaranteed_radius(n):
    # x+x^-1<n iff x^4+x^-4<n^4-4n^2+2 for x>=1, n>2.
    # beta=alpha^4. beta and -beta^-1 are roots of X^2-3X-1.
    threshold = n**4 - 4*n**2 + 2
    u, next_u, v, next_v = 0, 1, 2, 3
    last = 0
    for d in range((n-1)//2+1):
        ok = 13*u*u < threshold**2 if d % 2 else v < threshold
        if not ok:
            break
        last = d
        u, next_u, v, next_v = next_u, 3*next_u+u, next_v, 3*next_v+v
    return last


def compare_integral(h, g, radius):
    h_int = [1, 3, 6, 10]
    while len(h_int) <= radius:
        h_int.append(h_int[-1]+h_int[-2])
    g_int = [1, 4, 11] + [2*x for x in h_int[3:]]
    assert h[:radius+1] == h_int[:radius+1]
    assert g[:radius+1] == g_int[:radius+1]


def admissible_cutoffs(n, h, g):
    # Recover all (A,B) compatible with the aggregate layers.
    m = n//2
    length = max(len(h), len(g), 3)
    excess = [0]*length
    for d, count in enumerate(g):
        excess[d] += count
    for d, count in enumerate(h):
        excess[d] -= 2*count
    for d, count in enumerate([1, 2, 1]):
        excess[d] += count
    support = Counter({d: e for d, e in enumerate(excess) if e})
    if n % 2 == 0 and support == Counter({m: 1, m+1: 2, m+2: 1}):
        return {(m, m)}
    assert sum(support.values()) == 4 and all(e in (2, 4) for e in support.values())
    p, q = [d for d, e in support.items() for _ in range(e//2)]
    pairs = {(p-2, q-1), (q-2, p-1)}
    return {(a,b) for a,b in pairs if 0 <= a <= b <= m and (n%2 or a==b<m)}


def small_matrix_check(n, row):
    # Independent labeled full-group distances, retaining the two individual signs.
    I = (1, 0, 0, 1)
    dist = {I: 0}
    queue = deque([I])
    while queue:
        a,b,c,d = g = queue.popleft()
        for neighbor in ((b, -a%n, d, -c%n), (-b%n, a, -d%n, c),
                         (a, (a+b)%n, c, (c+d)%n), (a, (b-a)%n, c, (d-c)%n)):
            if neighbor not in dist:
                dist[neighbor] = dist[g]+1
                queue.append(neighbor)
    def negate(g):
        return tuple(-a%n for a in g)
    def projected(g):
        return min(dist[g], dist[negate(g)])
    def histogram(counts):
        c = Counter(counts)
        return [c[d] for d in range(1+max(c))]
    assert histogram(dist.values()) == row["layers"]
    h = histogram(projected(g) for g in dist if g < negate(g))
    assert h == row["quotient_layers"]
    translations = [(1,k,0,1) for k in range(n)]
    rotations = [(0,n-1,1,k) for k in range(n)]
    for key, cosets in (("translation_counts", translations),
                        ("rotated_translation_counts", rotations)):
        hist = histogram(projected(g) for g in cosets)
        assert hist + [0]*(len(h)-len(hist)) == row[key]
    for g, r in zip(translations, rotations):
        assert dist[g] == projected(g) and dist[negate(g)] == 1+projected(r)
    delta = [dist[negate(g)]-projected(g) for g in translations]
    assert all(delta[k] == delta[-k] for k in range(n))
    pos = delta[:n//2+1]
    assert pos[0] == 2 and set(pos) <= {0,1,2} and pos == sorted(pos, reverse=True)
    cuts = (pos.count(2)-1, len(pos)-pos.count(0)-1)
    assert cuts in admissible_cutoffs(n, h, row["layers"])
    return cuts


def main():
    receipt = json.loads((quotient/"receipt.json").read_text())
    hashes = [(k, quotient/name) for k, name in (
        ("source_sha256", "quotient_layers.cpp"), ("binary_sha256", "quotient_layers"),
        ("runner_sha256", "run_quotient.py"), ("crosscheck_results_sha256", "crosscheck.jsonl"),
        ("extension_results_sha256", "extension.jsonl"))]
    for key, path in hashes:
        assert digest(path) == receipt[key], path
    for filename, claimed in receipt["baseline_sha256"].items():
        assert digest(base/filename) == claimed
    old = json.loads((base/"exploration-receipt.json").read_text())
    assert digest(base/"cayley_layers.cpp") == old["source_sha256"]
    small = records(base/"crosscheck-2-43.jsonl", range(2,44))
    baseline = small | records(base/"exploration-44-200.jsonl", range(44,201))
    historic = base.parent/"after-cover-scout"/"mo515077-bounded-results.jsonl"
    if historic.exists():
        scout = records(historic, range(2,44))
        assert all(scout[n]["layers"] == r["layers"] for n,r in small.items())
    for n, row in baseline.items():
        assert sum(row["layers"]) == row["expected_size"] == row["size"] == order(n)
        assert row["violation"] is None
        peak(row["layers"])
    cross = records(quotient/"crosscheck.jsonl", range(3,201))
    ext = records(quotient/"extension.jsonl", [*range(201,257), 343,512,625,729,945,1024])
    assert receipt["crosscheck_cases"] == len(cross) and receipt["extension_cases"] == len(ext)
    assert receipt["phase"] == "completed" and receipt["last_n"] == 1024 and receipt["violation"] is None
    assert old["first"] == 44 and old["last"] == 200 and old["cases"] == 157 and old["exit_code"] == 0
    rows = cross | ext
    for n, row in rows.items():
        h, g, tr, rot = (row[s] for s in ("quotient_layers","layers","translation_counts","rotated_translation_counts"))
        assert len(h) == len(tr) == len(rot) and h[0] == 1 and min(h) >= 1
        assert sum(tr) == sum(rot) == n and all(0 <= t+r <= x for t,r,x in zip(tr,rot,h))
        recon = [2*v-t+r for v,t,r in zip(h+[0],tr+[0],[0]+rot)]
        if recon[-1] == 0:
            recon.pop()
        assert g == recon
        assert 2*sum(h) == 2*row["quotient_size"] == sum(g) == row["size"] == order(n)
        assert row["bitmap_bytes"] == 24*((sum(h)+63)//64)
        assert row["violation"] is None
        if n in cross:
            assert baseline[n]["layers"] == g
        peak(g)
        assert admissible_cutoffs(n, h, g), n
        compare_integral(h, g, guaranteed_radius(n))
    # Small independent sample only. No large group traversal.
    small_cuts = {n: small_matrix_check(n,rows[n]) for n in [*range(3,26), 29, 33, 53, 54, 65]}
    print(json.dumps({"baseline_cases": len(baseline), "quotient_crosscheck": len(cross),
                      "quotient_extension": len(ext), "distinct_moduli": len({*baseline,*rows}),
                      "small_labeled_checks": small_cuts,
                      "n1024": {"guaranteed_radius": guaranteed_radius(1024),
                                "diameter": len(ext[1024]["layers"])-1, "peak": peak(ext[1024]["layers"]),
                                "cutoffs": list(admissible_cutoffs(1024,ext[1024]["quotient_layers"],ext[1024]["layers"]))}},
                     indent=2))


if __name__ == "__main__":
    main()
