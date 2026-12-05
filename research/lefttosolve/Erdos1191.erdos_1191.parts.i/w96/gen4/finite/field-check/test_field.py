"""Cross-check the field verifier against integer pair enumeration on small sets."""
import argparse
from itertools import combinations, combinations_with_replacement
import json
from math import gcd
from pathlib import Path
import random

from verify_field import AffineGraph, Collision, sha256, verify_sidon


def check(condition, explanation):
    if not condition:
        raise AssertionError(explanation)


def compare(marks, graph):
    totals = [a + b for a, b in combinations_with_replacement(marks, 2)]
    expected = len(set(totals)) == len(totals)
    try:
        counts = verify_sidon(marks, graph)
    except Collision as exc:
        check(not expected, f"false rejection: {marks}")
        check(exc.first != exc.second and sum(exc.first) == sum(exc.second), str(exc))
        check(set(exc.first + exc.second) <= set(marks), str(exc))
        return False
    check(expected, f"missed a collision: {marks}")
    check(counts["all_unordered_pairs_including_doubles"] == len(totals), counts)
    return True


def run(packet_root):
    accepted = rejected = lookup_checks = 0
    rng = random.Random(961315)
    for p, g in ((3, 2), (5, 2), (7, 3), (11, 2), (17, 3)):
        modulus = p * (p - 1)
        units = [u for u in range(1, modulus) if gcd(u, modulus) == 1]
        for _ in range(5):
            scale, phase = rng.choice(units), rng.randrange(-2 * modulus, 2 * modulus)
            graph = AffineGraph(p, g, scale, phase)
            # Enumerate the CRT congruences directly instead of using the verifier's decoder.
            representatives = {}
            for i in range(p - 1):
                f = pow(g, i, p)
                crt, = [x for x in range(modulus) if x % (p - 1) == i and x % p == f]
                mark = (scale * crt - phase) % modulus + rng.randrange(3) * modulus
                representatives[f] = mark
            exact = {a + b: tuple(sorted((a, b))) for a, b in
                     combinations_with_replacement(representatives.values(), 2)}
            check(len(exact) == p * (p - 1) // 2, "regular sums unexpectedly collide")
            for total in range(6 * modulus):
                result = graph.regular_pair(total, representatives)
                check((None if result is None else tuple(sorted(result))) == exact.get(total), total)
                lookup_checks += 1
            for k in range(10):
                for marks in combinations(range(9), k):
                    if compare(marks, graph):
                        accepted += 1
                    else:
                        rejected += 1
            for _ in range(100):
                marks = rng.sample(range(3 * modulus), rng.randrange(min(13, 3 * modulus)))
                if compare(marks, graph):
                    accepted += 1
                else:
                    rejected += 1

    graph = AffineGraph(5, 2, 1, 0)
    examples = [
        ([0, 1, 2], "exceptional/exceptional", [(0, 2), (1, 1)]),
        ([0, 1, 3, 4], "exceptional/exceptional", [(0, 4), (1, 3)]),
        ([0, 3, 6], "exceptional/regular", [(0, 6), (3, 3)]),
        ([0, 3, 14, 17], "exceptional/regular", [(0, 17), (3, 14)]),
    ]
    for marks, kind, pairs in examples:
        try:
            verify_sidon(marks, graph)
        except Collision as exc:
            check(exc.kind == kind and {exc.first, exc.second} == set(pairs), str(exc))
        else:
            raise AssertionError(marks)
    counts = verify_sidon([0, 3, 23], graph)
    check(counts["off_graph_marks"] == counts["regular_marks"] == counts["additional_graph_lifts"] == 1,
          "an additional integer lift must be checked separately")

    for params in [(2, 1, 1, 0), (9, 2, 1, 0), (5, 4, 1, 0), (5, 2, 2, 0)]:
        try:
            AffineGraph(*params)
        except ValueError:
            continue
        raise AssertionError(f"accepted invalid parameters {params}")
    for marks in [[1, 1], [-1], [True], [2.5]]:
        try:
            verify_sidon(marks, graph)
        except ValueError:
            continue
        raise AssertionError(f"accepted invalid input {marks}")

    corruptions = {}
    for h in (13, 14, 15):
        packet = packet_root / f"H{h}"
        marks = json.loads((packet / f"H{h}.json").read_bytes())["marks"]
        _, p, g, scale, phase, _ = map(int, (packet / f"H{h}.params").read_text().splitlines()[0].split())
        check(marks[:3] == [0, 1, 3], h)
        marks[2] = 2
        try:
            verify_sidon(marks, AffineGraph(p, g, scale, phase))
        except Collision as exc:
            check({exc.first, exc.second} == {(0, 2), (1, 1)}, str(exc))
            corruptions[f"H{h}"] = str(exc)
        else:
            raise AssertionError(f"accepted corrupted H{h}")
    return {
        "test_source_sha256": sha256(Path(__file__).read_bytes()),
        "verifier_sha256": sha256(Path(__file__).with_name("verify_field.py").read_bytes()),
        "small_set_comparisons": accepted + rejected, "accepted": accepted, "rejected": rejected,
        "integer_lookup_comparisons": lookup_checks, "targeted_collision_cases": len(examples),
        "additional_lift_controls": 1, "invalid_parameter_cases": 4, "invalid_mark_cases": 4,
        "corrupted_witnesses": corruptions,
    }


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--packet-root", type=Path, default=Path(__file__).absolute().parents[1],
                     help="directory containing H13, H14 and H15 (defaults to the parent of field-check)")
    opts = cli.parse_args()
    print(json.dumps(run(opts.packet_root), indent=2))
