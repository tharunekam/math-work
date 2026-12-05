"""Replay the single-shift and translated-progression computations in the note."""
from collections import defaultdict
from math import gcd
import json


def main():
    classes = {
        "Wang_2025_theorem_1_1": (
            int("4622887311048560370676603365714605438732035554897681130826120780882327"
                "893281434118684817634570358523156027263412324830"),
            int("3939763412672581121898182599728603280412336895559113342123449529012811"
                "376139243610743695185350000191300835935299152713"),
        ),
        "Gao_2026_section_4_1": (
            232918976932328041044109389142371078168219931230,
            155398989363933186474726425105344056488153156387,
        ),
    }
    results = {}
    for name, (modulus, initial_term) in classes.items():
        g = gcd(initial_term - 10, modulus)
        assert g == 1
        results[name] = {"modulus": modulus, "initial_term": initial_term, "shift": 10, "gcd": g}

    # Each index is counted once, including when several exceptional progressions apply.
    modulus = 312018
    targets = (208641, 218331)
    a, b = 0, 1
    terms = []
    while True:
        terms.append(a)
        a, b = b, (a + b) % modulus
        if (a, b) == (0, 1):
            break
    eligible = {t for t, f in enumerate(terms) if f % 2 == 1}
    indices = defaultdict(set)
    for t, f in enumerate(terms):
        for target in targets:
            indices[(target + f * f) % modulus].add(t)
    maximum_all = max(map(len, indices.values()))
    maximum_odd = max(len(row & eligible) for row in indices.values())
    assert (len(terms), len(eligible), maximum_all, maximum_odd) == (144, 96, 8, 8)
    results["minimum_single_fibonacci_modulus"] = {
        "modulus": modulus,
        "exceptional_classes": targets,
        "period": len(terms),
        "odd_fibonacci_indices": len(eligible),
        "maximum_excluded_t_per_period": maximum_all,
        "maximum_excluded_t_among_odd_fibonacci_indices": maximum_odd,
        "example_target": 208642,
        "excluded_indices_for_example": sorted(indices[208642]),
    }
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
