"""Check an interval coverage obstruction from a forced collision."""
from collections import Counter
from itertools import product


def rows(sites, p):
    return [set(n for n in sites if n % p == a) for a in range(p)]


def main():
    primes = (7, 11, 13, 17, 19, 23)
    profiles = Counter()
    for residues in product(range(2), range(3), range(5)):
        sites = [n for n in range(1, 41) if all(n % p != a for p, a in zip((2, 3, 5), residues))]
        choices = {p: rows(sites, p) for p in primes}
        capacities = {p: max(map(len, choices[p])) for p in primes}
        singles = sum(capacities.values())
        if singles < len(sites):
            profiles["single"] += 1
            continue
        joint = max(len(a | b) for a, b in product(choices[11], choices[17]))
        corrected = singles - capacities[11] - capacities[17] + joint
        assert corrected < len(sites), (residues, corrected, len(sites))
        profiles["paired"] += 1
    assert sum(profiles.values()) == 30
    print(f"H=40 x=23 profiles=30 single_suffices={profiles['single']} "
          f"pair_needed={profiles['paired']} all_profiles_leave_a_hole=true")


if __name__ == "__main__":
    main()
