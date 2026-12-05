"""Replay both adaptive decisions, their lower-bound certificate and the physical Rule 30 diagram."""
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import re


def parse_tree(source, name):
    expression = source.split("def " + name + " : Plan :=", 1)[1].split("\n\n", 1)[0]
    tokens = iter(re.findall(r"q|E|W|\d+|[()]", expression))

    def take(token):
        if token in ("W", "E"):
            return token == "W"
        if token == "(":
            subtree = take(next(tokens))
            assert next(tokens) == ")"
            return subtree
        assert token == "q"
        age = int(next(tokens))
        return [age, take(next(tokens)), take(next(tokens))]

    tree = take(next(tokens))
    assert not list(tokens)
    return tree


def height(tree):
    if isinstance(tree, bool):
        return 0
    return 1 + max(height(tree[1]), height(tree[2]))


def scheduled(tree, minimum):
    if isinstance(tree, bool):
        return True
    age, white, black = tree
    return minimum <= age and scheduled(white, age + 1) and scheduled(black, age + 1)


def answer(tree, readings):
    while not isinstance(tree, bool):
        age, white, black = tree
        assert 0 <= age < 19
        tree = black if readings & (1 << age) else white
    return tree


def cannot_hit(budget, differences):
    if not differences:
        return False
    if not budget:
        return True
    first, *rest = differences
    return all(cannot_hit(budget - 1, [d for d in rest if not d & (1 << age)])
               for age in range(19) if first & (1 << age))


def main():
    base = Path(__file__).resolve().parent
    lean = base.parent / "w51-rule30-20261205t0202z" / "lean"
    source = (lean / "Rule30AdaptiveSign.lean").read_bytes()
    parent = (lean / "Rule30ArrivalSign.lean").read_bytes()
    text = source.decode("utf-8")
    unrestricted = parse_tree(text, "anyOrder")
    chronological = parse_tree(text, "chronological")
    assert height(unrestricted) == 5 and height(chronological) == 6
    assert scheduled(chronological, 0)

    # Coordinate x is stored at bit t+x in physical row t. The bit string
    # contains exactly the light cone of the initial singleton.
    rows = [1]
    for _ in range(530):
        row = rows[-1]
        rows.append((row << 2) ^ ((row << 1) | row))

    def record(x):
        d = abs(x)
        return sum(((rows[d+r] >> (d+r+x)) & 1) << r for r in range(19))

    western, eastern = set(), set()
    for x in range(-512, 513):
        word = record(x)
        (western if x < 0 else eastern).add(word)
        assert answer(unrestricted, word) == answer(chronological, word) == (x < 0)
    assert len(western) == 5 and len(eastern) == 256 and western.isdisjoint(eastern)
    block = text.split("private def witnesses : List (ℕ × List ℕ) := [", 1)[1].split("private def checks", 1)[0]
    witness = [(int(e), json.loads(ages)) for e, ages in re.findall(r"⟨(\d+), (\[[\d, ]+\])⟩", block)]
    hard = record(-4)
    differences = []
    for e, ages in witness:
        assert e > 0
        difference = record(e) ^ hard
        assert ages == [j for j in range(19) if difference & (1 << j)]
        differences.append(difference)
    assert len(witness) == 18

    tested, successful = 0, []
    against_east = [word ^ hard for word in eastern]
    for size in range(6):
        for subset in combinations(range(19), size):
            tested += 1
            mask = sum(1 << age for age in subset)
            if all(mask & difference for difference in against_east):
                successful.append(list(subset))
    assert successful == [[7, 12, 14, 16, 18]] and tested == 16664
    for age in successful[0]:
        assert cannot_hit(5, [d & ~(1 << age) for d in differences])
    common = [7, *range(12, 19)]
    assert all(not ((record(-1) ^ record(232)) & (1 << j)) for j in common)
    assert not (record(-1) & (1 << 7)) and not (record(-4) & (1 << 7))
    print(json.dumps({
        "source_sha256": sha256(source).hexdigest(), "prerequisite_sha256": sha256(parent).hexdigest(),
        "physical_reference": "physical-replay.json", "decision_trees_matched": 2,
        "lower_bound_rows_matched": len(witness), "direct_signed_sites": 1025,
        "direct_cell_observations": 19475, "western_words": len(western), "eastern_words": len(eastern),
        "stored_record_tree": unrestricted, "stored_record_depth": height(unrestricted),
        "chronological_tree": chronological, "chronological_depth": height(chronological),
        "all_subsets_checked": tested, "unique_five_queries_on_west_four": successful[0],
        "lower_bound_eastern_radii": [e for e, _ in witness], "first_chronological_pair": [-1, 232],
        "shared_ages": common, "kernel_checked": False
    }, indent=2))


if __name__ == "__main__":
    main()
