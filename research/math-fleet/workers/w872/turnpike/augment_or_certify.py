"""Read an integer B3 set and a four-against-four seed from JSON on stdin."""

from collections import Counter
from itertools import combinations_with_replacement
import json
from math import gcd
from pathlib import Path
import sys


ANALYSIS = Path(__file__).resolve().parents[1] / "analysis"
sys.path.insert(0, str(ANALYSIS))
from verify_seed_core_rays import SIGNS, SITES, primitive, signature


def integer_list(data, name):
    values = data.get(name)
    if not isinstance(values, list) or any(type(x) is not int for x in values):
        raise ValueError(f"{name} must be a JSON list of integers")
    if len(set(values)) != len(values):
        raise ValueError(f"{name} contains a repeated label")
    return sorted(values)


def old_triple_index(labels):
    index = {}
    for triple in combinations_with_replacement(labels, 3):
        total = sum(triple)
        if total in index:
            raise ValueError(f"input is not B3: {index[total]} and {triple} sum to {total}")
        index[total] = triple
    return index


def new_collision(kept, removed, added, old_index):
    # A pure old triple has exactly one representative, already indexed.
    # Only triples containing at least one insertion need to be enumerated.
    seen = {}
    for size in (1, 2, 3):
        for new in combinations_with_replacement(added, size):
            for old in combinations_with_replacement(kept, 3-size):
                triple = tuple(sorted(old + new))
                total = sum(triple)
                previous = old_index.get(total)
                if previous is not None and removed.isdisjoint(previous):
                    return previous, triple
                if total in seen:
                    return seen[total], triple
                seen[total] = triple
    return None


def certificate(collision, representations, seed):
    coefficients = Counter()
    for triple, sign in zip(collision, (1, -1)):
        for label in triple:
            if label in representations:
                i, j, k = representations[label]
                coefficients[i] += sign
                coefficients[j] += sign
                coefficients[k] -= sign
            else:
                coefficients[label] += sign
    core = tuple(coefficients[label] for label in seed)
    ray = primitive(signature(core))
    if ray is None:
        raise RuntimeError("candidate collision has zero projected seed direction")
    shift = sorted(sign*x for sign, x in zip(SIGNS, core))[3]
    for label, sign in zip(seed, SIGNS):
        coefficients[label] -= shift*sign
    divisor = gcd(*coefficients.values())
    left = []
    right = []
    for label, coefficient in sorted(coefficients.items()):
        coefficient //= divisor
        if coefficient > 0:
            left.extend([label]*coefficient)
        elif coefficient < 0:
            right.extend([label]*(-coefficient))
    if not (4 <= len(left) == len(right) <= 6 and sum(left) == sum(right)):
        raise RuntimeError("expanded collision failed its order or sum check")
    return ray, {
        "left": left, "right": right, "order": len(left),
        "projected_ray": list(ray), "collision": [list(t) for t in collision],
    }


def solve(data):
    if not isinstance(data, dict):
        raise ValueError("input must be an object containing labels, left, and right")
    labels = integer_list(data, "labels")
    left = integer_list(data, "left")
    right = integer_list(data, "right")
    if len(left) != 4 or len(right) != 4 or set(left).intersection(right):
        raise ValueError("left and right must each consist of four disjoint seed marks")
    if not set(left+right).issubset(labels) or sum(left) != sum(right):
        raise ValueError("seed marks must belong to labels and the two seed sums must agree")
    if right[0] < left[0]:
        left, right = right, left
    seed = left+right
    word = ''.join('L' if label in left else 'R' for label in sorted(seed))
    records = json.loads((ANALYSIS / "seed-rank-certificates.json").read_text())["records"]
    templates = next((row["templates"] for row in records if row["word"] == word), None)
    if not templates:
        raise RuntimeError(f"missing certificate templates for {word}")
    old_index = old_triple_index(labels)
    old_set = set(labels)
    witnesses = {}
    common = {"word": word, "seed": {"left": left, "right": right}}
    for template in templates:
        kept_seed = {seed[i] for i in template if i < 8}
        removed = set(seed)-kept_seed
        kept = sorted(old_set-removed)
        representations = {}
        for i in template:
            if i >= 8:
                a, b, c = (seed[j] for j in SITES[i-8])
                representations[a+b-c] = (a, b, c)
        added = sorted(representations)
        if (len(added) != 5 or len(removed) != 4 or old_set.intersection(added)
                or min(added) < labels[0] or max(added) > labels[-1]):
            raise RuntimeError("template does not give five new in-interval labels")
        collision = new_collision(kept, removed, added, old_index)
        if collision is None:
            return {**common, "status": "augmented", "labels": sorted(kept+added),
                    "removed": sorted(removed), "inserted": added, "template": template}
        if len(witnesses) < 2:
            ray, relation = certificate(collision, representations, seed)
            if ray not in witnesses:
                witnesses[ray] = {**relation, "template": template}
    if len(witnesses) != 2:
        raise RuntimeError("complete template family did not yield independent projected rays")
    return {**common, "status": "certified", "relations": list(witnesses.values())}


if __name__ == "__main__":
    try:
        result = solve(json.load(sys.stdin))
    except (ValueError, OSError, RuntimeError) as error:
        print(json.dumps({"error": str(error)}), file=sys.stderr)
        sys.exit(1)
    print(json.dumps(result, separators=(",", ":")))
