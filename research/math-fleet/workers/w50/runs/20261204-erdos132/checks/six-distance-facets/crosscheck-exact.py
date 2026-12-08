"""Cross-check six-colour facet closure with exact algebraic coordinates.

Consumes the unmodified g7-v1 seven-distances code and its 282 listed embeddings.
Compare sets of graph isomorphism classes, not just the number of real models.
"""
from collections import Counter, defaultdict
from hashlib import sha1
from itertools import combinations
from pathlib import Path
import argparse
import json
import sys

def git_blob(file):
    source = file.read_bytes()
    return sha1(b"blob " + str(len(source)).encode() + b"\0" + source).hexdigest()

def run(root, closure):
    pins = {
        "fewdist.py": "0beea0805d687670e8ecae5c9e04b10ac6771131",
        "data/L10.json": "b49a49d183e5d6a8187af99674c472ea651765d8",
        "data/solutions.json": "1846a0723a220a7f1db69ff42a62055ca57402cb"
    }
    for name, pin in pins.items():
        assert git_blob(root / name) == pin, name
    sys.path.insert(0, str(root.resolve()))
    import fewdist

    levels = json.loads(closure.read_text())
    expected = {row["n"]: {fewdist.canonical(tuple(p)) for p in row["patterns"]}
                for row in levels}
    physical = defaultdict(set)
    words = set()
    embeddings = 0
    patterns = fewdist.load_patterns(root / "data/L10.json")
    for solutions in fewdist.load_solutions(root / "data/solutions.json", patterns):
        for solution in solutions:
            core = fewdist.place(solution.pattern, solution.lengths)
            embeddings += len(solution.embeddings)
            points, subsets = fewdist.grow(core, 6 - len(core.distances()))
            for subset in subsets:
                if not subset:
                    continue
                shape = core.with_points(points[i] for i in subset)
                word = fewdist.rename(shape.d2(a,b) for a,b in combinations(shape.points,2))
                if word not in words:
                    words.add(word)
                    physical[len(shape.points)].add(fewdist.canonical(word))
    assert embeddings == 282
    assert set(physical).issubset(expected)
    for n in sorted(expected):
        both = physical[n]
        assert both == expected[n], (n, len(both - expected[n]), len(expected[n] - both))
    return {"source": "f60293a1805d5574a842e128c09d9d1d884dc78c",
            "embeddings": embeddings, "exactPatternsByOrder": {n:len(physical[n]) for n in expected},
            "extraOrMissingPatterns": 0}

if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("sources", type=Path)
    parser.add_argument("closure", type=Path)
    args = parser.parse_args()
    print(json.dumps(run(args.sources, args.closure), indent=2))
