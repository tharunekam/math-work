"""All feasible three-hole configurations in the fifteen-deep corner.

At least two holes must be in the mandatory 9-square. If exactly two
are there, their restriction must be a feasible 9-square pair.
"""
from itertools import combinations, product
import json
from pathlib import Path
from corner_pairs import Corner


def main():
    here = Path(__file__).resolve().parent
    classification = json.loads((here / "corner-classification.json").read_text())
    small = list(product(range(9), repeat=2))
    annulus = sorted(set(product(range(15), repeat=2)).difference(small))
    narrow = [[tuple(p) for p in pair] for pair in classification["nine_feasible_pairs"]]
    model = Corner(15)
    feasible = []
    tested = 0
    for triples in (combinations(small, 3),
                    ((a,b,c) for a,b in narrow for c in annulus)):
        for triple in triples:
            tested += 1
            if model.admits(triple):
                feasible.append(triple)
    print(json.dumps({"tested": tested, "feasible": len(feasible),
                      "node_count": model.nodes, "triples": feasible},
                     separators=(",", ":")))


if __name__ == "__main__":
    main()
