"""Close the nine-hole multiple-of-six class with signed stripes and depth-five edges."""
from pathlib import Path
import json

from shallow_frontiers import Strip
from signed_profiles import profile


def transposed(points):
    return [(c, r) for r, c in points]


def remaining_edges(points, types, pairs):
    strip = Strip(5)
    left = strip.prefix(points, 15)
    top = strip.prefix(transposed(points), 15)
    # The vertical left edge ends at SW; the horizontal top edge ends at NE.
    southwest = strip.prefix(pairs[types[1]], 13)
    northeast = strip.prefix(transposed(pairs[types[0]]), 13)
    seen, passed = {}, []
    width = 30
    while True:
        key = (frozenset(left), frozenset(top), width % 6)
        if key in seen:
            return {"points": points, "other": types,
                    "cycle": [seen[key], width], "passes": passed}
        seen[key] = width
        if width % 6 == 0 and strip.join(left, southwest) and strip.join(top, northeast):
            passed.append(width)
        left = strip.next(left, 0)
        top = strip.next(top, 0)
        width += 1


def main():
    folder = Path(__file__).resolve().parent
    data = json.loads((folder / "corner-classification.json").read_text())
    pairs = [[tuple(p) for p in row] for row in data["fifteen_feasible_pairs"]]
    narrow = [[tuple(p) for p in row] for row in data["nine_feasible_pairs"]]
    result = profile(42, pairs, narrow)
    # At residue zero the compatibility masks are [8,4,2,1] for a clean edge.
    # Transposing the two endpoint types preserves the relation i+j=3.
    double_survivors = []
    for types, extra in result["four_double_profiles"]:
        nw, ne, sw, se = types
        clean = sum(a+b == 3 for a,b in ((nw,ne),(nw,sw),(ne,se),(sw,se)))
        if clean >= 3:
            double_survivors.append((types, extra))
    triples = []
    for row in result["feasible"]:
        for types in row["other_corners"]:
            ne, sw, se = types
            if ne+se == 3 and sw+se == 3:
                triples.append(remaining_edges(row["points"], types, pairs))
    if double_survivors or len(triples) != 16 or any(row["passes"] for row in triples):
        raise ValueError("multiple-of-six exclusion did not reproduce")
    print(json.dumps({"double_survivors": double_survivors, "triples": triples}, indent=2))


if __name__ == "__main__":
    main()
