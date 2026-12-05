"""Verify the integer weighted covering proof from the 17-, 73- and 85-cell bounds."""
from pathlib import Path
import json

def main():
    data = json.loads(Path(__file__).with_name("cover20.json").read_text())
    bounds = {17: 1, 73: 5, 85: 6}
    multiplicity = [0] * data["size"]
    assert len(multiplicity) == 278
    score = 0
    for a, d, length, weight in data["rows"]:
        assert d > 0 and a >= 0 and weight > 0 and length in bounds
        assert length == 17 or d == 1
        assert a + (length - 1) * d < 278
        for j in range(length):
            multiplicity[a + j*d] += weight
        score += weight * bounds[length]
    limit = max(multiplicity)
    assert limit == data["max_multiplicity"] and score == data["weighted_lower"]
    assert score > 19 * limit
    print(f"{len(data['rows'])} integer-weight progressions; weighted red lower bound {score}.")
    print(f"All 278 multiplicities are at most {limit}; 19*{limit} = {19*limit} < {score}.")
    print("Every qualifying coloring has at least 20 red points.")

if __name__ == "__main__":
    main()
