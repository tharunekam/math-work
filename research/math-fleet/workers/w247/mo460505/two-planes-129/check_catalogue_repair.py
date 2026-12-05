"""Check the 129-block repair against the physical catalogue design.

Run with Python 3 and the witness.json in this directory. The optional second
argument is a local copy of the published .des input. The program verifies the
author's input bytes before parsing its three complete designs.
"""
from collections import Counter
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import re
import sys
from urllib.request import urlopen


def verify(witness, raw):
    assert sha256(raw).hexdigest() == witness["design_source_sha256"]
    catalog = raw.decode("ascii").split("blocks :=")[1:]
    assert len(catalog) == 3
    source = catalog[witness["published_design_number"] - 1].split("isBinary")[0]
    matches = re.findall(r"\[\s*\d+(?:,\s*\d+){5}\s*\]", source)
    original = {tuple(sorted(map(int, re.findall(r"\d+", row)))) for row in matches}
    all_pairs = set(combinations(range(1, 67), 2))
    assert len(original) == 143
    assert Counter(p for row in original for p in combinations(row, 2)) == Counter(all_pairs)

    section = set(witness["section"])
    result = {tuple(sorted(row)) for row in witness["direction_blocks"]}
    retained, removed, new = original & result, original - result, result - original
    assert len(section) == 13
    assert (len(retained), len(removed), len(new)) == (124, 19, 5)
    assert Counter(len(section & set(r)) for r in original)[2] == 15
    assert Counter(len(section & set(r)) for r in removed)[2] == 15
    assert all(len(section & set(r)) in (0, 1, 3) for r in result)
    assert sum(len(section & set(r)) == 3 for r in retained) == 21
    assert {tuple(sorted(section & set(r))) for r in new} == {
        tuple(sorted(t)) for t in witness["new_secants"]
    }
    assert len({p for row in result for p in combinations(row, 2)}) == 15 * 129
    secant_triples = [tuple(sorted(section & set(r))) for r in result if len(section & set(r)) == 3]
    assert len(secant_triples) == 26
    assert Counter(p for tri in secant_triples for p in combinations(tri, 2)) == Counter(
        combinations(sorted(section), 2)
    )
    return {"published_blocks": 143, "retained_original_blocks": 124,
            "removed_two_secants": 15, "other_removed_blocks": 4,
            "new_three_secants": 5, "repaired_direction_blocks": 129,
            "projected_steiner_triples": 26, "covered_direction_pairs": 1935,
            "missing_direction_pairs": len(all_pairs) - 1935}


if __name__ == "__main__":
    d = json.loads(Path(sys.argv[1]).read_text())
    raw = Path(sys.argv[2]).read_bytes() if len(sys.argv) > 2 else urlopen(
        d["design_source"], timeout=30).read()
    print(json.dumps(verify(d, raw), indent=2))
