#!/usr/bin/env python3
"""Attach completed quartic-ideal certificates to the frozen 499-fiber census."""
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
VERIFY = HERE.parents[1] / "verification"


def load(path):
    return json.loads(path.read_text())


def verify_plus206():
    directory = VERIFY / "unit-characters-plus206"
    equalities = [line for line in (directory/"ideal-equalities.log").read_text().splitlines()
                  if line.startswith('["transport-verified",')]
    assert len(equalities) == 2
    assert any(line.startswith('["transport-verified", 9, [3, -1; 0, -1], 1, 7321254033375,')
               for line in equalities)
    assert any(line.startswith('["transport-verified", 169, [4, 1; -1, 3], 2, 137476881293375,')
               for line in equalities)
    assert (directory/"plus206-python.log").read_text().splitlines() == [
        "433 448 222 456", "1033 996 984 36", "1093 1064 792 0",
        "All global unit exponent classes eliminated.",
    ]
    for m in (72, 168):
        proof = load(directory/f"sieve-{m}.json")["result"]
        assert proof["M"] == m and proof["survivors"] == 0
    principal_test = (directory/"plus206-nine.log").read_text()
    assert "\"certified-nonprincipal\", 2, 2, [[211, 33, [1, 0, 0, 0]], [223, 21, [1, 1, 1, 0]], [223, 68, [1, 1, 0, 1]], [251, 97, [1, 0, 1, 0]]]]" in principal_test
    return {(206, 1, 9): "nonprincipal ideal",
            (206, 1, 169): "incompatible unit characters"}


def main():
    old = load(HERE/"coverage-256.json")
    assert old["closedThrough256"] == 499
    entries = verify_plus206()
    routes = load(HERE/"unit-routes.json")
    residual = set(old["remaining"])
    closed = []
    for j in sorted(residual):
        necessary = {(j, int(r["id"]), int(r["h"])) for r in routes if r["j"] == j}
        assert necessary
        if necessary <= entries.keys():
            closed.append(j)
    remaining = sorted(residual - set(closed))
    print(json.dumps({
        "previousClosed": old["closedThrough256"],
        "newlyClosed": closed,
        "closedThrough256": 513-len(remaining),
        "remaining": remaining,
        "certifiedQuarticValues": [
            {"j": j, "class": i, "h": h, "method": method} for (j,i,h),method in sorted(entries.items())
        ],
    }, indent=2))


if __name__ == "__main__":
    main()
