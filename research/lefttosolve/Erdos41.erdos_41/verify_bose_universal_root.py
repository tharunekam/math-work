"""Verify the universal Bose root by integer evaluations at enough distinct points."""
from hashlib import sha256
import json
from pathlib import Path
import re


def coefficients(source, name):
    match = re.search(rf"^def {name} : Poly := \[([-0-9,]+)\]$", source, re.M)
    if not match:
        raise ValueError(f"Missing integer coefficient list {name}")
    return [int(x) for x in match.group(1).split(",")]


def evaluate(values, x):
    result = 0
    for value in reversed(values):
        result = result * x + value
    return result


def verify(folder):
    paths = [folder / "BoseFourPointIdentity.lean", folder / "BoseFourPointUniversalRoot.lean"]
    base, root = [path.read_text() for path in paths]
    b = {name: coefficients(base, name) for name in
         ("D", "c0", "c1", "c2", "F0", "F1", "F2", "bezoutLeft", "bezoutRight")}
    c = {name: coefficients(root, name) for name in ("root", "first", "second", "correction")}
    deg = lambda row: len(row) - 1
    n = max(deg(b["D"]) + 3 * deg(c["root"]), deg(b["c2"]) + 2 * deg(c["root"]),
            deg(b["c1"]) + deg(c["root"]), deg(b["c0"]),
            max(deg(c["first"]), deg(c["correction"]) + deg(b["bezoutLeft"])) + deg(b["F0"]),
            deg(c["second"]) + deg(b["F1"]),
            deg(c["correction"]) + deg(b["bezoutRight"]) + deg(b["F2"]))
    for x in range(n + 1):
        v = {k: evaluate(a, x) for k, a in (b | c).items()}
        left = ((v["D"] * v["root"] + v["c2"]) * v["root"] + v["c1"]) * v["root"] + v["c0"]
        right = ((v["first"] + v["correction"] * v["bezoutLeft"]) * v["F0"]
                 + v["second"] * v["F1"] + v["correction"] * v["bezoutRight"] * v["F2"])
        if left != right:
            raise ValueError(f"Integer identity fails at {x}")
    return {"degree_bound": n, "distinct_integer_evaluations": n + 1, "first": 0, "last": n,
            "root_coefficients": [str(t) for t in c["root"]],
            "sha256": {path.name: sha256(path.read_bytes()).hexdigest() for path in paths}}


if __name__ == "__main__":
    print(json.dumps(verify(Path(__file__).resolve().parent / "finite-packing"), indent=2))
