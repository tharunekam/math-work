"""Bind the Lean constants to the published three-prime arithmetic tables."""
import argparse
import hashlib
import json
import re
from pathlib import Path


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def verify(source_path, tables):
    source = source_path.read_text()
    first = json.loads((tables / "sieve-data.json").read_text())
    higher = json.loads((tables / "higher-details.json").read_text())
    field_input = (tables / "input.gp").read_text()

    def matching_rows(text, pattern):
        hits = re.findall(pattern, text)
        assert len(hits) == 1, pattern
        return hits[0]

    def list_literal(name):
        return json.loads(matching_rows(source, rf"def {name} : List Nat := (\[[^\n]+\])"))

    matching = json.loads(matching_rows(field_input, r"(?m)^matchBasis=(\[[^\n]+\]);$"))
    lean_matching = json.loads(matching_rows(source, r"(\[[0-9, ]+\])\.zipIdx\.foldl"))
    assert matching == lean_matching and len(matching) == 7
    assert matching[4] ^ matching[6] == 3654144
    active = set(range(256))
    counts = [len(active)]
    for prime in (53, 59):
        row, = [r for r in first if r["prime"] == prime]
        bitmap = int(row["surviving"], 16)
        assert bitmap == int(matching_rows(source, rf"def degreeOne{prime} : Nat := (0x[0-9a-f]+)"), 16)
        survivors = {j for j in range(256) if (bitmap >> j) & 1}
        assert len(row["allowed_integer_t_counts_by_coset"]) == 256
        assert survivors == {j for j,n in enumerate(row["allowed_integer_t_counts_by_coset"]) if n}
        active.intersection_update(survivors)
        counts.append(len(active))
    domain = sorted(active)
    assert domain == list_literal("higherDomain")
    for prime in (17, 53):
        row, = [r for r in higher if r["p"] == prime]
        assert len(row["t_count_for_16"]) == len(domain)
        survivors = [j for j,n in zip(domain,row["t_count_for_16"]) if n]
        assert survivors == row["possible_from_first_stage"] == list_literal(f"higher{prime}")
        active.intersection_update(survivors)
        counts.append(len(active))
    assert sorted(active) == [0, 80]
    return {
        "source": source_path.name,
        "source_sha256": digest(source_path),
        "direct_local_imports": {},
        "arithmetic_inputs": {s: digest(tables / s) for s in ("input.gp", "sieve-data.json", "higher-details.json")},
        "stages": ["initial", "degree one at 53", "degree one at 59", "higher degree at 17", "higher degree at 53"],
        "stage_counts": counts,
        "surviving_measured_masks": sorted(active),
        "matching_basis_mask_for_80": matching[4] ^ matching[6],
        "scope": "The Lean constants agree with the external residue tables. The Lean file proves their finite intersection and its abstract signed-point consequence."
    }


if __name__ == "__main__":
    here = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, default=here / "MeasuredDirections.lean")
    parser.add_argument("--tables", type=Path, default=here.parent / "root" / "root7-direction")
    args = parser.parse_args()
    print(json.dumps(verify(args.source, args.tables), indent=2))
