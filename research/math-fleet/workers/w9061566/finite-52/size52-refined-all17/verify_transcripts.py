"""Validate all 17 completed solver transcripts and reproduce their summary."""
from hashlib import sha256
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
PREFIX_SHA = "0be5f0255c1fbc0b793441fba8185501309936c38eebd4e60b3e31e0481021f2"


def require(test, message):
    if not test:
        raise ValueError(message)


def summary():
    prefix_rows = (HERE / "cap-prefix-branches16.tsv").read_bytes()
    require(sha256(prefix_rows).hexdigest() == PREFIX_SHA, "prefix table digest")
    prefixes = [list(map(int, x.split(";")[0].split())) for x in prefix_rows.decode().splitlines()[1:]]
    require(len(prefixes) == len(set(map(tuple,prefixes))) == 17, "expected 17 disjoint prefixes")
    output = []
    for index, prefix in enumerate(prefixes):
        name = f"{index}.jsonl" if index < 4 else f"{index}-projected.jsonl"
        raw = (HERE / "branches" / name).read_bytes()
        rows = [json.loads(line) for line in raw.splitlines()]
        require(bool(rows), name)
        require(all(r["status"] == 0 and r["branch"] == index and r["refined"] for r in rows), name)
        require([r["iteration"] for r in rows] == list(range(len(rows))), name)
        require(all(bool(r.get("project")) == (index >= 4) for r in rows), name)
        bounds = [r["floating_energy_gap_upper"] for r in rows]
        require(all(a+0.000001 >= b for a,b in zip(bounds,bounds[1:])), "nonmonotone " + name)
        require(rows[-1]["new_square_tangents"] == 0 and not rows[-1].get("new_residue_cut"), name)
        output.append({"branch":index,"prefix":prefix,"formulation":"projected" if index >= 4 else "extended",
                       "iterations":len(rows),"floating_energy_gap_upper":bounds[-1],
                       "sha256":sha256(raw).hexdigest()})
    return {"quantity":"floating upper bound on the energy gap for cardinality 52",
            "completed_branches":len(output),"all_final_bounds_positive":all(r["floating_energy_gap_upper"]>0 for r in output),
            "minimum_final_upper_bound":min(r["floating_energy_gap_upper"] for r in output),
            "maximum_final_upper_bound":max(r["floating_energy_gap_upper"] for r in output),"branches":output}


if __name__ == "__main__":
    print(json.dumps(summary(), indent=2))
