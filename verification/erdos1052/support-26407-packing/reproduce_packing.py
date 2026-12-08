"""Recompute the published per-row packing upper bounds and export DP weights."""
import argparse
import importlib.util
import json
from pathlib import Path


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("original", type=Path)
    parser.add_argument("receipt", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    spec = importlib.util.spec_from_file_location("packing26407", args.original)
    src = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(src)
    data = json.loads(args.receipt.read_text())
    args.output.mkdir(exist_ok=True, parents=True)
    original_pack = src.pack
    current = {}

    def record(weights):
        best = [0] * len(weights)
        for mask in range(1, len(weights)):
            selected = mask
            while selected:
                best[mask] = max(best[mask], weights[selected] + best[mask - selected])
                selected = (selected - 1) & mask
        result = original_pack(weights)
        assert result == best[-1]
        current.update(weights=weights, potential=best)
        return result

    src.pack = record
    for arm in ("X", "Y"):
        row = data[arm]
        group = row["group"]
        for mask in range(1 << len(group)):
            label = "".join(chr(65+i) for i in range(len(group)) if mask & (1 << i))
            prior = row["all_masks"][label]
            if "upper_units" not in prior:
                continue
            path = args.output / f"{arm}-{mask:02d}.json"
            if path.exists():
                continue
            present = tuple(p for i,p in enumerate(group) if mask & (1 << i))
            absent = tuple(p for p in group if p not in present)
            known, failure = src.close_support(tuple(data["base_support"])+tuple(row["initial"])+present, absent)
            assert failure is None
            assert set(known) == set(data["base_support"] + row["initial"] + list(present))
            current.clear()
            result = src.bounds(known, absent)
            assert result == prior, (arm, mask, result, prior)
            assert current["weights"][0] + current["potential"][-1] == result["upper_units"]
            anchors = [q for q in known if q != 5 and all((p+1)%q for p in known)]
            out = dict(arm=arm, mask=mask, anchors=anchors, upper_units=result["upper_units"], **current)
            temp = path.with_suffix(".tmp")
            temp.write_text(json.dumps(out,separators=(",",":"))+"\n")
            temp.replace(path)
            print(arm,mask,len(current["weights"]),result["upper_units"],flush=True)


if __name__ == "__main__":
    main()
