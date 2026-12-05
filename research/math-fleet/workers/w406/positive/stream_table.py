"""Encode a checked W114 row inventory for the memory-bounded Lean interpreter."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
from catalogue import CATALOGUE, GZIP_BLOB, ROOT, ROOT_BLOB, checked_bytes

def numbers(items):
    return ",".join(str(int(n)) for n in items) or "-"

def child(state):
    return "/".join([*(str(int(state[k])) for k in ("b", "c", "D")), numbers(state["X"])])

def line(row):
    s, w = row["state"], row["witness"]
    if w.get("terminal"):
        if w["children"]:
            raise ValueError("terminal row has children")
        return " ".join(["T", *(str(int(s[k])) for k in ("level", "c", "D")), numbers(s["X"])])
    if any(c["level"] + 1 != s["level"] for c in w["children"]):
        raise ValueError("edge does not decrease the level")
    return " ".join(["P", *(str(int(s[k])) for k in ("level", "b", "c", "D")), numbers(s["X"]),
                     *(str(int(w[k])) for k in ("z", "H", "e", "scale", "rate")),
                     numbers(w["costs"]), ";".join(map(child, w["children"])) or "-"])

def write_table(evidence, output):
    initial = json.loads(checked_bytes(evidence / ROOT, ROOT_BLOB))["root"]
    interior = [json.loads(s) for s in gzip.decompress(checked_bytes(evidence / CATALOGUE, GZIP_BLOB)).splitlines()]
    if len(interior) != 3972:
        raise ValueError("unexpected positive catalogue")
    data = "".join(line(r) + "\n" for r in [initial, *interior]).encode("ascii")
    output.write_bytes(data)
    return hashlib.sha256(data).hexdigest()

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("evidence", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    print(write_table(args.evidence, args.output))
