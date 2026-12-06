"""Reconstruct the two shorter exponent-pair proofs from the complete, pinned sources."""
from hashlib import sha256
import json
from pathlib import Path
import re
import sys


def digest(data):
    return sha256(data).hexdigest()


def reconstruct(raw, item):
    if digest(raw) != item["source_sha256"] or len(raw) != item["source_bytes"]:
        raise ValueError("full proof differs from its recorded source")
    lines = raw.decode("utf-8").split("\n")
    removed = set()
    for action in item["removals"]:
        first, command, last = (action[key] for key in ("first", "command", "last"))
        if not 1 <= first <= command <= last <= len(lines):
            raise ValueError(action)
        if not re.match(r"^(?:(?:private|protected|noncomputable|nonrec|public|local)\s+)*(theorem|lemma)\s+" +
                        re.escape(action["name"]) + r"(?=\s|:|\(|\{|\[|$)", lines[command-1]):
            raise ValueError(("declaration differs", action))
        indexes = set(range(first, last+1))
        if indexes & removed:
            raise ValueError(("overlapping source ranges", action))
        removed.update(indexes)
    source = "\n".join(line for i, line in enumerate(lines, start=1) if i not in removed)
    before, after = item["header_update"]
    if source.count(before) != 1:
        raise ValueError("license and method description not found")
    result = source.replace(before, after).encode("utf-8")
    if digest(result) != item["sha256"] or len(result) != item["bytes"]:
        raise ValueError("shortened source hash or length differs")
    return result


def main():
    original, output = map(Path, sys.argv[1:])
    here = Path(__file__).resolve().parent
    plan = json.loads((here / "plan.json").read_bytes())
    manifest = json.loads((here / "manifest.json").read_bytes())
    output.mkdir(parents=True, exist_ok=True)
    for name, metadata in manifest["sha256_utf8_files"].items():
        raw = (original / (name+".lean")).read_bytes()
        if name in plan["members"]:
            raw = reconstruct(raw, plan["members"][name])
            if raw != (here / (name+".lean")).read_bytes():
                raise ValueError("recorded replacement differs for "+name)
        if digest(raw) != metadata["sha256"] or len(raw) != metadata["bytes"]:
            raise ValueError("complete five-file manifest differs for "+name)
        (output / (name+".lean")).write_bytes(raw)
        print(name, len(raw), digest(raw), flush=True)
    (output / "manifest.json").write_bytes((here / "manifest.json").read_bytes())


if __name__ == "__main__":
    main()
