"""Produce the exact shared helper module and the complete distance-nine theorem."""
import argparse
import hashlib
import json
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from paired_packet import build


def prepare(worker, target):
    expected = json.loads((worker / "checker/paired-packet.json").read_bytes())
    with TemporaryDirectory() as temp:
        packet = Path(temp)
        computed = build(worker, packet)
        for record in expected["files"]:
            if computed[record["path"]] != {key:record[key] for key in ("bytes","sha256")}:
                raise ValueError("combined Lean source changed: " + record["path"])
        files = {entry["role"]:(packet / entry["path"]).read_text() for entry in expected["files"]}
    primary = files["distance 2"]
    core = primary[:primary.index("namespace Erdos64BoundedCycles.LocalDistance2\n")]
    core = re.sub(r"^import OMAReductions\.\S+\n", "", core, count=1, flags=re.M).rstrip() + "\n"
    far = files["distance six or greater"]
    name = "Erdos64BoundedCycles.LocalDistance9"
    start = far.index("namespace " + name + "\n")
    marker = "end " + name + "\n"
    stop = far.index(marker, start) + len(marker)
    nine = "import PairedCore\n\n" + far[start:stop].strip() + "\n\n#print axioms " + name + ".complete\n"
    scope = expected["distance_nine"]
    for label, text, digest in (("PairedCore",core,scope["core_sha256"]),("PairedNine",nine,scope["source_sha256"])):
        if hashlib.sha256(text.encode()).hexdigest() != digest:
            raise ValueError("wrong " + label + " source")
        (target / (label + ".lean")).write_bytes(text.encode("utf-8"))
    (target / "mathlib-imports.txt").write_text("\n".join(re.findall(r"^import (Mathlib\.\S+)$",core,re.M)) + "\n")
    (target / "source-sha256.json").write_text(json.dumps(computed,indent=2) + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("worker",type=Path)
    parser.add_argument("target",type=Path)
    args = parser.parse_args()
    args.target.mkdir(parents=True,exist_ok=True)
    prepare(args.worker.resolve(),args.target.resolve())
