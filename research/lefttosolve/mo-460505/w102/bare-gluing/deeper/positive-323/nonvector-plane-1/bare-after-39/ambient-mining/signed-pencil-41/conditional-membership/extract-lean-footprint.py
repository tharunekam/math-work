"""Read the small portion of the frozen incidence archive used by the four Lean theorems."""
import argparse
from array import array
import hashlib
import json
from pathlib import Path
import sys

SOURCE = "0553b827175f20e9e4bdc7a508a6f27cead6ea6b"
FLAGS = "6118b3248ead3ff9804931b764cefa738409f2d417ba3339c8508da0816971ea"
CLASSES = "ddfe403b4d391148c762bff80bbf104763f29bb373b1ca7c0f6cd0f404781a93"
PROOF = "3e8f12fbd1c54a48d30fe118591f0e7d313101f954a7871dc651357ccf21d70a"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("work",type=Path,help="output directory of prepare-membership-ledger.py")
    parser.add_argument("certificate",type=Path)
    parser.add_argument("output",type=Path)
    args = parser.parse_args()
    packed, flags = (args.work/"export.groups").read_bytes(), (args.work/"physical-6118.bin").read_bytes()
    original_proof = args.certificate.read_bytes()
    assert hashlib.sha256(packed).hexdigest() == CLASSES
    assert hashlib.sha256(flags).hexdigest() == FLAGS
    assert hashlib.sha256(original_proof).hexdigest() == PROOF
    ids = array("I")
    assert ids.itemsize == 4
    ids.frombytes(packed)
    if sys.byteorder != "little":
        ids.byteswap()
    assert len(ids) == len(flags) == 3481*2187
    rows = json.loads(original_proof)["rows"]
    used = {k for row in rows for k in row["endpoints"]}
    used.update(f*2187+p for row in rows for f,x,y,z,_,_ in row["steps"] for p in (x,y,z))
    positives = {ids[k] for k,flag in enumerate(flags) if flag == 1}
    available = {ids[k] for k in used}
    assert len(used) == 114 and len(positives & available) == 14
    for row in rows:
        interior, exterior = row["endpoints"]
        assert flags[interior] == 1 and flags[exterior] == 2
    signed = {int(d):int(t) for d,t in map(str.split,(args.work/"native-initial.txt").read_text().splitlines())}
    assert len(signed) == 109
    data = {"source":SOURCE,"n":2187,"flags_sha256":FLAGS,"classes_sha256":CLASSES,
            "class_for_cell":{str(k):ids[k] for k in sorted(used)},
            "positive_classes":sorted(positives&available),"signed":signed,"rows":rows}
    args.output.write_text(json.dumps(data,separators=(",",":"))+"\n")


if __name__ == "__main__":
    main()
