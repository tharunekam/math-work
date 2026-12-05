"""Partition the existing Lean file into independent kernel checks, preserving every declaration byte."""
from pathlib import Path
import argparse
import hashlib
import json
import re

PARTS = 12
NS = "namespace W160NinePacket\n"
END = "end W160NinePacket\n"


def split(source, out):
    original = source.read_text()
    assert original.startswith("import Mathlib\n\n" + NS) and original.endswith(END)
    first = original.index("set_option maxRecDepth 16000 in\n")
    weights = original.index("def weights_0 :")
    shared = original[:first]
    bank = re.split(r"(?=^set_option maxRecDepth 16000 in$)", original[first:weights], flags=re.M)[1:]
    leaves = re.split(r"(?=^def weights_[0-9]+ :)", original[weights:-len(END)], flags=re.M)[1:]
    assert len(bank) == 69 and len(leaves) == 343
    assert all(f"theorem bank_{12*i} :" in clause for i, clause in enumerate(bank))
    assert all(f"def policies_{i} :" in leaf and f"theorem leaf_{i} :" in leaf for i, leaf in enumerate(leaves))
    assert shared + "".join(bank) + "".join(leaves) + END == original
    out.mkdir(parents=True, exist_ok=True)
    (out / "NumericShared.lean").write_text(shared + END)
    for i in range(PARTS):
        def section(rows):
            return rows[i*len(rows)//PARTS:(i+1)*len(rows)//PARTS]
        body = "".join(section(bank) + section(leaves))
        (out / f"NumericPart{i}.lean").write_text("import W160.NumericShared\n\n" + NS + body + END)
    (out / "NumericCertificates.lean").write_text("".join(f"import W160.NumericPart{i}\n" for i in range(PARTS)))
    return {"original_sha256": hashlib.sha256(original.encode()).hexdigest(),
            "bank_lemmas": len(bank), "leaf_lemmas": len(leaves), "parts": PARTS}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("source", type=Path)
    p.add_argument("output", type=Path)
    args = p.parse_args()
    print(json.dumps(split(args.source, args.output)))
