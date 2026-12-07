"""Verify an archived W02 original-AP preorder using the original DIMACS CNF."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("packet", type=Path, help="Directory containing verified.json")
    parser.add_argument("formula", type=Path, help="Original 21,602-clause DIMACS file")
    args = parser.parse_args()
    receipt = json.loads((args.packet / "verified.json").read_text())
    if sha256(args.formula.read_bytes()) != receipt["source_sha256"]:
        raise ValueError("Original CNF digest differs")
    packed = bytearray()
    for entry in receipt["parts"]:
        chunk = (args.packet / entry["name"]).read_bytes()
        if sha256(chunk) != entry["sha256"]:
            raise ValueError(f"Invalid source bytes in {entry['name']}")
        packed.extend(chunk)
    if sha256(packed) != receipt["gzip_sha256"]:
        raise ValueError("Whole compressed source digest differs")
    raw = gzip.decompress(packed)
    if sha256(raw) != receipt["raw_sha256"]:
        raise ValueError("Original preorder digest differs")
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp)
        tape, auditor = work / "source.u16", work / "audit"
        tape.write_bytes(raw)
        subprocess.run(["c++", "-O2", "-std=c++17", str(args.packet / "audit.cpp"),
                        "-o", str(auditor)], check=True)
        command = [str(auditor), str(args.formula), str(tape), *map(str, receipt["guard"])]
        result = subprocess.run(command, capture_output=True, text=True, check=True)
        stats = json.loads(result.stdout)
        if stats["open"] or stats["nodes"] != receipt["original_words"]:
            raise ValueError("Preorder leaves an open signed branch or has the wrong length")
        expected = receipt.get("conflicts", receipt.get("counts", {}).get("conflicts"))
        if stats["conflicts"] != expected:
            raise ValueError("Number of verified contradictions differs")
        print(json.dumps(stats, sort_keys=True))


if __name__ == "__main__":
    main()
