"""Build a local archive proposal from the published workflow's exact artifacts."""

import argparse
import hashlib
import json
import re
from pathlib import Path


HERE = Path(__file__).resolve().parent
DEFAULT_SOURCE = (
    HERE.parent / "reduction-candidate" / "checkpoint-b35548f0c820"
    / "reductions" / "mo-364725.R1.lean"
)
READY = Path("verification/oma-publication/ready.json")
FORMAL = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ready", type=Path, required=True, help="ready.json from the intended current math-work main")
    parser.add_argument("--results", type=Path, required=True, help="extracted Actions results directory")
    parser.add_argument("--output", type=Path, required=True, help="new, dedicated local staging directory")
    parser.add_argument("--source", type=Path, default=DEFAULT_SOURCE)
    args = parser.parse_args()
    entry = json.loads((HERE / "archive-entry.template.json").read_bytes())
    archive = json.loads(args.ready.read_bytes())
    if archive.get("version") != 1 or not isinstance(archive.get("files"), list):
        parser.error("review the revised archive manifest format before appending")
    if any(old["path"] == entry["path"] for old in archive["files"]):
        parser.error("the exact archive path already has an entry")

    raw = args.source.read_bytes()
    digest = hashlib.sha256(raw).hexdigest()
    blob = hashlib.sha1(f"blob {len(raw)}\0".encode() + raw).hexdigest()
    if digest != entry["sha256"] or blob != entry["blob"]:
        parser.error("the source differs from the reviewed reduction")

    def result(name):
        return (args.results / name).read_text().strip()

    if result("checker-head.txt") != entry["checked_against"] or result("formal-head.txt") != FORMAL:
        parser.error("unexpected pinned checker or Formal Conjectures revision")
    if result("check-exit-code.txt") != "0":
        parser.error("the official checker did not exit successfully")
    if result("submission-sha256.txt").split() != [digest, entry["path"]]:
        parser.error("the workflow checked a different source or submission path")
    source_commit = result("evidence-head.txt")
    if not re.fullmatch(r"[0-9a-f]{40}", source_commit):
        parser.error("the workflow evidence head is not an immutable Git commit")
    receipt = (args.results / "verdict.json").read_bytes()
    verdict = json.loads(receipt)
    if verdict.get("file") != entry["path"] or verdict.get("verdict") != "accepted":
        parser.error("the raw official verdict does not accept this reduction")

    entry["source_commit"] = source_commit
    entry["receipt_sha256"] = hashlib.sha256(receipt).hexdigest()
    archive["files"].append(entry)
    args.output.mkdir(exist_ok=False)
    files = {
        Path(entry["source"]): raw,
        Path(entry["receipt"]): receipt,
        READY: (json.dumps(archive, indent=2, ensure_ascii=False) + "\n").encode(),
    }
    for path, content in files.items():
        target = args.output / path
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(content)
    print(json.dumps(entry, indent=2))


if __name__ == "__main__":
    main()
