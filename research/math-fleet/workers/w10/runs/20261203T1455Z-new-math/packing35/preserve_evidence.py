"""Archive exact local research evidence as repository-safe base64 text.

This preserves data; it runs no solver and asserts no theorem. Regenerable large
CNFs and complete auxiliary SAT models are identified by the separate input
receipts. Geometric witnesses, learned-clause justifications, and the exact
successful Lean artifact are retained here without depending on temporary URLs.
"""
from pathlib import Path
from hashlib import sha256
import base64
import gzip
import json
from datetime import datetime, timezone

ROOT = Path(__file__).resolve().parent
TMP = Path("/tmp/w10-180210011b6a-packing")
DEST = ROOT / "saved-evidence/20261203T1650Z"


def main():
    DEST.mkdir(parents=True, exist_ok=True)
    sources = {
        "stage1-component-cuts": TMP / "strategy/lazy-interface/cuts.jsonl",
        "stage2-oracle-parents": TMP / "strategy/lazy-oracle/parents.jsonl",
        "stage2-oracle-clauses": TMP / "strategy/lazy-oracle/clauses.jsonl",
        "stage2-lifted-cores": TMP / "strategy/blocker-lifting/lifted-cores.jsonl",
        "stage3-oracle-parents": TMP / "strategy/lazy-oracle-v3/parents.jsonl",
        "stage3-new-clauses": TMP / "strategy/lazy-oracle-v3/clauses.jsonl",
        "general-other39-parents": TMP / "strategy/general-budget/parents.jsonl",
        "nw17-two-thousand-geometric-witnesses": ROOT / "profile-enumeration/20261203T163507Z/witnesses.jsonl.gz",
        "lean-helper-artifact-15750896398": ROOT / "lean-audit/verification/hosted-817080fdeb43/artifact.zip",
    }
    records = []
    for name, path in sources.items():
        raw = path.read_bytes()
        if path.suffix == ".jsonl":
            assert raw.endswith(b"\n")
            for line in raw.splitlines():
                json.loads(line)
        packed = gzip.compress(raw, compresslevel=9, mtime=0)
        filename = name + ".gz.b64"
        encoded = base64.b64encode(packed).decode("ascii") + "\n"
        (DEST / filename).write_text(encoded)
        assert gzip.decompress(base64.b64decode(encoded)) == raw
        records.append(dict(name=name, source=str(path), archive=filename,
                            original_bytes=len(raw), original_sha256=sha256(raw).hexdigest(),
                            gzip_bytes=len(packed), gzip_sha256=sha256(packed).hexdigest(),
                            base64_sha256=sha256(encoded.encode()).hexdigest(),
                            encoding="base64(gzip(original-bytes)); deterministic gzip mtime0",
                            inner_file_type=path.suffix))
    report = dict(created_at_utc=datetime.now(timezone.utc).isoformat(), files=records,
                  full_root_solved=False, full_root_accepted=False,
                  scope="Exact computational research inputs/results and successful conditional-helper artifact. No complete A214294 solution or upstream landing is asserted.")
    (DEST / "manifest.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(dict(files=len(records), original_bytes=sum(r["original_bytes"] for r in records),
                          gzip_bytes=sum(r["gzip_bytes"] for r in records), directory=str(DEST))))


if __name__ == "__main__":
    main()
