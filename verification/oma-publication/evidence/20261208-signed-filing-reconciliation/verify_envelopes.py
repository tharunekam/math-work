"""Bind public signed entries to the exact archived stock bytes and GitHub identity."""

from importlib.util import module_from_spec, spec_from_file_location
import json
from pathlib import Path
import re
import sys


def save(path, value):
    path.write_text(json.dumps(value, indent=2) + "\n", encoding="utf-8")


def main(verifier, record, output):
    spec = spec_from_file_location("signed_receipt", verifier)
    cert = module_from_spec(spec)
    spec.loader.exec_module(cert)
    root = Path(output)
    root.mkdir(parents=True, exist_ok=True)
    evidence = json.loads(Path(record).read_text(encoding="utf-8"))
    keys = cert.fetch("https://github.com/tharunekam.keys")
    (root / "signer-public-keys.txt").write_bytes(keys)
    failures = []
    for row in evidence["signed_candidates"]:
        sequence = row["seq"]
        folder = root / str(sequence)
        folder.mkdir(exist_ok=True)
        try:
            public_receipt = cert.fetch(cert.SITE + "/r/" + str(sequence))
            (folder / "receipt.json").write_bytes(public_receipt)
            receipt = json.loads(public_receipt)
            relative = receipt["submission"]
            if not re.fullmatch(r"/api/submissions/[0-9a-f]{24}", relative):
                raise ValueError("unexpected submission URL")
            envelope = cert.fetch(cert.SITE + relative)
            (folder / "envelope.json").write_bytes(envelope)
            verified = cert.verify(row, public_receipt, envelope, keys)
            if verified["sequence"] != sequence or verified["received_at"] != row["receivedAt"]:
                raise ValueError("live queue and signed receipt differ")
            save(folder / "verified.json", verified)
            print("SIGNED_SOURCE_VERIFIED " + json.dumps(verified), flush=True)
        except Exception as exc:
            failures.append({"seq": sequence, "error": str(exc)})
    save(root / "errors.json", failures)
    if failures:
        print("SIGNED_SOURCE_ERRORS " + json.dumps(failures), flush=True)
    return int(bool(failures))


if __name__ == "__main__":
    raise SystemExit(main(*sys.argv[1:]))
