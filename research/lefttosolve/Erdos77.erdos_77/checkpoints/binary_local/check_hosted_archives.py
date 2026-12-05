"""Validate immutable hosted W16 checker archives and expose their exact bytes in Actions logs."""
import base64
import hashlib
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import zipfile

REPOSITORY = "tharunekam/math-work"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

def api(endpoint):
    return subprocess.check_output(["gh", "api", f"repos/{REPOSITORY}/actions/{endpoint}"])

def main():
    if os.environ["GITHUB_REPOSITORY"] != REPOSITORY:
        raise ValueError("Unexpected repository")
    for item in json.loads(Path(sys.argv[1]).read_text())["archives"]:
        ident = int(item["id"])
        meta = json.loads(api(f"artifacts/{ident}"))
        if (meta["id"] != ident or meta["expired"] or
                meta["digest"] != "sha256:" + item["sha256"] or
                meta["workflow_run"]["id"] != item["run"] or
                meta["workflow_run"]["head_sha"] != item["commit"] or
                not 0 < meta["size_in_bytes"] <= 2_000_000):
            raise ValueError(f"Artifact metadata mismatch {ident}")
        raw = api(f"artifacts/{ident}/zip")
        if hashlib.sha256(raw).hexdigest() != item["sha256"] or len(raw) != meta["size_in_bytes"]:
            raise ValueError(f"Archive digest mismatch {ident}")
        with zipfile.ZipFile(io.BytesIO(raw)) as archive:
            entries = archive.infolist()
            if sum(e.file_size for e in entries) > 20_000_000 or len(entries) > 1000:
                raise ValueError("Unexpected archive contents")
            if len({e.filename for e in entries}) != len(entries):
                raise ValueError("Duplicate archive members")
            receipt = json.loads(archive.read("receipt.json"))
            modules = receipt["modules"]
            if receipt["source_commit"] != item["commit"] or len(modules) != item["modules"]:
                raise ValueError("Checker provenance mismatch")
            audits = 0
            for name, result in modules.items():
                log = archive.read(f"logs/{name}.log")
                if (result["accepted"] is not True or result["exit_code"] != 0 or
                        result["diagnostics"] or hashlib.sha256(log).hexdigest() != result["log_sha256"] or
                        not all(set(ax) <= ALLOWED for ax in result["axioms"].values())):
                    raise ValueError(f"Rejected module {name}")
                audits += len(result["axioms"])
            if audits != item["audits"]:
                raise ValueError("Named axiom audit count differs")
        encoded = base64.b64encode(raw).decode("ascii")
        print("W16_ARCHIVE_VERIFIED", ident, item["sha256"], len(raw), len(modules), audits)
        for start in range(0, len(encoded), 4000):
            print("W16_ARCHIVE_BYTES", ident, start, encoded[start:start + 4000])

if __name__ == "__main__":
    main()
