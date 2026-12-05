"""Match every archived scientific JSON to the immutable GitHub Actions artifact that supplied it."""
import argparse
import hashlib
import io
import json
from pathlib import Path
import subprocess
import zipfile

REPOSITORY = "tharunekam/math-work"
PRIOR_RUN = 47499889371
SCIENCE_RUN = 47504493574
PRIOR_HEAD = "60d49723d383610a2ba11c6f4716f5cf0f8b6b3a"
SCIENCE_HEAD = "6d72721d0926b3ebcddf861ddb04165044d4cdc6"


def verify(archive, download):
    index = json.loads((archive / "artifact-index.json").read_bytes())
    files = {"prefix.json", "extension-summary.json"}
    files.update(str(p.relative_to(archive)) for p in (archive / "shards").rglob("receipt.json"))
    entries = index["artifacts"]
    if len(entries) != 14 or {e["archive_path"] for e in entries} != files:
        raise ValueError("Expected the earlier prefix, twelve shards, and the summary")
    if len({e["artifact_id"] for e in entries}) != 14:
        raise ValueError("Repeated artifact ID")
    for entry in entries:
        name = entry["archive_path"]
        is_prior = name == "prefix.json"
        source = (PRIOR_RUN, PRIOR_HEAD) if is_prior else (SCIENCE_RUN, SCIENCE_HEAD)
        if (entry["run_id"], entry["head_sha"]) != source:
            raise ValueError(f"Unexpected source run for {name}")
        canonical = (archive / name).read_bytes()
        if hashlib.sha256(canonical).hexdigest() != entry["file_sha256"]:
            raise ValueError(f"The archived bytes disagree at {name}")
        if download:
            path = f"repos/{REPOSITORY}/actions/artifacts/{entry['artifact_id']}/zip"
            data = subprocess.check_output(["gh", "api", path])
            if (len(data) != entry["zip_bytes"] or
                    hashlib.sha256(data).hexdigest() != entry["zip_sha256"]):
                raise ValueError(f"Original GitHub artifact checksum mismatch for {name}")
            with zipfile.ZipFile(io.BytesIO(data)) as compressed:
                member = "summary.json" if name == "extension-summary.json" else "receipt.json"
                if compressed.namelist() != [member] or compressed.read(member) != canonical:
                    raise ValueError(f"Original official ZIP differs from {name}")
    print("Verified all 14 source artifact identities and archived byte checksums.")
    if download:
        print("Downloaded all 14 original GitHub Actions ZIPs and matched every file byte for byte.")


if __name__ == "__main__":
    args = argparse.ArgumentParser()
    args.add_argument("archive", type=Path)
    args.add_argument("--download", action="store_true",
                      help="Authenticate all original artifacts through gh api")
    parsed = args.parse_args()
    verify(parsed.archive, parsed.download)
