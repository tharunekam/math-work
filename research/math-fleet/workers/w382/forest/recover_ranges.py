"""Recover existing certified range objects from their original Actions archives."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess

from check_full22 import (BASE_RUN, BASE_SOURCE, COMPRESSION_RUN, COMPRESSION_SOURCE, artifact,
                          original_base, unpack, validate_range, verify_base, zip_entry)
from compress_catalogue import PREFIX, api
from replay_duals import verify


def recover():
    rows = api(f"actions/runs/{COMPRESSION_RUN}/artifacts?per_page=100")
    proof_archives = {row["name"]: row for row in rows["artifacts"] if not row["expired"]}
    recovered = []
    for index in range(24):
        name = f"compressed22-part-{index}"
        if name not in proof_archives:
            continue
        raw, metadata = artifact(COMPRESSION_RUN, name, COMPRESSION_SOURCE, wait=False)
        assert metadata["id"] == proof_archives[name]["id"]
        receipt_name = f"receipt-{index:02}.json"
        archive_name = f"certificate-{index:02}.jsonl.gz"
        receipt_bytes = zip_entry(raw, receipt_name)
        compressed = zip_entry(raw, archive_name)
        receipt = json.loads(receipt_bytes)
        proof = validate_range(index, receipt, compressed, COMPRESSION_SOURCE, COMPRESSION_RUN)
        numeric = verify((json.loads(line) for line in proof.splitlines()), population=22)
        expected = receipt["independent_integer_replay"]
        assert all(numeric[k] == expected[k] for k in ("nodes", "leaves", "weighted_rows", "profiles"))
        assert numeric["profiles"] == receipt["stop"] - receipt["first"]
        assert numeric["denominators"] == {int(k): v for k, v in expected["denominators"].items()}
        files = []
        for filename, data in ((receipt_name, receipt_bytes), (archive_name, compressed)):
            blob = hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest()
            subprocess.run(["gh", "api", "--silent", "--method", "HEAD",
                            f"repos/{os.environ['GITHUB_REPOSITORY']}/git/blobs/{blob}"], check=True)
            files.append({"path": PREFIX + "/" + filename, "blob": blob, "bytes": len(data),
                          "sha256": hashlib.sha256(data).hexdigest()})
        row = {"source": COMPRESSION_SOURCE, "run": COMPRESSION_RUN,
               "artifact": metadata["id"], "archive_digest": metadata["digest"],
               "index": index, "first": receipt["first"], "stop": receipt["stop"],
               "integer_replay": numeric, "files": files, "ordinary_kernel_replay": False}
        print(json.dumps(row, sort_keys=True), flush=True)
        recovered.append(row)
    Path("recovered-ranges.json").write_text(json.dumps(recovered, indent=2) + "\n")


def recover_base():
    raw, meta = original_base()
    work = Path("checked-geometry")
    work.mkdir()
    data = zip_entry(raw, "kernel22-base.tar.gz")
    unpack(data, work)
    receipt = verify_base(work)
    source = work / "kernel22-base.json"
    files = []
    for name, content in (("kernel22-base.tar.gz", data), (source.name, source.read_bytes())):
        blob = hashlib.sha1(f"blob {len(content)}\0".encode() + content).hexdigest()
        subprocess.run(["gh", "api", "--silent", "--method", "HEAD",
                        f"repos/{os.environ['GITHUB_REPOSITORY']}/git/blobs/{blob}"], check=True)
        files.append({"path": PREFIX + "/" + name, "blob": blob, "bytes": len(content),
                      "sha256": hashlib.sha256(content).hexdigest()})
    result = {"kind": "checked22_geometry", "source": BASE_SOURCE, "run": BASE_RUN,
              "artifact": meta["id"], "archive_digest": meta["digest"], "files": files,
              "compiler": receipt["compiler"], "geometry_rows": receipt["geometry_rows"],
              "axioms": receipt["axioms"], "exit_status": 0}
    print(json.dumps(result, sort_keys=True), flush=True)
    Path("recovered-base.json").write_text(json.dumps(result, indent=2) + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("mode", choices=("base", "ranges"))
    args = parser.parse_args()
    if args.mode == "base":
        recover_base()
    else:
        recover()
