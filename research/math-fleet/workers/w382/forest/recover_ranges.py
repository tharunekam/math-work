"""Recover existing certified range objects from their original Actions archives."""
import hashlib
import json
import os
from pathlib import Path
import subprocess

from check_full22 import COMPRESSION_RUN, COMPRESSION_SOURCE, artifact, validate_range, zip_entry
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


if __name__ == "__main__":
    recover()
