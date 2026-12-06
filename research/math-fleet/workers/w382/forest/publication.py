"""Record recoverable objects when the runner cannot advance the worker ref."""
import hashlib
import json
import os
from pathlib import Path
import subprocess

from compress_catalogue import BRANCH, PREFIX, persist


def publish_verified(paths, message, output):
    try:
        return persist(paths, message)
    except RuntimeError as error:
        # Only the specific rejected ref update follows this path. All other
        # failures, including an unavailable object or an invalid proof, propagate.
        if str(error).strip() != "gh: Resource not accessible by integration (HTTP 403)":
            raise
    files = []
    repository = os.environ["GITHUB_REPOSITORY"]
    for path in paths:
        size = path.stat().st_size
        blob = hashlib.sha1(f"blob {size}\0".encode())
        digest = hashlib.sha256()
        with path.open("rb") as stream:
            while chunk := stream.read(1024 * 1024):
                blob.update(chunk)
                digest.update(chunk)
        subprocess.run(["gh", "api", "--method", "HEAD", "--silent",
                        f"repos/{repository}/git/blobs/{blob.hexdigest()}"], check=True)
        files.append({"path": PREFIX + "/" + path.name, "blob": blob.hexdigest(),
                      "bytes": size, "sha256": digest.hexdigest()})
    pending = {
        "status": "VERIFIED_ARTIFACT_PENDING_REF_UPDATE", "repository": repository,
        "branch": BRANCH, "run": os.environ["GITHUB_RUN_ID"],
        "source": os.environ["GITHUB_SHA"], "commit_message": message, "files": files,
    }
    receipt = Path(output) / ("publication-" + paths[0].name + ".json")
    receipt.write_text(json.dumps(pending, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(pending), flush=True)
    return None
